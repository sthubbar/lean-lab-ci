/-
AI wrote this Lean code, DeepSeek V4.1 Flash, unit xiPrime_1e8, BURST C-0008.

Schoenfeld 1976, Math. Comp. 30, p. 340 line 1: `xi = 10^8` gives `xi' ~ 88.26`, where
display (6.19b) defines `xi' = {li xi - pi xi} - {xi - theta xi} / log xi`. This file splits
that numerical evaluation into three values it uses, each a LEAF, and proves the rest.

Work in this chat (OMOS DeepSeek V4.1 Flash, unit xiPrime_1e8): the third LEAF `liPV_1e8` is
PROVED below from the reusable asymptotic piece estimate `li_piece_68p`
(G(b) - G(a) <= int_a^b dt/log t <= G(b) - G(a) + (b-a) 2 U^N / ((N+1)! a) with
G x = log (log x) + sum_{k<N} (log x)^(k+1) / ((k+1)(k+1)!)), taken with N = 68, a = 2,
b = 10^8, U = 18.43, so the error term is below 1e-4, together with 14-digit enclosures
of log 2, log 1e8 and of log (log 2), log (log 1e8), and `1.045 <= li 2 <= 1.046`.

The prime count uses exact kernel checks on windows. The theta bound remains an open input.

Binary Goldbach is open.
-/
import LeanLab.BS2022GRH.PaperInputs148
import LeanLab.BS2022GRH.LiPV
import LeanLab.BS2022GRH.LiTwo
import LeanLab.BS2022GRH.SchoenfeldWindowCounts883
import LeanLab.BS2022GRH.SchoenfeldThetaBlocksZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiS70
open Real LeanLab.BS2022GRH.PaperInputs148
open MeasureTheory intervalIntegral Set

/-- LEAF: Schoenfeld 1976 p. 340 line 1, the value of π ξ at ξ = 10⁸ used in ξ'`.
`π 10⁸ = 5761455`, the classical value. MEDIUM, a prime count to 10⁸. -/
theorem primeCount_1e8 : primeCount (10 ^ 8) = 5761455 := by
  have hfloor : ⌊(10 ^ 8 : ℝ)⌋₊ = 100000000 := by
    rw [show (10 ^ 8 : ℝ) = ((100000000 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]
  have hnotprime : ¬ Nat.Prime 100000000 := by
    intro hp
    have hd : 2 ∣ (100000000 : ℕ) := by decide
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> norm_num at h
  unfold primeCount
  rw [hfloor]
  change ((Nat.primesBelow (100000000 + 1)).card : ℝ) = 5761455
  rw [Nat.primesBelow_succ, if_neg hnotprime]
  exact_mod_cast SchoenfeldWindowCounts883.primesBelow_1e8_card



private lemma sum_pow_two_testBit_m9v4 (S : Finset ℕ) (m : ℕ) :
    (∑ i ∈ S, 2 ^ i).testBit m = decide (m ∈ S) := by
  classical
  set n : ℕ := ∑ i ∈ S, 2 ^ i with hn
  have hlist : n = ((Finset.sort S (fun a b => a ≤ b)).map (fun i => 2 ^ i)).sum := by
    have hsort := Finset.sort_eq (s := S) (r := fun a b => a ≤ b)
    have h1 : (∑ i ∈ S, 2 ^ i) = (Multiset.map (fun i => 2 ^ i) S.val).sum :=
      Finset.sum_eq_multiset_sum S (fun i => 2 ^ i)
    have h2 : (Multiset.map (fun i => 2 ^ i) S.val) =
        (Multiset.map (fun i => 2 ^ i)
          ((Finset.sort S (fun a b => a ≤ b) : List ℕ) : Multiset ℕ)) := by
      rw [← hsort]
    have h3 : (Multiset.map (fun i => 2 ^ i)
          ((Finset.sort S (fun a b => a ≤ b) : List ℕ) : Multiset ℕ)).sum =
        ((Finset.sort S (fun a b => a ≤ b)).map (fun i => 2 ^ i)).sum := by
      rw [Multiset.map_coe (fun i => 2 ^ i) (Finset.sort S (fun a b => a ≤ b))]
      exact Multiset.sum_coe _
    rw [hn, h1, h2]
    exact h3
  have hbit := Nat.bitIndices_sum_map_two_pow (Finset.sortedLT_sort S)
  have hmem : m ∈ n.bitIndices ↔ m ∈ S := by
    rw [hlist, hbit, Finset.mem_sort]
  have hiff : (n.testBit m = true) ↔ m ∈ S := by
    rw [← Nat.mem_bitIndices, hmem]
  by_cases hm : m ∈ S
  · have hb : n.testBit m = true := hiff.mpr hm
    simpa [hm, hb]
  · have hb : n.testBit m = false := by
      cases h : n.testBit m
      · rfl
      · exact absurd (hiff.mp h) hm
    simpa [hm, hb]

private lemma and_rep_eq_m9v4 (B r k j : ℕ) (hk : 0 < k) :
    ((B >>> r) &&& LeanLab.Verifications.Top50.Bits.rep k j) =
      ∑ q ∈ Finset.range (2 ^ j),
        if B.testBit (k * q + r) then 2 ^ (k * q) else 0 := by
  classical
  set T : Finset ℕ := ((Finset.range (2 ^ j)).filter
      (fun q => B.testBit (k * q + r))).image (fun q => k * q) with hT
  have hinj : Set.InjOn (fun q => k * q)
      ((Finset.range (2 ^ j)).filter (fun q => B.testBit (k * q + r))) := by
    intro x _ y _ hxy
    exact Nat.mul_left_cancel hk hxy
  have hsum : (∑ q ∈ Finset.range (2 ^ j),
        if B.testBit (k * q + r) then 2 ^ (k * q) else 0) = ∑ m ∈ T, 2 ^ m := by
    rw [← Finset.sum_filter]
    simpa [hT] using (Finset.sum_image (f := fun m => 2 ^ m) (g := fun q => k * q) hinj).symm
  have hmemT : ∀ m, m ∈ T ↔ m < k * 2 ^ j ∧ k ∣ m ∧ B.testBit (m + r) := by
    intro m
    rw [hT, Finset.mem_image]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [Finset.mem_filter, Finset.mem_range] at hq
      refine ⟨Nat.mul_lt_mul_of_pos_left hq.1 hk, ⟨q, rfl⟩, ?_⟩
      simpa [Nat.add_comm] using hq.2
    · rintro ⟨hlt, ⟨q, rfl⟩, hb⟩
      refine ⟨q, ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.lt_of_mul_lt_mul_left hlt, ?_⟩
      simpa [Nat.add_comm] using hb
  have hrepb : ∀ m : ℕ,
      (LeanLab.Verifications.Top50.Bits.rep k j).testBit m =
        decide (m < k * 2 ^ j ∧ k ∣ m) := by
    intro m
    have hrep := LeanLab.Verifications.Top50.Bits.testBit_rep k
      (Nat.one_le_iff_ne_zero.mpr hk.ne') j m
    by_cases hp : m < k * 2 ^ j ∧ k ∣ m
    · have ht : (LeanLab.Verifications.Top50.Bits.rep k j).testBit m = true :=
        hrep.mpr hp
      simp [hp, ht]
    · have hf : ¬ ((LeanLab.Verifications.Top50.Bits.rep k j).testBit m = true) :=
        fun ht => hp (hrep.mp ht)
      cases h : (LeanLab.Verifications.Top50.Bits.rep k j).testBit m
      · simp [hp, h]
      · exact absurd h hf
  apply Nat.eq_of_testBit_eq
  intro m
  rw [Nat.testBit_land, Nat.testBit_shiftRight, hsum, sum_pow_two_testBit_m9v4,
    hrepb m, Nat.add_comm r m]
  have hmem := hmemT m
  by_cases hb : B.testBit (m + r) <;> by_cases hc : m < k * 2 ^ j ∧ k ∣ m
  · have hmT : m ∈ T := hmem.mpr ⟨hc.1, hc.2, hb⟩
    simp [hb, hc, hmT]
  · have hmT : m ∉ T := fun h => hc ⟨(hmem.mp h).1, (hmem.mp h).2.1⟩
    simp [hb, hc, hmT]
  · have hmT : m ∉ T := fun h => hb (hmem.mp h).2.2
    simp [hb, hc, hmT]
  · have hmT : m ∉ T := fun h => hc ⟨(hmem.mp h).1, (hmem.mp h).2.1⟩
    simp [hb, hc, hmT]

private lemma row_eq_sum_choose_m9v4 (B r k j : ℕ) (hk : 0 < k) :
    ((B >>> r) &&& LeanLab.Verifications.Top50.Bits.rep k j) =
      ∑ t ∈ Finset.range (2 ^ j),
        (∑ q ∈ Finset.range (2 ^ j),
            if B.testBit (k * q + r) then q.choose t else 0) * (2 ^ k - 1) ^ t := by
  classical
  rw [and_rep_eq_m9v4 B r k j hk]
  set Q := 2 ^ j with hQ
  set x := 2 ^ k - 1 with hx
  have hxadd : 1 + x = 2 ^ k := by
    rw [hx]
    exact Nat.add_sub_of_le (Nat.one_le_two_pow)
  have hpow (q : ℕ) : (2 : ℕ) ^ (k * q) = (1 + x) ^ q := by
    rw [hxadd, ← pow_mul]
  have hbinom (q : ℕ) (hq : q < Q) : (1 + x) ^ q =
      ∑ t ∈ Finset.range Q, x ^ t * q.choose t := by
    rw [show (1 + x) = (x + 1) by exact Nat.add_comm 1 x]
    rw [add_pow x 1 q]
    simp only [one_pow, mul_one, Nat.cast_id]
    have hsub : Finset.range (q + 1) ⊆ Finset.range Q :=
      Finset.range_subset_range.mpr (Nat.succ_le_of_lt hq)
    have hzero : ∀ t ∈ Finset.range Q, t ∉ Finset.range (q + 1) →
        x ^ t * q.choose t = 0 := by
      intro t ht hnot
      rw [Finset.mem_range] at ht hnot
      rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
    rw [Finset.sum_subset hsub hzero]
  calc ∑ q ∈ Finset.range Q, (if B.testBit (k * q + r) then 2 ^ (k * q) else 0)
      = ∑ q ∈ Finset.range Q, ∑ t ∈ Finset.range Q,
          (if B.testBit (k * q + r) then q.choose t else 0) * x ^ t := by
        apply Finset.sum_congr rfl
        intro q hq
        have hqQ : q < Q := Finset.mem_range.mp hq
        by_cases hb : B.testBit (k * q + r)
        · have hL : (if B.testBit (k * q + r) then 2 ^ (k * q) else 0) = 2 ^ (k * q) :=
            if_pos hb
          have hR : (∑ t ∈ Finset.range Q,
                (if B.testBit (k * q + r) then q.choose t else 0) * x ^ t)
              = ∑ t ∈ Finset.range Q, x ^ t * q.choose t := by
            apply Finset.sum_congr rfl
            intro t ht
            rw [if_pos hb]
            ring
          rw [hL, hpow q, hbinom q hqQ, hR]
        · have hL : (if B.testBit (k * q + r) then 2 ^ (k * q) else 0) = 0 := if_neg hb
          have hR : (∑ t ∈ Finset.range Q,
                (if B.testBit (k * q + r) then q.choose t else 0) * x ^ t) = 0 := by
            apply Finset.sum_eq_zero
            intro t ht
            rw [if_neg hb, zero_mul]
          rw [hL, hR]
    _ = ∑ t ∈ Finset.range Q,
          (∑ q ∈ Finset.range Q,
            if B.testBit (k * q + r) then q.choose t else 0) * x ^ t := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t ht
        rw [Finset.sum_mul]

private lemma geom_pred_sum_m9v4 (x u : ℕ) (hx : 0 < x) :
    (∑ t ∈ Finset.range u, (x - 1) * x ^ t) + 1 = x ^ u := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Finset.sum_range_succ, add_right_comm, ih, pow_succ]
    have hxx : x = (x - 1) + 1 := by omega
    calc x ^ u + (x - 1) * x ^ u = (x - 1) * x ^ u + x ^ u := Nat.add_comm _ _
      _ = ((x - 1) + 1) * x ^ u := by ring
      _ = x ^ u * x := by rw [← hxx]; ring

private lemma digit_extract_m9v4 (B r k j M u : ℕ) (hk : 0 < k) (hu : u < M) (hM : M ≤ 2 ^ j)
    (hlt : ∀ t < M, (∑ q ∈ Finset.range (2 ^ j),
       if B.testBit (k * q + r) then q.choose t else 0) < 2 ^ k - 1) :
    ((((((B >>> r) &&& LeanLab.Verifications.Top50.Bits.rep k j) % (2 ^ k - 1) ^ M) /
        (2 ^ k - 1) ^ u) % (2 ^ k - 1))) =
      ∑ q ∈ Finset.range (2 ^ j), if B.testBit (k * q + r) then q.choose u else 0 := by
  classical
  set D : ℕ → ℕ := fun t => ∑ q ∈ Finset.range (2 ^ j),
      if B.testBit (k * q + r) then q.choose t else 0 with hD
  have hxpos : 0 < 2 ^ k - 1 := by
    have h2 : 1 < 2 ^ k := Nat.one_lt_two_pow (Nat.pos_iff_ne_zero.mp hk)
    omega
  have hA0 := row_eq_sum_choose_m9v4 B r k j hk
  have hA : ((B >>> r) &&& LeanLab.Verifications.Top50.Bits.rep k j) =
      ∑ t ∈ Finset.range (2 ^ j), D t * (2 ^ k - 1) ^ t := by
    simpa [hD] using hA0
  have huQ : u < 2 ^ j := lt_of_lt_of_le hu hM
  have hRlt : (∑ t ∈ Finset.range M, D t * (2 ^ k - 1) ^ t) < (2 ^ k - 1) ^ M := by
    have hterm : ∀ t ∈ Finset.range M,
        D t * (2 ^ k - 1) ^ t ≤ (2 ^ k - 1 - 1) * (2 ^ k - 1) ^ t := by
      intro t ht
      have htM : t < M := Finset.mem_range.mp ht
      have hDt : D t < 2 ^ k - 1 := by
        rw [hD]; exact hlt t htM
      have hle1 : D t ≤ 2 ^ k - 1 - 1 := Nat.le_sub_one_of_lt hDt
      exact Nat.mul_le_mul_right _ hle1
    have hsumle := Finset.sum_le_sum hterm
    have hgeom := geom_pred_sum_m9v4 (2 ^ k - 1) M hxpos
    have hxu1 : 1 ≤ (2 ^ k - 1) ^ M :=
      Nat.one_le_pow M (2 ^ k - 1) hxpos
    omega
  have hQeq : 2 ^ j = M + (2 ^ j - M) := by omega
  have htailQ : (∑ t ∈ Finset.range (2 ^ j - M),
        D (M + t) * (2 ^ k - 1) ^ (M + t))
      = (2 ^ k - 1) ^ M *
          (∑ t ∈ Finset.range (2 ^ j - M), D (M + t) * (2 ^ k - 1) ^ t) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    rw [pow_add]
    ring
  have hAmod : (((B >>> r) &&& LeanLab.Verifications.Top50.Bits.rep k j) %
        (2 ^ k - 1) ^ M) = ∑ t ∈ Finset.range M, D t * (2 ^ k - 1) ^ t := by
    have hrange : Finset.range (2 ^ j) = Finset.range (M + (2 ^ j - M)) := by rw [← hQeq]
    rw [hA, hrange, Finset.sum_range_add, htailQ, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hRlt
  rw [hAmod]
  set low : ℕ := ∑ t ∈ Finset.range u, D t * (2 ^ k - 1) ^ t with hlow
  set rest : ℕ := ∑ t ∈ Finset.range (M - u - 1),
      D (u + 1 + t) * (2 ^ k - 1) ^ t with hrest
  have hsplit : (∑ t ∈ Finset.range M, D t * (2 ^ k - 1) ^ t)
      = low + D u * (2 ^ k - 1) ^ u + ∑ t ∈ Finset.range (M - u - 1),
            D (u + 1 + t) * (2 ^ k - 1) ^ (u + 1 + t) := by
    have hMeq : M = (u + 1) + (M - u - 1) := by omega
    have hrange : Finset.range M = Finset.range ((u + 1) + (M - u - 1)) :=
      congrArg Finset.range hMeq
    rw [hrange, Finset.sum_range_add, Finset.sum_range_succ, hlow]
  have htail : (∑ t ∈ Finset.range (M - u - 1),
      D (u + 1 + t) * (2 ^ k - 1) ^ (u + 1 + t))
      = (2 ^ k - 1) ^ u * ((2 ^ k - 1) * rest) := by
    rw [hrest, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    rw [pow_add, pow_add, pow_one]
    ring
  have hRform : (∑ t ∈ Finset.range M, D t * (2 ^ k - 1) ^ t) =
      low + (2 ^ k - 1) ^ u * (D u + (2 ^ k - 1) * rest) := by
    rw [hsplit, htail]
    ring
  have hlowlt : low < (2 ^ k - 1) ^ u := by
    rw [hlow]
    have hterm : ∀ t ∈ Finset.range u,
        D t * (2 ^ k - 1) ^ t ≤ (2 ^ k - 1 - 1) * (2 ^ k - 1) ^ t := by
      intro t ht
      have htM : t < M := lt_trans (Finset.mem_range.mp ht) hu
      have hDt : D t < 2 ^ k - 1 := by
        rw [hD]; exact hlt t htM
      have hle1 : D t ≤ 2 ^ k - 1 - 1 := Nat.le_sub_one_of_lt hDt
      exact Nat.mul_le_mul_right _ hle1
    have hsumle := Finset.sum_le_sum hterm
    have hgeom := geom_pred_sum_m9v4 (2 ^ k - 1) u hxpos
    have hxu1 : 1 ≤ (2 ^ k - 1) ^ u :=
      Nat.one_le_pow u (2 ^ k - 1) hxpos
    omega
  have hdiv : ((∑ t ∈ Finset.range M, D t * (2 ^ k - 1) ^ t) / (2 ^ k - 1) ^ u) =
      D u + (2 ^ k - 1) * rest := by
    rw [hRform, Nat.add_comm low ((2 ^ k - 1) ^ u * (D u + (2 ^ k - 1) * rest)),
      Nat.mul_add_div (pow_pos hxpos u)]
    rw [Nat.div_eq_of_lt hlowlt, add_zero]
  rw [hdiv]
  have hmod : (D u + (2 ^ k - 1) * rest) % (2 ^ k - 1) = D u := by
    rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by rw [hD]; exact hlt u hu)
  rw [hmod]

private lemma wpm_lt_two_pow_m9v4 (lo W : ℕ) :
    LeanLab.Verifications.Top50.Bits.wpm lo W < 2 ^ W := by
  unfold LeanLab.Verifications.Top50.Bits.wpm
  apply Nat.xor_lt_two_pow
  · exact Nat.mod_lt _ (Nat.two_pow_pos W)
  · have hpos : 0 < 2 ^ W := Nat.two_pow_pos W
    omega

private lemma wpm_testBit_false_m9v4 (lo W i : ℕ) (hi : W ≤ i) :
    (LeanLab.Verifications.Top50.Bits.wpm lo W).testBit i = false := by
  apply Nat.testBit_eq_false_of_lt
  calc LeanLab.Verifications.Top50.Bits.wpm lo W < 2 ^ W := wpm_lt_two_pow_m9v4 lo W
    _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi

private lemma sum_range_partition_m9v4 {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (N k Q : ℕ) (hk : 0 < k) (hNQ : N ≤ k * Q) :
    (∑ i ∈ Finset.range N, f i) =
      ∑ r ∈ Finset.range k, ∑ q ∈ Finset.range Q,
        if k * q + r < N then f (k * q + r) else 0 := by
  classical
  set S : Finset (ℕ × ℕ) := ((Finset.range k) ×ˢ (Finset.range Q)).filter
      (fun x => k * x.2 + x.1 < N) with hS
  have hbij : (∑ i ∈ Finset.range N, f i) = ∑ x ∈ S, f (k * x.2 + x.1) := by
    refine Finset.sum_bij (fun i _ => (i % k, i / k)) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [hS, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_range.mpr (Nat.mod_lt _ hk)
      · rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hk]
        have hcomm : k * Q = Q * k := Nat.mul_comm k Q
        rw [hcomm] at hNQ
        exact lt_of_lt_of_le hi hNQ
      · have hdecomp : k * (i / k) + i % k = i := Nat.div_add_mod i k
        change k * (i / k) + i % k < N
        omega
    · intro a ha b hb hab
      have hdecompA : k * (a / k) + a % k = a := Nat.div_add_mod a k
      have hdecompB : k * (b / k) + b % k = b := Nat.div_add_mod b k
      have h1 : a % k = b % k := congrArg Prod.fst hab
      have h2 : a / k = b / k := congrArg Prod.snd hab
      rw [← hdecompA, ← hdecompB, h1, h2]
    · intro x hx
      rw [hS, Finset.mem_filter, Finset.mem_product] at hx
      obtain ⟨⟨hr, hq⟩, hlt⟩ := hx
      rw [Finset.mem_range] at hr hq
      refine ⟨k * x.2 + x.1, ?_, ?_⟩
      · rw [Finset.mem_range]; exact hlt
      · ext
        · simp only
          have hmod : (k * x.2 + x.1) % k = x.1 := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_left]
            exact Nat.mod_eq_of_lt hr
          exact hmod
        · simp only
          have hdiv : (k * x.2 + x.1) / k = x.2 := by
            rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hr, add_zero]
          exact hdiv
    · intro i hi
      have hdecomp : k * (i / k) + i % k = i := Nat.div_add_mod i k
      rw [hdecomp]
  rw [hbij, hS, Finset.sum_filter, Finset.sum_product]

private lemma sum_range_choose_m9v4 (Q t : ℕ) (ht : t < Q) :
    (∑ q ∈ Finset.range Q, q.choose t) = Q.choose (t + 1) := by
  have hsub : Finset.Icc t (Q - 1) ⊆ Finset.range Q := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    rw [Finset.mem_range]
    omega
  have hzero : ∀ x ∈ Finset.range Q, x ∉ Finset.Icc t (Q - 1) → x.choose t = 0 := by
    intro x hx hnot
    rw [Finset.mem_range] at hx
    rw [Finset.mem_Icc] at hnot
    have hxt : x < t := by omega
    exact Nat.choose_eq_zero_of_lt hxt
  have h1 := Finset.sum_subset hsub hzero
  have h2 := Nat.sum_Icc_choose (Q - 1) t
  have hQ' : Q - 1 + 1 = Q := by omega
  rw [hQ'] at h2
  rw [← h1, h2]

private lemma choose_16384_bound_m9v4 (t : ℕ) (ht : t < 6) :
    (16384 : ℕ).choose (t + 1) < 2 ^ 80 - 1 := by
  have hQ := Nat.choose_le_pow_div (α := ℚ) (t + 1) 16384
  have hltQ : ((16384 : ℕ).choose (t + 1) : ℚ) < ((2 ^ 80 - 1 : ℕ) : ℚ) := by
    have hb : ((16384 : ℚ) ^ (t + 1)) / (((t + 1).factorial : ℕ) : ℚ) <
        ((2 ^ 80 - 1 : ℕ) : ℚ) := by
      interval_cases t <;> norm_num
    exact lt_of_le_of_lt hQ hb
  exact (Nat.cast_lt (α := ℚ)).mp hltQ

private lemma pow_eq_choose_m9v4 (q s : ℕ) :
    (q : ℤ) ^ s = ∑ u ∈ Finset.range (s + 1),
      ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ) * (q.choose u : ℤ) := by
  have h := Nat.pow_eq_sum_stirlingSecond_mul_descFactorial q s
  have hcast : ((q ^ s : ℕ) : ℤ) =
      ∑ u ∈ Finset.range (s + 1),
        ((Nat.stirlingSecond s u * q.descFactorial u : ℕ) : ℤ) := by
    exact_mod_cast h
  rw [Nat.cast_pow] at hcast
  rw [hcast]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  ring

private lemma poly_choose_identity_m9v4 (lo a q r : ℕ)
    (ha : a = lo + 1000000) (hlt : 80 * q + r < 1000000) :
    ((60 * a ^ 4 * (a - (lo + (80 * q + r)))
      + 30 * a ^ 3 * (a - (lo + (80 * q + r))) ^ 2
      + 20 * a ^ 2 * (a - (lo + (80 * q + r))) ^ 3
      + 15 * a * (a - (lo + (80 * q + r))) ^ 4
      + 12 * (a - (lo + (80 * q + r))) ^ 5 : ℕ) : ℤ) =
    ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((60 / (j + 1) : ℕ) : ℤ) * (a : ℤ) ^ (4 - j) *
          ∑ s ∈ Finset.range (j + 2),
            ((j + 1).choose s : ℤ) * ((1000000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
              (-(80 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)) *
        (q.choose u : ℤ) := by
  have hd : a - (lo + (80 * q + r)) = 1000000 - r - 80 * q := by omega
  have hle : 80 * q ≤ 1000000 - r := by omega
  have hdZ : ((a - (lo + (80 * q + r)) : ℕ) : ℤ) =
      ((1000000 - r : ℕ) : ℤ) - (80 : ℤ) * (q : ℤ) := by
    rw [hd, Nat.cast_sub hle]
    push_cast
    ring
  push_cast
  rw [hdZ]
  have hexp : ∀ j : ℕ, (((1000000 - r : ℕ) : ℤ) - (80 : ℤ) * (q : ℤ)) ^ j =
      ∑ s ∈ Finset.range (j + 1),
        ((j.choose s : ℤ) * ((1000000 - r : ℕ) : ℤ) ^ (j - s) * (-(80 : ℤ)) ^ s *
          (q : ℤ) ^ s) := by
    intro j
    rw [show (((1000000 - r : ℕ) : ℤ) - (80 : ℤ) * (q : ℤ)) =
        (-(80 : ℤ)) * (q : ℤ) + ((1000000 - r : ℕ) : ℤ) by ring]
    rw [add_pow ((-(80 : ℤ)) * (q : ℤ)) ((1000000 - r : ℕ) : ℤ) j]
    apply Finset.sum_congr rfl
    intro s hs
    rw [mul_pow]
    ring
  simp_rw [hexp]
  simp_rw [pow_eq_choose_m9v4 q]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSucc,
    Nat.add_zero]
  norm_num [Nat.choose, Nat.stirlingSecond]
  ring


private lemma P10k_lt_m9v4 : ∀ d ∈ LeanLab.Verifications.Top50.P10k, 0 < d ∧ d < 10000 := by
  have h : LeanLab.Verifications.Top50.P10k.all
      (fun d => decide (0 < d) && decide (d < 10000)) = true := by
    decide +kernel
  intro d hd
  have := List.all_eq_true.mp h d hd
  simpa using this

private lemma jOf_eq_size_m9v4 {d W : ℕ} (h : 0 < W / d) :
    LeanLab.Verifications.Top50.Bits.jOf d W = Nat.size (W / d) := by
  unfold LeanLab.Verifications.Top50.Bits.jOf
  have hne : W / d ≠ 0 := h.ne'
  have h1 : Nat.size (W / d) ≤ (W / d).log2 + 1 :=
    Nat.size_le.mpr Nat.lt_log2_self
  have h2 : (W / d).log2 < Nat.size (W / d) := by
    rw [Nat.lt_size]
    exact Nat.log2_self_le hne
  omega

private lemma foldr_eq_wsieve_m9v4 (lo W : ℕ) (ds : List ℕ)
    (hds : ∀ d ∈ ds, 0 < W / d) :
    ds.foldr (fun d acc => (LeanLab.Verifications.Top50.Bits.rep d (Nat.size (W / d)) <<<
        (LeanLab.Verifications.Top50.Bits.firstMul d (max lo (d * d)) - lo)) ||| acc) 0
      = LeanLab.Verifications.Top50.Bits.wsieve lo W ds := by
  induction ds with
  | nil => rfl
  | cons d t ih =>
    have hd : 0 < W / d := hds d (by simp)
    have ht : ∀ x ∈ t, 0 < W / x := fun x hx => hds x (by simp [hx])
    rw [List.foldr_cons, ih ht]
    change (LeanLab.Verifications.Top50.Bits.rep d (Nat.size (W / d)) <<<
        (LeanLab.Verifications.Top50.Bits.firstMul d (max lo (d * d)) - lo)) |||
        LeanLab.Verifications.Top50.Bits.wsieve lo W t
      = (LeanLab.Verifications.Top50.Bits.rep d (LeanLab.Verifications.Top50.Bits.jOf d W) <<<
        (LeanLab.Verifications.Top50.Bits.firstMul d (max lo (d * d)) - lo)) |||
        LeanLab.Verifications.Top50.Bits.wsieve lo W t
    rw [jOf_eq_size_m9v4 hd]

private lemma inline_eq_wpm_m9v4 (lo : ℕ) :
    (((List.foldr (fun d acc => (LeanLab.Verifications.Top50.Bits.rep d
        (Nat.size (1000000 / d)) <<<
        (LeanLab.Verifications.Top50.Bits.firstMul d (max lo (d * d)) - lo)) ||| acc) 0
      (LeanLab.Verifications.Top50.Bits.D (lo + 1000000))) % 2 ^ 1000000) ^^^
      (2 ^ 1000000 - 1)) = LeanLab.Verifications.Top50.Bits.wpm lo 1000000 := by
  have hds : ∀ d ∈ LeanLab.Verifications.Top50.Bits.D (lo + 1000000), 0 < 1000000 / d := by
    intro d hd
    unfold LeanLab.Verifications.Top50.Bits.D at hd
    rw [List.mem_filter] at hd
    obtain ⟨hmem, _⟩ := hd
    have hb := P10k_lt_m9v4 d hmem
    exact Nat.div_pos (by omega) hb.1
  unfold LeanLab.Verifications.Top50.Bits.wpm
  rw [← foldr_eq_wsieve_m9v4 lo 1000000
    (LeanLab.Verifications.Top50.Bits.D (lo + 1000000)) hds]

private theorem theta_K_from_digits_m9v4 (lo a K : ℕ) (ha : a = lo + 1000000)
    (hlo : 2 ≤ lo) (hhi : lo + 1000000 ≤ 10 ^ 8)
    (hdig : (∑ r ∈ Finset.range 80, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((60 / (j + 1) : ℕ) : ℤ) * (a : ℤ) ^ (4 - j) *
          ∑ s ∈ Finset.range (j + 2),
            ((j + 1).choose s : ℤ) * ((1000000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
              (-(80 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)) *
        (((((((LeanLab.Verifications.Top50.Bits.wpm lo 1000000) >>> r) &&&
            LeanLab.Verifications.Top50.Bits.rep 80 14) % (2 ^ 80 - 1) ^ 6) /
            (2 ^ 80 - 1) ^ u) % (2 ^ 80 - 1) : ℕ) : ℤ)) = (K : ℤ)) :
    (∑ p ∈ (Finset.Ico lo (lo + 1000000)).filter Nat.Prime,
        (60 * a ^ 4 * (a - p) + 30 * a ^ 3 * (a - p) ^ 2
          + 20 * a ^ 2 * (a - p) ^ 3 + 15 * a * (a - p) ^ 4 + 12 * (a - p) ^ 5)) = K := by
  classical
  let F : ℕ → ℕ := fun p => 60 * a ^ 4 * (a - p) + 30 * a ^ 3 * (a - p) ^ 2
          + 20 * a ^ 2 * (a - p) ^ 3 + 15 * a * (a - p) ^ 4 + 12 * (a - p) ^ 5
  let coef : ℕ → ℕ → ℤ := fun r u => ∑ j ∈ Finset.range 5,
        ((60 / (j + 1) : ℕ) : ℤ) * (a : ℤ) ^ (4 - j) *
          ∑ s ∈ Finset.range (j + 2),
            ((j + 1).choose s : ℤ) * ((1000000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
              (-(80 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
  let D : ℕ → ℕ → ℕ := fun r u => ∑ q ∈ Finset.range (2 ^ 14),
      if (LeanLab.Verifications.Top50.Bits.wpm lo 1000000).testBit (80 * q + r)
        then q.choose u else 0
  have hD : ∀ r < 80, ∀ u < 6,
      ((((((LeanLab.Verifications.Top50.Bits.wpm lo 1000000) >>> r) &&&
          LeanLab.Verifications.Top50.Bits.rep 80 14) % (2 ^ 80 - 1) ^ 6) /
          (2 ^ 80 - 1) ^ u) % (2 ^ 80 - 1) : ℕ) = D r u := by
    intro r hr u hu
    dsimp only [D]
    apply digit_extract_m9v4 (LeanLab.Verifications.Top50.Bits.wpm lo 1000000)
      r 80 14 6 u (by norm_num) hu (by norm_num)
    intro t ht
    have hle1 : (∑ q ∈ Finset.range (2 ^ 14),
        if (LeanLab.Verifications.Top50.Bits.wpm lo 1000000).testBit (80 * q + r)
          then q.choose t else 0)
        ≤ ∑ q ∈ Finset.range (2 ^ 14), q.choose t := by
      apply Finset.sum_le_sum
      intro q hq
      by_cases hb : (LeanLab.Verifications.Top50.Bits.wpm lo 1000000).testBit (80 * q + r)
      · rw [if_pos hb]
      · rw [if_neg hb]; exact Nat.zero_le _
    have hhs := sum_range_choose_m9v4 16384 t (by omega)
    have hnum := choose_16384_bound_m9v4 t ht
    calc (∑ q ∈ Finset.range (2 ^ 14),
          if (LeanLab.Verifications.Top50.Bits.wpm lo 1000000).testBit (80 * q + r)
            then q.choose t else 0)
        ≤ ∑ q ∈ Finset.range (2 ^ 14), q.choose t := hle1
      _ = Nat.choose 16384 (t + 1) := hhs
      _ < 2 ^ 80 - 1 := hnum
  have hdigC : (∑ r ∈ Finset.range 80, ∑ u ∈ Finset.range 6, coef r u *
        (((((((LeanLab.Verifications.Top50.Bits.wpm lo 1000000) >>> r) &&&
            LeanLab.Verifications.Top50.Bits.rep 80 14) % (2 ^ 80 - 1) ^ 6) /
            (2 ^ 80 - 1) ^ u) % (2 ^ 80 - 1) : ℕ) : ℤ)) = (K : ℤ) := by
    simpa only [coef] using hdig
  have hdigD : (∑ r ∈ Finset.range 80, ∑ u ∈ Finset.range 6,
        coef r u * (D r u : ℤ)) = (K : ℤ) := by
    rw [← hdigC]
    apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro u hu
    rw [hD r (Finset.mem_range.mp hr) u (Finset.mem_range.mp hu)]
  have hbitmap : (∑ p ∈ (Finset.Ico lo (lo + 1000000)).filter Nat.Prime, F p) =
      ∑ i ∈ Finset.range 1000000,
        if (LeanLab.Verifications.Top50.Bits.wpm lo 1000000).testBit i
          then F (lo + i) else 0 := by
    exact (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.bitmap_poly_sum_eq_z3v8
      lo 1000000 hlo hhi F).symm
  have hZ0 : (∑ p ∈ (Finset.Ico lo (lo + 1000000)).filter Nat.Prime, (F p : ℤ)) =
      (∑ i ∈ Finset.range 1000000,
        ((if (LeanLab.Verifications.Top50.Bits.wpm lo 1000000).testBit i
          then F (lo + i) else 0 : ℕ) : ℤ)) := by
    have hbZ : ((∑ p ∈ (Finset.Ico lo (lo + 1000000)).filter Nat.Prime, F p : ℕ) : ℤ) =
        ((∑ i ∈ Finset.range 1000000,
          (if (LeanLab.Verifications.Top50.Bits.wpm lo 1000000).testBit i
            then F (lo + i) else 0 : ℕ) : ℕ) : ℤ) := by
      rw [hbitmap]
    rw [Nat.cast_sum, Nat.cast_sum] at hbZ
    exact hbZ
  have hR : ∀ i : ℕ,
      ((if (LeanLab.Verifications.Top50.Bits.wpm lo 1000000).testBit i
          then F (lo + i) else 0 : ℕ) : ℤ)
      = if (LeanLab.Verifications.Top50.Bits.wpm lo 1000000).testBit i
          then (F (lo + i) : ℤ) else 0 := by
    intro i
    by_cases hb : (LeanLab.Verifications.Top50.Bits.wpm lo 1000000).testBit i <;>
      simp [hb]
  simp_rw [hR] at hZ0
  have hpart := sum_range_partition_m9v4 (M := ℤ)
    (fun i => if (LeanLab.Verifications.Top50.Bits.wpm lo 1000000).testBit i
      then (F (lo + i) : ℤ) else 0) 1000000 80 16384 (by norm_num) (by norm_num)
  rw [hpart] at hZ0
  have hdrop : ∀ r ∈ Finset.range 80, ∀ q ∈ Finset.range 16384,
      (if 80 * q + r < 1000000 then
        (if (LeanLab.Verifications.Top50.Bits.wpm lo 1000000).testBit (80 * q + r)
          then (F (lo + (80 * q + r)) : ℤ) else 0) else 0)
      = if (LeanLab.Verifications.Top50.Bits.wpm lo 1000000).testBit (80 * q + r)
          then (F (lo + (80 * q + r)) : ℤ) else 0 := by
    intro r hr q hq
    by_cases hltw : 80 * q + r < 1000000
    · rw [if_pos hltw]
    · rw [if_neg hltw]
      have hfalse := wpm_testBit_false_m9v4 lo 1000000 (80 * q + r)
        (le_of_not_gt hltw)
      simp [hfalse]
  rw [Finset.sum_congr rfl (fun r hr => Finset.sum_congr rfl
    (fun q hq => hdrop r hr q hq))] at hZ0
  have hpoly : ∀ r ∈ Finset.range 80, ∀ q ∈ Finset.range 16384,
      80 * q + r < 1000000 →
      ((F (lo + (80 * q + r)) : ℕ) : ℤ) =
        ∑ u ∈ Finset.range 6, coef r u * (q.choose u : ℤ) := by
    intro r hr q hq hltw
    dsimp only [F, coef]
    exact poly_choose_identity_m9v4 lo a q r ha hltw
  have hstep : ∀ r ∈ Finset.range 80, ∀ q ∈ Finset.range 16384,
      (if (LeanLab.Verifications.Top50.Bits.wpm lo 1000000).testBit (80 * q + r)
        then (F (lo + (80 * q + r)) : ℤ) else 0)
      = if (LeanLab.Verifications.Top50.Bits.wpm lo 1000000).testBit (80 * q + r)
        then (∑ u ∈ Finset.range 6, coef r u * (q.choose u : ℤ)) else 0 := by
    intro r hr q hq
    by_cases hb : (LeanLab.Verifications.Top50.Bits.wpm lo 1000000).testBit (80 * q + r)
    · rw [if_pos hb, if_pos hb]
      have hltw : 80 * q + r < 1000000 := by
        by_contra hge
        have hfalse := wpm_testBit_false_m9v4 lo 1000000 (80 * q + r)
          (le_of_not_gt hge)
        rw [hfalse] at hb
        simp at hb
      exact hpoly r hr q hq hltw
    · rw [if_neg hb, if_neg hb]
  rw [Finset.sum_congr rfl (fun r hr => Finset.sum_congr rfl
    (fun q hq => hstep r hr q hq))] at hZ0
  have hdist : (∑ r ∈ Finset.range 80, ∑ q ∈ Finset.range 16384,
      (if (LeanLab.Verifications.Top50.Bits.wpm lo 1000000).testBit (80 * q + r)
        then (∑ u ∈ Finset.range 6, coef r u * (q.choose u : ℤ)) else 0))
      = ∑ r ∈ Finset.range 80, ∑ q ∈ Finset.range 16384, ∑ u ∈ Finset.range 6,
          coef r u * (if (LeanLab.Verifications.Top50.Bits.wpm lo 1000000).testBit (80 * q + r)
            then (q.choose u : ℤ) else 0) := by
    apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro q hq
    by_cases hb : (LeanLab.Verifications.Top50.Bits.wpm lo 1000000).testBit (80 * q + r)
    · rw [if_pos hb]
      apply Finset.sum_congr rfl
      intro u hu
      rw [if_pos hb]
    · rw [if_neg hb]
      symm
      apply Finset.sum_eq_zero
      intro u hu
      rw [if_neg hb, mul_zero]
  have hswap : (∑ r ∈ Finset.range 80, ∑ q ∈ Finset.range 16384, ∑ u ∈ Finset.range 6,
        coef r u * (if (LeanLab.Verifications.Top50.Bits.wpm lo 1000000).testBit (80 * q + r)
          then (q.choose u : ℤ) else 0))
      = ∑ r ∈ Finset.range 80, ∑ u ∈ Finset.range 6, coef r u * (D r u : ℤ) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u hu
    have hDcast : ((D r u : ℕ) : ℤ) =
        ∑ q ∈ Finset.range (2 ^ 14),
          if (LeanLab.Verifications.Top50.Bits.wpm lo 1000000).testBit (80 * q + r)
            then (q.choose u : ℤ) else 0 := by
      dsimp only [D]
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro q hq
      by_cases hb : (LeanLab.Verifications.Top50.Bits.wpm lo 1000000).testBit (80 * q + r) <;>
        simp [hb]
    rw [hDcast, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    ring
  have hFinal : (∑ p ∈ (Finset.Ico lo (lo + 1000000)).filter Nat.Prime, (F p : ℤ)) =
      (K : ℤ) := by
    rw [hZ0, hdist, hswap]
    exact hdigD
  have hFinal' : ((∑ p ∈ (Finset.Ico lo (lo + 1000000)).filter Nat.Prime, F p : ℕ) : ℤ) =
      (K : ℤ) := by
    rw [Nat.cast_sum]
    exact hFinal
  exact Nat.cast_injective hFinal'


private lemma log_taylor5_m9v4 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 ≤ -(log (1 - x) + ∑ i ∈ Finset.range 5, x ^ (i + 1) / ((i : ℝ) + 1)) ∧
    -(log (1 - x) + ∑ i ∈ Finset.range 5, x ^ (i + 1) / ((i : ℝ) + 1))
      ≤ x ^ 6 / (6 * (1 - x)) := by
  have habs : |x| < 1 := by rwa [abs_of_nonneg hx0]
  have hS := Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hsplit := hS.summable.sum_add_tsum_nat_add 5
  rw [hS.tsum_eq] at hsplit
  set g : ℕ → ℝ := fun i => x ^ ((i + 5) + 1) / ((((i + 5 : ℕ) : ℝ) + 1)) with hg
  have hsplit' : (∑ i ∈ Finset.range 5, x ^ (i + 1) / ((i : ℝ) + 1)) + ∑' i, g i =
      -log (1 - x) := by
    simpa [g] using hsplit
  have htail : -(log (1 - x) + ∑ i ∈ Finset.range 5, x ^ (i + 1) / ((i : ℝ) + 1)) =
      ∑' i, g i := by
    linarith
  constructor
  · rw [htail]
    exact tsum_nonneg (fun i => by dsimp [g]; positivity)
  · rw [htail]
    have hle : ∀ i : ℕ, g i ≤ x ^ (i + 6) / 6 := by
      intro i
      dsimp [g]
      rw [show (i + 5) + 1 = i + 6 by ring]
      have hden1 : (6 : ℝ) ≤ ((i + 5 : ℕ) : ℝ) + 1 := by
        have h5 : (5 : ℝ) ≤ ((i + 5 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.le_add_left 5 i)
        linarith
      have hdenpos : (0 : ℝ) < ((i + 5 : ℕ) : ℝ) + 1 := by linarith
      rw [div_le_div_iff₀ hdenpos (by norm_num : (0 : ℝ) < 6)]
      nlinarith [pow_nonneg hx0 (i + 6)]
    have hgeo : HasSum (fun i : ℕ => x ^ (i + 6) / 6) (x ^ 6 / (6 * (1 - x))) := by
      have h1 := (hasSum_geometric_of_abs_lt_one habs).mul_left (x ^ 6 / 6)
      convert h1 using 2 with i
      · rw [pow_add]
        ring
      · have hxne : (1 : ℝ) - x ≠ 0 := by linarith
        field_simp
    have hb : Summable (fun i : ℕ => x ^ (i + 6) / 6) := hgeo.summable
    have hg_sum : Summable g :=
      hb.of_nonneg_of_le (fun i => by dsimp [g]; positivity) hle
    have htsum_le := Summable.tsum_le_tsum hle hg_sum hb
    rw [hgeo.tsum_eq] at htsum_le
    exact htsum_le

private lemma theta_window_bound_m9v4 {lo a C K : ℕ}
    (k : ℕ)
    (ha : a = lo + 1000000) (hlo : 30000000 ≤ lo)
    (hcard : ((Finset.Ico lo (lo + 1000000)).filter Nat.Prime).card = C)
    (hK : (∑ p ∈ (Finset.Ico lo (lo + 1000000)).filter Nat.Prime,
        (60 * a ^ 4 * (a - p) + 30 * a ^ 3 * (a - p) ^ 2
          + 20 * a ^ 2 * (a - p) ^ 3 + 15 * a * (a - p) ^ 4
          + 12 * (a - p) ^ 5)) = K)
    (hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 a 1 k : ℝ) / 1000000000000000 ≤ log (a : ℝ))
    (hloghi : log (a : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 a 1 k : ℝ) / 1000000000000000) :
    (C : ℝ) * ((LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 a 1 k : ℝ) / 1000000000000000)
        - (K : ℝ) / (60 * (a : ℝ) ^ 5)
        - (C : ℝ) * (((1000000 : ℝ) / (a : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (a : ℝ))))
      ≤ ∑ p ∈ (Finset.Ico lo (lo + 1000000)).filter Nat.Prime, log (p : ℝ) ∧
    ∑ p ∈ (Finset.Ico lo (lo + 1000000)).filter Nat.Prime, log (p : ℝ)
      ≤ (C : ℝ) * ((LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 a 1 k : ℝ) / 1000000000000000)
        - (K : ℝ) / (60 * (a : ℝ) ^ 5)
        + (C : ℝ) * (((1000000 : ℝ) / (a : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (a : ℝ)))) := by
  classical
  set S : Finset ℕ := (Finset.Ico lo (lo + 1000000)).filter Nat.Prime with hS
  have ha_val : 30000000 ≤ a := by omega
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have haR1 : (1000000 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 1000000 < a)
  set x0 : ℝ := (1000000 : ℝ) / (a : ℝ) with hx0
  have hx0nonneg : 0 ≤ x0 := by rw [hx0]; positivity
  have hx0lt : x0 < 1 := by
    rw [hx0, div_lt_one haR]
    exact haR1
  have herr_nonneg : 0 ≤ ((1000000 : ℝ) / (a : ℝ)) ^ 6 /
      (6 * (1 - (1000000 : ℝ) / (a : ℝ))) := by
    have h1 : 0 < 1 - (1000000 : ℝ) / (a : ℝ) := by rw [← hx0]; linarith
    positivity
  have hpoint : ∀ p ∈ S,
      log (p : ℝ) = log (a : ℝ) -
          (((60 * a ^ 4 * (a - p) + 30 * a ^ 3 * (a - p) ^ 2
          + 20 * a ^ 2 * (a - p) ^ 3 + 15 * a * (a - p) ^ 4
          + 12 * (a - p) ^ 5 : ℕ) : ℝ) / (60 * (a : ℝ) ^ 5))
        - (-(log (1 - ((a - p : ℕ) : ℝ) / (a : ℝ)) +
            ∑ i ∈ Finset.range 5, (((a - p : ℕ) : ℝ) / (a : ℝ)) ^ (i + 1) / ((i : ℝ) + 1))) ∧
      0 ≤ -(log (1 - ((a - p : ℕ) : ℝ) / (a : ℝ)) +
            ∑ i ∈ Finset.range 5, (((a - p : ℕ) : ℝ) / (a : ℝ)) ^ (i + 1) / ((i : ℝ) + 1)) ∧
      -(log (1 - ((a - p : ℕ) : ℝ) / (a : ℝ)) +
            ∑ i ∈ Finset.range 5, (((a - p : ℕ) : ℝ) / (a : ℝ)) ^ (i + 1) / ((i : ℝ) + 1))
        ≤ ((1000000 : ℝ) / (a : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (a : ℝ))) := by
    intro p hp
    rw [hS, Finset.mem_filter, Finset.mem_Ico] at hp
    obtain ⟨⟨hplo, hplt⟩, hprime⟩ := hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.pos
    have hpa_le : p ≤ a := by omega
    have hpa_lt : p < a := by omega
    have hd_le : a - p ≤ 1000000 := by omega
    set x : ℝ := ((a - p : ℕ) : ℝ) / (a : ℝ) with hx
    have hx0' : 0 ≤ x := by rw [hx]; positivity
    have hx_le : x ≤ x0 := by
      rw [hx, hx0]
      gcongr
      exact_mod_cast hd_le
    have hx_lt : x < 1 := lt_of_le_of_lt hx_le hx0lt
    have hsh := log_taylor5_m9v4 hx0' hx_lt
    have hquot : (1 : ℝ) - x = (p : ℝ) / (a : ℝ) := by
      rw [hx]
      rw [Nat.cast_sub hpa_le]
      field_simp
      ring
    have hlog_eq : log (p : ℝ) = log (a : ℝ) + log (1 - x) := by
      have h1x_pos : 0 < 1 - x := by rw [hquot]; positivity
      rw [← log_mul haR.ne' h1x_pos.ne']
      congr 1
      rw [hquot]
      field_simp
    have haRne : (a : ℝ) ≠ 0 := haR.ne'
    have hterm : ∀ i ∈ Finset.range 5,
        x ^ (i + 1) / ((i : ℝ) + 1) =
        (((60 / (i + 1) : ℕ) : ℝ) * (a : ℝ) ^ (4 - i) *
            ((a - p : ℕ) : ℝ) ^ (i + 1)) / (60 * (a : ℝ) ^ 5) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [hx]
      have hcast : ((a - p : ℕ) : ℝ) = (a : ℝ) - (p : ℝ) := Nat.cast_sub hpa_le
      interval_cases i <;>
        simp only [hcast, Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
          Nat.cast_one, Nat.cast_zero] <;>
        norm_num <;> field_simp [haRne] <;> ring
    have hpoly_eq : (∑ i ∈ Finset.range 5, x ^ (i + 1) / ((i : ℝ) + 1)) =
        (((60 * a ^ 4 * (a - p) + 30 * a ^ 3 * (a - p) ^ 2
          + 20 * a ^ 2 * (a - p) ^ 3 + 15 * a * (a - p) ^ 4
          + 12 * (a - p) ^ 5 : ℕ) : ℝ) / (60 * (a : ℝ) ^ 5)) := by
      calc (∑ i ∈ Finset.range 5, x ^ (i + 1) / ((i : ℝ) + 1))
          = ∑ i ∈ Finset.range 5, (((60 / (i + 1) : ℕ) : ℝ) * (a : ℝ) ^ (4 - i) *
              ((a - p : ℕ) : ℝ) ^ (i + 1)) / (60 * (a : ℝ) ^ 5) :=
              Finset.sum_congr rfl hterm
        _ = (∑ i ∈ Finset.range 5, (((60 / (i + 1) : ℕ) : ℝ) * (a : ℝ) ^ (4 - i) *
              ((a - p : ℕ) : ℝ) ^ (i + 1))) / (60 * (a : ℝ) ^ 5) := by
              rw [Finset.sum_div]
        _ = (((60 * a ^ 4 * (a - p) + 30 * a ^ 3 * (a - p) ^ 2
          + 20 * a ^ 2 * (a - p) ^ 3 + 15 * a * (a - p) ^ 4
          + 12 * (a - p) ^ 5 : ℕ) : ℝ) / (60 * (a : ℝ) ^ 5)) := by
              congr 1
              have hcast : ((a - p : ℕ) : ℝ) = (a : ℝ) - (p : ℝ) := Nat.cast_sub hpa_le
              simp only [Finset.sum_range_succ, Finset.sum_range_zero, hcast,
                Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
                Nat.cast_zero]
              norm_num
    have hbound_le : x ^ 6 / (6 * (1 - x)) ≤
        ((1000000 : ℝ) / (a : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (a : ℝ))) := by
      rw [← hx0]
      have hden : 0 < 6 * (1 - x) := by nlinarith
      have hden0 : 0 < 6 * (1 - x0) := by nlinarith
      rw [div_le_div_iff₀ hden hden0]
      have hpow : x ^ 6 ≤ x0 ^ 6 := pow_le_pow_left₀ hx0' hx_le 6
      have hA : x ^ 6 * (1 - x0) ≤ x0 ^ 6 * (1 - x0) :=
        mul_le_mul_of_nonneg_right hpow (by linarith)
      have hB : x0 ^ 6 * (1 - x0) ≤ x0 ^ 6 * (1 - x) :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hx0nonneg 6)
      nlinarith [hA, hB]
    exact ⟨by rw [hlog_eq, hpoly_eq]; ring, hsh.1, hsh.2.trans hbound_le⟩
  have hrem_nonneg : ∀ p ∈ S, 0 ≤ -(log (1 - ((a - p : ℕ) : ℝ) / (a : ℝ)) +
      ∑ i ∈ Finset.range 5, (((a - p : ℕ) : ℝ) / (a : ℝ)) ^ (i + 1) / ((i : ℝ) + 1)) :=
    fun p hp => (hpoint p hp).2.1
  have hrem_le : ∀ p ∈ S, -(log (1 - ((a - p : ℕ) : ℝ) / (a : ℝ)) +
      ∑ i ∈ Finset.range 5, (((a - p : ℕ) : ℝ) / (a : ℝ)) ^ (i + 1) / ((i : ℝ) + 1))
      ≤ ((1000000 : ℝ) / (a : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (a : ℝ))) :=
    fun p hp => (hpoint p hp).2.2
  have hsum_eq : (∑ p ∈ S, log (p : ℝ)) =
      (C : ℝ) * log (a : ℝ) - (K : ℝ) / (60 * (a : ℝ) ^ 5) -
        ∑ p ∈ S, (-(log (1 - ((a - p : ℕ) : ℝ) / (a : ℝ)) +
            ∑ i ∈ Finset.range 5,
              (((a - p : ℕ) : ℝ) / (a : ℝ)) ^ (i + 1) / ((i : ℝ) + 1))) := by
    calc (∑ p ∈ S, log (p : ℝ))
        = ∑ p ∈ S, (log (a : ℝ) -
            (((60 * a ^ 4 * (a - p) + 30 * a ^ 3 * (a - p) ^ 2
          + 20 * a ^ 2 * (a - p) ^ 3 + 15 * a * (a - p) ^ 4
          + 12 * (a - p) ^ 5 : ℕ) : ℝ) / (60 * (a : ℝ) ^ 5)) -
            (-(log (1 - ((a - p : ℕ) : ℝ) / (a : ℝ)) +
              ∑ i ∈ Finset.range 5,
                (((a - p : ℕ) : ℝ) / (a : ℝ)) ^ (i + 1) / ((i : ℝ) + 1)))) := by
          apply Finset.sum_congr rfl; intro p hp; exact (hpoint p hp).1
      _ = (∑ p ∈ S, log (a : ℝ)) -
            (∑ p ∈ S, (((60 * a ^ 4 * (a - p) + 30 * a ^ 3 * (a - p) ^ 2
          + 20 * a ^ 2 * (a - p) ^ 3 + 15 * a * (a - p) ^ 4
          + 12 * (a - p) ^ 5 : ℕ) : ℝ) / (60 * (a : ℝ) ^ 5))) -
            ∑ p ∈ S, (-(log (1 - ((a - p : ℕ) : ℝ) / (a : ℝ)) +
              ∑ i ∈ Finset.range 5,
                (((a - p : ℕ) : ℝ) / (a : ℝ)) ^ (i + 1) / ((i : ℝ) + 1))) := by
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      _ = (C : ℝ) * log (a : ℝ) - (K : ℝ) / (60 * (a : ℝ) ^ 5) -
            ∑ p ∈ S, (-(log (1 - ((a - p : ℕ) : ℝ) / (a : ℝ)) +
              ∑ i ∈ Finset.range 5,
                (((a - p : ℕ) : ℝ) / (a : ℝ)) ^ (i + 1) / ((i : ℝ) + 1))) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, ← Finset.sum_div]
          have hKs : (∑ p ∈ S, ((60 * a ^ 4 * (a - p) + 30 * a ^ 3 * (a - p) ^ 2
              + 20 * a ^ 2 * (a - p) ^ 3 + 15 * a * (a - p) ^ 4
              + 12 * (a - p) ^ 5 : ℕ) : ℝ)) = (K : ℝ) := by
            rw [← Nat.cast_sum, hK]
          rw [hKs]
  have hRsum_nonneg : 0 ≤ ∑ p ∈ S, (-(log (1 - ((a - p : ℕ) : ℝ) / (a : ℝ)) +
      ∑ i ∈ Finset.range 5, (((a - p : ℕ) : ℝ) / (a : ℝ)) ^ (i + 1) / ((i : ℝ) + 1))) :=
    Finset.sum_nonneg hrem_nonneg
  have hRsum_le : (∑ p ∈ S, (-(log (1 - ((a - p : ℕ) : ℝ) / (a : ℝ)) +
      ∑ i ∈ Finset.range 5, (((a - p : ℕ) : ℝ) / (a : ℝ)) ^ (i + 1) / ((i : ℝ) + 1))))
      ≤ (C : ℝ) * (((1000000 : ℝ) / (a : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (a : ℝ)))) := by
    calc (∑ p ∈ S, (-(log (1 - ((a - p : ℕ) : ℝ) / (a : ℝ)) +
        ∑ i ∈ Finset.range 5, (((a - p : ℕ) : ℝ) / (a : ℝ)) ^ (i + 1) / ((i : ℝ) + 1))))
        ≤ ∑ _p ∈ S, (((1000000 : ℝ) / (a : ℝ)) ^ 6 /
            (6 * (1 - (1000000 : ℝ) / (a : ℝ)))) := Finset.sum_le_sum hrem_le
      _ = (C : ℝ) * (((1000000 : ℝ) / (a : ℝ)) ^ 6 /
            (6 * (1 - (1000000 : ℝ) / (a : ℝ)))) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have hCnonneg : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
  constructor
  · have h1 : (C : ℝ) * ((LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 a 1 k : ℝ) / 1000000000000000) ≤ (C : ℝ) * log (a : ℝ) :=
      mul_le_mul_of_nonneg_left hloglo hCnonneg
    rw [hsum_eq]
    linarith [h1, hRsum_le]
  · have h1 : (C : ℝ) * log (a : ℝ) ≤ (C : ℝ) *
        ((LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 a 1 k : ℝ) / 1000000000000000) :=
      mul_le_mul_of_nonneg_left hloghi hCnonneg
    have hCerr : (0 : ℝ) ≤ (C : ℝ) * (((1000000 : ℝ) / (a : ℝ)) ^ 6 /
        (6 * (1 - (1000000 : ℝ) / (a : ℝ)))) := mul_nonneg hCnonneg herr_nonneg
    rw [hsum_eq]
    linarith [h1, hRsum_nonneg, hCerr]

private lemma block_sum_add_m9v4 (lo mid hi : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    (∑ p ∈ (Finset.Ico lo mid).filter Nat.Prime, log (p : ℝ)) +
    (∑ p ∈ (Finset.Ico mid hi).filter Nat.Prime, log (p : ℝ)) =
    ∑ p ∈ (Finset.Ico lo hi).filter Nat.Prime, log (p : ℝ) := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_Ico_consecutive _ h1 h2

private lemma block_sum_range_offset_m9v4 (off n : ℕ) :
    (∑ k ∈ Finset.range n, ∑ p ∈
        (Finset.Ico ((k + off) * 1000000) ((k + off + 1) * 1000000)).filter Nat.Prime,
        log (p : ℝ)) =
      ∑ p ∈ (Finset.Ico (off * 1000000) ((n + off) * 1000000)).filter Nat.Prime,
        log (p : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : off * 1000000 ≤ (n + off) * 1000000 :=
      Nat.mul_le_mul_right 1000000 (by omega)
    have h2 : (n + off) * 1000000 ≤ (n + off + 1) * 1000000 :=
      Nat.mul_le_mul_right 1000000 (by omega)
    have hstep := block_sum_add_m9v4 (off * 1000000) ((n + off) * 1000000)
      ((n + off + 1) * 1000000) h1 h2
    rw [show n + 1 + off = n + off + 1 by omega]
    exact hstep

private lemma theta_eq_blocksum_m9v4 :
    Chebyshev.theta (10 ^ 8) =
      ∑ p ∈ (Finset.Ico 0 100000000).filter Nat.Prime, log (p : ℝ) := by
  rw [Chebyshev.theta]
  have hfloor : ⌊(10 ^ 8 : ℝ)⌋₊ = 100000000 := by
    rw [show (10 ^ 8 : ℝ) = ((100000000 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]
  rw [hfloor]
  have hnotprime : ¬ Nat.Prime 100000000 := by
    intro hp
    have hd : 2 ∣ (100000000 : ℕ) := by decide
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> norm_num at h
  apply Finset.sum_congr
  · ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hp0, hpN⟩, hpp⟩
      have h2 := hpp.two_le
      have hpl : p < 100000000 := by
        refine lt_of_le_of_ne hpN ?_
        intro h; exact hnotprime (h ▸ hpp)
      exact ⟨⟨by omega, hpl⟩, hpp⟩
    · rintro ⟨⟨hp0, hpl⟩, hpp⟩
      have h2 := hpp.two_le
      exact ⟨⟨by omega, by omega⟩, hpp⟩
  · intro p hp
    rfl

section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

private theorem thetaBlock_30_m9v4 :
    (1001591.44709 : ℝ) ≤ ∑ p ∈ (Finset.Ico 30000000 31000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 30000000 31000000).filter Nat.Prime, log (p : ℝ)) ≤ 1001591.44714 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 31000000 1 24 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 31000000 1 24 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 31000000 1 24 = 17249497762449213 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 31000000 1 24 = 17249497762449638 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 31000000 1 24 : ℝ) / 1000000000000000 ≤ log (31000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (31000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 31000000 1 24 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 30000000 31000000 1630767127979530992465037637774910883141848 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 30000000) (a := 31000000) (C := 58120) (K := 1630767127979530992465037637774910883141848) 24 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_30) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (1001591.44709 : ℝ) ≤ (58120 : ℝ) * ((17249497762449213 : ℝ) / 1000000000000000) - (1630767127979530992465037637774910883141848 : ℝ) / (60 * (31000000 : ℝ) ^ 5) - (58120 : ℝ) * (((1000000 : ℝ) / (31000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (31000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (58120 : ℝ) * ((17249497762449638 : ℝ) / 1000000000000000) - (1630767127979530992465037637774910883141848 : ℝ) / (60 * (31000000 : ℝ) ^ 5) + (58120 : ℝ) * (((1000000 : ℝ) / (31000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (31000000 : ℝ)))) ≤ 1001591.44714 by norm_num)⟩

private theorem thetaBlock_31_m9v4 :
    (998566.03124 : ℝ) ≤ ∑ p ∈ (Finset.Ico 31000000 32000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 31000000 32000000).filter Nat.Prime, log (p : ℝ)) ≤ 998566.03129 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 32000000 1 24 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 32000000 1 24 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 32000000 1 24 = 17281246460763796 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 32000000 1 24 = 17281246460764221 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 32000000 1 24 : ℝ) / 1000000000000000 ≤ log (32000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (32000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 32000000 1 24 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 31000000 32000000 1836378452452622194167958041096562045455864 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 31000000) (a := 32000000) (C := 57836) (K := 1836378452452622194167958041096562045455864) 24 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_31) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (998566.03124 : ℝ) ≤ (57836 : ℝ) * ((17281246460763796 : ℝ) / 1000000000000000) - (1836378452452622194167958041096562045455864 : ℝ) / (60 * (32000000 : ℝ) ^ 5) - (57836 : ℝ) * (((1000000 : ℝ) / (32000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (32000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (57836 : ℝ) * ((17281246460764221 : ℝ) / 1000000000000000) - (1836378452452622194167958041096562045455864 : ℝ) / (60 * (32000000 : ℝ) ^ 5) + (57836 : ℝ) * (((1000000 : ℝ) / (32000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (32000000 : ℝ)))) ≤ 998566.03129 by norm_num)⟩

private theorem thetaBlock_32_m9v4 :
    (1000649.58172 : ℝ) ≤ ∑ p ∈ (Finset.Ico 32000000 33000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 32000000 33000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000649.58177 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 33000000 1 24 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 33000000 1 24 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 33000000 1 24 = 17312018119430547 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 33000000 1 24 = 17312018119430972 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 33000000 1 24 : ℝ) / 1000000000000000 ≤ log (33000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (33000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 33000000 1 24 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 32000000 33000000 2078771498277069945336535380911951838728952 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 32000000) (a := 33000000) (C := 57852) (K := 2078771498277069945336535380911951838728952) 24 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_32) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (1000649.58172 : ℝ) ≤ (57852 : ℝ) * ((17312018119430547 : ℝ) / 1000000000000000) - (2078771498277069945336535380911951838728952 : ℝ) / (60 * (33000000 : ℝ) ^ 5) - (57852 : ℝ) * (((1000000 : ℝ) / (33000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (33000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (57852 : ℝ) * ((17312018119430972 : ℝ) / 1000000000000000) - (2078771498277069945336535380911951838728952 : ℝ) / (60 * (33000000 : ℝ) ^ 5) + (57852 : ℝ) * (((1000000 : ℝ) / (33000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (33000000 : ℝ)))) ≤ 1000649.58177 by norm_num)⟩

private theorem thetaBlock_33_m9v4 :
    (999976.35983 : ℝ) ≤ ∑ p ∈ (Finset.Ico 33000000 34000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 33000000 34000000).filter Nat.Prime, log (p : ℝ)) ≤ 999976.35988 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 34000000 1 25 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 34000000 1 25 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 34000000 1 25 = 17341871082580225 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 34000000 1 25 = 17341871082580667 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 34000000 1 25 : ℝ) / 1000000000000000 ≤ log (34000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (34000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 34000000 1 25 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 33000000 34000000 2338208878388036324967037690510318120614672 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 33000000) (a := 34000000) (C := 57712) (K := 2338208878388036324967037690510318120614672) 25 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_33) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (999976.35983 : ℝ) ≤ (57712 : ℝ) * ((17341871082580225 : ℝ) / 1000000000000000) - (2338208878388036324967037690510318120614672 : ℝ) / (60 * (34000000 : ℝ) ^ 5) - (57712 : ℝ) * (((1000000 : ℝ) / (34000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (34000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (57712 : ℝ) * ((17341871082580667 : ℝ) / 1000000000000000) - (2338208878388036324967037690510318120614672 : ℝ) / (60 * (34000000 : ℝ) ^ 5) + (57712 : ℝ) * (((1000000 : ℝ) / (34000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (34000000 : ℝ)))) ≤ 999976.35988 by norm_num)⟩

private theorem thetaBlock_34_m9v4 :
    (996191.54945 : ℝ) ≤ ∑ p ∈ (Finset.Ico 34000000 35000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 34000000 35000000).filter Nat.Prime, log (p : ℝ)) ≤ 996191.54950 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 35000000 1 25 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 35000000 1 25 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 35000000 1 25 = 17370858619453477 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 35000000 1 25 = 17370858619453919 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 35000000 1 25 : ℝ) / 1000000000000000 ≤ log (35000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (35000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 35000000 1 25 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 34000000 35000000 2603777788909506321960202978171902538203656 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 34000000) (a := 35000000) (C := 57396) (K := 2603777788909506321960202978171902538203656) 25 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_34) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (996191.54945 : ℝ) ≤ (57396 : ℝ) * ((17370858619453477 : ℝ) / 1000000000000000) - (2603777788909506321960202978171902538203656 : ℝ) / (60 * (35000000 : ℝ) ^ 5) - (57396 : ℝ) * (((1000000 : ℝ) / (35000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (35000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (57396 : ℝ) * ((17370858619453919 : ℝ) / 1000000000000000) - (2603777788909506321960202978171902538203656 : ℝ) / (60 * (35000000 : ℝ) ^ 5) + (57396 : ℝ) * (((1000000 : ℝ) / (35000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (35000000 : ℝ)))) ≤ 996191.54950 by norm_num)⟩

private theorem thetaBlock_35_m9v4 :
    (999412.13452 : ℝ) ≤ ∑ p ∈ (Finset.Ico 35000000 36000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 35000000 36000000).filter Nat.Prime, log (p : ℝ)) ≤ 999412.13457 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 36000000 1 25 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 36000000 1 25 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 36000000 1 25 = 17399029496420174 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 36000000 1 25 = 17399029496420616 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 36000000 1 25 : ℝ) / 1000000000000000 ≤ log (36000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (36000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 36000000 1 25 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 35000000 36000000 2923687559708602081021126957795838448245196 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 35000000) (a := 36000000) (C := 57487) (K := 2923687559708602081021126957795838448245196) 25 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_35) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (999412.13452 : ℝ) ≤ (57487 : ℝ) * ((17399029496420174 : ℝ) / 1000000000000000) - (2923687559708602081021126957795838448245196 : ℝ) / (60 * (36000000 : ℝ) ^ 5) - (57487 : ℝ) * (((1000000 : ℝ) / (36000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (36000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (57487 : ℝ) * ((17399029496420616 : ℝ) / 1000000000000000) - (2923687559708602081021126957795838448245196 : ℝ) / (60 * (36000000 : ℝ) ^ 5) + (57487 : ℝ) * (((1000000 : ℝ) / (36000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (36000000 : ℝ)))) ≤ 999412.13457 by norm_num)⟩

private theorem thetaBlock_36_m9v4 :
    (998813.88235 : ℝ) ≤ ∑ p ∈ (Finset.Ico 36000000 37000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 36000000 37000000).filter Nat.Prime, log (p : ℝ)) ≤ 998813.88240 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 37000000 1 25 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 37000000 1 25 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 37000000 1 25 = 17426428470608288 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 37000000 1 25 = 17426428470608730 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 37000000 1 25 : ℝ) / 1000000000000000 ≤ log (37000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (37000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 37000000 1 25 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 36000000 37000000 3259780901084848729915150788605766500599284 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 36000000) (a := 37000000) (C := 57361) (K := 3259780901084848729915150788605766500599284) 25 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_36) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (998813.88235 : ℝ) ≤ (57361 : ℝ) * ((17426428470608288 : ℝ) / 1000000000000000) - (3259780901084848729915150788605766500599284 : ℝ) / (60 * (37000000 : ℝ) ^ 5) - (57361 : ℝ) * (((1000000 : ℝ) / (37000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (37000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (57361 : ℝ) * ((17426428470608730 : ℝ) / 1000000000000000) - (3259780901084848729915150788605766500599284 : ℝ) / (60 * (37000000 : ℝ) ^ 5) + (57361 : ℝ) * (((1000000 : ℝ) / (37000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (37000000 : ℝ)))) ≤ 998813.88240 by norm_num)⟩

private theorem thetaBlock_37_m9v4 :
    (1000050.14319 : ℝ) ≤ ∑ p ∈ (Finset.Ico 37000000 38000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 37000000 38000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000050.14324 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 38000000 1 25 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 38000000 1 25 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 38000000 1 25 = 17453096717690449 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 38000000 1 25 = 17453096717690891 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 38000000 1 25 : ℝ) / 1000000000000000 ≤ log (38000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (38000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 38000000 1 25 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 37000000 38000000 3626348988674364971751651196893031580977708 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 37000000) (a := 38000000) (C := 57343) (K := 3626348988674364971751651196893031580977708) 25 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_37) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (1000050.14319 : ℝ) ≤ (57343 : ℝ) * ((17453096717690449 : ℝ) / 1000000000000000) - (3626348988674364971751651196893031580977708 : ℝ) / (60 * (38000000 : ℝ) ^ 5) - (57343 : ℝ) * (((1000000 : ℝ) / (38000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (38000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (57343 : ℝ) * ((17453096717690891 : ℝ) / 1000000000000000) - (3626348988674364971751651196893031580977708 : ℝ) / (60 * (38000000 : ℝ) ^ 5) + (57343 : ℝ) * (((1000000 : ℝ) / (38000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (38000000 : ℝ)))) ≤ 1000050.14324 by norm_num)⟩

private theorem thetaBlock_38_m9v4 :
    (1003184.37073 : ℝ) ≤ ∑ p ∈ (Finset.Ico 38000000 39000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 38000000 39000000).filter Nat.Prime, log (p : ℝ)) ≤ 1003184.37078 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 39000000 1 25 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 39000000 1 25 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 39000000 1 25 = 17479072204093709 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 39000000 1 25 = 17479072204094151 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 39000000 1 25 : ℝ) / 1000000000000000 ≤ log (39000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (39000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 39000000 1 25 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 38000000 39000000 4025553071908842606633144682557766435552416 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 38000000) (a := 39000000) (C := 57436) (K := 4025553071908842606633144682557766435552416) 25 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_38) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (1003184.37073 : ℝ) ≤ (57436 : ℝ) * ((17479072204093709 : ℝ) / 1000000000000000) - (4025553071908842606633144682557766435552416 : ℝ) / (60 * (39000000 : ℝ) ^ 5) - (57436 : ℝ) * (((1000000 : ℝ) / (39000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (39000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (57436 : ℝ) * ((17479072204094151 : ℝ) / 1000000000000000) - (4025553071908842606633144682557766435552416 : ℝ) / (60 * (39000000 : ℝ) ^ 5) + (57436 : ℝ) * (((1000000 : ℝ) / (39000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (39000000 : ℝ)))) ≤ 1003184.37078 by norm_num)⟩

private theorem thetaBlock_39_m9v4 :
    (1001438.27369 : ℝ) ≤ ∑ p ∈ (Finset.Ico 39000000 40000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 39000000 40000000).filter Nat.Prime, log (p : ℝ)) ≤ 1001438.27374 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 40000000 1 25 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 40000000 1 25 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 40000000 1 25 = 17504390012077998 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 40000000 1 25 = 17504390012078440 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 40000000 1 25 : ℝ) / 1000000000000000 ≤ log (40000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (40000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 40000000 1 25 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 39000000 40000000 4442500628428458982178244601754198344801528 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 39000000) (a := 40000000) (C := 57252) (K := 4442500628428458982178244601754198344801528) 25 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_39) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (1001438.27369 : ℝ) ≤ (57252 : ℝ) * ((17504390012077998 : ℝ) / 1000000000000000) - (4442500628428458982178244601754198344801528 : ℝ) / (60 * (40000000 : ℝ) ^ 5) - (57252 : ℝ) * (((1000000 : ℝ) / (40000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (40000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (57252 : ℝ) * ((17504390012078440 : ℝ) / 1000000000000000) - (4442500628428458982178244601754198344801528 : ℝ) / (60 * (40000000 : ℝ) ^ 5) + (57252 : ℝ) * (((1000000 : ℝ) / (40000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (40000000 : ℝ)))) ≤ 1001438.27374 by norm_num)⟩

private theorem thetaBlock_40_m9v4 :
    (1000243.08664 : ℝ) ≤ ∑ p ∈ (Finset.Ico 40000000 41000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 40000000 41000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000243.08669 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 41000000 1 25 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 41000000 1 25 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 41000000 1 25 = 17529082624668372 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 41000000 1 25 = 17529082624668814 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 41000000 1 25 : ℝ) / 1000000000000000 ≤ log (41000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (41000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 41000000 1 25 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 40000000 41000000 4883960104800373763203088711416492554190056 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 40000000) (a := 41000000) (C := 57102) (K := 4883960104800373763203088711416492554190056) 25 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_40) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (1000243.08664 : ℝ) ≤ (57102 : ℝ) * ((17529082624668372 : ℝ) / 1000000000000000) - (4883960104800373763203088711416492554190056 : ℝ) / (60 * (41000000 : ℝ) ^ 5) - (57102 : ℝ) * (((1000000 : ℝ) / (41000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (41000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (57102 : ℝ) * ((17529082624668814 : ℝ) / 1000000000000000) - (4883960104800373763203088711416492554190056 : ℝ) / (60 * (41000000 : ℝ) ^ 5) + (57102 : ℝ) * (((1000000 : ℝ) / (41000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (41000000 : ℝ)))) ≤ 1000243.08669 by norm_num)⟩

private theorem thetaBlock_41_m9v4 :
    (997460.75965 : ℝ) ≤ ∑ p ∈ (Finset.Ico 41000000 42000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 41000000 42000000).filter Nat.Prime, log (p : ℝ)) ≤ 997460.75970 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 42000000 1 25 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 42000000 1 25 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 42000000 1 25 = 17553180176247431 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 42000000 1 25 = 17553180176247873 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 42000000 1 25 : ℝ) / 1000000000000000 ≤ log (42000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (42000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 42000000 1 25 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 41000000 42000000 5357905594115654291995057890928276466283960 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 41000000) (a := 42000000) (C := 56864) (K := 5357905594115654291995057890928276466283960) 25 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_41) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (997460.75965 : ℝ) ≤ (56864 : ℝ) * ((17553180176247431 : ℝ) / 1000000000000000) - (5357905594115654291995057890928276466283960 : ℝ) / (60 * (42000000 : ℝ) ^ 5) - (56864 : ℝ) * (((1000000 : ℝ) / (42000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (42000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (56864 : ℝ) * ((17553180176247873 : ℝ) / 1000000000000000) - (5357905594115654291995057890928276466283960 : ℝ) / (60 * (42000000 : ℝ) ^ 5) + (56864 : ℝ) * (((1000000 : ℝ) / (42000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (42000000 : ℝ)))) ≤ 997460.75970 by norm_num)⟩

private theorem thetaBlock_42_m9v4 :
    (999710.05363 : ℝ) ≤ ∑ p ∈ (Finset.Ico 42000000 43000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 42000000 43000000).filter Nat.Prime, log (p : ℝ)) ≤ 999710.05368 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 43000000 1 25 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 43000000 1 25 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 43000000 1 25 = 17576710673657626 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 43000000 1 25 = 17576710673658068 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 43000000 1 25 : ℝ) / 1000000000000000 ≤ log (43000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (43000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 43000000 1 25 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 42000000 43000000 5895929503892030136748783250694072345159332 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 42000000) (a := 43000000) (C := 56915) (K := 5895929503892030136748783250694072345159332) 25 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_42) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (999710.05363 : ℝ) ≤ (56915 : ℝ) * ((17576710673657626 : ℝ) / 1000000000000000) - (5895929503892030136748783250694072345159332 : ℝ) / (60 * (43000000 : ℝ) ^ 5) - (56915 : ℝ) * (((1000000 : ℝ) / (43000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (43000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (56915 : ℝ) * ((17576710673658068 : ℝ) / 1000000000000000) - (5895929503892030136748783250694072345159332 : ℝ) / (60 * (43000000 : ℝ) ^ 5) + (56915 : ℝ) * (((1000000 : ℝ) / (43000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (43000000 : ℝ)))) ≤ 999710.05368 by norm_num)⟩

private theorem thetaBlock_43_m9v4 :
    (999874.46542 : ℝ) ≤ ∑ p ∈ (Finset.Ico 43000000 44000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 43000000 44000000).filter Nat.Prime, log (p : ℝ)) ≤ 999874.46547 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 44000000 1 25 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 44000000 1 25 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 44000000 1 25 = 17599700191882323 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 44000000 1 25 = 17599700191882765 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 44000000 1 25 : ℝ) / 1000000000000000 ≤ log (44000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (44000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 44000000 1 25 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 43000000 44000000 6440546822222578112974648413151679504296900 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 43000000) (a := 44000000) (C := 56849) (K := 6440546822222578112974648413151679504296900) 25 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_43) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (999874.46542 : ℝ) ≤ (56849 : ℝ) * ((17599700191882323 : ℝ) / 1000000000000000) - (6440546822222578112974648413151679504296900 : ℝ) / (60 * (44000000 : ℝ) ^ 5) - (56849 : ℝ) * (((1000000 : ℝ) / (44000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (44000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (56849 : ℝ) * ((17599700191882765 : ℝ) / 1000000000000000) - (6440546822222578112974648413151679504296900 : ℝ) / (60 * (44000000 : ℝ) ^ 5) + (56849 : ℝ) * (((1000000 : ℝ) / (44000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (44000000 : ℝ)))) ≤ 999874.46547 by norm_num)⟩

private theorem thetaBlock_44_m9v4 :
    (999881.08677 : ℝ) ≤ ∑ p ∈ (Finset.Ico 44000000 45000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 44000000 45000000).filter Nat.Prime, log (p : ℝ)) ≤ 999881.08682 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 45000000 1 25 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 45000000 1 25 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 45000000 1 25 = 17622173047734381 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 45000000 1 25 = 17622173047734823 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 45000000 1 25 : ℝ) / 1000000000000000 ≤ log (45000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (45000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 45000000 1 25 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 44000000 45000000 7035062708159826730706914444935194297306856 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 44000000) (a := 45000000) (C := 56776) (K := 7035062708159826730706914444935194297306856) 25 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_44) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (999881.08677 : ℝ) ≤ (56776 : ℝ) * ((17622173047734381 : ℝ) / 1000000000000000) - (7035062708159826730706914444935194297306856 : ℝ) / (60 * (45000000 : ℝ) ^ 5) - (56776 : ℝ) * (((1000000 : ℝ) / (45000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (45000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (56776 : ℝ) * ((17622173047734823 : ℝ) / 1000000000000000) - (7035062708159826730706914444935194297306856 : ℝ) / (60 * (45000000 : ℝ) ^ 5) + (56776 : ℝ) * (((1000000 : ℝ) / (45000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (45000000 : ℝ)))) ≤ 999881.08682 by norm_num)⟩

private theorem thetaBlock_45_m9v4 :
    (1003204.84786 : ℝ) ≤ ∑ p ∈ (Finset.Ico 45000000 46000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 45000000 46000000).filter Nat.Prime, log (p : ℝ)) ≤ 1003204.84791 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 46000000 1 25 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 46000000 1 25 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 46000000 1 25 = 17644151954453156 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 46000000 1 25 = 17644151954453598 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 46000000 1 25 : ℝ) / 1000000000000000 ≤ log (46000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (46000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 46000000 1 25 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 45000000 46000000 7709885293853893667387335613790873331953428 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 45000000) (a := 46000000) (C := 56893) (K := 7709885293853893667387335613790873331953428) 25 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_45) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (1003204.84786 : ℝ) ≤ (56893 : ℝ) * ((17644151954453156 : ℝ) / 1000000000000000) - (7709885293853893667387335613790873331953428 : ℝ) / (60 * (46000000 : ℝ) ^ 5) - (56893 : ℝ) * (((1000000 : ℝ) / (46000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (46000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (56893 : ℝ) * ((17644151954453598 : ℝ) / 1000000000000000) - (7709885293853893667387335613790873331953428 : ℝ) / (60 * (46000000 : ℝ) ^ 5) + (56893 : ℝ) * (((1000000 : ℝ) / (46000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (46000000 : ℝ)))) ≤ 1003204.84791 by norm_num)⟩

private theorem thetaBlock_46_m9v4 :
    (999976.51963 : ℝ) ≤ ∑ p ∈ (Finset.Ico 46000000 47000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 46000000 47000000).filter Nat.Prime, log (p : ℝ)) ≤ 999976.51968 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 47000000 1 25 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 47000000 1 25 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 47000000 1 25 = 17665658159674121 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 47000000 1 25 = 17665658159674563 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 47000000 1 25 : ℝ) / 1000000000000000 ≤ log (47000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (47000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 47000000 1 25 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 46000000 47000000 8343917787083887716082807289531156448397984 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 46000000) (a := 47000000) (C := 56640) (K := 8343917787083887716082807289531156448397984) 25 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_46) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (999976.51963 : ℝ) ≤ (56640 : ℝ) * ((17665658159674121 : ℝ) / 1000000000000000) - (8343917787083887716082807289531156448397984 : ℝ) / (60 * (47000000 : ℝ) ^ 5) - (56640 : ℝ) * (((1000000 : ℝ) / (47000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (47000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (56640 : ℝ) * ((17665658159674563 : ℝ) / 1000000000000000) - (8343917787083887716082807289531156448397984 : ℝ) / (60 * (47000000 : ℝ) ^ 5) + (56640 : ℝ) * (((1000000 : ℝ) / (47000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (47000000 : ℝ)))) ≤ 999976.51968 by norm_num)⟩

private theorem thetaBlock_47_m9v4 :
    (997840.25991 : ℝ) ≤ ∑ p ∈ (Finset.Ico 47000000 48000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 47000000 48000000).filter Nat.Prime, log (p : ℝ)) ≤ 997840.25996 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 48000000 1 25 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 48000000 1 25 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 48000000 1 25 = 17686711568871952 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 48000000 1 25 = 17686711568872394 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 48000000 1 25 : ℝ) / 1000000000000000 ≤ log (48000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (48000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 48000000 1 25 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 47000000 48000000 9055144487026425243208884217068866752739196 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 47000000) (a := 48000000) (C := 56451) (K := 9055144487026425243208884217068866752739196) 25 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_47) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (997840.25991 : ℝ) ≤ (56451 : ℝ) * ((17686711568871952 : ℝ) / 1000000000000000) - (9055144487026425243208884217068866752739196 : ℝ) / (60 * (48000000 : ℝ) ^ 5) - (56451 : ℝ) * (((1000000 : ℝ) / (48000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (48000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (56451 : ℝ) * ((17686711568872394 : ℝ) / 1000000000000000) - (9055144487026425243208884217068866752739196 : ℝ) / (60 * (48000000 : ℝ) ^ 5) + (56451 : ℝ) * (((1000000 : ℝ) / (48000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (48000000 : ℝ)))) ≤ 997840.25996 by norm_num)⟩

private theorem thetaBlock_48_m9v4 :
    (997884.10899 : ℝ) ≤ ∑ p ∈ (Finset.Ico 48000000 49000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 48000000 49000000).filter Nat.Prime, log (p : ℝ)) ≤ 997884.10904 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 49000000 1 25 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 49000000 1 25 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 49000000 1 25 = 17707330856074688 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 49000000 1 25 = 17707330856075130 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 49000000 1 25 : ℝ) / 1000000000000000 ≤ log (49000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (49000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 49000000 1 25 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 48000000 49000000 9815833529846555141714541519422238982818100 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 48000000) (a := 49000000) (C := 56387) (K := 9815833529846555141714541519422238982818100) 25 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_48) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (997884.10899 : ℝ) ≤ (56387 : ℝ) * ((17707330856074688 : ℝ) / 1000000000000000) - (9815833529846555141714541519422238982818100 : ℝ) / (60 * (49000000 : ℝ) ^ 5) - (56387 : ℝ) * (((1000000 : ℝ) / (49000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (49000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (56387 : ℝ) * ((17707330856075130 : ℝ) / 1000000000000000) - (9815833529846555141714541519422238982818100 : ℝ) / (60 * (49000000 : ℝ) ^ 5) + (56387 : ℝ) * (((1000000 : ℝ) / (49000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (49000000 : ℝ)))) ≤ 997884.10904 by norm_num)⟩

private theorem thetaBlock_49_m9v4 :
    (1002861.65878 : ℝ) ≤ ∑ p ∈ (Finset.Ico 49000000 50000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 49000000 50000000).filter Nat.Prime, log (p : ℝ)) ≤ 1002861.65883 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 50000000 1 25 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 50000000 1 25 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 50000000 1 25 = 17727533563392208 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 50000000 1 25 = 17727533563392650 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 50000000 1 25 : ℝ) / 1000000000000000 ≤ log (50000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (50000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 50000000 1 25 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 49000000 50000000 10686065301400137402089023229279328967148852 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 49000000) (a := 50000000) (C := 56603) (K := 10686065301400137402089023229279328967148852) 25 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_49) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (1002861.65878 : ℝ) ≤ (56603 : ℝ) * ((17727533563392208 : ℝ) / 1000000000000000) - (10686065301400137402089023229279328967148852 : ℝ) / (60 * (50000000 : ℝ) ^ 5) - (56603 : ℝ) * (((1000000 : ℝ) / (50000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (50000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (56603 : ℝ) * ((17727533563392650 : ℝ) / 1000000000000000) - (10686065301400137402089023229279328967148852 : ℝ) / (60 * (50000000 : ℝ) ^ 5) + (56603 : ℝ) * (((1000000 : ℝ) / (50000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (50000000 : ℝ)))) ≤ 1002861.65883 by norm_num)⟩

private theorem thetaBlock_50_m9v4 :
    (999683.81533 : ℝ) ≤ ∑ p ∈ (Finset.Ico 50000000 51000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 50000000 51000000).filter Nat.Prime, log (p : ℝ)) ≤ 999683.81538 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 51000000 1 25 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 51000000 1 25 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 51000000 1 25 = 17747336190688386 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 51000000 1 25 = 17747336190688828 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 51000000 1 25 : ℝ) / 1000000000000000 ≤ log (51000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (51000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 51000000 1 25 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 50000000 51000000 11511126072488182923522464494335670370578344 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 50000000) (a := 51000000) (C := 56360) (K := 11511126072488182923522464494335670370578344) 25 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_50) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (999683.81533 : ℝ) ≤ (56360 : ℝ) * ((17747336190688386 : ℝ) / 1000000000000000) - (11511126072488182923522464494335670370578344 : ℝ) / (60 * (51000000 : ℝ) ^ 5) - (56360 : ℝ) * (((1000000 : ℝ) / (51000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (51000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (56360 : ℝ) * ((17747336190688828 : ℝ) / 1000000000000000) - (11511126072488182923522464494335670370578344 : ℝ) / (60 * (51000000 : ℝ) ^ 5) + (56360 : ℝ) * (((1000000 : ℝ) / (51000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (51000000 : ℝ)))) ≤ 999683.81538 by norm_num)⟩

private theorem thetaBlock_51_m9v4 :
    (1000594.07465 : ℝ) ≤ ∑ p ∈ (Finset.Ico 51000000 52000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 51000000 52000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000594.07470 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 52000000 1 25 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 52000000 1 25 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 52000000 1 25 = 17766754276545486 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 52000000 1 25 = 17766754276545928 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 52000000 1 25 : ℝ) / 1000000000000000 ≤ log (52000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (52000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 52000000 1 25 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 51000000 52000000 12427243868681975374046529899190150664320924 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 51000000) (a := 52000000) (C := 56349) (K := 12427243868681975374046529899190150664320924) 25 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_51) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (1000594.07465 : ℝ) ≤ (56349 : ℝ) * ((17766754276545486 : ℝ) / 1000000000000000) - (12427243868681975374046529899190150664320924 : ℝ) / (60 * (52000000 : ℝ) ^ 5) - (56349 : ℝ) * (((1000000 : ℝ) / (52000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (52000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (56349 : ℝ) * ((17766754276545928 : ℝ) / 1000000000000000) - (12427243868681975374046529899190150664320924 : ℝ) / (60 * (52000000 : ℝ) ^ 5) + (56349 : ℝ) * (((1000000 : ℝ) / (52000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (52000000 : ℝ)))) ≤ 1000594.07470 by norm_num)⟩

private theorem thetaBlock_52_m9v4 :
    (999188.74788 : ℝ) ≤ ∑ p ∈ (Finset.Ico 52000000 53000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 52000000 53000000).filter Nat.Prime, log (p : ℝ)) ≤ 999188.74793 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 53000000 1 25 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 53000000 1 25 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 53000000 1 25 = 17785802471516184 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 53000000 1 25 = 17785802471516626 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 53000000 1 25 : ℝ) / 1000000000000000 ≤ log (53000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (53000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 53000000 1 25 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 52000000 53000000 13384511030238614698039745925028418575013868 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 52000000) (a := 53000000) (C := 56209) (K := 13384511030238614698039745925028418575013868) 25 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_52) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (999188.74788 : ℝ) ≤ (56209 : ℝ) * ((17785802471516184 : ℝ) / 1000000000000000) - (13384511030238614698039745925028418575013868 : ℝ) / (60 * (53000000 : ℝ) ^ 5) - (56209 : ℝ) * (((1000000 : ℝ) / (53000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (53000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (56209 : ℝ) * ((17785802471516626 : ℝ) / 1000000000000000) - (13384511030238614698039745925028418575013868 : ℝ) / (60 * (53000000 : ℝ) ^ 5) + (56209 : ℝ) * (((1000000 : ℝ) / (53000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (53000000 : ℝ)))) ≤ 999188.74793 by norm_num)⟩

private theorem thetaBlock_53_m9v4 :
    (999216.99760 : ℝ) ≤ ∑ p ∈ (Finset.Ico 53000000 54000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 53000000 54000000).filter Nat.Prime, log (p : ℝ)) ≤ 999216.99765 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 54000000 1 25 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 54000000 1 25 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 54000000 1 25 = 17804494604528336 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 54000000 1 25 = 17804494604528778 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 54000000 1 25 : ℝ) / 1000000000000000 ≤ log (54000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (54000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 54000000 1 25 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 53000000 54000000 14413527562856694116536609196871173573232516 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 53000000) (a := 54000000) (C := 56151) (K := 14413527562856694116536609196871173573232516) 25 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_53) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (999216.99760 : ℝ) ≤ (56151 : ℝ) * ((17804494604528336 : ℝ) / 1000000000000000) - (14413527562856694116536609196871173573232516 : ℝ) / (60 * (54000000 : ℝ) ^ 5) - (56151 : ℝ) * (((1000000 : ℝ) / (54000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (54000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (56151 : ℝ) * ((17804494604528778 : ℝ) / 1000000000000000) - (14413527562856694116536609196871173573232516 : ℝ) / (60 * (54000000 : ℝ) ^ 5) + (56151 : ℝ) * (((1000000 : ℝ) / (54000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (54000000 : ℝ)))) ≤ 999216.99765 by norm_num)⟩

private theorem thetaBlock_54_m9v4 :
    (997513.91505 : ℝ) ≤ ∑ p ∈ (Finset.Ico 54000000 55000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 54000000 55000000).filter Nat.Prime, log (p : ℝ)) ≤ 997513.91510 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 55000000 1 25 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 55000000 1 25 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 55000000 1 25 = 17822843743196532 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 55000000 1 25 = 17822843743196974 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 55000000 1 25 : ℝ) / 1000000000000000 ≤ log (55000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (55000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 55000000 1 25 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 54000000 55000000 15456849995276976429226094609470451063471716 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 54000000) (a := 55000000) (C := 55997) (K := 15456849995276976429226094609470451063471716) 25 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_54) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (997513.91505 : ℝ) ≤ (55997 : ℝ) * ((17822843743196532 : ℝ) / 1000000000000000) - (15456849995276976429226094609470451063471716 : ℝ) / (60 * (55000000 : ℝ) ^ 5) - (55997 : ℝ) * (((1000000 : ℝ) / (55000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (55000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (55997 : ℝ) * ((17822843743196974 : ℝ) / 1000000000000000) - (15456849995276976429226094609470451063471716 : ℝ) / (60 * (55000000 : ℝ) ^ 5) + (55997 : ℝ) * (((1000000 : ℝ) / (55000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (55000000 : ℝ)))) ≤ 997513.91510 by norm_num)⟩

private theorem thetaBlock_55_m9v4 :
    (1000903.29914 : ℝ) ≤ ∑ p ∈ (Finset.Ico 55000000 56000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 55000000 56000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000903.29919 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 56000000 1 25 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 56000000 1 25 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 56000000 1 25 = 17840862248699209 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 56000000 1 25 = 17840862248699651 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 56000000 1 25 : ℝ) / 1000000000000000 ≤ log (56000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (56000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 56000000 1 25 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 55000000 56000000 16664004333428257516803494749407964741894224 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 55000000) (a := 56000000) (C := 56130) (K := 16664004333428257516803494749407964741894224) 25 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_55) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (1000903.29914 : ℝ) ≤ (56130 : ℝ) * ((17840862248699209 : ℝ) / 1000000000000000) - (16664004333428257516803494749407964741894224 : ℝ) / (60 * (56000000 : ℝ) ^ 5) - (56130 : ℝ) * (((1000000 : ℝ) / (56000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (56000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (56130 : ℝ) * ((17840862248699651 : ℝ) / 1000000000000000) - (16664004333428257516803494749407964741894224 : ℝ) / (60 * (56000000 : ℝ) ^ 5) + (56130 : ℝ) * (((1000000 : ℝ) / (56000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (56000000 : ℝ)))) ≤ 1000903.29919 by norm_num)⟩

private theorem thetaBlock_56_m9v4 :
    (1001459.32582 : ℝ) ≤ ∑ p ∈ (Finset.Ico 56000000 57000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 56000000 57000000).filter Nat.Prime, log (p : ℝ)) ≤ 1001459.32587 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 57000000 1 25 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 57000000 1 25 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 57000000 1 25 = 17858561825798608 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 57000000 1 25 = 17858561825799050 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 57000000 1 25 : ℝ) / 1000000000000000 ≤ log (57000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (57000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 57000000 1 25 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 56000000 57000000 17880557057528868138519480234849697084759572 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 56000000) (a := 57000000) (C := 56105) (K := 17880557057528868138519480234849697084759572) 25 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_56) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (1001459.32582 : ℝ) ≤ (56105 : ℝ) * ((17858561825798608 : ℝ) / 1000000000000000) - (17880557057528868138519480234849697084759572 : ℝ) / (60 * (57000000 : ℝ) ^ 5) - (56105 : ℝ) * (((1000000 : ℝ) / (57000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (57000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (56105 : ℝ) * ((17858561825799050 : ℝ) / 1000000000000000) - (17880557057528868138519480234849697084759572 : ℝ) / (60 * (57000000 : ℝ) ^ 5) + (56105 : ℝ) * (((1000000 : ℝ) / (57000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (57000000 : ℝ)))) ≤ 1001459.32587 by norm_num)⟩

private theorem thetaBlock_57_m9v4 :
    (998797.97392 : ℝ) ≤ ∑ p ∈ (Finset.Ico 57000000 58000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 57000000 58000000).filter Nat.Prime, log (p : ℝ)) ≤ 998797.97397 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 58000000 1 25 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 58000000 1 25 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 58000000 1 25 = 17875953568510481 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 58000000 1 25 = 17875953568510923 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 58000000 1 25 : ℝ) / 1000000000000000 ≤ log (58000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (58000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 58000000 1 25 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 57000000 58000000 19127804598137071261333533679636590866487780 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 57000000) (a := 58000000) (C := 55901) (K := 19127804598137071261333533679636590866487780) 25 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_57) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (998797.97392 : ℝ) ≤ (55901 : ℝ) * ((17875953568510481 : ℝ) / 1000000000000000) - (19127804598137071261333533679636590866487780 : ℝ) / (60 * (58000000 : ℝ) ^ 5) - (55901 : ℝ) * (((1000000 : ℝ) / (58000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (58000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (55901 : ℝ) * ((17875953568510923 : ℝ) / 1000000000000000) - (19127804598137071261333533679636590866487780 : ℝ) / (60 * (58000000 : ℝ) ^ 5) + (55901 : ℝ) * (((1000000 : ℝ) / (58000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (58000000 : ℝ)))) ≤ 998797.97397 by norm_num)⟩

private theorem thetaBlock_58_m9v4 :
    (1001139.59842 : ℝ) ≤ ∑ p ∈ (Finset.Ico 58000000 59000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 58000000 59000000).filter Nat.Prime, log (p : ℝ)) ≤ 1001139.59847 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 59000000 1 25 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 59000000 1 25 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 59000000 1 25 = 17893048001869779 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 59000000 1 25 = 17893048001870221 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 59000000 1 25 : ℝ) / 1000000000000000 ≤ log (59000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (59000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 59000000 1 25 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 58000000 59000000 20480119175143975556082449398228307972714216 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 58000000) (a := 59000000) (C := 55978) (K := 20480119175143975556082449398228307972714216) 25 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_58) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (1001139.59842 : ℝ) ≤ (55978 : ℝ) * ((17893048001869779 : ℝ) / 1000000000000000) - (20480119175143975556082449398228307972714216 : ℝ) / (60 * (59000000 : ℝ) ^ 5) - (55978 : ℝ) * (((1000000 : ℝ) / (59000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (59000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (55978 : ℝ) * ((17893048001870221 : ℝ) / 1000000000000000) - (20480119175143975556082449398228307972714216 : ℝ) / (60 * (59000000 : ℝ) ^ 5) + (55978 : ℝ) * (((1000000 : ℝ) / (59000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (59000000 : ℝ)))) ≤ 1001139.59847 by norm_num)⟩

private theorem thetaBlock_59_m9v4 :
    (998920.52440 : ℝ) ≤ ∑ p ∈ (Finset.Ico 59000000 60000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 59000000 60000000).filter Nat.Prime, log (p : ℝ)) ≤ 998920.52445 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 60000000 1 25 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 60000000 1 25 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 60000000 1 25 = 17909855120186160 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 60000000 1 25 = 17909855120186602 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 60000000 1 25 : ℝ) / 1000000000000000 ≤ log (60000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (60000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 60000000 1 25 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 59000000 60000000 21802401779962028828417829624726739073129364 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 59000000) (a := 60000000) (C := 55801) (K := 21802401779962028828417829624726739073129364) 25 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_59) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (998920.52440 : ℝ) ≤ (55801 : ℝ) * ((17909855120186160 : ℝ) / 1000000000000000) - (21802401779962028828417829624726739073129364 : ℝ) / (60 * (60000000 : ℝ) ^ 5) - (55801 : ℝ) * (((1000000 : ℝ) / (60000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (60000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (55801 : ℝ) * ((17909855120186602 : ℝ) / 1000000000000000) - (21802401779962028828417829624726739073129364 : ℝ) / (60 * (60000000 : ℝ) ^ 5) + (55801 : ℝ) * (((1000000 : ℝ) / (60000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (60000000 : ℝ)))) ≤ 998920.52445 by norm_num)⟩

private theorem thetaBlock_60_m9v4 :
    (1002162.34212 : ℝ) ≤ ∑ p ∈ (Finset.Ico 60000000 61000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 60000000 61000000).filter Nat.Prime, log (p : ℝ)) ≤ 1002162.34217 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 61000000 1 25 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 61000000 1 25 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 61000000 1 25 = 17926384422137370 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 61000000 1 25 = 17926384422137812 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 61000000 1 25 : ℝ) / 1000000000000000 ≤ log (61000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (61000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 61000000 1 25 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 60000000 61000000 23328016110495153504480771731012611427895352 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 60000000) (a := 61000000) (C := 55930) (K := 23328016110495153504480771731012611427895352) 25 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_60) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (1002162.34212 : ℝ) ≤ (55930 : ℝ) * ((17926384422137370 : ℝ) / 1000000000000000) - (23328016110495153504480771731012611427895352 : ℝ) / (60 * (61000000 : ℝ) ^ 5) - (55930 : ℝ) * (((1000000 : ℝ) / (61000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (61000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (55930 : ℝ) * ((17926384422137812 : ℝ) / 1000000000000000) - (23328016110495153504480771731012611427895352 : ℝ) / (60 * (61000000 : ℝ) ^ 5) + (55930 : ℝ) * (((1000000 : ℝ) / (61000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (61000000 : ℝ)))) ≤ 1002162.34217 by norm_num)⟩

private theorem thetaBlock_61_m9v4 :
    (996353.89599 : ℝ) ≤ ∑ p ∈ (Finset.Ico 61000000 62000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 61000000 62000000).filter Nat.Prime, log (p : ℝ)) ≤ 996353.89604 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 62000000 1 25 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 62000000 1 25 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 62000000 1 25 = 17942644943009150 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 62000000 1 25 = 17942644943009592 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 62000000 1 25 : ℝ) / 1000000000000000 ≤ log (62000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (62000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 62000000 1 25 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 61000000 62000000 24721503477596653139541897471536027317002908 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 61000000) (a := 62000000) (C := 55555) (K := 24721503477596653139541897471536027317002908) 25 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_61) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (996353.89599 : ℝ) ≤ (55555 : ℝ) * ((17942644943009150 : ℝ) / 1000000000000000) - (24721503477596653139541897471536027317002908 : ℝ) / (60 * (62000000 : ℝ) ^ 5) - (55555 : ℝ) * (((1000000 : ℝ) / (62000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (62000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (55555 : ℝ) * ((17942644943009592 : ℝ) / 1000000000000000) - (24721503477596653139541897471536027317002908 : ℝ) / (60 * (62000000 : ℝ) ^ 5) + (55555 : ℝ) * (((1000000 : ℝ) / (62000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (62000000 : ℝ)))) ≤ 996353.89604 by norm_num)⟩

private theorem thetaBlock_62_m9v4 :
    (999959.47417 : ℝ) ≤ ∑ p ∈ (Finset.Ico 62000000 63000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 62000000 63000000).filter Nat.Prime, log (p : ℝ)) ≤ 999959.47422 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 63000000 1 25 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 63000000 1 25 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 63000000 1 25 = 17958645284355593 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 63000000 1 25 = 17958645284356035 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 63000000 1 25 : ℝ) / 1000000000000000 ≤ log (63000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (63000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 63000000 1 25 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 62000000 63000000 26487338394663823233562549631050443107265744 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 62000000) (a := 63000000) (C := 55706) (K := 26487338394663823233562549631050443107265744) 25 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_62) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (999959.47417 : ℝ) ≤ (55706 : ℝ) * ((17958645284355593 : ℝ) / 1000000000000000) - (26487338394663823233562549631050443107265744 : ℝ) / (60 * (63000000 : ℝ) ^ 5) - (55706 : ℝ) * (((1000000 : ℝ) / (63000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (63000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (55706 : ℝ) * ((17958645284356035 : ℝ) / 1000000000000000) - (26487338394663823233562549631050443107265744 : ℝ) / (60 * (63000000 : ℝ) ^ 5) + (55706 : ℝ) * (((1000000 : ℝ) / (63000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (63000000 : ℝ)))) ≤ 999959.47422 by norm_num)⟩

private theorem thetaBlock_63_m9v4 :
    (1002174.02896 : ℝ) ≤ ∑ p ∈ (Finset.Ico 63000000 64000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 63000000 64000000).filter Nat.Prime, log (p : ℝ)) ≤ 1002174.02901 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 64000000 1 25 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 64000000 1 25 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 64000000 1 25 = 17974393641323733 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 64000000 1 25 = 17974393641324175 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 64000000 1 25 : ℝ) / 1000000000000000 ≤ log (64000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (64000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 64000000 1 25 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 63000000 64000000 28195278649843268806594250516139390449299200 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 63000000) (a := 64000000) (C := 55780) (K := 28195278649843268806594250516139390449299200) 25 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_63) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (1002174.02896 : ℝ) ≤ (55780 : ℝ) * ((17974393641323733 : ℝ) / 1000000000000000) - (28195278649843268806594250516139390449299200 : ℝ) / (60 * (64000000 : ℝ) ^ 5) - (55780 : ℝ) * (((1000000 : ℝ) / (64000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (64000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (55780 : ℝ) * ((17974393641324175 : ℝ) / 1000000000000000) - (28195278649843268806594250516139390449299200 : ℝ) / (60 * (64000000 : ℝ) ^ 5) + (55780 : ℝ) * (((1000000 : ℝ) / (64000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (64000000 : ℝ)))) ≤ 1002174.02901 by norm_num)⟩

private theorem thetaBlock_64_m9v4 :
    (997434.44409 : ℝ) ≤ ∑ p ∈ (Finset.Ico 64000000 65000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 64000000 65000000).filter Nat.Prime, log (p : ℝ)) ≤ 997434.44414 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 65000000 1 25 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 65000000 1 25 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 65000000 1 25 = 17989897827859695 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 65000000 1 25 = 17989897827860137 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 65000000 1 25 : ℝ) / 1000000000000000 ≤ log (65000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (65000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 65000000 1 25 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 64000000 65000000 29880402896994448916352928192723539834530456 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 64000000) (a := 65000000) (C := 55468) (K := 29880402896994448916352928192723539834530456) 25 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_64) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (997434.44409 : ℝ) ≤ (55468 : ℝ) * ((17989897827859695 : ℝ) / 1000000000000000) - (29880402896994448916352928192723539834530456 : ℝ) / (60 * (65000000 : ℝ) ^ 5) - (55468 : ℝ) * (((1000000 : ℝ) / (65000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (65000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (55468 : ℝ) * ((17989897827860137 : ℝ) / 1000000000000000) - (29880402896994448916352928192723539834530456 : ℝ) / (60 * (65000000 : ℝ) ^ 5) + (55468 : ℝ) * (((1000000 : ℝ) / (65000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (65000000 : ℝ)))) ≤ 997434.44414 by norm_num)⟩

private theorem thetaBlock_65_m9v4 :
    (1000106.21400 : ℝ) ≤ ∑ p ∈ (Finset.Ico 65000000 66000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 65000000 66000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000106.21405 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 66000000 1 25 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 66000000 1 25 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 66000000 1 25 = 18005165299990484 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 66000000 1 25 = 18005165299990926 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 66000000 1 25 : ℝ) / 1000000000000000 ≤ log (66000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (66000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 66000000 1 25 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 65000000 66000000 31770415226823715537506579165483209043870804 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 65000000) (a := 66000000) (C := 55569) (K := 31770415226823715537506579165483209043870804) 25 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_65) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (1000106.21400 : ℝ) ≤ (55569 : ℝ) * ((18005165299990484 : ℝ) / 1000000000000000) - (31770415226823715537506579165483209043870804 : ℝ) / (60 * (66000000 : ℝ) ^ 5) - (55569 : ℝ) * (((1000000 : ℝ) / (66000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (66000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (55569 : ℝ) * ((18005165299990926 : ℝ) / 1000000000000000) - (31770415226823715537506579165483209043870804 : ℝ) / (60 * (66000000 : ℝ) ^ 5) + (55569 : ℝ) * (((1000000 : ℝ) / (66000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (66000000 : ℝ)))) ≤ 1000106.21405 by norm_num)⟩

private theorem thetaBlock_66_m9v4 :
    (1002298.10328 : ℝ) ≤ ∑ p ∈ (Finset.Ico 66000000 67000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 66000000 67000000).filter Nat.Prime, log (p : ℝ)) ≤ 1002298.10333 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 67000000 1 25 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 67000000 1 25 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 67000000 1 25 = 18020203177355025 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 67000000 1 25 = 18020203177355467 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 67000000 1 25 : ℝ) / 1000000000000000 ≤ log (67000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (67000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 67000000 1 25 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 66000000 67000000 33867803888821813186624060414951850122617080 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 66000000) (a := 67000000) (C := 55644) (K := 33867803888821813186624060414951850122617080) 25 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_66) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (1002298.10328 : ℝ) ≤ (55644 : ℝ) * ((18020203177355025 : ℝ) / 1000000000000000) - (33867803888821813186624060414951850122617080 : ℝ) / (60 * (67000000 : ℝ) ^ 5) - (55644 : ℝ) * (((1000000 : ℝ) / (67000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (67000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (55644 : ℝ) * ((18020203177355467 : ℝ) / 1000000000000000) - (33867803888821813186624060414951850122617080 : ℝ) / (60 * (67000000 : ℝ) ^ 5) + (55644 : ℝ) * (((1000000 : ℝ) / (67000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (67000000 : ℝ)))) ≤ 1002298.10333 by norm_num)⟩

private theorem thetaBlock_67_m9v4 :
    (1001885.52191 : ℝ) ≤ ∑ p ∈ (Finset.Ico 67000000 68000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 67000000 68000000).filter Nat.Prime, log (p : ℝ)) ≤ 1001885.52196 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 68000000 1 26 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 68000000 1 26 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 68000000 1 26 = 18035018263140162 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 68000000 1 26 = 18035018263140621 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 68000000 1 26 : ℝ) / 1000000000000000 ≤ log (68000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (68000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 68000000 1 26 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 67000000 68000000 35820681345933671380952527563436073720012916 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 67000000) (a := 68000000) (C := 55575) (K := 35820681345933671380952527563436073720012916) 26 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_67) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (1001885.52191 : ℝ) ≤ (55575 : ℝ) * ((18035018263140162 : ℝ) / 1000000000000000) - (35820681345933671380952527563436073720012916 : ℝ) / (60 * (68000000 : ℝ) ^ 5) - (55575 : ℝ) * (((1000000 : ℝ) / (68000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (68000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (55575 : ℝ) * ((18035018263140621 : ℝ) / 1000000000000000) - (35820681345933671380952527563436073720012916 : ℝ) / (60 * (68000000 : ℝ) ^ 5) + (55575 : ℝ) * (((1000000 : ℝ) / (68000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (68000000 : ℝ)))) ≤ 1001885.52196 by norm_num)⟩

private theorem thetaBlock_68_m9v4 :
    (998318.59539 : ℝ) ≤ ∑ p ∈ (Finset.Ico 68000000 69000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 68000000 69000000).filter Nat.Prime, log (p : ℝ)) ≤ 998318.59544 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 69000000 1 26 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 69000000 1 26 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 69000000 1 26 = 18049617062561316 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 69000000 1 26 = 18049617062561775 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 69000000 1 26 : ℝ) / 1000000000000000 ≤ log (69000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (69000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 69000000 1 26 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 68000000 69000000 37801000779438818280374458819373684615078256 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 68000000) (a := 69000000) (C := 55332) (K := 37801000779438818280374458819373684615078256) 26 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_68) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (998318.59539 : ℝ) ≤ (55332 : ℝ) * ((18049617062561316 : ℝ) / 1000000000000000) - (37801000779438818280374458819373684615078256 : ℝ) / (60 * (69000000 : ℝ) ^ 5) - (55332 : ℝ) * (((1000000 : ℝ) / (69000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (69000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (55332 : ℝ) * ((18049617062561775 : ℝ) / 1000000000000000) - (37801000779438818280374458819373684615078256 : ℝ) / (60 * (69000000 : ℝ) ^ 5) + (55332 : ℝ) * (((1000000 : ℝ) / (69000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (69000000 : ℝ)))) ≤ 998318.59544 by norm_num)⟩

private theorem thetaBlock_69_m9v4 :
    (1000167.59465 : ℝ) ≤ ∑ p ∈ (Finset.Ico 69000000 70000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 69000000 70000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000167.59470 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 70000000 1 26 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 70000000 1 26 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 70000000 1 26 = 18064005800013414 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 70000000 1 26 = 18064005800013873 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 70000000 1 26 : ℝ) / 1000000000000000 ≤ log (70000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (70000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 70000000 1 26 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 69000000 70000000 40103510627935102142435808955776112106781376 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 69000000) (a := 70000000) (C := 55390) (K := 40103510627935102142435808955776112106781376) 26 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_69) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (1000167.59465 : ℝ) ≤ (55390 : ℝ) * ((18064005800013414 : ℝ) / 1000000000000000) - (40103510627935102142435808955776112106781376 : ℝ) / (60 * (70000000 : ℝ) ^ 5) - (55390 : ℝ) * (((1000000 : ℝ) / (70000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (70000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (55390 : ℝ) * ((18064005800013873 : ℝ) / 1000000000000000) - (40103510627935102142435808955776112106781376 : ℝ) / (60 * (70000000 : ℝ) ^ 5) + (55390 : ℝ) * (((1000000 : ℝ) / (70000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (70000000 : ℝ)))) ≤ 1000167.59470 by norm_num)⟩

private theorem thetaBlock_70_m9v4 :
    (999494.88118 : ℝ) ≤ ∑ p ∈ (Finset.Ico 70000000 71000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 70000000 71000000).filter Nat.Prime, log (p : ℝ)) ≤ 999494.88123 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 71000000 1 26 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 71000000 1 26 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 71000000 1 26 = 18078190435005371 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 71000000 1 26 = 18078190435005830 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 71000000 1 26 : ℝ) / 1000000000000000 ≤ log (71000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (71000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 71000000 1 26 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 70000000 71000000 42408796256696196807692596827145234041960420 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 70000000) (a := 71000000) (C := 55309) (K := 42408796256696196807692596827145234041960420) 26 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_70) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (999494.88118 : ℝ) ≤ (55309 : ℝ) * ((18078190435005371 : ℝ) / 1000000000000000) - (42408796256696196807692596827145234041960420 : ℝ) / (60 * (71000000 : ℝ) ^ 5) - (55309 : ℝ) * (((1000000 : ℝ) / (71000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (71000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (55309 : ℝ) * ((18078190435005830 : ℝ) / 1000000000000000) - (42408796256696196807692596827145234041960420 : ℝ) / (60 * (71000000 : ℝ) ^ 5) + (55309 : ℝ) * (((1000000 : ℝ) / (71000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (71000000 : ℝ)))) ≤ 999494.88123 by norm_num)⟩

private theorem thetaBlock_71_m9v4 :
    (999839.75183 : ℝ) ≤ ∑ p ∈ (Finset.Ico 71000000 72000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 71000000 72000000).filter Nat.Prime, log (p : ℝ)) ≤ 999839.75188 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 72000000 1 26 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 72000000 1 26 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 72000000 1 26 = 18092176676980111 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 72000000 1 26 = 18092176676980570 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 72000000 1 26 : ℝ) / 1000000000000000 ≤ log (72000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (72000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 72000000 1 26 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 71000000 72000000 44840059693964812501398191215722951274148652 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 71000000) (a := 72000000) (C := 55285) (K := 44840059693964812501398191215722951274148652) 26 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_71) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (999839.75183 : ℝ) ≤ (55285 : ℝ) * ((18092176676980111 : ℝ) / 1000000000000000) - (44840059693964812501398191215722951274148652 : ℝ) / (60 * (72000000 : ℝ) ^ 5) - (55285 : ℝ) * (((1000000 : ℝ) / (72000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (72000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (55285 : ℝ) * ((18092176676980570 : ℝ) / 1000000000000000) - (44840059693964812501398191215722951274148652 : ℝ) / (60 * (72000000 : ℝ) ^ 5) + (55285 : ℝ) * (((1000000 : ℝ) / (72000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (72000000 : ℝ)))) ≤ 999839.75188 by norm_num)⟩

private theorem thetaBlock_72_m9v4 :
    (1003250.15503 : ℝ) ≤ ∑ p ∈ (Finset.Ico 72000000 73000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 72000000 73000000).filter Nat.Prime, log (p : ℝ)) ≤ 1003250.15508 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 73000000 1 26 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 73000000 1 26 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 73000000 1 26 = 18105969999112447 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 73000000 1 26 = 18105969999112906 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 73000000 1 26 : ℝ) / 1000000000000000 ≤ log (73000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (73000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 73000000 1 26 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 72000000 73000000 47498378008586018956338673511020499846898828 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 72000000) (a := 73000000) (C := 55431) (K := 47498378008586018956338673511020499846898828) 26 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_72) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (1003250.15503 : ℝ) ≤ (55431 : ℝ) * ((18105969999112447 : ℝ) / 1000000000000000) - (47498378008586018956338673511020499846898828 : ℝ) / (60 * (73000000 : ℝ) ^ 5) - (55431 : ℝ) * (((1000000 : ℝ) / (73000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (73000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (55431 : ℝ) * ((18105969999112906 : ℝ) / 1000000000000000) - (47498378008586018956338673511020499846898828 : ℝ) / (60 * (73000000 : ℝ) ^ 5) + (55431 : ℝ) * (((1000000 : ℝ) / (73000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (73000000 : ℝ)))) ≤ 1003250.15508 by norm_num)⟩

private theorem thetaBlock_73_m9v4 :
    (999192.37104 : ℝ) ≤ ∑ p ∈ (Finset.Ico 73000000 74000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 73000000 74000000).filter Nat.Prime, log (p : ℝ)) ≤ 999192.37109 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 74000000 1 26 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 74000000 1 26 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 74000000 1 26 = 18119575651168225 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 74000000 1 26 = 18119575651168684 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 74000000 1 26 : ℝ) / 1000000000000000 ≤ log (74000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (74000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 74000000 1 26 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 73000000 74000000 49797136247609806976269039409899025598744540 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 73000000) (a := 74000000) (C := 55165) (K := 49797136247609806976269039409899025598744540) 26 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_73) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (999192.37104 : ℝ) ≤ (55165 : ℝ) * ((18119575651168225 : ℝ) / 1000000000000000) - (49797136247609806976269039409899025598744540 : ℝ) / (60 * (74000000 : ℝ) ^ 5) - (55165 : ℝ) * (((1000000 : ℝ) / (74000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (74000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (55165 : ℝ) * ((18119575651168684 : ℝ) / 1000000000000000) - (49797136247609806976269039409899025598744540 : ℝ) / (60 * (74000000 : ℝ) ^ 5) + (55165 : ℝ) * (((1000000 : ℝ) / (74000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (74000000 : ℝ)))) ≤ 999192.37109 by norm_num)⟩

private theorem thetaBlock_74_m9v4 :
    (997853.52362 : ℝ) ≤ ∑ p ∈ (Finset.Ico 74000000 75000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 74000000 75000000).filter Nat.Prime, log (p : ℝ)) ≤ 997853.52367 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 75000000 1 26 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 75000000 1 26 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 75000000 1 26 = 18132998671500365 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 75000000 1 26 = 18132998671500824 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 75000000 1 26 : ℝ) / 1000000000000000 ≤ log (75000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (75000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 75000000 1 26 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 74000000 75000000 52404452101093349688952968961175377589571384 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 74000000) (a := 75000000) (C := 55050) (K := 52404452101093349688952968961175377589571384) 26 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_74) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (997853.52362 : ℝ) ≤ (55050 : ℝ) * ((18132998671500365 : ℝ) / 1000000000000000) - (52404452101093349688952968961175377589571384 : ℝ) / (60 * (75000000 : ℝ) ^ 5) - (55050 : ℝ) * (((1000000 : ℝ) / (75000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (75000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (55050 : ℝ) * ((18132998671500824 : ℝ) / 1000000000000000) - (52404452101093349688952968961175377589571384 : ℝ) / (60 * (75000000 : ℝ) ^ 5) + (55050 : ℝ) * (((1000000 : ℝ) / (75000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (75000000 : ℝ)))) ≤ 997853.52367 by norm_num)⟩

private theorem thetaBlock_75_m9v4 :
    (1003249.10857 : ℝ) ≤ ∑ p ∈ (Finset.Ico 75000000 76000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 75000000 76000000).filter Nat.Prime, log (p : ℝ)) ≤ 1003249.10862 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 76000000 1 26 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 76000000 1 26 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 76000000 1 26 = 18146243898250386 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 76000000 1 26 = 18146243898250845 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 76000000 1 26 : ℝ) / 1000000000000000 ≤ log (76000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (76000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 76000000 1 26 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 75000000 76000000 55558839957691160040665054050994436710102404 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 75000000) (a := 76000000) (C := 55307) (K := 55558839957691160040665054050994436710102404) 26 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_75) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (1003249.10857 : ℝ) ≤ (55307 : ℝ) * ((18146243898250386 : ℝ) / 1000000000000000) - (55558839957691160040665054050994436710102404 : ℝ) / (60 * (76000000 : ℝ) ^ 5) - (55307 : ℝ) * (((1000000 : ℝ) / (76000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (76000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (55307 : ℝ) * ((18146243898250845 : ℝ) / 1000000000000000) - (55558839957691160040665054050994436710102404 : ℝ) / (60 * (76000000 : ℝ) ^ 5) + (55307 : ℝ) * (((1000000 : ℝ) / (76000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (76000000 : ℝ)))) ≤ 1003249.10862 by norm_num)⟩

private theorem thetaBlock_76_m9v4 :
    (997024.45973 : ℝ) ≤ ∑ p ∈ (Finset.Ico 76000000 77000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 76000000 77000000).filter Nat.Prime, log (p : ℝ)) ≤ 997024.45978 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 77000000 1 26 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 77000000 1 26 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 77000000 1 26 = 18159315979817738 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 77000000 1 26 = 18159315979818197 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 77000000 1 26 : ℝ) / 1000000000000000 ≤ log (77000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (77000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 77000000 1 26 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 76000000 77000000 58111047782422465243230326828737179312573024 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 76000000) (a := 77000000) (C := 54924) (K := 58111047782422465243230326828737179312573024) 26 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_76) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (997024.45973 : ℝ) ≤ (54924 : ℝ) * ((18159315979817738 : ℝ) / 1000000000000000) - (58111047782422465243230326828737179312573024 : ℝ) / (60 * (77000000 : ℝ) ^ 5) - (54924 : ℝ) * (((1000000 : ℝ) / (77000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (77000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (54924 : ℝ) * ((18159315979818197 : ℝ) / 1000000000000000) - (58111047782422465243230326828737179312573024 : ℝ) / (60 * (77000000 : ℝ) ^ 5) + (54924 : ℝ) * (((1000000 : ℝ) / (77000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (77000000 : ℝ)))) ≤ 997024.45978 by norm_num)⟩

private theorem thetaBlock_77_m9v4 :
    (999281.36649 : ℝ) ≤ ∑ p ∈ (Finset.Ico 77000000 78000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 77000000 78000000).filter Nat.Prime, log (p : ℝ)) ≤ 999281.36654 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 78000000 1 26 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 78000000 1 26 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 78000000 1 26 = 18172219384653646 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 78000000 1 26 = 18172219384654105 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 78000000 1 26 : ℝ) / 1000000000000000 ≤ log (78000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (78000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 78000000 1 26 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 77000000 78000000 61366824620324242839296633326991195152683132 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 77000000) (a := 78000000) (C := 55009) (K := 61366824620324242839296633326991195152683132) 26 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_77) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (999281.36649 : ℝ) ≤ (55009 : ℝ) * ((18172219384653646 : ℝ) / 1000000000000000) - (61366824620324242839296633326991195152683132 : ℝ) / (60 * (78000000 : ℝ) ^ 5) - (55009 : ℝ) * (((1000000 : ℝ) / (78000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (78000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (55009 : ℝ) * ((18172219384654105 : ℝ) / 1000000000000000) - (61366824620324242839296633326991195152683132 : ℝ) / (60 * (78000000 : ℝ) ^ 5) + (55009 : ℝ) * (((1000000 : ℝ) / (78000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (78000000 : ℝ)))) ≤ 999281.36654 by norm_num)⟩

private theorem thetaBlock_78_m9v4 :
    (998005.15643 : ℝ) ≤ ∑ p ∈ (Finset.Ico 78000000 79000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 78000000 79000000).filter Nat.Prime, log (p : ℝ)) ≤ 998005.15648 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 79000000 1 26 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 79000000 1 26 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 79000000 1 26 = 18184958410431077 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 79000000 1 26 = 18184958410431536 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 79000000 1 26 : ℝ) / 1000000000000000 ≤ log (79000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (79000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 79000000 1 26 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 78000000 79000000 64444690358968483904102260557603634470926032 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 78000000) (a := 79000000) (C := 54900) (K := 64444690358968483904102260557603634470926032) 26 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_78) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (998005.15643 : ℝ) ≤ (54900 : ℝ) * ((18184958410431077 : ℝ) / 1000000000000000) - (64444690358968483904102260557603634470926032 : ℝ) / (60 * (79000000 : ℝ) ^ 5) - (54900 : ℝ) * (((1000000 : ℝ) / (79000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (79000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (54900 : ℝ) * ((18184958410431536 : ℝ) / 1000000000000000) - (64444690358968483904102260557603634470926032 : ℝ) / (60 * (79000000 : ℝ) ^ 5) + (54900 : ℝ) * (((1000000 : ℝ) / (79000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (79000000 : ℝ)))) ≤ 998005.15648 by norm_num)⟩

private theorem thetaBlock_79_m9v4 :
    (999391.07430 : ℝ) ≤ ∑ p ∈ (Finset.Ico 79000000 80000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 79000000 80000000).filter Nat.Prime, log (p : ℝ)) ≤ 999391.07435 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 80000000 1 26 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 80000000 1 26 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 80000000 1 26 = 18197537192637935 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 80000000 1 26 = 18197537192638394 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 80000000 1 26 : ℝ) / 1000000000000000 ≤ log (80000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (80000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 80000000 1 26 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 79000000 80000000 67873792682894377774472981772092548301221280 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 79000000) (a := 80000000) (C := 54938) (K := 67873792682894377774472981772092548301221280) 26 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_79) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (999391.07430 : ℝ) ≤ (54938 : ℝ) * ((18197537192637935 : ℝ) / 1000000000000000) - (67873792682894377774472981772092548301221280 : ℝ) / (60 * (80000000 : ℝ) ^ 5) - (54938 : ℝ) * (((1000000 : ℝ) / (80000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (80000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (54938 : ℝ) * ((18197537192638394 : ℝ) / 1000000000000000) - (67873792682894377774472981772092548301221280 : ℝ) / (60 * (80000000 : ℝ) ^ 5) + (54938 : ℝ) * (((1000000 : ℝ) / (80000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (80000000 : ℝ)))) ≤ 999391.07435 by norm_num)⟩

private theorem thetaBlock_80_m9v4 :
    (1001698.69881 : ℝ) ≤ ∑ p ∈ (Finset.Ico 80000000 81000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 80000000 81000000).filter Nat.Prime, log (p : ℝ)) ≤ 1001698.69886 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 81000000 1 26 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 81000000 1 26 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 81000000 1 26 = 18209959712636494 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 81000000 1 26 = 18209959712636953 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 81000000 1 26 : ℝ) / 1000000000000000 ≤ log (81000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (81000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 81000000 1 26 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 80000000 81000000 71288200976523486117666828433171475806790532 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 80000000) (a := 81000000) (C := 55027) (K := 71288200976523486117666828433171475806790532) 26 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_80) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (1001698.69881 : ℝ) ≤ (55027 : ℝ) * ((18209959712636494 : ℝ) / 1000000000000000) - (71288200976523486117666828433171475806790532 : ℝ) / (60 * (81000000 : ℝ) ^ 5) - (55027 : ℝ) * (((1000000 : ℝ) / (81000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (81000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (55027 : ℝ) * ((18209959712636953 : ℝ) / 1000000000000000) - (71288200976523486117666828433171475806790532 : ℝ) / (60 * (81000000 : ℝ) ^ 5) + (55027 : ℝ) * (((1000000 : ℝ) / (81000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (81000000 : ℝ)))) ≤ 1001698.69886 by norm_num)⟩

private theorem thetaBlock_81_m9v4 :
    (1002267.87570 : ℝ) ≤ ∑ p ∈ (Finset.Ico 81000000 82000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 81000000 82000000).filter Nat.Prime, log (p : ℝ)) ≤ 1002267.87575 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 82000000 1 26 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 82000000 1 26 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 82000000 1 26 = 18222229805228309 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 82000000 1 26 = 18222229805228768 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 82000000 1 26 : ℝ) / 1000000000000000 ≤ log (82000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (82000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 82000000 1 26 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 81000000 82000000 75059332825541210179432862121802178722181868 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 81000000) (a := 82000000) (C := 55021) (K := 75059332825541210179432862121802178722181868) 26 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_81) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (1002267.87570 : ℝ) ≤ (55021 : ℝ) * ((18222229805228309 : ℝ) / 1000000000000000) - (75059332825541210179432862121802178722181868 : ℝ) / (60 * (82000000 : ℝ) ^ 5) - (55021 : ℝ) * (((1000000 : ℝ) / (82000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (82000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (55021 : ℝ) * ((18222229805228768 : ℝ) / 1000000000000000) - (75059332825541210179432862121802178722181868 : ℝ) / (60 * (82000000 : ℝ) ^ 5) + (55021 : ℝ) * (((1000000 : ℝ) / (82000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (82000000 : ℝ)))) ≤ 1002267.87575 by norm_num)⟩

private theorem thetaBlock_82_m9v4 :
    (1000497.35658 : ℝ) ≤ ∑ p ∈ (Finset.Ico 82000000 83000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 82000000 83000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000497.35663 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 83000000 1 26 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 83000000 1 26 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 83000000 1 26 = 18234351165760653 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 83000000 1 26 = 18234351165761112 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 83000000 1 26 : ℝ) / 1000000000000000 ≤ log (83000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (83000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 83000000 1 26 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 82000000 83000000 78341805647674000726985853322496499158857220 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 82000000) (a := 83000000) (C := 54887) (K := 78341805647674000726985853322496499158857220) 26 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_82) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (1000497.35658 : ℝ) ≤ (54887 : ℝ) * ((18234351165760653 : ℝ) / 1000000000000000) - (78341805647674000726985853322496499158857220 : ℝ) / (60 * (83000000 : ℝ) ^ 5) - (54887 : ℝ) * (((1000000 : ℝ) / (83000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (83000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (54887 : ℝ) * ((18234351165761112 : ℝ) / 1000000000000000) - (78341805647674000726985853322496499158857220 : ℝ) / (60 * (83000000 : ℝ) ^ 5) + (54887 : ℝ) * (((1000000 : ℝ) / (83000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (83000000 : ℝ)))) ≤ 1000497.35663 by norm_num)⟩

private theorem thetaBlock_83_m9v4 :
    (999973.69019 : ℝ) ≤ ∑ p ∈ (Finset.Ico 83000000 84000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 83000000 84000000).filter Nat.Prime, log (p : ℝ)) ≤ 999973.69024 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 84000000 1 26 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 84000000 1 26 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 84000000 1 26 = 18246327356807368 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 84000000 1 26 = 18246327356807827 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 84000000 1 26 : ℝ) / 1000000000000000 ≤ log (84000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (84000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 84000000 1 26 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 83000000 84000000 81919725435834897039092507744171708780800680 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 83000000) (a := 84000000) (C := 54822) (K := 81919725435834897039092507744171708780800680) 26 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_83) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (999973.69019 : ℝ) ≤ (54822 : ℝ) * ((18246327356807368 : ℝ) / 1000000000000000) - (81919725435834897039092507744171708780800680 : ℝ) / (60 * (84000000 : ℝ) ^ 5) - (54822 : ℝ) * (((1000000 : ℝ) / (84000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (84000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (54822 : ℝ) * ((18246327356807827 : ℝ) / 1000000000000000) - (81919725435834897039092507744171708780800680 : ℝ) / (60 * (84000000 : ℝ) ^ 5) + (54822 : ℝ) * (((1000000 : ℝ) / (84000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (84000000 : ℝ)))) ≤ 999973.69024 by norm_num)⟩

private theorem thetaBlock_84_m9v4 :
    (996427.55541 : ℝ) ≤ ∑ p ∈ (Finset.Ico 84000000 85000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 84000000 85000000).filter Nat.Prime, log (p : ℝ)) ≤ 996427.55546 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 85000000 1 26 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 85000000 1 26 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 85000000 1 26 = 18258161814454371 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 85000000 1 26 = 18258161814454830 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 85000000 1 26 : ℝ) / 1000000000000000 ≤ log (85000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (85000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 85000000 1 26 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 84000000 85000000 85727684409698712123106065384065824321475448 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 84000000) (a := 85000000) (C := 54592) (K := 85727684409698712123106065384065824321475448) 26 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_84) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (996427.55541 : ℝ) ≤ (54592 : ℝ) * ((18258161814454371 : ℝ) / 1000000000000000) - (85727684409698712123106065384065824321475448 : ℝ) / (60 * (85000000 : ℝ) ^ 5) - (54592 : ℝ) * (((1000000 : ℝ) / (85000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (85000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (54592 : ℝ) * ((18258161814454830 : ℝ) / 1000000000000000) - (85727684409698712123106065384065824321475448 : ℝ) / (60 * (85000000 : ℝ) ^ 5) + (54592 : ℝ) * (((1000000 : ℝ) / (85000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (85000000 : ℝ)))) ≤ 996427.55546 by norm_num)⟩

private theorem thetaBlock_85_m9v4 :
    (999754.42166 : ℝ) ≤ ∑ p ∈ (Finset.Ico 85000000 86000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 85000000 86000000).filter Nat.Prime, log (p : ℝ)) ≤ 999754.42171 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 86000000 1 26 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 86000000 1 26 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 86000000 1 26 = 18269857854217563 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 86000000 1 26 = 18269857854218022 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 86000000 1 26 : ℝ) / 1000000000000000 ≤ log (86000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (86000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 86000000 1 26 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 85000000 86000000 90132141690221831266233548488313766725675036 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 85000000) (a := 86000000) (C := 54739) (K := 90132141690221831266233548488313766725675036) 26 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_85) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (999754.42166 : ℝ) ≤ (54739 : ℝ) * ((18269857854217563 : ℝ) / 1000000000000000) - (90132141690221831266233548488313766725675036 : ℝ) / (60 * (86000000 : ℝ) ^ 5) - (54739 : ℝ) * (((1000000 : ℝ) / (86000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (86000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (54739 : ℝ) * ((18269857854218022 : ℝ) / 1000000000000000) - (90132141690221831266233548488313766725675036 : ℝ) / (60 * (86000000 : ℝ) ^ 5) + (54739 : ℝ) * (((1000000 : ℝ) / (86000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (86000000 : ℝ)))) ≤ 999754.42171 by norm_num)⟩

private theorem thetaBlock_86_m9v4 :
    (999860.63634 : ℝ) ≤ ∑ p ∈ (Finset.Ico 86000000 87000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 86000000 87000000).filter Nat.Prime, log (p : ℝ)) ≤ 999860.63639 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 87000000 1 26 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 87000000 1 26 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 87000000 1 26 = 18281418676618638 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 87000000 1 26 = 18281418676619097 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 87000000 1 26 : ℝ) / 1000000000000000 ≤ log (87000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (87000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 87000000 1 26 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 86000000 87000000 94434646758618892105670203692173622401726856 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 86000000) (a := 87000000) (C := 54710) (K := 94434646758618892105670203692173622401726856) 26 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_86) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (999860.63634 : ℝ) ≤ (54710 : ℝ) * ((18281418676618638 : ℝ) / 1000000000000000) - (94434646758618892105670203692173622401726856 : ℝ) / (60 * (87000000 : ℝ) ^ 5) - (54710 : ℝ) * (((1000000 : ℝ) / (87000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (87000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (54710 : ℝ) * ((18281418676619097 : ℝ) / 1000000000000000) - (94434646758618892105670203692173622401726856 : ℝ) / (60 * (87000000 : ℝ) ^ 5) + (54710 : ℝ) * (((1000000 : ℝ) / (87000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (87000000 : ℝ)))) ≤ 999860.63639 by norm_num)⟩

private theorem thetaBlock_87_m9v4 :
    (999429.06475 : ℝ) ≤ ∑ p ∈ (Finset.Ico 87000000 88000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 87000000 88000000).filter Nat.Prime, log (p : ℝ)) ≤ 999429.06480 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 88000000 1 26 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 88000000 1 26 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 88000000 1 26 = 18292847372442260 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 88000000 1 26 = 18292847372442719 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 88000000 1 26 : ℝ) / 1000000000000000 ≤ log (88000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (88000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 88000000 1 26 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 87000000 88000000 98674203684722672059101678078304490195992624 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 87000000) (a := 88000000) (C := 54652) (K := 98674203684722672059101678078304490195992624) 26 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_87) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (999429.06475 : ℝ) ≤ (54652 : ℝ) * ((18292847372442260 : ℝ) / 1000000000000000) - (98674203684722672059101678078304490195992624 : ℝ) / (60 * (88000000 : ℝ) ^ 5) - (54652 : ℝ) * (((1000000 : ℝ) / (88000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (88000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (54652 : ℝ) * ((18292847372442719 : ℝ) / 1000000000000000) - (98674203684722672059101678078304490195992624 : ℝ) / (60 * (88000000 : ℝ) ^ 5) + (54652 : ℝ) * (((1000000 : ℝ) / (88000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (88000000 : ℝ)))) ≤ 999429.06480 by norm_num)⟩

private theorem thetaBlock_88_m9v4 :
    (1001532.13179 : ℝ) ≤ ∑ p ∈ (Finset.Ico 88000000 89000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 88000000 89000000).filter Nat.Prime, log (p : ℝ)) ≤ 1001532.13184 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 89000000 1 26 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 89000000 1 26 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 89000000 1 26 = 18304146927696193 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 89000000 1 26 = 18304146927696652 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 89000000 1 26 : ℝ) / 1000000000000000 ≤ log (89000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (89000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 89000000 1 26 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 88000000 89000000 103442014350530794339164762387014983464832508 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 88000000) (a := 89000000) (C := 54733) (K := 103442014350530794339164762387014983464832508) 26 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_88) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (1001532.13179 : ℝ) ≤ (54733 : ℝ) * ((18304146927696193 : ℝ) / 1000000000000000) - (103442014350530794339164762387014983464832508 : ℝ) / (60 * (89000000 : ℝ) ^ 5) - (54733 : ℝ) * (((1000000 : ℝ) / (89000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (89000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (54733 : ℝ) * ((18304146927696652 : ℝ) / 1000000000000000) - (103442014350530794339164762387014983464832508 : ℝ) / (60 * (89000000 : ℝ) ^ 5) + (54733 : ℝ) * (((1000000 : ℝ) / (89000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (89000000 : ℝ)))) ≤ 1001532.13184 by norm_num)⟩

private theorem thetaBlock_89_m9v4 :
    (995848.31165 : ℝ) ≤ ∑ p ∈ (Finset.Ico 89000000 90000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 89000000 90000000).filter Nat.Prime, log (p : ℝ)) ≤ 995848.31170 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 90000000 1 26 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 90000000 1 26 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 90000000 1 26 = 18315320228294318 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 90000000 1 26 = 18315320228294777 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 90000000 1 26 : ℝ) / 1000000000000000 ≤ log (90000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (90000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 90000000 1 26 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 89000000 90000000 107577907907540484136270532379162749355914028 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 89000000) (a := 90000000) (C := 54389) (K := 107577907907540484136270532379162749355914028) 26 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_89) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (995848.31165 : ℝ) ≤ (54389 : ℝ) * ((18315320228294318 : ℝ) / 1000000000000000) - (107577907907540484136270532379162749355914028 : ℝ) / (60 * (90000000 : ℝ) ^ 5) - (54389 : ℝ) * (((1000000 : ℝ) / (90000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (90000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (54389 : ℝ) * ((18315320228294777 : ℝ) / 1000000000000000) - (107577907907540484136270532379162749355914028 : ℝ) / (60 * (90000000 : ℝ) ^ 5) + (54389 : ℝ) * (((1000000 : ℝ) / (90000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (90000000 : ℝ)))) ≤ 995848.31170 by norm_num)⟩

private theorem thetaBlock_90_m9v4 :
    (1002241.84101 : ℝ) ≤ ∑ p ∈ (Finset.Ico 90000000 91000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 90000000 91000000).filter Nat.Prime, log (p : ℝ)) ≤ 1002241.84106 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 91000000 1 26 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 91000000 1 26 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 91000000 1 26 = 18326370064480904 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 91000000 1 26 = 18326370064481363 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 91000000 1 26 : ℝ) / 1000000000000000 ≤ log (91000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (91000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 91000000 1 26 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 90000000 91000000 113161993746312638157977794055780671390145188 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 90000000) (a := 91000000) (C := 54705) (K := 113161993746312638157977794055780671390145188) 26 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_90) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (1002241.84101 : ℝ) ≤ (54705 : ℝ) * ((18326370064480904 : ℝ) / 1000000000000000) - (113161993746312638157977794055780671390145188 : ℝ) / (60 * (91000000 : ℝ) ^ 5) - (54705 : ℝ) * (((1000000 : ℝ) / (91000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (91000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (54705 : ℝ) * ((18326370064481363 : ℝ) / 1000000000000000) - (113161993746312638157977794055780671390145188 : ℝ) / (60 * (91000000 : ℝ) ^ 5) + (54705 : ℝ) * (((1000000 : ℝ) / (91000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (91000000 : ℝ)))) ≤ 1002241.84106 by norm_num)⟩

private theorem thetaBlock_91_m9v4 :
    (1000515.18007 : ℝ) ≤ ∑ p ∈ (Finset.Ico 91000000 92000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 91000000 92000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000515.18012 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 92000000 1 26 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 92000000 1 26 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 92000000 1 26 = 18337299135013093 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 92000000 1 26 = 18337299135013552 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 92000000 1 26 : ℝ) / 1000000000000000 ≤ log (92000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (92000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 92000000 1 26 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 91000000 92000000 117816922614362551663937799836830205315343536 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 91000000) (a := 92000000) (C := 54578) (K := 117816922614362551663937799836830205315343536) 26 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_91) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (1000515.18007 : ℝ) ≤ (54578 : ℝ) * ((18337299135013093 : ℝ) / 1000000000000000) - (117816922614362551663937799836830205315343536 : ℝ) / (60 * (92000000 : ℝ) ^ 5) - (54578 : ℝ) * (((1000000 : ℝ) / (92000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (92000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (54578 : ℝ) * ((18337299135013552 : ℝ) / 1000000000000000) - (117816922614362551663937799836830205315343536 : ℝ) / (60 * (92000000 : ℝ) ^ 5) + (54578 : ℝ) * (((1000000 : ℝ) / (92000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (92000000 : ℝ)))) ≤ 1000515.18012 by norm_num)⟩

private theorem thetaBlock_92_m9v4 :
    (998650.58762 : ℝ) ≤ ∑ p ∈ (Finset.Ico 92000000 93000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 92000000 93000000).filter Nat.Prime, log (p : ℝ)) ≤ 998650.58767 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 93000000 1 26 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 93000000 1 26 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 93000000 1 26 = 18348110051117311 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 93000000 1 26 = 18348110051117770 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 93000000 1 26 : ℝ) / 1000000000000000 ≤ log (93000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (93000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 93000000 1 26 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 92000000 93000000 122684357466195451328724348589820374841546088 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 92000000) (a := 93000000) (C := 54444) (K := 122684357466195451328724348589820374841546088) 26 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_92) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (998650.58762 : ℝ) ≤ (54444 : ℝ) * ((18348110051117311 : ℝ) / 1000000000000000) - (122684357466195451328724348589820374841546088 : ℝ) / (60 * (93000000 : ℝ) ^ 5) - (54444 : ℝ) * (((1000000 : ℝ) / (93000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (93000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (54444 : ℝ) * ((18348110051117770 : ℝ) / 1000000000000000) - (122684357466195451328724348589820374841546088 : ℝ) / (60 * (93000000 : ℝ) ^ 5) + (54444 : ℝ) * (((1000000 : ℝ) / (93000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (93000000 : ℝ)))) ≤ 998650.58767 by norm_num)⟩

private theorem thetaBlock_93_m9v4 :
    (998850.76485 : ℝ) ≤ ∑ p ∈ (Finset.Ico 93000000 94000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 93000000 94000000).filter Nat.Prime, log (p : ℝ)) ≤ 998850.76490 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 94000000 1 26 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 94000000 1 26 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 94000000 1 26 = 18358805340234058 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 94000000 1 26 = 18358805340234517 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 94000000 1 26 : ℝ) / 1000000000000000 ≤ log (94000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (94000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 94000000 1 26 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 93000000 94000000 127918657174865575972982636369112403875624588 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 93000000) (a := 94000000) (C := 54423) (K := 127918657174865575972982636369112403875624588) 26 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_93) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (998850.76485 : ℝ) ≤ (54423 : ℝ) * ((18358805340234058 : ℝ) / 1000000000000000) - (127918657174865575972982636369112403875624588 : ℝ) / (60 * (94000000 : ℝ) ^ 5) - (54423 : ℝ) * (((1000000 : ℝ) / (94000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (94000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (54423 : ℝ) * ((18358805340234517 : ℝ) / 1000000000000000) - (127918657174865575972982636369112403875624588 : ℝ) / (60 * (94000000 : ℝ) ^ 5) + (54423 : ℝ) * (((1000000 : ℝ) / (94000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (94000000 : ℝ)))) ≤ 998850.76490 by norm_num)⟩

private theorem thetaBlock_94_m9v4 :
    (1003506.85475 : ℝ) ≤ ∑ p ∈ (Finset.Ico 94000000 95000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 94000000 95000000).filter Nat.Prime, log (p : ℝ)) ≤ 1003506.85480 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 95000000 1 26 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 95000000 1 26 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 95000000 1 26 = 18369387449564593 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 95000000 1 26 = 18369387449565052 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 95000000 1 26 : ℝ) / 1000000000000000 ≤ log (95000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (95000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 95000000 1 26 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 94000000 95000000 133859030762659205424476566630203897862562716 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 94000000) (a := 95000000) (C := 54645) (K := 133859030762659205424476566630203897862562716) 26 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_94) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (1003506.85475 : ℝ) ≤ (54645 : ℝ) * ((18369387449564593 : ℝ) / 1000000000000000) - (133859030762659205424476566630203897862562716 : ℝ) / (60 * (95000000 : ℝ) ^ 5) - (54645 : ℝ) * (((1000000 : ℝ) / (95000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (95000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (54645 : ℝ) * ((18369387449565052 : ℝ) / 1000000000000000) - (133859030762659205424476566630203897862562716 : ℝ) / (60 * (95000000 : ℝ) ^ 5) + (54645 : ℝ) * (((1000000 : ℝ) / (95000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (95000000 : ℝ)))) ≤ 1003506.85480 by norm_num)⟩

private theorem thetaBlock_95_m9v4 :
    (1000535.84532 : ℝ) ≤ ∑ p ∈ (Finset.Ico 95000000 96000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 95000000 96000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000535.84537 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 96000000 1 26 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 96000000 1 26 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 96000000 1 26 = 18379858749431889 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 96000000 1 26 = 18379858749432348 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 96000000 1 26 : ℝ) / 1000000000000000 ≤ log (96000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (96000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 96000000 1 26 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 95000000 96000000 139048741068681048630925707400520020762193232 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 95000000) (a := 96000000) (C := 54452) (K := 139048741068681048630925707400520020762193232) 26 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_95) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (1000535.84532 : ℝ) ≤ (54452 : ℝ) * ((18379858749431889 : ℝ) / 1000000000000000) - (139048741068681048630925707400520020762193232 : ℝ) / (60 * (96000000 : ℝ) ^ 5) - (54452 : ℝ) * (((1000000 : ℝ) / (96000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (96000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (54452 : ℝ) * ((18379858749432348 : ℝ) / 1000000000000000) - (139048741068681048630925707400520020762193232 : ℝ) / (60 * (96000000 : ℝ) ^ 5) + (54452 : ℝ) * (((1000000 : ℝ) / (96000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (96000000 : ℝ)))) ≤ 1000535.84537 by norm_num)⟩

private theorem thetaBlock_96_m9v4 :
    (999485.37678 : ℝ) ≤ ∑ p ∈ (Finset.Ico 96000000 97000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 96000000 97000000).filter Nat.Prime, log (p : ℝ)) ≤ 999485.37683 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 97000000 1 26 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 97000000 1 26 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 97000000 1 26 = 18390221536467436 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 97000000 1 26 = 18390221536467895 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 97000000 1 26 : ℝ) / 1000000000000000 ≤ log (97000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (97000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 97000000 1 26 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 96000000 97000000 144590270941267281512398828272071813359303592 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 96000000) (a := 97000000) (C := 54364) (K := 144590270941267281512398828272071813359303592) 26 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_96) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (999485.37678 : ℝ) ≤ (54364 : ℝ) * ((18390221536467436 : ℝ) / 1000000000000000) - (144590270941267281512398828272071813359303592 : ℝ) / (60 * (97000000 : ℝ) ^ 5) - (54364 : ℝ) * (((1000000 : ℝ) / (97000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (97000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (54364 : ℝ) * ((18390221536467895 : ℝ) / 1000000000000000) - (144590270941267281512398828272071813359303592 : ℝ) / (60 * (97000000 : ℝ) ^ 5) + (54364 : ℝ) * (((1000000 : ℝ) / (97000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (97000000 : ℝ)))) ≤ 999485.37683 by norm_num)⟩

private theorem thetaBlock_97_m9v4 :
    (1001278.11222 : ℝ) ≤ ∑ p ∈ (Finset.Ico 97000000 98000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 97000000 98000000).filter Nat.Prime, log (p : ℝ)) ≤ 1001278.11227 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 98000000 1 26 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 98000000 1 26 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 98000000 1 26 = 18400478036634625 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 98000000 1 26 = 18400478036635084 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 98000000 1 26 : ℝ) / 1000000000000000 ≤ log (98000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (98000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 98000000 1 26 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 97000000 98000000 150940906436647541505076190589551317758972428 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 97000000) (a := 98000000) (C := 54431) (K := 150940906436647541505076190589551317758972428) 26 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_97) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (1001278.11222 : ℝ) ≤ (54431 : ℝ) * ((18400478036634625 : ℝ) / 1000000000000000) - (150940906436647541505076190589551317758972428 : ℝ) / (60 * (98000000 : ℝ) ^ 5) - (54431 : ℝ) * (((1000000 : ℝ) / (98000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (98000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (54431 : ℝ) * ((18400478036635084 : ℝ) / 1000000000000000) - (150940906436647541505076190589551317758972428 : ℝ) / (60 * (98000000 : ℝ) ^ 5) + (54431 : ℝ) * (((1000000 : ℝ) / (98000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (98000000 : ℝ)))) ≤ 1001278.11227 by norm_num)⟩

private theorem thetaBlock_98_m9v4 :
    (996237.60520 : ℝ) ≤ ∑ p ∈ (Finset.Ico 98000000 99000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 98000000 99000000).filter Nat.Prime, log (p : ℝ)) ≤ 996237.60525 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 99000000 1 26 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 99000000 1 26 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 99000000 1 26 = 18410630408098644 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 99000000 1 26 = 18410630408099103 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 99000000 1 26 : ℝ) / 1000000000000000 ≤ log (99000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (99000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 99000000 1 26 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 98000000 99000000 156677631823641679878559683919810150675342404 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 98000000) (a := 99000000) (C := 54127) (K := 156677631823641679878559683919810150675342404) 26 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_98) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (996237.60520 : ℝ) ≤ (54127 : ℝ) * ((18410630408098644 : ℝ) / 1000000000000000) - (156677631823641679878559683919810150675342404 : ℝ) / (60 * (99000000 : ℝ) ^ 5) - (54127 : ℝ) * (((1000000 : ℝ) / (99000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (99000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (54127 : ℝ) * ((18410630408099103 : ℝ) / 1000000000000000) - (156677631823641679878559683919810150675342404 : ℝ) / (60 * (99000000 : ℝ) ^ 5) + (54127 : ℝ) * (((1000000 : ℝ) / (99000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (99000000 : ℝ)))) ≤ 996237.60525 by norm_num)⟩

private theorem thetaBlock_99_m9v4 :
    (1000559.90937 : ℝ) ≤ ∑ p ∈ (Finset.Ico 99000000 100000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Finset.Ico 99000000 100000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000559.90942 := by
  have hreg : LeanLab.LiuWang2002.P2M655.DusartCert.redOK 100000000 1 26 = true := by decide +kernel
  have hlb := LeanLab.LiuWang2002.P2M655.DusartCert.log_bounds 1000000000000000 100000000 1 26 hreg
  have hLQ : LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 100000000 1 26 = 18420680743952145 := by decide +kernel
  have hHQ : LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 100000000 1 26 = 18420680743952604 := by decide +kernel
  have hloglo : (LeanLab.LiuWang2002.P2M655.DusartCert.logLo 1000000000000000 100000000 1 26 : ℝ) / 1000000000000000 ≤ log (100000000 : ℝ) := by have h := hlb.1; rw [hLQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hloghi : log (100000000 : ℝ) ≤ (LeanLab.LiuWang2002.P2M655.DusartCert.logHi 1000000000000000 100000000 1 26 : ℝ) / 1000000000000000 := by have h := hlb.2; rw [hHQ] at h; norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000)]; linarith
  have hK := theta_K_from_digits_m9v4 99000000 100000000 163510070114093755443136136688954784657510568 rfl (by norm_num) (by norm_num) (by decide +kernel)
  have hbnd := theta_window_bound_m9v4 (lo := 99000000) (a := 100000000) (C := 54332) (K := 163510070114093755443136136688954784657510568) 26 rfl (by norm_num) (LeanLab.BS2022GRH.SchoenfeldWindowCounts883.blockCount_99) hK hloglo hloghi
  rw [hLQ, hHQ] at hbnd
  exact ⟨(show (1000559.90937 : ℝ) ≤ (54332 : ℝ) * ((18420680743952145 : ℝ) / 1000000000000000) - (163510070114093755443136136688954784657510568 : ℝ) / (60 * (100000000 : ℝ) ^ 5) - (54332 : ℝ) * (((1000000 : ℝ) / (100000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (100000000 : ℝ)))) by norm_num).trans hbnd.1, hbnd.2.trans (show (54332 : ℝ) * ((18420680743952604 : ℝ) / 1000000000000000) - (163510070114093755443136136688954784657510568 : ℝ) / (60 * (100000000 : ℝ) ^ 5) + (54332 : ℝ) * (((1000000 : ℝ) / (100000000 : ℝ)) ^ 6 / (6 * (1 - (1000000 : ℝ) / (100000000 : ℝ)))) ≤ 1000559.90942 by norm_num)⟩

end

/-- LEAF: Schoenfeld 1976 p. 340 line 1, the value of θ ξ at ξ = 10⁸ used in ξ'`.
`99987730.01 ≤ θ 10⁸ ≤ 99987730.03`. MEDIUM, a sum of log p over primes to 10⁸. -/
theorem theta_1e8 : 99987730.01 ≤ Chebyshev.theta (10 ^ 8) ∧
    Chebyshev.theta (10 ^ 8) ≤ 99987730.03 := by
  let B : ℕ → ℝ := fun k =>
    ∑ p ∈ (Finset.Ico (k * 1000000) ((k + 1) * 1000000)).filter Nat.Prime, log (p : ℝ)
  have h0lo : (998484.175025 : ℝ) ≤ B 0 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_0_z3v8).1
  have h0hi : B 0 ≤ 998484.175026 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_0_z3v8).2
  have h1lo : (1000103.547111 : ℝ) ≤ B 1 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_1_z3v8).1
  have h1hi : B 1 ≤ 1000103.547112 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_1_z3v8).2
  have h2lo : (999519.808314 : ℝ) ≤ B 2 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_2_z3v8).1
  have h2hi : B 2 ≤ 999519.808315 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_2_z3v8).2
  have h3lo : (999215.961632 : ℝ) ≤ B 3 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_3_z3v8).1
  have h3hi : B 3 ≤ 999215.961633 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_3_z3v8).2
  have h4lo : (1001247.594716 : ℝ) ≤ B 4 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_4_z3v8).1
  have h4hi : B 4 ≤ 1001247.594717 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_4_z3v8).2
  have h5lo : (998412.705197 : ℝ) ≤ B 5 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_5_z3v8).1
  have h5hi : B 5 ≤ 998412.705198 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_5_z3v8).2
  have h6lo : (1000768.206536 : ℝ) ≤ B 6 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_6_z3v8).1
  have h6hi : B 6 ≤ 1000768.206537 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_6_z3v8).2
  have h7lo : (999305.247756 : ℝ) ≤ B 7 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_7_z3v8).1
  have h7hi : B 7 ≤ 999305.247757 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_7_z3v8).2
  have h8lo : (1000568.323773 : ℝ) ≤ B 8 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_8_z3v8).1
  have h8hi : B 8 ≤ 1000568.323774 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_8_z3v8).2
  have h9lo : (997553.74779 : ℝ) ≤ B 9 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_9_z3v8).1
  have h9hi : B 9 ≤ 997553.747791 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_9_z3v8).2
  have h10lo : (1001317.922657 : ℝ) ≤ B 10 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_10_z3v8).1
  have h10hi : B 10 ≤ 1001317.922658 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_10_z3v8).2
  have h11lo : (1000536.520825 : ℝ) ≤ B 11 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_11_z3v8).1
  have h11hi : B 11 ≤ 1000536.520826 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_11_z3v8).2
  have h12lo : (999934.110439 : ℝ) ≤ B 12 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_12_z3v8).1
  have h12hi : B 12 ≤ 999934.110440 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_12_z3v8).2
  have h13lo : (998623.49208 : ℝ) ≤ B 13 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_13_z3v8).1
  have h13hi : B 13 ≤ 998623.492081 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_13_z3v8).2
  have h14lo : (999703.426649 : ℝ) ≤ B 14 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_14_z3v8).1
  have h14hi : B 14 ≤ 999703.426650 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_14_z3v8).2
  have h15lo : (1000423.849383 : ℝ) ≤ B 15 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_15_z3v8).1
  have h15hi : B 15 ≤ 1000423.849384 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_15_z3v8).2
  have h16lo : (1000183.226634 : ℝ) ≤ B 16 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_16_z3v8).1
  have h16hi : B 16 ≤ 1000183.226635 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_16_z3v8).2
  have h17lo : (1001538.721166 : ℝ) ≤ B 17 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_17_z3v8).1
  have h17hi : B 17 ≤ 1001538.721167 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_17_z3v8).2
  have h18lo : (998686.514992 : ℝ) ≤ B 18 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_18_z3v8).1
  have h18hi : B 18 ≤ 998686.514993 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_18_z3v8).2
  have h19lo : (999713.779467 : ℝ) ≤ B 19 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_19_z3v8).1
  have h19hi : B 19 ≤ 999713.779468 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_19_z3v8).2
  have h20lo : (998970.493169 : ℝ) ≤ B 20 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_20_z3v8).1
  have h20hi : B 20 ≤ 998970.493170 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_20_z3v8).2
  have h21lo : (1001494.439986 : ℝ) ≤ B 21 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_21_z3v8).1
  have h21hi : B 21 ≤ 1001494.439987 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_21_z3v8).2
  have h22lo : (998132.060535 : ℝ) ≤ B 22 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_22_z3v8).1
  have h22hi : B 22 ≤ 998132.060536 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_22_z3v8).2
  have h23lo : (999692.131078 : ℝ) ≤ B 23 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_23_z3v8).1
  have h23hi : B 23 ≤ 999692.131079 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_23_z3v8).2
  have h24lo : (1000513.141077 : ℝ) ≤ B 24 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_24_z3v8).1
  have h24hi : B 24 ≤ 1000513.141078 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_24_z3v8).2
  have h25lo : (999372.786939 : ℝ) ≤ B 25 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_25_z3v8).1
  have h25hi : B 25 ≤ 999372.786940 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_25_z3v8).2
  have h26lo : (1000566.757792 : ℝ) ≤ B 26 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_26_z3v8).1
  have h26hi : B 26 ≤ 1000566.757793 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_26_z3v8).2
  have h27lo : (999771.274017 : ℝ) ≤ B 27 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_27_z3v8).1
  have h27hi : B 27 ≤ 999771.274018 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_27_z3v8).2
  have h28lo : (999812.588242 : ℝ) ≤ B 28 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_28_z3v8).1
  have h28hi : B 28 ≤ 999812.588243 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_28_z3v8).2
  have h29lo : (1000740.685159 : ℝ) ≤ B 29 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_29_z3v8).1
  have h29hi : B 29 ≤ 1000740.685160 := by simpa only [B] using (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_29_z3v8).2
  have h30lo : (1001591.44709 : ℝ) ≤ B 30 := by simpa only [B] using (thetaBlock_30_m9v4).1
  have h30hi : B 30 ≤ 1001591.44714 := by simpa only [B] using (thetaBlock_30_m9v4).2
  have h31lo : (998566.03124 : ℝ) ≤ B 31 := by simpa only [B] using (thetaBlock_31_m9v4).1
  have h31hi : B 31 ≤ 998566.03129 := by simpa only [B] using (thetaBlock_31_m9v4).2
  have h32lo : (1000649.58172 : ℝ) ≤ B 32 := by simpa only [B] using (thetaBlock_32_m9v4).1
  have h32hi : B 32 ≤ 1000649.58177 := by simpa only [B] using (thetaBlock_32_m9v4).2
  have h33lo : (999976.35983 : ℝ) ≤ B 33 := by simpa only [B] using (thetaBlock_33_m9v4).1
  have h33hi : B 33 ≤ 999976.35988 := by simpa only [B] using (thetaBlock_33_m9v4).2
  have h34lo : (996191.54945 : ℝ) ≤ B 34 := by simpa only [B] using (thetaBlock_34_m9v4).1
  have h34hi : B 34 ≤ 996191.54950 := by simpa only [B] using (thetaBlock_34_m9v4).2
  have h35lo : (999412.13452 : ℝ) ≤ B 35 := by simpa only [B] using (thetaBlock_35_m9v4).1
  have h35hi : B 35 ≤ 999412.13457 := by simpa only [B] using (thetaBlock_35_m9v4).2
  have h36lo : (998813.88235 : ℝ) ≤ B 36 := by simpa only [B] using (thetaBlock_36_m9v4).1
  have h36hi : B 36 ≤ 998813.88240 := by simpa only [B] using (thetaBlock_36_m9v4).2
  have h37lo : (1000050.14319 : ℝ) ≤ B 37 := by simpa only [B] using (thetaBlock_37_m9v4).1
  have h37hi : B 37 ≤ 1000050.14324 := by simpa only [B] using (thetaBlock_37_m9v4).2
  have h38lo : (1003184.37073 : ℝ) ≤ B 38 := by simpa only [B] using (thetaBlock_38_m9v4).1
  have h38hi : B 38 ≤ 1003184.37078 := by simpa only [B] using (thetaBlock_38_m9v4).2
  have h39lo : (1001438.27369 : ℝ) ≤ B 39 := by simpa only [B] using (thetaBlock_39_m9v4).1
  have h39hi : B 39 ≤ 1001438.27374 := by simpa only [B] using (thetaBlock_39_m9v4).2
  have h40lo : (1000243.08664 : ℝ) ≤ B 40 := by simpa only [B] using (thetaBlock_40_m9v4).1
  have h40hi : B 40 ≤ 1000243.08669 := by simpa only [B] using (thetaBlock_40_m9v4).2
  have h41lo : (997460.75965 : ℝ) ≤ B 41 := by simpa only [B] using (thetaBlock_41_m9v4).1
  have h41hi : B 41 ≤ 997460.75970 := by simpa only [B] using (thetaBlock_41_m9v4).2
  have h42lo : (999710.05363 : ℝ) ≤ B 42 := by simpa only [B] using (thetaBlock_42_m9v4).1
  have h42hi : B 42 ≤ 999710.05368 := by simpa only [B] using (thetaBlock_42_m9v4).2
  have h43lo : (999874.46542 : ℝ) ≤ B 43 := by simpa only [B] using (thetaBlock_43_m9v4).1
  have h43hi : B 43 ≤ 999874.46547 := by simpa only [B] using (thetaBlock_43_m9v4).2
  have h44lo : (999881.08677 : ℝ) ≤ B 44 := by simpa only [B] using (thetaBlock_44_m9v4).1
  have h44hi : B 44 ≤ 999881.08682 := by simpa only [B] using (thetaBlock_44_m9v4).2
  have h45lo : (1003204.84786 : ℝ) ≤ B 45 := by simpa only [B] using (thetaBlock_45_m9v4).1
  have h45hi : B 45 ≤ 1003204.84791 := by simpa only [B] using (thetaBlock_45_m9v4).2
  have h46lo : (999976.51963 : ℝ) ≤ B 46 := by simpa only [B] using (thetaBlock_46_m9v4).1
  have h46hi : B 46 ≤ 999976.51968 := by simpa only [B] using (thetaBlock_46_m9v4).2
  have h47lo : (997840.25991 : ℝ) ≤ B 47 := by simpa only [B] using (thetaBlock_47_m9v4).1
  have h47hi : B 47 ≤ 997840.25996 := by simpa only [B] using (thetaBlock_47_m9v4).2
  have h48lo : (997884.10899 : ℝ) ≤ B 48 := by simpa only [B] using (thetaBlock_48_m9v4).1
  have h48hi : B 48 ≤ 997884.10904 := by simpa only [B] using (thetaBlock_48_m9v4).2
  have h49lo : (1002861.65878 : ℝ) ≤ B 49 := by simpa only [B] using (thetaBlock_49_m9v4).1
  have h49hi : B 49 ≤ 1002861.65883 := by simpa only [B] using (thetaBlock_49_m9v4).2
  have h50lo : (999683.81533 : ℝ) ≤ B 50 := by simpa only [B] using (thetaBlock_50_m9v4).1
  have h50hi : B 50 ≤ 999683.81538 := by simpa only [B] using (thetaBlock_50_m9v4).2
  have h51lo : (1000594.07465 : ℝ) ≤ B 51 := by simpa only [B] using (thetaBlock_51_m9v4).1
  have h51hi : B 51 ≤ 1000594.07470 := by simpa only [B] using (thetaBlock_51_m9v4).2
  have h52lo : (999188.74788 : ℝ) ≤ B 52 := by simpa only [B] using (thetaBlock_52_m9v4).1
  have h52hi : B 52 ≤ 999188.74793 := by simpa only [B] using (thetaBlock_52_m9v4).2
  have h53lo : (999216.99760 : ℝ) ≤ B 53 := by simpa only [B] using (thetaBlock_53_m9v4).1
  have h53hi : B 53 ≤ 999216.99765 := by simpa only [B] using (thetaBlock_53_m9v4).2
  have h54lo : (997513.91505 : ℝ) ≤ B 54 := by simpa only [B] using (thetaBlock_54_m9v4).1
  have h54hi : B 54 ≤ 997513.91510 := by simpa only [B] using (thetaBlock_54_m9v4).2
  have h55lo : (1000903.29914 : ℝ) ≤ B 55 := by simpa only [B] using (thetaBlock_55_m9v4).1
  have h55hi : B 55 ≤ 1000903.29919 := by simpa only [B] using (thetaBlock_55_m9v4).2
  have h56lo : (1001459.32582 : ℝ) ≤ B 56 := by simpa only [B] using (thetaBlock_56_m9v4).1
  have h56hi : B 56 ≤ 1001459.32587 := by simpa only [B] using (thetaBlock_56_m9v4).2
  have h57lo : (998797.97392 : ℝ) ≤ B 57 := by simpa only [B] using (thetaBlock_57_m9v4).1
  have h57hi : B 57 ≤ 998797.97397 := by simpa only [B] using (thetaBlock_57_m9v4).2
  have h58lo : (1001139.59842 : ℝ) ≤ B 58 := by simpa only [B] using (thetaBlock_58_m9v4).1
  have h58hi : B 58 ≤ 1001139.59847 := by simpa only [B] using (thetaBlock_58_m9v4).2
  have h59lo : (998920.52440 : ℝ) ≤ B 59 := by simpa only [B] using (thetaBlock_59_m9v4).1
  have h59hi : B 59 ≤ 998920.52445 := by simpa only [B] using (thetaBlock_59_m9v4).2
  have h60lo : (1002162.34212 : ℝ) ≤ B 60 := by simpa only [B] using (thetaBlock_60_m9v4).1
  have h60hi : B 60 ≤ 1002162.34217 := by simpa only [B] using (thetaBlock_60_m9v4).2
  have h61lo : (996353.89599 : ℝ) ≤ B 61 := by simpa only [B] using (thetaBlock_61_m9v4).1
  have h61hi : B 61 ≤ 996353.89604 := by simpa only [B] using (thetaBlock_61_m9v4).2
  have h62lo : (999959.47417 : ℝ) ≤ B 62 := by simpa only [B] using (thetaBlock_62_m9v4).1
  have h62hi : B 62 ≤ 999959.47422 := by simpa only [B] using (thetaBlock_62_m9v4).2
  have h63lo : (1002174.02896 : ℝ) ≤ B 63 := by simpa only [B] using (thetaBlock_63_m9v4).1
  have h63hi : B 63 ≤ 1002174.02901 := by simpa only [B] using (thetaBlock_63_m9v4).2
  have h64lo : (997434.44409 : ℝ) ≤ B 64 := by simpa only [B] using (thetaBlock_64_m9v4).1
  have h64hi : B 64 ≤ 997434.44414 := by simpa only [B] using (thetaBlock_64_m9v4).2
  have h65lo : (1000106.21400 : ℝ) ≤ B 65 := by simpa only [B] using (thetaBlock_65_m9v4).1
  have h65hi : B 65 ≤ 1000106.21405 := by simpa only [B] using (thetaBlock_65_m9v4).2
  have h66lo : (1002298.10328 : ℝ) ≤ B 66 := by simpa only [B] using (thetaBlock_66_m9v4).1
  have h66hi : B 66 ≤ 1002298.10333 := by simpa only [B] using (thetaBlock_66_m9v4).2
  have h67lo : (1001885.52191 : ℝ) ≤ B 67 := by simpa only [B] using (thetaBlock_67_m9v4).1
  have h67hi : B 67 ≤ 1001885.52196 := by simpa only [B] using (thetaBlock_67_m9v4).2
  have h68lo : (998318.59539 : ℝ) ≤ B 68 := by simpa only [B] using (thetaBlock_68_m9v4).1
  have h68hi : B 68 ≤ 998318.59544 := by simpa only [B] using (thetaBlock_68_m9v4).2
  have h69lo : (1000167.59465 : ℝ) ≤ B 69 := by simpa only [B] using (thetaBlock_69_m9v4).1
  have h69hi : B 69 ≤ 1000167.59470 := by simpa only [B] using (thetaBlock_69_m9v4).2
  have h70lo : (999494.88118 : ℝ) ≤ B 70 := by simpa only [B] using (thetaBlock_70_m9v4).1
  have h70hi : B 70 ≤ 999494.88123 := by simpa only [B] using (thetaBlock_70_m9v4).2
  have h71lo : (999839.75183 : ℝ) ≤ B 71 := by simpa only [B] using (thetaBlock_71_m9v4).1
  have h71hi : B 71 ≤ 999839.75188 := by simpa only [B] using (thetaBlock_71_m9v4).2
  have h72lo : (1003250.15503 : ℝ) ≤ B 72 := by simpa only [B] using (thetaBlock_72_m9v4).1
  have h72hi : B 72 ≤ 1003250.15508 := by simpa only [B] using (thetaBlock_72_m9v4).2
  have h73lo : (999192.37104 : ℝ) ≤ B 73 := by simpa only [B] using (thetaBlock_73_m9v4).1
  have h73hi : B 73 ≤ 999192.37109 := by simpa only [B] using (thetaBlock_73_m9v4).2
  have h74lo : (997853.52362 : ℝ) ≤ B 74 := by simpa only [B] using (thetaBlock_74_m9v4).1
  have h74hi : B 74 ≤ 997853.52367 := by simpa only [B] using (thetaBlock_74_m9v4).2
  have h75lo : (1003249.10857 : ℝ) ≤ B 75 := by simpa only [B] using (thetaBlock_75_m9v4).1
  have h75hi : B 75 ≤ 1003249.10862 := by simpa only [B] using (thetaBlock_75_m9v4).2
  have h76lo : (997024.45973 : ℝ) ≤ B 76 := by simpa only [B] using (thetaBlock_76_m9v4).1
  have h76hi : B 76 ≤ 997024.45978 := by simpa only [B] using (thetaBlock_76_m9v4).2
  have h77lo : (999281.36649 : ℝ) ≤ B 77 := by simpa only [B] using (thetaBlock_77_m9v4).1
  have h77hi : B 77 ≤ 999281.36654 := by simpa only [B] using (thetaBlock_77_m9v4).2
  have h78lo : (998005.15643 : ℝ) ≤ B 78 := by simpa only [B] using (thetaBlock_78_m9v4).1
  have h78hi : B 78 ≤ 998005.15648 := by simpa only [B] using (thetaBlock_78_m9v4).2
  have h79lo : (999391.07430 : ℝ) ≤ B 79 := by simpa only [B] using (thetaBlock_79_m9v4).1
  have h79hi : B 79 ≤ 999391.07435 := by simpa only [B] using (thetaBlock_79_m9v4).2
  have h80lo : (1001698.69881 : ℝ) ≤ B 80 := by simpa only [B] using (thetaBlock_80_m9v4).1
  have h80hi : B 80 ≤ 1001698.69886 := by simpa only [B] using (thetaBlock_80_m9v4).2
  have h81lo : (1002267.87570 : ℝ) ≤ B 81 := by simpa only [B] using (thetaBlock_81_m9v4).1
  have h81hi : B 81 ≤ 1002267.87575 := by simpa only [B] using (thetaBlock_81_m9v4).2
  have h82lo : (1000497.35658 : ℝ) ≤ B 82 := by simpa only [B] using (thetaBlock_82_m9v4).1
  have h82hi : B 82 ≤ 1000497.35663 := by simpa only [B] using (thetaBlock_82_m9v4).2
  have h83lo : (999973.69019 : ℝ) ≤ B 83 := by simpa only [B] using (thetaBlock_83_m9v4).1
  have h83hi : B 83 ≤ 999973.69024 := by simpa only [B] using (thetaBlock_83_m9v4).2
  have h84lo : (996427.55541 : ℝ) ≤ B 84 := by simpa only [B] using (thetaBlock_84_m9v4).1
  have h84hi : B 84 ≤ 996427.55546 := by simpa only [B] using (thetaBlock_84_m9v4).2
  have h85lo : (999754.42166 : ℝ) ≤ B 85 := by simpa only [B] using (thetaBlock_85_m9v4).1
  have h85hi : B 85 ≤ 999754.42171 := by simpa only [B] using (thetaBlock_85_m9v4).2
  have h86lo : (999860.63634 : ℝ) ≤ B 86 := by simpa only [B] using (thetaBlock_86_m9v4).1
  have h86hi : B 86 ≤ 999860.63639 := by simpa only [B] using (thetaBlock_86_m9v4).2
  have h87lo : (999429.06475 : ℝ) ≤ B 87 := by simpa only [B] using (thetaBlock_87_m9v4).1
  have h87hi : B 87 ≤ 999429.06480 := by simpa only [B] using (thetaBlock_87_m9v4).2
  have h88lo : (1001532.13179 : ℝ) ≤ B 88 := by simpa only [B] using (thetaBlock_88_m9v4).1
  have h88hi : B 88 ≤ 1001532.13184 := by simpa only [B] using (thetaBlock_88_m9v4).2
  have h89lo : (995848.31165 : ℝ) ≤ B 89 := by simpa only [B] using (thetaBlock_89_m9v4).1
  have h89hi : B 89 ≤ 995848.31170 := by simpa only [B] using (thetaBlock_89_m9v4).2
  have h90lo : (1002241.84101 : ℝ) ≤ B 90 := by simpa only [B] using (thetaBlock_90_m9v4).1
  have h90hi : B 90 ≤ 1002241.84106 := by simpa only [B] using (thetaBlock_90_m9v4).2
  have h91lo : (1000515.18007 : ℝ) ≤ B 91 := by simpa only [B] using (thetaBlock_91_m9v4).1
  have h91hi : B 91 ≤ 1000515.18012 := by simpa only [B] using (thetaBlock_91_m9v4).2
  have h92lo : (998650.58762 : ℝ) ≤ B 92 := by simpa only [B] using (thetaBlock_92_m9v4).1
  have h92hi : B 92 ≤ 998650.58767 := by simpa only [B] using (thetaBlock_92_m9v4).2
  have h93lo : (998850.76485 : ℝ) ≤ B 93 := by simpa only [B] using (thetaBlock_93_m9v4).1
  have h93hi : B 93 ≤ 998850.76490 := by simpa only [B] using (thetaBlock_93_m9v4).2
  have h94lo : (1003506.85475 : ℝ) ≤ B 94 := by simpa only [B] using (thetaBlock_94_m9v4).1
  have h94hi : B 94 ≤ 1003506.85480 := by simpa only [B] using (thetaBlock_94_m9v4).2
  have h95lo : (1000535.84532 : ℝ) ≤ B 95 := by simpa only [B] using (thetaBlock_95_m9v4).1
  have h95hi : B 95 ≤ 1000535.84537 := by simpa only [B] using (thetaBlock_95_m9v4).2
  have h96lo : (999485.37678 : ℝ) ≤ B 96 := by simpa only [B] using (thetaBlock_96_m9v4).1
  have h96hi : B 96 ≤ 999485.37683 := by simpa only [B] using (thetaBlock_96_m9v4).2
  have h97lo : (1001278.11222 : ℝ) ≤ B 97 := by simpa only [B] using (thetaBlock_97_m9v4).1
  have h97hi : B 97 ≤ 1001278.11227 := by simpa only [B] using (thetaBlock_97_m9v4).2
  have h98lo : (996237.60520 : ℝ) ≤ B 98 := by simpa only [B] using (thetaBlock_98_m9v4).1
  have h98hi : B 98 ≤ 996237.60525 := by simpa only [B] using (thetaBlock_98_m9v4).2
  have h99lo : (1000559.90937 : ℝ) ≤ B 99 := by simpa only [B] using (thetaBlock_99_m9v4).1
  have h99hi : B 99 ≤ 1000559.90942 := by simpa only [B] using (thetaBlock_99_m9v4).2
  have hsum0 : (∑ k ∈ Finset.range 30, B k) = ∑ p ∈ (Finset.Ico 0 30000000).filter Nat.Prime, log (p : ℝ) := by
    rw [← block_sum_range_offset_m9v4 0 30]
    apply Finset.sum_congr rfl; intro k hk; dsimp only [B]; simp only [Nat.add_zero]
  have hsum70 : (∑ k ∈ Finset.range 70, B (k + 30)) = ∑ p ∈ (Finset.Ico 30000000 100000000).filter Nat.Prime, log (p : ℝ) := by
    rw [← block_sum_range_offset_m9v4 30 70]
  have hlow0 : (29994907.240136 : ℝ) ≤ ∑ k ∈ Finset.range 30, B k := by
    have hexp : (∑ k ∈ Finset.range 30, B k) = B 0 + B 1 + B 2 + B 3 + B 4 + B 5 + B 6 + B 7 + B 8 + B 9 + B 10 + B 11 + B 12 + B 13 + B 14 + B 15 + B 16 + B 17 + B 18 + B 19 + B 20 + B 21 + B 22 + B 23 + B 24 + B 25 + B 26 + B 27 + B 28 + B 29 := by simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hexp]
    exact (show (29994907.240136 : ℝ) ≤ (998484.175025 : ℝ) + (1000103.547111 : ℝ) + (999519.808314 : ℝ) + (999215.961632 : ℝ) + (1001247.594716 : ℝ) + (998412.705197 : ℝ) + (1000768.206536 : ℝ) + (999305.247756 : ℝ) + (1000568.323773 : ℝ) + (997553.74779 : ℝ) + (1001317.922657 : ℝ) + (1000536.520825 : ℝ) + (999934.110439 : ℝ) + (998623.49208 : ℝ) + (999703.426649 : ℝ) + (1000423.849383 : ℝ) + (1000183.226634 : ℝ) + (1001538.721166 : ℝ) + (998686.514992 : ℝ) + (999713.779467 : ℝ) + (998970.493169 : ℝ) + (1001494.439986 : ℝ) + (998132.060535 : ℝ) + (999692.131078 : ℝ) + (1000513.141077 : ℝ) + (999372.786939 : ℝ) + (1000566.757792 : ℝ) + (999771.274017 : ℝ) + (999812.588242 : ℝ) + (1000740.685159 : ℝ) by norm_num).trans (add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add (h0lo) h1lo)) h2lo)) h3lo)) h4lo)) h5lo)) h6lo)) h7lo)) h8lo)) h9lo)) h10lo)) h11lo)) h12lo)) h13lo)) h14lo)) h15lo)) h16lo)) h17lo)) h18lo)) h19lo)) h20lo)) h21lo)) h22lo)) h23lo)) h24lo)) h25lo)) h26lo)) h27lo)) h28lo)) h29lo)
  have hup0 : ∑ k ∈ Finset.range 30, B k ≤ (29994907.240166 : ℝ) := by
    have hexp : (∑ k ∈ Finset.range 30, B k) = B 0 + B 1 + B 2 + B 3 + B 4 + B 5 + B 6 + B 7 + B 8 + B 9 + B 10 + B 11 + B 12 + B 13 + B 14 + B 15 + B 16 + B 17 + B 18 + B 19 + B 20 + B 21 + B 22 + B 23 + B 24 + B 25 + B 26 + B 27 + B 28 + B 29 := by simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hexp]
    exact (add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add (h0hi) h1hi)) h2hi)) h3hi)) h4hi)) h5hi)) h6hi)) h7hi)) h8hi)) h9hi)) h10hi)) h11hi)) h12hi)) h13hi)) h14hi)) h15hi)) h16hi)) h17hi)) h18hi)) h19hi)) h20hi)) h21hi)) h22hi)) h23hi)) h24hi)) h25hi)) h26hi)) h27hi)) h28hi)) h29hi).trans (show (998484.175026 : ℝ) + (1000103.547112 : ℝ) + (999519.808315 : ℝ) + (999215.961633 : ℝ) + (1001247.594717 : ℝ) + (998412.705198 : ℝ) + (1000768.206537 : ℝ) + (999305.247757 : ℝ) + (1000568.323774 : ℝ) + (997553.747791 : ℝ) + (1001317.922658 : ℝ) + (1000536.520826 : ℝ) + (999934.110440 : ℝ) + (998623.492081 : ℝ) + (999703.426650 : ℝ) + (1000423.849384 : ℝ) + (1000183.226635 : ℝ) + (1001538.721167 : ℝ) + (998686.514993 : ℝ) + (999713.779468 : ℝ) + (998970.493170 : ℝ) + (1001494.439987 : ℝ) + (998132.060536 : ℝ) + (999692.131079 : ℝ) + (1000513.141078 : ℝ) + (999372.786940 : ℝ) + (1000566.757793 : ℝ) + (999771.274018 : ℝ) + (999812.588243 : ℝ) + (1000740.685160 : ℝ) ≤ (29994907.240166 : ℝ) by norm_num)
  have hlow70 : (69992822.77615 : ℝ) ≤ ∑ k ∈ Finset.range 70, B (k + 30) := by
    have hexp : (∑ k ∈ Finset.range 70, B (k + 30)) = B 30 + B 31 + B 32 + B 33 + B 34 + B 35 + B 36 + B 37 + B 38 + B 39 + B 40 + B 41 + B 42 + B 43 + B 44 + B 45 + B 46 + B 47 + B 48 + B 49 + B 50 + B 51 + B 52 + B 53 + B 54 + B 55 + B 56 + B 57 + B 58 + B 59 + B 60 + B 61 + B 62 + B 63 + B 64 + B 65 + B 66 + B 67 + B 68 + B 69 + B 70 + B 71 + B 72 + B 73 + B 74 + B 75 + B 76 + B 77 + B 78 + B 79 + B 80 + B 81 + B 82 + B 83 + B 84 + B 85 + B 86 + B 87 + B 88 + B 89 + B 90 + B 91 + B 92 + B 93 + B 94 + B 95 + B 96 + B 97 + B 98 + B 99 := by simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd]
    rw [hexp]
    exact (show (69992822.77615 : ℝ) ≤ (1001591.44709 : ℝ) + (998566.03124 : ℝ) + (1000649.58172 : ℝ) + (999976.35983 : ℝ) + (996191.54945 : ℝ) + (999412.13452 : ℝ) + (998813.88235 : ℝ) + (1000050.14319 : ℝ) + (1003184.37073 : ℝ) + (1001438.27369 : ℝ) + (1000243.08664 : ℝ) + (997460.75965 : ℝ) + (999710.05363 : ℝ) + (999874.46542 : ℝ) + (999881.08677 : ℝ) + (1003204.84786 : ℝ) + (999976.51963 : ℝ) + (997840.25991 : ℝ) + (997884.10899 : ℝ) + (1002861.65878 : ℝ) + (999683.81533 : ℝ) + (1000594.07465 : ℝ) + (999188.74788 : ℝ) + (999216.99760 : ℝ) + (997513.91505 : ℝ) + (1000903.29914 : ℝ) + (1001459.32582 : ℝ) + (998797.97392 : ℝ) + (1001139.59842 : ℝ) + (998920.52440 : ℝ) + (1002162.34212 : ℝ) + (996353.89599 : ℝ) + (999959.47417 : ℝ) + (1002174.02896 : ℝ) + (997434.44409 : ℝ) + (1000106.21400 : ℝ) + (1002298.10328 : ℝ) + (1001885.52191 : ℝ) + (998318.59539 : ℝ) + (1000167.59465 : ℝ) + (999494.88118 : ℝ) + (999839.75183 : ℝ) + (1003250.15503 : ℝ) + (999192.37104 : ℝ) + (997853.52362 : ℝ) + (1003249.10857 : ℝ) + (997024.45973 : ℝ) + (999281.36649 : ℝ) + (998005.15643 : ℝ) + (999391.07430 : ℝ) + (1001698.69881 : ℝ) + (1002267.87570 : ℝ) + (1000497.35658 : ℝ) + (999973.69019 : ℝ) + (996427.55541 : ℝ) + (999754.42166 : ℝ) + (999860.63634 : ℝ) + (999429.06475 : ℝ) + (1001532.13179 : ℝ) + (995848.31165 : ℝ) + (1002241.84101 : ℝ) + (1000515.18007 : ℝ) + (998650.58762 : ℝ) + (998850.76485 : ℝ) + (1003506.85475 : ℝ) + (1000535.84532 : ℝ) + (999485.37678 : ℝ) + (1001278.11222 : ℝ) + (996237.60520 : ℝ) + (1000559.90937 : ℝ) by norm_num).trans (add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add (h30lo) h31lo)) h32lo)) h33lo)) h34lo)) h35lo)) h36lo)) h37lo)) h38lo)) h39lo)) h40lo)) h41lo)) h42lo)) h43lo)) h44lo)) h45lo)) h46lo)) h47lo)) h48lo)) h49lo)) h50lo)) h51lo)) h52lo)) h53lo)) h54lo)) h55lo)) h56lo)) h57lo)) h58lo)) h59lo)) h60lo)) h61lo)) h62lo)) h63lo)) h64lo)) h65lo)) h66lo)) h67lo)) h68lo)) h69lo)) h70lo)) h71lo)) h72lo)) h73lo)) h74lo)) h75lo)) h76lo)) h77lo)) h78lo)) h79lo)) h80lo)) h81lo)) h82lo)) h83lo)) h84lo)) h85lo)) h86lo)) h87lo)) h88lo)) h89lo)) h90lo)) h91lo)) h92lo)) h93lo)) h94lo)) h95lo)) h96lo)) h97lo)) h98lo)) h99lo)
  have hup70 : ∑ k ∈ Finset.range 70, B (k + 30) ≤ (69992822.77965 : ℝ) := by
    have hexp : (∑ k ∈ Finset.range 70, B (k + 30)) = B 30 + B 31 + B 32 + B 33 + B 34 + B 35 + B 36 + B 37 + B 38 + B 39 + B 40 + B 41 + B 42 + B 43 + B 44 + B 45 + B 46 + B 47 + B 48 + B 49 + B 50 + B 51 + B 52 + B 53 + B 54 + B 55 + B 56 + B 57 + B 58 + B 59 + B 60 + B 61 + B 62 + B 63 + B 64 + B 65 + B 66 + B 67 + B 68 + B 69 + B 70 + B 71 + B 72 + B 73 + B 74 + B 75 + B 76 + B 77 + B 78 + B 79 + B 80 + B 81 + B 82 + B 83 + B 84 + B 85 + B 86 + B 87 + B 88 + B 89 + B 90 + B 91 + B 92 + B 93 + B 94 + B 95 + B 96 + B 97 + B 98 + B 99 := by simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd]
    rw [hexp]
    exact (add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add ((add_le_add (h30hi) h31hi)) h32hi)) h33hi)) h34hi)) h35hi)) h36hi)) h37hi)) h38hi)) h39hi)) h40hi)) h41hi)) h42hi)) h43hi)) h44hi)) h45hi)) h46hi)) h47hi)) h48hi)) h49hi)) h50hi)) h51hi)) h52hi)) h53hi)) h54hi)) h55hi)) h56hi)) h57hi)) h58hi)) h59hi)) h60hi)) h61hi)) h62hi)) h63hi)) h64hi)) h65hi)) h66hi)) h67hi)) h68hi)) h69hi)) h70hi)) h71hi)) h72hi)) h73hi)) h74hi)) h75hi)) h76hi)) h77hi)) h78hi)) h79hi)) h80hi)) h81hi)) h82hi)) h83hi)) h84hi)) h85hi)) h86hi)) h87hi)) h88hi)) h89hi)) h90hi)) h91hi)) h92hi)) h93hi)) h94hi)) h95hi)) h96hi)) h97hi)) h98hi)) h99hi).trans (show (1001591.44714 : ℝ) + (998566.03129 : ℝ) + (1000649.58177 : ℝ) + (999976.35988 : ℝ) + (996191.54950 : ℝ) + (999412.13457 : ℝ) + (998813.88240 : ℝ) + (1000050.14324 : ℝ) + (1003184.37078 : ℝ) + (1001438.27374 : ℝ) + (1000243.08669 : ℝ) + (997460.75970 : ℝ) + (999710.05368 : ℝ) + (999874.46547 : ℝ) + (999881.08682 : ℝ) + (1003204.84791 : ℝ) + (999976.51968 : ℝ) + (997840.25996 : ℝ) + (997884.10904 : ℝ) + (1002861.65883 : ℝ) + (999683.81538 : ℝ) + (1000594.07470 : ℝ) + (999188.74793 : ℝ) + (999216.99765 : ℝ) + (997513.91510 : ℝ) + (1000903.29919 : ℝ) + (1001459.32587 : ℝ) + (998797.97397 : ℝ) + (1001139.59847 : ℝ) + (998920.52445 : ℝ) + (1002162.34217 : ℝ) + (996353.89604 : ℝ) + (999959.47422 : ℝ) + (1002174.02901 : ℝ) + (997434.44414 : ℝ) + (1000106.21405 : ℝ) + (1002298.10333 : ℝ) + (1001885.52196 : ℝ) + (998318.59544 : ℝ) + (1000167.59470 : ℝ) + (999494.88123 : ℝ) + (999839.75188 : ℝ) + (1003250.15508 : ℝ) + (999192.37109 : ℝ) + (997853.52367 : ℝ) + (1003249.10862 : ℝ) + (997024.45978 : ℝ) + (999281.36654 : ℝ) + (998005.15648 : ℝ) + (999391.07435 : ℝ) + (1001698.69886 : ℝ) + (1002267.87575 : ℝ) + (1000497.35663 : ℝ) + (999973.69024 : ℝ) + (996427.55546 : ℝ) + (999754.42171 : ℝ) + (999860.63639 : ℝ) + (999429.06480 : ℝ) + (1001532.13184 : ℝ) + (995848.31170 : ℝ) + (1002241.84106 : ℝ) + (1000515.18012 : ℝ) + (998650.58767 : ℝ) + (998850.76490 : ℝ) + (1003506.85480 : ℝ) + (1000535.84537 : ℝ) + (999485.37683 : ℝ) + (1001278.11227 : ℝ) + (996237.60525 : ℝ) + (1000559.90942 : ℝ) ≤ (69992822.77965 : ℝ) by norm_num)
  have hsplit := block_sum_add_m9v4 0 30000000 100000000 (by norm_num) (by norm_num)
  have htotal : Chebyshev.theta (10 ^ 8) = (∑ k ∈ Finset.range 30, B k) + (∑ k ∈ Finset.range 70, B (k + 30)) := by
    rw [theta_eq_blocksum_m9v4, ← hsplit, ← hsum0, ← hsum70]
  constructor
  · rw [htotal]
    exact (show (99987730.01 : ℝ) ≤ 29994907.240136 + 69992822.77615 by norm_num).trans (add_le_add hlow0 hlow70)
  · rw [htotal]
    linarith [hup0, hup70]

/-- PROVED: `18 ≤ log 10⁸`. -/
theorem log_1e8_ge : (18 : ℝ) ≤ log (10 ^ 8) := by
  rw [le_log_iff_exp_le (by norm_num), show (18 : ℝ) = ((18 : ℕ) : ℝ) by norm_num, ← exp_one_pow]
  have h := exp_one_lt_d9
  have h0 : 0 < exp 1 := exp_pos 1
  calc exp 1 ^ 18 ≤ (2.7182818286 : ℝ) ^ 18 := pow_le_pow_left₀ h0.le h.le 18
    _ ≤ 10 ^ 8 := by norm_num

/-- PROVED: `log 10⁸ ≤ 18.43`. -/
theorem log_1e8_le : log (10 ^ 8) ≤ (18.43 : ℝ) := by
  rw [log_le_iff_le_exp (by norm_num)]
  have he : (18.43 : ℝ) = 18 + 0.215 + 0.215 := by norm_num
  rw [he, exp_add, exp_add, show (18 : ℝ) = ((18 : ℕ) : ℝ) by norm_num, ← exp_one_pow]
  have h1 := exp_one_gt_d9
  have h2 : 1 + 0.215 + (0.215 : ℝ) ^ 2 / 2 ≤ exp 0.215 :=
    quadratic_le_exp_of_nonneg (by norm_num)
  have h3 : (2.7182818283 : ℝ) ^ 18 ≤ exp 1 ^ 18 := pow_le_pow_left₀ (by norm_num) h1.le 18
  have h4 : (0 : ℝ) ≤ (2.7182818283 : ℝ) ^ 18 := by positivity
  have h5 : (0 : ℝ) ≤ 1 + 0.215 + (0.215 : ℝ) ^ 2 / 2 := by norm_num
  calc (10 : ℝ) ^ 8 ≤ (2.7182818283 : ℝ) ^ 18 * (1 + 0.215 + (0.215 : ℝ) ^ 2 / 2)
        * (1 + 0.215 + (0.215 : ℝ) ^ 2 / 2) := by norm_num
    _ ≤ exp 1 ^ 18 * exp 0.215 * exp 0.215 := by gcongr

/-! ### Exponential bounds used for the 14-digit constants

`exp_upper_w` is the same real form of `Complex.exp_bound'` used by
`LeanLab.BS2022GRH.SchoenfeldLiS76.exp_upper_S114p`; `Real.sum_le_exp_of_nonneg` is the
matching lower bound. Both are applied only to explicit rational arguments. -/

private lemma exp_upper_w {u : ℝ} (hu : 0 ≤ u) {n : ℕ} (hn : u / (n.succ : ℝ) ≤ 1 / 2) :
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

/-- `exp c <= x` from `c >= 0`, `c / (n+1) <= 1/2` and the explicit partial sum. -/
private lemma exp_le_of_sum_le {c x : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : c / (n.succ : ℝ) ≤ 1 / 2)
    (h : (∑ m ∈ Finset.range n, c ^ m / m.factorial) + c ^ n / n.factorial * 2 ≤ x) :
    exp c ≤ x := (exp_upper_w hc hn).trans h

/-- `x <= exp c` from `0 <= c` and the explicit partial sum. -/
private lemma le_exp_of_le_sum {c x : ℝ} (hc : 0 ≤ c) (n : ℕ)
    (h : x ≤ ∑ m ∈ Finset.range n, c ^ m / m.factorial) : x ≤ exp c :=
  h.trans (Real.sum_le_exp_of_nonneg hc n)

/-- `log 2` to 14 digits. -/
private lemma log_two_encl : (0.69314718055994 : ℝ) ≤ log 2 ∧ log 2 ≤ 0.69314718055995 := by
  have hpos : (0 : ℝ) < 2 := by norm_num
  constructor
  · rw [Real.le_log_iff_exp_le hpos]
    refine exp_le_of_sum_le (c := (0.69314718055994 : ℝ)) (by norm_num) (n := 24) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · rw [Real.log_le_iff_le_exp hpos]
    refine le_exp_of_le_sum (c := (0.69314718055995 : ℝ)) (by norm_num) 24 ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

/-- `log (5/4)` to 13 digits. -/
private lemma log_five_four_encl :
    (0.2231435513142 : ℝ) ≤ log (5 / 4) ∧ log (5 / 4) ≤ 0.2231435513143 := by
  have hpos : (0 : ℝ) < 5 / 4 := by norm_num
  constructor
  · rw [Real.le_log_iff_exp_le hpos]
    refine exp_le_of_sum_le (c := (0.2231435513142 : ℝ)) (by norm_num) (n := 20) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · rw [Real.log_le_iff_le_exp hpos]
    refine le_exp_of_le_sum (c := (0.2231435513143 : ℝ)) (by norm_num) 20 ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

/-- `log 10^8 = 24 log 2 + 8 log (5/4)`, since `10^8 = 2^24 (5/4)^8`. -/
private lemma log_1e8_eq : log (10 ^ 8) = 24 * log 2 + 8 * log (5 / 4) := by
  rw [show (10 : ℝ) ^ 8 = 2 ^ 24 * (5 / 4) ^ 8 by norm_num,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  norm_num

/-- `log 10^8` to 11 digits, from `log 2` and `log (5/4)`. -/
private lemma log_1e8_encl : (18.4206807439521 : ℝ) ≤ log (10 ^ 8) ∧
    log (10 ^ 8) ≤ 18.4206807439533 := by
  obtain ⟨h1, h2⟩ := log_two_encl
  obtain ⟨h3, h4⟩ := log_five_four_encl
  rw [log_1e8_eq]
  constructor <;> linarith

/-! ### `1.041 <= li 2`

The upper bound `li 2 <= 1.046` is `LeanLab.BS2022GRH.LiTwo.liPV_two_le_1046`. For the lower
bound the chat needs `li 2 >= 1.041`. The route is `LeanLab.BS2022GRH.SchoenfeldLiS76`'s:
`li 2 = ∫₀¹ gli + ∫₁² gli`, with `∫₀¹ gli >= H_63 - log 64 + c/64` for any `c <= gli` on
`(0,1)` and `∫₁² gli` bounded below by the integral of an explicit polynomial minorant of
`exp s * gli (exp s)` on `(0, log 2]`. The constant here is `c = 1/4`, which is what
`log t <= 2 (sqrt t - 1)` gives, so no monotonicity argument is needed. -/

/-- `log t ≤ 2 (√t - 1)` for `0 < t ≤ 1`. -/
private lemma log_le_two_sqrt {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    log t ≤ 2 * (sqrt t - 1) := by
  have h0 : 0 < sqrt t := Real.sqrt_pos.mpr ht
  have hsp : sqrt t * sqrt t = t := Real.mul_self_sqrt ht.le
  have h : log (sqrt t) ≤ sqrt t - 1 := Real.log_le_sub_one_of_pos h0
  have hlog : log t = 2 * log (sqrt t) := by
    conv_lhs => rw [← hsp]
    rw [Real.log_mul h0.ne' h0.ne']
    ring
  rw [hlog]
  linarith

/-- `1/4 <= gli t` on `(0,1)`, from `log t ≤ 2 (√t - 1)`. -/
private lemma gli_ge_quarter_w {t : ℝ} (ht : 0 < t) (ht1 : t < 1) : 1 / 4 ≤ gli t := by
  have h0 : 0 < sqrt t := Real.sqrt_pos.mpr ht
  have hsp : sqrt t * sqrt t = t := Real.mul_self_sqrt ht.le
  have hL := log_le_two_sqrt ht ht1.le
  have hc : 2 * (sqrt t - 1) < 0 := by
    have : sqrt t < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt ht.le ht1
    linarith
  have h1 : 1 / (2 * (sqrt t - 1)) ≤ 1 / log t := one_div_le_one_div_of_neg_of_le hc hL
  have hs : sqrt t - 1 ≠ 0 := by linarith
  have hp : 0 < sqrt t + 1 := by linarith
  have hsq : (sqrt t) ^ 2 = t := by rw [sq]; exact hsp
  have e : t - 1 = (sqrt t - 1) * (sqrt t + 1) := by
    conv_lhs => rw [← hsq]
    ring
  have h2 : (1 : ℝ) / 4 ≤ 1 / (2 * (sqrt t + 1)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [h0]
  have h3 : 1 / (2 * (sqrt t - 1)) - 1 / (t - 1) = 1 / (2 * (sqrt t + 1)) := by
    have hne : t - 1 ≠ 0 := by rw [e]; exact mul_ne_zero hs hp.ne'
    field_simp
    nlinarith [hsq]
  unfold gli
  linarith

/-- `g t = Σ_{k<N} t^k + mfun t + t^N g t`. -/
private lemma gli_decomp_eq {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    gli t = (∑ k ∈ Finset.range 63, t ^ k) + LiTwo.mfun t + t ^ 63 * gli t := by
  have hgeom : (∑ k ∈ Finset.range 63, t ^ k) = (t ^ 63 - 1) / (t - 1) :=
    geom_sum_eq (by linarith : t ≠ 1) 63
  have hlog : log t ≠ 0 := (log_neg ht ht1).ne
  have hs : t - 1 ≠ 0 := by linarith
  rw [hgeom]
  unfold LiTwo.mfun gli
  field_simp
  ring

/-- `(Σ t^k) + mfun t + t^63/4 ≤ gli t` on `(0,1)`. -/
private lemma gli_ge_decomp_w {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    (∑ k ∈ Finset.range 63, t ^ k) + LiTwo.mfun t + t ^ 63 * (1 / 4) ≤ gli t := by
  have hg := gli_ge_quarter_w ht ht1
  have hid := gli_decomp_eq ht ht1
  have hp : 0 ≤ t ^ 63 := by positivity
  have hm := mul_le_mul_of_nonneg_left hg hp
  linarith

/-- `∫₀¹ t^63 = 1/64`. -/
private lemma integral_pow63_w : ∫ t in (0 : ℝ)..1, t ^ 63 = 1 / 64 := by
  rw [integral_pow]
  norm_num

/-- `H_63 - log 64 + 1/256 ≤ ∫₀¹ g`. -/
private lemma integral_left_ge_w :
    (∑ k ∈ Finset.range 63, (1 : ℝ) / (k + 1)) - log 64 + 1 / 256
      ≤ ∫ t in (0 : ℝ)..1, gli t := by
  have hP : IntervalIntegrable (fun t : ℝ => ∑ k ∈ Finset.range 63, t ^ k) volume 0 1 :=
    (continuous_finsetSum _ (fun k _ => continuous_pow k)).intervalIntegrable 0 1
  have hT : IntervalIntegrable (fun t : ℝ => t ^ 63 * (1 / 4)) volume 0 1 :=
    (by fun_prop : Continuous (fun t : ℝ => t ^ 63 * (1 / 4))).intervalIntegrable 0 1
  have hR : IntervalIntegrable
      (fun t : ℝ => (∑ k ∈ Finset.range 63, t ^ k) + LiTwo.mfun t + t ^ 63 * (1 / 4))
      volume 0 1 := (hP.add LiTwo.mfun_ii).add hT
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hR
    (gli_ii le_rfl zero_le_one) (fun t ht => gli_ge_decomp_w ht.1 ht.2)
  have htail : ∫ t in (0 : ℝ)..1, t ^ 63 * (1 / 4) = 1 / 256 := by
    rw [intervalIntegral.integral_mul_const, integral_pow63_w]
    norm_num
  rw [intervalIntegral.integral_add (hP.add LiTwo.mfun_ii) hT,
    intervalIntegral.integral_add hP LiTwo.mfun_ii, LiTwo.integral_geom, LiTwo.integral_mfun,
    htail] at hmono
  linarith

/-- `H_63 ≥ 4.7282659`. -/
private lemma harmonic63_ge_w : (4.7282659 : ℝ) ≤ ∑ k ∈ Finset.range 63, (1 : ℝ) / (k + 1) := by
  norm_num [Finset.sum_range_succ]

/-- Polynomial minorant of `exp s * gli (exp s)` on `(0, log 2]`. -/
private lemma Pmin_le_w {s : ℝ} (hs : 0 < s) :
    (∑ i ∈ Finset.range 8, s ^ i / ((i + 1).factorial : ℝ)) - 1 / 2 - s / 12
      ≤ exp s * gli (exp s) := by
  have hE := Real.sum_le_exp_of_nonneg hs.le 9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hE
  push_cast at hE
  set Q : ℝ := s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24 + s ^ 5 / 120 + s ^ 6 / 720
    + s ^ 7 / 5040 + s ^ 8 / 40320 with hQ
  set E : ℝ := exp s - 1 with hEdef
  have hQE : Q ≤ E := by rw [hQ, hEdef]; nlinarith [hE]
  have hQpos : 0 < Q := by positivity
  have hEpos : 0 < E := lt_of_lt_of_le hQpos hQE
  have hd : 0 < 12 - 6 * s + s ^ 2 := by nlinarith [sq_nonneg (s - 3)]
  have hpoly : 12 * s ≤ (12 - 6 * s + s ^ 2) * Q := by
    have h : (12 - 6 * s + s ^ 2) * Q - 12 * s = s ^ 4 * (s / 60 + s ^ 2 / 120 + s ^ 3 / 420
      + s ^ 4 / 2016 + s ^ 5 / 20160 + s ^ 6 / 40320) := by rw [hQ]; ring
    have : 0 ≤ s ^ 4 * (s / 60 + s ^ 2 / 120 + s ^ 3 / 420
      + s ^ 4 / 2016 + s ^ 5 / 20160 + s ^ 6 / 40320) := by positivity
    linarith
  have h2 : 1 / E ≤ (12 - 6 * s + s ^ 2) / (12 * s) := by
    rw [div_le_div_iff₀ hEpos (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hQE hd.le]
  have h1 : Q / s ≤ E / s := div_le_div_of_nonneg_right hQE hs.le
  have e1 : Q / s = ∑ i ∈ Finset.range 8, s ^ i / ((i + 1).factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    rw [hQ]; field_simp; ring
  have e2 : (12 - 6 * s + s ^ 2) / (12 * s) = 1 / s - 1 / 2 + s / 12 := by
    field_simp; ring
  have e3 : exp s * gli (exp s) = E / s + 1 / s - 1 - 1 / E := by
    unfold gli
    rw [Real.log_exp, ← hEdef]
    have : exp s = E + 1 := by rw [hEdef]; ring
    rw [this]
    field_simp
    ring
  rw [e3]
  have h1' : (∑ i ∈ Finset.range 8, s ^ i / ((i + 1).factorial : ℝ)) ≤ E / s := by
    rw [← e1]; exact h1
  have h2' : 1 / E ≤ 1 / s - 1 / 2 + s / 12 := by rw [← e2]; exact h2
  linarith

/-- The integral of the polynomial minorant over `[0, L]`. -/
private lemma integral_Pmin_w (L : ℝ) :
    ∫ s in (0 : ℝ)..L, ((∑ i ∈ Finset.range 8, s ^ i / ((i + 1).factorial : ℝ)) - 1 / 2 - s / 12)
    = L / 2 + 5 * L ^ 2 / 24 + L ^ 3 / 18 + L ^ 4 / 96 + L ^ 5 / 600 + L ^ 6 / 4320
      + L ^ 7 / 35280 + L ^ 8 / 322560 := by
  have hc : ∀ s : ℝ, (∑ i ∈ Finset.range 8, s ^ i / ((i + 1).factorial : ℝ)) - 1 / 2 - s / 12
      = 1 / 2 + 5 / 12 * s + 1 / 6 * s ^ 2 + 1 / 24 * s ^ 3
      + 1 / 120 * s ^ 4 + 1 / 720 * s ^ 5 + 1 / 5040 * s ^ 6 + 1 / 40320 * s ^ 7 := by
    intro s
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    ring
  simp only [hc]
  rw [intervalIntegral.integral_deriv_eq_sub' (fun x : ℝ => (1/2 : ℝ) * x ^ 1 + (5/24 : ℝ) * x ^ 2 + (1/18 : ℝ) * x ^ 3 + (1/96 : ℝ) * x ^ 4 + (1/600 : ℝ) * x ^ 5 + (1/4320 : ℝ) * x ^ 6 + (1/35280 : ℝ) * x ^ 7 + (1/322560 : ℝ) * x ^ 8)]
  · ring
  · funext x
    have h := (((((((((hasDerivAt_pow 1 x).const_mul (1/2 : ℝ)).add ((hasDerivAt_pow 2 x).const_mul (5/24 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (1/18 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (1/96 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (1/600 : ℝ))).add ((hasDerivAt_pow 6 x).const_mul (1/4320 : ℝ))).add ((hasDerivAt_pow 7 x).const_mul (1/35280 : ℝ))).add ((hasDerivAt_pow 8 x).const_mul (1/322560 : ℝ)))
    exact h.deriv.trans (by push_cast; ring)
  · intro x _
    fun_prop
  · exact (by fun_prop : Continuous (fun s : ℝ => 1 / 2 + 5 / 12 * s + 1 / 6 * s ^ 2
      + 1 / 24 * s ^ 3 + 1 / 120 * s ^ 4 + 1 / 720 * s ^ 5 + 1 / 5040 * s ^ 6
      + 1 / 40320 * s ^ 7)).continuousOn

/-- Change of variables `t = exp s`. -/
private lemma integral_right_eq_w :
    ∫ t in (1 : ℝ)..2, gli t = ∫ s in Ioc 0 (log 2), exp s * gli (exp s) := by
  have himg : exp '' Ioc 0 (log 2) = Ioc 1 2 := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
      refine ⟨by simpa using Real.exp_lt_exp.mpr hx0, ?_⟩
      calc exp x ≤ exp (log 2) := Real.exp_le_exp.mpr hx1
        _ = 2 := Real.exp_log (by norm_num)
    · rintro ⟨hy1, hy2⟩
      have hy0 : 0 < y := by linarith
      refine ⟨log y, ⟨Real.log_pos hy1, Real.log_le_log hy0 hy2⟩, Real.exp_log hy0⟩
  rw [intervalIntegral.integral_of_le (by norm_num), ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  refine setIntegral_congr_fun measurableSet_Ioc (fun x _ => ?_)
  simp only [smul_eq_mul, abs_of_pos (Real.exp_pos x)]

/-- Integrability of the substituted integrand on `(0, log 2]`. -/
private lemma integrableOn_right_w :
    IntegrableOn (fun s => exp s * gli (exp s)) (Ioc 0 (log 2)) := by
  have himg : exp '' Ioc 0 (log 2) ⊆ Icc 0 2 := by
    rintro _ ⟨x, ⟨_, hx1⟩, rfl⟩
    refine ⟨(Real.exp_pos x).le, ?_⟩
    calc exp x ≤ exp (log 2) := Real.exp_le_exp.mpr hx1
      _ = 2 := Real.exp_log (by norm_num)
  have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn gli).mp
    (gli_integrableOn.mono_set himg)
  refine h.congr_fun (fun x _ => ?_) measurableSet_Ioc
  simp only [smul_eq_mul, abs_of_pos (Real.exp_pos x)]

/-- Lower bound for `∫₁² g`, true `0.4679481`; the bound is `0.4678685`. -/
private lemma integral_right_ge_w :
    log 2 / 2 + 5 * log 2 ^ 2 / 24 + log 2 ^ 3 / 18 + log 2 ^ 4 / 96 + log 2 ^ 5 / 600
      + log 2 ^ 6 / 4320 + log 2 ^ 7 / 35280 + log 2 ^ 8 / 322560
      ≤ ∫ t in (1 : ℝ)..2, gli t := by
  rw [integral_right_eq_w, ← integral_Pmin_w,
    intervalIntegral.integral_of_le (Real.log_nonneg (by norm_num))]
  refine setIntegral_mono_on ?_ integrableOn_right_w measurableSet_Ioc
    (fun s hs => Pmin_le_w hs.1)
  exact (by fun_prop : Continuous (fun s : ℝ =>
    (∑ i ∈ Finset.range 8, s ^ i / ((i + 1).factorial : ℝ)) - 1 / 2 - s / 12)).integrableOn_Ioc

/-- `1.0411 ≤ li 2`. True value `1.0451638`; the lower bound is `1.0411576`. -/
private theorem liPV_two_ge_w : (1.0411 : ℝ) ≤ liPV 2 := by
  rw [liPV_two, ← intervalIntegral.integral_add_adjacent_intervals
    (gli_ii (a := 0) (b := 1) le_rfl zero_le_one) (gli_ii (a := 1) (b := 2) zero_le_one
    (by norm_num))]
  have hL := integral_left_ge_w
  have hR := integral_right_ge_w
  have h64 : log 64 = 6 * log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; norm_num
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have hH := harmonic63_ge_w
  rw [h64] at hL
  have l0 : (0 : ℝ) ≤ 0.6931471803 := by norm_num
  have p2 := pow_le_pow_left₀ l0 hl.le 2
  have p3 := pow_le_pow_left₀ l0 hl.le 3
  have p4 := pow_le_pow_left₀ l0 hl.le 4
  have p5 := pow_le_pow_left₀ l0 hl.le 5
  have p6 := pow_le_pow_left₀ l0 hl.le 6
  have p7 := pow_le_pow_left₀ l0 hl.le 7
  have p8 := pow_le_pow_left₀ l0 hl.le 8
  norm_num at p2 p3 p4 p5 p6 p7 p8 hu hl
  linarith

/-! ### The asymptotic piece estimate for `∫ dt / log t`

`li_piece_w` is `LeanLab.BS2022GRH.SchoenfeldLiS76.li_piece_S114p`, with `G x` written out;
the only cosmetic change is the name of the exponential upper bound. -/

private lemma G_hasDerivAt_w (N : ℕ) {t : ℝ} (ht : 1 < t) :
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
private lemma li_piece_w (N : ℕ) {a b U : ℝ} (ha : 1 < a) (hab : a ≤ b) (hU : log b ≤ U)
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
    exact G_hasDerivAt_w N (hpos t ht)
  have hfi : IntervalIntegrable (fun t => 1 / log t) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    apply ContinuousOn.div continuousOn_const
    · exact Real.continuousOn_log.mono (fun t ht => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [hpos t ht])
    · intro t ht; exact (Real.log_pos (hpos t ht)).ne'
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
      het ▸ exp_upper_w hu.le (le_trans (by gcongr) hUN)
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

/-- Monotonicity in `x ≥ 0` of the degree-`68` expansion `∑_{k<68} x^(k+1)/((k+1)(k+1)!)`. -/
private lemma S68_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ∑ k ∈ Finset.range 68, x ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ))
      ≤ ∑ k ∈ Finset.range 68, y ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)) := by
  apply Finset.sum_le_sum
  intro k _
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ hx hxy _

/-- The degree-68 expansion at `log 10^8`'s lower endpoint, lower bound. -/
private lemma S68_b_lo : (5762205.88475 : ℝ) ≤
    ∑ k ∈ Finset.range 68, (18.4206807439521 : ℝ) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)) := by
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- The degree-68 expansion at `log 10^8`'s upper endpoint, upper bound. -/
private lemma S68_b_hi :
    ∑ k ∈ Finset.range 68, (18.4206807439533 : ℝ) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ))
      ≤ (5762205.88477 : ℝ) := by
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- The degree-68 expansion at `log 2`'s lower endpoint, lower bound. -/
private lemma S68_a_lo : (0.834460 : ℝ) ≤
    ∑ k ∈ Finset.range 68, (0.69314718055994 : ℝ) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)) := by
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- The degree-68 expansion at `log 2`'s upper endpoint, upper bound. -/
private lemma S68_a_hi :
    ∑ k ∈ Finset.range 68, (0.69314718055995 : ℝ) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ))
      ≤ (0.834462 : ℝ) := by
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- `log (log 10^8)` to 8 digits. -/
private lemma loglog_1e8_encl : (2.9134739 : ℝ) ≤ log (log (10 ^ 8)) ∧
    log (log (10 ^ 8)) ≤ 2.9134740 := by
  obtain ⟨hb1, hb2⟩ := log_1e8_encl
  have hp1 : (0 : ℝ) < 18.4206807439521 := by norm_num
  have hp2 : (0 : ℝ) < 18.4206807439533 := by norm_num
  have hp3 : (0 : ℝ) < log (10 ^ 8) := lt_of_lt_of_le (by norm_num) hb1
  constructor
  · have h1 : log (18.4206807439521 : ℝ) ≤ log (log (10 ^ 8)) := Real.log_le_log hp1 hb1
    have h2 : (2.9134739 : ℝ) ≤ log (18.4206807439521 : ℝ) := by
      rw [Real.le_log_iff_exp_le hp1]
      refine exp_le_of_sum_le (c := (2.9134739 : ℝ)) (by norm_num) (n := 20) (by norm_num) ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  · have h1 : log (log (10 ^ 8)) ≤ log (18.4206807439533 : ℝ) :=
      Real.log_le_log (by linarith) hb2
    have h2 : log (18.4206807439533 : ℝ) ≤ (2.9134740 : ℝ) := by
      rw [Real.log_le_iff_le_exp hp2]
      refine le_exp_of_le_sum (c := (2.9134740 : ℝ)) (by norm_num) 20 ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith

/-- `log (log 2)` to 7 digits. -/
private lemma loglog_2_encl : (-0.3665130 : ℝ) ≤ log (log 2) ∧
    log (log 2) ≤ -0.3665129 := by
  obtain ⟨ha1, ha2⟩ := log_two_encl
  have hp1 : (0 : ℝ) < 0.69314718055994 := by norm_num
  have hp2 : (0 : ℝ) < 0.69314718055995 := by norm_num
  constructor
  · have h1 : log (0.69314718055994 : ℝ) ≤ log (log 2) := Real.log_le_log hp1 ha1
    have h2 : (-0.3665130 : ℝ) ≤ log (0.69314718055994 : ℝ) := by
      rw [Real.le_log_iff_exp_le hp1, Real.exp_neg, ← one_div,
        div_le_iff₀ (Real.exp_pos (0.3665130 : ℝ))]
      have hExp : (∑ m ∈ Finset.range 20, (0.3665130 : ℝ) ^ m / m.factorial)
          ≤ exp (0.3665130 : ℝ) := Real.sum_le_exp_of_nonneg (by norm_num) 20
      have h3 : (1 : ℝ) ≤ 0.69314718055994 *
          ∑ m ∈ Finset.range 20, (0.3665130 : ℝ) ^ m / m.factorial := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      nlinarith [h3, hExp, Real.exp_pos (0.3665130 : ℝ), hp1]
    linarith
  · have hp4 : (0 : ℝ) < log 2 := lt_of_lt_of_le (by norm_num) ha1
    have h1 : log (log 2) ≤ log (0.69314718055995 : ℝ) := Real.log_le_log hp4 ha2
    have h2 : log (0.69314718055995 : ℝ) ≤ (-0.3665129 : ℝ) := by
      rw [Real.log_le_iff_le_exp hp2, Real.exp_neg, ← one_div,
        le_div_iff₀ (Real.exp_pos (0.3665129 : ℝ))]
      have hExp : exp (0.3665129 : ℝ) ≤ (∑ m ∈ Finset.range 20, (0.3665129 : ℝ) ^ m / m.factorial)
          + (0.3665129 : ℝ) ^ 20 / ((Nat.factorial 20 : ℕ) : ℝ) * 2 :=
        exp_upper_w (by norm_num) (by norm_num)
      have h3 : 0.69314718055995 * ((∑ m ∈ Finset.range 20, (0.3665129 : ℝ) ^ m / m.factorial)
          + (0.3665129 : ℝ) ^ 20 / ((Nat.factorial 20 : ℕ) : ℝ) * 2) ≤ 1 := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      nlinarith [hExp, h3, Real.exp_pos (0.3665129 : ℝ), hp2]
    linarith

/-- The piece error `(10^8 - 2) * (2 U^68 / (69! * 2))` at `U = 18.43` is below `10⁻⁴`. -/
private lemma piece_error_w :
    ((10 : ℝ) ^ 8 - 2) * (2 * (18.43 : ℝ) ^ 68 / (((68 + 1).factorial : ℝ) * 2)) ≤ 0.0001 := by
  norm_num [Nat.factorial]

/-- **PROVED here**: Schoenfeld 1976 p. 340 line 1, `li xi` at `xi = 10^8`:
`5762209.37 ≤ li 10^8 ≤ 5762209.38`. True value `5762209.3754480`. -/
theorem liPV_1e8 : 5762209.37 ≤ liPV (10 ^ 8) ∧ liPV (10 ^ 8) ≤ 5762209.38 := by
  obtain ⟨hb1, hb2⟩ := log_1e8_encl
  obtain ⟨ha1, ha2⟩ := log_two_encl
  obtain ⟨hL1, hL2⟩ := loglog_1e8_encl
  obtain ⟨hM1, hM2⟩ := loglog_2_encl
  have hp3 : (0 : ℝ) < log ((10 : ℝ) ^ 8) := lt_of_lt_of_le (by norm_num) hb1
  have hp4 : (0 : ℝ) < log 2 := lt_of_lt_of_le (by norm_num) ha1
  have h2le : (2 : ℝ) ≤ (10 : ℝ) ^ 8 := by norm_num
  rw [liPV_eq_add h2le]
  have hU : log ((10 : ℝ) ^ 8) ≤ 18.43 := le_trans hb2 (by norm_num)
  have hUN : (18.43 : ℝ) / (((68 + 1 : ℕ).succ : ℕ) : ℝ) ≤ 1 / 2 := by norm_num
  obtain ⟨hp1, hp2⟩ := li_piece_w 68 (a := (2 : ℝ)) (b := (10 : ℝ) ^ 8) (U := 18.43)
    (by norm_num) (by norm_num) hU hUN
  have hSb1 := S68_mono (x := (18.4206807439521 : ℝ)) (y := log ((10 : ℝ) ^ 8))
    (by norm_num) hb1
  have hSb2 := S68_mono (x := log ((10 : ℝ) ^ 8)) (y := (18.4206807439533 : ℝ))
    hp3.le hb2
  have hSa1 := S68_mono (x := (0.69314718055994 : ℝ)) (y := log 2) (by norm_num) ha1
  have hSa2 := S68_mono (x := log 2) (y := (0.69314718055995 : ℝ)) hp4.le ha2
  -- abbreviations, so that no step below has to look inside `log (10^8)`
  set Lb := log (log ((10 : ℝ) ^ 8)) with hLb
  set La := log (log 2) with hLa
  set Sb := ∑ k ∈ Finset.range 68,
    (log ((10 : ℝ) ^ 8)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)) with hSb
  set Sa := ∑ k ∈ Finset.range 68, (log 2) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)) with hSa
  set Eb := ((10 : ℝ) ^ 8 - 2) * (2 * (18.43 : ℝ) ^ 68 / (((68 + 1).factorial : ℝ) * 2)) with hEb
  set I : ℝ := ∫ t in (2 : ℝ)..(10 : ℝ) ^ 8, 1 / log t with hI
  have hSbl : (5762205.88475 : ℝ) ≤ Sb := le_trans S68_b_lo hSb1
  have hSbh : Sb ≤ (5762205.88477 : ℝ) := le_trans hSb2 S68_b_hi
  have hSal : (0.834460 : ℝ) ≤ Sa := le_trans S68_a_lo hSa1
  have hSah : Sa ≤ (0.834462 : ℝ) := le_trans hSa2 S68_a_hi
  have hE : Eb ≤ 0.0001 := piece_error_w
  have hGl : (5762208.330268 : ℝ) ≤ (Lb + Sb) - (La + Sa) := by
    have h1 : (2.9134739 : ℝ) + 5762205.88475 ≤ Lb + Sb := add_le_add hL1 hSbl
    have h2 : La + Sa ≤ (-0.3665129 : ℝ) + 0.834462 := add_le_add hM2 hSah
    linarith
  have hGu : (Lb + Sb) - (La + Sa) + Eb ≤ (5762208.3304 : ℝ) := by
    have h1 : Lb + Sb ≤ (2.9134740 : ℝ) + 5762205.88477 := add_le_add hL2 hSbh
    have h2 : (-0.3665130 : ℝ) + 0.834460 ≤ La + Sa := add_le_add hM1 hSal
    linarith
  have hIlow : (5762208.330268 : ℝ) ≤ I := le_trans hGl hp1
  have hIhigh : I ≤ (5762208.3304 : ℝ) := le_trans hp2 hGu
  have hl : (1.0411 : ℝ) ≤ liPV 2 := liPV_two_ge_w
  have hu : liPV 2 ≤ 1.046 := LiTwo.liPV_two_le_1046
  constructor <;> linarith

/-- PROVED from the three LEAFs: `|ξ'| < 89` at `ξ = 10⁸`, with
`ξ' = {li ξ - π ξ} - {ξ - θ ξ} / log ξ`, Schoenfeld 1976 display (6.19b). -/
theorem xiPrime_1e8_of_values :
    |(liPV (10 ^ 8) - primeCount (10 ^ 8)) - ((10 ^ 8 : ℝ) - Chebyshev.theta (10 ^ 8)) / log (10 ^ 8)|
      < 89 := by
  have hP := primeCount_1e8
  obtain ⟨hT1, hT2⟩ := theta_1e8
  obtain ⟨hL1, hL2⟩ := liPV_1e8
  have hl1 := log_1e8_ge
  have hl2 := log_1e8_le
  have hl0 : 0 < log ((10 : ℝ) ^ 8) := by linarith
  have hq1 : ((10 ^ 8 : ℝ) - Chebyshev.theta (10 ^ 8)) / log (10 ^ 8) ≤ 682 := by
    rw [div_le_iff₀ hl0]; norm_num at hT1 hl1 ⊢; linarith
  have hq2 : 665.7 ≤ ((10 ^ 8 : ℝ) - Chebyshev.theta (10 ^ 8)) / log (10 ^ 8) := by
    rw [le_div_iff₀ hl0]; norm_num at hT2 hl2 ⊢; linarith
  rw [hP, abs_lt]
  constructor <;> linarith

end LeanLab.BS2022GRH.SchoenfeldXiS70

#print axioms LeanLab.BS2022GRH.SchoenfeldXiS70.log_1e8_ge
#print axioms LeanLab.BS2022GRH.SchoenfeldXiS70.log_1e8_le
#print axioms LeanLab.BS2022GRH.SchoenfeldXiS70.xiPrime_1e8_of_values
#print axioms LeanLab.BS2022GRH.SchoenfeldXiS70.liPV_1e8

#print axioms LeanLab.BS2022GRH.SchoenfeldXiS70.primeCount_1e8

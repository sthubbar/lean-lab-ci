/-
Generic kernel-certified prime-log window sums for the Schoenfeld theta blocks.
AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldThetaDigitsS76

open Finset Real
open LeanLab.Verifications.Top50.Bits
open LeanLab.BS2022GRH.SchoenfeldBitCount883
open LeanLab.LiuWang2002.P2M655.DusartCert

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

private lemma sum_pow_two_testBit (S : Finset ℕ) (m : ℕ) :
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


private lemma and_rep_eq (B r k j : ℕ) (hk : 0 < k) :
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
  rw [Nat.testBit_land, Nat.testBit_shiftRight, hsum, sum_pow_two_testBit,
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


private lemma row_eq_sum_choose (B r k j : ℕ) (hk : 0 < k) :
    ((B >>> r) &&& LeanLab.Verifications.Top50.Bits.rep k j) =
      ∑ t ∈ Finset.range (2 ^ j),
        (∑ q ∈ Finset.range (2 ^ j),
            if B.testBit (k * q + r) then q.choose t else 0) * (2 ^ k - 1) ^ t := by
  classical
  rw [and_rep_eq B r k j hk]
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


private lemma geom_pred_sum (x u : ℕ) (hx : 0 < x) :
    (∑ t ∈ Finset.range u, (x - 1) * x ^ t) + 1 = x ^ u := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Finset.sum_range_succ, add_right_comm, ih, pow_succ]
    have hxx : x = (x - 1) + 1 := by omega
    calc x ^ u + (x - 1) * x ^ u = (x - 1) * x ^ u + x ^ u := Nat.add_comm _ _
      _ = ((x - 1) + 1) * x ^ u := by ring
      _ = x ^ u * x := by rw [← hxx]; ring


private lemma digit_extract (B r k j M u : ℕ) (hk : 0 < k) (hu : u < M) (hM : M ≤ 2 ^ j)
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
  have hA0 := row_eq_sum_choose B r k j hk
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
    have hgeom := geom_pred_sum (2 ^ k - 1) M hxpos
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
    have hgeom := geom_pred_sum (2 ^ k - 1) u hxpos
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


private lemma wpm_lt_two_pow (lo W : ℕ) :
    LeanLab.Verifications.Top50.Bits.wpm lo W < 2 ^ W := by
  unfold LeanLab.Verifications.Top50.Bits.wpm
  apply Nat.xor_lt_two_pow
  · exact Nat.mod_lt _ (Nat.two_pow_pos W)
  · have hpos : 0 < 2 ^ W := Nat.two_pow_pos W
    omega


private lemma wpm_testBit_false (lo W i : ℕ) (hi : W ≤ i) :
    (LeanLab.Verifications.Top50.Bits.wpm lo W).testBit i = false := by
  apply Nat.testBit_eq_false_of_lt
  calc LeanLab.Verifications.Top50.Bits.wpm lo W < 2 ^ W := wpm_lt_two_pow lo W
    _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi


private lemma sum_range_partition {M : Type*} [AddCommMonoid M] (f : ℕ → M)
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


private lemma sum_range_choose (Q t : ℕ) (ht : t < Q) :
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


private lemma pow_eq_choose (q s : ℕ) :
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


lemma choose_bound_m5 : ∀ t < 6, (1024 : ℕ).choose (t + 1) < 2 ^ 52 - 1 := by
  intro t ht
  have hQ := Nat.choose_le_pow_div (α := ℚ) (t + 1) 1024
  have hltQ : ((1024 : ℕ).choose (t + 1) : ℚ) < ((2 ^ 52 - 1 : ℕ) : ℚ) := by
    have hb : ((1024 : ℚ) ^ (t + 1)) / (((t + 1).factorial : ℕ) : ℚ) <
        ((2 ^ 52 - 1 : ℕ) : ℚ) := by
      interval_cases t <;> norm_num
    exact lt_of_le_of_lt hQ hb
  exact (Nat.cast_lt (α := ℚ)).mp hltQ

lemma choose_bound_m6 : ∀ t < 7, (1024 : ℕ).choose (t + 1) < 2 ^ 59 - 1 := by
  intro t ht
  have hQ := Nat.choose_le_pow_div (α := ℚ) (t + 1) 1024
  have hltQ : ((1024 : ℕ).choose (t + 1) : ℚ) < ((2 ^ 59 - 1 : ℕ) : ℚ) := by
    have hb : ((1024 : ℚ) ^ (t + 1)) / (((t + 1).factorial : ℕ) : ℚ) <
        ((2 ^ 59 - 1 : ℕ) : ℚ) := by
      interval_cases t <;> norm_num
    exact lt_of_le_of_lt hQ hb
  exact (Nat.cast_lt (α := ℚ)).mp hltQ

lemma choose_bound_m7 : ∀ t < 8, (1024 : ℕ).choose (t + 1) < 2 ^ 66 - 1 := by
  intro t ht
  have hQ := Nat.choose_le_pow_div (α := ℚ) (t + 1) 1024
  have hltQ : ((1024 : ℕ).choose (t + 1) : ℚ) < ((2 ^ 66 - 1 : ℕ) : ℚ) := by
    have hb : ((1024 : ℚ) ^ (t + 1)) / (((t + 1).factorial : ℕ) : ℚ) <
        ((2 ^ 66 - 1 : ℕ) : ℚ) := by
      interval_cases t <;> norm_num
    exact lt_of_le_of_lt hQ hb
  exact (Nat.cast_lt (α := ℚ)).mp hltQ

lemma choose_bound_m8 : ∀ t < 9, (1024 : ℕ).choose (t + 1) < 2 ^ 73 - 1 := by
  intro t ht
  have hQ := Nat.choose_le_pow_div (α := ℚ) (t + 1) 1024
  have hltQ : ((1024 : ℕ).choose (t + 1) : ℚ) < ((2 ^ 73 - 1 : ℕ) : ℚ) := by
    have hb : ((1024 : ℚ) ^ (t + 1)) / (((t + 1).factorial : ℕ) : ℚ) <
        ((2 ^ 73 - 1 : ℕ) : ℚ) := by
      interval_cases t <;> norm_num
    exact lt_of_le_of_lt hQ hb
  exact (Nat.cast_lt (α := ℚ)).mp hltQ

lemma choose_bound_m16 : ∀ t < 17, (2048 : ℕ).choose (t + 1) < 2 ^ 140 - 1 := by
  intro t ht
  have hQ := Nat.choose_le_pow_div (α := ℚ) (t + 1) 2048
  have hltQ : ((2048 : ℕ).choose (t + 1) : ℚ) < ((2 ^ 140 - 1 : ℕ) : ℚ) := by
    have hb : ((2048 : ℚ) ^ (t + 1)) / (((t + 1).factorial : ℕ) : ℚ) <
        ((2 ^ 140 - 1 : ℕ) : ℚ) := by
      interval_cases t <;> norm_num
    exact lt_of_le_of_lt hQ hb
  exact (Nat.cast_lt (α := ℚ)).mp hltQ

private lemma sum_range_sum_range_swap {α : Type*} [AddCommMonoid α]
    (N : ℕ) (g : ℕ → ℕ → α) :
    (∑ s ∈ Finset.range N, ∑ u ∈ Finset.range (s + 1), g s u)
      = ∑ u ∈ Finset.range N, ∑ s ∈ Finset.range N,
          if u ≤ s then g s u else 0 := by
  have hstep : ∀ s ∈ Finset.range N,
      (∑ u ∈ Finset.range (s + 1), g s u)
        = ∑ u ∈ Finset.range N, if u ≤ s then g s u else 0 := by
    intro s hs
    rw [Finset.mem_range] at hs
    have hsub : Finset.range (s + 1) ⊆ Finset.range N := by
      intro x hx
      rw [Finset.mem_range] at hx ⊢
      omega
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.mem_range] at hu
      rw [if_pos (by omega)]
    · intro x hx hxnot
      rw [Finset.mem_range] at hx
      rw [Finset.mem_range] at hxnot
      rw [if_neg (by omega)]
  rw [Finset.sum_congr rfl hstep]
  exact Finset.sum_comm

private lemma term_poly_choose (m L kb W a lo q r j : ℕ)
    (hj : j < m) (ha : a = lo + W) (hlt : kb * q + r < W) :
    ((L / (j + 1) : ℕ) : ℤ) * (a : ℤ) ^ (m - 1 - j) *
      (((a - (lo + kb * q + r)) : ℕ) : ℤ) ^ (j + 1)
    = ∑ u ∈ Finset.range (m + 1),
        (((L / (j + 1) : ℕ) : ℤ) * (a : ℤ) ^ (m - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((W - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(kb : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (q.choose u : ℤ) := by
  let C : ℤ := ((L / (j + 1) : ℕ) : ℤ) * (a : ℤ) ^ (m - 1 - j)
  let A : ℕ → ℤ := fun s =>
      ((j + 1).choose s : ℤ) * ((W - r : ℕ) : ℤ) ^ (j + 1 - s) *
        (-(kb : ℤ)) ^ s
  let E : ℕ → ℕ → ℤ := fun s u =>
      ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
  have hkrW : kb * q + r ≤ W := by omega
  have hdZ : ((a - (lo + kb * q + r) : ℕ) : ℤ) =
      ((W - r : ℕ) : ℤ) - (kb : ℤ) * (q : ℤ) := by
    have heq : a - (lo + kb * q + r) = W - (kb * q + r) := by omega
    have hrW : r ≤ W := by omega
    rw [heq, Nat.cast_sub hkrW, Nat.cast_sub hrW]
    push_cast
    ring
  have hexp : ∀ e : ℕ,
      (((W - r : ℕ) : ℤ) - (kb : ℤ) * (q : ℤ)) ^ e =
        ∑ s ∈ Finset.range (e + 1),
          ((e.choose s : ℤ) * ((W - r : ℕ) : ℤ) ^ (e - s) *
            (-(kb : ℤ)) ^ s * (q : ℤ) ^ s) := by
    intro e
    rw [show (((W - r : ℕ) : ℤ) - (kb : ℤ) * (q : ℤ)) =
        (-(kb : ℤ) * (q : ℤ)) + ((W - r : ℕ) : ℤ) by ring]
    rw [add_pow]
    apply Finset.sum_congr rfl
    intro s hs
    rw [mul_pow]
    ring
  have hterm : C * (((a - (lo + kb * q + r)) : ℕ) : ℤ) ^ (j + 1)
      = ∑ s ∈ Finset.range (j + 2), ∑ u ∈ Finset.range (s + 1),
          C * A s * (E s u * (q.choose u : ℤ)) := by
    rw [hdZ, hexp (j + 1), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    rw [pow_eq_choose q s, ← mul_assoc, Finset.mul_sum]
  change C * (((a - (lo + kb * q + r)) : ℕ) : ℤ) ^ (j + 1) =
    ∑ u ∈ Finset.range (m + 1),
      (C * ∑ s ∈ Finset.range (j + 2), if u ≤ s then A s * E s u else 0) *
        (q.choose u : ℤ)
  rw [hterm, sum_range_sum_range_swap (j + 2)
    (fun s u => C * A s * (E s u * (q.choose u : ℤ)))]
  have hsub : Finset.range (j + 2) ⊆ Finset.range (m + 1) := by
    intro x hx
    rw [Finset.mem_range] at hx ⊢
    omega
  have hzero : ∀ u ∈ Finset.range (m + 1), u ∉ Finset.range (j + 2) →
      (∑ s ∈ Finset.range (j + 2),
        (if u ≤ s then C * A s * (E s u * (q.choose u : ℤ)) else 0)) = 0 := by
    intro u hu hnot
    rw [Finset.mem_range] at hnot
    apply Finset.sum_eq_zero
    intro s hs
    rw [Finset.mem_range] at hs
    rw [if_neg (by omega)]
  rw [Finset.sum_subset hsub hzero]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  by_cases h : u ≤ s
  · rw [if_pos h, if_pos h]
    simp only [A, E]
    ring
  · rw [if_neg h, if_neg h]
    ring

private lemma poly_choose_identity_gen (m L kb W lo a q r : ℕ)
    (ha : a = lo + W) (hlt : kb * q + r < W) :
    (∑ j ∈ Finset.range m,
      ((L / (j + 1) : ℕ) : ℤ) * (a : ℤ) ^ (m - 1 - j) *
        (((a - (lo + kb * q + r)) : ℕ) : ℤ) ^ (j + 1))
    = ∑ u ∈ Finset.range (m + 1),
        (∑ j ∈ Finset.range m,
          ((L / (j + 1) : ℕ) : ℤ) * (a : ℤ) ^ (m - 1 - j) *
            ∑ s ∈ Finset.range (j + 2),
              if u ≤ s then
                ((j + 1).choose s : ℤ) * ((W - r : ℕ) : ℤ) ^ (j + 1 - s) *
                  (-(kb : ℤ)) ^ s *
                  ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
              else 0) *
        (q.choose u : ℤ) := by
  rw [Finset.sum_congr rfl (fun j hj =>
    term_poly_choose m L kb W a lo q r j (Finset.mem_range.mp hj) ha hlt)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.sum_mul]

private lemma log_taylor_gen {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (m : ℕ) (hm : 1 ≤ m) :
    0 ≤ -(log (1 - x) + ∑ i ∈ Finset.range m, x ^ (i + 1) / ((i : ℝ) + 1)) ∧
    -(log (1 - x) + ∑ i ∈ Finset.range m, x ^ (i + 1) / ((i : ℝ) + 1))
      ≤ x ^ (m + 1) / (((m + 1 : ℕ) : ℝ) * (1 - x)) := by
  have habs : |x| < 1 := by rwa [abs_of_nonneg hx0]
  have hS := Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hsplit := hS.summable.sum_add_tsum_nat_add m
  rw [hS.tsum_eq] at hsplit
  set g : ℕ → ℝ := fun i => x ^ ((i + m) + 1) / ((((i + m : ℕ) : ℝ) + 1)) with hg
  have hsplit' : (∑ i ∈ Finset.range m, x ^ (i + 1) / ((i : ℝ) + 1)) + ∑' i, g i =
      -log (1 - x) := by
    simpa [g] using hsplit
  have htail : -(log (1 - x) + ∑ i ∈ Finset.range m, x ^ (i + 1) / ((i : ℝ) + 1)) =
      ∑' i, g i := by
    linarith
  constructor
  · rw [htail]
    exact tsum_nonneg (fun i => by dsimp [g]; positivity)
  · rw [htail]
    have hle : ∀ i : ℕ, g i ≤ x ^ (i + (m + 1)) / ((m + 1 : ℕ) : ℝ) := by
      intro i
      dsimp [g]
      rw [show (i + m) + 1 = i + (m + 1) by ring]
      have hden1 : ((m + 1 : ℕ) : ℝ) ≤ ((i + m : ℕ) : ℝ) + 1 := by
        have hm' : (m : ℝ) ≤ ((i + m : ℕ) : ℝ) := by
          exact_mod_cast (Nat.le_add_left m i)
        push_cast at hm' ⊢
        linarith
      have hdenpos : (0 : ℝ) < ((i + m : ℕ) : ℝ) + 1 := by linarith
      have hdenpos' : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_div_iff₀ hdenpos hdenpos']
      exact mul_le_mul_of_nonneg_left hden1 (pow_nonneg hx0 (i + (m + 1)))
    have hgeo : HasSum (fun i : ℕ => x ^ (i + (m + 1)) / ((m + 1 : ℕ) : ℝ))
        (x ^ (m + 1) / (((m + 1 : ℕ) : ℝ) * (1 - x))) := by
      have h1 := (hasSum_geometric_of_abs_lt_one habs).mul_left
        (x ^ (m + 1) / ((m + 1 : ℕ) : ℝ))
      have hD : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      convert h1 using 2 with i
      · rw [pow_add]
        field_simp [hD]
      · have hxne : (1 : ℝ) - x ≠ 0 := by linarith
        field_simp [hxne, hD]
    have hb : Summable (fun i : ℕ => x ^ (i + (m + 1)) / ((m + 1 : ℕ) : ℝ)) := hgeo.summable
    have hg_sum : Summable g :=
      hb.of_nonneg_of_le (fun i => by dsimp [g]; positivity) hle
    have htsum_le := Summable.tsum_le_tsum hle hg_sum hb
    rw [hgeo.tsum_eq] at htsum_le
    exact htsum_le

theorem theta_K_from_digits_gen (m L kb qexp W lo a K : ℕ)
    (ha : a = lo + W) (hlo : 2 ≤ lo) (hhi : lo + W ≤ 10 ^ 8)
    (hkb : 0 < kb) (hMle : m + 1 ≤ 2 ^ qexp) (hcap : W ≤ kb * 2 ^ qexp)
    (hchoose : ∀ t < m + 1, (2 ^ qexp).choose (t + 1) < 2 ^ kb - 1)
    (hdig : (∑ r ∈ Finset.range kb, ∑ u ∈ Finset.range (m + 1),
      (∑ j ∈ Finset.range m,
        ((L / (j + 1) : ℕ) : ℤ) * (a : ℤ) ^ (m - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((W - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(kb : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm lo W) >>> r) &&& rep kb qexp) % (2 ^ kb - 1) ^ (m + 1)) /
            (2 ^ kb - 1) ^ u) % (2 ^ kb - 1) : ℕ) : ℤ)) = (K : ℤ)) :
    (∑ p ∈ (Finset.Ico lo (lo + W)).filter Nat.Prime,
        ∑ j ∈ Finset.range m,
          (L / (j + 1) : ℕ) * a ^ (m - 1 - j) * (a - p) ^ (j + 1)) = K := by
  classical
  let F : ℕ → ℕ := fun p => ∑ j ∈ Finset.range m,
      (L / (j + 1) : ℕ) * a ^ (m - 1 - j) * (a - p) ^ (j + 1)
  let coef : ℕ → ℕ → ℤ := fun r u => ∑ j ∈ Finset.range m,
      ((L / (j + 1) : ℕ) : ℤ) * (a : ℤ) ^ (m - 1 - j) *
        ∑ s ∈ Finset.range (j + 2),
          if u ≤ s then
            ((j + 1).choose s : ℤ) * ((W - r : ℕ) : ℤ) ^ (j + 1 - s) *
              (-(kb : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
          else 0
  let D : ℕ → ℕ → ℕ := fun r u => ∑ q ∈ Finset.range (2 ^ qexp),
      if (wpm lo W).testBit (kb * q + r) then q.choose u else 0
  have hD : ∀ r < kb, ∀ u < m + 1,
      ((((((wpm lo W) >>> r) &&& rep kb qexp) % (2 ^ kb - 1) ^ (m + 1)) /
          (2 ^ kb - 1) ^ u) % (2 ^ kb - 1) : ℕ) = D r u := by
    intro r hr u hu
    dsimp only [D]
    apply digit_extract (wpm lo W) r kb qexp (m + 1) u hkb hu hMle
    intro t ht
    have hle1 : (∑ q ∈ Finset.range (2 ^ qexp),
        if (wpm lo W).testBit (kb * q + r) then q.choose t else 0)
        ≤ ∑ q ∈ Finset.range (2 ^ qexp), q.choose t := by
      apply Finset.sum_le_sum
      intro q hq
      by_cases hb : (wpm lo W).testBit (kb * q + r)
      · rw [if_pos hb]
      · rw [if_neg hb]; exact Nat.zero_le _
    have hhs := sum_range_choose (2 ^ qexp) t (lt_of_lt_of_le ht (by omega))
    have hnum := hchoose t ht
    calc (∑ q ∈ Finset.range (2 ^ qexp),
          if (wpm lo W).testBit (kb * q + r) then q.choose t else 0)
        ≤ ∑ q ∈ Finset.range (2 ^ qexp), q.choose t := hle1
      _ = (2 ^ qexp).choose (t + 1) := hhs
      _ < 2 ^ kb - 1 := hnum
  have hdigC : (∑ r ∈ Finset.range kb, ∑ u ∈ Finset.range (m + 1),
        coef r u *
          (((((((wpm lo W) >>> r) &&& rep kb qexp) % (2 ^ kb - 1) ^ (m + 1)) /
              (2 ^ kb - 1) ^ u) % (2 ^ kb - 1) : ℕ) : ℤ)) = (K : ℤ) := by
    simpa only [coef] using hdig
  have hdigD : (∑ r ∈ Finset.range kb, ∑ u ∈ Finset.range (m + 1),
        coef r u * (D r u : ℤ)) = (K : ℤ) := by
    rw [← hdigC]
    apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro u hu
    rw [hD r (Finset.mem_range.mp hr) u (Finset.mem_range.mp hu)]
  have hbitmap : (∑ p ∈ (Finset.Ico lo (lo + W)).filter Nat.Prime, F p) =
      ∑ i ∈ Finset.range W,
        if (wpm lo W).testBit i then F (lo + i) else 0 := by
    exact (LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.bitmap_poly_sum_eq_z3v8
      lo W hlo hhi F).symm
  have hZ0 : (∑ p ∈ (Finset.Ico lo (lo + W)).filter Nat.Prime, (F p : ℤ)) =
      (∑ i ∈ Finset.range W,
        ((if (wpm lo W).testBit i then F (lo + i) else 0 : ℕ) : ℤ)) := by
    have hbZ : ((∑ p ∈ (Finset.Ico lo (lo + W)).filter Nat.Prime, F p : ℕ) : ℤ) =
        ((∑ i ∈ Finset.range W,
          (if (wpm lo W).testBit i then F (lo + i) else 0 : ℕ) : ℕ) : ℤ) := by
      rw [hbitmap]
    rw [Nat.cast_sum, Nat.cast_sum] at hbZ
    exact hbZ
  have hR : ∀ i : ℕ,
      ((if (wpm lo W).testBit i then F (lo + i) else 0 : ℕ) : ℤ)
      = if (wpm lo W).testBit i then (F (lo + i) : ℤ) else 0 := by
    intro i
    by_cases hb : (wpm lo W).testBit i <;> simp [hb]
  simp_rw [hR] at hZ0
  have hpart := sum_range_partition (M := ℤ)
    (fun i => if (wpm lo W).testBit i then (F (lo + i) : ℤ) else 0)
    W kb (2 ^ qexp) hkb hcap
  rw [hpart] at hZ0
  have hdrop : ∀ r ∈ Finset.range kb, ∀ q ∈ Finset.range (2 ^ qexp),
      (if kb * q + r < W then
        (if (wpm lo W).testBit (kb * q + r)
          then (F (lo + (kb * q + r)) : ℤ) else 0) else 0)
      = if (wpm lo W).testBit (kb * q + r)
          then (F (lo + (kb * q + r)) : ℤ) else 0 := by
    intro r hr q hq
    by_cases hltw : kb * q + r < W
    · rw [if_pos hltw]
    · rw [if_neg hltw]
      have hfalse := wpm_testBit_false lo W (kb * q + r) (le_of_not_gt hltw)
      simp [hfalse]
  rw [Finset.sum_congr rfl (fun r hr => Finset.sum_congr rfl
    (fun q hq => hdrop r hr q hq))] at hZ0
  have hpoly : ∀ r ∈ Finset.range kb, ∀ q ∈ Finset.range (2 ^ qexp),
      kb * q + r < W →
      ((F (lo + (kb * q + r)) : ℕ) : ℤ) =
        ∑ u ∈ Finset.range (m + 1), coef r u * (q.choose u : ℤ) := by
    intro r hr q hq hltw
    have hFcast : ((F (lo + (kb * q + r)) : ℕ) : ℤ) =
        ∑ j ∈ Finset.range m,
          ((L / (j + 1) : ℕ) : ℤ) * (a : ℤ) ^ (m - 1 - j) *
            (((a - (lo + kb * q + r)) : ℕ) : ℤ) ^ (j + 1) := by
      dsimp only [F]
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro j hj
      push_cast
      ring
    rw [hFcast]
    dsimp only [coef]
    apply poly_choose_identity_gen m L kb W lo a q r ha hltw
  have hstep : ∀ r ∈ Finset.range kb, ∀ q ∈ Finset.range (2 ^ qexp),
      (if (wpm lo W).testBit (kb * q + r)
        then (F (lo + (kb * q + r)) : ℤ) else 0)
      = if (wpm lo W).testBit (kb * q + r)
        then (∑ u ∈ Finset.range (m + 1), coef r u * (q.choose u : ℤ)) else 0 := by
    intro r hr q hq
    by_cases hb : (wpm lo W).testBit (kb * q + r)
    · rw [if_pos hb, if_pos hb]
      have hltw : kb * q + r < W := by
        by_contra hge
        have hfalse := wpm_testBit_false lo W (kb * q + r) (le_of_not_gt hge)
        rw [hfalse] at hb
        simp at hb
      exact hpoly r hr q hq hltw
    · rw [if_neg hb, if_neg hb]
  rw [Finset.sum_congr rfl (fun r hr => Finset.sum_congr rfl
    (fun q hq => hstep r hr q hq))] at hZ0
  have hdist : (∑ r ∈ Finset.range kb, ∑ q ∈ Finset.range (2 ^ qexp),
      (if (wpm lo W).testBit (kb * q + r)
        then (∑ u ∈ Finset.range (m + 1), coef r u * (q.choose u : ℤ)) else 0))
      = ∑ r ∈ Finset.range kb, ∑ q ∈ Finset.range (2 ^ qexp),
          ∑ u ∈ Finset.range (m + 1),
            coef r u * (if (wpm lo W).testBit (kb * q + r)
              then (q.choose u : ℤ) else 0) := by
    apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro q hq
    by_cases hb : (wpm lo W).testBit (kb * q + r)
    · rw [if_pos hb]
      apply Finset.sum_congr rfl
      intro u hu
      rw [if_pos hb]
    · rw [if_neg hb]
      symm
      apply Finset.sum_eq_zero
      intro u hu
      rw [if_neg hb, mul_zero]
  have hswap : (∑ r ∈ Finset.range kb, ∑ q ∈ Finset.range (2 ^ qexp),
        ∑ u ∈ Finset.range (m + 1),
          coef r u * (if (wpm lo W).testBit (kb * q + r)
            then (q.choose u : ℤ) else 0))
      = ∑ r ∈ Finset.range kb, ∑ u ∈ Finset.range (m + 1),
          coef r u * (D r u : ℤ) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u hu
    have hDcast : ((D r u : ℕ) : ℤ) =
        ∑ q ∈ Finset.range (2 ^ qexp),
          if (wpm lo W).testBit (kb * q + r) then (q.choose u : ℤ) else 0 := by
      dsimp only [D]
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro q hq
      by_cases hb : (wpm lo W).testBit (kb * q + r) <;> simp [hb]
    rw [hDcast, Finset.mul_sum]
  have hFinal : (∑ p ∈ (Finset.Ico lo (lo + W)).filter Nat.Prime, (F p : ℤ)) =
      (K : ℤ) := by
    rw [hZ0, hdist, hswap]
    exact hdigD
  have hFinal' : ((∑ p ∈ (Finset.Ico lo (lo + W)).filter Nat.Prime, F p : ℕ) : ℤ) =
      (K : ℤ) := by
    rw [Nat.cast_sum]
    exact hFinal
  have hF : (∑ p ∈ (Finset.Ico lo (lo + W)).filter Nat.Prime, F p) = K :=
    Nat.cast_injective hFinal'
  simpa only [F] using hF

theorem theta_window_bound_gen (m L Qprec lo W a C K : ℕ)
    (hm : 1 ≤ m) (hL : ∀ j < m, (j + 1) ∣ L) (hLpos : 0 < L) (hQpos : 0 < Qprec)
    (ha : a = lo + W) (hlo : 2 ≤ lo) (hWpos : 0 < W) (hWlt : W < a)
    (hcard : ((Finset.Ico lo (lo + W)).filter Nat.Prime).card = C)
    (hK : (∑ p ∈ (Finset.Ico lo (lo + W)).filter Nat.Prime,
        ∑ j ∈ Finset.range m,
          (L / (j + 1) : ℕ) * a ^ (m - 1 - j) * (a - p) ^ (j + 1)) = K)
    (hloglo : (logLo Qprec a 1 (Nat.log2 a) : ℝ) / (Qprec : ℝ) ≤ log (a : ℝ))
    (hloghi : log (a : ℝ) ≤ (logHi Qprec a 1 (Nat.log2 a) : ℝ) / (Qprec : ℝ)) :
    (C : ℝ) * ((logLo Qprec a 1 (Nat.log2 a) : ℝ) / (Qprec : ℝ))
        - (K : ℝ) / ((L : ℝ) * (a : ℝ) ^ m)
        - (C : ℝ) * (((W : ℝ) / (a : ℝ)) ^ (m + 1) /
            (((m + 1 : ℕ) : ℝ) * (1 - (W : ℝ) / (a : ℝ))))
      ≤ ∑ p ∈ (Finset.Ico lo (lo + W)).filter Nat.Prime, log (p : ℝ) ∧
    ∑ p ∈ (Finset.Ico lo (lo + W)).filter Nat.Prime, log (p : ℝ)
      ≤ (C : ℝ) * ((logHi Qprec a 1 (Nat.log2 a) : ℝ) / (Qprec : ℝ))
        - (K : ℝ) / ((L : ℝ) * (a : ℝ) ^ m)
        + (C : ℝ) * (((W : ℝ) / (a : ℝ)) ^ (m + 1) /
            (((m + 1 : ℕ) : ℝ) * (1 - (W : ℝ) / (a : ℝ)))) := by
  classical
  set S : Finset ℕ := (Finset.Ico lo (lo + W)).filter Nat.Prime with hS
  let P : ℕ → ℕ := fun p => ∑ j ∈ Finset.range m,
      (L / (j + 1) : ℕ) * a ^ (m - 1 - j) * (a - p) ^ (j + 1)
  have hKS : (∑ p ∈ S, P p) = K := by
    simpa only [S, P] using hK
  have ha_ge : lo ≤ a := by omega
  have haR : (0 : ℝ) < (a : ℝ) := by
    have : 0 < a := by omega
    exact_mod_cast this
  have hWR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hWpos
  have haR1 : (W : ℝ) < (a : ℝ) := by exact_mod_cast hWlt
  set x0 : ℝ := (W : ℝ) / (a : ℝ) with hx0
  have hx0nonneg : 0 ≤ x0 := by rw [hx0]; positivity
  have hx0lt : x0 < 1 := by
    rw [hx0, div_lt_one haR]
    exact haR1
  have herr_nonneg : 0 ≤ ((W : ℝ) / (a : ℝ)) ^ (m + 1) /
      (((m + 1 : ℕ) : ℝ) * (1 - (W : ℝ) / (a : ℝ))) := by
    have h1 : 0 < 1 - (W : ℝ) / (a : ℝ) := by rw [← hx0]; linarith
    positivity
  have hpoint : ∀ p ∈ S,
      log (p : ℝ) = log (a : ℝ) -
          ((P p : ℕ) : ℝ) / ((L : ℝ) * (a : ℝ) ^ m)
        - (-(log (1 - ((a - p : ℕ) : ℝ) / (a : ℝ)) +
            ∑ i ∈ Finset.range m, (((a - p : ℕ) : ℝ) / (a : ℝ)) ^ (i + 1) / ((i : ℝ) + 1))) ∧
      0 ≤ -(log (1 - ((a - p : ℕ) : ℝ) / (a : ℝ)) +
            ∑ i ∈ Finset.range m, (((a - p : ℕ) : ℝ) / (a : ℝ)) ^ (i + 1) / ((i : ℝ) + 1)) ∧
      -(log (1 - ((a - p : ℕ) : ℝ) / (a : ℝ)) +
            ∑ i ∈ Finset.range m, (((a - p : ℕ) : ℝ) / (a : ℝ)) ^ (i + 1) / ((i : ℝ) + 1))
        ≤ ((W : ℝ) / (a : ℝ)) ^ (m + 1) /
            (((m + 1 : ℕ) : ℝ) * (1 - (W : ℝ) / (a : ℝ))) := by
    intro p hp
    rw [hS, Finset.mem_filter, Finset.mem_Ico] at hp
    obtain ⟨⟨hplo, hplt⟩, hprime⟩ := hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.pos
    have hpa_le : p ≤ a := by omega
    have hpa_lt : p < a := by omega
    have hd_le : a - p ≤ W := by omega
    set x : ℝ := ((a - p : ℕ) : ℝ) / (a : ℝ) with hx
    have hx0' : 0 ≤ x := by rw [hx]; positivity
    have hx_le : x ≤ x0 := by
      rw [hx, hx0]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hd_le) haR.le
    have hx_lt : x < 1 := lt_of_le_of_lt hx_le hx0lt
    have hsh := log_taylor_gen hx0' hx_lt m hm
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
    have hLne : (L : ℝ) ≠ 0 := by exact_mod_cast hLpos.ne'
    have hterm : ∀ i ∈ Finset.range m,
        x ^ (i + 1) / ((i : ℝ) + 1) =
          (((L / (i + 1) : ℕ) : ℝ) * (a : ℝ) ^ (m - 1 - i) *
              ((a - p : ℕ) : ℝ) ^ (i + 1)) / ((L : ℝ) * (a : ℝ) ^ m) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hdiv : ((L / (i + 1) : ℕ) : ℝ) = (L : ℝ) / ((i : ℝ) + 1) := by
        have h := Nat.cast_div (K := ℝ) (hL i hi) (by positivity : ((i + 1 : ℕ) : ℝ) ≠ 0)
        simpa only [Nat.cast_add, Nat.cast_one] using h
      have hpow : (a : ℝ) ^ (i + 1) * (a : ℝ) ^ (m - 1 - i) = (a : ℝ) ^ m := by
        rw [← pow_add]
        congr 1
        omega
      rw [hx, hdiv, Nat.cast_sub hpa_le, div_pow]
      field_simp [haRne, hLne, show ((i : ℝ) + 1) ≠ 0 by positivity]
      rw [mul_assoc, hpow]
    have hpoly_eq : (∑ i ∈ Finset.range m, x ^ (i + 1) / ((i : ℝ) + 1)) =
        ((P p : ℕ) : ℝ) / ((L : ℝ) * (a : ℝ) ^ m) := by
      calc (∑ i ∈ Finset.range m, x ^ (i + 1) / ((i : ℝ) + 1))
          = ∑ i ∈ Finset.range m,
              (((L / (i + 1) : ℕ) : ℝ) * (a : ℝ) ^ (m - 1 - i) *
                  ((a - p : ℕ) : ℝ) ^ (i + 1)) / ((L : ℝ) * (a : ℝ) ^ m) :=
              Finset.sum_congr rfl hterm
        _ = (∑ i ∈ Finset.range m,
              (((L / (i + 1) : ℕ) : ℝ) * (a : ℝ) ^ (m - 1 - i) *
                  ((a - p : ℕ) : ℝ) ^ (i + 1))) / ((L : ℝ) * (a : ℝ) ^ m) := by
              rw [Finset.sum_div]
        _ = ((P p : ℕ) : ℝ) / ((L : ℝ) * (a : ℝ) ^ m) := by
              congr 1
              dsimp only [P]
              rw [Nat.cast_sum]
              apply Finset.sum_congr rfl
              intro i hi
              push_cast
              ring
    have hbound_le : x ^ (m + 1) / (((m + 1 : ℕ) : ℝ) * (1 - x)) ≤
        ((W : ℝ) / (a : ℝ)) ^ (m + 1) /
            (((m + 1 : ℕ) : ℝ) * (1 - (W : ℝ) / (a : ℝ))) := by
      rw [← hx0]
      have hden : 0 < ((m + 1 : ℕ) : ℝ) * (1 - x) := by
        have h1 : 0 < 1 - x := by linarith
        positivity
      have hden0 : 0 < ((m + 1 : ℕ) : ℝ) * (1 - x0) := by
        have h1 : 0 < 1 - x0 := by linarith
        positivity
      rw [div_le_div_iff₀ hden hden0]
      have hpow : x ^ (m + 1) ≤ x0 ^ (m + 1) := pow_le_pow_left₀ hx0' hx_le (m + 1)
      have hA : x ^ (m + 1) * (1 - x0) ≤ x0 ^ (m + 1) * (1 - x0) :=
        mul_le_mul_of_nonneg_right hpow (by linarith)
      have hB : x0 ^ (m + 1) * (1 - x0) ≤ x0 ^ (m + 1) * (1 - x) :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hx0nonneg (m + 1))
      have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      nlinarith [hA, hB, hmpos]
    exact ⟨by rw [hlog_eq, hpoly_eq]; ring, hsh.1, hsh.2.trans hbound_le⟩
  have hrem_nonneg : ∀ p ∈ S, 0 ≤ -(log (1 - ((a - p : ℕ) : ℝ) / (a : ℝ)) +
      ∑ i ∈ Finset.range m, (((a - p : ℕ) : ℝ) / (a : ℝ)) ^ (i + 1) / ((i : ℝ) + 1)) :=
    fun p hp => (hpoint p hp).2.1
  have hrem_le : ∀ p ∈ S, -(log (1 - ((a - p : ℕ) : ℝ) / (a : ℝ)) +
      ∑ i ∈ Finset.range m, (((a - p : ℕ) : ℝ) / (a : ℝ)) ^ (i + 1) / ((i : ℝ) + 1))
      ≤ ((W : ℝ) / (a : ℝ)) ^ (m + 1) /
          (((m + 1 : ℕ) : ℝ) * (1 - (W : ℝ) / (a : ℝ))) :=
    fun p hp => (hpoint p hp).2.2
  have hsum_eq : (∑ p ∈ S, log (p : ℝ)) =
      (C : ℝ) * log (a : ℝ) - (K : ℝ) / ((L : ℝ) * (a : ℝ) ^ m) -
        ∑ p ∈ S, (-(log (1 - ((a - p : ℕ) : ℝ) / (a : ℝ)) +
            ∑ i ∈ Finset.range m,
              (((a - p : ℕ) : ℝ) / (a : ℝ)) ^ (i + 1) / ((i : ℝ) + 1))) := by
    calc (∑ p ∈ S, log (p : ℝ))
        = ∑ p ∈ S, (log (a : ℝ) -
            ((P p : ℕ) : ℝ) / ((L : ℝ) * (a : ℝ) ^ m) -
            (-(log (1 - ((a - p : ℕ) : ℝ) / (a : ℝ)) +
              ∑ i ∈ Finset.range m,
                (((a - p : ℕ) : ℝ) / (a : ℝ)) ^ (i + 1) / ((i : ℝ) + 1)))) := by
          apply Finset.sum_congr rfl; intro p hp; exact (hpoint p hp).1
      _ = (∑ p ∈ S, log (a : ℝ)) -
            (∑ p ∈ S, ((P p : ℕ) : ℝ) / ((L : ℝ) * (a : ℝ) ^ m)) -
            ∑ p ∈ S, (-(log (1 - ((a - p : ℕ) : ℝ) / (a : ℝ)) +
              ∑ i ∈ Finset.range m,
                (((a - p : ℕ) : ℝ) / (a : ℝ)) ^ (i + 1) / ((i : ℝ) + 1))) := by
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      _ = (C : ℝ) * log (a : ℝ) - (K : ℝ) / ((L : ℝ) * (a : ℝ) ^ m) -
            ∑ p ∈ S, (-(log (1 - ((a - p : ℕ) : ℝ) / (a : ℝ)) +
              ∑ i ∈ Finset.range m,
                (((a - p : ℕ) : ℝ) / (a : ℝ)) ^ (i + 1) / ((i : ℝ) + 1))) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, ← Finset.sum_div]
          have hKs : (∑ p ∈ S, ((P p : ℕ) : ℝ)) = (K : ℝ) := by
            rw [← Nat.cast_sum, hKS]
          rw [hKs]
  have hRsum_nonneg : 0 ≤ ∑ p ∈ S, (-(log (1 - ((a - p : ℕ) : ℝ) / (a : ℝ)) +
      ∑ i ∈ Finset.range m, (((a - p : ℕ) : ℝ) / (a : ℝ)) ^ (i + 1) / ((i : ℝ) + 1))) :=
    Finset.sum_nonneg hrem_nonneg
  have hRsum_le : (∑ p ∈ S, (-(log (1 - ((a - p : ℕ) : ℝ) / (a : ℝ)) +
      ∑ i ∈ Finset.range m, (((a - p : ℕ) : ℝ) / (a : ℝ)) ^ (i + 1) / ((i : ℝ) + 1))))
      ≤ (C : ℝ) * (((W : ℝ) / (a : ℝ)) ^ (m + 1) /
          (((m + 1 : ℕ) : ℝ) * (1 - (W : ℝ) / (a : ℝ)))) := by
    calc (∑ p ∈ S, (-(log (1 - ((a - p : ℕ) : ℝ) / (a : ℝ)) +
        ∑ i ∈ Finset.range m, (((a - p : ℕ) : ℝ) / (a : ℝ)) ^ (i + 1) / ((i : ℝ) + 1))))
        ≤ ∑ _p ∈ S, (((W : ℝ) / (a : ℝ)) ^ (m + 1) /
            (((m + 1 : ℕ) : ℝ) * (1 - (W : ℝ) / (a : ℝ)))) := Finset.sum_le_sum hrem_le
      _ = (C : ℝ) * (((W : ℝ) / (a : ℝ)) ^ (m + 1) /
            (((m + 1 : ℕ) : ℝ) * (1 - (W : ℝ) / (a : ℝ)))) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have hCnonneg : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
  constructor
  · have h1 : (C : ℝ) * ((logLo Qprec a 1 (Nat.log2 a) : ℝ) / (Qprec : ℝ)) ≤
        (C : ℝ) * log (a : ℝ) := mul_le_mul_of_nonneg_left hloglo hCnonneg
    rw [hsum_eq]
    linarith [h1, hRsum_le]
  · have h1 : (C : ℝ) * log (a : ℝ) ≤
        (C : ℝ) * ((logHi Qprec a 1 (Nat.log2 a) : ℝ) / (Qprec : ℝ)) :=
      mul_le_mul_of_nonneg_left hloghi hCnonneg
    have hCerr : (0 : ℝ) ≤ (C : ℝ) * (((W : ℝ) / (a : ℝ)) ^ (m + 1) /
        (((m + 1 : ℕ) : ℝ) * (1 - (W : ℝ) / (a : ℝ)))) := mul_nonneg hCnonneg herr_nonneg
    rw [hsum_eq]
    linarith [h1, hRsum_nonneg, hCerr]

/-- Every `1 ≤ j ≤ 16` divides 720720. -/
theorem dvd_720720 : ∀ j < 16, (j + 1) ∣ 720720 := by
  intro j hj
  interval_cases j <;> norm_num

end LeanLab.BS2022GRH.SchoenfeldThetaDigitsS76

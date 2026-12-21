/- AI wrote this Lean code for CODEX task883. Goldbach is open.
Use a verified prime bitmap and exact modular arithmetic to count primes.
The Schoenfeld endpoint is used on p. 340. -/
import LeanLab.Verifications.Top50.BitSieve

namespace LeanLab.BS2022GRH.SchoenfeldBitCount883

open Finset

private theorem low_digit {k a : ℕ} (hk : 0 < k)
    (h : ∀ b, a.testBit b = true → k ∣ b) :
    a % 2 ^ k = if a.testBit 0 then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_mod_two_pow]
  cases b with
  | zero =>
    cases a.testBit 0 <;> simp [hk]
  | succ b =>
    have hf : (decide (b + 1 < k) && a.testBit (b + 1)) = false := by
      cases hbit : a.testBit (b + 1)
      · simp
      · have hge := Nat.le_of_dvd (by omega : 0 < b + 1) (h _ hbit)
        simp [not_lt_of_ge hge]
    change (decide (b + 1 < k) && a.testBit (b + 1)) = _
    rw [hf]
    split <;> simp [Nat.testBit_add_one]

private theorem sparse_mod_count {k : ℕ} (hk : 0 < k) (m a : ℕ)
    (hm : m < 2 ^ k - 1) (ha : a < 2 ^ (k * m))
    (h : ∀ b, a.testBit b = true → k ∣ b) :
    a % (2 ^ k - 1) = ((range m).filter (fun i => a.testBit (k * i))).card := by
  induction m generalizing a with
  | zero =>
    have ha0 : a = 0 := by simpa using ha
    simp [ha0]
  | succ m ih =>
    set q := a / 2 ^ k with hq
    set b := if a.testBit 0 then 1 else 0 with hb
    have hlow := low_digit hk h
    change a % 2 ^ k = b at hlow
    have haEq : a = 2 ^ k * q + b := by
      rw [← hlow, hq, Nat.div_add_mod]
    have hqbound : q < 2 ^ (k * m) := by
      apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (2 : ℕ) ^ k)).2
      simpa only [Nat.mul_succ, pow_add] using ha
    have hqsparse (i : ℕ) (hi : q.testBit i = true) : k ∣ i := by
      have hi' : a.testBit (i + k) = true := by rwa [Nat.testBit_add]
      exact (Nat.dvd_add_iff_left (dvd_refl k)).2 (h _ hi')
    have hqm := ih q (by omega) hqbound hqsparse
    have hmod : 2 ^ k ≡ 1 [MOD 2 ^ k - 1] := by
      have he : 1 + (2 ^ k - 1) = (2 : ℕ) ^ k := by have := Nat.two_pow_pos k; omega
      have hh : 1 + (2 ^ k - 1) ≡ 1 [MOD 2 ^ k - 1] :=
        (Nat.add_modulus_modEq_iff).2 (Nat.ModEq.refl 1)
      conv_lhs => rw [← he]
      exact hh
    have hsum : ((range (m+1)).filter (fun i => a.testBit (k*i))).card =
        ((range m).filter (fun i => q.testBit (k*i))).card + b := by
      simp only [card_filter]
      rw [Finset.sum_range_succ']
      simp only [Nat.mul_succ, Nat.testBit_add, Nat.mul_zero, hq, hb]
    have hcap : ((range (m+1)).filter (fun i => a.testBit (k*i))).card < 2 ^ k - 1 :=
      (card_filter_le _ _).trans_lt (by simpa using hm)
    have hr := (hmod.mul (Nat.ModEq.refl q)).add (Nat.ModEq.refl b)
    rw [one_mul, ← haEq] at hr
    have ht := hr.trans ((Nat.mod_modEq q (2 ^ k - 1)).symm.add_right b)
    rw [hqm, ← hsum] at ht
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hcap] using ht

#print axioms low_digit
#print axioms sparse_mod_count


private def countBits (a mask k : ℕ) : ℕ :=
  ((List.range k).map (fun r => ((a >>> r) &&& mask) % (2 ^ k - 1))).sum

private theorem countBits_correct (a mask k m : ℕ) (hk : 0 < k) (hm : m < 2 ^ k - 1)
    (hmask : ∀ b, mask.testBit b = true ↔ b < k * m ∧ k ∣ b) :
    countBits a mask k = ((range (k * m)).filter (fun i => a.testBit i)).card := by
  have hrow (r : ℕ) :
      ((a >>> r) &&& mask) % (2 ^ k - 1) =
        ((range m).filter (fun i => a.testBit (k * i + r))).card := by
    have hs (b : ℕ) (hb : ((a >>> r) &&& mask).testBit b = true) := by
      simp only [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true, hmask] at hb
      exact hb.2
    have hn : ((a >>> r) &&& mask) < 2 ^ (k * m) := by
      by_contra! he
      have hne : ((a >>> r) &&& mask) ≠ 0 := ne_of_gt ((Nat.two_pow_pos _).trans_le he)
      have hlog := (Nat.le_log2 hne).2 he
      have hlast := hs _ (Nat.testBit_log2 hne)
      omega
    rw [sparse_mod_count hk m _ hm hn (fun i hi => (hs i hi).2)]
    congr 1
    apply filter_congr
    intro i hi
    simp only [mem_range] at hi
    simp [Nat.testBit_and, Nat.testBit_shiftRight, hmask, Nat.mul_lt_mul_of_pos_left hi hk,
      dvd_mul_right, Nat.add_comm r]
  change (∑ r ∈ range k, ((a >>> r) &&& mask) % (2 ^ k - 1)) = _
  simp_rw [hrow]
  simp only [card_filter]
  rw [← sum_product' (range k) (range m)
    (fun r i => if a.testBit (k * i + r) then 1 else (0 : ℕ))]
  symm
  apply sum_bij (fun i _ => (i % k, i / k))
  · intro i hi
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hk),
      mem_range.mpr ((Nat.div_lt_iff_lt_mul hk).2 (by simpa [mul_comm] using mem_range.mp hi))⟩
  · intro i hi j hj hij
    have h1 : i % k = j % k := congrArg Prod.fst hij
    have h2 : i / k = j / k := congrArg Prod.snd hij
    rw [← Nat.div_add_mod i k, ← Nat.div_add_mod j k, h1, h2]
  · rintro ⟨r,i⟩ hp
    obtain ⟨hr, hi⟩ := mem_product.mp hp
    simp only [mem_range] at hr hi
    refine ⟨k * i + r, mem_range.mpr ?_, ?_⟩
    · have hf := Nat.mul_lt_mul_of_pos_left hi hk
      have hf' : k * (i + 1) ≤ k * m := Nat.mul_le_mul_left k (by omega)
      rw [Nat.mul_succ] at hf'
      omega
    · ext <;> simp [Nat.mul_add_div hk, Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr]
  · intro i hi
    rw [Nat.div_add_mod]

#print axioms countBits_correct

open LeanLab.Verifications.Top50 LeanLab.Verifications.Top50.Bits

private theorem wsieve_bit_divisor (lo W i : ℕ) (ds : List ℕ)
    (hds : ∀ d ∈ ds, 2 ≤ d) (h : (wsieve lo W ds).testBit i = true) :
    ∃ d, 2 ≤ d ∧ d * d ≤ lo + i ∧ d ∣ lo + i := by
  induction ds with
  | nil => simp [wsieve] at h
  | cons d ds ih =>
    simp only [wsieve, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hd | ht
    · have hd2 := hds d List.mem_cons_self
      set first := firstMul d (max lo (d*d)) with hf
      have hge : max lo (d*d) ≤ first := le_firstMul _ _ (by omega)
      change ((rep d (jOf d W)) <<< (first-lo)).testBit i = true at hd
      simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hd
      have hdiv := ((testBit_rep d (by omega) (jOf d W) _).mp hd.2).2
      have he : i - (first - lo) + first = lo + i := by omega
      exact ⟨d, hd2, by omega, he ▸ Nat.dvd_add hdiv (dvd_firstMul _ _)⟩
    · exact ih (fun p hp => hds p (List.mem_cons_of_mem d hp)) ht

set_option maxRecDepth 100000 in
private theorem wpm_bit_iff {lo W i : ℕ} (hlo : 2 ≤ lo) (hW : lo + W ≤ 10 ^ 8) :
    (wpm lo W).testBit i = true ↔ i < W ∧ (lo + i).Prime := by
  by_cases hi : i < W
  · simp only [hi, true_and]
    constructor
    · exact prime_of_wpm hlo hW
    · intro hp
      simp only [wpm, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one,
        hi, decide_true, Bool.true_and]
      have hc : (wsieve lo W (D (lo + W))).testBit i = false := by
        cases hb : (wsieve lo W (D (lo + W))).testBit i
        · rfl
        · have hall : P10k.all (fun d => decide (2 ≤ d)) = true := by decide +kernel
          have hbound : ∀ d ∈ D (lo + W), 2 ≤ d := fun d hd =>
            of_decide_eq_true (List.all_eq_true.mp hall d (List.mem_of_mem_filter hd))
          obtain ⟨d, hd2, hs, hdvd⟩ := wsieve_bit_divisor lo W i _ hbound hb
          rcases (Nat.dvd_prime hp).mp hdvd with rfl | he
          · omega
          · rw [← he] at hs
            nlinarith
      simp [hc]
  · simp [wpm, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hi]

private theorem count_window_bitmap (lo W k j : ℕ) (hlo : 2 ≤ lo)
    (hW : lo + W ≤ 10 ^ 8) (hk : 0 < k) (hcap : W ≤ k * 2 ^ j)
    (hm : 2 ^ j < 2 ^ k - 1) :
    countBits (wpm lo W) (rep k j) k = ((Ico lo (lo + W)).filter Nat.Prime).card := by
  rw [countBits_correct (wpm lo W) _ k (2 ^ j) hk hm (testBit_rep k hk j)]
  apply card_bij (fun i _ => lo + i)
  · intro i hi
    simp only [mem_filter, mem_range, wpm_bit_iff hlo hW] at hi
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hi.2.2⟩
  · intro a _ b _ he
    omega
  · intro n hn
    obtain ⟨hI, hp⟩ := mem_filter.mp hn
    obtain ⟨ha, hb⟩ := mem_Ico.mp hI
    refine ⟨n - lo, ?_, by omega⟩
    simp only [mem_filter, mem_range, wpm_bit_iff hlo hW]
    exact ⟨by omega, by omega, by simpa only [Nat.add_sub_of_le ha] using hp⟩

#print axioms wsieve_bit_divisor
#print axioms wpm_bit_iff
#print axioms count_window_bitmap

/-- Exact prime count by a bitmap on a window of at most 1114112 integers. -/
def windowCount (lo width : ℕ) : ℕ :=
  countBits (wpm lo width) (rep 17 16) 17

theorem windowCount_correct (lo width : ℕ) (hlo : 2 ≤ lo)
    (hhi : lo + width ≤ 10 ^ 8) (hw : width ≤ 1114112) :
    windowCount lo width = ((Ico lo (lo + width)).filter Nat.Prime).card :=
  count_window_bitmap lo width 17 16 hlo hhi (by decide) hw (by decide)

#print axioms windowCount_correct

/-- The verified window bitmap has precisely the bits of the primes in the window. -/
theorem windowBitmap_bit {lo width i : ℕ} (hlo : 2 ≤ lo) (hhi : lo + width ≤ 10 ^ 8) :
    (wpm lo width).testBit i = true ↔ i < width ∧ (lo + i).Prime :=
  wpm_bit_iff hlo hhi

#print axioms windowBitmap_bit

end LeanLab.BS2022GRH.SchoenfeldBitCount883

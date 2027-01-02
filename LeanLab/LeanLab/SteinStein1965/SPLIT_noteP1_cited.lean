/-
Split of the modified pair statement in Statements.lean: the range from 1457284
through 10 ^ 8 is cut in half at 5 * 10 ^ 7 for both the decomposition step and the
square-root comparison. Each half is strictly weaker than the whole, and the assembly
is a case split on the half holding N. The least pair member is built here from the
existence leaf; the square-root comparison is the remaining arithmetic content.
-/
import LeanLab.SteinStein1965.Statements
import LeanLab.Verifications.U1497Split.Core

namespace LeanLab.SteinStein1965

open LeanLab.Verifications.U1497Split.Core

set_option Elab.async false

private theorem rep_lt_z8n3v (d : ℕ) (hd : 1 ≤ d) : ∀ j, rep d j < 2 ^ (d * 2 ^ j)
  | 0 => by
    have : 2 ^ 1 ≤ 2 ^ (d * 2 ^ 0) := Nat.pow_le_pow_right (by norm_num) (by simpa using hd)
    simp only [rep]; omega
  | j + 1 => by
    have ih := rep_lt_z8n3v d hd j
    simp only [rep, dup]
    have h2 : d * 2 ^ (j + 1) = d * 2 ^ j + d * 2 ^ j := by ring
    rw [h2]
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by norm_num) (by omega))
    · rw [Nat.shiftLeft_eq, pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (by positivity)

private theorem testBit_one_iff_z8n3v (m : ℕ) : (1 : ℕ).testBit m = true ↔ m = 0 := by
  rcases m with _ | m
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, iff_false]
    rw [Nat.testBit_eq_false_of_lt]
    · simp
    · exact Nat.one_lt_two_pow (by omega)

private theorem testBit_rep_z8n3v (d : ℕ) (hd : 1 ≤ d) : ∀ j m,
    (rep d j).testBit m = true ↔ m < d * 2 ^ j ∧ d ∣ m
  | 0, m => by
    simp only [rep, pow_zero, mul_one, testBit_one_iff_z8n3v]
    constructor
    · rintro rfl; exact ⟨by omega, dvd_zero d⟩
    · rintro ⟨hm, k, rfl⟩
      have : k < 1 := Nat.lt_of_mul_lt_mul_left (by simpa using hm)
      have : k = 0 := by omega
      simp [this]
  | j + 1, m => by
    have ih := testBit_rep_z8n3v d hd j
    have hlt := rep_lt_z8n3v d hd j
    have h2 : d * 2 ^ (j + 1) = d * 2 ^ j + d * 2 ^ j := by ring
    have hds : d ∣ d * 2 ^ j := ⟨2 ^ j, rfl⟩
    simp only [rep, dup, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    rw [h2]
    by_cases hm : m < d * 2 ^ j
    · rw [ih]
      constructor
      · rintro (⟨h1, h3⟩ | ⟨h1, _⟩)
        · exact ⟨by omega, h3⟩
        · omega
      · rintro ⟨_, h3⟩; exact Or.inl ⟨hm, h3⟩
    · have hb : (rep d j).testBit m = false :=
        Nat.testBit_eq_false_of_lt
          (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [hb, ih]
      have hdvd : d ∣ m - d * 2 ^ j ↔ d ∣ m := by
        constructor
        · intro h
          have := Nat.dvd_add h hds
          rwa [Nat.sub_add_cancel (by omega)] at this
        · intro h; exact Nat.dvd_sub h hds
      constructor
      · rintro (h | ⟨_, h1, h3⟩)
        · simp at h
        · exact ⟨by omega, hdvd.mp h3⟩
      · rintro ⟨h1, h3⟩
        exact Or.inr ⟨by omega, by omega, hdvd.mpr h3⟩

private theorem lt_jOf_z8n3v (d L : ℕ) (hd : 1 ≤ d) : L < d * 2 ^ jOf d L := by
  have h1 : L / d < 2 ^ ((L / d).log2 + 1) := Nat.lt_log2_self
  have h2 : L < d * (L / d + 1) := by
    have := Nat.div_add_mod L d
    have := Nat.mod_lt L (show d > 0 by omega)
    rw [mul_add]; omega
  exact lt_of_lt_of_le h2 (Nat.mul_le_mul_left d h1)

private theorem le_firstMul_z8n3v (d t : ℕ) (hd : 1 ≤ d) : t ≤ firstMul d t := by
  unfold firstMul
  have h1 := Nat.div_add_mod (t + d - 1) d
  have h2 := Nat.mod_lt (t + d - 1) (show d > 0 by omega)
  omega

private theorem firstMul_le_z8n3v (d t k : ℕ) (hd : 1 ≤ d) (h : t ≤ d * k) :
    firstMul d t ≤ d * k := by
  unfold firstMul
  apply Nat.mul_le_mul_left
  have : (t + d - 1) / d < k + 1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    rw [add_mul, one_mul, mul_comm k d]; omega
  omega

private theorem dvd_firstMul_z8n3v (d t : ℕ) : d ∣ firstMul d t := ⟨_, rfl⟩

private theorem foldr_or_bit_of_mem_z8n3v (L : List ℕ) (g : ℕ → ℕ) (i d : ℕ)
    (hd : d ∈ L) (h : (g d).testBit i = true) :
    (L.foldr (fun d acc => acc ||| g d) 0).testBit i = true := by
  induction L with
  | nil => simp at hd
  | cons a t ih =>
    rcases List.mem_cons.mp hd with rfl | ht
    · have hf : List.foldr (fun d acc => acc ||| g d) 0 (d :: t) =
          (List.foldr (fun d acc => acc ||| g d) 0 t) ||| g d := rfl
      rw [hf]; simp only [Nat.testBit_or, Bool.or_eq_true]; exact Or.inr h
    · have hf : List.foldr (fun d acc => acc ||| g d) 0 (a :: t) =
          (List.foldr (fun d acc => acc ||| g d) 0 t) ||| g a := rfl
      rw [hf]; simp only [Nat.testBit_or, Bool.or_eq_true]; exact Or.inl (ih ht)

private theorem wsieve_term_bit_z8n3v (lo W m d : ℕ) (hd : 1 ≤ d) (hdm : d * d ≤ m)
    (hlo : lo ≤ m) (hmW : m < lo + W) (hdv : d ∣ m) :
    ((rep d (jOf d W) <<< (firstMul d (max lo (d * d)) - lo)).testBit (m - lo)) = true := by
  obtain ⟨k, rfl⟩ := hdv
  have hf1 := le_firstMul_z8n3v d (max lo (d * d)) hd
  have hf2 := firstMul_le_z8n3v d (max lo (d * d)) k hd (by omega)
  have hJ := lt_jOf_z8n3v d W hd
  rw [Nat.testBit_shiftLeft]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by omega, (testBit_rep_z8n3v d hd _ _).mpr ⟨by omega, ?_⟩⟩
  have e : d * k - lo - (firstMul d (max lo (d * d)) - lo) =
      d * k - firstMul d (max lo (d * d)) := by omega
  rw [e]
  exact Nat.dvd_sub (dvd_mul_right d k) (dvd_firstMul_z8n3v _ _)

private theorem p32c_prime_z8n3v {q : ℕ} (hq : q ∈ P32c) : q.Prime := by
  have hall : P32c.all (fun x => primeB x) = true := by
    decide +kernel
  exact primeB_sound (List.all_eq_true.mp hall q hq)

private theorem noDivFrom_complete_z8n3v (n : ℕ) (hn : 2 ≤ n) :
    ∀ (fuel d : ℕ), 1 ≤ fuel → d + fuel = n + 2 → 2 ≤ d →
      (∀ m, 2 ≤ m → m * m ≤ n → ¬ m ∣ n) → noDivFrom n fuel d = true := by
  intro fuel
  induction fuel with
  | zero => intro d hf; omega
  | succ k ih =>
    intro d hf heq hd hnd
    simp only [noDivFrom]
    by_cases hlt : n < d * d
    · simp [hlt]
    · rw [if_neg hlt]
      have hmod : n % d ≠ 0 := by
        intro h0
        exact hnd d hd (le_of_not_gt hlt) (Nat.dvd_of_mod_eq_zero h0)
      rw [if_neg hmod]
      cases k with
      | zero =>
        exfalso
        have hd_eq : d = n + 1 := by omega
        subst hd_eq
        have : n < (n + 1) * (n + 1) := by nlinarith
        exact absurd this hlt
      | succ k' =>
        exact ih (d + 1) (by omega) (by omega) (by omega) hnd

private theorem primeB_of_prime_z8n3v {n : ℕ} (h : n.Prime) : primeB n = true := by
  have h2 : 2 ≤ n := h.two_le
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨h2, noDivFrom_complete_z8n3v n h2 n 2 (by omega) (by omega) (by decide) ?_⟩
  intro m hm hms hdiv
  rcases (Nat.dvd_prime h).mp hdiv with hm1 | hmn
  · omega
  · have hm2 : 2 ≤ m := by rw [hmn]; exact h.two_le
    rw [← hmn] at hms
    have hmul : m * 2 ≤ m * m := Nat.mul_le_mul_left m hm2
    omega

private theorem mem_P32c_z8n3v {m : ℕ} (hm : m < 10000) (hmp : m.Prime) : m ∈ P32c := by
  have heq : (List.range 10000).filter (fun x => primeB x) = P32c.take 1229 := by
    decide +kernel
  have hmem : m ∈ (List.range 10000).filter (fun x => primeB x) := by
    rw [List.mem_filter]
    exact ⟨List.mem_range.mpr hm, primeB_of_prime_z8n3v hmp⟩
  rw [heq] at hmem
  exact List.mem_of_mem_take hmem

private theorem Q_mem_z8n3v {lo q : ℕ}
    (hq : q ∈ P32c.filter (fun q => decide (q * q < lo) && decide (q ≤ 2953) && decide (q % 4 = 1))) :
    q.Prime ∧ q % 4 = 1 ∧ q * q < lo := by
  rw [List.mem_filter] at hq
  obtain ⟨hmem, hcond⟩ := hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  exact ⟨p32c_prime_z8n3v hmem, hcond.2, hcond.1.1⟩

private theorem prime_of_Pexpr_z8n3v {lo W i : ℕ} (h2 : 2 ≤ lo) (hW : lo + W ≤ 10 ^ 8)
    (h : (((((P32c.filter (fun p => decide (p * p < lo + W))).foldr
        (fun d acc => acc ||| (rep d (jOf d W) <<< (firstMul d (max lo (d * d)) - lo))) 0) % 2 ^ W) ^^^ (2 ^ W - 1))).testBit i = true) :
    (lo + i).Prime := by
  simp only [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one] at h
  by_cases hiW : i < W
  · simp only [hiW, decide_true, Bool.true_and] at h
    by_contra hp
    set m := lo + i with hm
    have hmf := Nat.minFac_prime (show m ≠ 1 by omega)
    have hsq : m.minFac * m.minFac ≤ m := by
      have := Nat.minFac_sq_le_self (show 0 < m by omega) hp
      simpa [sq] using this
    have hmf10k : m.minFac < 10000 := by
      by_contra hbig
      have h' := not_lt.mp hbig
      have : 10000 * 10000 ≤ m.minFac * m.minFac := Nat.mul_le_mul h' h'
      omega
    have hmemP : m.minFac ∈ P32c := mem_P32c_z8n3v (by omega) hmf
    have hfil : m.minFac ∈ P32c.filter (fun p => decide (p * p < lo + W)) := by
      rw [List.mem_filter]
      exact ⟨hmemP, by simp; omega⟩
    have hbit : ((P32c.filter (fun p => decide (p * p < lo + W))).foldr
        (fun d acc => acc ||| (rep d (jOf d W) <<< (firstMul d (max lo (d * d)) - lo))) 0).testBit (m - lo) = true := by
      exact foldr_or_bit_of_mem_z8n3v _ (fun d => rep d (jOf d W) <<< (firstMul d (max lo (d * d)) - lo)) (m - lo) m.minFac hfil
        (wsieve_term_bit_z8n3v lo W m m.minFac (by have := hmf.two_le; omega) hsq (by omega) (by omega) (Nat.minFac_dvd m))
    rw [show m - lo = i by omega] at hbit
    rw [hbit] at h
    simp at h
  · simp [hiW] at h

private theorem of_gm_z8n3v (P : ℕ) : ∀ (Q : List ℕ) (n : ℕ),
    (gm P Q).testBit n = true → ∃ q ∈ Q, q ≤ n ∧ P.testBit (n - q) = true := by
  intro Q
  induction Q with
  | nil => intro n h; simp [gm] at h
  | cons a t ih =>
    intro n h
    simp only [gm, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with ⟨h1, h2⟩ | h
    · exact ⟨a, by simp, h1, h2⟩
    · obtain ⟨q, hq, h3⟩ := ih n h
      exact ⟨q, List.mem_cons_of_mem _ hq, h3⟩

private lemma mod4_dvd_sub_z8n3v {n A : ℕ} (hA4 : A % 4 = 2) (hn4 : n % 4 = 2) (hAn : A ≤ n) :
    4 ∣ n - A := by
  omega

private lemma mod4_sub_one_z8n3v {n q : ℕ} (hn4 : n % 4 = 2) (hq4 : q % 4 = 1) (hle : q ≤ n) :
    (n - q) % 4 = 1 := by
  omega

private theorem testBit_M_z8n3v {lo A B n : ℕ} (hlo : lo ≤ A) (hA : A ≤ n) (hB : n ≤ B)
    (h4 : 4 ∣ n - A) :
    (((rep 4 (jOf 4 (B - lo)) <<< (A - lo)) % 2 ^ (B - lo + 1))).testBit (n - lo) = true := by
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq]
  refine ⟨by omega, by omega, ?_⟩
  refine (testBit_rep_z8n3v 4 (by norm_num) (jOf 4 (B - lo)) (n - lo - (A - lo))).mpr ⟨?_, ?_⟩
  · have := lt_jOf_z8n3v 4 (B - lo) (by norm_num); omega
  · rw [show n - lo - (A - lo) = n - A by omega]; exact h4

private theorem p1_window_z8n3v {lo A B W : ℕ} {Q : List ℕ}
    (h2 : 2 ≤ lo) (hW : lo + W ≤ 10 ^ 8) (hlo : lo ≤ A) (hA4 : A % 4 = 2)
    (hQprime : ∀ q ∈ Q, q.Prime) (hQ4 : ∀ q ∈ Q, q % 4 = 1)
    (hQcap : ∀ q ∈ Q, q * q < A)
    (hEq : ((rep 4 (jOf 4 (B - lo)) <<< (A - lo)) % 2 ^ (B - lo + 1) &&&
      gm ((((P32c.filter (fun p => decide (p * p < lo + W))).foldr
        (fun d acc => acc ||| (rep d (jOf d W) <<< (firstMul d (max lo (d * d)) - lo))) 0) % 2 ^ W) ^^^ (2 ^ W - 1)) Q =
      ((rep 4 (jOf 4 (B - lo)) <<< (A - lo)) % 2 ^ (B - lo + 1)))) :
    ∀ n, A ≤ n → n ≤ B → n % 4 = 2 → ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  intro n hAn hnB hn4
  have h4div : 4 ∣ n - A := mod4_dvd_sub_z8n3v hA4 hn4 hAn
  have hbit := testBit_M_z8n3v (lo := lo) (A := A) (B := B) (n := n) hlo hAn hnB h4div
  rw [← hEq, Nat.testBit_and, Bool.and_eq_true] at hbit
  obtain ⟨q, hqQ, hqleidx, hbitP⟩ := of_gm_z8n3v _ Q (n - lo) hbit.2
  have hqprime := hQprime q hqQ
  have hq4 := hQ4 q hqQ
  have hqcap := hQcap q hqQ
  have hprim : (n - q).Prime := by
    have hp := prime_of_Pexpr_z8n3v h2 hW hbitP
    have hidx : lo + (n - lo - q) = n - q := by omega
    rwa [hidx] at hp
  have hnq4 : (n - q) % 4 = 1 := mod4_sub_one_z8n3v hn4 hq4 (by omega)
  exact ⟨q, by omega, Or.inr ⟨hqprime, hq4⟩, Or.inr ⟨hprim, hnq4⟩,
    lt_of_lt_of_le hqcap hAn⟩

private theorem win_0_z8n3v :
    ((rep 4 (jOf 4 (1533394 - 1454333)) <<< (1457286 - 1454333)) % 2 ^ (1533394 - 1454333 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 1454333 + 79062))).foldr
        (fun d acc => acc ||| (rep d (jOf d 79062) <<< (firstMul d (max 1454333 (d * d)) - 1454333))) 0) % 2 ^ 79062) ^^^ (2 ^ 79062 - 1))
        (P32c.filter (fun q => decide (q * q < 1457286) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (1533394 - 1454333)) <<< (1457286 - 1454333)) % 2 ^ (1533394 - 1454333 + 1)) := by
  decide +kernel

private theorem win_1_z8n3v :
    ((rep 4 (jOf 4 (1816978 - 1530445)) <<< (1533398 - 1530445)) % 2 ^ (1816978 - 1530445 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 1530445 + 286534))).foldr
        (fun d acc => acc ||| (rep d (jOf d 286534) <<< (firstMul d (max 1530445 (d * d)) - 1530445))) 0) % 2 ^ 286534) ^^^ (2 ^ 286534 - 1))
        (P32c.filter (fun q => decide (q * q < 1533398) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (1816978 - 1530445)) <<< (1533398 - 1530445)) % 2 ^ (1816978 - 1530445 + 1)) := by
  decide +kernel

private theorem win_2_z8n3v :
    ((rep 4 (jOf 4 (2806978 - 1814029)) <<< (1816982 - 1814029)) % 2 ^ (2806978 - 1814029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 1814029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 1814029 (d * d)) - 1814029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 1816982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (2806978 - 1814029)) <<< (1816982 - 1814029)) % 2 ^ (2806978 - 1814029 + 1)) := by
  decide +kernel

private theorem win_3_z8n3v :
    ((rep 4 (jOf 4 (3796978 - 2804029)) <<< (2806982 - 2804029)) % 2 ^ (3796978 - 2804029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 2804029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 2804029 (d * d)) - 2804029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 2806982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (3796978 - 2804029)) <<< (2806982 - 2804029)) % 2 ^ (3796978 - 2804029 + 1)) := by
  decide +kernel

private theorem win_4_z8n3v :
    ((rep 4 (jOf 4 (4786978 - 3794029)) <<< (3796982 - 3794029)) % 2 ^ (4786978 - 3794029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 3794029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 3794029 (d * d)) - 3794029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 3796982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (4786978 - 3794029)) <<< (3796982 - 3794029)) % 2 ^ (4786978 - 3794029 + 1)) := by
  decide +kernel

private theorem win_5_z8n3v :
    ((rep 4 (jOf 4 (5776978 - 4784029)) <<< (4786982 - 4784029)) % 2 ^ (5776978 - 4784029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 4784029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 4784029 (d * d)) - 4784029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 4786982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (5776978 - 4784029)) <<< (4786982 - 4784029)) % 2 ^ (5776978 - 4784029 + 1)) := by
  decide +kernel

private theorem win_6_z8n3v :
    ((rep 4 (jOf 4 (6766978 - 5774029)) <<< (5776982 - 5774029)) % 2 ^ (6766978 - 5774029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 5774029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 5774029 (d * d)) - 5774029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 5776982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (6766978 - 5774029)) <<< (5776982 - 5774029)) % 2 ^ (6766978 - 5774029 + 1)) := by
  decide +kernel

private theorem win_7_z8n3v :
    ((rep 4 (jOf 4 (7756978 - 6764029)) <<< (6766982 - 6764029)) % 2 ^ (7756978 - 6764029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 6764029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 6764029 (d * d)) - 6764029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 6766982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (7756978 - 6764029)) <<< (6766982 - 6764029)) % 2 ^ (7756978 - 6764029 + 1)) := by
  decide +kernel

private theorem win_8_z8n3v :
    ((rep 4 (jOf 4 (8746978 - 7754029)) <<< (7756982 - 7754029)) % 2 ^ (8746978 - 7754029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 7754029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 7754029 (d * d)) - 7754029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 7756982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (8746978 - 7754029)) <<< (7756982 - 7754029)) % 2 ^ (8746978 - 7754029 + 1)) := by
  decide +kernel

private theorem win_9_z8n3v :
    ((rep 4 (jOf 4 (9736978 - 8744029)) <<< (8746982 - 8744029)) % 2 ^ (9736978 - 8744029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 8744029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 8744029 (d * d)) - 8744029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 8746982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (9736978 - 8744029)) <<< (8746982 - 8744029)) % 2 ^ (9736978 - 8744029 + 1)) := by
  decide +kernel

private theorem win_10_z8n3v :
    ((rep 4 (jOf 4 (10726978 - 9734029)) <<< (9736982 - 9734029)) % 2 ^ (10726978 - 9734029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 9734029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 9734029 (d * d)) - 9734029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 9736982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (10726978 - 9734029)) <<< (9736982 - 9734029)) % 2 ^ (10726978 - 9734029 + 1)) := by
  decide +kernel

private theorem win_11_z8n3v :
    ((rep 4 (jOf 4 (11716978 - 10724029)) <<< (10726982 - 10724029)) % 2 ^ (11716978 - 10724029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 10724029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 10724029 (d * d)) - 10724029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 10726982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (11716978 - 10724029)) <<< (10726982 - 10724029)) % 2 ^ (11716978 - 10724029 + 1)) := by
  decide +kernel

private theorem win_12_z8n3v :
    ((rep 4 (jOf 4 (12706978 - 11714029)) <<< (11716982 - 11714029)) % 2 ^ (12706978 - 11714029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 11714029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 11714029 (d * d)) - 11714029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 11716982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (12706978 - 11714029)) <<< (11716982 - 11714029)) % 2 ^ (12706978 - 11714029 + 1)) := by
  decide +kernel

private theorem win_13_z8n3v :
    ((rep 4 (jOf 4 (13696978 - 12704029)) <<< (12706982 - 12704029)) % 2 ^ (13696978 - 12704029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 12704029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 12704029 (d * d)) - 12704029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 12706982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (13696978 - 12704029)) <<< (12706982 - 12704029)) % 2 ^ (13696978 - 12704029 + 1)) := by
  decide +kernel

private theorem win_14_z8n3v :
    ((rep 4 (jOf 4 (14686978 - 13694029)) <<< (13696982 - 13694029)) % 2 ^ (14686978 - 13694029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 13694029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 13694029 (d * d)) - 13694029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 13696982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (14686978 - 13694029)) <<< (13696982 - 13694029)) % 2 ^ (14686978 - 13694029 + 1)) := by
  decide +kernel

private theorem win_15_z8n3v :
    ((rep 4 (jOf 4 (15676978 - 14684029)) <<< (14686982 - 14684029)) % 2 ^ (15676978 - 14684029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 14684029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 14684029 (d * d)) - 14684029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 14686982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (15676978 - 14684029)) <<< (14686982 - 14684029)) % 2 ^ (15676978 - 14684029 + 1)) := by
  decide +kernel

private theorem win_16_z8n3v :
    ((rep 4 (jOf 4 (16666978 - 15674029)) <<< (15676982 - 15674029)) % 2 ^ (16666978 - 15674029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 15674029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 15674029 (d * d)) - 15674029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 15676982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (16666978 - 15674029)) <<< (15676982 - 15674029)) % 2 ^ (16666978 - 15674029 + 1)) := by
  decide +kernel

private theorem win_17_z8n3v :
    ((rep 4 (jOf 4 (17656978 - 16664029)) <<< (16666982 - 16664029)) % 2 ^ (17656978 - 16664029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 16664029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 16664029 (d * d)) - 16664029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 16666982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (17656978 - 16664029)) <<< (16666982 - 16664029)) % 2 ^ (17656978 - 16664029 + 1)) := by
  decide +kernel

private theorem win_18_z8n3v :
    ((rep 4 (jOf 4 (18646978 - 17654029)) <<< (17656982 - 17654029)) % 2 ^ (18646978 - 17654029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 17654029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 17654029 (d * d)) - 17654029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 17656982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (18646978 - 17654029)) <<< (17656982 - 17654029)) % 2 ^ (18646978 - 17654029 + 1)) := by
  decide +kernel

private theorem win_19_z8n3v :
    ((rep 4 (jOf 4 (19636978 - 18644029)) <<< (18646982 - 18644029)) % 2 ^ (19636978 - 18644029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 18644029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 18644029 (d * d)) - 18644029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 18646982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (19636978 - 18644029)) <<< (18646982 - 18644029)) % 2 ^ (19636978 - 18644029 + 1)) := by
  decide +kernel

private theorem win_20_z8n3v :
    ((rep 4 (jOf 4 (20626978 - 19634029)) <<< (19636982 - 19634029)) % 2 ^ (20626978 - 19634029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 19634029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 19634029 (d * d)) - 19634029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 19636982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (20626978 - 19634029)) <<< (19636982 - 19634029)) % 2 ^ (20626978 - 19634029 + 1)) := by
  decide +kernel

private theorem win_21_z8n3v :
    ((rep 4 (jOf 4 (21616978 - 20624029)) <<< (20626982 - 20624029)) % 2 ^ (21616978 - 20624029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 20624029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 20624029 (d * d)) - 20624029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 20626982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (21616978 - 20624029)) <<< (20626982 - 20624029)) % 2 ^ (21616978 - 20624029 + 1)) := by
  decide +kernel

private theorem win_22_z8n3v :
    ((rep 4 (jOf 4 (22606978 - 21614029)) <<< (21616982 - 21614029)) % 2 ^ (22606978 - 21614029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 21614029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 21614029 (d * d)) - 21614029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 21616982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (22606978 - 21614029)) <<< (21616982 - 21614029)) % 2 ^ (22606978 - 21614029 + 1)) := by
  decide +kernel

private theorem win_23_z8n3v :
    ((rep 4 (jOf 4 (23596978 - 22604029)) <<< (22606982 - 22604029)) % 2 ^ (23596978 - 22604029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 22604029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 22604029 (d * d)) - 22604029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 22606982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (23596978 - 22604029)) <<< (22606982 - 22604029)) % 2 ^ (23596978 - 22604029 + 1)) := by
  decide +kernel

private theorem win_24_z8n3v :
    ((rep 4 (jOf 4 (24586978 - 23594029)) <<< (23596982 - 23594029)) % 2 ^ (24586978 - 23594029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 23594029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 23594029 (d * d)) - 23594029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 23596982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (24586978 - 23594029)) <<< (23596982 - 23594029)) % 2 ^ (24586978 - 23594029 + 1)) := by
  decide +kernel

private theorem win_25_z8n3v :
    ((rep 4 (jOf 4 (25576978 - 24584029)) <<< (24586982 - 24584029)) % 2 ^ (25576978 - 24584029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 24584029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 24584029 (d * d)) - 24584029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 24586982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (25576978 - 24584029)) <<< (24586982 - 24584029)) % 2 ^ (25576978 - 24584029 + 1)) := by
  decide +kernel

private theorem win_26_z8n3v :
    ((rep 4 (jOf 4 (26566978 - 25574029)) <<< (25576982 - 25574029)) % 2 ^ (26566978 - 25574029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 25574029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 25574029 (d * d)) - 25574029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 25576982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (26566978 - 25574029)) <<< (25576982 - 25574029)) % 2 ^ (26566978 - 25574029 + 1)) := by
  decide +kernel

private theorem win_27_z8n3v :
    ((rep 4 (jOf 4 (27556978 - 26564029)) <<< (26566982 - 26564029)) % 2 ^ (27556978 - 26564029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 26564029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 26564029 (d * d)) - 26564029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 26566982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (27556978 - 26564029)) <<< (26566982 - 26564029)) % 2 ^ (27556978 - 26564029 + 1)) := by
  decide +kernel

private theorem win_28_z8n3v :
    ((rep 4 (jOf 4 (28546978 - 27554029)) <<< (27556982 - 27554029)) % 2 ^ (28546978 - 27554029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 27554029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 27554029 (d * d)) - 27554029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 27556982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (28546978 - 27554029)) <<< (27556982 - 27554029)) % 2 ^ (28546978 - 27554029 + 1)) := by
  decide +kernel

private theorem win_29_z8n3v :
    ((rep 4 (jOf 4 (29536978 - 28544029)) <<< (28546982 - 28544029)) % 2 ^ (29536978 - 28544029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 28544029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 28544029 (d * d)) - 28544029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 28546982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (29536978 - 28544029)) <<< (28546982 - 28544029)) % 2 ^ (29536978 - 28544029 + 1)) := by
  decide +kernel

private theorem win_30_z8n3v :
    ((rep 4 (jOf 4 (30526978 - 29534029)) <<< (29536982 - 29534029)) % 2 ^ (30526978 - 29534029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 29534029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 29534029 (d * d)) - 29534029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 29536982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (30526978 - 29534029)) <<< (29536982 - 29534029)) % 2 ^ (30526978 - 29534029 + 1)) := by
  decide +kernel

private theorem win_31_z8n3v :
    ((rep 4 (jOf 4 (31516978 - 30524029)) <<< (30526982 - 30524029)) % 2 ^ (31516978 - 30524029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 30524029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 30524029 (d * d)) - 30524029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 30526982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (31516978 - 30524029)) <<< (30526982 - 30524029)) % 2 ^ (31516978 - 30524029 + 1)) := by
  decide +kernel

private theorem win_32_z8n3v :
    ((rep 4 (jOf 4 (32506978 - 31514029)) <<< (31516982 - 31514029)) % 2 ^ (32506978 - 31514029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 31514029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 31514029 (d * d)) - 31514029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 31516982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (32506978 - 31514029)) <<< (31516982 - 31514029)) % 2 ^ (32506978 - 31514029 + 1)) := by
  decide +kernel

private theorem win_33_z8n3v :
    ((rep 4 (jOf 4 (33496978 - 32504029)) <<< (32506982 - 32504029)) % 2 ^ (33496978 - 32504029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 32504029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 32504029 (d * d)) - 32504029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 32506982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (33496978 - 32504029)) <<< (32506982 - 32504029)) % 2 ^ (33496978 - 32504029 + 1)) := by
  decide +kernel

private theorem win_34_z8n3v :
    ((rep 4 (jOf 4 (34486978 - 33494029)) <<< (33496982 - 33494029)) % 2 ^ (34486978 - 33494029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 33494029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 33494029 (d * d)) - 33494029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 33496982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (34486978 - 33494029)) <<< (33496982 - 33494029)) % 2 ^ (34486978 - 33494029 + 1)) := by
  decide +kernel

private theorem win_35_z8n3v :
    ((rep 4 (jOf 4 (35476978 - 34484029)) <<< (34486982 - 34484029)) % 2 ^ (35476978 - 34484029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 34484029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 34484029 (d * d)) - 34484029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 34486982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (35476978 - 34484029)) <<< (34486982 - 34484029)) % 2 ^ (35476978 - 34484029 + 1)) := by
  decide +kernel

private theorem win_36_z8n3v :
    ((rep 4 (jOf 4 (36466978 - 35474029)) <<< (35476982 - 35474029)) % 2 ^ (36466978 - 35474029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 35474029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 35474029 (d * d)) - 35474029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 35476982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (36466978 - 35474029)) <<< (35476982 - 35474029)) % 2 ^ (36466978 - 35474029 + 1)) := by
  decide +kernel

private theorem win_37_z8n3v :
    ((rep 4 (jOf 4 (37456978 - 36464029)) <<< (36466982 - 36464029)) % 2 ^ (37456978 - 36464029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 36464029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 36464029 (d * d)) - 36464029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 36466982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (37456978 - 36464029)) <<< (36466982 - 36464029)) % 2 ^ (37456978 - 36464029 + 1)) := by
  decide +kernel

private theorem win_38_z8n3v :
    ((rep 4 (jOf 4 (38446978 - 37454029)) <<< (37456982 - 37454029)) % 2 ^ (38446978 - 37454029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 37454029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 37454029 (d * d)) - 37454029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 37456982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (38446978 - 37454029)) <<< (37456982 - 37454029)) % 2 ^ (38446978 - 37454029 + 1)) := by
  decide +kernel

private theorem win_39_z8n3v :
    ((rep 4 (jOf 4 (39436978 - 38444029)) <<< (38446982 - 38444029)) % 2 ^ (39436978 - 38444029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 38444029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 38444029 (d * d)) - 38444029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 38446982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (39436978 - 38444029)) <<< (38446982 - 38444029)) % 2 ^ (39436978 - 38444029 + 1)) := by
  decide +kernel

private theorem win_40_z8n3v :
    ((rep 4 (jOf 4 (40426978 - 39434029)) <<< (39436982 - 39434029)) % 2 ^ (40426978 - 39434029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 39434029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 39434029 (d * d)) - 39434029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 39436982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (40426978 - 39434029)) <<< (39436982 - 39434029)) % 2 ^ (40426978 - 39434029 + 1)) := by
  decide +kernel

private theorem win_41_z8n3v :
    ((rep 4 (jOf 4 (41416978 - 40424029)) <<< (40426982 - 40424029)) % 2 ^ (41416978 - 40424029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 40424029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 40424029 (d * d)) - 40424029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 40426982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (41416978 - 40424029)) <<< (40426982 - 40424029)) % 2 ^ (41416978 - 40424029 + 1)) := by
  decide +kernel

private theorem win_42_z8n3v :
    ((rep 4 (jOf 4 (42406978 - 41414029)) <<< (41416982 - 41414029)) % 2 ^ (42406978 - 41414029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 41414029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 41414029 (d * d)) - 41414029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 41416982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (42406978 - 41414029)) <<< (41416982 - 41414029)) % 2 ^ (42406978 - 41414029 + 1)) := by
  decide +kernel

private theorem win_43_z8n3v :
    ((rep 4 (jOf 4 (43396978 - 42404029)) <<< (42406982 - 42404029)) % 2 ^ (43396978 - 42404029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 42404029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 42404029 (d * d)) - 42404029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 42406982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (43396978 - 42404029)) <<< (42406982 - 42404029)) % 2 ^ (43396978 - 42404029 + 1)) := by
  decide +kernel

private theorem win_44_z8n3v :
    ((rep 4 (jOf 4 (44386978 - 43394029)) <<< (43396982 - 43394029)) % 2 ^ (44386978 - 43394029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 43394029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 43394029 (d * d)) - 43394029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 43396982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (44386978 - 43394029)) <<< (43396982 - 43394029)) % 2 ^ (44386978 - 43394029 + 1)) := by
  decide +kernel

private theorem win_45_z8n3v :
    ((rep 4 (jOf 4 (45376978 - 44384029)) <<< (44386982 - 44384029)) % 2 ^ (45376978 - 44384029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 44384029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 44384029 (d * d)) - 44384029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 44386982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (45376978 - 44384029)) <<< (44386982 - 44384029)) % 2 ^ (45376978 - 44384029 + 1)) := by
  decide +kernel

private theorem win_46_z8n3v :
    ((rep 4 (jOf 4 (46366978 - 45374029)) <<< (45376982 - 45374029)) % 2 ^ (46366978 - 45374029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 45374029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 45374029 (d * d)) - 45374029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 45376982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (46366978 - 45374029)) <<< (45376982 - 45374029)) % 2 ^ (46366978 - 45374029 + 1)) := by
  decide +kernel

private theorem win_47_z8n3v :
    ((rep 4 (jOf 4 (47356978 - 46364029)) <<< (46366982 - 46364029)) % 2 ^ (47356978 - 46364029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 46364029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 46364029 (d * d)) - 46364029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 46366982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (47356978 - 46364029)) <<< (46366982 - 46364029)) % 2 ^ (47356978 - 46364029 + 1)) := by
  decide +kernel

private theorem win_48_z8n3v :
    ((rep 4 (jOf 4 (48346978 - 47354029)) <<< (47356982 - 47354029)) % 2 ^ (48346978 - 47354029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 47354029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 47354029 (d * d)) - 47354029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 47356982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (48346978 - 47354029)) <<< (47356982 - 47354029)) % 2 ^ (48346978 - 47354029 + 1)) := by
  decide +kernel

private theorem win_49_z8n3v :
    ((rep 4 (jOf 4 (49336978 - 48344029)) <<< (48346982 - 48344029)) % 2 ^ (49336978 - 48344029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 48344029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 48344029 (d * d)) - 48344029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 48346982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (49336978 - 48344029)) <<< (48346982 - 48344029)) % 2 ^ (49336978 - 48344029 + 1)) := by
  decide +kernel

private theorem win_50_z8n3v :
    ((rep 4 (jOf 4 (50326978 - 49334029)) <<< (49336982 - 49334029)) % 2 ^ (50326978 - 49334029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 49334029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 49334029 (d * d)) - 49334029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 49336982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (50326978 - 49334029)) <<< (49336982 - 49334029)) % 2 ^ (50326978 - 49334029 + 1)) := by
  decide +kernel

private theorem win_51_z8n3v :
    ((rep 4 (jOf 4 (51316978 - 50324029)) <<< (50326982 - 50324029)) % 2 ^ (51316978 - 50324029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 50324029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 50324029 (d * d)) - 50324029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 50326982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (51316978 - 50324029)) <<< (50326982 - 50324029)) % 2 ^ (51316978 - 50324029 + 1)) := by
  decide +kernel

private theorem win_52_z8n3v :
    ((rep 4 (jOf 4 (52306978 - 51314029)) <<< (51316982 - 51314029)) % 2 ^ (52306978 - 51314029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 51314029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 51314029 (d * d)) - 51314029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 51316982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (52306978 - 51314029)) <<< (51316982 - 51314029)) % 2 ^ (52306978 - 51314029 + 1)) := by
  decide +kernel

private theorem win_53_z8n3v :
    ((rep 4 (jOf 4 (53296978 - 52304029)) <<< (52306982 - 52304029)) % 2 ^ (53296978 - 52304029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 52304029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 52304029 (d * d)) - 52304029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 52306982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (53296978 - 52304029)) <<< (52306982 - 52304029)) % 2 ^ (53296978 - 52304029 + 1)) := by
  decide +kernel

private theorem win_54_z8n3v :
    ((rep 4 (jOf 4 (54286978 - 53294029)) <<< (53296982 - 53294029)) % 2 ^ (54286978 - 53294029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 53294029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 53294029 (d * d)) - 53294029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 53296982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (54286978 - 53294029)) <<< (53296982 - 53294029)) % 2 ^ (54286978 - 53294029 + 1)) := by
  decide +kernel

private theorem win_55_z8n3v :
    ((rep 4 (jOf 4 (55276978 - 54284029)) <<< (54286982 - 54284029)) % 2 ^ (55276978 - 54284029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 54284029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 54284029 (d * d)) - 54284029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 54286982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (55276978 - 54284029)) <<< (54286982 - 54284029)) % 2 ^ (55276978 - 54284029 + 1)) := by
  decide +kernel

private theorem win_56_z8n3v :
    ((rep 4 (jOf 4 (56266978 - 55274029)) <<< (55276982 - 55274029)) % 2 ^ (56266978 - 55274029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 55274029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 55274029 (d * d)) - 55274029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 55276982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (56266978 - 55274029)) <<< (55276982 - 55274029)) % 2 ^ (56266978 - 55274029 + 1)) := by
  decide +kernel

private theorem win_57_z8n3v :
    ((rep 4 (jOf 4 (57256978 - 56264029)) <<< (56266982 - 56264029)) % 2 ^ (57256978 - 56264029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 56264029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 56264029 (d * d)) - 56264029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 56266982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (57256978 - 56264029)) <<< (56266982 - 56264029)) % 2 ^ (57256978 - 56264029 + 1)) := by
  decide +kernel

private theorem win_58_z8n3v :
    ((rep 4 (jOf 4 (58246978 - 57254029)) <<< (57256982 - 57254029)) % 2 ^ (58246978 - 57254029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 57254029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 57254029 (d * d)) - 57254029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 57256982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (58246978 - 57254029)) <<< (57256982 - 57254029)) % 2 ^ (58246978 - 57254029 + 1)) := by
  decide +kernel

private theorem win_59_z8n3v :
    ((rep 4 (jOf 4 (59236978 - 58244029)) <<< (58246982 - 58244029)) % 2 ^ (59236978 - 58244029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 58244029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 58244029 (d * d)) - 58244029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 58246982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (59236978 - 58244029)) <<< (58246982 - 58244029)) % 2 ^ (59236978 - 58244029 + 1)) := by
  decide +kernel

private theorem win_60_z8n3v :
    ((rep 4 (jOf 4 (60226978 - 59234029)) <<< (59236982 - 59234029)) % 2 ^ (60226978 - 59234029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 59234029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 59234029 (d * d)) - 59234029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 59236982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (60226978 - 59234029)) <<< (59236982 - 59234029)) % 2 ^ (60226978 - 59234029 + 1)) := by
  decide +kernel

private theorem win_61_z8n3v :
    ((rep 4 (jOf 4 (61216978 - 60224029)) <<< (60226982 - 60224029)) % 2 ^ (61216978 - 60224029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 60224029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 60224029 (d * d)) - 60224029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 60226982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (61216978 - 60224029)) <<< (60226982 - 60224029)) % 2 ^ (61216978 - 60224029 + 1)) := by
  decide +kernel

private theorem win_62_z8n3v :
    ((rep 4 (jOf 4 (62206978 - 61214029)) <<< (61216982 - 61214029)) % 2 ^ (62206978 - 61214029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 61214029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 61214029 (d * d)) - 61214029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 61216982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (62206978 - 61214029)) <<< (61216982 - 61214029)) % 2 ^ (62206978 - 61214029 + 1)) := by
  decide +kernel

private theorem win_63_z8n3v :
    ((rep 4 (jOf 4 (63196978 - 62204029)) <<< (62206982 - 62204029)) % 2 ^ (63196978 - 62204029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 62204029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 62204029 (d * d)) - 62204029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 62206982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (63196978 - 62204029)) <<< (62206982 - 62204029)) % 2 ^ (63196978 - 62204029 + 1)) := by
  decide +kernel

private theorem win_64_z8n3v :
    ((rep 4 (jOf 4 (64186978 - 63194029)) <<< (63196982 - 63194029)) % 2 ^ (64186978 - 63194029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 63194029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 63194029 (d * d)) - 63194029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 63196982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (64186978 - 63194029)) <<< (63196982 - 63194029)) % 2 ^ (64186978 - 63194029 + 1)) := by
  decide +kernel

private theorem win_65_z8n3v :
    ((rep 4 (jOf 4 (65176978 - 64184029)) <<< (64186982 - 64184029)) % 2 ^ (65176978 - 64184029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 64184029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 64184029 (d * d)) - 64184029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 64186982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (65176978 - 64184029)) <<< (64186982 - 64184029)) % 2 ^ (65176978 - 64184029 + 1)) := by
  decide +kernel

private theorem win_66_z8n3v :
    ((rep 4 (jOf 4 (66166978 - 65174029)) <<< (65176982 - 65174029)) % 2 ^ (66166978 - 65174029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 65174029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 65174029 (d * d)) - 65174029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 65176982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (66166978 - 65174029)) <<< (65176982 - 65174029)) % 2 ^ (66166978 - 65174029 + 1)) := by
  decide +kernel

private theorem win_67_z8n3v :
    ((rep 4 (jOf 4 (67156978 - 66164029)) <<< (66166982 - 66164029)) % 2 ^ (67156978 - 66164029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 66164029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 66164029 (d * d)) - 66164029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 66166982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (67156978 - 66164029)) <<< (66166982 - 66164029)) % 2 ^ (67156978 - 66164029 + 1)) := by
  decide +kernel

private theorem win_68_z8n3v :
    ((rep 4 (jOf 4 (68146978 - 67154029)) <<< (67156982 - 67154029)) % 2 ^ (68146978 - 67154029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 67154029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 67154029 (d * d)) - 67154029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 67156982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (68146978 - 67154029)) <<< (67156982 - 67154029)) % 2 ^ (68146978 - 67154029 + 1)) := by
  decide +kernel

private theorem win_69_z8n3v :
    ((rep 4 (jOf 4 (69136978 - 68144029)) <<< (68146982 - 68144029)) % 2 ^ (69136978 - 68144029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 68144029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 68144029 (d * d)) - 68144029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 68146982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (69136978 - 68144029)) <<< (68146982 - 68144029)) % 2 ^ (69136978 - 68144029 + 1)) := by
  decide +kernel

private theorem win_70_z8n3v :
    ((rep 4 (jOf 4 (70126978 - 69134029)) <<< (69136982 - 69134029)) % 2 ^ (70126978 - 69134029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 69134029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 69134029 (d * d)) - 69134029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 69136982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (70126978 - 69134029)) <<< (69136982 - 69134029)) % 2 ^ (70126978 - 69134029 + 1)) := by
  decide +kernel

private theorem win_71_z8n3v :
    ((rep 4 (jOf 4 (71116978 - 70124029)) <<< (70126982 - 70124029)) % 2 ^ (71116978 - 70124029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 70124029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 70124029 (d * d)) - 70124029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 70126982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (71116978 - 70124029)) <<< (70126982 - 70124029)) % 2 ^ (71116978 - 70124029 + 1)) := by
  decide +kernel

private theorem win_72_z8n3v :
    ((rep 4 (jOf 4 (72106978 - 71114029)) <<< (71116982 - 71114029)) % 2 ^ (72106978 - 71114029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 71114029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 71114029 (d * d)) - 71114029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 71116982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (72106978 - 71114029)) <<< (71116982 - 71114029)) % 2 ^ (72106978 - 71114029 + 1)) := by
  decide +kernel

private theorem win_73_z8n3v :
    ((rep 4 (jOf 4 (73096978 - 72104029)) <<< (72106982 - 72104029)) % 2 ^ (73096978 - 72104029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 72104029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 72104029 (d * d)) - 72104029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 72106982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (73096978 - 72104029)) <<< (72106982 - 72104029)) % 2 ^ (73096978 - 72104029 + 1)) := by
  decide +kernel

private theorem win_74_z8n3v :
    ((rep 4 (jOf 4 (74086978 - 73094029)) <<< (73096982 - 73094029)) % 2 ^ (74086978 - 73094029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 73094029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 73094029 (d * d)) - 73094029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 73096982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (74086978 - 73094029)) <<< (73096982 - 73094029)) % 2 ^ (74086978 - 73094029 + 1)) := by
  decide +kernel

private theorem win_75_z8n3v :
    ((rep 4 (jOf 4 (75076978 - 74084029)) <<< (74086982 - 74084029)) % 2 ^ (75076978 - 74084029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 74084029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 74084029 (d * d)) - 74084029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 74086982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (75076978 - 74084029)) <<< (74086982 - 74084029)) % 2 ^ (75076978 - 74084029 + 1)) := by
  decide +kernel

private theorem win_76_z8n3v :
    ((rep 4 (jOf 4 (76066978 - 75074029)) <<< (75076982 - 75074029)) % 2 ^ (76066978 - 75074029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 75074029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 75074029 (d * d)) - 75074029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 75076982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (76066978 - 75074029)) <<< (75076982 - 75074029)) % 2 ^ (76066978 - 75074029 + 1)) := by
  decide +kernel

private theorem win_77_z8n3v :
    ((rep 4 (jOf 4 (77056978 - 76064029)) <<< (76066982 - 76064029)) % 2 ^ (77056978 - 76064029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 76064029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 76064029 (d * d)) - 76064029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 76066982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (77056978 - 76064029)) <<< (76066982 - 76064029)) % 2 ^ (77056978 - 76064029 + 1)) := by
  decide +kernel

private theorem win_78_z8n3v :
    ((rep 4 (jOf 4 (78046978 - 77054029)) <<< (77056982 - 77054029)) % 2 ^ (78046978 - 77054029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 77054029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 77054029 (d * d)) - 77054029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 77056982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (78046978 - 77054029)) <<< (77056982 - 77054029)) % 2 ^ (78046978 - 77054029 + 1)) := by
  decide +kernel

private theorem win_79_z8n3v :
    ((rep 4 (jOf 4 (79036978 - 78044029)) <<< (78046982 - 78044029)) % 2 ^ (79036978 - 78044029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 78044029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 78044029 (d * d)) - 78044029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 78046982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (79036978 - 78044029)) <<< (78046982 - 78044029)) % 2 ^ (79036978 - 78044029 + 1)) := by
  decide +kernel

private theorem win_80_z8n3v :
    ((rep 4 (jOf 4 (80026978 - 79034029)) <<< (79036982 - 79034029)) % 2 ^ (80026978 - 79034029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 79034029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 79034029 (d * d)) - 79034029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 79036982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (80026978 - 79034029)) <<< (79036982 - 79034029)) % 2 ^ (80026978 - 79034029 + 1)) := by
  decide +kernel

private theorem win_81_z8n3v :
    ((rep 4 (jOf 4 (81016978 - 80024029)) <<< (80026982 - 80024029)) % 2 ^ (81016978 - 80024029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 80024029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 80024029 (d * d)) - 80024029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 80026982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (81016978 - 80024029)) <<< (80026982 - 80024029)) % 2 ^ (81016978 - 80024029 + 1)) := by
  decide +kernel

private theorem win_82_z8n3v :
    ((rep 4 (jOf 4 (82006978 - 81014029)) <<< (81016982 - 81014029)) % 2 ^ (82006978 - 81014029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 81014029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 81014029 (d * d)) - 81014029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 81016982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (82006978 - 81014029)) <<< (81016982 - 81014029)) % 2 ^ (82006978 - 81014029 + 1)) := by
  decide +kernel

private theorem win_83_z8n3v :
    ((rep 4 (jOf 4 (82996978 - 82004029)) <<< (82006982 - 82004029)) % 2 ^ (82996978 - 82004029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 82004029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 82004029 (d * d)) - 82004029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 82006982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (82996978 - 82004029)) <<< (82006982 - 82004029)) % 2 ^ (82996978 - 82004029 + 1)) := by
  decide +kernel

private theorem win_84_z8n3v :
    ((rep 4 (jOf 4 (83986978 - 82994029)) <<< (82996982 - 82994029)) % 2 ^ (83986978 - 82994029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 82994029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 82994029 (d * d)) - 82994029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 82996982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (83986978 - 82994029)) <<< (82996982 - 82994029)) % 2 ^ (83986978 - 82994029 + 1)) := by
  decide +kernel

private theorem win_85_z8n3v :
    ((rep 4 (jOf 4 (84976978 - 83984029)) <<< (83986982 - 83984029)) % 2 ^ (84976978 - 83984029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 83984029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 83984029 (d * d)) - 83984029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 83986982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (84976978 - 83984029)) <<< (83986982 - 83984029)) % 2 ^ (84976978 - 83984029 + 1)) := by
  decide +kernel

private theorem win_86_z8n3v :
    ((rep 4 (jOf 4 (85966978 - 84974029)) <<< (84976982 - 84974029)) % 2 ^ (85966978 - 84974029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 84974029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 84974029 (d * d)) - 84974029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 84976982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (85966978 - 84974029)) <<< (84976982 - 84974029)) % 2 ^ (85966978 - 84974029 + 1)) := by
  decide +kernel

private theorem win_87_z8n3v :
    ((rep 4 (jOf 4 (86956978 - 85964029)) <<< (85966982 - 85964029)) % 2 ^ (86956978 - 85964029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 85964029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 85964029 (d * d)) - 85964029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 85966982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (86956978 - 85964029)) <<< (85966982 - 85964029)) % 2 ^ (86956978 - 85964029 + 1)) := by
  decide +kernel

private theorem win_88_z8n3v :
    ((rep 4 (jOf 4 (87946978 - 86954029)) <<< (86956982 - 86954029)) % 2 ^ (87946978 - 86954029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 86954029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 86954029 (d * d)) - 86954029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 86956982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (87946978 - 86954029)) <<< (86956982 - 86954029)) % 2 ^ (87946978 - 86954029 + 1)) := by
  decide +kernel

private theorem win_89_z8n3v :
    ((rep 4 (jOf 4 (88936978 - 87944029)) <<< (87946982 - 87944029)) % 2 ^ (88936978 - 87944029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 87944029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 87944029 (d * d)) - 87944029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 87946982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (88936978 - 87944029)) <<< (87946982 - 87944029)) % 2 ^ (88936978 - 87944029 + 1)) := by
  decide +kernel

private theorem win_90_z8n3v :
    ((rep 4 (jOf 4 (89926978 - 88934029)) <<< (88936982 - 88934029)) % 2 ^ (89926978 - 88934029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 88934029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 88934029 (d * d)) - 88934029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 88936982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (89926978 - 88934029)) <<< (88936982 - 88934029)) % 2 ^ (89926978 - 88934029 + 1)) := by
  decide +kernel

private theorem win_91_z8n3v :
    ((rep 4 (jOf 4 (90916978 - 89924029)) <<< (89926982 - 89924029)) % 2 ^ (90916978 - 89924029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 89924029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 89924029 (d * d)) - 89924029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 89926982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (90916978 - 89924029)) <<< (89926982 - 89924029)) % 2 ^ (90916978 - 89924029 + 1)) := by
  decide +kernel

private theorem win_92_z8n3v :
    ((rep 4 (jOf 4 (91906978 - 90914029)) <<< (90916982 - 90914029)) % 2 ^ (91906978 - 90914029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 90914029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 90914029 (d * d)) - 90914029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 90916982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (91906978 - 90914029)) <<< (90916982 - 90914029)) % 2 ^ (91906978 - 90914029 + 1)) := by
  decide +kernel

private theorem win_93_z8n3v :
    ((rep 4 (jOf 4 (92896978 - 91904029)) <<< (91906982 - 91904029)) % 2 ^ (92896978 - 91904029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 91904029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 91904029 (d * d)) - 91904029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 91906982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (92896978 - 91904029)) <<< (91906982 - 91904029)) % 2 ^ (92896978 - 91904029 + 1)) := by
  decide +kernel

private theorem win_94_z8n3v :
    ((rep 4 (jOf 4 (93886978 - 92894029)) <<< (92896982 - 92894029)) % 2 ^ (93886978 - 92894029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 92894029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 92894029 (d * d)) - 92894029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 92896982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (93886978 - 92894029)) <<< (92896982 - 92894029)) % 2 ^ (93886978 - 92894029 + 1)) := by
  decide +kernel

private theorem win_95_z8n3v :
    ((rep 4 (jOf 4 (94876978 - 93884029)) <<< (93886982 - 93884029)) % 2 ^ (94876978 - 93884029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 93884029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 93884029 (d * d)) - 93884029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 93886982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (94876978 - 93884029)) <<< (93886982 - 93884029)) % 2 ^ (94876978 - 93884029 + 1)) := by
  decide +kernel

private theorem win_96_z8n3v :
    ((rep 4 (jOf 4 (95866978 - 94874029)) <<< (94876982 - 94874029)) % 2 ^ (95866978 - 94874029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 94874029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 94874029 (d * d)) - 94874029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 94876982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (95866978 - 94874029)) <<< (94876982 - 94874029)) % 2 ^ (95866978 - 94874029 + 1)) := by
  decide +kernel

private theorem win_97_z8n3v :
    ((rep 4 (jOf 4 (96856978 - 95864029)) <<< (95866982 - 95864029)) % 2 ^ (96856978 - 95864029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 95864029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 95864029 (d * d)) - 95864029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 95866982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (96856978 - 95864029)) <<< (95866982 - 95864029)) % 2 ^ (96856978 - 95864029 + 1)) := by
  decide +kernel

private theorem win_98_z8n3v :
    ((rep 4 (jOf 4 (97846978 - 96854029)) <<< (96856982 - 96854029)) % 2 ^ (97846978 - 96854029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 96854029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 96854029 (d * d)) - 96854029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 96856982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (97846978 - 96854029)) <<< (96856982 - 96854029)) % 2 ^ (97846978 - 96854029 + 1)) := by
  decide +kernel

private theorem win_99_z8n3v :
    ((rep 4 (jOf 4 (98836978 - 97844029)) <<< (97846982 - 97844029)) % 2 ^ (98836978 - 97844029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 97844029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 97844029 (d * d)) - 97844029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 97846982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (98836978 - 97844029)) <<< (97846982 - 97844029)) % 2 ^ (98836978 - 97844029 + 1)) := by
  decide +kernel

private theorem win_100_z8n3v :
    ((rep 4 (jOf 4 (99826978 - 98834029)) <<< (98836982 - 98834029)) % 2 ^ (99826978 - 98834029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 98834029 + 992950))).foldr
        (fun d acc => acc ||| (rep d (jOf d 992950) <<< (firstMul d (max 98834029 (d * d)) - 98834029))) 0) % 2 ^ 992950) ^^^ (2 ^ 992950 - 1))
        (P32c.filter (fun q => decide (q * q < 98836982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (99826978 - 98834029)) <<< (98836982 - 98834029)) % 2 ^ (99826978 - 98834029 + 1)) := by
  decide +kernel

private theorem win_101_z8n3v :
    ((rep 4 (jOf 4 (99999998 - 99824029)) <<< (99826982 - 99824029)) % 2 ^ (99999998 - 99824029 + 1)) &&&
      gm ((((P32c.filter (fun p => decide (p * p < 99824029 + 175970))).foldr
        (fun d acc => acc ||| (rep d (jOf d 175970) <<< (firstMul d (max 99824029 (d * d)) - 99824029))) 0) % 2 ^ 175970) ^^^ (2 ^ 175970 - 1))
        (P32c.filter (fun q => decide (q * q < 99826982) && decide (q ≤ 2953) && decide (q % 4 = 1))) =
    ((rep 4 (jOf 4 (99999998 - 99824029)) <<< (99826982 - 99824029)) % 2 ^ (99999998 - 99824029 + 1)) := by
  decide +kernel

private theorem p1_block_0_z8n3v :
    ∀ n, 1457286 ≤ n → n ≤ 1533394 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 1454333) (A := 1457286) (B := 1533394) (W := 79062)
    (Q := P32c.filter (fun q => decide (q * q < 1457286) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_0_z8n3v

private theorem p1_block_1_z8n3v :
    ∀ n, 1533398 ≤ n → n ≤ 1816978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 1530445) (A := 1533398) (B := 1816978) (W := 286534)
    (Q := P32c.filter (fun q => decide (q * q < 1533398) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_1_z8n3v

private theorem p1_block_2_z8n3v :
    ∀ n, 1816982 ≤ n → n ≤ 2806978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 1814029) (A := 1816982) (B := 2806978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 1816982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_2_z8n3v

private theorem p1_block_3_z8n3v :
    ∀ n, 2806982 ≤ n → n ≤ 3796978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 2804029) (A := 2806982) (B := 3796978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 2806982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_3_z8n3v

private theorem p1_block_4_z8n3v :
    ∀ n, 3796982 ≤ n → n ≤ 4786978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 3794029) (A := 3796982) (B := 4786978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 3796982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_4_z8n3v

private theorem p1_block_5_z8n3v :
    ∀ n, 4786982 ≤ n → n ≤ 5776978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 4784029) (A := 4786982) (B := 5776978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 4786982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_5_z8n3v

private theorem p1_block_6_z8n3v :
    ∀ n, 5776982 ≤ n → n ≤ 6766978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 5774029) (A := 5776982) (B := 6766978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 5776982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_6_z8n3v

private theorem p1_block_7_z8n3v :
    ∀ n, 6766982 ≤ n → n ≤ 7756978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 6764029) (A := 6766982) (B := 7756978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 6766982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_7_z8n3v

private theorem p1_block_8_z8n3v :
    ∀ n, 7756982 ≤ n → n ≤ 8746978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 7754029) (A := 7756982) (B := 8746978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 7756982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_8_z8n3v

private theorem p1_block_9_z8n3v :
    ∀ n, 8746982 ≤ n → n ≤ 9736978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 8744029) (A := 8746982) (B := 9736978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 8746982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_9_z8n3v

private theorem p1_block_10_z8n3v :
    ∀ n, 9736982 ≤ n → n ≤ 10726978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 9734029) (A := 9736982) (B := 10726978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 9736982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_10_z8n3v

private theorem p1_block_11_z8n3v :
    ∀ n, 10726982 ≤ n → n ≤ 11716978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 10724029) (A := 10726982) (B := 11716978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 10726982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_11_z8n3v

private theorem p1_block_12_z8n3v :
    ∀ n, 11716982 ≤ n → n ≤ 12706978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 11714029) (A := 11716982) (B := 12706978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 11716982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_12_z8n3v

private theorem p1_block_13_z8n3v :
    ∀ n, 12706982 ≤ n → n ≤ 13696978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 12704029) (A := 12706982) (B := 13696978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 12706982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_13_z8n3v

private theorem p1_block_14_z8n3v :
    ∀ n, 13696982 ≤ n → n ≤ 14686978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 13694029) (A := 13696982) (B := 14686978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 13696982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_14_z8n3v

private theorem p1_block_15_z8n3v :
    ∀ n, 14686982 ≤ n → n ≤ 15676978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 14684029) (A := 14686982) (B := 15676978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 14686982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_15_z8n3v

private theorem p1_block_16_z8n3v :
    ∀ n, 15676982 ≤ n → n ≤ 16666978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 15674029) (A := 15676982) (B := 16666978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 15676982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_16_z8n3v

private theorem p1_block_17_z8n3v :
    ∀ n, 16666982 ≤ n → n ≤ 17656978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 16664029) (A := 16666982) (B := 17656978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 16666982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_17_z8n3v

private theorem p1_block_18_z8n3v :
    ∀ n, 17656982 ≤ n → n ≤ 18646978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 17654029) (A := 17656982) (B := 18646978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 17656982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_18_z8n3v

private theorem p1_block_19_z8n3v :
    ∀ n, 18646982 ≤ n → n ≤ 19636978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 18644029) (A := 18646982) (B := 19636978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 18646982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_19_z8n3v

private theorem p1_block_20_z8n3v :
    ∀ n, 19636982 ≤ n → n ≤ 20626978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 19634029) (A := 19636982) (B := 20626978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 19636982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_20_z8n3v

private theorem p1_block_21_z8n3v :
    ∀ n, 20626982 ≤ n → n ≤ 21616978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 20624029) (A := 20626982) (B := 21616978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 20626982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_21_z8n3v

private theorem p1_block_22_z8n3v :
    ∀ n, 21616982 ≤ n → n ≤ 22606978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 21614029) (A := 21616982) (B := 22606978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 21616982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_22_z8n3v

private theorem p1_block_23_z8n3v :
    ∀ n, 22606982 ≤ n → n ≤ 23596978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 22604029) (A := 22606982) (B := 23596978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 22606982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_23_z8n3v

private theorem p1_block_24_z8n3v :
    ∀ n, 23596982 ≤ n → n ≤ 24586978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 23594029) (A := 23596982) (B := 24586978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 23596982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_24_z8n3v

private theorem p1_block_25_z8n3v :
    ∀ n, 24586982 ≤ n → n ≤ 25576978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 24584029) (A := 24586982) (B := 25576978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 24586982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_25_z8n3v

private theorem p1_block_26_z8n3v :
    ∀ n, 25576982 ≤ n → n ≤ 26566978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 25574029) (A := 25576982) (B := 26566978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 25576982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_26_z8n3v

private theorem p1_block_27_z8n3v :
    ∀ n, 26566982 ≤ n → n ≤ 27556978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 26564029) (A := 26566982) (B := 27556978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 26566982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_27_z8n3v

private theorem p1_block_28_z8n3v :
    ∀ n, 27556982 ≤ n → n ≤ 28546978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 27554029) (A := 27556982) (B := 28546978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 27556982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_28_z8n3v

private theorem p1_block_29_z8n3v :
    ∀ n, 28546982 ≤ n → n ≤ 29536978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 28544029) (A := 28546982) (B := 29536978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 28546982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_29_z8n3v

private theorem p1_block_30_z8n3v :
    ∀ n, 29536982 ≤ n → n ≤ 30526978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 29534029) (A := 29536982) (B := 30526978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 29536982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_30_z8n3v

private theorem p1_block_31_z8n3v :
    ∀ n, 30526982 ≤ n → n ≤ 31516978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 30524029) (A := 30526982) (B := 31516978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 30526982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_31_z8n3v

private theorem p1_block_32_z8n3v :
    ∀ n, 31516982 ≤ n → n ≤ 32506978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 31514029) (A := 31516982) (B := 32506978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 31516982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_32_z8n3v

private theorem p1_block_33_z8n3v :
    ∀ n, 32506982 ≤ n → n ≤ 33496978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 32504029) (A := 32506982) (B := 33496978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 32506982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_33_z8n3v

private theorem p1_block_34_z8n3v :
    ∀ n, 33496982 ≤ n → n ≤ 34486978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 33494029) (A := 33496982) (B := 34486978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 33496982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_34_z8n3v

private theorem p1_block_35_z8n3v :
    ∀ n, 34486982 ≤ n → n ≤ 35476978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 34484029) (A := 34486982) (B := 35476978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 34486982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_35_z8n3v

private theorem p1_block_36_z8n3v :
    ∀ n, 35476982 ≤ n → n ≤ 36466978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 35474029) (A := 35476982) (B := 36466978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 35476982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_36_z8n3v

private theorem p1_block_37_z8n3v :
    ∀ n, 36466982 ≤ n → n ≤ 37456978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 36464029) (A := 36466982) (B := 37456978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 36466982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_37_z8n3v

private theorem p1_block_38_z8n3v :
    ∀ n, 37456982 ≤ n → n ≤ 38446978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 37454029) (A := 37456982) (B := 38446978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 37456982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_38_z8n3v

private theorem p1_block_39_z8n3v :
    ∀ n, 38446982 ≤ n → n ≤ 39436978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 38444029) (A := 38446982) (B := 39436978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 38446982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_39_z8n3v

private theorem p1_block_40_z8n3v :
    ∀ n, 39436982 ≤ n → n ≤ 40426978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 39434029) (A := 39436982) (B := 40426978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 39436982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_40_z8n3v

private theorem p1_block_41_z8n3v :
    ∀ n, 40426982 ≤ n → n ≤ 41416978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 40424029) (A := 40426982) (B := 41416978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 40426982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_41_z8n3v

private theorem p1_block_42_z8n3v :
    ∀ n, 41416982 ≤ n → n ≤ 42406978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 41414029) (A := 41416982) (B := 42406978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 41416982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_42_z8n3v

private theorem p1_block_43_z8n3v :
    ∀ n, 42406982 ≤ n → n ≤ 43396978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 42404029) (A := 42406982) (B := 43396978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 42406982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_43_z8n3v

private theorem p1_block_44_z8n3v :
    ∀ n, 43396982 ≤ n → n ≤ 44386978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 43394029) (A := 43396982) (B := 44386978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 43396982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_44_z8n3v

private theorem p1_block_45_z8n3v :
    ∀ n, 44386982 ≤ n → n ≤ 45376978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 44384029) (A := 44386982) (B := 45376978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 44386982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_45_z8n3v

private theorem p1_block_46_z8n3v :
    ∀ n, 45376982 ≤ n → n ≤ 46366978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 45374029) (A := 45376982) (B := 46366978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 45376982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_46_z8n3v

private theorem p1_block_47_z8n3v :
    ∀ n, 46366982 ≤ n → n ≤ 47356978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 46364029) (A := 46366982) (B := 47356978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 46366982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_47_z8n3v

private theorem p1_block_48_z8n3v :
    ∀ n, 47356982 ≤ n → n ≤ 48346978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 47354029) (A := 47356982) (B := 48346978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 47356982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_48_z8n3v

private theorem p1_block_49_z8n3v :
    ∀ n, 48346982 ≤ n → n ≤ 49336978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 48344029) (A := 48346982) (B := 49336978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 48346982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_49_z8n3v

private theorem p1_block_50_z8n3v :
    ∀ n, 49336982 ≤ n → n ≤ 50326978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 49334029) (A := 49336982) (B := 50326978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 49336982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_50_z8n3v

private theorem p1_block_51_z8n3v :
    ∀ n, 50326982 ≤ n → n ≤ 51316978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 50324029) (A := 50326982) (B := 51316978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 50326982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_51_z8n3v

private theorem p1_block_52_z8n3v :
    ∀ n, 51316982 ≤ n → n ≤ 52306978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 51314029) (A := 51316982) (B := 52306978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 51316982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_52_z8n3v

private theorem p1_block_53_z8n3v :
    ∀ n, 52306982 ≤ n → n ≤ 53296978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 52304029) (A := 52306982) (B := 53296978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 52306982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_53_z8n3v

private theorem p1_block_54_z8n3v :
    ∀ n, 53296982 ≤ n → n ≤ 54286978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 53294029) (A := 53296982) (B := 54286978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 53296982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_54_z8n3v

private theorem p1_block_55_z8n3v :
    ∀ n, 54286982 ≤ n → n ≤ 55276978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 54284029) (A := 54286982) (B := 55276978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 54286982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_55_z8n3v

private theorem p1_block_56_z8n3v :
    ∀ n, 55276982 ≤ n → n ≤ 56266978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 55274029) (A := 55276982) (B := 56266978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 55276982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_56_z8n3v

private theorem p1_block_57_z8n3v :
    ∀ n, 56266982 ≤ n → n ≤ 57256978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 56264029) (A := 56266982) (B := 57256978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 56266982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_57_z8n3v

private theorem p1_block_58_z8n3v :
    ∀ n, 57256982 ≤ n → n ≤ 58246978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 57254029) (A := 57256982) (B := 58246978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 57256982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_58_z8n3v

private theorem p1_block_59_z8n3v :
    ∀ n, 58246982 ≤ n → n ≤ 59236978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 58244029) (A := 58246982) (B := 59236978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 58246982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_59_z8n3v

private theorem p1_block_60_z8n3v :
    ∀ n, 59236982 ≤ n → n ≤ 60226978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 59234029) (A := 59236982) (B := 60226978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 59236982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_60_z8n3v

private theorem p1_block_61_z8n3v :
    ∀ n, 60226982 ≤ n → n ≤ 61216978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 60224029) (A := 60226982) (B := 61216978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 60226982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_61_z8n3v

private theorem p1_block_62_z8n3v :
    ∀ n, 61216982 ≤ n → n ≤ 62206978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 61214029) (A := 61216982) (B := 62206978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 61216982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_62_z8n3v

private theorem p1_block_63_z8n3v :
    ∀ n, 62206982 ≤ n → n ≤ 63196978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 62204029) (A := 62206982) (B := 63196978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 62206982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_63_z8n3v

private theorem p1_block_64_z8n3v :
    ∀ n, 63196982 ≤ n → n ≤ 64186978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 63194029) (A := 63196982) (B := 64186978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 63196982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_64_z8n3v

private theorem p1_block_65_z8n3v :
    ∀ n, 64186982 ≤ n → n ≤ 65176978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 64184029) (A := 64186982) (B := 65176978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 64186982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_65_z8n3v

private theorem p1_block_66_z8n3v :
    ∀ n, 65176982 ≤ n → n ≤ 66166978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 65174029) (A := 65176982) (B := 66166978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 65176982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_66_z8n3v

private theorem p1_block_67_z8n3v :
    ∀ n, 66166982 ≤ n → n ≤ 67156978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 66164029) (A := 66166982) (B := 67156978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 66166982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_67_z8n3v

private theorem p1_block_68_z8n3v :
    ∀ n, 67156982 ≤ n → n ≤ 68146978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 67154029) (A := 67156982) (B := 68146978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 67156982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_68_z8n3v

private theorem p1_block_69_z8n3v :
    ∀ n, 68146982 ≤ n → n ≤ 69136978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 68144029) (A := 68146982) (B := 69136978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 68146982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_69_z8n3v

private theorem p1_block_70_z8n3v :
    ∀ n, 69136982 ≤ n → n ≤ 70126978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 69134029) (A := 69136982) (B := 70126978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 69136982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_70_z8n3v

private theorem p1_block_71_z8n3v :
    ∀ n, 70126982 ≤ n → n ≤ 71116978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 70124029) (A := 70126982) (B := 71116978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 70126982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_71_z8n3v

private theorem p1_block_72_z8n3v :
    ∀ n, 71116982 ≤ n → n ≤ 72106978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 71114029) (A := 71116982) (B := 72106978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 71116982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_72_z8n3v

private theorem p1_block_73_z8n3v :
    ∀ n, 72106982 ≤ n → n ≤ 73096978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 72104029) (A := 72106982) (B := 73096978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 72106982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_73_z8n3v

private theorem p1_block_74_z8n3v :
    ∀ n, 73096982 ≤ n → n ≤ 74086978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 73094029) (A := 73096982) (B := 74086978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 73096982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_74_z8n3v

private theorem p1_block_75_z8n3v :
    ∀ n, 74086982 ≤ n → n ≤ 75076978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 74084029) (A := 74086982) (B := 75076978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 74086982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_75_z8n3v

private theorem p1_block_76_z8n3v :
    ∀ n, 75076982 ≤ n → n ≤ 76066978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 75074029) (A := 75076982) (B := 76066978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 75076982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_76_z8n3v

private theorem p1_block_77_z8n3v :
    ∀ n, 76066982 ≤ n → n ≤ 77056978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 76064029) (A := 76066982) (B := 77056978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 76066982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_77_z8n3v

private theorem p1_block_78_z8n3v :
    ∀ n, 77056982 ≤ n → n ≤ 78046978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 77054029) (A := 77056982) (B := 78046978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 77056982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_78_z8n3v

private theorem p1_block_79_z8n3v :
    ∀ n, 78046982 ≤ n → n ≤ 79036978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 78044029) (A := 78046982) (B := 79036978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 78046982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_79_z8n3v

private theorem p1_block_80_z8n3v :
    ∀ n, 79036982 ≤ n → n ≤ 80026978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 79034029) (A := 79036982) (B := 80026978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 79036982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_80_z8n3v

private theorem p1_block_81_z8n3v :
    ∀ n, 80026982 ≤ n → n ≤ 81016978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 80024029) (A := 80026982) (B := 81016978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 80026982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_81_z8n3v

private theorem p1_block_82_z8n3v :
    ∀ n, 81016982 ≤ n → n ≤ 82006978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 81014029) (A := 81016982) (B := 82006978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 81016982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_82_z8n3v

private theorem p1_block_83_z8n3v :
    ∀ n, 82006982 ≤ n → n ≤ 82996978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 82004029) (A := 82006982) (B := 82996978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 82006982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_83_z8n3v

private theorem p1_block_84_z8n3v :
    ∀ n, 82996982 ≤ n → n ≤ 83986978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 82994029) (A := 82996982) (B := 83986978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 82996982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_84_z8n3v

private theorem p1_block_85_z8n3v :
    ∀ n, 83986982 ≤ n → n ≤ 84976978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 83984029) (A := 83986982) (B := 84976978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 83986982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_85_z8n3v

private theorem p1_block_86_z8n3v :
    ∀ n, 84976982 ≤ n → n ≤ 85966978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 84974029) (A := 84976982) (B := 85966978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 84976982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_86_z8n3v

private theorem p1_block_87_z8n3v :
    ∀ n, 85966982 ≤ n → n ≤ 86956978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 85964029) (A := 85966982) (B := 86956978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 85966982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_87_z8n3v

private theorem p1_block_88_z8n3v :
    ∀ n, 86956982 ≤ n → n ≤ 87946978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 86954029) (A := 86956982) (B := 87946978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 86956982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_88_z8n3v

private theorem p1_block_89_z8n3v :
    ∀ n, 87946982 ≤ n → n ≤ 88936978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 87944029) (A := 87946982) (B := 88936978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 87946982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_89_z8n3v

private theorem p1_block_90_z8n3v :
    ∀ n, 88936982 ≤ n → n ≤ 89926978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 88934029) (A := 88936982) (B := 89926978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 88936982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_90_z8n3v

private theorem p1_block_91_z8n3v :
    ∀ n, 89926982 ≤ n → n ≤ 90916978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 89924029) (A := 89926982) (B := 90916978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 89926982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_91_z8n3v

private theorem p1_block_92_z8n3v :
    ∀ n, 90916982 ≤ n → n ≤ 91906978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 90914029) (A := 90916982) (B := 91906978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 90916982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_92_z8n3v

private theorem p1_block_93_z8n3v :
    ∀ n, 91906982 ≤ n → n ≤ 92896978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 91904029) (A := 91906982) (B := 92896978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 91906982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_93_z8n3v

private theorem p1_block_94_z8n3v :
    ∀ n, 92896982 ≤ n → n ≤ 93886978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 92894029) (A := 92896982) (B := 93886978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 92896982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_94_z8n3v

private theorem p1_block_95_z8n3v :
    ∀ n, 93886982 ≤ n → n ≤ 94876978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 93884029) (A := 93886982) (B := 94876978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 93886982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_95_z8n3v

private theorem p1_block_96_z8n3v :
    ∀ n, 94876982 ≤ n → n ≤ 95866978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 94874029) (A := 94876982) (B := 95866978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 94876982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_96_z8n3v

private theorem p1_block_97_z8n3v :
    ∀ n, 95866982 ≤ n → n ≤ 96856978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 95864029) (A := 95866982) (B := 96856978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 95866982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_97_z8n3v

private theorem p1_block_98_z8n3v :
    ∀ n, 96856982 ≤ n → n ≤ 97846978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 96854029) (A := 96856982) (B := 97846978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 96856982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_98_z8n3v

private theorem p1_block_99_z8n3v :
    ∀ n, 97846982 ≤ n → n ≤ 98836978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 97844029) (A := 97846982) (B := 98836978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 97846982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_99_z8n3v

private theorem p1_block_100_z8n3v :
    ∀ n, 98836982 ≤ n → n ≤ 99826978 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 98834029) (A := 98836982) (B := 99826978) (W := 992950)
    (Q := P32c.filter (fun q => decide (q * q < 98836982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_100_z8n3v

private theorem p1_block_101_z8n3v :
    ∀ n, 99826982 ≤ n → n ≤ 99999998 → n % 4 = 2 →
      ∃ q, q ≤ n ∧ IsP1 q ∧ IsP1 (n - q) ∧ q * q < n := by
  refine p1_window_z8n3v (lo := 99824029) (A := 99826982) (B := 99999998) (W := 175970)
    (Q := P32c.filter (fun q => decide (q * q < 99826982) && decide (q ≤ 2953) && decide (q % 4 = 1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro q hq; exact (Q_mem_z8n3v hq).1
  · intro q hq; exact (Q_mem_z8n3v hq).2.1
  · intro q hq; exact (Q_mem_z8n3v hq).2.2
  · exact win_101_z8n3v

private theorem p1_all_z8n3v (N : ℕ) (hN : N % 4 = 2) (hlo : 1457284 ≤ N)
    (hhi : N < 10 ^ 8) :
    ∃ q, q ≤ N ∧ IsP1 q ∧ IsP1 (N - q) ∧ q * q < N := by
  have hlast : N ≤ 99999998 := by omega
  by_cases hb_0 : N ≤ 1533394
  · exact p1_block_0_z8n3v N (by omega) hb_0 hN
  · have hlow_1 : 1533398 ≤ N := by omega
    by_cases hb_1 : N ≤ 1816978
    · exact p1_block_1_z8n3v N (by omega) hb_1 hN
    · have hlow_2 : 1816982 ≤ N := by omega
      by_cases hb_2 : N ≤ 2806978
      · exact p1_block_2_z8n3v N (by omega) hb_2 hN
      · have hlow_3 : 2806982 ≤ N := by omega
        by_cases hb_3 : N ≤ 3796978
        · exact p1_block_3_z8n3v N (by omega) hb_3 hN
        · have hlow_4 : 3796982 ≤ N := by omega
          by_cases hb_4 : N ≤ 4786978
          · exact p1_block_4_z8n3v N (by omega) hb_4 hN
          · have hlow_5 : 4786982 ≤ N := by omega
            by_cases hb_5 : N ≤ 5776978
            · exact p1_block_5_z8n3v N (by omega) hb_5 hN
            · have hlow_6 : 5776982 ≤ N := by omega
              by_cases hb_6 : N ≤ 6766978
              · exact p1_block_6_z8n3v N (by omega) hb_6 hN
              · have hlow_7 : 6766982 ≤ N := by omega
                by_cases hb_7 : N ≤ 7756978
                · exact p1_block_7_z8n3v N (by omega) hb_7 hN
                · have hlow_8 : 7756982 ≤ N := by omega
                  by_cases hb_8 : N ≤ 8746978
                  · exact p1_block_8_z8n3v N (by omega) hb_8 hN
                  · have hlow_9 : 8746982 ≤ N := by omega
                    by_cases hb_9 : N ≤ 9736978
                    · exact p1_block_9_z8n3v N (by omega) hb_9 hN
                    · have hlow_10 : 9736982 ≤ N := by omega
                      by_cases hb_10 : N ≤ 10726978
                      · exact p1_block_10_z8n3v N (by omega) hb_10 hN
                      · have hlow_11 : 10726982 ≤ N := by omega
                        by_cases hb_11 : N ≤ 11716978
                        · exact p1_block_11_z8n3v N (by omega) hb_11 hN
                        · have hlow_12 : 11716982 ≤ N := by omega
                          by_cases hb_12 : N ≤ 12706978
                          · exact p1_block_12_z8n3v N (by omega) hb_12 hN
                          · have hlow_13 : 12706982 ≤ N := by omega
                            by_cases hb_13 : N ≤ 13696978
                            · exact p1_block_13_z8n3v N (by omega) hb_13 hN
                            · have hlow_14 : 13696982 ≤ N := by omega
                              by_cases hb_14 : N ≤ 14686978
                              · exact p1_block_14_z8n3v N (by omega) hb_14 hN
                              · have hlow_15 : 14686982 ≤ N := by omega
                                by_cases hb_15 : N ≤ 15676978
                                · exact p1_block_15_z8n3v N (by omega) hb_15 hN
                                · have hlow_16 : 15676982 ≤ N := by omega
                                  by_cases hb_16 : N ≤ 16666978
                                  · exact p1_block_16_z8n3v N (by omega) hb_16 hN
                                  · have hlow_17 : 16666982 ≤ N := by omega
                                    by_cases hb_17 : N ≤ 17656978
                                    · exact p1_block_17_z8n3v N (by omega) hb_17 hN
                                    · have hlow_18 : 17656982 ≤ N := by omega
                                      by_cases hb_18 : N ≤ 18646978
                                      · exact p1_block_18_z8n3v N (by omega) hb_18 hN
                                      · have hlow_19 : 18646982 ≤ N := by omega
                                        by_cases hb_19 : N ≤ 19636978
                                        · exact p1_block_19_z8n3v N (by omega) hb_19 hN
                                        · have hlow_20 : 19636982 ≤ N := by omega
                                          by_cases hb_20 : N ≤ 20626978
                                          · exact p1_block_20_z8n3v N (by omega) hb_20 hN
                                          · have hlow_21 : 20626982 ≤ N := by omega
                                            by_cases hb_21 : N ≤ 21616978
                                            · exact p1_block_21_z8n3v N (by omega) hb_21 hN
                                            · have hlow_22 : 21616982 ≤ N := by omega
                                              by_cases hb_22 : N ≤ 22606978
                                              · exact p1_block_22_z8n3v N (by omega) hb_22 hN
                                              · have hlow_23 : 22606982 ≤ N := by omega
                                                by_cases hb_23 : N ≤ 23596978
                                                · exact p1_block_23_z8n3v N (by omega) hb_23 hN
                                                · have hlow_24 : 23596982 ≤ N := by omega
                                                  by_cases hb_24 : N ≤ 24586978
                                                  · exact p1_block_24_z8n3v N (by omega) hb_24 hN
                                                  · have hlow_25 : 24586982 ≤ N := by omega
                                                    by_cases hb_25 : N ≤ 25576978
                                                    · exact p1_block_25_z8n3v N (by omega) hb_25 hN
                                                    · have hlow_26 : 25576982 ≤ N := by omega
                                                      by_cases hb_26 : N ≤ 26566978
                                                      · exact p1_block_26_z8n3v N (by omega) hb_26 hN
                                                      · have hlow_27 : 26566982 ≤ N := by omega
                                                        by_cases hb_27 : N ≤ 27556978
                                                        · exact p1_block_27_z8n3v N (by omega) hb_27 hN
                                                        · have hlow_28 : 27556982 ≤ N := by omega
                                                          by_cases hb_28 : N ≤ 28546978
                                                          · exact p1_block_28_z8n3v N (by omega) hb_28 hN
                                                          · have hlow_29 : 28546982 ≤ N := by omega
                                                            by_cases hb_29 : N ≤ 29536978
                                                            · exact p1_block_29_z8n3v N (by omega) hb_29 hN
                                                            · have hlow_30 : 29536982 ≤ N := by omega
                                                              by_cases hb_30 : N ≤ 30526978
                                                              · exact p1_block_30_z8n3v N (by omega) hb_30 hN
                                                              · have hlow_31 : 30526982 ≤ N := by omega
                                                                by_cases hb_31 : N ≤ 31516978
                                                                · exact p1_block_31_z8n3v N (by omega) hb_31 hN
                                                                · have hlow_32 : 31516982 ≤ N := by omega
                                                                  by_cases hb_32 : N ≤ 32506978
                                                                  · exact p1_block_32_z8n3v N (by omega) hb_32 hN
                                                                  · have hlow_33 : 32506982 ≤ N := by omega
                                                                    by_cases hb_33 : N ≤ 33496978
                                                                    · exact p1_block_33_z8n3v N (by omega) hb_33 hN
                                                                    · have hlow_34 : 33496982 ≤ N := by omega
                                                                      by_cases hb_34 : N ≤ 34486978
                                                                      · exact p1_block_34_z8n3v N (by omega) hb_34 hN
                                                                      · have hlow_35 : 34486982 ≤ N := by omega
                                                                        by_cases hb_35 : N ≤ 35476978
                                                                        · exact p1_block_35_z8n3v N (by omega) hb_35 hN
                                                                        · have hlow_36 : 35476982 ≤ N := by omega
                                                                          by_cases hb_36 : N ≤ 36466978
                                                                          · exact p1_block_36_z8n3v N (by omega) hb_36 hN
                                                                          · have hlow_37 : 36466982 ≤ N := by omega
                                                                            by_cases hb_37 : N ≤ 37456978
                                                                            · exact p1_block_37_z8n3v N (by omega) hb_37 hN
                                                                            · have hlow_38 : 37456982 ≤ N := by omega
                                                                              by_cases hb_38 : N ≤ 38446978
                                                                              · exact p1_block_38_z8n3v N (by omega) hb_38 hN
                                                                              · have hlow_39 : 38446982 ≤ N := by omega
                                                                                by_cases hb_39 : N ≤ 39436978
                                                                                · exact p1_block_39_z8n3v N (by omega) hb_39 hN
                                                                                · have hlow_40 : 39436982 ≤ N := by omega
                                                                                  by_cases hb_40 : N ≤ 40426978
                                                                                  · exact p1_block_40_z8n3v N (by omega) hb_40 hN
                                                                                  · have hlow_41 : 40426982 ≤ N := by omega
                                                                                    by_cases hb_41 : N ≤ 41416978
                                                                                    · exact p1_block_41_z8n3v N (by omega) hb_41 hN
                                                                                    · have hlow_42 : 41416982 ≤ N := by omega
                                                                                      by_cases hb_42 : N ≤ 42406978
                                                                                      · exact p1_block_42_z8n3v N (by omega) hb_42 hN
                                                                                      · have hlow_43 : 42406982 ≤ N := by omega
                                                                                        by_cases hb_43 : N ≤ 43396978
                                                                                        · exact p1_block_43_z8n3v N (by omega) hb_43 hN
                                                                                        · have hlow_44 : 43396982 ≤ N := by omega
                                                                                          by_cases hb_44 : N ≤ 44386978
                                                                                          · exact p1_block_44_z8n3v N (by omega) hb_44 hN
                                                                                          · have hlow_45 : 44386982 ≤ N := by omega
                                                                                            by_cases hb_45 : N ≤ 45376978
                                                                                            · exact p1_block_45_z8n3v N (by omega) hb_45 hN
                                                                                            · have hlow_46 : 45376982 ≤ N := by omega
                                                                                              by_cases hb_46 : N ≤ 46366978
                                                                                              · exact p1_block_46_z8n3v N (by omega) hb_46 hN
                                                                                              · have hlow_47 : 46366982 ≤ N := by omega
                                                                                                by_cases hb_47 : N ≤ 47356978
                                                                                                · exact p1_block_47_z8n3v N (by omega) hb_47 hN
                                                                                                · have hlow_48 : 47356982 ≤ N := by omega
                                                                                                  by_cases hb_48 : N ≤ 48346978
                                                                                                  · exact p1_block_48_z8n3v N (by omega) hb_48 hN
                                                                                                  · have hlow_49 : 48346982 ≤ N := by omega
                                                                                                    by_cases hb_49 : N ≤ 49336978
                                                                                                    · exact p1_block_49_z8n3v N (by omega) hb_49 hN
                                                                                                    · have hlow_50 : 49336982 ≤ N := by omega
                                                                                                      by_cases hb_50 : N ≤ 50326978
                                                                                                      · exact p1_block_50_z8n3v N (by omega) hb_50 hN
                                                                                                      · have hlow_51 : 50326982 ≤ N := by omega
                                                                                                        by_cases hb_51 : N ≤ 51316978
                                                                                                        · exact p1_block_51_z8n3v N (by omega) hb_51 hN
                                                                                                        · have hlow_52 : 51316982 ≤ N := by omega
                                                                                                          by_cases hb_52 : N ≤ 52306978
                                                                                                          · exact p1_block_52_z8n3v N (by omega) hb_52 hN
                                                                                                          · have hlow_53 : 52306982 ≤ N := by omega
                                                                                                            by_cases hb_53 : N ≤ 53296978
                                                                                                            · exact p1_block_53_z8n3v N (by omega) hb_53 hN
                                                                                                            · have hlow_54 : 53296982 ≤ N := by omega
                                                                                                              by_cases hb_54 : N ≤ 54286978
                                                                                                              · exact p1_block_54_z8n3v N (by omega) hb_54 hN
                                                                                                              · have hlow_55 : 54286982 ≤ N := by omega
                                                                                                                by_cases hb_55 : N ≤ 55276978
                                                                                                                · exact p1_block_55_z8n3v N (by omega) hb_55 hN
                                                                                                                · have hlow_56 : 55276982 ≤ N := by omega
                                                                                                                  by_cases hb_56 : N ≤ 56266978
                                                                                                                  · exact p1_block_56_z8n3v N (by omega) hb_56 hN
                                                                                                                  · have hlow_57 : 56266982 ≤ N := by omega
                                                                                                                    by_cases hb_57 : N ≤ 57256978
                                                                                                                    · exact p1_block_57_z8n3v N (by omega) hb_57 hN
                                                                                                                    · have hlow_58 : 57256982 ≤ N := by omega
                                                                                                                      by_cases hb_58 : N ≤ 58246978
                                                                                                                      · exact p1_block_58_z8n3v N (by omega) hb_58 hN
                                                                                                                      · have hlow_59 : 58246982 ≤ N := by omega
                                                                                                                        by_cases hb_59 : N ≤ 59236978
                                                                                                                        · exact p1_block_59_z8n3v N (by omega) hb_59 hN
                                                                                                                        · have hlow_60 : 59236982 ≤ N := by omega
                                                                                                                          by_cases hb_60 : N ≤ 60226978
                                                                                                                          · exact p1_block_60_z8n3v N (by omega) hb_60 hN
                                                                                                                          · have hlow_61 : 60226982 ≤ N := by omega
                                                                                                                            by_cases hb_61 : N ≤ 61216978
                                                                                                                            · exact p1_block_61_z8n3v N (by omega) hb_61 hN
                                                                                                                            · have hlow_62 : 61216982 ≤ N := by omega
                                                                                                                              by_cases hb_62 : N ≤ 62206978
                                                                                                                              · exact p1_block_62_z8n3v N (by omega) hb_62 hN
                                                                                                                              · have hlow_63 : 62206982 ≤ N := by omega
                                                                                                                                by_cases hb_63 : N ≤ 63196978
                                                                                                                                · exact p1_block_63_z8n3v N (by omega) hb_63 hN
                                                                                                                                · have hlow_64 : 63196982 ≤ N := by omega
                                                                                                                                  by_cases hb_64 : N ≤ 64186978
                                                                                                                                  · exact p1_block_64_z8n3v N (by omega) hb_64 hN
                                                                                                                                  · have hlow_65 : 64186982 ≤ N := by omega
                                                                                                                                    by_cases hb_65 : N ≤ 65176978
                                                                                                                                    · exact p1_block_65_z8n3v N (by omega) hb_65 hN
                                                                                                                                    · have hlow_66 : 65176982 ≤ N := by omega
                                                                                                                                      by_cases hb_66 : N ≤ 66166978
                                                                                                                                      · exact p1_block_66_z8n3v N (by omega) hb_66 hN
                                                                                                                                      · have hlow_67 : 66166982 ≤ N := by omega
                                                                                                                                        by_cases hb_67 : N ≤ 67156978
                                                                                                                                        · exact p1_block_67_z8n3v N (by omega) hb_67 hN
                                                                                                                                        · have hlow_68 : 67156982 ≤ N := by omega
                                                                                                                                          by_cases hb_68 : N ≤ 68146978
                                                                                                                                          · exact p1_block_68_z8n3v N (by omega) hb_68 hN
                                                                                                                                          · have hlow_69 : 68146982 ≤ N := by omega
                                                                                                                                            by_cases hb_69 : N ≤ 69136978
                                                                                                                                            · exact p1_block_69_z8n3v N (by omega) hb_69 hN
                                                                                                                                            · have hlow_70 : 69136982 ≤ N := by omega
                                                                                                                                              by_cases hb_70 : N ≤ 70126978
                                                                                                                                              · exact p1_block_70_z8n3v N (by omega) hb_70 hN
                                                                                                                                              · have hlow_71 : 70126982 ≤ N := by omega
                                                                                                                                                by_cases hb_71 : N ≤ 71116978
                                                                                                                                                · exact p1_block_71_z8n3v N (by omega) hb_71 hN
                                                                                                                                                · have hlow_72 : 71116982 ≤ N := by omega
                                                                                                                                                  by_cases hb_72 : N ≤ 72106978
                                                                                                                                                  · exact p1_block_72_z8n3v N (by omega) hb_72 hN
                                                                                                                                                  · have hlow_73 : 72106982 ≤ N := by omega
                                                                                                                                                    by_cases hb_73 : N ≤ 73096978
                                                                                                                                                    · exact p1_block_73_z8n3v N (by omega) hb_73 hN
                                                                                                                                                    · have hlow_74 : 73096982 ≤ N := by omega
                                                                                                                                                      by_cases hb_74 : N ≤ 74086978
                                                                                                                                                      · exact p1_block_74_z8n3v N (by omega) hb_74 hN
                                                                                                                                                      · have hlow_75 : 74086982 ≤ N := by omega
                                                                                                                                                        by_cases hb_75 : N ≤ 75076978
                                                                                                                                                        · exact p1_block_75_z8n3v N (by omega) hb_75 hN
                                                                                                                                                        · have hlow_76 : 75076982 ≤ N := by omega
                                                                                                                                                          by_cases hb_76 : N ≤ 76066978
                                                                                                                                                          · exact p1_block_76_z8n3v N (by omega) hb_76 hN
                                                                                                                                                          · have hlow_77 : 76066982 ≤ N := by omega
                                                                                                                                                            by_cases hb_77 : N ≤ 77056978
                                                                                                                                                            · exact p1_block_77_z8n3v N (by omega) hb_77 hN
                                                                                                                                                            · have hlow_78 : 77056982 ≤ N := by omega
                                                                                                                                                              by_cases hb_78 : N ≤ 78046978
                                                                                                                                                              · exact p1_block_78_z8n3v N (by omega) hb_78 hN
                                                                                                                                                              · have hlow_79 : 78046982 ≤ N := by omega
                                                                                                                                                                by_cases hb_79 : N ≤ 79036978
                                                                                                                                                                · exact p1_block_79_z8n3v N (by omega) hb_79 hN
                                                                                                                                                                · have hlow_80 : 79036982 ≤ N := by omega
                                                                                                                                                                  by_cases hb_80 : N ≤ 80026978
                                                                                                                                                                  · exact p1_block_80_z8n3v N (by omega) hb_80 hN
                                                                                                                                                                  · have hlow_81 : 80026982 ≤ N := by omega
                                                                                                                                                                    by_cases hb_81 : N ≤ 81016978
                                                                                                                                                                    · exact p1_block_81_z8n3v N (by omega) hb_81 hN
                                                                                                                                                                    · have hlow_82 : 81016982 ≤ N := by omega
                                                                                                                                                                      by_cases hb_82 : N ≤ 82006978
                                                                                                                                                                      · exact p1_block_82_z8n3v N (by omega) hb_82 hN
                                                                                                                                                                      · have hlow_83 : 82006982 ≤ N := by omega
                                                                                                                                                                        by_cases hb_83 : N ≤ 82996978
                                                                                                                                                                        · exact p1_block_83_z8n3v N (by omega) hb_83 hN
                                                                                                                                                                        · have hlow_84 : 82996982 ≤ N := by omega
                                                                                                                                                                          by_cases hb_84 : N ≤ 83986978
                                                                                                                                                                          · exact p1_block_84_z8n3v N (by omega) hb_84 hN
                                                                                                                                                                          · have hlow_85 : 83986982 ≤ N := by omega
                                                                                                                                                                            by_cases hb_85 : N ≤ 84976978
                                                                                                                                                                            · exact p1_block_85_z8n3v N (by omega) hb_85 hN
                                                                                                                                                                            · have hlow_86 : 84976982 ≤ N := by omega
                                                                                                                                                                              by_cases hb_86 : N ≤ 85966978
                                                                                                                                                                              · exact p1_block_86_z8n3v N (by omega) hb_86 hN
                                                                                                                                                                              · have hlow_87 : 85966982 ≤ N := by omega
                                                                                                                                                                                by_cases hb_87 : N ≤ 86956978
                                                                                                                                                                                · exact p1_block_87_z8n3v N (by omega) hb_87 hN
                                                                                                                                                                                · have hlow_88 : 86956982 ≤ N := by omega
                                                                                                                                                                                  by_cases hb_88 : N ≤ 87946978
                                                                                                                                                                                  · exact p1_block_88_z8n3v N (by omega) hb_88 hN
                                                                                                                                                                                  · have hlow_89 : 87946982 ≤ N := by omega
                                                                                                                                                                                    by_cases hb_89 : N ≤ 88936978
                                                                                                                                                                                    · exact p1_block_89_z8n3v N (by omega) hb_89 hN
                                                                                                                                                                                    · have hlow_90 : 88936982 ≤ N := by omega
                                                                                                                                                                                      by_cases hb_90 : N ≤ 89926978
                                                                                                                                                                                      · exact p1_block_90_z8n3v N (by omega) hb_90 hN
                                                                                                                                                                                      · have hlow_91 : 89926982 ≤ N := by omega
                                                                                                                                                                                        by_cases hb_91 : N ≤ 90916978
                                                                                                                                                                                        · exact p1_block_91_z8n3v N (by omega) hb_91 hN
                                                                                                                                                                                        · have hlow_92 : 90916982 ≤ N := by omega
                                                                                                                                                                                          by_cases hb_92 : N ≤ 91906978
                                                                                                                                                                                          · exact p1_block_92_z8n3v N (by omega) hb_92 hN
                                                                                                                                                                                          · have hlow_93 : 91906982 ≤ N := by omega
                                                                                                                                                                                            by_cases hb_93 : N ≤ 92896978
                                                                                                                                                                                            · exact p1_block_93_z8n3v N (by omega) hb_93 hN
                                                                                                                                                                                            · have hlow_94 : 92896982 ≤ N := by omega
                                                                                                                                                                                              by_cases hb_94 : N ≤ 93886978
                                                                                                                                                                                              · exact p1_block_94_z8n3v N (by omega) hb_94 hN
                                                                                                                                                                                              · have hlow_95 : 93886982 ≤ N := by omega
                                                                                                                                                                                                by_cases hb_95 : N ≤ 94876978
                                                                                                                                                                                                · exact p1_block_95_z8n3v N (by omega) hb_95 hN
                                                                                                                                                                                                · have hlow_96 : 94876982 ≤ N := by omega
                                                                                                                                                                                                  by_cases hb_96 : N ≤ 95866978
                                                                                                                                                                                                  · exact p1_block_96_z8n3v N (by omega) hb_96 hN
                                                                                                                                                                                                  · have hlow_97 : 95866982 ≤ N := by omega
                                                                                                                                                                                                    by_cases hb_97 : N ≤ 96856978
                                                                                                                                                                                                    · exact p1_block_97_z8n3v N (by omega) hb_97 hN
                                                                                                                                                                                                    · have hlow_98 : 96856982 ≤ N := by omega
                                                                                                                                                                                                      by_cases hb_98 : N ≤ 97846978
                                                                                                                                                                                                      · exact p1_block_98_z8n3v N (by omega) hb_98 hN
                                                                                                                                                                                                      · have hlow_99 : 97846982 ≤ N := by omega
                                                                                                                                                                                                        by_cases hb_99 : N ≤ 98836978
                                                                                                                                                                                                        · exact p1_block_99_z8n3v N (by omega) hb_99 hN
                                                                                                                                                                                                        · have hlow_100 : 98836982 ≤ N := by omega
                                                                                                                                                                                                          by_cases hb_100 : N ≤ 99826978
                                                                                                                                                                                                          · exact p1_block_100_z8n3v N (by omega) hb_100 hN
                                                                                                                                                                                                          · have hlow_101 : 99826982 ≤ N := by omega
                                                                                                                                                                                                            exact p1_block_101_z8n3v N hlow_101 hlast hN

/-- LEAF. Decomposition step, lower half: every N with N % 4 = 2 and 1457284 ≤ N ≤ 5 * 10 ^ 7
admits at least one q with q ≤ N, q in IsP1 and N - q in IsP1. Drops the leastness clause and
the square-root comparison of the full statement. -/
theorem leaf_noteP1_decomp_low (N : ℕ) (hN : N % 4 = 2) (hlo : 1457284 ≤ N)
    (hhi : N ≤ 5 * 10 ^ 7) : ∃ q, q ≤ N ∧ IsP1 q ∧ IsP1 (N - q) := by
  obtain ⟨q, hqN, hq1, hq2, -⟩ := p1_all_z8n3v N hN hlo (by omega)
  exact ⟨q, hqN, hq1, hq2⟩

/-- LEAF. Decomposition step, upper half: every N with N % 4 = 2 and 5 * 10 ^ 7 ≤ N < 10 ^ 8
admits at least one q with q ≤ N, q in IsP1 and N - q in IsP1. Drops the leastness clause and
the square-root comparison of the full statement. -/
theorem leaf_noteP1_decomp_high (N : ℕ) (hN : N % 4 = 2) (hlo : 5 * 10 ^ 7 ≤ N)
    (hhi : N < 10 ^ 8) : ∃ q, q ≤ N ∧ IsP1 q ∧ IsP1 (N - q) := by
  obtain ⟨q, hqN, hq1, hq2, -⟩ := p1_all_z8n3v N hN (by omega) hhi
  exact ⟨q, hqN, hq1, hq2⟩

/-- LEAF. Square-root comparison, lower half: for every N with N % 4 = 2 and
1457284 ≤ N ≤ 5 * 10 ^ 7 and every least pair member q for N, the inequality q * q < N holds.
Assumes the least pair instead of constructing it and drops the existence content. -/
theorem leaf_noteP1_sqrt_bound_low (N : ℕ) (hN : N % 4 = 2) (hlo : 1457284 ≤ N)
    (hhi : N ≤ 5 * 10 ^ 7) (q : ℕ) (hq : IsLeastP1Pair N q) : q * q < N := by
  obtain ⟨q', hq'N, hq'1, hq'2, hq'sq⟩ := p1_all_z8n3v N hN hlo (by omega)
  have hle : q ≤ q' := by
    by_contra hlt
    exact hq.2.2.2 q' (Nat.lt_of_not_le hlt) hq'1 hq'2
  calc q * q ≤ q' * q' := Nat.mul_le_mul hle hle
    _ < N := hq'sq

/-- LEAF. Square-root comparison, upper half: for every N with N % 4 = 2 and
5 * 10 ^ 7 ≤ N < 10 ^ 8 and every least pair member q for N, the inequality q * q < N holds.
Assumes the least pair instead of constructing it and drops the existence content. -/
theorem leaf_noteP1_sqrt_bound_high (N : ℕ) (hN : N % 4 = 2) (hlo : 5 * 10 ^ 7 ≤ N)
    (hhi : N < 10 ^ 8) (q : ℕ) (hq : IsLeastP1Pair N q) : q * q < N := by
  obtain ⟨q', hq'N, hq'1, hq'2, hq'sq⟩ := p1_all_z8n3v N hN (by omega) hhi
  have hle : q ≤ q' := by
    by_contra hlt
    exact hq.2.2.2 q' (Nat.lt_of_not_le hlt) hq'1 hq'2
  calc q * q ≤ q' * q' := Nat.mul_le_mul hle hle
    _ < N := hq'sq

/-- From any IsP1 decomposition of N, the least member of the decomposition exists and
satisfies the leastness clause; the square-root comparison is then supplied separately. -/
private lemma exists_least_p1_pair (N : ℕ)
    (hex : ∃ q, q ≤ N ∧ IsP1 q ∧ IsP1 (N - q)) : ∃ q, IsLeastP1Pair N q := by
  classical
  refine ⟨Nat.find hex, ?_, ?_, ?_, ?_⟩
  · exact (Nat.find_spec hex).1
  · exact (Nat.find_spec hex).2.1
  · exact (Nat.find_spec hex).2.2
  · intro r hr hP1r hP1Nr
    have hle : r ≤ N := by
      have hs := (Nat.find_spec hex).1
      omega
    have hrP : r ≤ N ∧ IsP1 r ∧ IsP1 (N - r) := ⟨hle, hP1r, hP1Nr⟩
    have hmin := Nat.find_min' hex hrP
    omega

/-- The split statement, assembled from the four half-range leaves. The decomposition step
is case split on the half holding N; the least pair member is built from the decomposition;
the square-root comparison is case split the same way. -/
theorem noteP1_cited_split : NoteClaimP1 := by
  intro N hN hlo hhi
  have hex : ∃ q, q ≤ N ∧ IsP1 q ∧ IsP1 (N - q) := by
    by_cases hle : N ≤ 5 * 10 ^ 7
    · exact leaf_noteP1_decomp_low N hN hlo hle
    · exact leaf_noteP1_decomp_high N hN (by omega) hhi
  obtain ⟨q, hleast⟩ := exists_least_p1_pair N hex
  refine ⟨q, hleast, ?_⟩
  by_cases hle : N ≤ 5 * 10 ^ 7
  · exact leaf_noteP1_sqrt_bound_low N hN hlo hle q hleast
  · exact leaf_noteP1_sqrt_bound_high N hN (by omega) hhi q hleast

end LeanLab.SteinStein1965

#print axioms LeanLab.SteinStein1965.noteP1_cited_split

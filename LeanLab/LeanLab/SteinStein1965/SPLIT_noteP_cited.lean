/-
Split of the least-prime square claim in Statements.lean.
The range from 63276 through 10 ^ 8 is cut in half at 5 * 10 ^ 7 for both the
decomposition step and the square-root comparison. Each half is strictly weaker
than the whole claim, and the assembly is a case split on the half holding N.
The least prime member is built here from the existence leaf; the square-root
comparison is the remaining arithmetic content.
-/
import LeanLab.SteinStein1965.Statements
import LeanLab.Verifications.Top50.BitUpTo1e8

namespace LeanLab.SteinStein1965

/-! Private helpers for the finite range leaves. All names carry the chat tag `_k7q2`. -/

private lemma take_le_all_k7q2 (k B : ℕ)
    (h : (LeanLab.Verifications.Top50.P10k.take k).all (fun q => decide (q ≤ B)) = true) :
    ∀ q ∈ LeanLab.Verifications.Top50.P10k.take k, q ≤ B := by
  intro q hq
  simpa using List.all_eq_true.mp h q hq

private lemma take_le_99_k7q2 : ∀ q ∈ LeanLab.Verifications.Top50.P10k.take 99, q ≤ 1093 := by
  have h : (LeanLab.Verifications.Top50.P10k.take 99).all (fun q => decide (q ≤ 1093)) = true := by decide +kernel
  exact take_le_all_k7q2 99 1093 h

private lemma take_le_183_k7q2 : ∀ q ∈ LeanLab.Verifications.Top50.P10k.take 183, q ≤ 1093 := by
  have h : (LeanLab.Verifications.Top50.P10k.take 183).all (fun q => decide (q ≤ 1093)) = true := by decide +kernel
  exact take_le_all_k7q2 183 1093 h

private lemma take_le_54_k7q2 : ∀ q ∈ LeanLab.Verifications.Top50.P10k.take 54, q ≤ 251 := by
  have h : (LeanLab.Verifications.Top50.P10k.take 54).all (fun q => decide (q ≤ 251)) = true := by decide +kernel
  exact take_le_all_k7q2 54 251 h

private lemma take_le_61_k7q2 : ∀ q ∈ LeanLab.Verifications.Top50.P10k.take 61, q ≤ 283 := by
  have h : (LeanLab.Verifications.Top50.P10k.take 61).all (fun q => decide (q ≤ 283)) = true := by decide +kernel
  exact take_le_all_k7q2 61 283 h

private lemma take_le_62_k7q2 : ∀ q ∈ LeanLab.Verifications.Top50.P10k.take 62, q ≤ 293 := by
  have h : (LeanLab.Verifications.Top50.P10k.take 62).all (fun q => decide (q ≤ 293)) = true := by decide +kernel
  exact take_le_all_k7q2 62 293 h

private lemma take_le_65_k7q2 : ∀ q ∈ LeanLab.Verifications.Top50.P10k.take 65, q ≤ 313 := by
  have h : (LeanLab.Verifications.Top50.P10k.take 65).all (fun q => decide (q ≤ 313)) = true := by decide +kernel
  exact take_le_all_k7q2 65 313 h

private lemma take_le_67_k7q2 : ∀ q ∈ LeanLab.Verifications.Top50.P10k.take 67, q ≤ 331 := by
  have h : (LeanLab.Verifications.Top50.P10k.take 67).all (fun q => decide (q ≤ 331)) = true := by decide +kernel
  exact take_le_all_k7q2 67 331 h

private lemma take_le_72_k7q2 : ∀ q ∈ LeanLab.Verifications.Top50.P10k.take 72, q ≤ 359 := by
  have h : (LeanLab.Verifications.Top50.P10k.take 72).all (fun q => decide (q ≤ 359)) = true := by decide +kernel
  exact take_le_all_k7q2 72 359 h

private lemma take_le_76_k7q2 : ∀ q ∈ LeanLab.Verifications.Top50.P10k.take 76, q ≤ 383 := by
  have h : (LeanLab.Verifications.Top50.P10k.take 76).all (fun q => decide (q ≤ 383)) = true := by decide +kernel
  exact take_le_all_k7q2 76 383 h

private lemma take_le_77_k7q2 : ∀ q ∈ LeanLab.Verifications.Top50.P10k.take 77, q ≤ 389 := by
  have h : (LeanLab.Verifications.Top50.P10k.take 77).all (fun q => decide (q ≤ 389)) = true := by decide +kernel
  exact take_le_all_k7q2 77 389 h

private lemma take_le_99b_k7q2 : ∀ q ∈ LeanLab.Verifications.Top50.P10k.take 99, q ≤ 523 := by
  have h : (LeanLab.Verifications.Top50.P10k.take 99).all (fun q => decide (q ≤ 523)) = true := by decide +kernel
  exact take_le_all_k7q2 99 523 h

private lemma take_le_110_k7q2 : ∀ q ∈ LeanLab.Verifications.Top50.P10k.take 110, q ≤ 601 := by
  have h : (LeanLab.Verifications.Top50.P10k.take 110).all (fun q => decide (q ≤ 601)) = true := by decide +kernel
  exact take_le_all_k7q2 110 601 h

private lemma witness_of_em_k7q2 (A E B k L : ℕ) (hLE : L ≤ 10 ^ 8)
    (hQB : ∀ q ∈ LeanLab.Verifications.Top50.P10k.take k, q ≤ B)
    (hcheck : LeanLab.Verifications.Top50.Bits.em A E &&& LeanLab.Verifications.Top50.Bits.gm (LeanLab.Verifications.Top50.Bits.pm L) (LeanLab.Verifications.Top50.P10k.take k) = LeanLab.Verifications.Top50.Bits.em A E) :
    ∀ n, A ≤ n → n ≤ E → 2 ∣ n - A →
      ∃ q, q.Prime ∧ q ≤ B ∧ (n - q).Prime := by
  intro n hA hE he
  have h1 := LeanLab.Verifications.Top50.Bits.testBit_em hA hE he
  rw [← hcheck, Nat.testBit_and, Bool.and_eq_true] at h1
  obtain ⟨q, hq, hqn, hp⟩ := LeanLab.Verifications.Top50.Bits.of_gm _ (LeanLab.Verifications.Top50.P10k.take k) n h1.2
  have hqprim : q.Prime := LeanLab.Verifications.Top50.Bits.take_prime k q hq
  have hpq : (n - q).Prime := LeanLab.Verifications.Top50.Bits.prime_of_pm hLE hp
  exact ⟨q, hqprim, hQB q hq, hpq⟩

private lemma chk_1_k7q2 :
    LeanLab.Verifications.Top50.Bits.em 63276 80088 &&& LeanLab.Verifications.Top50.Bits.gm (LeanLab.Verifications.Top50.Bits.pm 80089) (LeanLab.Verifications.Top50.P10k.take 54) = LeanLab.Verifications.Top50.Bits.em 63276 80088 := by
  decide +kernel

private lemma chk_2_k7q2 :
    LeanLab.Verifications.Top50.Bits.em 80090 85848 &&& LeanLab.Verifications.Top50.Bits.gm (LeanLab.Verifications.Top50.Bits.pm 85849) (LeanLab.Verifications.Top50.P10k.take 61) = LeanLab.Verifications.Top50.Bits.em 80090 85848 := by
  decide +kernel

private lemma chk_3_k7q2 :
    LeanLab.Verifications.Top50.Bits.em 85850 113670 &&& LeanLab.Verifications.Top50.Bits.gm (LeanLab.Verifications.Top50.Bits.pm 113671) (LeanLab.Verifications.Top50.P10k.take 62) = LeanLab.Verifications.Top50.Bits.em 85850 113670 := by
  decide +kernel

private lemma chk_4_k7q2 :
    LeanLab.Verifications.Top50.Bits.em 113672 128166 &&& LeanLab.Verifications.Top50.Bits.gm (LeanLab.Verifications.Top50.Bits.pm 128167) (LeanLab.Verifications.Top50.P10k.take 65) = LeanLab.Verifications.Top50.Bits.em 113672 128166 := by
  decide +kernel

private lemma chk_5_k7q2 :
    LeanLab.Verifications.Top50.Bits.em 128168 194426 &&& LeanLab.Verifications.Top50.Bits.gm (LeanLab.Verifications.Top50.Bits.pm 194427) (LeanLab.Verifications.Top50.P10k.take 67) = LeanLab.Verifications.Top50.Bits.em 128168 194426 := by
  decide +kernel

private lemma chk_6_k7q2 :
    LeanLab.Verifications.Top50.Bits.em 194428 194468 &&& LeanLab.Verifications.Top50.Bits.gm (LeanLab.Verifications.Top50.Bits.pm 194469) (LeanLab.Verifications.Top50.P10k.take 72) = LeanLab.Verifications.Top50.Bits.em 194428 194468 := by
  decide +kernel

private lemma chk_7_k7q2 :
    LeanLab.Verifications.Top50.Bits.em 194470 413570 &&& LeanLab.Verifications.Top50.Bits.gm (LeanLab.Verifications.Top50.Bits.pm 413571) (LeanLab.Verifications.Top50.P10k.take 76) = LeanLab.Verifications.Top50.Bits.em 194470 413570 := by
  decide +kernel

private lemma chk_8_k7q2 :
    LeanLab.Verifications.Top50.Bits.em 413572 503220 &&& LeanLab.Verifications.Top50.Bits.gm (LeanLab.Verifications.Top50.Bits.pm 503221) (LeanLab.Verifications.Top50.P10k.take 77) = LeanLab.Verifications.Top50.Bits.em 413572 503220 := by
  decide +kernel

private lemma chk_9_k7q2 :
    LeanLab.Verifications.Top50.Bits.em 503222 1077420 &&& LeanLab.Verifications.Top50.Bits.gm (LeanLab.Verifications.Top50.Bits.pm 1077421) (LeanLab.Verifications.Top50.P10k.take 99) = LeanLab.Verifications.Top50.Bits.em 503222 1077420 := by
  decide +kernel

private lemma chk_10_k7q2 :
    LeanLab.Verifications.Top50.Bits.em 1077422 1194648 &&& LeanLab.Verifications.Top50.Bits.gm (LeanLab.Verifications.Top50.Bits.pm 1194649) (LeanLab.Verifications.Top50.P10k.take 110) = LeanLab.Verifications.Top50.Bits.em 1077422 1194648 := by
  decide +kernel

private lemma small_base_k7q2 :
    ∀ n, 4 ≤ n → n ≤ 1000000 → n % 2 = 0 →
      ∃ q, q.Prime ∧ q ≤ 1093 ∧ (n - q).Prime := by
  intro n h4 hnB hn
  obtain ⟨t, ht⟩ := Nat.even_iff.mpr hn
  have he : 2 ∣ n - 4 := ⟨t - 2, by omega⟩
  have h := witness_of_em_k7q2 4 1000000 1093 99 1000001 (by norm_num) take_le_99_k7q2 LeanLab.Verifications.Top50.Bits.check_1e6
  exact h n h4 hnB he

private lemma small_step_k7q2 {N lo W a A B : ℕ} {Q : List ℕ}
    (hN : ∀ n, 4 ≤ n → n ≤ a → n % 2 = 0 →
      ∃ q, q.Prime ∧ q ≤ N ∧ (n - q).Prime)
    (hae : 2 ∣ a) (hA : a + 2 = A) (h2 : 2 ≤ lo) (hW : lo + W ≤ 10 ^ 8)
    (hlo : lo ≤ A) (hQ : ∀ q ∈ Q, q.Prime) (hQN : ∀ q ∈ Q, q ≤ N)
    (h : LeanLab.Verifications.Top50.Bits.wem lo A B &&& LeanLab.Verifications.Top50.Bits.gm (LeanLab.Verifications.Top50.Bits.wpm lo W) Q = LeanLab.Verifications.Top50.Bits.wem lo A B) :
    ∀ n, 4 ≤ n → n ≤ B → n % 2 = 0 →
      ∃ q, q.Prime ∧ q ≤ N ∧ (n - q).Prime := by
  subst hA
  intro n h4 hnB hn
  by_cases hna : n ≤ a
  · exact hN n h4 hna hn
  · have hn2 : a + 2 ≤ n := by
      obtain ⟨t, ht⟩ := Nat.even_iff.mpr hn
      obtain ⟨s, hs⟩ := hae
      omega
    have he : 2 ∣ n - (a + 2) := by
      obtain ⟨t, ht⟩ := Nat.even_iff.mpr hn
      obtain ⟨s, hs⟩ := hae
      exact ⟨t - s - 1, by omega⟩
    have h1 := LeanLab.Verifications.Top50.Bits.testBit_wem hlo hn2 hnB he
    rw [← h, Nat.testBit_and, Bool.and_eq_true] at h1
    obtain ⟨q, hq, hqn, hp⟩ := LeanLab.Verifications.Top50.Bits.of_gm _ Q (n - lo) h1.2
    have hqprim : q.Prime := hQ q hq
    have hpq : (lo + ((n - lo) - q)).Prime := LeanLab.Verifications.Top50.Bits.prime_of_wpm h2 hW hp
    have hsub : n - q = lo + ((n - lo) - q) := by omega
    exact ⟨q, hqprim, hQN q hq, by rw [hsub]; exact hpq⟩

private lemma small_uniform_k7q2 :
    ∀ n, 4 ≤ n → n ≤ 10 ^ 8 → n % 2 = 0 →
      ∃ q, q.Prime ∧ q ≤ 1093 ∧ (n - q).Prime := by
  have h0 := small_base_k7q2
  have h1 := small_step_k7q2 (N := 1093) (a := 1000000) (A := 1000002) (lo := 998902) (W := 1981098) (B := 2980000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_1)
  have h2 := small_step_k7q2 (N := 1093) (a := 2980000) (A := 2980002) (lo := 2978902) (W := 1981098) (B := 4960000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_2)
  have h3 := small_step_k7q2 (N := 1093) (a := 4960000) (A := 4960002) (lo := 4958902) (W := 1981098) (B := 6940000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_3)
  have h4 := small_step_k7q2 (N := 1093) (a := 6940000) (A := 6940002) (lo := 6938902) (W := 1981098) (B := 8920000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_4)
  have h5 := small_step_k7q2 (N := 1093) (a := 8920000) (A := 8920002) (lo := 8918902) (W := 1981098) (B := 10900000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_5)
  have h6 := small_step_k7q2 (N := 1093) (a := 10900000) (A := 10900002) (lo := 10898902) (W := 1981098) (B := 12880000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_6)
  have h7 := small_step_k7q2 (N := 1093) (a := 12880000) (A := 12880002) (lo := 12878902) (W := 1981098) (B := 14860000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_7)
  have h8 := small_step_k7q2 (N := 1093) (a := 14860000) (A := 14860002) (lo := 14858902) (W := 1981098) (B := 16840000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h7
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_8)
  have h9 := small_step_k7q2 (N := 1093) (a := 16840000) (A := 16840002) (lo := 16838902) (W := 1981098) (B := 18820000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h8
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_9)
  have h10 := small_step_k7q2 (N := 1093) (a := 18820000) (A := 18820002) (lo := 18818902) (W := 1981098) (B := 20800000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h9
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_10)
  have h11 := small_step_k7q2 (N := 1093) (a := 20800000) (A := 20800002) (lo := 20798902) (W := 1981098) (B := 22780000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h10
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_11)
  have h12 := small_step_k7q2 (N := 1093) (a := 22780000) (A := 22780002) (lo := 22778902) (W := 1981098) (B := 24760000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h11
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_12)
  have h13 := small_step_k7q2 (N := 1093) (a := 24760000) (A := 24760002) (lo := 24758902) (W := 1981098) (B := 26740000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h12
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_13)
  have h14 := small_step_k7q2 (N := 1093) (a := 26740000) (A := 26740002) (lo := 26738902) (W := 1981098) (B := 28720000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h13
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_14)
  have h15 := small_step_k7q2 (N := 1093) (a := 28720000) (A := 28720002) (lo := 28718902) (W := 1981098) (B := 30700000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h14
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_15)
  have h16 := small_step_k7q2 (N := 1093) (a := 30700000) (A := 30700002) (lo := 30698902) (W := 1981098) (B := 32680000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h15
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_16)
  have h17 := small_step_k7q2 (N := 1093) (a := 32680000) (A := 32680002) (lo := 32678902) (W := 1981098) (B := 34660000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h16
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_17)
  have h18 := small_step_k7q2 (N := 1093) (a := 34660000) (A := 34660002) (lo := 34658902) (W := 1981098) (B := 36640000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h17
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_18)
  have h19 := small_step_k7q2 (N := 1093) (a := 36640000) (A := 36640002) (lo := 36638902) (W := 1981098) (B := 38620000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h18
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_19)
  have h20 := small_step_k7q2 (N := 1093) (a := 38620000) (A := 38620002) (lo := 38618902) (W := 1981098) (B := 40600000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h19
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_20)
  have h21 := small_step_k7q2 (N := 1093) (a := 40600000) (A := 40600002) (lo := 40598902) (W := 1981098) (B := 42580000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h20
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_21)
  have h22 := small_step_k7q2 (N := 1093) (a := 42580000) (A := 42580002) (lo := 42578902) (W := 1981098) (B := 44560000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h21
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_22)
  have h23 := small_step_k7q2 (N := 1093) (a := 44560000) (A := 44560002) (lo := 44558902) (W := 1981098) (B := 46540000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h22
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_23)
  have h24 := small_step_k7q2 (N := 1093) (a := 46540000) (A := 46540002) (lo := 46538902) (W := 1981098) (B := 48520000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h23
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_24)
  have h25 := small_step_k7q2 (N := 1093) (a := 48520000) (A := 48520002) (lo := 48518902) (W := 1981098) (B := 50500000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h24
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_25)
  have h26 := small_step_k7q2 (N := 1093) (a := 50500000) (A := 50500002) (lo := 50498902) (W := 1981098) (B := 52480000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h25
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_26)
  have h27 := small_step_k7q2 (N := 1093) (a := 52480000) (A := 52480002) (lo := 52478902) (W := 1981098) (B := 54460000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h26
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_27)
  have h28 := small_step_k7q2 (N := 1093) (a := 54460000) (A := 54460002) (lo := 54458902) (W := 1981098) (B := 56440000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h27
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_28)
  have h29 := small_step_k7q2 (N := 1093) (a := 56440000) (A := 56440002) (lo := 56438902) (W := 1981098) (B := 58420000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h28
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_29)
  have h30 := small_step_k7q2 (N := 1093) (a := 58420000) (A := 58420002) (lo := 58418902) (W := 1981098) (B := 60400000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h29
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_30)
  have h31 := small_step_k7q2 (N := 1093) (a := 60400000) (A := 60400002) (lo := 60398902) (W := 1981098) (B := 62380000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h30
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_31)
  have h32 := small_step_k7q2 (N := 1093) (a := 62380000) (A := 62380002) (lo := 62378902) (W := 1981098) (B := 64360000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h31
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_32)
  have h33 := small_step_k7q2 (N := 1093) (a := 64360000) (A := 64360002) (lo := 64358902) (W := 1981098) (B := 66340000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h32
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_33)
  have h34 := small_step_k7q2 (N := 1093) (a := 66340000) (A := 66340002) (lo := 66338902) (W := 1981098) (B := 68320000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h33
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_34)
  have h35 := small_step_k7q2 (N := 1093) (a := 68320000) (A := 68320002) (lo := 68318902) (W := 1981098) (B := 70300000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h34
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_35)
  have h36 := small_step_k7q2 (N := 1093) (a := 70300000) (A := 70300002) (lo := 70298902) (W := 1981098) (B := 72280000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h35
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_36)
  have h37 := small_step_k7q2 (N := 1093) (a := 72280000) (A := 72280002) (lo := 72278902) (W := 1981098) (B := 74260000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h36
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_37)
  have h38 := small_step_k7q2 (N := 1093) (a := 74260000) (A := 74260002) (lo := 74258902) (W := 1981098) (B := 76240000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h37
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_38)
  have h39 := small_step_k7q2 (N := 1093) (a := 76240000) (A := 76240002) (lo := 76238902) (W := 1981098) (B := 78220000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h38
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_39)
  have h40 := small_step_k7q2 (N := 1093) (a := 78220000) (A := 78220002) (lo := 78218902) (W := 1981098) (B := 80200000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h39
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_40)
  have h41 := small_step_k7q2 (N := 1093) (a := 80200000) (A := 80200002) (lo := 80198902) (W := 1981098) (B := 82180000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h40
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_41)
  have h42 := small_step_k7q2 (N := 1093) (a := 82180000) (A := 82180002) (lo := 82178902) (W := 1981098) (B := 84160000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h41
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_42)
  have h43 := small_step_k7q2 (N := 1093) (a := 84160000) (A := 84160002) (lo := 84158902) (W := 1981098) (B := 86140000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h42
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_43)
  have h44 := small_step_k7q2 (N := 1093) (a := 86140000) (A := 86140002) (lo := 86138902) (W := 1981098) (B := 88120000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h43
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_44)
  have h45 := small_step_k7q2 (N := 1093) (a := 88120000) (A := 88120002) (lo := 88118902) (W := 1981098) (B := 90100000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h44
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_45)
  have h46 := small_step_k7q2 (N := 1093) (a := 90100000) (A := 90100002) (lo := 90098902) (W := 1981098) (B := 92080000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h45
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_46)
  have h47 := small_step_k7q2 (N := 1093) (a := 92080000) (A := 92080002) (lo := 92078902) (W := 1981098) (B := 94060000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h46
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_47)
  have h48 := small_step_k7q2 (N := 1093) (a := 94060000) (A := 94060002) (lo := 94058902) (W := 1981098) (B := 96040000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h47
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_48)
  have h49 := small_step_k7q2 (N := 1093) (a := 96040000) (A := 96040002) (lo := 96038902) (W := 1981098) (B := 98020000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h48
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_49)
  have h50 := small_step_k7q2 (N := 1093) (a := 98020000) (A := 98020002) (lo := 98018902) (W := 1981098) (B := 100000000) (Q := LeanLab.Verifications.Top50.P10k.take 183) h49
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.Verifications.Top50.Bits.take_prime 183) take_le_183_k7q2 (LeanLab.Verifications.Top50.Bits.window_50)
  exact h50

private lemma witness_below_k7q2 (n : ℕ) (hlo : 63276 ≤ n) (hhi : n ≤ 1194648) (hn : n % 2 = 0) :
    ∃ r, 3 ≤ r ∧ r.Prime ∧ (n - r).Prime ∧ r * r < n := by
  have mk : ∀ (A E B k L : ℕ), L ≤ 10 ^ 8 → 2 ∣ A → B * B < A → A ≤ n → n ≤ E →
      (∀ q ∈ LeanLab.Verifications.Top50.P10k.take k, q ≤ B) →
      (LeanLab.Verifications.Top50.Bits.em A E &&& LeanLab.Verifications.Top50.Bits.gm (LeanLab.Verifications.Top50.Bits.pm L) (LeanLab.Verifications.Top50.P10k.take k) = LeanLab.Verifications.Top50.Bits.em A E) →
      ∃ r, 3 ≤ r ∧ r.Prime ∧ (n - r).Prime ∧ r * r < n := by
    intro A E B k L hLE hAe hBA hA hE hQB hcheck
    have he : 2 ∣ n - A := by
      obtain ⟨s, hs⟩ := Nat.even_iff.mpr hn
      obtain ⟨a, ha⟩ := hAe
      exact ⟨s - a, by omega⟩
    obtain ⟨q, hqprim, hqB, hqr⟩ := witness_of_em_k7q2 A E B k L hLE hQB hcheck n hA hE he
    have hq3 : 3 ≤ q := by
      by_contra hlt
      have hq2 : q = 2 := by have := hqprim.two_le; omega
      subst hq2
      have heven : (n - 2) % 2 = 0 := by omega
      rcases hqr.eq_two_or_odd with h2 | hodd
      · omega
      · omega
    refine ⟨q, hq3, hqprim, hqr, ?_⟩
    have hsq : q * q ≤ B * B := by nlinarith [hqB, Nat.zero_le q]
    nlinarith [hsq, hBA, hA]
  obtain ⟨t, ht⟩ := Nat.even_iff.mpr hn
  by_cases h1 : n ≤ 80088
  · exact mk 63276 80088 251 54 80089 (by norm_num) (by norm_num) (by norm_num) hlo h1 take_le_54_k7q2 chk_1_k7q2
  · by_cases h2 : n ≤ 85848
    · have h2a : 80090 ≤ n := by omega
      exact mk 80090 85848 283 61 85849 (by norm_num) (by norm_num) (by norm_num) h2a h2 take_le_61_k7q2 chk_2_k7q2
    · by_cases h3 : n ≤ 113670
      · have h3a : 85850 ≤ n := by omega
        exact mk 85850 113670 293 62 113671 (by norm_num) (by norm_num) (by norm_num) h3a h3 take_le_62_k7q2 chk_3_k7q2
      · by_cases h4 : n ≤ 128166
        · have h4a : 113672 ≤ n := by omega
          exact mk 113672 128166 313 65 128167 (by norm_num) (by norm_num) (by norm_num) h4a h4 take_le_65_k7q2 chk_4_k7q2
        · by_cases h5 : n ≤ 194426
          · have h5a : 128168 ≤ n := by omega
            exact mk 128168 194426 331 67 194427 (by norm_num) (by norm_num) (by norm_num) h5a h5 take_le_67_k7q2 chk_5_k7q2
          · by_cases h6 : n ≤ 194468
            · have h6a : 194428 ≤ n := by omega
              exact mk 194428 194468 359 72 194469 (by norm_num) (by norm_num) (by norm_num) h6a h6 take_le_72_k7q2 chk_6_k7q2
            · by_cases h7 : n ≤ 413570
              · have h7a : 194470 ≤ n := by omega
                exact mk 194470 413570 383 76 413571 (by norm_num) (by norm_num) (by norm_num) h7a h7 take_le_76_k7q2 chk_7_k7q2
              · by_cases h8 : n ≤ 503220
                · have h8a : 413572 ≤ n := by omega
                  exact mk 413572 503220 389 77 503221 (by norm_num) (by norm_num) (by norm_num) h8a h8 take_le_77_k7q2 chk_8_k7q2
                · by_cases h9 : n ≤ 1077420
                  · have h9a : 503222 ≤ n := by omega
                    exact mk 503222 1077420 523 99 1077421 (by norm_num) (by norm_num) (by norm_num) h9a h9 take_le_99b_k7q2 chk_9_k7q2
                  · have h10a : 1077422 ≤ n := by omega
                    exact mk 1077422 1194648 601 110 1194649 (by norm_num) (by norm_num) (by norm_num) h10a hhi take_le_110_k7q2 chk_10_k7q2

private lemma sqrt_witness_k7q2 :
    ∀ N, 63276 ≤ N → N ≤ 10 ^ 8 → N % 2 = 0 →
      ∃ r, 3 ≤ r ∧ r.Prime ∧ (N - r).Prime ∧ r * r < N := by
  intro N hlo hhi hN
  obtain ⟨t, ht⟩ := Nat.even_iff.mpr hN
  by_cases hcut : N ≤ 1194648
  · exact witness_below_k7q2 N hlo hcut hN
  · have hge : 1194650 ≤ N := by omega
    obtain ⟨r, hrp, hrle, hNr⟩ := small_uniform_k7q2 N (by omega) hhi hN
    have hr3 : 3 ≤ r := by
      by_contra hlt
      have hr2 : r = 2 := by have := hrp.two_le; omega
      subst hr2
      have heven : (N - 2) % 2 = 0 := by omega
      rcases hNr.eq_two_or_odd with h2 | hodd
      · omega
      · omega
    refine ⟨r, hr3, hrp, hNr, ?_⟩
    have hsq : r * r ≤ 1093 * 1093 := by nlinarith [hrle, Nat.zero_le r]
    have hconst : (1093 : ℕ) * 1093 = 1194649 := by norm_num
    rw [hconst] at hsq
    omega


/-- LEAF. Decomposition step, lower half: every even N with 63276 ≤ N ≤ 5 * 10 ^ 7
admits at least one q with 3 ≤ q, q prime and N - q prime. Drops the leastness
clause and the square-root comparison of the full statement. -/
theorem leaf_noteP_decomp_low (N : ℕ) (hN : N % 2 = 0) (hlo : 63276 ≤ N)
    (hhi : N ≤ 5 * 10 ^ 7) : ∃ q, 3 ≤ q ∧ q.Prime ∧ (N - q).Prime := by
  obtain ⟨t, ht⟩ := Nat.even_iff.mpr hN
  obtain ⟨q, hqprim, hqle, hqr⟩ := small_uniform_k7q2 N (by omega) (by omega) hN
  refine ⟨q, ?_, hqprim, hqr⟩
  by_contra hlt
  have hq2 : q = 2 := by have := hqprim.two_le; omega
  subst hq2
  have heven : (N - 2) % 2 = 0 := by omega
  rcases hqr.eq_two_or_odd with h2 | hodd
  · omega
  · omega

/-- LEAF. Decomposition step, upper half: every even N with 5 * 10 ^ 7 ≤ N ≤ 10 ^ 8
admits at least one q with 3 ≤ q, q prime and N - q prime. Drops the leastness
clause and the square-root comparison of the full statement. -/
theorem leaf_noteP_decomp_high (N : ℕ) (hN : N % 2 = 0) (hlo : 5 * 10 ^ 7 ≤ N)
    (hhi : N ≤ 10 ^ 8) : ∃ q, 3 ≤ q ∧ q.Prime ∧ (N - q).Prime := by
  obtain ⟨t, ht⟩ := Nat.even_iff.mpr hN
  obtain ⟨q, hqprim, hqle, hqr⟩ := small_uniform_k7q2 N (by omega) hhi hN
  refine ⟨q, ?_, hqprim, hqr⟩
  by_contra hlt
  have hq2 : q = 2 := by have := hqprim.two_le; omega
  subst hq2
  have heven : (N - 2) % 2 = 0 := by omega
  rcases hqr.eq_two_or_odd with h2 | hodd
  · omega
  · omega

/-- LEAF. Square-root comparison, lower half: for every even N with
63276 ≤ N ≤ 5 * 10 ^ 7 and every least prime member q for N, the inequality
q * q < N holds. Assumes the least prime member instead of constructing it and
drops the existence content. -/
theorem leaf_noteP_sqrt_bound_low (N : ℕ) (hN : N % 2 = 0) (hlo : 63276 ≤ N)
    (hhi : N ≤ 5 * 10 ^ 7) (q : ℕ) (hq : IsLeastGoldbachPrime N q) : q * q < N := by
  obtain ⟨r, hr3, hrp, hNr, hrsq⟩ := sqrt_witness_k7q2 N hlo (by omega) hN
  have hqr : q ≤ r := by
    by_contra hlt
    have hlt' : r < q := by omega
    exact hq.2.2.2 r hr3 hlt' hrp hNr
  nlinarith [hqr, Nat.zero_le q, hrsq]

/-- LEAF. Square-root comparison, upper half: for every even N with
5 * 10 ^ 7 ≤ N ≤ 10 ^ 8 and every least prime member q for N, the inequality
q * q < N holds. Assumes the least prime member instead of constructing it and
drops the existence content. -/
theorem leaf_noteP_sqrt_bound_high (N : ℕ) (hN : N % 2 = 0) (hlo : 5 * 10 ^ 7 ≤ N)
    (hhi : N ≤ 10 ^ 8) (q : ℕ) (hq : IsLeastGoldbachPrime N q) : q * q < N := by
  obtain ⟨r, hr3, hrp, hNr, hrsq⟩ := sqrt_witness_k7q2 N (by omega) hhi hN
  have hqr : q ≤ r := by
    by_contra hlt
    have hlt' : r < q := by omega
    exact hq.2.2.2 r hr3 hlt' hrp hNr
  nlinarith [hqr, Nat.zero_le q, hrsq]

/-- From any Goldbach prime decomposition of N, the least member of the
decomposition exists and satisfies the leastness clause; the square-root
comparison is then supplied separately. -/
private lemma exists_least_goldbach_prime (N : ℕ)
    (hex : ∃ q, 3 ≤ q ∧ q.Prime ∧ (N - q).Prime) : ∃ q, IsLeastGoldbachPrime N q := by
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2.1,
    (Nat.find_spec hex).2.2, ?_⟩
  intro r h3 hrq hp hNr
  have hmin := Nat.find_min' hex ⟨h3, hp, hNr⟩
  omega

/-- The split statement, assembled from the four half-range leaves. The
decomposition step is case split on the half holding N; the least prime member is
built from the decomposition; the square-root comparison is case split the same
way. -/
theorem noteP_cited_split : NoteClaimP := by
  intro N hN hlo hhi
  have hex : ∃ q, 3 ≤ q ∧ q.Prime ∧ (N - q).Prime := by
    by_cases hle : N ≤ 5 * 10 ^ 7
    · exact leaf_noteP_decomp_low N hN hlo hle
    · exact leaf_noteP_decomp_high N hN (by omega) hhi
  obtain ⟨q, hleast⟩ := exists_least_goldbach_prime N hex
  refine ⟨q, hleast, ?_⟩
  by_cases hle : N ≤ 5 * 10 ^ 7
  · exact leaf_noteP_sqrt_bound_low N hN hlo hle q hleast
  · exact leaf_noteP_sqrt_bound_high N hN (by omega) hhi q hleast

end LeanLab.SteinStein1965

#print axioms LeanLab.SteinStein1965.noteP_cited_split

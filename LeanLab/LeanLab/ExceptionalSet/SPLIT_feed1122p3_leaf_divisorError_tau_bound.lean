import LeanLab.ExceptionalSet.SPLIT_feed1122p2_leaf_even_divisor_error_vanishes
import LeanLab.ExceptionalSet.TotientWeight728

/-!
Split of `leaf_divisorError_tau_bound` of
`LeanLab.ExceptionalSet.SPLIT_feed1122p2_leaf_even_divisor_error_vanishes`, burst-20261122
wave 13, session S132. Source P0082, Brudern and Perelli 1998, page 359, displays 14 and 15.

`divisorError r P m` is the sum of two envelopes, `(r/P) S₁` with `S₁` the finite sum over
`q ≤ P`, `r ∣ q`, display 14, and `r S₂` with `S₂` the tail over `q > P`, `r ∣ q`, display 15.
* `leaf_divisorError_finite`, display 14: `r S₁ ≤ C τ(m) P^ε`. LEAF, HARD.
* `leaf_divisorError_tail`, display 15: `r S₂ ≤ C τ(m) P^{ε-1}`. LEAF, HARD.
* `leaf_divisorError_tau_bound_of_leaves`, the exact statement, PROVED from the two leaves.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b

open Real Finset
open LeanLab.ExceptionalSet.Feed1122DivisorEnvelope
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)

/-- LEAF: P0082 page 359 display 14, the finite envelope, class HARD. For every `ε > 0` there is
`C > 0` with `r Σ_{q ≤ P, r ∣ q} q / (φ(q) φ(q/(m,q))) ≤ C τ(m) P^ε` whenever `P ≥ 2`, `1 ≤ r ≤ P`,
`m ≥ 1` and `(m, r) = 1`. The paper's bound is `τ(m) (log log P)^2 log P`. -/
theorem leaf_divisorError_finite_dup :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (r : ℕ) (P : ℝ) (m : ℤ), 2 ≤ P → 1 ≤ r → (r : ℝ) ≤ P → 1 ≤ m → Int.gcd m r = 1 →
        (r : ℝ) * ∑ q ∈ (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q),
            (q : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ))
          ≤ C * (m.toNat.divisors.card : ℝ) * P ^ ε := by
  classical
  have htruncated (A P η : ℝ) (hη : 0 ≤ η) (hA : 0 ≤ A) (hP : 1 ≤ P) (r M : ℕ) (hr : 1 ≤ r)
      (hM : 1 ≤ M) (hcop : Nat.Coprime M r)
      (hB : ∀ n : ℕ, 1 ≤ n → (n : ℝ) / n.totient ≤ A * (n : ℝ) ^ η) :
      (r : ℝ) / P * ∑ q ∈ (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q),
          (q : ℝ) / ((q.totient : ℝ) * ((q / Nat.gcd M q).totient : ℝ))
        ≤ A ^ 2 * P ^ (2 * η) * (M.divisors.card : ℝ) * (1 + Real.log P) / P := by
    set Q := ⌊P⌋₊ with hQ
    set S := (Icc 1 Q).filter (fun q => r ∣ q) with hS
    have hP0 : (0 : ℝ) < P := by linarith
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    have hP8 : 0 ≤ A * P ^ η := by positivity
    have hQ1 : 1 ≤ Q := Nat.le_floor (by exact_mod_cast hP)
    have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
    have hQP : (Q : ℝ) ≤ P := Nat.floor_le hP0.le
    have key : ∀ q ∈ S, (q : ℝ) / ((q.totient : ℝ) * ((q / Nat.gcd M q).totient : ℝ)) ≤
        A ^ 2 * P ^ (2 * η) * ((Nat.gcd M q : ℝ) * (1 / (q : ℝ))) := by
      intro q hq
      simp only [hS, mem_filter, mem_Icc] at hq
      obtain ⟨⟨hq1, hqQ⟩, _⟩ := hq
      have hqP : (q : ℝ) ≤ P := le_trans (by exact_mod_cast hqQ) hQP
      have hg1 : 1 ≤ Nat.gcd M q := Nat.gcd_pos_of_pos_left _ (by omega)
      have hlg : q / Nat.gcd M q * Nat.gcd M q = q := Nat.div_mul_cancel (Nat.gcd_dvd_right M q)
      set g := Nat.gcd M q
      set l := q / g
      have hl1 : 1 ≤ l := by
        rcases Nat.eq_zero_or_pos l with h0 | h0
        · rw [h0] at hlg
          omega
        · exact h0
      have hlq : l ≤ q := Nat.div_le_self q g
      have hφq : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
      have hφl : (0 : ℝ) < l.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
      have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
      have hg0 : (0 : ℝ) < g := by exact_mod_cast hg1
      have hlgR : (l : ℝ) * g = q := by exact_mod_cast hlg
      have e : (q : ℝ) / ((q.totient : ℝ) * (l.totient : ℝ)) =
          ((q : ℝ) / q.totient) * ((l : ℝ) / l.totient) * ((g : ℝ) * (1 / (q : ℝ))) := by
        rw [← hlgR]
        field_simp
      have b1 : (q : ℝ) / q.totient ≤ A * P ^ η :=
        le_trans (hB q hq1)
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hq0.le hqP hη) hA)
      have b2 : (l : ℝ) / l.totient ≤ A * P ^ η :=
        le_trans (hB l hl1) (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hl0.le
          (le_trans (by exact_mod_cast hlq) hqP) hη) hA)
      have hP14 : P ^ (2 * η) = P ^ η * P ^ η := by
        rw [← Real.rpow_add hP0]
        congr 1
        ring
      rw [e, hP14]
      have hw : 0 ≤ (g : ℝ) * (1 / (q : ℝ)) := by positivity
      calc ((q : ℝ) / q.totient) * ((l : ℝ) / l.totient) * ((g : ℝ) * (1 / (q : ℝ)))
          ≤ (A * P ^ η) * (A * P ^ η) * ((g : ℝ) * (1 / (q : ℝ))) := by
            apply mul_le_mul_of_nonneg_right _ hw
            exact mul_le_mul b1 b2 (by positivity) hP8
        _ = _ := by ring
    have hsum1 : ∑ q ∈ S, (q : ℝ) / ((q.totient : ℝ) * ((q / Nat.gcd M q).totient : ℝ)) ≤
        A ^ 2 * P ^ (2 * η) * ∑ q ∈ S, (Nat.gcd M q : ℝ) * (1 / (q : ℝ)) := by
      rw [mul_sum]
      exact sum_le_sum key
    have hsum2 := sum_gcd_mul_le M r hM hcop S (fun q hq => (mem_filter.1 hq).2)
      (fun q => 1 / (q : ℝ)) (fun q => by positivity)
    have hlogQ : 0 ≤ 1 + Real.log Q := by linarith [Real.log_nonneg hQR]
    have hinner : ∀ d ∈ M.divisors,
        (d : ℝ) * ∑ q ∈ S.filter (fun q => d * r ∣ q), 1 / (q : ℝ) ≤ (1 + Real.log Q) / r := by
      intro d hd
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
      have hdr : 1 ≤ d * r := Nat.one_le_iff_ne_zero.2 (by positivity)
      have hsub : S.filter (fun q => d * r ∣ q) ⊆ (Icc 1 Q).filter (fun q => d * r ∣ q ∧ True) := by
        intro q hq
        simp only [hS, mem_filter] at hq ⊢
        exact ⟨hq.1.1, hq.2, trivial⟩
      have h1 : ∑ q ∈ S.filter (fun q => d * r ∣ q), 1 / (q : ℝ) ≤
          ∑ q ∈ (Icc 1 Q).filter (fun q => d * r ∣ q ∧ True), 1 / (q : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by positivity)
      have h2 := sum_filter_dvd_inv_le (d * r) Q hdr
      have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
      calc (d : ℝ) * _ ≤ (d : ℝ) * ((1 + Real.log Q) / ((d * r : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) hd0.le
        _ = (1 + Real.log Q) / r := by
            push_cast
            field_simp
    have hsum3 : ∑ q ∈ S, (Nat.gcd M q : ℝ) * (1 / (q : ℝ)) ≤
        (M.divisors.card : ℝ) * ((1 + Real.log Q) / r) := by
      refine hsum2.trans ?_
      calc _ ≤ ∑ d ∈ M.divisors, (1 + Real.log Q) / r := sum_le_sum hinner
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    have hlog : Real.log Q ≤ Real.log P := Real.log_le_log (by linarith) hQP
    have hA4 : 0 ≤ A ^ 2 * P ^ (2 * η) := by positivity
    calc (r : ℝ) / P * ∑ q ∈ S, (q : ℝ) / ((q.totient : ℝ) * ((q / Nat.gcd M q).totient : ℝ))
        ≤ (r : ℝ) / P * (A ^ 2 * P ^ (2 * η) *
            ((M.divisors.card : ℝ) * ((1 + Real.log Q) / r))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hsum1.trans (mul_le_mul_of_nonneg_left hsum3 hA4)
      _ = A ^ 2 * P ^ (2 * η) * (M.divisors.card : ℝ) * (1 + Real.log Q) / P := by
          field_simp
      _ ≤ _ := by gcongr

  intro ε hε
  obtain ⟨A, hA, hweight⟩ := totient_weight728 (ε / 4) (by positivity)
  have hB : ∀ n : ℕ, 1 ≤ n → (n : ℝ) / n.totient ≤ (A + 1) * (n : ℝ) ^ (ε / 4) := by
    intro n hn
    have hφ : (0 : ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    apply (div_le_iff₀ hφ).mpr
    calc (n : ℝ) ≤ A * n.totient * (n : ℝ) ^ (ε / 4) := hweight n hn
      _ ≤ (A + 1) * n.totient * (n : ℝ) ^ (ε / 4) := by gcongr; linarith
      _ = _ := by ring
  refine ⟨(A + 1) ^ 2 * (1 + 2 / ε), by positivity, ?_⟩
  intro r P m hP hr hrP hm hg
  lift m to ℕ using (by omega : 0 ≤ m) with M hM
  have hM1 : 1 ≤ M := by exact_mod_cast hm
  have hcop : Nat.Coprime M r := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    simpa only [Int.gcd_natCast_natCast] using hg
  have hP0 : 0 < P := by linarith
  have hb := htruncated (A + 1) P (ε / 4) (by positivity) (by positivity)
    (by linarith) r M hr hM1 hcop hB
  rw [div_mul_eq_mul_div] at hb
  have hb' := (div_le_div_iff_of_pos_right hP0).mp hb
  have hp : 1 ≤ P ^ (ε / 2) := Real.one_le_rpow (by linarith) (by positivity)
  have hl : 1 + Real.log P ≤ (1 + 2 / ε) * P ^ (ε / 2) := by
    have h := Real.log_le_rpow_div hP0.le (show 0 < ε / 2 by positivity)
    have he : P ^ (ε / 2) / (ε / 2) = (2 / ε) * P ^ (ε / 2) := by ring
    rw [he] at h
    nlinarith
  have hpow : P ^ (2 * (ε / 4)) = P ^ (ε / 2) := by congr 1; ring
  rw [hpow] at hb'
  have hmul : P ^ (ε / 2) * P ^ (ε / 2) = P ^ ε := by
    rw [← Real.rpow_add hP0]
    congr 1
    ring
  have hfinal : (r : ℝ) * ∑ q ∈ (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q),
      (q : ℝ) / ((q.totient : ℝ) * (q / Nat.gcd M q).totient) ≤
        ((A + 1) ^ 2 * (1 + 2 / ε)) * (M.divisors.card : ℝ) * P ^ ε := by
    calc _ ≤ (A + 1) ^ 2 * P ^ (ε / 2) * (M.divisors.card : ℝ) * (1 + Real.log P) := hb'
      _ ≤ (A + 1) ^ 2 * P ^ (ε / 2) * (M.divisors.card : ℝ) * ((1 + 2 / ε) * P ^ (ε / 2)) := by gcongr
      _ = _ := by rw [← hmul]; ring
  simpa only [Int.gcd_natCast_natCast, Int.toNat_natCast] using hfinal

/-- LEAF: P0082 page 359 display 15, the tail envelope, class HARD. For every `ε > 0` there is
`C > 0` with `r Σ_{q > P, r ∣ q} 1 / (φ(q) φ(q/(m,q))) ≤ C τ(m) P^{ε-1}` under the same conditions.
The paper's bound is `τ(m) (log log P)^3 / P`. -/
theorem leaf_divisorError_tail_dup :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (r : ℕ) (P : ℝ) (m : ℤ), 2 ≤ P → 1 ≤ r → (r : ℝ) ≤ P → 1 ≤ m → Int.gcd m r = 1 →
        (r : ℝ) * ∑' q : ℕ, (if P < (q : ℝ) ∧ r ∣ q then
            1 / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ)) else 0)
          ≤ C * (m.toNat.divisors.card : ℝ) * P ^ (ε - 1) := by
  classical
  have htailgeneral (A P η : ℝ) (hη : 0 ≤ η) (hη8 : η ≤ 1 / 8) (hA : 0 ≤ A) (hP : 0 < P) (r M : ℕ) (hr : 1 ≤ r) (hM : 1 ≤ M)
      (hcop : Nat.Coprime M r)
      (hB : ∀ n : ℕ, 1 ≤ n → (n : ℝ) / n.totient ≤ A * (n : ℝ) ^ η) :
      (r : ℝ) * ∑' q : ℕ, (if P < (q : ℝ) ∧ r ∣ q then
          1 / ((q.totient : ℝ) * ((q / Nat.gcd M q).totient : ℝ)) else 0)
        ≤ 3 * (A ^ 2 * P ^ (2 * η - 1 / 4)) * (M.divisors.card : ℝ) * P ^ (-(3 : ℝ) / 4) := by
    set K := 3 * (A ^ 2 * P ^ (2 * η - 1 / 4)) * (M.divisors.card : ℝ) * P ^ (-(3 : ℝ) / 4) with hKdef
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    have hK : 0 ≤ K := by positivity
    have hfin : ∀ Q : ℕ, ∑ q ∈ (Icc 1 Q).filter (fun q : ℕ => r ∣ q ∧ P < (q : ℝ)),
        1 / ((q.totient : ℝ) * ((q / Nat.gcd M q).totient : ℝ)) ≤ K / r := by
      intro Q
      set T := (Icc 1 Q).filter (fun q : ℕ => r ∣ q ∧ P < (q : ℝ)) with hT
      have key : ∀ q ∈ T, 1 / ((q.totient : ℝ) * ((q / Nat.gcd M q).totient : ℝ)) ≤
          (A ^ 2 * P ^ (2 * η - 1 / 4)) * ((Nat.gcd M q : ℝ) * (q : ℝ) ^ (-(7 : ℝ) / 4)) := by
        intro q hq
        simp only [hT, mem_filter, mem_Icc] at hq
        obtain ⟨⟨hq1, _⟩, _, hPq⟩ := hq
        have hg1 : 1 ≤ Nat.gcd M q := Nat.gcd_pos_of_pos_left _ (by omega)
        have hlg : q / Nat.gcd M q * Nat.gcd M q = q :=
          Nat.div_mul_cancel (Nat.gcd_dvd_right M q)
        set g := Nat.gcd M q
        set l := q / g
        have hl1 : 1 ≤ l := by
          rcases Nat.eq_zero_or_pos l with h0 | h0
          · rw [h0] at hlg
            omega
          · exact h0
        have hlq : l ≤ q := Nat.div_le_self q g
        have hφq : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
        have hφl : (0 : ℝ) < l.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
        have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
        have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
        have hg0 : (0 : ℝ) < g := by exact_mod_cast hg1
        have hlgR : (l : ℝ) * g = q := by exact_mod_cast hlg
        have e : 1 / ((q.totient : ℝ) * (l.totient : ℝ)) =
            ((q : ℝ) / q.totient) * ((l : ℝ) / l.totient) * ((g : ℝ) * (1 / (q : ℝ) ^ 2)) := by
          rw [← hlgR]
          field_simp
        have b1 : (q : ℝ) / q.totient ≤ A * (q : ℝ) ^ η := hB q hq1
        have b2 : (l : ℝ) / l.totient ≤ A * (q : ℝ) ^ η :=
          le_trans (hB l hl1) (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hl0.le
            (by exact_mod_cast hlq) hη) hA)
        have hpow : (q : ℝ) ^ η * (q : ℝ) ^ η * (1 / (q : ℝ) ^ 2) =
            (q : ℝ) ^ (2 * η - 1 / 4) * (q : ℝ) ^ (-(7 : ℝ) / 4) := by
          have h2 : (1 : ℝ) / (q : ℝ) ^ 2 = (q : ℝ) ^ (-(2 : ℝ)) := by
            rw [Real.rpow_neg hq0.le, Real.rpow_two, one_div]
          rw [h2, ← Real.rpow_add hq0, ← Real.rpow_add hq0, ← Real.rpow_add hq0]
          congr 1
          ring
        have hneg : (q : ℝ) ^ (2 * η - 1 / 4) ≤ P ^ (2 * η - 1 / 4) :=
          Real.rpow_le_rpow_of_nonpos hP hPq.le (by linarith)
        rw [e]
        have hw : 0 ≤ (g : ℝ) * (1 / (q : ℝ) ^ 2) := by positivity
        calc ((q : ℝ) / q.totient) * ((l : ℝ) / l.totient) * ((g : ℝ) * (1 / (q : ℝ) ^ 2))
            ≤ (A * (q : ℝ) ^ η) * (A * (q : ℝ) ^ η) *
                ((g : ℝ) * (1 / (q : ℝ) ^ 2)) := by
              apply mul_le_mul_of_nonneg_right _ hw
              exact mul_le_mul b1 b2 (by positivity) (by positivity)
          _ = A ^ 2 * ((g : ℝ) * ((q : ℝ) ^ η * (q : ℝ) ^ η *
                (1 / (q : ℝ) ^ 2))) := by ring
          _ = A ^ 2 * (g : ℝ) * (q : ℝ) ^ (-(7 : ℝ) / 4) * (q : ℝ) ^ (2 * η - 1 / 4) := by
            rw [hpow]
            ring
          _ ≤ A ^ 2 * (g : ℝ) * (q : ℝ) ^ (-(7 : ℝ) / 4) * P ^ (2 * η - 1 / 4) :=
            mul_le_mul_of_nonneg_left hneg (by positivity)
          _ = _ := by ring
      have hsum1 : ∑ q ∈ T, 1 / ((q.totient : ℝ) * ((q / Nat.gcd M q).totient : ℝ)) ≤
          (A ^ 2 * P ^ (2 * η - 1 / 4)) * ∑ q ∈ T, (Nat.gcd M q : ℝ) * (q : ℝ) ^ (-(7 : ℝ) / 4) := by
        rw [mul_sum]
        exact sum_le_sum key
      have hsum2 := sum_gcd_mul_le M r hM hcop T (fun q hq => (mem_filter.1 hq).2.1)
        (fun q => (q : ℝ) ^ (-(7 : ℝ) / 4)) (fun q => by positivity)
      have hinner : ∀ d ∈ M.divisors,
          (d : ℝ) * ∑ q ∈ T.filter (fun q => d * r ∣ q), (q : ℝ) ^ (-(7 : ℝ) / 4) ≤
            3 * P ^ (-(3 : ℝ) / 4) / r := by
        intro d hd
        have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
        set a := d * r with ha
        have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.2 (by positivity)
        have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
        have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
        have hsub : T.filter (fun q => a ∣ q) ⊆
            (Icc 1 Q).filter (fun q : ℕ => a ∣ q ∧ P < (q : ℝ)) := by
          intro q hq
          simp only [hT, mem_filter] at hq ⊢
          exact ⟨hq.1.1, hq.2, hq.1.2.2⟩
        have h1 : ∑ q ∈ T.filter (fun q => a ∣ q), (q : ℝ) ^ (-(7 : ℝ) / 4) ≤
            ∑ q ∈ (Icc 1 Q).filter (fun q : ℕ => a ∣ q ∧ P < (q : ℝ)), (q : ℝ) ^ (-(7 : ℝ) / 4) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by positivity)
        have h2 := sum_filter_dvd_le a Q ha1 (fun q : ℕ => P < (q : ℝ))
          (fun q => (q : ℝ) ^ (-(7 : ℝ) / 4)) (fun q => by positivity)
        have h3 : ∑ j ∈ (Icc 1 Q).filter (fun j : ℕ => P < ((a * j : ℕ) : ℝ)),
            ((a * j : ℕ) : ℝ) ^ (-(7 : ℝ) / 4) =
            (a : ℝ) ^ (-(7 : ℝ) / 4) *
              ∑ j ∈ (Icc 1 Q).filter (fun j : ℕ => P / a < (j : ℝ)), (j : ℝ) ^ (-(7 : ℝ) / 4) := by
          rw [mul_sum]
          apply sum_congr
          · apply filter_congr
            intro j _
            rw [Nat.cast_mul, div_lt_iff₀ ha0, mul_comm]
          · intro j _
            rw [Nat.cast_mul, Real.mul_rpow ha0.le (Nat.cast_nonneg j)]
        have h4 := sum_filter_gt_rpow_le (P / a) (by positivity) Q
        have h5 : (a : ℝ) ^ (-(7 : ℝ) / 4) * (3 * (P / a) ^ (-(3 : ℝ) / 4)) =
            3 * P ^ (-(3 : ℝ) / 4) / a := by
          rw [Real.div_rpow hP.le ha0.le]
          have : (a : ℝ) ^ (-(7 : ℝ) / 4) = (a : ℝ) ^ (-(3 : ℝ) / 4) * (a : ℝ) ^ (-1 : ℝ) := by
            rw [← Real.rpow_add ha0]
            norm_num
          rw [this, Real.rpow_neg_one]
          have : (0 : ℝ) < (a : ℝ) ^ (-(3 : ℝ) / 4) := by positivity
          field_simp
        have hapos : (0 : ℝ) ≤ (a : ℝ) ^ (-(7 : ℝ) / 4) := by positivity
        have hchain : ∑ q ∈ T.filter (fun q => a ∣ q), (q : ℝ) ^ (-(7 : ℝ) / 4) ≤
            3 * P ^ (-(3 : ℝ) / 4) / a := by
          calc _ ≤ _ := h1
            _ ≤ _ := h2
            _ = _ := h3
            _ ≤ (a : ℝ) ^ (-(7 : ℝ) / 4) * (3 * (P / a) ^ (-(3 : ℝ) / 4)) :=
                mul_le_mul_of_nonneg_left h4 hapos
            _ = _ := h5
        calc (d : ℝ) * _ ≤ (d : ℝ) * (3 * P ^ (-(3 : ℝ) / 4) / a) :=
              mul_le_mul_of_nonneg_left hchain hd0.le
          _ = 3 * P ^ (-(3 : ℝ) / 4) / r := by
              rw [ha]
              push_cast
              field_simp
      have hsum3 : ∑ q ∈ T, (Nat.gcd M q : ℝ) * (q : ℝ) ^ (-(7 : ℝ) / 4) ≤
          (M.divisors.card : ℝ) * (3 * P ^ (-(3 : ℝ) / 4) / r) := by
        refine hsum2.trans ?_
        calc _ ≤ ∑ d ∈ M.divisors, 3 * P ^ (-(3 : ℝ) / 4) / r := sum_le_sum hinner
          _ = _ := by rw [sum_const, nsmul_eq_mul]
      calc _ ≤ _ := hsum1
        _ ≤ (A ^ 2 * P ^ (2 * η - 1 / 4)) * ((M.divisors.card : ℝ) * (3 * P ^ (-(3 : ℝ) / 4) / r)) :=
            mul_le_mul_of_nonneg_left hsum3 (by positivity)
        _ = K / r := by
            rw [hKdef]
            ring
    have htsum : ∑' q : ℕ, (if P < (q : ℝ) ∧ r ∣ q then
          1 / ((q.totient : ℝ) * ((q / Nat.gcd M q).totient : ℝ)) else 0) ≤ K / r := by
      refine tsum_le_of_sum_le' (by positivity) (fun s => ?_)
      rw [← sum_filter]
      refine le_trans ?_ (hfin (s.sup id))
      apply sum_le_sum_of_subset_of_nonneg
      · intro q hq
        simp only [mem_filter, mem_Icc] at hq ⊢
        obtain ⟨hqs, hPq, hrq⟩ := hq
        have hq0 : (0 : ℝ) < q := lt_trans hP hPq
        refine ⟨⟨?_, Finset.le_sup (f := id) hqs⟩, hrq, hPq⟩
        exact_mod_cast hq0
      · intro q _ _
        positivity
    calc (r : ℝ) * _ ≤ (r : ℝ) * (K / r) := mul_le_mul_of_nonneg_left htsum hr0.le
      _ = K := by field_simp

  intro ε hε
  let η : ℝ := min (ε / 4) (1 / 8)
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  have hη8 : η ≤ 1 / 8 := min_le_right _ _
  have hηε : 2 * η ≤ ε := by
    have h := min_le_left (ε / 4) (1 / 8)
    dsimp [η]
    linarith
  obtain ⟨A, hA, hweight⟩ := totient_weight728 η hη0
  have hB : ∀ n : ℕ, 1 ≤ n → (n : ℝ) / n.totient ≤ (A + 1) * (n : ℝ) ^ η := by
    intro n hn
    have hφ : (0 : ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    apply (div_le_iff₀ hφ).mpr
    calc (n : ℝ) ≤ A * n.totient * (n : ℝ) ^ η := hweight n hn
      _ ≤ (A + 1) * n.totient * (n : ℝ) ^ η := by gcongr; linarith
      _ = _ := by ring
  refine ⟨3 * (A + 1) ^ 2, by positivity, ?_⟩
  intro r P m hP hr hrP hm hg
  lift m to ℕ using (by omega : 0 ≤ m) with M hM
  have hM1 : 1 ≤ M := by exact_mod_cast hm
  have hcop : Nat.Coprime M r := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    simpa only [Int.gcd_natCast_natCast] using hg
  have hP0 : 0 < P := by linarith
  have hb := htailgeneral (A + 1) P η hη0.le hη8 (by positivity)
    hP0 r M hr hM1 hcop hB
  have hpow : P ^ (2 * η - 1 / 4) * P ^ (-(3 : ℝ) / 4) = P ^ (2 * η - 1) := by
    rw [← Real.rpow_add hP0]
    congr 1
    ring
  have hmono : P ^ (2 * η - 1) ≤ P ^ (ε - 1) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hfinal : (r : ℝ) * ∑' q : ℕ, (if P < (q : ℝ) ∧ r ∣ q then
      1 / ((q.totient : ℝ) * (q / Nat.gcd M q).totient) else 0) ≤
        (3 * (A + 1) ^ 2) * (M.divisors.card : ℝ) * P ^ (ε - 1) := by
    calc _ ≤ 3 * ((A + 1) ^ 2 * P ^ (2 * η - 1 / 4)) *
          (M.divisors.card : ℝ) * P ^ (-(3 : ℝ) / 4) := hb
      _ = 3 * (A + 1) ^ 2 * (M.divisors.card : ℝ) * P ^ (2 * η - 1) := by rw [← hpow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmono (by positivity)
  simpa only [Int.gcd_natCast_natCast, Int.toNat_natCast] using hfinal

/-- The exact statement of `leaf_divisorError_tau_bound`, from the two leaves. -/
theorem leaf_divisorError_tau_bound_of_leaves_dup :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (r : ℕ) (P : ℝ) (m : ℤ), 2 ≤ P → 1 ≤ r → (r : ℝ) ≤ P → 1 ≤ m → Int.gcd m r = 1 →
        divisorError r P m ≤ C * (m.toNat.divisors.card : ℝ) * P ^ (ε - 1) := by
  intro ε hε
  obtain ⟨C1, hC1, H1⟩ := leaf_divisorError_finite_dup ε hε
  obtain ⟨C2, hC2, H2⟩ := leaf_divisorError_tail_dup ε hε
  refine ⟨C1 + C2, by positivity, ?_⟩
  intro r P m hP hr hrP hm hg
  have hP0 : 0 < P := by linarith
  have h1 := H1 r P m hP hr hrP hm hg
  have h2 := H2 r P m hP hr hrP hm hg
  have hpow : P ^ ε / P = P ^ (ε - 1) := by
    rw [Real.rpow_sub_one hP0.ne']
  unfold divisorError
  have e1 : (r : ℝ) / P * ∑ q ∈ (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q),
        (q : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ))
      = ((r : ℝ) * ∑ q ∈ (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q),
        (q : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ))) / P := by ring
  have h1' : (r : ℝ) / P * ∑ q ∈ (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q),
        (q : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ))
      ≤ C1 * (m.toNat.divisors.card : ℝ) * P ^ (ε - 1) := by
    rw [e1, div_le_iff₀ hP0, ← hpow]
    have : C1 * (m.toNat.divisors.card : ℝ) * (P ^ ε / P) * P
        = C1 * (m.toNat.divisors.card : ℝ) * P ^ ε := by field_simp
    rw [this]; exact h1
  have := add_le_add h1' h2
  linarith

import LeanLab.ExceptionalSet.TotientLower722

/-!
P0082 page 359 display 14. The finite divisor envelope with every positive exponent.
The existing finite sum proof is reused with a variable real power instead
of the fixed reciprocal exponent. The logarithm is absorbed by Mathlib's
real logarithm bound. AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task722

open Real Finset
open LeanLab.ExceptionalSet.Feed1122DivisorEnvelope

/-- The existing finite divisor envelope estimate with a variable real exponent.
The pointwise Euler function bound is an explicit arithmetic premise. -/
theorem truncated_bound_rpow (η : ℝ) (hη : 0 ≤ η) (A P : ℝ) (hA : 0 ≤ A) (hP : 1 ≤ P) (r M : ℕ) (hr : 1 ≤ r)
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
      rw [← Real.rpow_add hP0, show η + η = 2 * η by ring]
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


/-- P0082 page 359 display 14. The finite envelope has every positive power bound. -/
theorem finite_divisor_envelope :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (r : ℕ) (P : ℝ) (m : ℤ), 2 ≤ P → 1 ≤ r → (r : ℝ) ≤ P → 1 ≤ m → Int.gcd m r = 1 →
        (r : ℝ) * ∑ q ∈ (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q),
            (q : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ))
          ≤ C * (m.toNat.divisors.card : ℝ) * P ^ ε := by
  intro ε hε
  obtain ⟨A, hA, hphi⟩ := totient_lower (ε / 4) (by positivity)
  have hA1 : 1 ≤ A := by
    have h := hphi 1 (by norm_num)
    norm_num at h
    exact h
  have hApos : 0 < A := by linarith
  refine ⟨A ^ 2 * (1 + 2 / ε), by positivity, fun r P m hP hr _hrP hm hg => ?_⟩
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hB : ∀ n : ℕ, 1 ≤ n → (n : ℝ) / n.totient ≤ A * (n : ℝ) ^ (ε / 4) := by
    intro n hn
    have hφ : (0 : ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
    apply (div_le_iff₀ hφ).2
    have h := hphi n hn
    nlinarith
  have hM1 : 1 ≤ m.natAbs := Int.natAbs_pos.2 (by omega)
  have hcop : Nat.Coprime m.natAbs r := hg
  have hgq : ∀ q : ℕ, Int.gcd m (q : ℤ) = Nat.gcd m.natAbs q := fun q => rfl
  have hnat : ((m.natAbs : ℕ) : ℤ) = m := Int.natAbs_of_nonneg (by omega)
  have hto : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have habs : m.natAbs = m.toNat := by exact_mod_cast hnat.trans hto.symm
  rw [← habs]
  simp only [hgq]
  have hb := truncated_bound_rpow (ε / 4) (by positivity) A P hA hP1 r m.natAbs hr hM1 hcop hB
  have hb' : (r : ℝ) * ∑ q ∈ (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q),
      (q : ℝ) / ((q.totient : ℝ) * ((q / Nat.gcd m.natAbs q).totient : ℝ)) ≤
      A ^ 2 * P ^ (2 * (ε / 4)) * (m.natAbs.divisors.card : ℝ) * (1 + Real.log P) := by
    apply (div_le_div_iff_of_pos_right hP0).mp
    convert hb using 1 <;> ring
  have hl : 1 + Real.log P ≤ (1 + 2 / ε) * P ^ (ε / 2) := by
    have hlog := Real.log_le_rpow_div hP0.le (by positivity : 0 < ε / 2)
    have hpow : 1 ≤ P ^ (ε / 2) := Real.one_le_rpow hP1 (by positivity)
    calc 1 + Real.log P ≤ P ^ (ε / 2) + P ^ (ε / 2) / (ε / 2) := add_le_add hpow hlog
      _ = (1 + 2 / ε) * P ^ (ε / 2) := by field_simp
  have he : P ^ (2 * (ε / 4)) * P ^ (ε / 2) = P ^ ε := by
    rw [← Real.rpow_add hP0]
    congr 1
    ring
  calc _ ≤ A ^ 2 * P ^ (2 * (ε / 4)) * (m.natAbs.divisors.card : ℝ) * (1 + Real.log P) := hb'
    _ ≤ A ^ 2 * P ^ (2 * (ε / 4)) * (m.natAbs.divisors.card : ℝ) *
        ((1 + 2 / ε) * P ^ (ε / 2)) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by rw [← he]; ring

end LeanLab.ExceptionalSet.Task722

#print axioms LeanLab.ExceptionalSet.Task722.truncated_bound_rpow

#print axioms LeanLab.ExceptionalSet.Task722.finite_divisor_envelope

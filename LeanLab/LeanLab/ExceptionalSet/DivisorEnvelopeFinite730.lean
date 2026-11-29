import LeanLab.ExceptionalSet.TotientPower730
import LeanLab.ExceptionalSet.Totient465

/-!
P0082 page 359 display 14 and page 360, the finite divisor envelope.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b

open Finset
open LeanLab.ExceptionalSet.Feed1122DivisorEnvelope

/-- P0082 page 359 display 14. For coprime m and r, the finite sum times r is bounded by
the number of divisors of m times an arbitrary positive power of P. -/
theorem divisorError_finite_bound :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (r : ℕ) (P : ℝ) (m : ℤ), 2 ≤ P → 1 ≤ r → (r : ℝ) ≤ P → 1 ≤ m → Int.gcd m r = 1 →
        (r : ℝ) * ∑ q ∈ (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q),
            (q : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ))
          ≤ C * (m.toNat.divisors.card : ℝ) * P ^ ε := by
  intro ε hε
  obtain ⟨A, hA, hpow⟩ := totient_lower_power (ε / 4) (by linarith)
  let K : ℝ := 1 + 1 / (ε / 2)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨(A ^ 2 + 1) * K, by positivity, ?_⟩
  intro r P m hP hr _hrP hm hcop
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  let M : ℕ := m.toNat
  have hM : (M : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have hM1 : 1 ≤ M := by exact_mod_cast (show (1 : ℤ) ≤ M by simpa only [hM] using hm)
  have hgcd (q : ℕ) : Int.gcd m (q : ℤ) = Nat.gcd M q := by rw [← hM]; simp
  have hcop' : Nat.Coprime M r := by simpa only [Nat.Coprime, ← hgcd] using hcop
  let Q := ⌊P⌋₊
  let S := (Icc 1 Q).filter (fun q : ℕ => r ∣ q)
  have hQ1 : 1 ≤ Q := Nat.le_floor (by exact_mod_cast hP1)
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
  have hQP : (Q : ℝ) ≤ P := Nat.floor_le hP0.le
  let L := A * P ^ (ε / 4)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have htot (q : ℕ) (hq : 1 ≤ q) (hqQ : q ≤ Q) : (q : ℝ) / q.totient ≤ L := by
    have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
    have h := (div_le_iff₀ hφ).2 <| show
        (q : ℝ) ≤ (A * (q : ℝ) ^ (ε / 4)) * (q.totient : ℝ) by
      simpa only [mul_assoc, mul_comm ((q : ℝ) ^ (ε / 4))] using hpow q hq
    have hqP : (q : ℝ) ≤ P := (by exact_mod_cast hqQ : (q : ℝ) ≤ Q).trans hQP
    exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hqP (by linarith)) hA)
  have hterm : (∑ q ∈ S, (q : ℝ) / ((q.totient : ℝ) * ((q / Nat.gcd M q).totient : ℝ))) ≤
      L ^ 2 * ∑ q ∈ S, (Nat.gcd M q : ℝ) * (1 / (q : ℝ)) := by
    rw [mul_sum]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hq1, hqQ⟩ := mem_Icc.mp (mem_filter.mp hq).1
    have h := Supply465.totient_kernel_le Q q hq1 hqQ m L hL htot
    rw [hgcd] at h
    simpa only [div_eq_mul_inv, one_mul, mul_assoc] using h
  have hsum : (∑ q ∈ S, (Nat.gcd M q : ℝ) * (1 / (q : ℝ))) ≤
      (M.divisors.card : ℝ) * ((1 + Real.log Q) / r) := by
    refine (sum_gcd_mul_le M r hM1 hcop' S (fun q hq => (mem_filter.mp hq).2)
      (fun q => 1 / (q : ℝ)) (by intro; positivity)).trans ?_
    calc
      _ ≤ ∑ d ∈ M.divisors, (1 + Real.log Q) / r := by
        refine sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
        have hdr : 1 ≤ d * r := Nat.one_le_iff_ne_zero.2 (by positivity)
        have hs : S.filter (fun q => d * r ∣ q) ⊆ (Icc 1 Q).filter (fun q => d * r ∣ q) := by
          intro q hq
          exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
        calc (d : ℝ) * _ ≤ (d : ℝ) * ((1 + Real.log Q) / ((d * r : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left
              ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
                (by simpa only [and_true] using sum_filter_dvd_inv_le (d * r) Q hdr)) (by positivity)
          _ = _ := by
            have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
            push_cast
            field_simp
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hlog : 1 + Real.log (Q : ℝ) ≤ K * P ^ (ε / 2) := by
    have hqlog := Real.log_le_log (by linarith : (0 : ℝ) < Q) hQP
    have hplog := Real.log_le_rpow_div hP0.le (show 0 < ε / 2 by linarith)
    have hone := Real.one_le_rpow hP1 (show 0 ≤ ε / 2 by linarith)
    dsimp [K]
    calc
      _ ≤ P ^ (ε / 2) + P ^ (ε / 2) / (ε / 2) := by linarith
      _ = _ := by ring
  simp only [hgcd]
  change (r : ℝ) * ∑ q ∈ S, _ ≤ (A ^ 2 + 1) * K * (M.divisors.card : ℝ) * P ^ ε
  calc
    _ ≤ (r : ℝ) * (L ^ 2 * ((M.divisors.card : ℝ) * ((1 + Real.log Q) / r))) :=
      mul_le_mul_of_nonneg_left (hterm.trans (mul_le_mul_of_nonneg_left hsum (by positivity))) hr0.le
    _ = L ^ 2 * (M.divisors.card : ℝ) * (1 + Real.log Q) := by field_simp
    _ ≤ L ^ 2 * (M.divisors.card : ℝ) * (K * P ^ (ε / 2)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = A ^ 2 * K * (M.divisors.card : ℝ) * P ^ ε := by
      have hsplit : P ^ (ε / 4) * P ^ (ε / 4) * P ^ (ε / 2) = P ^ ε := by
        rw [← Real.rpow_add hP0, ← Real.rpow_add hP0]
        congr 1
        ring
      dsimp [L]
      rw [← hsplit]
      ring
    _ ≤ _ := by gcongr; linarith

end LeanLab.ExceptionalSet.UpJ200.Decomp559b

import LeanLab.ExceptionalSet.TotientPower732
import LeanLab.ExceptionalSet.Feed1122DivisorEnvelopeTools
import LeanLab.ExceptionalSet.UpJ200.Decomp559b

namespace LeanLab.ExceptionalSet

open Finset MeasureTheory
open Feed1122DivisorEnvelope (sum_gcd_mul_le sum_filter_dvd_inv_le)

/-- Brüdern and Perelli 1998 page 359, display 14.
The exact finite divisor envelope with an arbitrary positive power allowance.
AI wrote the Lean code. Goldbach is open. -/
theorem finite_divisor_envelope732 :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (r : ℕ) (P : ℝ) (m : ℤ), 2 ≤ P → 1 ≤ r → (r : ℝ) ≤ P → 1 ≤ m → Int.gcd m r = 1 →
        (r : ℝ) * ∑ q ∈ (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q),
            (q : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ))
          ≤ C * (m.toNat.divisors.card : ℝ) * P ^ ε := by
  classical
  intro ε hε
  let α := ε / 3
  have hα : 0 < α := by dsimp [α]; positivity
  obtain ⟨A, hA, hpow⟩ := totient_power_bound732 α hα
  refine ⟨A ^ 2 * (1 + α⁻¹) + 1, by positivity, ?_⟩
  intro r P m hP hr _ hm hg
  let M := m.toNat
  let Q := ⌊P⌋₊
  let S := (Icc 1 Q).filter (fun q => r ∣ q)
  let L := A * P ^ α
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hM : 1 ≤ M := by dsimp [M]; omega
  have hMcast : (M : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have hgc (q : ℕ) : Int.gcd m (q : ℤ) = Nat.gcd M q := by rw [← hMcast]; simp
  have hcop : Nat.Coprime M r := (hgc r).symm.trans hg
  have hQ : (Q : ℝ) ≤ P := Nat.floor_le hP0.le
  have hQ1 : 1 ≤ Q := Nat.le_floor (by simpa only [Nat.cast_one] using hP1)
  have hlogQ : Real.log Q ≤ Real.log P := Real.log_le_log (by positivity) hQ
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hratio (q : ℕ) (hq₁ : 1 ≤ q) (hqQ : q ≤ Q) : (q : ℝ) / q.totient ≤ L := by
    have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
    have hqP : (q : ℝ) ≤ P := (Nat.cast_le.mpr hqQ).trans hQ
    apply (div_le_iff₀ hφ).2
    calc (q : ℝ) ≤ A * (q.totient : ℝ) * (q : ℝ) ^ α := hpow q hq₁
      _ = (A * (q : ℝ) ^ α) * (q.totient : ℝ) := by ring
      _ ≤ L * (q.totient : ℝ) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hqP hα.le) hA) hφ.le
  have hk : ∑ q ∈ S, (q : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ)) ≤
      L ^ 2 * ∑ q ∈ S, (Nat.gcd M q : ℝ) * (1 / (q : ℝ)) := by
    rw [mul_sum]
    refine sum_le_sum fun q hq => ?_
    have ⟨hq₁, hqQ⟩ := mem_Icc.mp (mem_filter.mp hq).1
    simpa only [hgc, div_eq_mul_inv, one_mul, mul_assoc] using
      Supply465.totient_kernel_le Q q hq₁ hqQ m L hL hratio
  have hgcd := sum_gcd_mul_le M r hM hcop S (fun q hq => (mem_filter.mp hq).2)
    (fun q => 1 / (q : ℝ)) (fun _ => by positivity)
  have hinner (d : ℕ) (hd : d ∈ M.divisors) :
      (d : ℝ) * ∑ q ∈ S.filter (fun q => d * r ∣ q), 1 / (q : ℝ) ≤ (1 + Real.log P) / r := by
    have hd0n := Nat.pos_of_mem_divisors hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd0n
    have hdr : 1 ≤ d * r := Nat.mul_pos hd0n (by omega)
    have hsub : S.filter (fun q => d * r ∣ q) ⊆ (Icc 1 Q).filter (fun q => d * r ∣ q ∧ True) := by
      intro q hq
      simp only [S, mem_filter] at hq ⊢
      exact ⟨hq.1.1, hq.2, trivial⟩
    have hs := (sum_le_sum_of_subset_of_nonneg hsub (f := fun q : ℕ => 1 / (q : ℝ))
      (fun _ _ _ => by positivity)).trans (sum_filter_dvd_inv_le (d * r) Q hdr)
    calc _ ≤ (d : ℝ) * ((1 + Real.log Q) / ((d * r : ℕ) : ℝ)) :=
         mul_le_mul_of_nonneg_left hs hd0.le
      _ = (1 + Real.log Q) / r := by push_cast; field_simp
      _ ≤ (1 + Real.log P) / r := div_le_div_of_nonneg_right (by linarith) hr0.le
  have hweighted : ∑ q ∈ S, (Nat.gcd M q : ℝ) * (1 / (q : ℝ)) ≤
      (M.divisors.card : ℝ) * ((1 + Real.log P) / r) := by
    refine hgcd.trans ?_
    exact (sum_le_sum fun d hd => hinner d hd).trans_eq (by rw [sum_const, nsmul_eq_mul])
  have hlog : 1 + Real.log P ≤ (1 + α⁻¹) * P ^ α := by
    calc 1 + Real.log P ≤ P ^ α + P ^ α / α :=
         add_le_add (Real.one_le_rpow hP1 hα.le) (Real.log_le_rpow_div hP0.le hα)
      _ = _ := by rw [div_eq_mul_inv]; ring
  have hPα : P ^ α * P ^ α * P ^ α = P ^ ε := by
    rw [← Real.rpow_add hP0, ← Real.rpow_add hP0]
    congr 1
    dsimp [α]
    ring
  change (r : ℝ) * (∑ q ∈ S, _) ≤ _ * (M.divisors.card : ℝ) * _
  calc _ ≤ (r : ℝ) * (L ^ 2 * ((M.divisors.card : ℝ) * ((1 + Real.log P) / r))) :=
       mul_le_mul_of_nonneg_left (hk.trans (mul_le_mul_of_nonneg_left hweighted (sq_nonneg _))) hr0.le
    _ = L ^ 2 * (M.divisors.card : ℝ) * (1 + Real.log P) := by field_simp
    _ ≤ L ^ 2 * (M.divisors.card : ℝ) * ((1 + α⁻¹) * P ^ α) :=
       mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = A ^ 2 * (1 + α⁻¹) * (M.divisors.card : ℝ) * P ^ ε := by
       rw [← hPα]
       dsimp only [L]
       ring
    _ ≤ _ := by gcongr; linarith

/-- Brüdern and Perelli 1998 page 359, display 15.
Integrate the finite divisor envelope against the reciprocal square weight.
AI wrote the Lean code. Goldbach is open. -/
theorem tail_divisor_envelope732 :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (r : ℕ) (P : ℝ) (m : ℤ), 2 ≤ P → 1 ≤ r → (r : ℝ) ≤ P → 1 ≤ m → Int.gcd m r = 1 →
        (r : ℝ) * ∑' q : ℕ, (if P < (q : ℝ) ∧ r ∣ q then
            1 / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ)) else 0)
          ≤ C * (m.toNat.divisors.card : ℝ) * P ^ (ε - 1) := by
  classical
  intro ε hε
  let η := min ε (1 / 2)
  have hη : 0 < η := lt_min hε (by norm_num)
  have hηε : η ≤ ε := min_le_left _ _
  have hη1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hden : 0 < 1 - η := sub_pos.mpr hη1
  obtain ⟨C, hC, hfinite⟩ := finite_divisor_envelope732 η hη
  refine ⟨C / (1 - η), by positivity, ?_⟩
  intro r P m hP hr hrP hm hg
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  let A := C * (m.toNat.divisors.card : ℝ) / r
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let w (q : ℕ) : ℝ := 1 / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ))
  let W (q : ℕ) : ℝ := (q : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ))
  have hW (q : ℕ) : 0 ≤ W q := by dsimp [W]; positivity
  let g (q : ℕ) (t : ℝ) : ℝ :=
    W q * (Set.Ioi (q : ℝ)).indicator (fun u => u ^ (-2 : ℝ)) t
  have hbase : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioi P) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hP0
  have hgInt (q : ℕ) : IntegrableOn (g q) (Set.Ioi P) :=
    (hbase.indicator measurableSet_Ioi).const_mul _
  have hmeasure (q : ℕ) (hq : P < (q : ℝ)) :
      (∫ t : ℝ in Set.Ioi P, g q t) = w q := by
    have hq0 := hP0.trans hq
    dsimp only [g]
    rw [integral_const_mul, setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hq.le),
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hq0]
    norm_num only [neg_add_rev, zero_add, show (-2 : ℝ) + 1 = -1 by norm_num,
      Real.rpow_neg_one, div_neg, div_one, neg_neg]
    dsimp only [W, w]
    simp only [div_eq_mul_inv, one_mul]
    rw [mul_right_comm, mul_inv_cancel₀ hq0.ne', one_mul]
  have hs : (∑' q : ℕ, if P < (q : ℝ) ∧ r ∣ q then w q else 0) ≤ A / (1 - η) * P ^ (ε - 1) := by
    refine tsum_le_of_sum_le' (by positivity) (fun (s : Finset ℕ) => ?_)
    rw [← sum_filter]
    let V := s.filter (fun q : ℕ => P < (q : ℝ) ∧ r ∣ q)
    have hV (q : ℕ) (hq : q ∈ V) : P < (q : ℝ) ∧ r ∣ q := (mem_filter.mp hq).2
    have hVint : IntegrableOn (fun t : ℝ => ∑ q ∈ V, g q t) (Set.Ioi P) :=
      integrable_finsetSum V (fun q _ => hgInt q)
    have hcomp : IntegrableOn (fun t : ℝ => A * t ^ (η - 2)) (Set.Ioi P) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : η - 2 < -1) hP0).const_mul _
    have hpoint (t : ℝ) (ht : t ∈ Set.Ioi P) : (∑ q ∈ V, g q t) ≤ A * t ^ (η - 2) := by
      have ht0 : 0 < t := hP0.trans ht
      have ht2 : 2 ≤ t := hP.trans ht.le
      have hsum : ∑ q ∈ V.filter (fun q : ℕ => (q : ℝ) < t), W q ≤ A * t ^ η := by
        have hcut : V.filter (fun q : ℕ => (q : ℝ) < t) ⊆
            (Icc 1 ⌊t⌋₊).filter (fun q => r ∣ q) := by
          intro q hq
          obtain ⟨hqV, hqt⟩ := mem_filter.mp hq
          obtain ⟨hqP, hqr⟩ := hV q hqV
          have hq1 : 1 ≤ q := by exact_mod_cast hP0.trans hqP
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hq1, Nat.le_floor hqt.le⟩, hqr⟩
        have hbound := hfinite r t m ht2 hr (hrP.trans ht.le) hm hg
        refine (sum_le_sum_of_subset_of_nonneg hcut (fun q _ _ => hW q)).trans ?_
        dsimp only [A]
        rw [div_mul_eq_mul_div, le_div_iff₀ hr0, mul_comm _ (r : ℝ)]
        exact hbound
      calc
        (∑ q ∈ V, g q t) = (∑ q ∈ V.filter (fun q : ℕ => (q : ℝ) < t), W q) * t ^ (-2 : ℝ) := by
          rw [sum_mul, sum_filter (fun q : ℕ => (q : ℝ) < t)]
          apply sum_congr rfl
          intro q _
          simp only [g, Set.indicator_apply, Set.mem_Ioi, mul_ite, mul_zero]
        _ ≤ (A * t ^ η) * t ^ (-2 : ℝ) := mul_le_mul_of_nonneg_right hsum (by positivity)
        _ = _ := by simp only [mul_assoc, ← Real.rpow_add ht0, sub_eq_add_neg]
    change (∑ q ∈ V, w q) ≤ _
    calc
      (∑ q ∈ V, w q) = ∫ t : ℝ in Set.Ioi P, ∑ q ∈ V, g q t := by
        rw [integral_finsetSum V (fun q _ => hgInt q)]
        exact sum_congr rfl fun q hq => (hmeasure q (hV q hq).1).symm
      _ ≤ ∫ t : ℝ in Set.Ioi P, A * t ^ (η - 2) :=
           setIntegral_mono_on hVint hcomp measurableSet_Ioi hpoint
      _ = A / (1 - η) * P ^ (η - 1) := by
           rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : η - 2 < -1) hP0,
             show η - 2 + 1 = η - 1 by ring]
           rw [show η - 1 = -(1 - η) by ring, div_neg]
           ring
      _ ≤ A / (1 - η) * P ^ (ε - 1) := mul_le_mul_of_nonneg_left
           (Real.rpow_le_rpow_of_exponent_le hP1 (sub_le_sub_right hηε _)) (by positivity)
  change (r : ℝ) * (∑' q : ℕ, if P < (q : ℝ) ∧ r ∣ q then w q else 0) ≤ _
  calc _ ≤ (r : ℝ) * (A / (1 - η) * P ^ (ε - 1)) := mul_le_mul_of_nonneg_left hs hr0.le
    _ = _ := by dsimp only [A]; field_simp

/-- Brüdern and Perelli 1998 page 359, displays 14 and 15.
The sum of the two divisor envelopes has a uniform arbitrary positive power allowance.
AI wrote the Lean code. Goldbach is open. -/
theorem divisor_error_envelope732 :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (r : ℕ) (P : ℝ) (m : ℤ), 2 ≤ P → 1 ≤ r → (r : ℝ) ≤ P → 1 ≤ m → Int.gcd m r = 1 →
        UpJ200.Decomp527a.divisorError r P m ≤ C * (m.toNat.divisors.card : ℝ) * P ^ (ε - 1) := by
  intro ε hε
  obtain ⟨A, hA, hfinite⟩ := finite_divisor_envelope732 ε hε
  obtain ⟨B, hB, htail⟩ := tail_divisor_envelope732 ε hε
  refine ⟨A + B, by positivity, ?_⟩
  intro r P m hP hr hrP hm hg
  have hP0 : 0 < P := by linarith
  have hfirst := div_le_div_of_nonneg_right (hfinite r P m hP hr hrP hm hg) hP0.le
  have hsecond := htail r P m hP hr hrP hm hg
  have hsplit :
      UpJ200.Decomp527a.divisorError r P m =
        ((r : ℝ) * ∑ q ∈ (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q),
            (q : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ))) / P +
        (r : ℝ) * ∑' q : ℕ, (if P < (q : ℝ) ∧ r ∣ q then
            1 / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ)) else 0) := by
    unfold UpJ200.Decomp527a.divisorError
    ring
  rw [hsplit]
  refine (add_le_add hfirst hsecond).trans_eq ?_
  rw [Real.rpow_sub_one hP0.ne']
  ring

end LeanLab.ExceptionalSet

import LeanLab.ExceptionalSet.PintzAlthofer2026Gcd
import LeanLab.ExceptionalSet.Totient731
import LeanLab.ExceptionalSet.UpJ200.Decomp559b
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
Brüdern and Perelli 1998, page 359, displays 14 and 15.
Source https://doi.org/10.5802/aif.1621
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b

open Finset Real

/-- P0082 page 359 display 14. For a conductor coprime to the frequency,
the finite divisor envelope has one divisor factor and an arbitrary
positive power loss in the cutoff. -/
theorem leaf_divisorError_finite_proved731 :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (r : ℕ) (P : ℝ) (m : ℤ), 2 ≤ P → 1 ≤ r → (r : ℝ) ≤ P → 1 ≤ m → Int.gcd m r = 1 →
        (r : ℝ) * ∑ q ∈ (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q),
            (q : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ))
          ≤ C * (m.toNat.divisors.card : ℝ) * P ^ ε := by
  classical
  intro ε hε
  let η := ε / 4
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨A, hA, htot⟩ :=
    LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwModelNegative.leaf_totient_lower_proved731 η hη
  have hφ (q : ℕ) (hq : 0 < q) : (q : ℝ) / q.totient ≤ A * (q : ℝ) ^ η := by
    apply (div_le_iff₀ (show 0 < (q.totient : ℝ) by exact_mod_cast Nat.totient_pos.mpr hq)).2
    exact (htot q hq).trans_eq (by ring)
  have hA1 : 1 ≤ A := by simpa using hφ 1 (by norm_num)
  have hApos : 0 < A := by linarith
  refine ⟨A ^ 3 * (1 + 1 / η), by positivity, ?_⟩
  intro r P m hP hr _ hm hmr
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
  have hn : 1 ≤ n := by exact_mod_cast hm
  have hc : n.Coprime r := by simpa [Int.gcd, Nat.Coprime] using hmr
  simp only [Int.toNat_natCast, Int.gcd, Int.natAbs_natCast]
  set S := (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q)
  have hP0 : 0 ≤ P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hpower : 1 ≤ P ^ η := Real.one_le_rpow hP1 hη.le
  have hratio (a : ℕ) (ha : 0 < a) (hPa : (a : ℝ) ≤ P) :
      (a : ℝ) / a.totient ≤ A * P ^ η :=
    (hφ a ha).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg a) hPa hη.le) hA)
  have hmem (q : ℕ) (hq : q ∈ S) : 1 ≤ q ∧ (q : ℝ) ≤ P ∧ r ∣ q := by
    obtain ⟨hq, hd⟩ := mem_filter.mp hq
    exact ⟨(mem_Icc.mp hq).1, (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (Nat.floor_le hP0), hd⟩
  have hquot (q : ℕ) (hq : q ∈ S) : 0 < q / r :=
    Nat.div_pos (Nat.le_of_dvd (hmem q hq).1 (hmem q hq).2.2) hr
  have hinj : Set.InjOn (fun q : ℕ => q / r) S := by
    intro q hq k hk h
    change q / r = k / r at h
    rw [← Nat.mul_div_cancel' (hmem q hq).2.2, h, Nat.mul_div_cancel' (hmem k hk).2.2]
  have hsub : S.image (fun q => q / r) ⊆ Icc 1 ⌊P⌋₊ := by
    intro k hk
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hk
    exact mem_Icc.mpr ⟨hquot q hq, (Nat.div_le_self q r).trans (Nat.le_floor (hmem q hq).2.1)⟩
  have hterm (q : ℕ) (hq : q ∈ S) :
      (r : ℝ) * ((q : ℝ) / ((q.totient : ℝ) * ((q / Nat.gcd n q).totient : ℝ))) ≤
        (A * P ^ η) ^ 2 * ((Nat.gcd (q / r) n : ℝ) / (q / r).totient) := by
    obtain ⟨hq1, hqP, hd⟩ := hmem q hq
    let g := Nat.gcd n q
    let k := q / r
    let u := q / g
    have hk := hquot q hq
    have hqk : r * k = q := Nat.mul_div_cancel' hd
    have hgdiv : g ∣ q := Nat.gcd_dvd_right n q
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_right n hq1
    have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd hq1 hgdiv) hgpos
    have huP : (u : ℝ) ≤ P := (Nat.cast_le.mpr (Nat.div_le_self q g)).trans hqP
    have hgu : g * u = q := Nat.mul_div_cancel' hgdiv
    have hgg : g = Nat.gcd k n := by
      change Nat.gcd n q = Nat.gcd k n
      rw [← hqk, Nat.Coprime.gcd_mul_left_cancel_right k hc.symm, Nat.gcd_comm]
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have heq : (u : ℝ) * g / k = r := by
      apply (div_eq_iff hkR.ne').2
      rw [mul_comm (u : ℝ)]
      exact_mod_cast hgu.trans hqk.symm
    change (r : ℝ) * ((q : ℝ) / ((q.totient : ℝ) * (u.totient : ℝ))) ≤ _
    calc
      _ = ((q : ℝ) / q.totient) * ((u : ℝ) / u.totient) * ((g : ℝ) / k) := by
        rw [← heq]
        have hqφ : (q.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq1).ne'
        have huφ : (u.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hu).ne'
        field_simp
      _ ≤ (A * P ^ η) ^ 2 * ((g : ℝ) / k) := by
        rw [pow_two]
        gcongr
        · exact hratio q hq1 hqP
        · exact hratio u hu huP
      _ ≤ _ := by
        rw [hgg]
        gcongr
        exact_mod_cast Nat.totient_le k
  have hs : (∑ k ∈ Icc 1 ⌊P⌋₊, (1 : ℝ) / k.totient) ≤ A * (1 + 1 / η) * (P ^ η) ^ 2 := by
    have hH : (∑ k ∈ Icc 1 ⌊P⌋₊, (k : ℝ)⁻¹) ≤ (1 + 1 / η) * P ^ η := by
      have h := harmonic_floor_le_one_add_log P hP1
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
      exact h.trans (by linarith only [hpower, Real.log_le_rpow_div hP0 hη,
        show P ^ η / η = (1 / η) * P ^ η by ring])
    calc
      _ ≤ ∑ k ∈ Icc 1 ⌊P⌋₊, (A * P ^ η) * (k : ℝ)⁻¹ := by
        refine sum_le_sum fun k hk => ?_
        have hk1 := (mem_Icc.mp hk).1
        have hkP := (Nat.cast_le.mpr (mem_Icc.mp hk).2).trans (Nat.floor_le hP0)
        have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk1)
        calc
          _ = ((k : ℝ) / k.totient) * (k : ℝ)⁻¹ := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (hratio k hk1 hkP) (by positivity)
      _ = (A * P ^ η) * ∑ k ∈ Icc 1 ⌊P⌋₊, (k : ℝ)⁻¹ := (mul_sum _ _ _).symm
      _ ≤ (A * P ^ η) * ((1 + 1 / η) * P ^ η) := mul_le_mul_of_nonneg_left hH (by positivity)
      _ = _ := by ring
  rw [mul_sum]
  calc
    _ ≤ ∑ q ∈ S, (A * P ^ η) ^ 2 * ((Nat.gcd (q / r) n : ℝ) / (q / r).totient) := sum_le_sum hterm
    _ = (A * P ^ η) ^ 2 * ∑ k ∈ S.image (fun q => q / r), (Nat.gcd k n : ℝ) / k.totient := by
      rw [mul_sum, sum_image hinj]
    _ ≤ (A * P ^ η) ^ 2 * ∑ k ∈ Icc 1 ⌊P⌋₊, (Nat.gcd k n : ℝ) / k.totient :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) (sq_nonneg _)
    _ ≤ (A * P ^ η) ^ 2 * ((n.divisors.card : ℝ) * (A * (1 + 1 / η) * (P ^ η) ^ 2)) :=
      mul_le_mul_of_nonneg_left
        ((LeanLab.ExceptionalSet.PintzAlthofer2026Gcd.sum_gcd_div_totient_le n ⌊P⌋₊ hn).trans
          (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))) (sq_nonneg _)
    _ = A ^ 3 * (1 + 1 / η) * n.divisors.card * (P ^ η) ^ (4 : ℕ) := by ring
    _ = _ := by
      rw [← Real.rpow_mul_natCast hP0, show η * ((4 : ℕ) : ℝ) = ε by norm_num [η]]


open LeanLab.ExceptionalSet.Feed1122DivisorEnvelope

private theorem totient_pair_le (A η : ℝ) (hA : 0 ≤ A) (hη : 0 ≤ η)
    (hφ : ∀ q : ℕ, 0 < q → (q : ℝ) / q.totient ≤ A * (q : ℝ) ^ η)
    (n q : ℕ) (hq : 0 < q) :
    1 / ((q.totient : ℝ) * ((q / Nat.gcd n q).totient : ℝ)) ≤
      A ^ 2 * (Nat.gcd n q : ℝ) * (q : ℝ) ^ (2 * η - 2) := by
  set g := Nat.gcd n q
  set u := q / g
  have hgt : 0 < g := Nat.gcd_pos_of_pos_right n hq
  have hgd : g ∣ q := Nat.gcd_dvd_right n q
  have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd hq hgd) hgt
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hgq : (u : ℝ) * (g : ℝ) = q := by exact_mod_cast Nat.div_mul_cancel hgd
  have hΦq : (q.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq).ne'
  have hΦu : (u.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hu).ne'
  have hφu : (u : ℝ) / u.totient ≤ A * (q : ℝ) ^ η := by
    refine (hφ u hu).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hη) hA)
    exact_mod_cast Nat.div_le_self q g
  calc
    _ = ((q : ℝ) / q.totient) * ((u : ℝ) / u.totient) * ((g : ℝ) / (q : ℝ) ^ 2) := by
      rw [← hgq]
      field_simp
    _ ≤ (A * (q : ℝ) ^ η) * (A * (q : ℝ) ^ η) * ((g : ℝ) / (q : ℝ) ^ 2) := by
      gcongr
      exact hφ q hq
    _ = A ^ 2 * (g : ℝ) * (((q : ℝ) ^ η * (q : ℝ) ^ η) / (q : ℝ) ^ 2) := by ring
    _ = _ := by
      rw [← Real.rpow_add hqR, ← Real.rpow_two (q : ℝ), ← Real.rpow_sub hqR]
      congr 1
      ring

private theorem sum_gcd_tail_le (P : ℝ) (hP : 0 < P) (r n Q : ℕ) (hr : 1 ≤ r)
    (hn : 1 ≤ n) (hc : n.Coprime r) :
    ∑ q ∈ (Icc 1 Q).filter (fun q => r ∣ q ∧ P < (q : ℝ)),
        (Nat.gcd n q : ℝ) * (q : ℝ) ^ (-(7 : ℝ) / 4) ≤
      (n.divisors.card : ℝ) * (3 * P ^ (-(3 : ℝ) / 4) / r) := by
  classical
  set T := (Icc 1 Q).filter (fun q => r ∣ q ∧ P < (q : ℝ))
  let w (q : ℕ) := (q : ℝ) ^ (-(7 : ℝ) / 4)
  have hTs := sum_gcd_mul_le n r hn hc T (fun q hq => (mem_filter.mp hq).2.1) w (fun q => by dsimp [w]; positivity)
  refine hTs.trans ?_
  calc
    _ ≤ ∑ _d ∈ n.divisors, 3 * P ^ (-(3 : ℝ) / 4) / r := ?_
    _ = _ := by rw [sum_const, nsmul_eq_mul]
  refine sum_le_sum fun d hd => ?_
  let a := d * r
  have hd1 := Nat.pos_of_mem_divisors hd
  have ha1 : 1 ≤ a := Nat.mul_pos hd1 hr
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hsub : T.filter (fun q => d * r ∣ q) ⊆ (Icc 1 Q).filter (fun q : ℕ => a ∣ q ∧ P < (q : ℝ)) := by
    intro q hq
    simp only [T, mem_filter] at hq ⊢
    exact ⟨hq.1.1, hq.2, hq.1.2.2⟩
  have he : ∑ j ∈ (Icc 1 Q).filter (fun j : ℕ => P < ((a * j : ℕ) : ℝ)), w (a * j) =
      (a : ℝ) ^ (-(7 : ℝ) / 4) * ∑ j ∈ (Icc 1 Q).filter (fun j : ℕ => P / a < (j : ℝ)), w j := by
    rw [mul_sum]
    refine sum_congr ?_ (fun j _ => ?_)
    · apply filter_congr
      intro j _
      rw [Nat.cast_mul, div_lt_iff₀ ha0, mul_comm]
    · dsimp [w]
      rw [Nat.cast_mul, Real.mul_rpow ha0.le (Nat.cast_nonneg j)]
  have hcoll : (a : ℝ) ^ (-(7 : ℝ) / 4) * (3 * (P / a) ^ (-(3 : ℝ) / 4)) =
      3 * P ^ (-(3 : ℝ) / 4) / a := by
    rw [Real.div_rpow hP.le ha0.le]
    have he' : (a : ℝ) ^ (-(7 : ℝ) / 4) = (a : ℝ) ^ (-(3 : ℝ) / 4) * (a : ℝ) ^ (-1 : ℝ) := by
      rw [← Real.rpow_add ha0]
      norm_num
    rw [he', Real.rpow_neg_one]
    have ha3 : (a : ℝ) ^ (-(3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos ha0 _).ne'
    field_simp
  have hbound : ∑ q ∈ T.filter (fun q => d * r ∣ q), w q ≤ 3 * P ^ (-(3 : ℝ) / 4) / a := by
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp [w]; positivity)).trans ?_
    refine (sum_filter_dvd_le a Q ha1 (fun q : ℕ => P < (q : ℝ)) w (fun q => by dsimp [w]; positivity)).trans ?_
    rw [he, ← hcoll]
    exact mul_le_mul_of_nonneg_left (sum_filter_gt_rpow_le (P / a) (by positivity) Q) (by positivity)
  refine (mul_le_mul_of_nonneg_left hbound hd0.le).trans_eq ?_
  dsimp [a]
  push_cast
  field_simp

/-- P0082 page 359 display 15. The infinite coprime divisor envelope
has one divisor factor and any positive power loss in the cutoff. -/
theorem leaf_divisorError_tail_proved731 :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (r : ℕ) (P : ℝ) (m : ℤ), 2 ≤ P → 1 ≤ r → (r : ℝ) ≤ P → 1 ≤ m → Int.gcd m r = 1 →
        (r : ℝ) * ∑' q : ℕ, (if P < (q : ℝ) ∧ r ∣ q then
            1 / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ)) else 0)
          ≤ C * (m.toNat.divisors.card : ℝ) * P ^ (ε - 1) := by
  classical
  intro ε hε
  let η := min (ε / 2) ((1 : ℝ) / 8)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη₀ : 2 * η ≤ ε := by linarith [min_le_left (ε / 2) ((1 : ℝ) / 8)]
  have hη₁ : 2 * η - 1 / 4 ≤ 0 := by linarith [min_le_right (ε / 2) ((1 : ℝ) / 8)]
  obtain ⟨A, hA, htot⟩ :=
    LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwModelNegative.leaf_totient_lower_proved731 η hη
  have hφ (q : ℕ) (hq : 0 < q) : (q : ℝ) / q.totient ≤ A * (q : ℝ) ^ η := by
    apply (div_le_iff₀ (show 0 < (q.totient : ℝ) by exact_mod_cast Nat.totient_pos.mpr hq)).2
    exact (htot q hq).trans_eq (by ring)
  have hA1 : 1 ≤ A := by simpa using hφ 1 (by norm_num)
  have hApos : 0 < A := by linarith
  refine ⟨3 * A ^ 2, by positivity, ?_⟩
  intro r P m hP hr _ hm hmr
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
  have hn : 1 ≤ n := by exact_mod_cast hm
  have hc : n.Coprime r := by simpa [Int.gcd, Nat.Coprime] using hmr
  simp only [Int.toNat_natCast, Int.gcd, Int.natAbs_natCast]
  have hP₀ : 0 < P := by linarith
  have hP₁ : 1 ≤ P := by linarith
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast hr
  let V := 3 * A ^ 2 * (n.divisors.card : ℝ) * P ^ (2 * η - 1)
  have hterm (q : ℕ) (hq : P < (q : ℝ)) :
      1 / ((q.totient : ℝ) * ((q / Nat.gcd n q).totient : ℝ)) ≤
        (A ^ 2 * P ^ (2 * η - 1 / 4)) * ((Nat.gcd n q : ℝ) * (q : ℝ) ^ (-(7 : ℝ) / 4)) := by
    have hqR := hP₀.trans hq
    have hq₀ : 0 < q := by exact_mod_cast hqR
    refine (totient_pair_le A η hA hη.le hφ n q hq₀).trans ?_
    have he : (q : ℝ) ^ (2 * η - 2) = (q : ℝ) ^ (2 * η - 1 / 4) * (q : ℝ) ^ (-(7 : ℝ) / 4) := by
      rw [← Real.rpow_add hqR]
      congr 1
      ring
    rw [he]
    calc
      _ ≤ A ^ 2 * (Nat.gcd n q : ℝ) * (P ^ (2 * η - 1 / 4) * (q : ℝ) ^ (-(7 : ℝ) / 4)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hP₀ hq.le hη₁) (by positivity))
          (by positivity)
      _ = _ := by ring
  have hpartial (Q : ℕ) :
      ∑ q ∈ (Icc 1 Q).filter (fun q => r ∣ q ∧ P < (q : ℝ)),
        1 / ((q.totient : ℝ) * ((q / Nat.gcd n q).totient : ℝ)) ≤ V / r := by
    refine (sum_le_sum fun q hq => hterm q (mem_filter.mp hq).2.2).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_gcd_tail_le P hP₀ r n Q hr hn hc) (by positivity)).trans_eq ?_
    dsimp [V]
    have he : P ^ (2 * η - 1 / 4) * P ^ (-(3 : ℝ) / 4) = P ^ (2 * η - 1) := by
      rw [← Real.rpow_add hP₀]
      congr 1
      ring
    rw [← he]
    ring
  have htotal : (∑' q : ℕ, if P < (q : ℝ) ∧ r ∣ q then
      1 / ((q.totient : ℝ) * ((q / Nat.gcd n q).totient : ℝ)) else 0) ≤ V / r := by
    refine Real.tsum_le_of_sum_le (fun q => by split_ifs <;> positivity) (fun s => ?_)
    rw [← sum_filter]
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)).trans (hpartial (s.sup id))
    intro q hq
    obtain ⟨hqs, hPq, hrq⟩ := mem_filter.mp hq
    have hq0 : (0 : ℝ) < q := hP₀.trans hPq
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by exact_mod_cast hq0, le_sup (f := id) hqs⟩, hrq, hPq⟩
  calc
    _ ≤ (r : ℝ) * (V / r) := mul_le_mul_of_nonneg_left htotal hr₀.le
    _ = V := by field_simp
    _ ≤ _ := by
      dsimp [V]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP₁ (by linarith)) (by positivity)


/-- P0082 page 359 displays 14 and 15. The sum of the coprime finite
and infinite envelopes obeys the original divisor bound. -/
theorem leaf_divisorError_tau_bound_proved731 :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (r : ℕ) (P : ℝ) (m : ℤ), 2 ≤ P → 1 ≤ r → (r : ℝ) ≤ P → 1 ≤ m → Int.gcd m r = 1 →
        LeanLab.ExceptionalSet.UpJ200.Decomp527a.divisorError r P m ≤
          C * (m.toNat.divisors.card : ℝ) * P ^ (ε - 1) := by
  intro ε hε
  obtain ⟨C₁, hC₁, hfin⟩ := leaf_divisorError_finite_proved731 ε hε
  obtain ⟨C₂, hC₂, htail⟩ := leaf_divisorError_tail_proved731 ε hε
  refine ⟨C₁ + C₂, by positivity, fun r P m hP hr hrP hm hg => ?_⟩
  have hP₀ : 0 < P := by linarith
  let S := (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q)
  let F := ∑ q ∈ S, (q : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ))
  have hf : (r : ℝ) / P * F ≤ C₁ * (m.toNat.divisors.card : ℝ) * P ^ (ε - 1) := by
    calc
      _ = ((r : ℝ) * F) / P := by ring
      _ ≤ (C₁ * (m.toNat.divisors.card : ℝ) * P ^ ε) / P :=
        div_le_div_of_nonneg_right (hfin r P m hP hr hrP hm hg) hP₀.le
      _ = _ := by rw [Real.rpow_sub_one hP₀.ne', mul_div_assoc]
  unfold LeanLab.ExceptionalSet.UpJ200.Decomp527a.divisorError
  exact (add_le_add hf (htail r P m hP hr hrP hm hg)).trans_eq (by ring)

end LeanLab.ExceptionalSet.UpJ200.Decomp559b

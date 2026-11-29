import LeanLab.ExceptionalSet.Totient465

/-!
Pointwise estimates for the positive divisor envelopes of Brüdern and Perelli,
page 359, displays 14 and 15. AI wrote this Lean code. Goldbach is open.
-/
namespace LeanLab.ExceptionalSet.Supply465

open Finset Real Filter

/-- A power bound for the truncated first moment of a nonnegative weight
bounds its tail. The constant is the sum of the bounds for the dyadic blocks. -/
theorem tail_of_truncated_first_moment (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (C s : ℝ) (hC : 0 ≤ C) (hs : s < 1)
    (hfront : ∀ Y : ℝ, 1 ≤ Y →
      ∑ q ∈ Icc 1 ⌊Y⌋₊, (q : ℝ) * w q ≤ C * Y ^ s)
    (P : ℝ) (hP : 1 ≤ P) :
    (∑' q : ℕ, if P < (q : ℝ) then w q else 0) ≤
      C * 2 ^ s / (1 - 2 ^ (s - 1)) * P ^ (s - 1) := by
  let K := C * 2 ^ s / (1 - 2 ^ (s - 1))
  have hratio := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (sub_neg.mpr hs)
  have hK : 0 ≤ K := div_nonneg (mul_nonneg hC (by positivity)) (sub_nonneg.mpr hratio.le)
  have hrec : C * 2 ^ s + K * 2 ^ (s - 1) = K := by
    have he : K * (1 - 2 ^ (s - 1)) = C * 2 ^ s :=
      div_mul_cancel₀ _ (sub_pos.mpr hratio).ne'
    linarith
  have blocks (k : ℕ) (x : ℝ) (hx : 1 ≤ x) :
      ∑ q ∈ Ioc ⌊x⌋₊ ⌊2 ^ k * x⌋₊, w q ≤ K * x ^ (s - 1) := by
    induction k generalizing x with
    | zero =>
      simpa using mul_nonneg hK (Real.rpow_nonneg (by linarith : 0 ≤ x) (s - 1))
    | succ k ih =>
      have hx0 : 0 < x := by linarith
      have hx2 : 1 ≤ 2 * x := by linarith
      have hleft := Nat.floor_mono (show x ≤ 2 * x by linarith)
      have hright := Nat.floor_mono (show 2 * x ≤ (2 : ℝ)^k * (2 * x) from
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
      rw [pow_succ, mul_assoc, ← sum_Ioc_consecutive w hleft hright]
      have hblock : x * (∑ q ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊, w q) ≤ C * (2*x) ^ s := by
        rw [mul_sum]
        refine le_trans (sum_le_sum (g := fun q : ℕ => (q : ℝ) * w q) ?_) ?_
        · intro q hq
          exact mul_le_mul_of_nonneg_right ((Nat.floor_lt hx0.le).mp (mem_Ioc.mp hq).1).le (hw q)
        · refine le_trans (sum_le_sum_of_subset_of_nonneg (t := Icc 1 ⌊2*x⌋₊) ?_
            (fun q _ _ => mul_nonneg (Nat.cast_nonneg _) (hw _))) (hfront _ hx2)
          intro q hq
          obtain ⟨hl, hu⟩ := mem_Ioc.mp hq
          exact mem_Icc.mpr ⟨by omega, hu⟩
      have hfirst : (∑ q ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊, w q) ≤ C * 2 ^ s * x ^ (s-1) := by
        calc
          _ ≤ C * (2*x) ^ s / x := (le_div_iff₀ hx0).mpr (by simpa [mul_comm x] using hblock)
          _ = _ := by rw [Real.mul_rpow (by norm_num) hx0.le, Real.rpow_sub_one hx0.ne']; ring
      calc
        _ ≤ C * 2 ^ s * x ^ (s-1) + K * (2*x) ^ (s-1) := add_le_add hfirst (ih _ hx2)
        _ = (C * 2 ^ s + K * 2 ^ (s-1)) * x ^ (s-1) := by rw [Real.mul_rpow (by norm_num) hx0.le]; ring
        _ = _ := by rw [hrec]
  apply Real.tsum_le_of_sum_range_le (fun q => by split_ifs <;> simp [hw])
  intro M
  rw [← sum_filter]
  apply le_trans (sum_le_sum_of_subset_of_nonneg (t := Ioc ⌊P⌋₊ ⌊(2:ℝ)^M * P⌋₊) ?_
    (fun q _ _ => hw q)) (blocks M P hP)
  intro q hq
  obtain ⟨hr, hl⟩ := mem_filter.mp hq
  refine mem_Ioc.mpr ⟨(Nat.floor_lt (by linarith)).mpr hl, Nat.le_floor ?_⟩
  have hM : (M : ℝ) ≤ (2 : ℝ)^M := by exact_mod_cast (Nat.lt_two_pow_self (n := M)).le
  exact (Nat.cast_le.mpr (mem_range.mp hr).le).trans
    (hM.trans (le_mul_of_one_le_right (by positivity) hP))

/-- Display 14 before division by the cutoff. The common divisor is retained
for arbitrary moduli. For coprime frequencies the bound is uniform in the modulus. -/
theorem truncated_envelope_gcd_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (P : ℝ) (m : ℤ), 1 ≤ r → 1 ≤ P → m ≠ 0 →
      (r : ℝ) * ∑ q ∈ (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q),
          (q : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ)) ≤
        C * Int.gcd m r * m.natAbs.divisors.card * (1 + log P) ^ 3 := by
  classical
  obtain ⟨B, hB, hratio⟩ := totient_ratio_log
  refine ⟨B ^ 2, sq_pos_of_pos hB, ?_⟩
  intro r P m hr hP hm
  let Q := ⌊P⌋₊
  let S := (Icc 1 Q).filter (fun q => r ∣ q)
  let H := 1 + log P
  let g := Int.gcd m r
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hP0 : 0 < P := by linarith
  have hQ : 1 ≤ Q := Nat.le_floor (by simpa using hP)
  have hQP : (Q : ℝ) ≤ P := Nat.floor_le hP0.le
  have hHQ : 1 + log Q ≤ H :=
    add_le_add le_rfl (Real.log_le_log (by exact_mod_cast (show 0 < Q by omega)) hQP)
  have hH : 0 ≤ H := by dsimp [H]; linarith [Real.log_nonneg hP]
  have hm0 := Int.natAbs_ne_zero.mpr hm
  have hφ (n : ℕ) (hn : 1 ≤ n) (hnQ : n ≤ Q) : (n : ℝ) / n.totient ≤ B * H := by
    apply (hratio n hn).trans
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) ((Nat.cast_le.mpr hnQ).trans hQP))) hB.le
  have hgroup (q : ℕ) (hq : q ∈ S) :
      (Int.gcd m q : ℝ) * (q : ℝ)⁻¹ ≤
        ∑ d ∈ m.natAbs.divisors, if Nat.lcm d r ∣ q then (d : ℝ) * (q : ℝ)⁻¹ else 0 := by
    let d := Nat.gcd m.natAbs q
    have hd : d ∈ m.natAbs.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hm0⟩
    have hl : Nat.lcm d r ∣ q := Nat.lcm_dvd (Nat.gcd_dvd_right _ _) (mem_filter.mp hq).2
    have hs := single_le_sum (f := fun d : ℕ =>
      if Nat.lcm d r ∣ q then (d : ℝ) * (q : ℝ)⁻¹ else 0)
      (fun d _ => by split_ifs <;> positivity) hd
    simpa only [hl, ↓reduceIte, Int.gcd_def, Int.natAbs_natCast, d] using hs
  have hinner (d : ℕ) (hd : d ∈ m.natAbs.divisors) :
      (r : ℝ) * (d * ∑ q ∈ S.filter (fun q => Nat.lcm d r ∣ q), (q : ℝ)⁻¹) ≤ g * H := by
    have hd0 := Nat.pos_of_mem_divisors hd
    have hl0 : 0 < Nat.lcm d r := Nat.lcm_pos hd0 hr
    have hsub : S.filter (fun q => Nat.lcm d r ∣ q) ⊆ (Icc 1 Q).filter (fun q => Nat.lcm d r ∣ q) :=
      fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
    have hinv := (sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => (q : ℝ)⁻¹) hsub
      (fun _ _ _ => by positivity)).trans (sum_inverse_multiples Q _ hQ hl0)
    have hprod : (d : ℝ) * r = Nat.gcd d r * (Nat.lcm d r : ℝ) := by
      exact_mod_cast (Nat.gcd_mul_lcm d r).symm
    have hgd : Nat.gcd d r ∣ g := Nat.dvd_gcd
      ((Nat.gcd_dvd_left d r).trans (Nat.mem_divisors.mp hd).1) (Nat.gcd_dvd_right d r)
    have hg : Nat.gcd d r ≤ g := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right m.natAbs hr) hgd
    have hlR : (0 : ℝ) < Nat.lcm d r := by exact_mod_cast hl0
    calc
      _ ≤ (d * (r : ℝ)) * (H / Nat.lcm d r) := by
        rw [mul_left_comm, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hinv.trans (div_le_div_of_nonneg_right hHQ hlR.le)) (by positivity)
      _ = (Nat.gcd d r : ℝ) * H := by rw [hprod]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hg) hH
  have hsum : (r : ℝ) * (∑ q ∈ S, (Int.gcd m q : ℝ) * (q : ℝ)⁻¹) ≤
      (m.natAbs.divisors.card : ℝ) * (g * H) := by
    apply (mul_le_mul_of_nonneg_left (sum_le_sum hgroup) hr0.le).trans
    rw [sum_comm, mul_sum]
    refine (sum_le_sum (g := fun _ => (g : ℝ) * H) ?_).trans_eq (by rw [sum_const, nsmul_eq_mul])
    intro d hd
    have he : (∑ q ∈ S, if Nat.lcm d r ∣ q then (d : ℝ) * (q : ℝ)⁻¹ else 0) =
        d * ∑ q ∈ S.filter (fun q => Nat.lcm d r ∣ q), (q : ℝ)⁻¹ := by
      rw [← sum_filter, mul_sum]
    rw [he]
    exact hinner d hd
  have hterm (q : ℕ) (hq : q ∈ S) :
      (q : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ)) ≤
        (B * H) ^ 2 * ((Int.gcd m q : ℝ) * (q : ℝ)⁻¹) := by
    obtain ⟨h1, h2⟩ := mem_Icc.mp (mem_filter.mp hq).1
    simpa only [div_eq_mul_inv, mul_assoc] using
      totient_kernel_le Q q h1 h2 m (B * H) (mul_nonneg hB.le hH) hφ
  calc
    _ ≤ (r : ℝ) * ∑ q ∈ S, (B * H) ^ 2 * ((Int.gcd m q : ℝ) * (q : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hterm) hr0.le
    _ = (B * H) ^ 2 * ((r : ℝ) * ∑ q ∈ S, (Int.gcd m q : ℝ) * (q : ℝ)⁻¹) := by
      rw [← mul_sum, mul_left_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = _ := by change _ = B ^ 2 * (g : ℝ) * _ * H ^ 3; ring

/-- Displays 14 and 15 with an arbitrary power loss. The same constant
works in both estimates. It is independent of the modulus and the frequency. -/
theorem divisor_envelopes_power_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (P : ℝ) (m : ℤ), 1 ≤ r → 1 ≤ P → m ≠ 0 →
      (r : ℝ) * ∑ q ∈ (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q),
        (q : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ)) ≤
          C * Int.gcd m r * m.natAbs.divisors.card * P ^ ε ∧
      (r : ℝ) * ∑' q : ℕ, (if P < (q : ℝ) ∧ r ∣ q then
        1 / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ)) else 0) ≤
          C * Int.gcd m r * m.natAbs.divisors.card * P ^ (ε - 1) := by
  obtain ⟨B, hB, hbound⟩ := truncated_envelope_gcd_bound
  let s := min ε (1/2 : ℝ)
  have hs : 0 < s := lt_min hε (by norm_num)
  have hs1 : s < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hse : s ≤ ε := min_le_left _ _
  let L := (1 + 1 / (s / 3)) ^ 3
  let D : ℝ := (2 : ℝ) ^ s / (1 - 2 ^ (s - 1))
  have hL : 0 < L := by dsimp [L]; positivity
  have hD : 0 < D := div_pos (by positivity)
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hs1)))
  refine ⟨B * L * max 1 D, by positivity, ?_⟩
  intro r P m hr hP hm
  let G : ℝ := Int.gcd m r
  let T : ℝ := m.natAbs.divisors.card
  have hG : 0 ≤ G := Nat.cast_nonneg _
  have hT : 0 ≤ T := Nat.cast_nonneg _
  let w (q : ℕ) : ℝ := if r ∣ q then
    (r : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ)) else 0
  have hw (q) : 0 ≤ w q := by dsimp [w]; split_ifs <;> positivity
  have hident (Y : ℝ) :
      (∑ q ∈ Icc 1 ⌊Y⌋₊, (q : ℝ) * w q) =
        (r : ℝ) * ∑ q ∈ (Icc 1 ⌊Y⌋₊).filter (fun q => r ∣ q),
          (q : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ)) := by
    rw [mul_sum, sum_filter]
    apply sum_congr rfl
    intro q _
    dsimp [w]
    split_ifs <;> ring
  have hfront (Y : ℝ) (hY : 1 ≤ Y) :
      (∑ q ∈ Icc 1 ⌊Y⌋₊, (q : ℝ) * w q) ≤ (B * L * G * T) * Y ^ s := by
    rw [hident]
    apply (hbound r Y m hr hY hm).trans
    have hY0 : 0 ≤ Y := by linarith
    have hpow := Real.one_le_rpow hY (by positivity : 0 ≤ s/3)
    have hlog := Real.log_le_rpow_div hY0 (by positivity : 0 < s/3)
    have hlog' : 1 + log Y ≤ (1 + 1/(s/3)) * Y ^ (s/3) := by
      calc
        _ ≤ Y ^ (s/3) + Y ^ (s/3) / (s/3) := add_le_add hpow hlog
        _ = _ := by ring
    have hcube := pow_le_pow_left₀ (by linarith [Real.log_nonneg hY]) hlog' 3
    rw [mul_pow, ← Real.rpow_mul_natCast hY0] at hcube
    have he : (s / 3) * (3 : ℕ) = s := by push_cast; ring
    rw [he] at hcube
    change B * G * T * (1 + log Y) ^ 3 ≤ _
    calc
      _ ≤ B * G * T * (L * Y ^ s) := mul_le_mul_of_nonneg_left hcube (by positivity)
      _ = _ := by ring
  constructor
  · rw [← hident]
    refine (hfront P hP).trans ?_
    change _ ≤ B * L * max 1 D * G * T * P ^ ε
    have hle : B * L ≤ B * L * max 1 D :=
      le_mul_of_one_le_right (by positivity) (le_max_left _ _)
    gcongr
  · have ht := tail_of_truncated_first_moment w hw (B*L*G*T) s (by positivity) hs1 hfront P hP
    have heq : (∑' q : ℕ, if P < (q : ℝ) then w q else 0) =
        (r : ℝ) * ∑' q : ℕ, (if P < (q : ℝ) ∧ r ∣ q then
          1 / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ)) else 0) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro q
      by_cases hq : P < (q : ℝ) <;> by_cases hd : r ∣ q <;> simp [w, hq, hd, div_eq_mul_inv]
    rw [← heq]
    apply ht.trans
    calc
      _ = B * L * D * G * T * P ^ (s-1) := by dsimp [D]; ring
      _ ≤ B * L * max 1 D * G * T * P ^ (ε-1) := by
        gcongr
        exact le_max_right _ _

/-- The elementary totient input from page 360, in the power form used by
the off window model. This includes modulus one. -/
theorem totient_power_lower (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ C * (q.totient : ℝ) * (q : ℝ) ^ η := by
  obtain ⟨B, hB, hratio⟩ := totient_ratio_log
  refine ⟨B * (1 + 1/η), by positivity, ?_⟩
  intro q hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hp := Real.one_le_rpow hq1 hη.le
  have hl := Real.log_le_rpow_div (Nat.cast_nonneg q) hη
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have h : (q : ℝ) / q.totient ≤ B * (1 + 1/η) * (q : ℝ) ^ η := by
    calc
      _ ≤ B * (1 + log q) := hratio q hq
      _ ≤ B * ((q : ℝ) ^ η + (q : ℝ) ^ η / η) := mul_le_mul_of_nonneg_left (add_le_add hp hl) hB.le
      _ = _ := by ring
  calc
    _ ≤ _ := (div_le_iff₀ hφ).mp h
    _ = _ := by ring

end LeanLab.ExceptionalSet.Supply465

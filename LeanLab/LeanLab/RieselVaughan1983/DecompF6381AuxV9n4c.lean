import Mathlib
import LeanLab.RieselVaughan1983.Lemma1Large

namespace LeanLab.RieselVaughan1983.DecompF6381
open Real MeasureTheory Finset
noncomputable section

private lemma atanh_bounds_f758 (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1 / 3) (K : ℕ) : (∑ k ∈ Finset.range K, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * z ^ (2 * k + 1)) ≤ Real.log (1 + z) - Real.log (1 - z) ∧ Real.log (1 + z) - Real.log (1 - z) ≤ (∑ k ∈ Finset.range K, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * z ^ (2 * k + 1)) + 2 * z ^ (2 * K + 1) * (1 - z ^ 2)⁻¹ := by
  have hz1 : |z| < 1 := by rw [abs_of_nonneg hz]; linarith
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one hz1
  have hl := sum_le_hasSum (Finset.range K) (fun k _ => by positivity) hs
  refine ⟨hl, ?_⟩
  rw [← hasSum_nat_add_iff' K] at hs
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg z)
    (show z ^ 2 < 1 by nlinarith)).mul_left (2 * z ^ (2 * K + 1))
  have hu := hasSum_le
    (f := fun k => (2 : ℝ) * (1 / (2 * ((k + K : ℕ) : ℝ) + 1)) * z ^ (2 * (k + K) + 1))
    (g := fun k => 2 * z ^ (2 * K + 1) * (z ^ 2) ^ k)
    (fun k => by
      have hp : z ^ (2 * (k + K) + 1) = z ^ (2 * K + 1) * (z ^ 2) ^ k := by rw [← pow_mul, ← pow_add]; congr 1; omega
      have hk : (1 : ℝ) / (2 * ((k + K : ℕ) : ℝ) + 1) ≤ 1 := by
        have h0 : (0 : ℝ) ≤ ((k + K : ℕ) : ℝ) := Nat.cast_nonneg _
        have hpos : (0 : ℝ) < 2 * ((k + K : ℕ) : ℝ) + 1 := by linarith
        have h1 : (1 : ℝ) ≤ 2 * ((k + K : ℕ) : ℝ) + 1 := by linarith
        exact (div_le_one hpos).mpr h1
      have hnon : 0 ≤ 2 * z ^ (2 * K + 1) * (z ^ 2) ^ k :=
        mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hz _)) (pow_nonneg (sq_nonneg z) k)
      rw [hp]
      calc (2 : ℝ) * (1 / (2 * ((k + K : ℕ) : ℝ) + 1)) * (z ^ (2 * K + 1) * (z ^ 2) ^ k)
          = (1 / (2 * ((k + K : ℕ) : ℝ) + 1)) * (2 * z ^ (2 * K + 1) * (z ^ 2) ^ k) := by ring
        _ ≤ 1 * (2 * z ^ (2 * K + 1) * (z ^ 2) ^ k) :=
            mul_le_mul_of_nonneg_right hk hnon
        _ = 2 * z ^ (2 * K + 1) * (z ^ 2) ^ k := by ring) hs hg
  have hgeom : ∑' k : ℕ, 2 * z ^ (2 * K + 1) * (z ^ 2) ^ k = 2 * z ^ (2 * K + 1) * (1 - z ^ 2)⁻¹ := hg.tsum_eq
  linarith

private lemma log_two_bounds16_f758 : (((6931471805599453 / 10 ^ 16 : ℚ)) : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (((6931471805599454 / 10 ^ 16 : ℚ)) : ℝ) := by
  have h := atanh_bounds_f758 (1 / 3) (by norm_num) (by norm_num) 18
  have he : Real.log (1 + 1 / 3) - Real.log (1 - 1 / 3) = Real.log 2 := by rw [← Real.log_div (by norm_num) (by norm_num)]; congr 1; norm_num
  rw [he] at h
  have hQlo : ((6931471805599453 / 10 ^ 16 : ℚ) : ℝ) ≤ ∑ k ∈ Finset.range 18, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * (1 / 3 : ℝ) ^ (2 * k + 1) := by norm_num [Finset.sum_range_succ]
  have hQhi : (∑ k ∈ Finset.range 18, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * (1 / 3 : ℝ) ^ (2 * k + 1)) + 2 * (1 / 3 : ℝ) ^ (2 * 18 + 1) * (1 - (1 / 3 : ℝ) ^ 2)⁻¹ ≤ ((6931471805599454 / 10 ^ 16 : ℚ) : ℝ) := by norm_num [Finset.sum_range_succ]
  constructor
  · linarith [h.1, hQlo]
  · linarith [h.2, hQhi]

private lemma log_tight_f758 (m K : ℕ) (hm : 1 ≤ m) : ((Nat.log 2 m : ℝ) * ((6931471805599453 / 10 ^ 16 : ℚ) : ℝ) + (∑ k ∈ Finset.range K, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * (((m : ℝ) - (2 : ℝ) ^ Nat.log 2 m) / ((m : ℝ) + (2 : ℝ) ^ Nat.log 2 m)) ^ (2 * k + 1))) ≤ Real.log m ∧ Real.log m ≤ ((Nat.log 2 m : ℝ) * ((6931471805599454 / 10 ^ 16 : ℚ) : ℝ) + (∑ k ∈ Finset.range K, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * (((m : ℝ) - (2 : ℝ) ^ Nat.log 2 m) / ((m : ℝ) + (2 : ℝ) ^ Nat.log 2 m)) ^ (2 * k + 1)) + 2 * (1 / 3 : ℝ) ^ (2 * K + 1) * (1 - (1 / 3 : ℝ) ^ 2)⁻¹) := by
  set b := Nat.log 2 m
  set p : ℝ := (2 : ℝ) ^ b
  have hp : 0 < p := by dsimp [p]; positivity
  have hpm : p ≤ m := by dsimp [p, b]; exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0)
  have hmp : (m : ℝ) ≤ 2 * p := by
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
    have h' : (m : ℝ) < (2 : ℝ) ^ (Nat.log 2 m + 1) := by exact_mod_cast h
    simpa [pow_succ, p, b, mul_comm] using h'.le
  have hmc : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set z : ℝ := ((m : ℝ) - p) / ((m : ℝ) + p)
  have hz : 0 ≤ z := div_nonneg (by linarith) (by positivity)
  have hz' : z ≤ 1 / 3 := by dsimp [z]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨hl, hu⟩ := atanh_bounds_f758 z hz hz' K
  have heq : Real.log (1 + z) - Real.log (1 - z) = Real.log m - b * Real.log 2 := by
    have hmz : 0 < 1 - z := by linarith
    rw [← Real.log_div (by positivity) hmz.ne']
    have he : (1 + z) / (1 - z) = (m : ℝ) / p := by dsimp [z]; field_simp [hp.ne']; ring
    rw [he, Real.log_div hmc.ne' hp.ne']
    dsimp [p]; rw [Real.log_pow]
  have hlogm : Real.log m = b * Real.log 2 + (Real.log (1 + z) - Real.log (1 - z)) := by linarith
  have htail : 2 * z ^ (2 * K + 1) * (1 - z ^ 2)⁻¹ ≤ 2 * (1 / 3 : ℝ) ^ (2 * K + 1) * (1 - (1 / 3 : ℝ) ^ 2)⁻¹ := by
    have h1 : z ^ (2 * K + 1) ≤ (1 / 3 : ℝ) ^ (2 * K + 1) := pow_le_pow_left₀ hz hz' _
    have h2 : (1 - z ^ 2)⁻¹ ≤ (1 - (1 / 3 : ℝ) ^ 2)⁻¹ := by rw [inv_le_inv₀ (by nlinarith) (by norm_num)]; nlinarith
    calc 2 * z ^ (2 * K + 1) * (1 - z ^ 2)⁻¹
        ≤ 2 * (1 / 3 : ℝ) ^ (2 * K + 1) * (1 - z ^ 2)⁻¹ := by apply mul_le_mul_of_nonneg_right _ (by rw [inv_nonneg]; nlinarith); exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 2 * (1 / 3 : ℝ) ^ (2 * K + 1) * (1 - (1 / 3 : ℝ) ^ 2)⁻¹ := by apply mul_le_mul_of_nonneg_left h2 (by norm_num)
  obtain ⟨h2lo, h2hi⟩ := log_two_bounds16_f758
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hzdef : z = ((m : ℝ) - (2 : ℝ) ^ Nat.log 2 m) / ((m : ℝ) + (2 : ℝ) ^ Nat.log 2 m) := by simp [z, p, b]
  rw [hzdef]
  constructor
  · linarith [mul_le_mul_of_nonneg_left h2lo hb, hl]
  · linarith [mul_le_mul_of_nonneg_left h2hi hb, hu, htail]

private lemma log_tightQ_f758 (m K : ℕ) (hm : 1 ≤ m) : ((((Nat.log 2 m : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range K, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) / ((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m)) ^ (2 * k + 1)))) : ℚ) : ℝ) ≤ Real.log m ∧ Real.log m ≤ ((((Nat.log 2 m : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range K, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) / ((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m)) ^ (2 * k + 1))) + 2 * (1 / 3 : ℚ) ^ (2 * K + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) : ℚ) : ℝ) := by
  have h := log_tight_f758 m K hm
  have hterm (k : ℕ) : (((2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) / ((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m)) ^ (2 * k + 1)) : ℚ) : ℝ) = (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * (((m : ℝ) - (2 : ℝ) ^ Nat.log 2 m) / ((m : ℝ) + (2 : ℝ) ^ Nat.log 2 m)) ^ (2 * k + 1) := by push_cast; ring
  have hsum : (((∑ k ∈ Finset.range K, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) / ((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m)) ^ (2 * k + 1))) : ℚ) : ℝ) = ∑ k ∈ Finset.range K, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * (((m : ℝ) - (2 : ℝ) ^ Nat.log 2 m) / ((m : ℝ) + (2 : ℝ) ^ Nat.log 2 m)) ^ (2 * k + 1) := by rw [Rat.cast_sum]; exact Finset.sum_congr rfl (fun k _ => hterm k)
  have htail : ((2 * (1 / 3 : ℚ) ^ (2 * K + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹ : ℚ) : ℝ) = 2 * (1 / 3 : ℝ) ^ (2 * K + 1) * (1 - (1 / 3 : ℝ) ^ 2)⁻¹ := by push_cast; ring
  constructor
  · have e : ((((Nat.log 2 m : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range K, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) / ((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m)) ^ (2 * k + 1)))) : ℚ) : ℝ) = ((Nat.log 2 m : ℝ) * ((6931471805599453 / 10 ^ 16 : ℚ) : ℝ) + ∑ k ∈ Finset.range K, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * (((m : ℝ) - (2 : ℝ) ^ Nat.log 2 m) / ((m : ℝ) + (2 : ℝ) ^ Nat.log 2 m)) ^ (2 * k + 1)) := by
      have hcl : ((Nat.log 2 m : ℚ) : ℝ) = (Nat.log 2 m : ℝ) := by push_cast; ring
      rw [Rat.cast_add, Rat.cast_mul, hsum, hcl]
    rw [e]; exact h.1
  · have e : ((((Nat.log 2 m : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range K, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) / ((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m)) ^ (2 * k + 1))) + 2 * (1 / 3 : ℚ) ^ (2 * K + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) : ℚ) : ℝ) = ((Nat.log 2 m : ℝ) * ((6931471805599454 / 10 ^ 16 : ℚ) : ℝ) + ∑ k ∈ Finset.range K, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * (((m : ℝ) - (2 : ℝ) ^ Nat.log 2 m) / ((m : ℝ) + (2 : ℝ) ^ Nat.log 2 m)) ^ (2 * k + 1) + 2 * (1 / 3 : ℝ) ^ (2 * K + 1) * (1 - (1 / 3 : ℝ) ^ 2)⁻¹) := by
      have hcl : ((Nat.log 2 m : ℚ) : ℝ) = (Nat.log 2 m : ℝ) := by push_cast; ring
      rw [Rat.cast_add, Rat.cast_add, Rat.cast_mul, hsum, htail, hcl]
    rw [e]; exact h.2

private lemma rat_floor_le_cast_f758 (q : ℚ) : (((⌊q⌋ : ℤ)) : ℝ) ≤ (q : ℝ) := by have h : (((⌊q⌋ : ℤ)) : ℚ) ≤ q := Int.floor_le q; exact_mod_cast h

private lemma rat_lt_floor_add_one_cast_f758 (q : ℚ) : (q : ℝ) < (((⌊q⌋ : ℤ)) : ℝ) + 1 := by
  have h : q < (((⌊q⌋ : ℤ) + 1 : ℤ) : ℚ) := by push_cast; exact Int.lt_floor_add_one q
  have h2 : (q : ℝ) < ((((⌊q⌋ : ℤ) + 1 : ℤ)) : ℝ) := by exact_mod_cast h
  push_cast at h2 ⊢
  linarith

private lemma floor_lower_of_log_f758 (m : ℕ) (hm : 2 ≤ m) (q : ℚ) (hq : (q : ℝ) ≤ Real.log m) : (((⌊q * 10 ^ 15 / (m : ℚ) ^ 2⌋ : ℤ) : ℝ) / 10 ^ 15) ≤ Real.log m / (m : ℝ) ^ 2 := by
  have hfl := rat_floor_le_cast_f758 (q * 10 ^ 15 / (m : ℚ) ^ 2)
  have hm0 : (0 : ℝ) < (m : ℝ) ^ 2 := by
    have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  calc (((⌊q * 10 ^ 15 / (m : ℚ) ^ 2⌋ : ℤ) : ℝ) / 10 ^ 15)
      ≤ (((q * 10 ^ 15 / (m : ℚ) ^ 2 : ℚ) : ℝ) / 10 ^ 15) :=
        div_le_div_of_nonneg_right hfl (by norm_num)
    _ = (q : ℝ) / (m : ℝ) ^ 2 := by push_cast; field_simp
    _ ≤ Real.log m / (m : ℝ) ^ 2 := div_le_div_of_nonneg_right hq hm0.le

private lemma floor_upper_of_log_f758 (m : ℕ) (hm : 2 ≤ m) (q : ℚ) (hq : Real.log m ≤ (q : ℝ)) : Real.log m / (m : ℝ) ^ 2 ≤ ((((⌊q * 10 ^ 15 / (m : ℚ) ^ 2⌋ : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl := rat_lt_floor_add_one_cast_f758 (q * 10 ^ 15 / (m : ℚ) ^ 2)
  have hm0 : (0 : ℝ) < (m : ℝ) ^ 2 := by
    have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have h1 : Real.log m / (m : ℝ) ^ 2 ≤ (q : ℝ) / (m : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right hq hm0.le
  have h2 : (q : ℝ) / (m : ℝ) ^ 2 < ((((⌊q * 10 ^ 15 / (m : ℚ) ^ 2⌋ : ℤ) : ℝ) + 1) / 10 ^ 15) := by
    have heq : (q : ℝ) / (m : ℝ) ^ 2 = (((q * 10 ^ 15 / (m : ℚ) ^ 2 : ℚ) : ℝ)) / 10 ^ 15 := by push_cast; field_simp
    rw [heq]
    exact div_lt_div_of_pos_right hfl (by norm_num)
  linarith

private lemma b_bd_2_f758 : (173286795139986 : ℝ) / 10 ^ 15 ≤ Real.log (2 : ℝ) / (2 : ℝ) ^ 2 ∧ Real.log (2 : ℝ) / (2 : ℝ) ^ 2 ≤ ((173286795140650 : ℝ) + 1) / 10 ^ 15 := by
  have hLl : (6931471805599453 / 10000000000000000 : ℚ) = ((Nat.log 2 2 : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((2 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 2) / (((2 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 2)) ^ (2 * k + 1)) := by decide +kernel
  have hLu : (326275394865678988927780229 / 470715894135000000000000000 : ℚ) = ((Nat.log 2 2 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((2 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 2) / (((2 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 2)) ^ (2 * k + 1)) + 2 * (1 / 3 : ℚ) ^ (2 * 12 + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) := by decide +kernel
  have hl := (log_tightQ_f758 2 12 (by norm_num)).1
  have hu := (log_tightQ_f758 2 12 (by norm_num)).2
  rw [← hLl] at hl
  rw [← hLu] at hu
  have hfl : ⌊(6931471805599453 / 10000000000000000 : ℚ) * 10 ^ 15 / (((2 : ℕ) : ℚ) ^ 2)⌋ = (173286795139986 : ℤ) := by decide +kernel
  have hfu : ⌊(326275394865678988927780229 / 470715894135000000000000000 : ℚ) * 10 ^ 15 / (((2 : ℕ) : ℚ) ^ 2)⌋ = (173286795140650 : ℤ) := by decide +kernel
  have h1 := floor_lower_of_log_f758 2 (by norm_num) (6931471805599453 / 10000000000000000 : ℚ) hl
  have h2 := floor_upper_of_log_f758 2 (by norm_num) (326275394865678988927780229 / 470715894135000000000000000 : ℚ) hu
  rw [hfl] at h1
  rw [hfu] at h2
  constructor
  · simpa using h1
  · simpa using h2

private lemma b_bd_3_f758 : (122068032074234 : ℝ) / 10 ^ 15 ≤ Real.log (3 : ℝ) / (3 : ℝ) ^ 2 ∧ Real.log (3 : ℝ) / (3 : ℝ) ^ 2 ≤ ((122068032074529 : ℝ) + 1) / 10 ^ 15 := by
  have hLl : (57443570741305562429313837229 / 52287391406250000000000000000 : ℚ) = ((Nat.log 2 3 : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((3 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 3) / (((3 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 3)) ^ (2 * k + 1)) := by decide +kernel
  have hLu : (300440019598512603296355087819388483181 / 273472291086440930859375000000000000000 : ℚ) = ((Nat.log 2 3 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((3 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 3) / (((3 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 3)) ^ (2 * k + 1)) + 2 * (1 / 3 : ℚ) ^ (2 * 12 + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) := by decide +kernel
  have hl := (log_tightQ_f758 3 12 (by norm_num)).1
  have hu := (log_tightQ_f758 3 12 (by norm_num)).2
  rw [← hLl] at hl
  rw [← hLu] at hu
  have hfl : ⌊(57443570741305562429313837229 / 52287391406250000000000000000 : ℚ) * 10 ^ 15 / (((3 : ℕ) : ℚ) ^ 2)⌋ = (122068032074234 : ℤ) := by decide +kernel
  have hfu : ⌊(300440019598512603296355087819388483181 / 273472291086440930859375000000000000000 : ℚ) * 10 ^ 15 / (((3 : ℕ) : ℚ) ^ 2)⌋ = (122068032074529 : ℤ) := by decide +kernel
  have h1 := floor_lower_of_log_f758 3 (by norm_num) (57443570741305562429313837229 / 52287391406250000000000000000 : ℚ) hl
  have h2 := floor_upper_of_log_f758 3 (by norm_num) (300440019598512603296355087819388483181 / 273472291086440930859375000000000000000 : ℚ) hu
  rw [hfl] at h1
  rw [hfu] at h2
  constructor
  · simpa using h1
  · simpa using h2

private lemma b_bd_4_f758 : (86643397569993 : ℝ) / 10 ^ 15 ≤ Real.log (4 : ℝ) / (4 : ℝ) ^ 2 ∧ Real.log (4 : ℝ) / (4 : ℝ) ^ 2 ≤ ((86643397570159 : ℝ) + 1) / 10 ^ 15 := by
  have hLl : (6931471805599453 / 5000000000000000 : ℚ) = ((Nat.log 2 4 : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((4 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 4) / (((4 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 4)) ^ (2 * k + 1)) := by decide +kernel
  have hLu : (326275394865053988927780229 / 235357947067500000000000000 : ℚ) = ((Nat.log 2 4 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((4 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 4) / (((4 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 4)) ^ (2 * k + 1)) + 2 * (1 / 3 : ℚ) ^ (2 * 12 + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) := by decide +kernel
  have hl := (log_tightQ_f758 4 12 (by norm_num)).1
  have hu := (log_tightQ_f758 4 12 (by norm_num)).2
  rw [← hLl] at hl
  rw [← hLu] at hu
  have hfl : ⌊(6931471805599453 / 5000000000000000 : ℚ) * 10 ^ 15 / (((4 : ℕ) : ℚ) ^ 2)⌋ = (86643397569993 : ℤ) := by decide +kernel
  have hfu : ⌊(326275394865053988927780229 / 235357947067500000000000000 : ℚ) * 10 ^ 15 / (((4 : ℕ) : ℚ) ^ 2)⌋ = (86643397570159 : ℤ) := by decide +kernel
  have h1 := floor_lower_of_log_f758 4 (by norm_num) (6931471805599453 / 5000000000000000 : ℚ) hl
  have h2 := floor_upper_of_log_f758 4 (by norm_num) (326275394865053988927780229 / 235357947067500000000000000 : ℚ) hu
  rw [hfl] at h1
  rw [hfu] at h2
  constructor
  · simpa using h1
  · simpa using h2

private lemma b_bd_5_f758 : (64377516497364 : ℝ) / 10 ^ 15 ≤ Real.log (5 : ℝ) / (5 : ℝ) ^ 2 ∧ Real.log (5 : ℝ) / (5 : ℝ) ^ 2 ≤ ((64377516497470 : ℝ) + 1) / 10 ^ 15 := by
  have hLl : (530379078917426916785612516832138202915545073 / 329543050290946645361490987705000000000000000 : ℚ) = ((Nat.log 2 5 : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((5 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 5) / (((5 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 5)) ^ (2 * k + 1)) := by decide +kernel
  have hLu : (265189539459151047012849593000108637606871307 / 164771525145473322680745493852500000000000000 : ℚ) = ((Nat.log 2 5 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((5 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 5) / (((5 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 5)) ^ (2 * k + 1)) + 2 * (1 / 3 : ℚ) ^ (2 * 12 + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) := by decide +kernel
  have hl := (log_tightQ_f758 5 12 (by norm_num)).1
  have hu := (log_tightQ_f758 5 12 (by norm_num)).2
  rw [← hLl] at hl
  rw [← hLu] at hu
  have hfl : ⌊(530379078917426916785612516832138202915545073 / 329543050290946645361490987705000000000000000 : ℚ) * 10 ^ 15 / (((5 : ℕ) : ℚ) ^ 2)⌋ = (64377516497364 : ℤ) := by decide +kernel
  have hfu : ⌊(265189539459151047012849593000108637606871307 / 164771525145473322680745493852500000000000000 : ℚ) * 10 ^ 15 / (((5 : ℕ) : ℚ) ^ 2)⌋ = (64377516497470 : ℤ) := by decide +kernel
  have h1 := floor_lower_of_log_f758 5 (by norm_num) (530379078917426916785612516832138202915545073 / 329543050290946645361490987705000000000000000 : ℚ) hl
  have h2 := floor_upper_of_log_f758 5 (by norm_num) (265189539459151047012849593000108637606871307 / 164771525145473322680745493852500000000000000 : ℚ) hu
  rw [hfl] at h1
  rw [hfu] at h2
  constructor
  · simpa using h1
  · simpa using h2

private lemma b_bd_6_f758 : (49771096367445 : ℝ) / 10 ^ 15 ≤ Real.log (6 : ℝ) / (6 : ℝ) ^ 2 ∧ Real.log (6 : ℝ) / (6 : ℝ) ^ 2 ≤ ((49771096367519 : ℝ) + 1) / 10 ^ 15 := by
  have hLl : (46843214336691031685751957677 / 26143695703125000000000000000 : ℚ) = ((Nat.log 2 6 : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((6 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 6) / (((6 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 6)) ^ (2 * k + 1)) := by decide +kernel
  have hLu : (244998283563173911089709723619156780653 / 136736145543220465429687500000000000000 : ℚ) = ((Nat.log 2 6 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((6 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 6) / (((6 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 6)) ^ (2 * k + 1)) + 2 * (1 / 3 : ℚ) ^ (2 * 12 + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) := by decide +kernel
  have hl := (log_tightQ_f758 6 12 (by norm_num)).1
  have hu := (log_tightQ_f758 6 12 (by norm_num)).2
  rw [← hLl] at hl
  rw [← hLu] at hu
  have hfl : ⌊(46843214336691031685751957677 / 26143695703125000000000000000 : ℚ) * 10 ^ 15 / (((6 : ℕ) : ℚ) ^ 2)⌋ = (49771096367445 : ℤ) := by decide +kernel
  have hfu : ⌊(244998283563173911089709723619156780653 / 136736145543220465429687500000000000000 : ℚ) * 10 ^ 15 / (((6 : ℕ) : ℚ) ^ 2)⌋ = (49771096367519 : ℤ) := by decide +kernel
  have h1 := floor_lower_of_log_f758 6 (by norm_num) (46843214336691031685751957677 / 26143695703125000000000000000 : ℚ) hl
  have h2 := floor_upper_of_log_f758 6 (by norm_num) (244998283563173911089709723619156780653 / 136736145543220465429687500000000000000 : ℚ) hu
  rw [hfl] at h1
  rw [hfu] at h2
  constructor
  · simpa using h1
  · simpa using h2

private lemma b_bd_7_f758 : (39712452021536 : ℝ) / 10 ^ 15 ≤ Real.log (7 : ℝ) / (7 : ℝ) ^ 2 ∧ Real.log (7 : ℝ) / (7 : ℝ) ^ 2 ≤ ((39712452021591 : ℝ) + 1) / 10 ^ 15 := by
  have hLl : (5889742350876079882340292528719916695774222177 / 3026728831100137089480862853545000000000000000 : ℚ) = ((Nat.log 2 7 : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((7 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 7) / (((7 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 7)) ^ (2 * k + 1)) := by decide +kernel
  have hLu : (277239533692119453838424517245259199221318123367914712361 / 142472936803548442579606086107774222945857500000000000000 : ℚ) = ((Nat.log 2 7 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((7 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 7) / (((7 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 7)) ^ (2 * k + 1)) + 2 * (1 / 3 : ℚ) ^ (2 * 12 + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) := by decide +kernel
  have hl := (log_tightQ_f758 7 12 (by norm_num)).1
  have hu := (log_tightQ_f758 7 12 (by norm_num)).2
  rw [← hLl] at hl
  rw [← hLu] at hu
  have hfl : ⌊(5889742350876079882340292528719916695774222177 / 3026728831100137089480862853545000000000000000 : ℚ) * 10 ^ 15 / (((7 : ℕ) : ℚ) ^ 2)⌋ = (39712452021536 : ℤ) := by decide +kernel
  have hfu : ⌊(277239533692119453838424517245259199221318123367914712361 / 142472936803548442579606086107774222945857500000000000000 : ℚ) * 10 ^ 15 / (((7 : ℕ) : ℚ) ^ 2)⌋ = (39712452021591 : ℤ) := by decide +kernel
  have h1 := floor_lower_of_log_f758 7 (by norm_num) (5889742350876079882340292528719916695774222177 / 3026728831100137089480862853545000000000000000 : ℚ) hl
  have h2 := floor_upper_of_log_f758 7 (by norm_num) (277239533692119453838424517245259199221318123367914712361 / 142472936803548442579606086107774222945857500000000000000 : ℚ) hu
  rw [hfl] at h1
  rw [hfu] at h2
  constructor
  · simpa using h1
  · simpa using h2

private lemma b_bd_8_f758 : (32491274088747 : ℝ) / 10 ^ 15 ≤ Real.log (8 : ℝ) / (8 : ℝ) ^ 2 ∧ Real.log (8 : ℝ) / (8 : ℝ) ^ 2 ≤ ((32491274088788 : ℝ) + 1) / 10 ^ 15 := by
  have hLl : (20794415416798359 / 10000000000000000 : ℚ) = ((Nat.log 2 8 : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((8 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 8) / (((8 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 8)) ^ (2 * k + 1)) := by decide +kernel
  have hLu : (978826184594536966783340687 / 470715894135000000000000000 : ℚ) = ((Nat.log 2 8 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((8 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 8) / (((8 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 8)) ^ (2 * k + 1)) + 2 * (1 / 3 : ℚ) ^ (2 * 12 + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) := by decide +kernel
  have hl := (log_tightQ_f758 8 12 (by norm_num)).1
  have hu := (log_tightQ_f758 8 12 (by norm_num)).2
  rw [← hLl] at hl
  rw [← hLu] at hu
  have hfl : ⌊(20794415416798359 / 10000000000000000 : ℚ) * 10 ^ 15 / (((8 : ℕ) : ℚ) ^ 2)⌋ = (32491274088747 : ℤ) := by decide +kernel
  have hfu : ⌊(978826184594536966783340687 / 470715894135000000000000000 : ℚ) * 10 ^ 15 / (((8 : ℕ) : ℚ) ^ 2)⌋ = (32491274088788 : ℤ) := by decide +kernel
  have h1 := floor_lower_of_log_f758 8 (by norm_num) (20794415416798359 / 10000000000000000 : ℚ) hl
  have h2 := floor_upper_of_log_f758 8 (by norm_num) (978826184594536966783340687 / 470715894135000000000000000 : ℚ) hu
  rw [hfl] at h1
  rw [hfu] at h2
  constructor
  · simpa using h1
  · simpa using h2

private lemma b_bd_9_f758 : (27126229349829 : ℝ) / 10 ^ 15 ≤ Real.log (9 : ℝ) / (9 : ℝ) ^ 2 ∧ Real.log (9 : ℝ) / (9 : ℝ) ^ 2 ≤ ((27126229349862 : ℝ) + 1) / 10 ^ 15 := by
  have hLl : (246751399085911557483931933372093703602490417175173 / 112301401336525125175114671792397470000000000000000 : ℚ) = ((Nat.log 2 9 : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((9 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 9) / (((9 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 9)) ^ (2 * k + 1)) := by decide +kernel
  have hLu : (1290553393888083034142961001555174732189564437172357505854021 / 587356161585954537007743346487949313181798205000000000000000 : ℚ) = ((Nat.log 2 9 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((9 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 9) / (((9 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 9)) ^ (2 * k + 1)) + 2 * (1 / 3 : ℚ) ^ (2 * 12 + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) := by decide +kernel
  have hl := (log_tightQ_f758 9 12 (by norm_num)).1
  have hu := (log_tightQ_f758 9 12 (by norm_num)).2
  rw [← hLl] at hl
  rw [← hLu] at hu
  have hfl : ⌊(246751399085911557483931933372093703602490417175173 / 112301401336525125175114671792397470000000000000000 : ℚ) * 10 ^ 15 / (((9 : ℕ) : ℚ) ^ 2)⌋ = (27126229349829 : ℤ) := by decide +kernel
  have hfu : ⌊(1290553393888083034142961001555174732189564437172357505854021 / 587356161585954537007743346487949313181798205000000000000000 : ℚ) * 10 ^ 15 / (((9 : ℕ) : ℚ) ^ 2)⌋ = (27126229349862 : ℤ) := by decide +kernel
  have h1 := floor_lower_of_log_f758 9 (by norm_num) (246751399085911557483931933372093703602490417175173 / 112301401336525125175114671792397470000000000000000 : ℚ) hl
  have h2 := floor_upper_of_log_f758 9 (by norm_num) (1290553393888083034142961001555174732189564437172357505854021 / 587356161585954537007743346487949313181798205000000000000000 : ℚ) hu
  rw [hfl] at h1
  rw [hfu] at h2
  constructor
  · simpa using h1
  · simpa using h2

private lemma b_bd_10_f758 : (23025850929940 : ℝ) / 10 ^ 15 ≤ Real.log (10 : ℝ) / (10 : ℝ) ^ 2 ∧ Real.log (10 : ℝ) / (10 : ℝ) ^ 2 ≤ ((23025850929967 : ℝ) + 1) / 10 ^ 15 := by
  have hLl : (1517601830199441691412938564352414608746635219 / 659086100581893290722981975410000000000000000 : ℚ) = ((Nat.log 2 10 : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((10 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 10) / (((10 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 10)) ^ (2 * k + 1)) := by decide +kernel
  have hLu : (758800915100596055900860980438950912820613921 / 329543050290946645361490987705000000000000000 : ℚ) = ((Nat.log 2 10 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((10 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 10) / (((10 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 10)) ^ (2 * k + 1)) + 2 * (1 / 3 : ℚ) ^ (2 * 12 + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) := by decide +kernel
  have hl := (log_tightQ_f758 10 12 (by norm_num)).1
  have hu := (log_tightQ_f758 10 12 (by norm_num)).2
  rw [← hLl] at hl
  rw [← hLu] at hu
  have hfl : ⌊(1517601830199441691412938564352414608746635219 / 659086100581893290722981975410000000000000000 : ℚ) * 10 ^ 15 / (((10 : ℕ) : ℚ) ^ 2)⌋ = (23025850929940 : ℤ) := by decide +kernel
  have hfu : ⌊(758800915100596055900860980438950912820613921 / 329543050290946645361490987705000000000000000 : ℚ) * 10 ^ 15 / (((10 : ℕ) : ℚ) ^ 2)⌋ = (23025850929967 : ℤ) := by decide +kernel
  have h1 := floor_lower_of_log_f758 10 (by norm_num) (1517601830199441691412938564352414608746635219 / 659086100581893290722981975410000000000000000 : ℚ) hl
  have h2 := floor_upper_of_log_f758 10 (by norm_num) (758800915100596055900860980438950912820613921 / 329543050290946645361490987705000000000000000 : ℚ) hu
  rw [hfl] at h1
  rw [hfu] at h2
  constructor
  · simpa using h1
  · simpa using h2

private lemma b_bd_11_f758 : (19817316304118 : ℝ) / 10 ^ 15 ≤ Real.log (11 : ℝ) / (11 : ℝ) ^ 2 ∧ Real.log (11 : ℝ) / (11 : ℝ) ^ 2 ≤ ((19817316304140 : ℝ) + 1) / 10 ^ 15 := by
  have hLl : (345681253632900434251339993075376052954967356901653 / 144160279873059909536300640986524670000000000000000 : ℚ) = ((Nat.log 2 11 : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((11 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 11) / (((11 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 11)) ^ (2 * k + 1)) := by decide +kernel
  have hLu : (16271766038969866566945112080905260775988856277487581274024829 / 6785853503919923961580196946214558852528581045000000000000000 : ℚ) = ((Nat.log 2 11 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((11 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 11) / (((11 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 11)) ^ (2 * k + 1)) + 2 * (1 / 3 : ℚ) ^ (2 * 12 + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) := by decide +kernel
  have hl := (log_tightQ_f758 11 12 (by norm_num)).1
  have hu := (log_tightQ_f758 11 12 (by norm_num)).2
  rw [← hLl] at hl
  rw [← hLu] at hu
  have hfl : ⌊(345681253632900434251339993075376052954967356901653 / 144160279873059909536300640986524670000000000000000 : ℚ) * 10 ^ 15 / (((11 : ℕ) : ℚ) ^ 2)⌋ = (19817316304118 : ℤ) := by decide +kernel
  have hfu : ⌊(16271766038969866566945112080905260775988856277487581274024829 / 6785853503919923961580196946214558852528581045000000000000000 : ℚ) * 10 ^ 15 / (((11 : ℕ) : ℚ) ^ 2)⌋ = (19817316304140 : ℤ) := by decide +kernel
  have h1 := floor_lower_of_log_f758 11 (by norm_num) (345681253632900434251339993075376052954967356901653 / 144160279873059909536300640986524670000000000000000 : ℚ) hl
  have h2 := floor_upper_of_log_f758 11 (by norm_num) (16271766038969866566945112080905260775988856277487581274024829 / 6785853503919923961580196946214558852528581045000000000000000 : ℚ) hu
  rw [hfl] at h1
  rw [hfu] at h2
  constructor
  · simpa using h1
  · simpa using h2

private lemma b_bd_12_f758 : (17256296179083 : ℝ) / 10 ^ 15 ≤ Real.log (12 : ℝ) / (12 : ℝ) ^ 2 ∧ Real.log (12 : ℝ) / (12 : ℝ) ^ 2 ≤ ((17256296179101 : ℝ) + 1) / 10 ^ 15 := by
  have hLl : (129929286605458564313693993479 / 52287391406250000000000000000 : ℚ) = ((Nat.log 2 12 : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((12 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 12) / (((12 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 12)) ^ (2 * k + 1)) := by decide +kernel
  have hLu : (679553114654183041062483806657238639431 / 273472291086440930859375000000000000000 : ℚ) = ((Nat.log 2 12 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((12 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 12) / (((12 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 12)) ^ (2 * k + 1)) + 2 * (1 / 3 : ℚ) ^ (2 * 12 + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) := by decide +kernel
  have hl := (log_tightQ_f758 12 12 (by norm_num)).1
  have hu := (log_tightQ_f758 12 12 (by norm_num)).2
  rw [← hLl] at hl
  rw [← hLu] at hu
  have hfl : ⌊(129929286605458564313693993479 / 52287391406250000000000000000 : ℚ) * 10 ^ 15 / (((12 : ℕ) : ℚ) ^ 2)⌋ = (17256296179083 : ℤ) := by decide +kernel
  have hfu : ⌊(679553114654183041062483806657238639431 / 273472291086440930859375000000000000000 : ℚ) * 10 ^ 15 / (((12 : ℕ) : ℚ) ^ 2)⌋ = (17256296179101 : ℤ) := by decide +kernel
  have h1 := floor_lower_of_log_f758 12 (by norm_num) (129929286605458564313693993479 / 52287391406250000000000000000 : ℚ) hl
  have h2 := floor_upper_of_log_f758 12 (by norm_num) (679553114654183041062483806657238639431 / 273472291086440930859375000000000000000 : ℚ) hu
  rw [hfl] at h1
  rw [hfu] at h2
  constructor
  · simpa using h1
  · simpa using h2

private lemma b_bd_13_f758 : (15177215132908 : ℝ) / 10 ^ 15 ≤ Real.log (13 : ℝ) / (13 : ℝ) ^ 2 ∧ Real.log (13 : ℝ) / (13 : ℝ) ^ 2 ≤ ((15177215132924 : ℝ) + 1) / 10 ^ 15 := by
  have hLl : (70208382799926515406058223567853896370158395181683753 / 27372229629285903777759779629067543670000000000000000 : ℚ) = ((Nat.log 2 13 : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((13 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 13) / (((13 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 13)) ^ (2 * k + 1)) := by decide +kernel
  have hLu : (11701397133333201897383890784451770375098713983657809 / 4562038271547650629626629938177923945000000000000000 : ℚ) = ((Nat.log 2 13 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((13 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 13) / (((13 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 13)) ^ (2 * k + 1)) + 2 * (1 / 3 : ℚ) ^ (2 * 12 + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) := by decide +kernel
  have hl := (log_tightQ_f758 13 12 (by norm_num)).1
  have hu := (log_tightQ_f758 13 12 (by norm_num)).2
  rw [← hLl] at hl
  rw [← hLu] at hu
  have hfl : ⌊(70208382799926515406058223567853896370158395181683753 / 27372229629285903777759779629067543670000000000000000 : ℚ) * 10 ^ 15 / (((13 : ℕ) : ℚ) ^ 2)⌋ = (15177215132908 : ℤ) := by decide +kernel
  have hfu : ⌊(11701397133333201897383890784451770375098713983657809 / 4562038271547650629626629938177923945000000000000000 : ℚ) * 10 ^ 15 / (((13 : ℕ) : ℚ) ^ 2)⌋ = (15177215132924 : ℤ) := by decide +kernel
  have h1 := floor_lower_of_log_f758 13 (by norm_num) (70208382799926515406058223567853896370158395181683753 / 27372229629285903777759779629067543670000000000000000 : ℚ) hl
  have h2 := floor_upper_of_log_f758 13 (by norm_num) (11701397133333201897383890784451770375098713983657809 / 4562038271547650629626629938177923945000000000000000 : ℚ) hu
  rw [hfl] at h1
  rw [hfu] at h2
  constructor
  · simpa using h1
  · simpa using h2

private lemma b_bd_14_f758 : (13464578212322 : ℝ) / 10 ^ 15 ≤ Real.log (14 : ℝ) / (14 : ℝ) ^ 2 ∧ Real.log (14 : ℝ) / (14 : ℝ) ^ 2 ≤ ((13464578212336 : ℝ) + 1) / 10 ^ 15 := by
  have hLl : (15975421812945277573752751744463750087322666531 / 6053457662200274178961725707090000000000000000 : ℚ) = ((Nat.log 2 14 : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((14 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 14) / (((14 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 14)) ^ (2 * k + 1)) := by decide +kernel
  have hLu : (751988496287188672787016110882629279321965245103744137083 / 284945873607096885159212172215548445891715000000000000000 : ℚ) = ((Nat.log 2 14 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((14 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 14) / (((14 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 14)) ^ (2 * k + 1)) + 2 * (1 / 3 : ℚ) ^ (2 * 12 + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) := by decide +kernel
  have hl := (log_tightQ_f758 14 12 (by norm_num)).1
  have hu := (log_tightQ_f758 14 12 (by norm_num)).2
  rw [← hLl] at hl
  rw [← hLu] at hu
  have hfl : ⌊(15975421812945277573752751744463750087322666531 / 6053457662200274178961725707090000000000000000 : ℚ) * 10 ^ 15 / (((14 : ℕ) : ℚ) ^ 2)⌋ = (13464578212322 : ℤ) := by decide +kernel
  have hfu : ⌊(751988496287188672787016110882629279321965245103744137083 / 284945873607096885159212172215548445891715000000000000000 : ℚ) * 10 ^ 15 / (((14 : ℕ) : ℚ) ^ 2)⌋ = (13464578212336 : ℤ) := by decide +kernel
  have h1 := floor_lower_of_log_f758 14 (by norm_num) (15975421812945277573752751744463750087322666531 / 6053457662200274178961725707090000000000000000 : ℚ) hl
  have h2 := floor_upper_of_log_f758 14 (by norm_num) (751988496287188672787016110882629279321965245103744137083 / 284945873607096885159212172215548445891715000000000000000 : ℚ) hu
  rw [hfl] at h1
  rw [hfu] at h2
  constructor
  · simpa using h1
  · simpa using h2

private lemma b_bd_15_f758 : (12035778671565 : ℝ) / 10 ^ 15 ≤ Real.log (15 : ℝ) / (15 : ℝ) ^ 2 ∧ Real.log (15 : ℝ) / (15 : ℝ) ^ 2 ≤ ((12035778671577 : ℝ) + 1) / 10 ^ 15 := by
  have hLl : (5406370996461801851236577176163940483477203295967458019 / 1996407228441098682536486953269790867410000000000000000 : ℚ) = ((Nat.log 2 15 : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((15 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 15) / (((15 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 15)) ^ (2 * k + 1)) := by decide +kernel
  have hLu : (28276275084750486341508434802408931358848588588669161694258614563 / 10441562373258099650354810733001684111526170907115000000000000000 : ℚ) = ((Nat.log 2 15 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((15 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 15) / (((15 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 15)) ^ (2 * k + 1)) + 2 * (1 / 3 : ℚ) ^ (2 * 12 + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) := by decide +kernel
  have hl := (log_tightQ_f758 15 12 (by norm_num)).1
  have hu := (log_tightQ_f758 15 12 (by norm_num)).2
  rw [← hLl] at hl
  rw [← hLu] at hu
  have hfl : ⌊(5406370996461801851236577176163940483477203295967458019 / 1996407228441098682536486953269790867410000000000000000 : ℚ) * 10 ^ 15 / (((15 : ℕ) : ℚ) ^ 2)⌋ = (12035778671565 : ℤ) := by decide +kernel
  have hfu : ⌊(28276275084750486341508434802408931358848588588669161694258614563 / 10441562373258099650354810733001684111526170907115000000000000000 : ℚ) * 10 ^ 15 / (((15 : ℕ) : ℚ) ^ 2)⌋ = (12035778671577 : ℤ) := by decide +kernel
  have h1 := floor_lower_of_log_f758 15 (by norm_num) (5406370996461801851236577176163940483477203295967458019 / 1996407228441098682536486953269790867410000000000000000 : ℚ) hl
  have h2 := floor_upper_of_log_f758 15 (by norm_num) (28276275084750486341508434802408931358848588588669161694258614563 / 10441562373258099650354810733001684111526170907115000000000000000 : ℚ) hu
  rw [hfl] at h1
  rw [hfu] at h2
  constructor
  · simpa using h1
  · simpa using h2

private lemma b_bd_16_f758 : (10830424696249 : ℝ) / 10 ^ 15 ≤ Real.log (16 : ℝ) / (16 : ℝ) ^ 2 ∧ Real.log (16 : ℝ) / (16 : ℝ) ^ 2 ≤ ((10830424696259 : ℝ) + 1) / 10 ^ 15 := by
  have hLl : (6931471805599453 / 2500000000000000 : ℚ) = ((Nat.log 2 16 : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((16 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 16) / (((16 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 16)) ^ (2 * k + 1)) := by decide +kernel
  have hLu : (326275394864741488927780229 / 117678973533750000000000000 : ℚ) = ((Nat.log 2 16 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((16 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 16) / (((16 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 16)) ^ (2 * k + 1)) + 2 * (1 / 3 : ℚ) ^ (2 * 12 + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) := by decide +kernel
  have hl := (log_tightQ_f758 16 12 (by norm_num)).1
  have hu := (log_tightQ_f758 16 12 (by norm_num)).2
  rw [← hLl] at hl
  rw [← hLu] at hu
  have hfl : ⌊(6931471805599453 / 2500000000000000 : ℚ) * 10 ^ 15 / (((16 : ℕ) : ℚ) ^ 2)⌋ = (10830424696249 : ℤ) := by decide +kernel
  have hfu : ⌊(326275394864741488927780229 / 117678973533750000000000000 : ℚ) * 10 ^ 15 / (((16 : ℕ) : ℚ) ^ 2)⌋ = (10830424696259 : ℤ) := by decide +kernel
  have h1 := floor_lower_of_log_f758 16 (by norm_num) (6931471805599453 / 2500000000000000 : ℚ) hl
  have h2 := floor_upper_of_log_f758 16 (by norm_num) (326275394864741488927780229 / 117678973533750000000000000 : ℚ) hu
  rw [hfl] at h1
  rw [hfu] at h2
  constructor
  · simpa using h1
  · simpa using h2

private lemma b_bd_17_f758 : (9803506380817 : ℝ) / 10 ^ 15 ≤ Real.log (17 : ℝ) / (17 : ℝ) ^ 2 ∧ Real.log (17 : ℝ) / (17 : ℝ) ^ 2 ≤ ((9803506380826 : ℝ) + 1) / 10 ^ 15 := by
  have hLl : (403656225718691418748890031179196173406927553626140246379 / 142472936803548442579606086107774222945857500000000000000 : ℚ) = ((Nat.log 2 17 : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((17 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 17) / (((17 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 17)) ^ (2 * k + 1)) := by decide +kernel
  have hLu : (7475115291093885497073190180273302094556576328441285643 / 2638387718584230418140853446440263387886250000000000000 : ℚ) = ((Nat.log 2 17 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((17 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 17) / (((17 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 17)) ^ (2 * k + 1)) + 2 * (1 / 3 : ℚ) ^ (2 * 12 + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) := by decide +kernel
  have hl := (log_tightQ_f758 17 12 (by norm_num)).1
  have hu := (log_tightQ_f758 17 12 (by norm_num)).2
  rw [← hLl] at hl
  rw [← hLu] at hu
  have hfl : ⌊(403656225718691418748890031179196173406927553626140246379 / 142472936803548442579606086107774222945857500000000000000 : ℚ) * 10 ^ 15 / (((17 : ℕ) : ℚ) ^ 2)⌋ = (9803506380817 : ℤ) := by decide +kernel
  have hfu : ⌊(7475115291093885497073190180273302094556576328441285643 / 2638387718584230418140853446440263387886250000000000000 : ℚ) * 10 ^ 15 / (((17 : ℕ) : ℚ) ^ 2)⌋ = (9803506380826 : ℤ) := by decide +kernel
  have h1 := floor_lower_of_log_f758 17 (by norm_num) (403656225718691418748890031179196173406927553626140246379 / 142472936803548442579606086107774222945857500000000000000 : ℚ) hl
  have h2 := floor_upper_of_log_f758 17 (by norm_num) (7475115291093885497073190180273302094556576328441285643 / 2638387718584230418140853446440263387886250000000000000 : ℚ) hu
  rw [hfl] at h1
  rw [hfu] at h2
  constructor
  · simpa using h1
  · simpa using h2

private lemma b_bd_18_f758 : (8920900487333 : ℝ) / 10 ^ 15 ≤ Real.log (18 : ℝ) / (18 : ℝ) ^ 2 ∧ Real.log (18 : ℝ) / (18 : ℝ) ^ 2 ≤ ((8920900487342 : ℝ) + 1) / 10 ^ 15 := by
  have hLl : (81148199698813705215002659118834173200830139058391 / 28075350334131281293778667948099367500000000000000 : ℚ) = ((Nat.log 2 18 : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((18 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 18) / (((18 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 18)) ^ (2 * k + 1)) := by decide +kernel
  have hLu : (424419415318974782479948971985918838462749515911619168618007 / 146839040396488634251935836621987328295449551250000000000000 : ℚ) = ((Nat.log 2 18 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((18 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 18) / (((18 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 18)) ^ (2 * k + 1)) + 2 * (1 / 3 : ℚ) ^ (2 * 12 + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) := by decide +kernel
  have hl := (log_tightQ_f758 18 12 (by norm_num)).1
  have hu := (log_tightQ_f758 18 12 (by norm_num)).2
  rw [← hLl] at hl
  rw [← hLu] at hu
  have hfl : ⌊(81148199698813705215002659118834173200830139058391 / 28075350334131281293778667948099367500000000000000 : ℚ) * 10 ^ 15 / (((18 : ℕ) : ℚ) ^ 2)⌋ = (8920900487333 : ℤ) := by decide +kernel
  have hfu : ⌊(424419415318974782479948971985918838462749515911619168618007 / 146839040396488634251935836621987328295449551250000000000000 : ℚ) * 10 ^ 15 / (((18 : ℕ) : ℚ) ^ 2)⌋ = (8920900487342 : ℤ) := by decide +kernel
  have h1 := floor_lower_of_log_f758 18 (by norm_num) (81148199698813705215002659118834173200830139058391 / 28075350334131281293778667948099367500000000000000 : ℚ) hl
  have h2 := floor_upper_of_log_f758 18 (by norm_num) (424419415318974782479948971985918838462749515911619168618007 / 146839040396488634251935836621987328295449551250000000000000 : ℚ) hu
  rw [hfl] at h1
  rw [hfu] at h2
  constructor
  · simpa using h1
  · simpa using h2

private lemma D9_upper_f758 : (∑ j ∈ Finset.range 10, (-1 : ℝ) ^ j * ((9 : ℕ).choose j : ℝ) * (Real.log (((8 + j : ℕ) : ℝ) + 1) / (((8 + j : ℕ) : ℝ) + 1) ^ 2)) ≤ (1107170183 / 1000000000000000 : ℝ) := by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; have h9 := b_bd_9_f758; have h10 := b_bd_10_f758; have h11 := b_bd_11_f758; have h12 := b_bd_12_f758; have h13 := b_bd_13_f758; have h14 := b_bd_14_f758; have h15 := b_bd_15_f758; have h16 := b_bd_16_f758; have h17 := b_bd_17_f758; have h18 := b_bd_18_f758; simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ] at *; norm_num at h10 h11 h12 h13 h14 h15 h16 h17 h18 h9 ⊢; linarith [h9.1, h9.2, h10.1, h10.2, h11.1, h11.2, h12.1, h12.2, h13.1, h13.2, h14.1, h14.2, h15.1, h15.2, h16.1, h16.2, h17.1, h17.2, h18.1, h18.2]

private lemma euler_step_f758 (b : ℕ → ℝ) (L : ℝ) (hb : HasSum (fun n => (-1 : ℝ) ^ n * b n) L) : HasSum (fun n => (-1 : ℝ) ^ n * (b n - b (n + 1))) (2 * L - b 0) := by
  have h1 : HasSum (fun n => (-1 : ℝ) ^ (n + 1) * b (n + 1)) (L - b 0) := by have h := (hasSum_nat_add_iff' 1).mpr hb; simpa using h
  have h2 : HasSum (fun n => (-1 : ℝ) ^ n * b (n + 1)) (b 0 - L) := by
    have h := h1.neg
    rw [neg_sub] at h
    have heq : (fun n => -((-1 : ℝ) ^ (n + 1) * b (n + 1))) = fun n => (-1 : ℝ) ^ n * b (n + 1) := by funext n; rw [pow_succ]; ring
    rw [heq] at h
    exact h
  have h3 := hb.sub h2
  have heq : (fun n => (-1 : ℝ) ^ n * b n - (-1 : ℝ) ^ n * b (n + 1)) = fun n => (-1 : ℝ) ^ n * (b n - b (n + 1)) := by funext n; ring
  rw [heq] at h3
  have hval : L - (b 0 - L) = 2 * L - b 0 := by ring
  rwa [hval] at h3

set_option maxHeartbeats 1600000 in
private lemma pascal_diff_f758 (b : ℕ → ℝ) (K n : ℕ) : (∑ j ∈ Finset.range (K + 2), (-1 : ℝ) ^ j * ((K + 1).choose j : ℝ) * b (n + j)) = (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * b (n + j)) - (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * b (n + 1 + j)) := by
  have hbin : ∀ j ∈ Finset.range (K + 2), (-1 : ℝ) ^ j * ((K + 1).choose j : ℝ) * b (n + j) = (-1 : ℝ) ^ j * (K.choose j : ℝ) * b (n + j) + (if j = 0 then (0 : ℝ) else (-1 : ℝ) ^ j * (K.choose (j - 1) : ℝ) * b (n + j)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases h0 : j = 0
    · subst h0
      simp
    · have hcs : (K + 1).choose j = K.choose (j - 1) + K.choose j := by
        have h := Nat.choose_succ_succ K (j - 1)
        have hj1 : (j - 1).succ = j := by omega
        rw [hj1] at h
        exact h
      have hcast : ((K + 1).choose j : ℝ) = (K.choose j : ℝ) + (K.choose (j - 1) : ℝ) := by rw [hcs]; push_cast; ring
      rw [if_neg h0, hcast]
      ring
  have hL : (∑ j ∈ Finset.range (K + 2), (-1 : ℝ) ^ j * ((K + 1).choose j : ℝ) * b (n + j)) = (∑ j ∈ Finset.range (K + 2), (-1 : ℝ) ^ j * (K.choose j : ℝ) * b (n + j)) + (∑ j ∈ Finset.range (K + 2), (if j = 0 then (0 : ℝ) else (-1 : ℝ) ^ j * (K.choose (j - 1) : ℝ) * b (n + j))) := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl hbin
  have hA : (∑ j ∈ Finset.range (K + 2), (-1 : ℝ) ^ j * (K.choose j : ℝ) * b (n + j)) = ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * b (n + j) := by
    rw [Finset.sum_range_succ]
    have hz : (K.choose (K + 1) : ℝ) = 0 := by rw [Nat.cast_eq_zero]; exact Nat.choose_eq_zero_of_lt (by omega)
    rw [hz]
    ring
  have hB : (∑ j ∈ Finset.range (K + 2), (if j = 0 then (0 : ℝ) else (-1 : ℝ) ^ j * (K.choose (j - 1) : ℝ) * b (n + j))) = - (∑ i ∈ Finset.range (K + 1), (-1 : ℝ) ^ i * (K.choose i : ℝ) * b (n + 1 + i)) := by
    rw [Finset.sum_range_succ']
    have hf0 : (if (0 : ℕ) = 0 then (0 : ℝ) else (-1 : ℝ) ^ (0 : ℕ) * (K.choose (0 - 1) : ℝ) * b (n + 0)) = 0 := by simp
    rw [hf0, add_zero, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [if_neg (Nat.succ_ne_zero i)]
    have hsub : i + 1 - 1 = i := by omega
    rw [hsub]
    have hpw : (-1 : ℝ) ^ (i + 1) = -((-1 : ℝ) ^ i) := by rw [pow_succ]; ring
    rw [hpw]
    ring
  rw [hL, hA, hB]
  ring

private lemma summable_D_f758 (b : ℕ → ℝ) (hb : Summable b) : ∀ k : ℕ, Summable (fun n => ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * b (n + j)) := by
  intro k
  induction k with
  | zero =>
    simpa using hb
  | succ k ih =>
    have hshift : Summable (fun n => ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * b (n + 1 + j)) := by have h := (summable_nat_add_iff (f := fun n => ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * b (n + j)) 1).mpr ih; exact h.congr (fun n => by simp [add_assoc])
    exact (ih.sub hshift).congr (fun n => (pascal_diff_f758 b k n).symm)

private lemma euler_identity_f758 (b : ℕ → ℝ) (hb : Summable b) : ∀ K : ℕ, (∑' n : ℕ, (-1 : ℝ) ^ n * b n) = (∑ k ∈ Finset.range K, (1 / (2 : ℝ) ^ (k + 1)) * (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * b (0 + j))) + (1 / (2 : ℝ) ^ K) * (∑' n : ℕ, (-1 : ℝ) ^ n * ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * b (n + j)) := by
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    set D : ℕ → ℕ → ℝ := fun k n => ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * b (n + j) with hD
    have hsumD : Summable (D K) := summable_D_f758 b hb K
    have hT : HasSum (fun n => (-1 : ℝ) ^ n * D K n) (∑' n, (-1 : ℝ) ^ n * D K n) :=
      hsumD.alternating.hasSum
    have hstep := euler_step_f758 (D K) (∑' n, (-1 : ℝ) ^ n * D K n) hT
    have hrec : ∀ n, D K n - D K (n + 1) = D (K + 1) n := by intro n; exact (pascal_diff_f758 b K n).symm
    have hfun : (fun n => (-1 : ℝ) ^ n * (D K n - D K (n + 1))) = fun n => (-1 : ℝ) ^ n * D (K + 1) n := by funext n; rw [hrec n]
    rw [hfun] at hstep
    have htsum : (∑' n, (-1 : ℝ) ^ n * D (K + 1) n) = 2 * (∑' n, (-1 : ℝ) ^ n * D K n) - D K 0 :=
      hstep.tsum_eq
    change (∑' n : ℕ, (-1 : ℝ) ^ n * b n) =
      (∑ k ∈ Finset.range (K + 1), (1 / (2 : ℝ) ^ (k + 1)) * D k 0) +
        (1 / (2 : ℝ) ^ (K + 1)) * (∑' n : ℕ, (-1 : ℝ) ^ n * D (K + 1) n)
    rw [ih, htsum, Finset.sum_range_succ]
    rw [show (2 : ℝ) ^ (K + 1) = 2 * 2 ^ K from pow_succ' 2 K]
    have h2K : (2 : ℝ) ^ K ≠ 0 := pow_ne_zero K (by norm_num)
    field_simp
    ring

private lemma alt_bound_f758 (c : ℕ → ℝ) (hanti : Antitone c) (hsum : Summable c) : |∑' n : ℕ, (-1 : ℝ) ^ n * c n| ≤ c 0 := by have h := alternating_series_error_bound c hanti hsum 0; simpa using h

private lemma summable_b_lin_f758 : Summable (fun n : ℕ => Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2) := by
  have hps : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ (-(7 / 4) : ℝ))) := by
    have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ (-(7 / 4) : ℝ))) := by rw [Real.summable_nat_rpow]; norm_num
    have h1 := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ (-(7 / 4) : ℝ))) 1).mpr h0
    simpa [Nat.cast_add, Nat.cast_one] using h1
  refine Summable.of_nonneg_of_le (f := fun n : ℕ => 4 * (((n : ℝ) + 1) ^ (-(7 / 4) : ℝ))) ?_ ?_ (hps.mul_left 4)
  · intro n
    have hx : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact div_nonneg (Real.log_nonneg hx) (by positivity)
  · intro n
    have hx : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlog : Real.log ((n : ℝ) + 1) ≤ 4 * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) := by
      have h := Real.log_le_rpow_div (le_of_lt hx) (show (0 : ℝ) < 1 / 4 by norm_num)
      calc Real.log ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ (1 / 4 : ℝ) / (1 / 4) := h
        _ = 4 * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) := by ring
    have hdiv : 4 * (((n : ℝ) + 1) ^ (1 / 4 : ℝ)) / (((n : ℝ) + 1) ^ 2) = 4 * (((n : ℝ) + 1) ^ (-(7 / 4) : ℝ)) := by
      rw [mul_div_assoc]
      congr 1
      have h2 : (((n : ℝ) + 1) ^ 2 : ℝ) = ((n : ℝ) + 1) ^ ((2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
      rw [h2, ← Real.rpow_sub hx]
      norm_num
    calc Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2
        ≤ 4 * (((n : ℝ) + 1) ^ (1 / 4 : ℝ)) / ((n : ℝ) + 1) ^ 2 :=
          div_le_div_of_nonneg_right hlog (by positivity)
      _ = 4 * (((n : ℝ) + 1) ^ (-(7 / 4) : ℝ)) := hdiv

private lemma iteratedDeriv_log_div_sq_f758 (j : ℕ) {x : ℝ} (hx : 0 < x) : iteratedDeriv j (fun y : ℝ => Real.log y / y ^ 2) x = (-1 : ℝ) ^ j * ((j + 1).factorial : ℝ) * (Real.log x - ((harmonic (j + 1) : ℚ) : ℝ) + 1) / x ^ (j + 2) := by
  induction j generalizing x with
  | zero =>
    simp only [iteratedDeriv_zero]
    have h1 : ((harmonic 1 : ℚ) : ℝ) = 1 := by norm_num [harmonic]
    rw [h1]
    norm_num
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv j (fun y : ℝ => Real.log y / y ^ 2) =ᶠ[nhds x] fun y : ℝ => (-1 : ℝ) ^ j * ((j + 1).factorial : ℝ) * (Real.log y - ((harmonic (j + 1) : ℚ) : ℝ) + 1) / y ^ (j + 2) := by filter_upwards [eventually_gt_nhds hx] with y hy; exact ih hy
    rw [heq.deriv_eq]
    set c : ℝ := ((harmonic (j + 1) : ℚ) : ℝ)
    set C : ℝ := (-1 : ℝ) ^ j * ((j + 1).factorial : ℝ)
    have hlog := Real.hasDerivAt_log hx.ne'
    have hnum : HasDerivAt (fun y : ℝ => C * (Real.log y - c + 1)) (C * (1 / x)) x := by
      have h1 : HasDerivAt (fun y : ℝ => Real.log y - c + 1) (1 / x) x := by have := (hlog.sub_const c).add_const 1; convert this using 1; ring
      exact h1.const_mul C
    have hden : HasDerivAt (fun y : ℝ => y ^ (j + 2)) (((j : ℝ) + 2) * x ^ (j + 1)) x := by
      have h := hasDerivAt_pow (j + 2) x
      refine h.congr_deriv ?_
      have h1 : j + 2 - 1 = j + 1 := by omega
      rw [h1]
      push_cast
      ring
    have hden0 : x ^ (j + 2) ≠ 0 := pow_ne_zero (j + 2) hx.ne'
    have h3 := hnum.div hden hden0
    have hderiv_eq : deriv (fun y : ℝ => C * (Real.log y - c + 1) / y ^ (j + 2)) x = deriv ((fun y : ℝ => C * (Real.log y - c + 1)) / fun y : ℝ => y ^ (j + 2)) x := by congr 1
    rw [hderiv_eq, h3.deriv]
    have hc : ((harmonic (j + 2) : ℚ) : ℝ) = ((harmonic (j + 1) : ℚ) : ℝ) + 1 / ((j : ℝ) + 2) := by rw [show j + 2 = (j + 1) + 1 by omega, harmonic_succ]; push_cast; ring
    have hfac : ((j + 2).factorial : ℝ) = ((j : ℝ) + 2) * ((j + 1).factorial : ℝ) := by rw [show j + 2 = (j + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hsign : (-1 : ℝ) ^ (j + 1) = - (-1 : ℝ) ^ j := by rw [pow_succ]; ring
    have hp2 : x ^ (j + 2) = x ^ (j + 1) * x := by rw [show j + 2 = (j + 1) + 1 by omega, pow_succ]
    have hp3 : x ^ (j + 3) = x ^ (j + 2) * x := by rw [show j + 3 = (j + 2) + 1 by omega, pow_succ]
    have hx1 : x ^ (j + 1) ≠ 0 := pow_ne_zero (j + 1) hx.ne'
    have hx2 : x ^ (j + 2) ≠ 0 := pow_ne_zero (j + 2) hx.ne'
    dsimp only [c, C]
    rw [hsign, hfac, hc, show j + 1 + 2 = j + 3 by omega, hp3, hp2]
    field_simp
    ring

private lemma differentiableAt_iteratedDeriv_log_div_sq_f758 (j : ℕ) {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ (iteratedDeriv j (fun y : ℝ => Real.log y / y ^ 2)) x := by
  have heq : iteratedDeriv j (fun y : ℝ => Real.log y / y ^ 2) =ᶠ[nhds x] fun y : ℝ => (-1 : ℝ) ^ j * ((j + 1).factorial : ℝ) * (Real.log y - ((harmonic (j + 1) : ℚ) : ℝ) + 1) / y ^ (j + 2) := by filter_upwards [eventually_gt_nhds hx] with y hy; exact iteratedDeriv_log_div_sq_f758 j hy
  have hlog : DifferentiableAt ℝ Real.log x := (Real.hasDerivAt_log hx.ne').differentiableAt
  have hnum : DifferentiableAt ℝ (fun y : ℝ => (-1 : ℝ) ^ j * ((j + 1).factorial : ℝ) * (Real.log y - ((harmonic (j + 1) : ℚ) : ℝ) + 1)) x := by exact (((hlog.sub_const _).add_const 1).const_mul _)
  have hden : DifferentiableAt ℝ (fun y : ℝ => y ^ (j + 2)) x :=
    (hasDerivAt_pow (j + 2) x).differentiableAt
  have hg : DifferentiableAt ℝ (fun y : ℝ => (-1 : ℝ) ^ j * ((j + 1).factorial : ℝ) * (Real.log y - ((harmonic (j + 1) : ℚ) : ℝ) + 1) / y ^ (j + 2)) x :=
    hnum.div hden (pow_ne_zero _ hx.ne')
  exact hg.congr_of_eventuallyEq heq

private lemma fd_pascal_f758 (h : ℝ → ℝ) (K : ℕ) (x : ℝ) : (∑ j ∈ Finset.range (K + 2), (-1 : ℝ) ^ j * ((K + 1).choose j : ℝ) * h (x + j)) = (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * h (x + j)) - (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * h (x + 1 + j)) := by have := pascal_diff_f758 (fun n : ℕ => h (x + n)) K 0; simpa [Nat.cast_zero, zero_add, add_assoc] using this

private lemma hasDerivAt_fd_f758 (h : ℝ → ℝ) (K : ℕ) (x : ℝ) (hh : ∀ j ≤ K, DifferentiableAt ℝ h (x + j)) : HasDerivAt (fun y : ℝ => ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * h (y + j)) (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * deriv h (x + j)) x := by
  refine HasDerivAt.fun_sum (u := Finset.range (K + 1))
    (A := fun j y => (-1 : ℝ) ^ j * (K.choose j : ℝ) * h (y + j))
    (A' := fun j => (-1 : ℝ) ^ j * (K.choose j : ℝ) * deriv h (x + j)) ?_
  intro j hj
  have hjle : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hcomp0 := (hh j hjle).hasDerivAt.comp x (hasDerivAt_id x |>.add_const (j : ℝ))
  have hcomp : HasDerivAt (fun y : ℝ => h (y + j)) (deriv h (x + j)) x :=
    hcomp0.congr_deriv (by ring)
  exact hcomp.const_mul ((-1 : ℝ) ^ j * (K.choose j : ℝ))

private lemma iteratedDeriv_neg_deriv_f758 (h : ℝ → ℝ) (j : ℕ) (x : ℝ) : iteratedDeriv j (fun y : ℝ => - deriv h y) x = - iteratedDeriv (j + 1) h x := by
  rw [show (fun y : ℝ => - deriv h y) = - (deriv h : ℝ → ℝ) from rfl, iteratedDeriv_neg,
    iteratedDeriv_succ']

private lemma iteratedDeriv_neg_deriv_fun_f758 (h : ℝ → ℝ) (j : ℕ) : iteratedDeriv j (fun y : ℝ => - deriv h y) = fun y => - iteratedDeriv (j + 1) h y := by funext y; exact iteratedDeriv_neg_deriv_f758 h j y

private lemma fd_sign_antitone_f758 : ∀ (K N : ℕ), K + 1 ≤ N → ∀ (h : ℝ → ℝ) (X : ℝ), (∀ j ≤ N, ∀ x > X, 0 ≤ (-1 : ℝ) ^ j * iteratedDeriv j h x) → (∀ j ≤ N, ∀ x > X, DifferentiableAt ℝ (iteratedDeriv j h) x) → (∀ x > X, 0 ≤ ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * h (x + j)) ∧ AntitoneOn (fun x => ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * h (x + j)) (Set.Ioi X) := by
  intro K
  induction K with
  | zero =>
    intro N hK h X hder hdiff
    have hfun : (fun x : ℝ => ∑ j ∈ Finset.range (0 + 1), (-1 : ℝ) ^ j * ((0 : ℕ).choose j : ℝ) * h (x + j)) = h := by funext x; simp
    rw [hfun]
    constructor
    · intro x hx
      have h := hder 0 (Nat.zero_le N) x hx
      simpa [iteratedDeriv_zero] using h
    · have hd0 : ∀ x > X, DifferentiableAt ℝ h x := by
        intro x hx
        simpa [iteratedDeriv_zero] using hdiff 0 (Nat.zero_le N) x hx
      refine antitoneOn_of_deriv_nonpos (convex_Ioi X) ?_ ?_ ?_
      · exact fun x hx => (hd0 x hx).continuousAt.continuousWithinAt
      · rw [interior_Ioi]
        exact fun x hx => (hd0 x hx).differentiableWithinAt
      · rw [interior_Ioi]
        intro x hx
        have h := hder 1 (by omega) x hx
        rw [iteratedDeriv_one] at h
        linarith
  | succ K ih =>
    intro N hK h X hder hdiff
    have hN : K + 1 ≤ N := by omega
    obtain ⟨hpos, hanti⟩ := ih N hN h X hder hdiff
    constructor
    · intro x hx
      have hx' : X < x := hx
      rw [fd_pascal_f758 h K x]
      have hge := hanti hx (show x + 1 ∈ Set.Ioi X by simp; linarith) (by linarith)
      dsimp only at hge
      linarith
    · have hder_neg : ∀ j ≤ N - 1, ∀ x > X, 0 ≤ (-1 : ℝ) ^ j * iteratedDeriv j (fun y : ℝ => - deriv h y) x := by
        intro j hj x hx
        have hstep := hder (j + 1) (by omega) x hx
        rw [iteratedDeriv_neg_deriv_f758 h j x]
        have hs : (-1 : ℝ) ^ j * (- iteratedDeriv (j + 1) h x) = (-1 : ℝ) ^ (j + 1) * iteratedDeriv (j + 1) h x := by rw [pow_succ]; ring
        rw [hs]
        exact hstep
      have hdiff_neg : ∀ j ≤ N - 1, ∀ x > X, DifferentiableAt ℝ (iteratedDeriv j (fun y : ℝ => - deriv h y)) x := by intro j hj x hx; rw [iteratedDeriv_neg_deriv_fun_f758 h j]; exact (hdiff (j + 1) (by omega) x hx).neg
      have hKN : K + 1 ≤ N - 1 := by omega
      obtain ⟨hpos2, hanti2⟩ := ih (N - 1) hKN (fun y : ℝ => - deriv h y) X hder_neg hdiff_neg
      have hmono : ∀ x > X, ∀ y > X, x ≤ y → (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * deriv h (x + j)) ≤ (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * deriv h (y + j)) := by
        intro x hx y hy hxy
        have h1 := hanti2 hx hy hxy
        have e : (fun z : ℝ => ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * (fun w : ℝ => - deriv h w) (z + j)) = fun z : ℝ => - (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * deriv h (z + j)) := by funext z; rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro j _; ring
        rw [e] at h1
        linarith
      have hd1 : ∀ x > X, DifferentiableAt ℝ h x := by intro x hx; simpa [iteratedDeriv_zero] using hdiff 0 (by omega) x hx
      have hfd_diff : ∀ x > X, DifferentiableAt ℝ (fun y : ℝ => ∑ j ∈ Finset.range (K + 2), (-1 : ℝ) ^ j * ((K + 1).choose j : ℝ) * h (y + j)) x := by intro x hx; have hx' : X < x := hx; exact (hasDerivAt_fd_f758 h (K + 1) x (fun j hj => hd1 (x + j) (by have h0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; linarith))).differentiableAt
      refine antitoneOn_of_deriv_nonpos (convex_Ioi X) ?_ ?_ ?_
      · exact fun x hx => (hfd_diff x hx).continuousAt.continuousWithinAt
      · rw [interior_Ioi]
        exact fun x hx => (hfd_diff x hx).differentiableWithinAt
      · rw [interior_Ioi]
        intro x hx
        have hx' : X < x := hx
        have hfd : HasDerivAt (fun y : ℝ => ∑ j ∈ Finset.range (K + 2), (-1 : ℝ) ^ j * ((K + 1).choose j : ℝ) * h (y + j)) (∑ j ∈ Finset.range (K + 2), (-1 : ℝ) ^ j * ((K + 1).choose j : ℝ) * deriv h (x + j)) x :=
          hasDerivAt_fd_f758 h (K + 1) x (fun j hj => hd1 (x + j) (by have h0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; linarith))
        rw [hfd.deriv, fd_pascal_f758 (deriv h) K x]
        have hle := hmono x hx (x + 1) (by simp; linarith) (by linarith)
        linarith

private lemma hasDerivAt_log_div_sq_f758 (x : ℝ) (hx : 0 < x) : HasDerivAt (fun y : ℝ => Real.log y / y ^ 2) ((1 - 2 * Real.log x) / x ^ 3) x := by
  have hlog := Real.hasDerivAt_log hx.ne'
  have hpow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have hdiv := hlog.div hpow (pow_ne_zero 2 hx.ne')
  convert hdiv using 1
  field_simp

private lemma norm_feta_f758 (n : ℕ) : ‖((-1 : ℂ) ^ (n + 1))‖ = 1 := by rw [norm_pow]; norm_num

private lemma LSeriesSummable_eta_f758 (s : ℂ) (hs : 1 < s.re) : LSeriesSummable (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s := by refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) ?_ hs; intro n hn; rw [norm_feta_f758 n]

private lemma eta_abscissa_lt_two_f758 : LSeries.abscissaOfAbsConv (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) < (2 : ℂ).re := by
  have habs : LSeries.abscissaOfAbsConv (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) ≤ (1 : EReal) := by apply LSeries.abscissaOfAbsConv_le_of_le_const; refine ⟨1, ?_⟩; intro n hn; rw [norm_feta_f758 n]
  rw [show (2 : ℂ).re = 2 by norm_num]
  exact lt_of_le_of_lt habs (EReal.coe_lt_coe_iff.mpr (by norm_num : (1 : ℝ) < 2))

private lemma term_eta_even_f758 (s : ℂ) (k : ℕ) : LSeries.term (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s (2 * k) = - LSeries.term (1 : ℕ → ℂ) s (2 * k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [LSeries.term_zero]
  · have hn : 2 * k ≠ 0 := by omega
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
    simp only [Pi.one_apply]
    have hpow : (-1 : ℂ) ^ (2 * k + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    rw [hpow]
    ring

private lemma term_eta_odd_f758 (s : ℂ) (k : ℕ) : LSeries.term (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s (2 * k + 1) = LSeries.term (1 : ℕ → ℂ) s (2 * k + 1) := by
  have hn : 2 * k + 1 ≠ 0 := by omega
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
  simp only [Pi.one_apply]
  have hpow : (-1 : ℂ) ^ (2 * k + 1 + 1) = 1 := by
    have h2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [h2, pow_mul]
    norm_num
  rw [hpow]

private lemma term_one_even_f758 (s : ℂ) (hs : s ≠ 0) (k : ℕ) : LSeries.term (1 : ℕ → ℂ) s (2 * k) = (2 : ℂ) ^ (-s) * LSeries.term (1 : ℕ → ℂ) s k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [LSeries.term_zero]
  · have h2k : 2 * k ≠ 0 := by omega
    rw [LSeries.term_of_ne_zero h2k, LSeries.term_of_ne_zero hk]
    simp only [Pi.one_apply]
    have hcast : ((2 * k : ℕ) : ℂ) = (2 : ℂ) * (k : ℂ) := by push_cast; ring
    rw [hcast]
    have hcp : ((2 : ℂ) * (k : ℂ)) ^ s = (2 : ℂ) ^ s * (k : ℂ) ^ s := by
      have h := Complex.mul_cpow_ofReal_nonneg (a := (2 : ℝ)) (b := (k : ℝ))
        (by norm_num) (Nat.cast_nonneg k) s
      simpa using h
    rw [hcp]
    rw [Complex.cpow_neg]
    have hdiv : (1 : ℂ) / ((2 : ℂ) ^ s * (k : ℂ) ^ s) = ((2 : ℂ) ^ s)⁻¹ * ((k : ℂ) ^ s)⁻¹ := by rw [one_div, mul_inv]
    rw [hdiv, one_div]

private lemma eta_relation_f758 (s : ℂ) (hs : 1 < s.re) : LSeries (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have hone : LSeriesSummable (1 : ℕ → ℂ) s := LSeriesSummable_one_iff.mpr hs
  have heta : LSeriesSummable (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s :=
    LSeriesSummable_eta_f758 s hs
  set T : ℕ → ℂ := LSeries.term (1 : ℕ → ℂ) s with hT
  have hTe : Summable (fun k : ℕ => T (2 * k)) :=
    hone.comp_injective (by intro a b h; omega)
  have hTo : Summable (fun k : ℕ => T (2 * k + 1)) :=
    hone.comp_injective (by intro a b h; change 2 * a + 1 = 2 * b + 1 at h; omega)
  have hTsplit := tsum_even_add_odd hTe hTo
  have hE : (∑' k : ℕ, T (2 * k)) = (2 : ℂ) ^ (-s) * LSeries (1 : ℕ → ℂ) s := by rw [LSeries, ← tsum_mul_left]; apply tsum_congr; intro k; exact term_one_even_f758 s hs0 k
  have hOeq : (∑' k : ℕ, T (2 * k + 1)) = LSeries (1 : ℕ → ℂ) s - (∑' k : ℕ, T (2 * k)) := by have hL1 : LSeries (1 : ℕ → ℂ) s = ∑' k : ℕ, T k := rfl; rw [hL1, ← hTsplit]; ring
  have hEvenEta : (∑' k : ℕ, LSeries.term (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s (2 * k)) = - (∑' k : ℕ, T (2 * k)) := by rw [← tsum_neg]; apply tsum_congr; intro k; exact term_eta_even_f758 s k
  have hOddEta : (∑' k : ℕ, LSeries.term (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s (2 * k + 1)) = ∑' k : ℕ, T (2 * k + 1) := by apply tsum_congr; intro k; exact term_eta_odd_f758 s k
  have hEtaSplit : (∑' k : ℕ, LSeries.term (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s (2 * k)) + (∑' k : ℕ, LSeries.term (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s (2 * k + 1)) = LSeries (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s := by
    simpa [LSeries] using tsum_even_add_odd
      (heta.comp_injective (by intro a b h; omega))
      (heta.comp_injective (by intro a b h; change 2 * a + 1 = 2 * b + 1 at h; omega))
  have hpow : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by have h := Complex.cpow_add (1 : ℂ) (-s) (by norm_num : (2 : ℂ) ≠ 0); rw [show (1 : ℂ) + (-s) = 1 - s by ring] at h; rw [h, Complex.cpow_one]
  calc LSeries (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s
      = (∑' k : ℕ, LSeries.term (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s (2 * k)) +
          (∑' k : ℕ, LSeries.term (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s (2 * k + 1)) :=
        hEtaSplit.symm
    _ = -(∑' k : ℕ, T (2 * k)) + (∑' k : ℕ, T (2 * k + 1)) := by rw [hEvenEta, hOddEta]
    _ = -((2 : ℂ) ^ (-s) * LSeries (1 : ℕ → ℂ) s) +
          (LSeries (1 : ℕ → ℂ) s - (2 : ℂ) ^ (-s) * LSeries (1 : ℕ → ℂ) s) := by
        rw [hE, hOeq, hE]
    _ = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by rw [← LSeries_one_eq_riemannZeta hs, hpow]; ring

private lemma eta_hasDerivAt_f758 : HasDerivAt (LSeries (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) (- LSeries (LSeries.logMul (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) 2) 2 :=
  LSeries_hasDerivAt eta_abscissa_lt_two_f758

private lemma zeta_hasDerivAt_f758 : HasDerivAt riemannZeta (- LSeries (LSeries.logMul (1 : ℕ → ℂ)) 2) 2 := by
  have habs : LSeries.abscissaOfAbsConv (1 : ℕ → ℂ) = 1 := LSeries.abscissaOfAbsConv_one
  have h := LSeries_hasDerivAt (f := (1 : ℕ → ℂ)) (s := (2 : ℂ))
    (by rw [habs, show (2 : ℂ).re = (2 : ℝ) by norm_num]
        exact EReal.coe_lt_coe_iff.mpr (by norm_num : (1 : ℝ) < 2))
  have hev : riemannZeta =ᶠ[nhds (2 : ℂ)] LSeries (1 : ℕ → ℂ) := by
    have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by simp
    filter_upwards [hopen.mem_nhds hmem] with s hs
    exact (LSeries_one_eq_riemannZeta hs).symm
  exact h.congr_of_eventuallyEq hev

private lemma eta_deriv_eq_f758 : - LSeries (LSeries.logMul (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) 2 = (1 / 2 : ℂ) * Complex.log 2 * riemannZeta 2 + (1 / 2 : ℂ) * deriv riemannZeta 2 := by
  have hη := eta_hasDerivAt_f758
  have hζ := zeta_hasDerivAt_f758
  have hneg : (1 - (2 : ℂ)) = (-1 : ℂ) := by norm_num
  have hc2 : (2 : ℂ) ^ (1 - (2 : ℂ)) = (1 / 2 : ℂ) := by rw [hneg, Complex.cpow_neg_one]; norm_num
  have hlin : HasDerivAt (fun s : ℂ => 1 - s) (-1 : ℂ) 2 := by
    have h0 := (hasDerivAt_const (x := (2 : ℂ)) (c := (1 : ℂ))).sub (hasDerivAt_id (2 : ℂ))
    convert h0 using 1
    · ext s; rfl
    · ring
  have hcpow : HasDerivAt (fun s : ℂ => (2 : ℂ) ^ (1 - s)) ((2 : ℂ) ^ (1 - (2 : ℂ)) * Complex.log 2 * (-1)) 2 :=
    hlin.const_cpow (Or.inl (by norm_num : (2 : ℂ) ≠ 0))
  have hfac : HasDerivAt (fun s : ℂ => 1 - (2 : ℂ) ^ (1 - s)) ((1 / 2 : ℂ) * Complex.log 2) 2 := by have h := (hasDerivAt_const (x := (2 : ℂ)) (c := (1 : ℂ))).sub hcpow; convert h using 1; rw [hc2]; ring
  have hprod := hfac.mul hζ
  have hprod_deriv : deriv (fun s : ℂ => (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) 2 = deriv ((fun s : ℂ => 1 - (2 : ℂ) ^ (1 - s)) * riemannZeta) 2 := by congr 1
  have heq_deriv : deriv (LSeries (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) 2 = deriv (fun s : ℂ => (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) 2 := by
    apply Filter.EventuallyEq.deriv_eq
    have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by simp
    filter_upwards [hopen.mem_nhds hmem] with s hs
    exact eta_relation_f758 s hs
  rw [hη.deriv, hprod_deriv, hprod.deriv] at heq_deriv
  have hhalf : (1 - (2 : ℂ) ^ (1 - (2 : ℂ))) = (1 / 2 : ℂ) := by rw [hc2]; norm_num
  rw [hhalf] at heq_deriv
  rw [hζ.deriv]
  exact heq_deriv

private lemma S_complex_eq_f758 : - deriv riemannZeta 2 / riemannZeta 2 = ((Real.log 2 : ℝ) : ℂ) + ((12 / Real.pi ^ 2 : ℝ) : ℂ) * LSeries (LSeries.logMul (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) 2 := by
  have h := eta_deriv_eq_f758
  have hlog : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2))
  have hd : deriv riemannZeta 2 = - 2 * LSeries (LSeries.logMul (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) 2 - Complex.log 2 * riemannZeta 2 := by
    calc deriv riemannZeta 2
        = 2 * ((1 / 2 : ℂ) * Complex.log 2 * riemannZeta 2 +
            (1 / 2 : ℂ) * deriv riemannZeta 2) - Complex.log 2 * riemannZeta 2 := by ring
      _ = 2 * (- LSeries (LSeries.logMul (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) 2) -
            Complex.log 2 * riemannZeta 2 := by rw [← h]
      _ = - 2 * LSeries (LSeries.logMul (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) 2 -
            Complex.log 2 * riemannZeta 2 := by ring
  rw [hd, hlog, riemannZeta_two]
  have hp : ((Real.pi : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hp2 : ((Real.pi : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 hp
  push_cast
  field_simp
  ring

private lemma eta_logmul_realsum_f758 : LSeries (LSeries.logMul (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) 2 = ((∑' n : ℕ, ((-1 : ℝ) ^ n * (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2) : ℝ)) : ℂ) := by
  have hl : LSeries.abscissaOfAbsConv (LSeries.logMul (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) < (2 : ℂ).re := by simpa [LSeries.abscissaOfAbsConv_logMul] using eta_abscissa_lt_two_f758
  have hsum_term : Summable (LSeries.term (LSeries.logMul (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) 2) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re hl
  have hL : LSeries (LSeries.logMul (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) 2 = ∑' n : ℕ, LSeries.term (LSeries.logMul (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) 2 (n + 1) := by rw [LSeries]; have h := hsum_term.sum_add_tsum_nat_add 1; simpa [LSeries.term_zero] using h.symm
  rw [hL]
  apply tsum_congr
  intro n
  have hn : n + 1 ≠ 0 := by omega
  rw [LSeries.term_of_ne_zero hn]
  have hlog : Complex.log ((n + 1 : ℕ) : ℂ) = ((Real.log ((n : ℝ) + 1)) : ℂ) := by
    have hreal : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [← hreal]
    exact (Complex.ofReal_log (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))).symm
  have hpow_sign : (-1 : ℂ) ^ ((n + 1) + 1) = (-1 : ℂ) ^ n := by rw [show n + 1 + 1 = n + 2 by omega, pow_add, show (-1 : ℂ) ^ 2 = 1 by norm_num, mul_one]
  have hden : (((n + 1 : ℕ) : ℂ) ^ (2 : ℂ)) = ((((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    have hreal : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [← hreal]
    push_cast
    ring
  simp only [LSeries.logMul]
  rw [hlog, hpow_sign, hden]
  push_cast
  ring

private lemma summable_vonMangoldt_div_sq_f758 : Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) := by
  have htail : Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt (n + 2) / (((n + 2 : ℕ) : ℝ) ^ 2)) := by
    have hps : Summable (fun n : ℕ => 4 * (((n : ℝ) + 2) ^ (-(7 / 4) : ℝ))) := by
      have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ (-(7 / 4) : ℝ))) := by rw [Real.summable_nat_rpow]; norm_num
      have h1 := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ (-(7 / 4) : ℝ))) 2).mpr h0
      have h2 : Summable (fun n : ℕ => ((n : ℝ) + 2) ^ (-(7 / 4) : ℝ)) := by refine h1.congr (fun n => ?_); push_cast; ring
      exact h2.mul_left 4
    refine Summable.of_nonneg_of_le ?_ ?_ hps
    · intro n
      exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
    · intro n
      have hx : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      have hΛ := ArithmeticFunction.vonMangoldt_le_log (n := n + 2)
      have hlog : Real.log ((n + 2 : ℕ) : ℝ) ≤ 4 * (((n + 2 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) := by
        have h := Real.log_le_rpow_div hx.le (show (0 : ℝ) < 1 / 4 by norm_num)
        calc Real.log ((n + 2 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) / (1 / 4) := h
          _ = 4 * ((n + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by ring
      have hdiv : 4 * (((n + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) / (((n + 2 : ℕ) : ℝ) ^ 2) = 4 * (((n : ℝ) + 2) ^ (-(7 / 4) : ℝ)) := by
        have heq : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
        rw [heq]
        have hx2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        rw [mul_div_assoc]
        congr 1
        have h2 : (((n : ℝ) + 2) ^ 2 : ℝ) = ((n : ℝ) + 2) ^ ((2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
        rw [h2, ← Real.rpow_sub hx2]
        norm_num
      calc ArithmeticFunction.vonMangoldt (n + 2) / (((n + 2 : ℕ) : ℝ) ^ 2)
          ≤ Real.log ((n + 2 : ℕ) : ℝ) / (((n + 2 : ℕ) : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right hΛ (by positivity)
        _ ≤ 4 * (((n + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) / (((n + 2 : ℕ) : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right hlog (by positivity)
        _ = 4 * (((n : ℝ) + 2) ^ (-(7 / 4) : ℝ)) := hdiv
  exact (summable_nat_add_iff (f := fun n : ℕ =>
    ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) 2).mp htail

private lemma vonMangoldt_tsum_eq_prime_sum_f758 : (∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) = ∑' p : ℕ, (if p.Prime then Real.log p / ((p : ℝ) ^ 2 - 1) else 0) := by
  have hsumm := summable_vonMangoldt_div_sq_f758
  have hsupp : Function.support (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) ⊆ {n | IsPrimePow n} := by
    intro n hn
    have hΛ : ArithmeticFunction.vonMangoldt n ≠ 0 := by intro h; apply hn; simp [h]
    exact ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ
  rw [tsum_eq_tsum_primes_of_support_subset_prime_powers hsumm hsupp]
  have hinner : ∀ p : Nat.Primes, (∑' k : ℕ, ArithmeticFunction.vonMangoldt ((p : ℕ) ^ (k + 1)) / (((p : ℕ) ^ (k + 1) : ℕ) : ℝ) ^ 2) = Real.log (p : ℝ) / (((p : ℝ) ^ 2) - 1) := by
    intro p
    have hp : Nat.Prime (p : ℕ) := p.prop
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hΛp : ArithmeticFunction.vonMangoldt (p : ℕ) = Real.log (p : ℝ) :=
      ArithmeticFunction.vonMangoldt_apply_prime hp
    have hterms : (fun k : ℕ => ArithmeticFunction.vonMangoldt ((p : ℕ) ^ (k + 1)) / (((p : ℕ) ^ (k + 1) : ℕ) : ℝ) ^ 2) = fun k : ℕ => Real.log (p : ℝ) * ((((p : ℝ) ^ 2)⁻¹) ^ (k + 1)) := by
      funext k
      have hΛ : ArithmeticFunction.vonMangoldt ((p : ℕ) ^ (k + 1)) = Real.log (p : ℝ) := by rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega : k + 1 ≠ 0), hΛp]
      rw [hΛ]
      push_cast
      have hsq : ((p : ℝ) ^ (k + 1)) ^ 2 = ((p : ℝ) ^ 2) ^ (k + 1) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      rw [hsq, div_eq_mul_inv, ← inv_pow]
    rw [hterms, tsum_mul_left]
    have hppos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
    have hgt1 : (1 : ℝ) < (p : ℝ) ^ 2 := by nlinarith
    have hr0 : (0 : ℝ) ≤ ((p : ℝ) ^ 2)⁻¹ := by positivity
    have hr1 : ((p : ℝ) ^ 2)⁻¹ < 1 := by have hinvpos : 0 < ((p : ℝ) ^ 2)⁻¹ := inv_pos.mpr hppos; have hmul : ((p : ℝ) ^ 2)⁻¹ * (p : ℝ) ^ 2 = 1 := inv_mul_cancel₀ hppos.ne'; nlinarith
    have hgeom : (∑' k : ℕ, ((((p : ℝ) ^ 2)⁻¹) ^ (k + 1))) = ((p : ℝ) ^ 2 - 1)⁻¹ := by
      have hg := tsum_geometric_of_lt_one hr0 hr1
      have hshift : (∑' k : ℕ, ((((p : ℝ) ^ 2)⁻¹) ^ (k + 1))) = (((p : ℝ) ^ 2)⁻¹) * (∑' k : ℕ, ((((p : ℝ) ^ 2)⁻¹) ^ k)) := by rw [← tsum_mul_left]; apply tsum_congr; intro k; rw [pow_succ']
      rw [hshift, hg]
      have hq1 : ((p : ℝ) ^ 2) - 1 ≠ 0 := by linarith
      field_simp [hppos.ne', hq1]
    rw [hgeom, mul_comm, div_eq_mul_inv]
    ring
  have h1 : (∑' p : Nat.Primes, ∑' k : ℕ, ArithmeticFunction.vonMangoldt ((p : ℕ) ^ (k + 1)) / (((p : ℕ) ^ (k + 1) : ℕ) : ℝ) ^ 2) = ∑' p : Nat.Primes, Real.log (p : ℝ) / (((p : ℝ) ^ 2) - 1) := by apply tsum_congr; exact hinner
  rw [h1]
  have hts : (∑' p : Nat.Primes, Real.log (p : ℝ) / (((p : ℝ) ^ 2) - 1)) = ∑' p : ℕ, (if p.Prime then Real.log (p : ℝ) / (((p : ℝ) ^ 2) - 1) else 0) := by
    change (∑' x : {p : ℕ // p.Prime},
      (fun p : ℕ => Real.log (p : ℝ) / (((p : ℝ) ^ 2) - 1)) (x : ℕ)) = _
    have hsub := tsum_subtype {p : ℕ | p.Prime}
      (fun p : ℕ => Real.log (p : ℝ) / (((p : ℝ) ^ 2) - 1))
    trans ∑' p : ℕ, Set.indicator {p : ℕ | p.Prime}
        (fun p : ℕ => Real.log (p : ℝ) / (((p : ℝ) ^ 2) - 1)) p
    · exact hsub
    · apply tsum_congr
      intro p
      by_cases hp : p.Prime
      · simp [Set.indicator, hp]
      · simp [Set.indicator, hp]
  exact hts

private lemma prime_sum_eq_neg_deriv_re_f758 : (∑' p : ℕ, (if p.Prime then Real.log p / ((p : ℝ) ^ 2 - 1) else 0)) = (- deriv riemannZeta 2 / riemannZeta 2).re := by
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := (2 : ℂ)) (by norm_num)]
  have hsummable : Summable (LSeries.term (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) 2) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)
  rw [LSeries, Complex.re_tsum hsummable]
  have hterm_re : (fun n : ℕ => (LSeries.term (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) 2 n).re) = fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2 := by
    funext n
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero hn]
      have hden : ((n : ℂ) ^ (2 : ℂ)) = ((((n : ℝ) ^ 2 : ℝ) : ℂ)) := by rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; ring
      rw [hden]
      have hcast : ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) / ((((n : ℝ) ^ 2 : ℝ) : ℂ)) = ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.ofReal_re]
  rw [hterm_re]
  exact (vonMangoldt_tsum_eq_prime_sum_f758).symm

private lemma D89_eq_f758 : (List.range 90).filter (fun n => decide (Nat.Prime n)) = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89] := by decide +kernel

private lemma D89_nodup_f758 : ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89] : List ℕ).Nodup := by decide +kernel

private lemma D89_primes_f758 : ∀ p ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89] : List ℕ), Nat.Prime p := by
  intro p hp
  have hmem : p ∈ (List.range 90).filter (fun m => decide (Nat.Prime m)) := by rw [D89_eq_f758]; exact hp
  simpa using (List.mem_filter.mp hmem).2

private lemma D89_le_f758 : ∀ p ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89] : List ℕ), p ≤ 89 := by
  intro p hp
  have hmem : p ∈ (List.range 90).filter (fun m => decide (Nat.Prime m)) := by rw [D89_eq_f758]; exact hp
  have := List.mem_range.mp (List.mem_filter.mp hmem).1
  omega

private lemma D89_pos_f758 : ∀ p ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89] : List ℕ), 0 < p := by intro p hp; exact (D89_primes_f758 p hp).pos

private lemma prime_dvd_list_prod_le_f758 {q B : ℕ} (hq : q.Prime) : ∀ (l : List ℕ), (∀ a ∈ l, 0 < a ∧ a ≤ B) → q ∣ l.prod → q ≤ B := by
  intro l
  induction l with
  | nil => intro _ hd; have h1 := Nat.dvd_one.mp hd; have h2 := hq.two_le; omega
  | cons a t ih =>
    intro hle hd
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · have ha := hle a (by simp)
      exact le_trans (Nat.le_of_dvd ha.1 h) ha.2
    · exact ih (fun b hb => hle b (by simp [hb])) h

private lemma mem_D89_of_prime_f758 (n : ℕ) (hn : n ≤ 89) (hp : Nat.Prime n) : n ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89] : List ℕ) := by
  have hmem : n ∈ (List.range 90).filter (fun m => decide (Nat.Prime m)) := by rw [List.mem_filter]; exact ⟨List.mem_range.mpr (by omega), by simpa using hp⟩
  rwa [D89_eq_f758] at hmem

private lemma M89_eq_f758 : (23768741896345550770650537601358310 : ℕ) = ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89] : List ℕ).prod := by decide +kernel

private lemma prime_iff_gcd_large_89_f758 (n : ℕ) (hn1 : 89 < n) (hn2 : n ≤ 8192) : Nat.Prime n ↔ Nat.gcd n 23768741896345550770650537601358310 = 1 := by
  constructor
  · intro hp
    by_contra hg
    have hpos : 0 < Nat.gcd n 23768741896345550770650537601358310 := Nat.gcd_pos_of_pos_right n (by norm_num)
    have hg1 : Nat.gcd n 23768741896345550770650537601358310 ≠ 1 := hg
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hg1
    have hqn : q ∣ n := hqd.trans (Nat.gcd_dvd_left _ _)
    have hqM : q ∣ 23768741896345550770650537601358310 := hqd.trans (Nat.gcd_dvd_right _ _)
    have hq89 : q ≤ 89 := by rw [M89_eq_f758] at hqM; exact prime_dvd_list_prod_le_f758 (B := 89) hq _ (fun a ha => ⟨D89_pos_f758 a ha, D89_le_f758 a ha⟩) hqM
    have hqeq : q = n := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqn
    omega
  · intro hg
    by_contra hnp
    have hpos : 0 < n := by omega
    have hmin : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
    have hdv : n.minFac ∣ n := Nat.minFac_dvd n
    have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self hpos hnp
    have hle90 : n.minFac ≤ 90 := by
      by_contra h
      have : 91 ≤ n.minFac := by omega
      nlinarith
    have hle89 : n.minFac ≤ 89 := by
      by_contra h
      have h1 : n.minFac = 90 := by omega
      rw [h1] at hmin
      norm_num at hmin
    have hminD : n.minFac ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89] : List ℕ) := mem_D89_of_prime_f758 n.minFac hle89 hmin
    have hmindvd : n.minFac ∣ 23768741896345550770650537601358310 := by rw [M89_eq_f758]; exact List.dvd_prod hminD
    have hgd : n.minFac ∣ Nat.gcd n 23768741896345550770650537601358310 := Nat.dvd_gcd hdv hmindvd
    rw [hg] at hgd
    have hle1 := Nat.le_of_dvd (by norm_num) hgd
    have h2 := hmin.two_le
    omega

private lemma bridge_sum_B_f758 (a len : ℕ) (ha : 90 ≤ a) (hb : a + len ≤ 8192) (F : ℕ → ℤ) : (∑ n ∈ (Finset.Ico a (a + len)).filter Nat.Prime, F n) = (((List.range len).filter (fun i => decide (Nat.gcd (a + i) 23768741896345550770650537601358310 = 1))).map (fun i => F (a + i))).sum := by
  have hnod : ((List.range len).filter (fun i => decide (Nat.gcd (a + i) 23768741896345550770650537601358310 = 1))).Nodup :=
    List.Nodup.filter _ List.nodup_range
  have hset : (((List.range len).filter (fun i => decide (Nat.gcd (a + i) 23768741896345550770650537601358310 = 1))).map (fun i => a + i)).toFinset = (Finset.Ico a (a + len)).filter Nat.Prime := by
    ext n
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range,
      Finset.mem_filter, Finset.mem_Ico, decide_eq_true_eq]
    constructor
    · rintro ⟨i, ⟨hi, hg⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, (prime_iff_gcd_large_89_f758 (a + i) (by omega) (by omega)).mpr hg⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩
      refine ⟨n - a, ⟨by omega, ?_⟩, by omega⟩
      have hna : a + (n - a) = n := by omega
      rw [hna]
      exact (prime_iff_gcd_large_89_f758 n (by omega) (by omega)).mp hp
  have hnod2 : (((List.range len).filter (fun i => decide (Nat.gcd (a + i) 23768741896345550770650537601358310 = 1))).map (fun i => a + i)).Nodup :=
    hnod.map (by intro x y h; change a + x = a + y at h; omega)
  rw [← hset, List.sum_toFinset F hnod2, List.map_map]
  rfl

private lemma log_narrow_upper_v9n4c (m : ℕ) (hm : 1 ≤ m) :
    Real.log m ≤ (Nat.log 2 m : ℝ) * ((6931471805599454 / 10 ^ 16 : ℚ) : ℝ) +
      (∑ k ∈ Finset.range 5, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) *
        (((m : ℝ) - (2 : ℝ) ^ Nat.log 2 m) / ((m : ℝ) + (2 : ℝ) ^ Nat.log 2 m)) ^ (2 * k + 1)) +
      ((m : ℝ) - (2 : ℝ) ^ Nat.log 2 m) ^ 11 /
        (2 * (m : ℝ) * (2 : ℝ) ^ Nat.log 2 m * ((m : ℝ) + (2 : ℝ) ^ Nat.log 2 m) ^ 9) := by
  set b := Nat.log 2 m
  set p : ℝ := (2 : ℝ) ^ b
  have hp : 0 < p := by dsimp [p]; positivity
  have hpm : p ≤ m := by dsimp [p, b]; exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0)
  have hmp : (m : ℝ) ≤ 2 * p := by
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
    have h' : (m : ℝ) < (2 : ℝ) ^ (Nat.log 2 m + 1) := by exact_mod_cast h
    simpa [pow_succ, p, b, mul_comm] using h'.le
  have hmc : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set z : ℝ := ((m : ℝ) - p) / ((m : ℝ) + p)
  have hz : 0 ≤ z := div_nonneg (by linarith) (by positivity)
  have hz' : z ≤ 1 / 3 := by dsimp [z]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨hl, hu⟩ := atanh_bounds_f758 z hz hz' 5
  have heq : Real.log (1 + z) - Real.log (1 - z) = Real.log m - b * Real.log 2 := by
    have hmz : 0 < 1 - z := by linarith
    rw [← Real.log_div (by positivity) hmz.ne']
    have he : (1 + z) / (1 - z) = (m : ℝ) / p := by dsimp [z]; field_simp [hp.ne']; ring
    rw [he, Real.log_div hmc.ne' hp.ne']
    dsimp [p]; rw [Real.log_pow]
  have hlogm : Real.log m = b * Real.log 2 + (Real.log (1 + z) - Real.log (1 - z)) := by linarith
  have h2hi := log_two_bounds16_f758.2
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have htail_eq : 2 * z ^ (2 * 5 + 1) * (1 - z ^ 2)⁻¹ =
      ((m : ℝ) - (2 : ℝ) ^ Nat.log 2 m) ^ 11 /
        (2 * (m : ℝ) * (2 : ℝ) ^ Nat.log 2 m * ((m : ℝ) + (2 : ℝ) ^ Nat.log 2 m) ^ 9) := by
    have h1 : (0 : ℝ) < (m : ℝ) := hmc
    have h2 : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 m := by positivity
    have h3 : (0 : ℝ) < (m : ℝ) + (2 : ℝ) ^ Nat.log 2 m := by positivity
    have hzdef : z = ((m : ℝ) - (2 : ℝ) ^ Nat.log 2 m) / ((m : ℝ) + (2 : ℝ) ^ Nat.log 2 m) := by simp [z, p, b]
    have hz2 : 1 - z ^ 2 = 4 * (m : ℝ) * (2 : ℝ) ^ Nat.log 2 m /
        ((m : ℝ) + (2 : ℝ) ^ Nat.log 2 m) ^ 2 := by
      rw [hzdef]; field_simp [h3.ne']; ring
    have hz11 : z ^ 11 = ((m : ℝ) - (2 : ℝ) ^ Nat.log 2 m) ^ 11 /
        ((m : ℝ) + (2 : ℝ) ^ Nat.log 2 m) ^ 11 := by rw [hzdef, div_pow]
    have hzinv : (1 - z ^ 2)⁻¹ = ((m : ℝ) + (2 : ℝ) ^ Nat.log 2 m) ^ 2 /
        (4 * (m : ℝ) * (2 : ℝ) ^ Nat.log 2 m) := by rw [hz2, inv_div]
    rw [show (2 * 5 + 1) = 11 by norm_num, hz11, hzinv]
    field_simp [h1.ne', h2.ne', h3.ne']
    ring
  calc Real.log m = b * Real.log 2 + (Real.log (1 + z) - Real.log (1 - z)) := hlogm
    _ ≤ b * ((6931471805599454 / 10 ^ 16 : ℚ) : ℝ) +
        ((∑ k ∈ Finset.range 5, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * z ^ (2 * k + 1)) +
          2 * z ^ (2 * 5 + 1) * (1 - z ^ 2)⁻¹) := by
          linarith [hu, mul_le_mul_of_nonneg_left h2hi hb]
    _ = (Nat.log 2 m : ℝ) * ((6931471805599454 / 10 ^ 16 : ℚ) : ℝ) +
        (∑ k ∈ Finset.range 5, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) *
          (((m : ℝ) - (2 : ℝ) ^ Nat.log 2 m) / ((m : ℝ) + (2 : ℝ) ^ Nat.log 2 m)) ^ (2 * k + 1)) +
        ((m : ℝ) - (2 : ℝ) ^ Nat.log 2 m) ^ 11 /
          (2 * (m : ℝ) * (2 : ℝ) ^ Nat.log 2 m * ((m : ℝ) + (2 : ℝ) ^ Nat.log 2 m) ^ 9) := by
          rw [htail_eq]; simp [b, z, p]; ring

private lemma log_tightQ_narrow_upper_v9n4c (m : ℕ) (hm : 1 ≤ m) :
    Real.log m ≤ ((((Nat.log 2 m : ℚ) * (6931471805599454 / 10 ^ 16) +
      (∑ k ∈ Finset.range 5, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) *
        ((((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) / (((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m))) ^ (2 * k + 1))) +
      (((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) ^ 11) /
        (2 * (m : ℚ) * (2 : ℚ) ^ Nat.log 2 m * (((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m) ^ 9))) : ℚ) : ℝ) := by
  have h := log_narrow_upper_v9n4c m hm
  have hcast : ((((Nat.log 2 m : ℚ) * (6931471805599454 / 10 ^ 16) +
      (∑ k ∈ Finset.range 5, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) *
        ((((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) / (((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m))) ^ (2 * k + 1))) +
      (((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) ^ 11) /
        (2 * (m : ℚ) * (2 : ℚ) ^ Nat.log 2 m * (((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m) ^ 9))) : ℚ) : ℝ) =
      (Nat.log 2 m : ℝ) * ((6931471805599454 / 10 ^ 16 : ℚ) : ℝ) +
      (∑ k ∈ Finset.range 5, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) *
        (((m : ℝ) - (2 : ℝ) ^ Nat.log 2 m) / ((m : ℝ) + (2 : ℝ) ^ Nat.log 2 m)) ^ (2 * k + 1)) +
      ((m : ℝ) - (2 : ℝ) ^ Nat.log 2 m) ^ 11 /
        (2 * (m : ℝ) * (2 : ℝ) ^ Nat.log 2 m * ((m : ℝ) + (2 : ℝ) ^ Nat.log 2 m) ^ 9) := by
    push_cast
    ring
  rw [hcast]; exact h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private lemma harmonic4096_upper_int_v9n4c : (∑ k ∈ Finset.range 4096, (((10 ^ 15 : ℕ) + k) / (k + 1))) = (8895103896968381 : ℕ) := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private lemma harmonic4096_upper_v9n4c : harmonic 4096 ≤ (8895103896968381 / 10 ^ 15 : ℚ) := by
  have hint := harmonic4096_upper_int_v9n4c
  unfold harmonic
  have hle : (∑ k ∈ Finset.range 4096, ((↑(k + 1) : ℚ))⁻¹) ≤ ∑ k ∈ Finset.range 4096, ((((10 ^ 15 + k) / (k + 1) : ℕ) : ℚ) / 10 ^ 15) := by
    apply Finset.sum_le_sum
    intro k hk
    have hmod : (10 ^ 15 + k) % (k + 1) ≤ k := Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos k))
    have hprod : (10 ^ 15 : ℕ) ≤ ((10 ^ 15 + k) / (k + 1)) * (k + 1) := by
      have h := Nat.div_add_mod' (10 ^ 15 + k) (k + 1); omega
    have hqprod : (10 ^ 15 : ℚ) ≤ ((((10 ^ 15 + k) / (k + 1) : ℕ) : ℚ)) * (k + 1) := by exact_mod_cast hprod
    have hq := div_le_div_of_nonneg_right hqprod (by positivity : (0 : ℚ) ≤ (10 ^ 15 : ℚ) * (k + 1))
    have hkpos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
    have h15 : (10 ^ 15 : ℚ) ≠ 0 := by norm_num
    have e1 : (10 ^ 15 : ℚ) / (10 ^ 15 * (k + 1)) = ((k + 1 : ℕ) : ℚ)⁻¹ := by field_simp [hkpos.ne', h15]; push_cast; ring
    have e2 : (((((10 ^ 15 + k) / (k + 1) : ℕ) : ℚ)) * (k + 1)) / (10 ^ 15 * (k + 1)) =
        ((((10 ^ 15 + k) / (k + 1) : ℕ) : ℚ)) / 10 ^ 15 := by field_simp [hkpos.ne', h15]
    rw [e1, e2] at hq
    exact hq
  have hsum_eq : (∑ k ∈ Finset.range 4096, ((((10 ^ 15 + k) / (k + 1) : ℕ) : ℚ) / 10 ^ 15)) = (8895103896968381 / 10 ^ 15 : ℚ) := by
    calc (∑ k ∈ Finset.range 4096, ((((10 ^ 15 + k) / (k + 1) : ℕ) : ℚ) / 10 ^ 15))
        = (((∑ k ∈ Finset.range 4096, ((10 ^ 15 + k) / (k + 1))) : ℕ) : ℚ) / 10 ^ 15 := by rw [Nat.cast_sum, Finset.sum_div]
      _ = (8895103896968381 : ℚ) / 10 ^ 15 := by rw [hint]; norm_num
      _ = (8895103896968381 / 10 ^ 15 : ℚ) := by norm_num
  linarith

private lemma gamma_upper_v9n4c : eulerMascheroniConstant ≤ 577215668 / 10 ^ 9 := by
  have h := LeanLab.RieselVaughan1983.gamma_le_emSeq 4095
  have hH : (harmonic 4096 : ℝ) ≤ ((8895103896968381 / 10 ^ 15 : ℚ) : ℝ) := by exact_mod_cast harmonic4096_upper_v9n4c
  have hl : ((6931471805599453 / 10 ^ 16 : ℚ) : ℝ) ≤ Real.log 2 := log_two_bounds16_f758.1
  have he : Real.log (((4095 : ℕ) : ℝ) + 1) = 12 * Real.log 2 := by
    have h4096 : (((4095 : ℕ) : ℝ) + 1) = (4096 : ℝ) := by norm_num
    rw [h4096]
    have h2 : (4096 : ℝ) = (2 : ℝ) ^ 12 := by norm_num
    rw [h2, Real.log_pow]; norm_num
  unfold LeanLab.RieselVaughan1983.emSeq at h
  rw [he] at h
  have h' : eulerMascheroniConstant ≤ (harmonic 4096 : ℝ) - 12 * Real.log 2 - 1 / 8192 + 1 / (8 * (4096 : ℝ) ^ 2) := by
    have hh := h
    have hcast : ((4095 : ℕ) : ℝ) + 1 = (4096 : ℝ) := by norm_num
    rw [hcast] at hh
    have e1 : (1 : ℝ) / (2 * (4096 : ℝ)) = 1 / 8192 := by norm_num
    rw [e1] at hh
    simpa only [Nat.reduceAdd] using hh
  have hlog2 : 12 * ((6931471805599453 / 10 ^ 16 : ℚ) : ℝ) ≤ 12 * Real.log 2 := mul_le_mul_of_nonneg_left hl (by norm_num)
  have hrat : (577215668 / 10 ^ 9 : ℝ) ≥ ((8895103896968381 / 10 ^ 15 : ℚ) : ℝ) - 12 * ((6931471805599453 / 10 ^ 16 : ℚ) : ℝ) - 1 / 8192 + 1 / (8 * (4096 : ℝ) ^ 2) := by norm_num
  linarith

private lemma log_le_root_v9n4c (n : ℕ) (hn : 0 < n) :
    Real.log n ≤ 3 * (n : ℝ) ^ (1 / 3 : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have h := Real.add_one_le_exp (Real.log n / 3)
  rw [Real.rpow_def_of_pos hn0]
  have he : Real.exp (Real.log n / 3) = Real.exp (Real.log n * (1 / 3 : ℝ)) := by congr 1; ring
  rw [he] at h
  linarith

private lemma summable_Sterm_v9n4c :
    Summable (fun p : ℕ => if p.Prime then Real.log p / ((p : ℝ) ^ 2 - 1) else 0) := by
  have hpow : Summable (fun p : ℕ => 4 * (p : ℝ) ^ (-(5 / 3 : ℝ))) :=
    (Real.summable_nat_rpow.mpr (by norm_num : (-(5 / 3 : ℝ)) < -1)).mul_left 4
  refine Summable.of_nonneg_of_le ?_ ?_ hpow
  · intro p
    by_cases hp : p.Prime
    · rw [if_pos hp]
      have hp2r : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hp0 : (0 : ℝ) < p := by linarith
      have hd : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by nlinarith only [hp2r, hp0]
      exact div_nonneg (Real.log_nonneg (by linarith)) hd.le
    · rw [if_neg hp]
  · intro p
    by_cases hp : p.Prime
    · rw [if_pos hp]
      have hp2r : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hp0 : (0 : ℝ) < p := by linarith
      have hd : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by nlinarith only [hp2r, hp0]
      have hlog := log_le_root_v9n4c p hp.pos
      have hp2sq : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith only [hp2r]
      have hge : ((3 : ℝ) / 4) * (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 - 1 := by nlinarith only [hp2sq]
      have hpow_le : ((p : ℝ) ^ 2) * (p : ℝ) ^ (-(5 / 3 : ℝ)) = (p : ℝ) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast p 2, ← Real.rpow_add hp0]
        norm_num
      rw [div_le_iff₀ hd]
      have hmul2 : 3 * (p : ℝ) ^ (1 / 3 : ℝ) ≤ 4 * (p : ℝ) ^ (-(5 / 3 : ℝ)) * ((p : ℝ) ^ 2 - 1) := by
        calc 3 * (p : ℝ) ^ (1 / 3 : ℝ) = 4 * ((p : ℝ) ^ (-(5 / 3 : ℝ)) * (((3 : ℝ) / 4) * (p : ℝ) ^ 2)) := by rw [← hpow_le]; ring
          _ ≤ 4 * ((p : ℝ) ^ (-(5 / 3 : ℝ)) * ((p : ℝ) ^ 2 - 1)) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              exact mul_le_mul_of_nonneg_left hge (Real.rpow_nonneg hp0.le _)
          _ = 4 * (p : ℝ) ^ (-(5 / 3 : ℝ)) * ((p : ℝ) ^ 2 - 1) := by ring
      linarith
    · rw [if_neg hp]; exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg p) _)

private lemma summable_Bterm_v9n4c :
    Summable (fun p : ℕ => if p.Prime then Real.log p / ((p : ℝ) * ((p : ℝ) ^ 2 - 1)) else 0) := by
  refine summable_Sterm_v9n4c.of_nonneg_of_le ?_ ?_
  · intro p
    by_cases hp : p.Prime
    · rw [if_pos hp]
      have hp2r : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hp0 : (0 : ℝ) < p := by linarith
      have hd : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by nlinarith only [hp2r, hp0]
      exact div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
    · rw [if_neg hp]
  · intro p
    by_cases hp : p.Prime
    · rw [if_pos hp, if_pos hp]
      have hp2r : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hp0 : (0 : ℝ) < p := by linarith
      have hlog0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
      have hd : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by nlinarith only [hp2r, hp0]
      have hd2 : (0 : ℝ) < (p : ℝ) * ((p : ℝ) ^ 2 - 1) := by positivity
      rw [div_le_div_iff₀ hd2 hd]
      have hle2 : (p : ℝ) ^ 2 - 1 ≤ (p : ℝ) * ((p : ℝ) ^ 2 - 1) := by nlinarith only [hp2r, hd]
      exact mul_le_mul_of_nonneg_left hle2 hlog0
    · rw [if_neg hp, if_neg hp]

private lemma D0_upper_v9n4c : (∑ j ∈ Finset.range 1, (-1 : ℝ) ^ j * ((0 : ℕ).choose j : ℝ) * (Real.log (((8 + j : ℕ) : ℝ) + 1) / (((8 + j : ℕ) : ℝ) + 1) ^ 2)) ≤ (27126229349863 / 1000000000000000 : ℝ) := by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; have h9 := b_bd_9_f758; simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ] at *; norm_num at h9 ⊢; linarith [h9.1, h9.2]
private lemma D1_upper_v9n4c : (∑ j ∈ Finset.range 2, (-1 : ℝ) ^ j * ((1 : ℕ).choose j : ℝ) * (Real.log (((8 + j : ℕ) : ℝ) + 1) / (((8 + j : ℕ) : ℝ) + 1) ^ 2)) ≤ (4100378419923 / 1000000000000000 : ℝ) := by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; have h9 := b_bd_9_f758; have h10 := b_bd_10_f758; simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ] at *; norm_num at h9 h10 ⊢; linarith [h9.1, h9.2, h10.1, h10.2]
private lemma D2_upper_v9n4c : (∑ j ∈ Finset.range 3, (-1 : ℝ) ^ j * ((2 : ℕ).choose j : ℝ) * (Real.log (((8 + j : ℕ) : ℝ) + 1) / (((8 + j : ℕ) : ℝ) + 1) ^ 2)) ≤ (891843794124 / 1000000000000000 : ℝ) := by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; have h9 := b_bd_9_f758; have h10 := b_bd_10_f758; have h11 := b_bd_11_f758; simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ] at *; norm_num at h9 h10 h11 ⊢; linarith [h9.1, h9.2, h10.1, h10.2, h11.1, h11.2]
private lemma D3_upper_v9n4c : (∑ j ∈ Finset.range 4, (-1 : ℝ) ^ j * ((3 : ℕ).choose j : ℝ) * (Real.log (((8 + j : ℕ) : ℝ) + 1) / (((8 + j : ℕ) : ℝ) + 1) ^ 2)) ≤ (244329293383 / 1000000000000000 : ℝ) := by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; have h9 := b_bd_9_f758; have h10 := b_bd_10_f758; have h11 := b_bd_11_f758; have h12 := b_bd_12_f758; simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ] at *; norm_num at h9 h10 h11 h12 ⊢; linarith [h9.1, h9.2, h10.1, h10.2, h11.1, h11.2, h12.1, h12.2]
private lemma D4_upper_v9n4c : (∑ j ∈ Finset.range 5, (-1 : ℝ) ^ j * ((4 : ℕ).choose j : ℝ) * (Real.log (((8 + j : ℕ) : ℝ) + 1) / (((8 + j : ℕ) : ℝ) + 1) ^ 2)) ≤ (78753871542 / 1000000000000000 : ℝ) := by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; have h9 := b_bd_9_f758; have h10 := b_bd_10_f758; have h11 := b_bd_11_f758; have h12 := b_bd_12_f758; have h13 := b_bd_13_f758; simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ] at *; norm_num at h9 h10 h11 h12 h13 ⊢; linarith [h9.1, h9.2, h10.1, h10.2, h11.1, h11.2, h12.1, h12.2, h13.1, h13.2]
private lemma D5_upper_v9n4c : (∑ j ∈ Finset.range 6, (-1 : ℝ) ^ j * ((5 : ℕ).choose j : ℝ) * (Real.log (((8 + j : ℕ) : ℝ) + 1) / (((8 + j : ℕ) : ℝ) + 1) ^ 2)) ≤ (28673403046 / 1000000000000000 : ℝ) := by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; have h9 := b_bd_9_f758; have h10 := b_bd_10_f758; have h11 := b_bd_11_f758; have h12 := b_bd_12_f758; have h13 := b_bd_13_f758; have h14 := b_bd_14_f758; simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ] at *; norm_num at h9 h10 h11 h12 h13 h14 ⊢; linarith [h9.1, h9.2, h10.1, h10.2, h11.1, h11.2, h12.1, h12.2, h13.1, h13.2, h14.1, h14.2]
private lemma D6_upper_v9n4c : (∑ j ∈ Finset.range 7, (-1 : ℝ) ^ j * ((6 : ℕ).choose j : ℝ) * (Real.log (((8 + j : ℕ) : ℝ) + 1) / (((8 + j : ℕ) : ℝ) + 1) ^ 2)) ≤ (11481142199 / 1000000000000000 : ℝ) := by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; have h9 := b_bd_9_f758; have h10 := b_bd_10_f758; have h11 := b_bd_11_f758; have h12 := b_bd_12_f758; have h13 := b_bd_13_f758; have h14 := b_bd_14_f758; have h15 := b_bd_15_f758; simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ] at *; norm_num at h9 h10 h11 h12 h13 h14 h15 ⊢; linarith [h9.1, h9.2, h10.1, h10.2, h11.1, h11.2, h12.1, h12.2, h13.1, h13.2, h14.1, h14.2, h15.1, h15.2]
private lemma D7_upper_v9n4c : (∑ j ∈ Finset.range 8, (-1 : ℝ) ^ j * ((7 : ℕ).choose j : ℝ) * (Real.log (((8 + j : ℕ) : ℝ) + 1) / (((8 + j : ℕ) : ℝ) + 1) ^ 2)) ≤ (4962157749 / 1000000000000000 : ℝ) := by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; have h9 := b_bd_9_f758; have h10 := b_bd_10_f758; have h11 := b_bd_11_f758; have h12 := b_bd_12_f758; have h13 := b_bd_13_f758; have h14 := b_bd_14_f758; have h15 := b_bd_15_f758; have h16 := b_bd_16_f758; simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ] at *; norm_num at h9 h10 h11 h12 h13 h14 h15 h16 ⊢; linarith [h9.1, h9.2, h10.1, h10.2, h11.1, h11.2, h12.1, h12.2, h13.1, h13.2, h14.1, h14.2, h15.1, h15.2, h16.1, h16.2]
private lemma D8_upper_v9n4c : (∑ j ∈ Finset.range 9, (-1 : ℝ) ^ j * ((8 : ℕ).choose j : ℝ) * (Real.log (((8 + j : ℕ) : ℝ) + 1) / (((8 + j : ℕ) : ℝ) + 1) ^ 2)) ≤ (2283427380 / 1000000000000000 : ℝ) := by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; have h9 := b_bd_9_f758; have h10 := b_bd_10_f758; have h11 := b_bd_11_f758; have h12 := b_bd_12_f758; have h13 := b_bd_13_f758; have h14 := b_bd_14_f758; have h15 := b_bd_15_f758; have h16 := b_bd_16_f758; have h17 := b_bd_17_f758; simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ] at *; norm_num at h9 h10 h11 h12 h13 h14 h15 h16 h17 ⊢; linarith [h9.1, h9.2, h10.1, h10.2, h11.1, h11.2, h12.1, h12.2, h13.1, h13.2, h14.1, h14.2, h15.1, h15.2, h16.1, h16.2, h17.1, h17.2]

private lemma S0_upper_v9n4c : (∑ n ∈ Finset.range 8, (-1 : ℝ) ^ n * (Real.log (((n : ℝ) + 1)) / (((n : ℝ) + 1) ^ 2))) ≤ (-116034562572578 / 1000000000000000 : ℝ) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h2 := b_bd_2_f758
  have h3 := b_bd_3_f758
  have h4 := b_bd_4_f758
  have h5 := b_bd_5_f758
  have h6 := b_bd_6_f758
  have h7 := b_bd_7_f758
  have h8 := b_bd_8_f758
  norm_num at h2 h3 h4 h5 h6 h7 h8 ⊢
  linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2, h7.1, h7.2, h8.1, h8.2, Real.log_one]

private lemma alt_sum_upper_v9n4c :
    (∑' n : ℕ, (-1 : ℝ) ^ n * (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2)) ≤ (-2074963506279271 / 20480000000000000 : ℝ) := by
  set b : ℕ → ℝ := fun n : ℕ => Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2 with hb
  have hsum : Summable b := by rw [hb]; exact summable_b_lin_f758
  have hsum_alt : Summable (fun n : ℕ => (-1 : ℝ) ^ n * b n) := hsum.alternating
  have hcsum : Summable (fun n : ℕ => b (8 + n)) := by have h := (summable_nat_add_iff (f := b) 8).mpr hsum; exact h.congr (fun n => by rw [add_comm])
  set c : ℕ → ℝ := fun n => b (8 + n) with hc
  have heid := euler_identity_f758 c hcsum 9
  have hder : ∀ j ≤ 10, ∀ x > 8, 0 ≤ (-1 : ℝ) ^ j * iteratedDeriv j (fun y : ℝ => Real.log y / y ^ 2) x := by
    intro j hj x hx
    rw [iteratedDeriv_log_div_sq_f758 j (by linarith)]
    have hp : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
    have hsign2 : (-1 : ℝ) ^ j * ((-1 : ℝ) ^ j * ((j + 1).factorial : ℝ) * (Real.log x - ((harmonic (j + 1) : ℚ) : ℝ) + 1) / x ^ (j + 2)) = ((j + 1).factorial : ℝ) * (Real.log x - ((harmonic (j + 1) : ℚ) : ℝ) + 1) / x ^ (j + 2) := by
      calc (-1 : ℝ) ^ j * ((-1 : ℝ) ^ j * ((j + 1).factorial : ℝ) *
            (Real.log x - ((harmonic (j + 1) : ℚ) : ℝ) + 1) / x ^ (j + 2))
          = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) * ((j + 1).factorial : ℝ) *
              (Real.log x - ((harmonic (j + 1) : ℚ) : ℝ) + 1) / x ^ (j + 2) := by ring
        _ = ((j + 1).factorial : ℝ) *
              (Real.log x - ((harmonic (j + 1) : ℚ) : ℝ) + 1) / x ^ (j + 2) := by
            rw [hp, one_mul]
    rw [hsign2]
    apply div_nonneg
    · apply mul_nonneg (Nat.cast_nonneg _)
      have hlogx : Real.log 8 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
      have hlog8 : Real.log 8 = 3 * Real.log 2 := by rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      have hharm_mono : ∀ a c : ℕ, a ≤ c → harmonic a ≤ harmonic c := by
        intro a c hac
        unfold harmonic
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hac)
        intro i hi hni
        have h0 : (0 : ℚ) ≤ ((i + 1 : ℕ) : ℚ) := by positivity
        exact inv_nonneg.mpr h0
      have hH : ((harmonic (j + 1) : ℚ) : ℝ) ≤ (304 / 100 : ℝ) := by
        have hm : harmonic (j + 1) ≤ harmonic 11 := hharm_mono (j + 1) 11 (by omega)
        have h11 : (harmonic 11 : ℚ) < (304 / 100 : ℚ) := by norm_num [harmonic, Finset.sum_range_succ]
        have hmr : ((harmonic (j + 1) : ℚ) : ℝ) ≤ ((harmonic 11 : ℚ) : ℝ) := by exact_mod_cast hm
        have h11r : ((harmonic 11 : ℚ) : ℝ) < (304 / 100 : ℝ) := by
          have h11q : ((harmonic 11 : ℚ) : ℝ) < ((304 / 100 : ℚ) : ℝ) := by exact_mod_cast h11
          have h11eq : ((304 / 100 : ℚ) : ℝ) = (304 / 100 : ℝ) := by norm_num
          simpa [h11eq] using h11q
        linarith
      have hl2 := log_two_bounds16_f758.1
      linarith
    · positivity
  have hdiff : ∀ j ≤ 10, ∀ x > 8, DifferentiableAt ℝ (iteratedDeriv j (fun y : ℝ => Real.log y / y ^ 2)) x := by intro j hj x hx; exact differentiableAt_iteratedDeriv_log_div_sq_f758 j (by linarith)
  have hfd := fd_sign_antitone_f758 9 10 (by omega) (fun y : ℝ => Real.log y / y ^ 2) 8 hder hdiff
  set g : ℕ → ℝ := fun n : ℕ => ∑ j ∈ Finset.range 10, (-1 : ℝ) ^ j * ((9 : ℕ).choose j : ℝ) * (Real.log ((n : ℝ) + 9 + j) / ((n : ℝ) + 9 + j) ^ 2) with hg
  have hg_nonneg : ∀ n : ℕ, 0 ≤ g n := by intro n; have := hfd.1 ((n : ℝ) + 9) (by linarith [Nat.cast_nonneg (α := ℝ) n]); simpa [hg, add_assoc] using this
  have hg_anti : Antitone g := by
    intro a c hac
    have ha : (8 : ℝ) < (a : ℝ) + 9 := by linarith [Nat.cast_nonneg (α := ℝ) a]
    have hc : (8 : ℝ) < (c : ℝ) + 9 := by linarith [Nat.cast_nonneg (α := ℝ) c]
    have hle : (a : ℝ) + 9 ≤ (c : ℝ) + 9 := by exact_mod_cast (by omega : a + 9 ≤ c + 9)
    have := hfd.2 ha hc hle
    simpa [hg, add_assoc] using this
  have hgb : ∀ (n j : ℕ), (Real.log ((n : ℝ) + 9 + j) / ((n : ℝ) + 9 + j) ^ 2) = b ((n + 8) + j) := by intro n j; simp only [b]; congr 2 <;> push_cast <;> ring
  have hg_summ : Summable g := by
    have hD := summable_D_f758 b hsum 9
    have hshift := (summable_nat_add_iff (f := fun n : ℕ => ∑ j ∈ Finset.range 10, (-1 : ℝ) ^ j * ((9 : ℕ).choose j : ℝ) * b (n + j)) 8).mpr hD
    refine hshift.congr (fun n => ?_)
    simp only [hg]
    apply Finset.sum_congr rfl
    intro j _
    rw [hgb n j]
  have hTbound := alt_bound_f758 g hg_anti hg_summ
  have hg0 : g 0 ≤ (1107170183 / 1000000000000000 : ℝ) := by
    have hg0eq : g 0 = ∑ j ∈ Finset.range 10, (-1 : ℝ) ^ j * ((9 : ℕ).choose j : ℝ) * (Real.log (((8 + j : ℕ) : ℝ) + 1) / (((8 + j : ℕ) : ℝ) + 1) ^ 2) := by
      simp only [hg, Nat.cast_zero, zero_add]
      apply Finset.sum_congr rfl
      intro j _
      apply congrArg (fun x : ℝ => (-1 : ℝ) ^ j * ((9 : ℕ).choose j : ℝ) * x)
      have harg : (9 : ℝ) + (j : ℝ) = (((8 + j : ℕ) : ℝ) + 1) := by push_cast; ring
      rw [harg]
    rw [hg0eq]; exact D9_upper_f758
  have hTup : (∑' n : ℕ, (-1 : ℝ) ^ n * g n) ≤ (1107170183 / 1000000000000000 : ℝ) := by
    have h1 := (abs_le.mp hTbound).2; linarith
  have hRemEq : (∑' n : ℕ, (-1 : ℝ) ^ n * ∑ j ∈ Finset.range 10, (-1 : ℝ) ^ j * ((9 : ℕ).choose j : ℝ) * c (n + j)) = ∑' n : ℕ, (-1 : ℝ) ^ n * g n := by
    apply tsum_congr; intro n; congr 1; simp only [hg]; apply Finset.sum_congr rfl; intro j _; congr 1; simp only [c, b]; congr 2 <;> push_cast <;> ring
  have hLup : (∑ k ∈ Finset.range 9, (1 / (2 : ℝ) ^ (k + 1)) * (match k with | 0 => (27126229349863 / 1000000000000000 : ℝ) | 1 => (4100378419923 / 1000000000000000 : ℝ) | 2 => (891843794124 / 1000000000000000 : ℝ) | 3 => (244329293383 / 1000000000000000 : ℝ) | 4 => (78753871542 / 1000000000000000 : ℝ) | 5 => (28673403046 / 1000000000000000 : ℝ) | 6 => (11481142199 / 1000000000000000 : ℝ) | 7 => (4962157749 / 1000000000000000 : ℝ) | 8 => (2283427380 / 1000000000000000 : ℝ) | _ => 0)) = 3767803636503989 / 256000000000000000 := by norm_num [Finset.sum_range_succ]
  have hsumup : (∑ k ∈ Finset.range 9, (1 / (2 : ℝ) ^ (k + 1)) * (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * ((k : ℕ).choose j : ℝ) * c (0 + j))) ≤ ∑ k ∈ Finset.range 9, (1 / (2 : ℝ) ^ (k + 1)) * (match k with | 0 => (27126229349863 / 1000000000000000 : ℝ) | 1 => (4100378419923 / 1000000000000000 : ℝ) | 2 => (891843794124 / 1000000000000000 : ℝ) | 3 => (244329293383 / 1000000000000000 : ℝ) | 4 => (78753871542 / 1000000000000000 : ℝ) | 5 => (28673403046 / 1000000000000000 : ℝ) | 6 => (11481142199 / 1000000000000000 : ℝ) | 7 => (4962157749 / 1000000000000000 : ℝ) | 8 => (2283427380 / 1000000000000000 : ℝ) | _ => 0) := by
    refine Finset.sum_le_sum (fun k hk => ?_)
    have hklt : k < 9 := Finset.mem_range.mp hk
    interval_cases k
    · have h := D0_upper_v9n4c; simpa [c, b, add_assoc] using mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (0 + 1))
    · simpa [c, b] using mul_le_mul_of_nonneg_left D1_upper_v9n4c (by norm_num : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (1 + 1))
    · simpa [c, b] using mul_le_mul_of_nonneg_left D2_upper_v9n4c (by norm_num : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (2 + 1))
    · simpa [c, b] using mul_le_mul_of_nonneg_left D3_upper_v9n4c (by norm_num : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (3 + 1))
    · simpa [c, b] using mul_le_mul_of_nonneg_left D4_upper_v9n4c (by norm_num : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (4 + 1))
    · simpa [c, b] using mul_le_mul_of_nonneg_left D5_upper_v9n4c (by norm_num : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (5 + 1))
    · simpa [c, b] using mul_le_mul_of_nonneg_left D6_upper_v9n4c (by norm_num : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (6 + 1))
    · simpa [c, b] using mul_le_mul_of_nonneg_left D7_upper_v9n4c (by norm_num : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (7 + 1))
    · simpa [c, b] using mul_le_mul_of_nonneg_left D8_upper_v9n4c (by norm_num : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (8 + 1))
  have htail_eq : (∑' n : ℕ, (-1 : ℝ) ^ n * c n) = (∑' n : ℕ, (-1 : ℝ) ^ n * b n) - ∑ i ∈ Finset.range 8, (-1 : ℝ) ^ i * b i := by
    have hsh : (∑' n : ℕ, (-1 : ℝ) ^ n * c n) = ∑' n : ℕ, (-1 : ℝ) ^ (n + 8) * b (n + 8) := by
      apply tsum_congr; intro n; simp only [c]; rw [show 8 + n = n + 8 by omega]
      have hp : (-1 : ℝ) ^ (n + 8) = (-1 : ℝ) ^ n := by rw [pow_add]; norm_num
      rw [hp]
    rw [hsh]
    have hsplit := hsum_alt.sum_add_tsum_nat_add 8
    linarith
  have hEuler_up : (∑' n : ℕ, (-1 : ℝ) ^ n * c n) ≤ 7535608380178161 / 512000000000000000 := by
    rw [heid, hRemEq]
    have hTmul : (1 / (2 : ℝ) ^ 9) * (∑' n : ℕ, (-1 : ℝ) ^ n * g n) ≤ (1 / (2 : ℝ) ^ 9) * (1107170183 / 1000000000000000 : ℝ) :=
      mul_le_mul_of_nonneg_left hTup (by norm_num)
    rw [show (7535608380178161 / 512000000000000000 : ℝ) = (∑ k ∈ Finset.range 9, (1 / (2 : ℝ) ^ (k + 1)) * (match k with | 0 => (27126229349863 / 1000000000000000 : ℝ) | 1 => (4100378419923 / 1000000000000000 : ℝ) | 2 => (891843794124 / 1000000000000000 : ℝ) | 3 => (244329293383 / 1000000000000000 : ℝ) | 4 => (78753871542 / 1000000000000000 : ℝ) | 5 => (28673403046 / 1000000000000000 : ℝ) | 6 => (11481142199 / 1000000000000000 : ℝ) | 7 => (4962157749 / 1000000000000000 : ℝ) | 8 => (2283427380 / 1000000000000000 : ℝ) | _ => 0)) + (1 / (2 : ℝ) ^ 9) * (1107170183 / 1000000000000000 : ℝ) by rw [hLup]; norm_num]
    exact add_le_add hsumup hTmul
  have hS0' : (∑ i ∈ Finset.range 8, (-1 : ℝ) ^ i * b i) ≤ (-116034562572578 / 1000000000000000 : ℝ) := by simpa [b] using S0_upper_v9n4c
  have hAeq : (∑' n : ℕ, (-1 : ℝ) ^ n * b n) = (∑ i ∈ Finset.range 8, (-1 : ℝ) ^ i * b i) + (∑' n : ℕ, (-1 : ℝ) ^ n * c n) := by linarith [htail_eq]
  rw [hAeq]
  have hfin : (-2074963506279271 / 20480000000000000 : ℝ) = (-116034562572578 / 1000000000000000 : ℝ) + 7535608380178161 / 512000000000000000 := by norm_num
  rw [hfin]
  linarith

private lemma pi_sq_recip_lower_v9n4c : (1215854203708 / 10 ^ 12 : ℝ) ≤ 12 / Real.pi ^ 2 := by
  have hpi := Real.pi_lt_d20
  have hpi0 : (0 : ℝ) < Real.pi := Real.pi_pos
  have hup0 : (0 : ℝ) ≤ 314159265358979323847 / 10 ^ 20 := by norm_num
  have hsq : Real.pi ^ 2 ≤ (314159265358979323847 / 10 ^ 20 : ℝ) ^ 2 := by nlinarith [hpi, hpi0]
  have h1 : 12 / (314159265358979323847 / 10 ^ 20 : ℝ) ^ 2 ≤ 12 / Real.pi ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hsq, hpi0]
  have h2 : (1215854203708 / 10 ^ 12 : ℝ) ≤ 12 / (314159265358979323847 / 10 ^ 20 : ℝ) ^ 2 := by norm_num
  linarith

private lemma S_upper_v9n4c :
    (∑' p : ℕ, (if p.Prime then Real.log p / ((p : ℝ) ^ 2 - 1) else 0)) ≤ (569960994 / 10 ^ 9 : ℝ) := by
  rw [prime_sum_eq_neg_deriv_re_f758, S_complex_eq_f758]
  rw [Complex.add_re, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [eta_logmul_realsum_f758, ← Complex.ofReal_tsum]
  simp only [Complex.ofReal_re]
  set Ab : ℝ := ∑' n : ℕ, (-1 : ℝ) ^ n * (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2) with hAb
  have hAup : Ab ≤ (-2074963506279271 / 20480000000000000 : ℝ) := alt_sum_upper_v9n4c
  have hlog2 := log_two_bounds16_f758.2
  have hc0 : (0 : ℝ) ≤ (12 : ℝ) / Real.pi ^ 2 := by positivity
  have hcu : (1215854203708 / 10 ^ 12 : ℝ) ≤ (12 : ℝ) / Real.pi ^ 2 := pi_sq_recip_lower_v9n4c
  have hmul1 : ((12 : ℝ) / Real.pi ^ 2) * Ab ≤ ((12 : ℝ) / Real.pi ^ 2) * (-2074963506279271 / 20480000000000000 : ℝ) :=
    mul_le_mul_of_nonneg_left hAup hc0
  have hmul2 : ((12 : ℝ) / Real.pi ^ 2) * (-2074963506279271 / 20480000000000000 : ℝ) ≤
      (1215854203708 / 10 ^ 12 : ℝ) * (-2074963506279271 / 20480000000000000 : ℝ) := by nlinarith [hcu]
  have hnum : ((6931471805599454 / 10 ^ 16 : ℚ) : ℝ) + (1215854203708 / 10 ^ 12 : ℝ) * (-2074963506279271 / 20480000000000000 : ℝ) ≤ (569960994 / 10 ^ 9 : ℝ) := by norm_num
  linarith

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private lemma B_up_small_v9n4c : (([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89] : List ℕ).map (fun n => ⌈(((Nat.log 2 (n) : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 5, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((((n) : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 (n)) / ((((n) : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 (n))) ^ (2 * k + 1))) + ((((((n) : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 (n)) ^ 11) / (2 * (((n) : ℕ) : ℚ) * (2 : ℚ) ^ Nat.log 2 (n) * (((((n) : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 (n)) ^ 9))))) * 10 ^ 15 / ((((n) : ℕ) : ℚ) * ((((n) : ℕ) : ℚ) ^ 2 - 1))⌉)).sum = (185349636241016 : ℤ) := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private lemma B_up_blk_0_v9n4c : (((List.range 4000).filter (fun i => decide (Nat.gcd (90 + i) 23768741896345550770650537601358310 = 1))).map (fun i => ⌈(((Nat.log 2 (90 + i) : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 5, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((((90 + i) : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 (90 + i)) / ((((90 + i) : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 (90 + i))) ^ (2 * k + 1))) + ((((((90 + i) : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 (90 + i)) ^ 11) / (2 * (((90 + i) : ℕ) : ℚ) * (2 : ℚ) ^ Nat.log 2 (90 + i) * (((((90 + i) : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 (90 + i)) ^ 9))))) * 10 ^ 15 / ((((90 + i) : ℕ) : ℚ) * ((((90 + i) : ℕ) : ℚ) ^ 2 - 1))⌉)).sum = (55957612757 : ℤ) := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private lemma B_up_blk_1_v9n4c : (((List.range 4102).filter (fun i => decide (Nat.gcd (4090 + i) 23768741896345550770650537601358310 = 1))).map (fun i => ⌈(((Nat.log 2 (4090 + i) : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 5, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((((4090 + i) : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 (4090 + i)) / ((((4090 + i) : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 (4090 + i))) ^ (2 * k + 1))) + ((((((4090 + i) : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 (4090 + i)) ^ 11) / (2 * (((4090 + i) : ℕ) : ℚ) * (2 : ℚ) ^ Nat.log 2 (4090 + i) * (((((4090 + i) : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 (4090 + i)) ^ 9))))) * 10 ^ 15 / ((((4090 + i) : ℕ) : ℚ) * ((((4090 + i) : ℕ) : ℚ) ^ 2 - 1))⌉)).sum = (22208573 : ℤ) := by decide +kernel

private lemma rat_le_ceil_cast_v9n4c (q : ℚ) : q ≤ ((⌈q⌉ : ℤ) : ℝ) := by
  have h : q ≤ ((⌈q⌉ : ℤ) : ℚ) := Int.le_ceil q
  exact_mod_cast h

private lemma le_div_ceil_rat_v9n4c (q d : ℚ) (hd : 0 < d) :
    (q : ℝ) / (d : ℝ) ≤ ((⌈q * 10 ^ 15 / d⌉ : ℤ) : ℝ) / 10 ^ 15 := by
  have hq : (q : ℝ) * 10 ^ 15 / (d : ℝ) ≤ ((⌈q * 10 ^ 15 / d⌉ : ℤ) : ℝ) := by
    have h := Int.le_ceil (q * 10 ^ 15 / d)
    have h' : (((q * 10 ^ 15 / d : ℚ)) : ℝ) ≤ (((⌈q * 10 ^ 15 / d⌉ : ℤ) : ℚ) : ℝ) := by exact_mod_cast h
    have e : (((q * 10 ^ 15 / d : ℚ)) : ℝ) = (q : ℝ) * 10 ^ 15 / (d : ℝ) := by push_cast; ring
    rw [e] at h'; simpa using h'
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  calc (q : ℝ) / (d : ℝ) = ((q : ℝ) * 10 ^ 15 / (d : ℝ)) / 10 ^ 15 := by field_simp [hdR.ne']
    _ ≤ ((⌈q * 10 ^ 15 / d⌉ : ℤ) : ℝ) / 10 ^ 15 := div_le_div_of_nonneg_right hq (by norm_num)

private lemma B_upper_sum_v9n4c :
    (∑ n ∈ (Finset.Ico 2 8192).filter Nat.Prime, ⌈(((Nat.log 2 (n) : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 5, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((((n) : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 (n)) / ((((n) : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 (n))) ^ (2 * k + 1))) + ((((((n) : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 (n)) ^ 11) / (2 * (((n) : ℕ) : ℚ) * (2 : ℚ) ^ Nat.log 2 (n) * (((((n) : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 (n)) ^ 9))))) * 10 ^ 15 / ((((n) : ℕ) : ℚ) * ((((n) : ℕ) : ℚ) ^ 2 - 1))⌉) = (185405616062346 : ℤ) := by
  rw [Finset.sum_filter]
  set H : ℕ → ℤ := fun n => if Nat.Prime n then ⌈(((Nat.log 2 (n) : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 5, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((((n) : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 (n)) / ((((n) : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 (n))) ^ (2 * k + 1))) + ((((((n) : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 (n)) ^ 11) / (2 * (((n) : ℕ) : ℚ) * (2 : ℚ) ^ Nat.log 2 (n) * (((((n) : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 (n)) ^ 9))))) * 10 ^ 15 / ((((n) : ℕ) : ℚ) * ((((n) : ℕ) : ℚ) ^ 2 - 1))⌉ else 0 with hH
  change (∑ n ∈ Finset.Ico 2 8192, H n) = (185405616062346 : ℤ)
  have hsplit1 : (∑ n ∈ Finset.Ico 2 8192, H n) = (∑ n ∈ Finset.Ico 2 90, H n) + (∑ n ∈ Finset.Ico 90 8192, H n) :=
    (Finset.sum_Ico_consecutive H (by omega) (by omega)).symm
  have hsplit2 : (∑ n ∈ Finset.Ico 90 8192, H n) = (∑ n ∈ Finset.Ico 90 4090, H n) + (∑ n ∈ Finset.Ico 4090 8192, H n) :=
    (Finset.sum_Ico_consecutive H (by omega) (by omega)).symm
  rw [hsplit1, hsplit2]
  have hsmall : (∑ n ∈ Finset.Ico 2 90, H n) = (185349636241016 : ℤ) := by
    rw [hH, ← Finset.sum_filter]
    have hset : (Finset.Ico 2 90).filter Nat.Prime = ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89] : List ℕ).toFinset := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Ico, List.mem_toFinset]
      constructor
      · rintro ⟨⟨h2, h90⟩, hp⟩
        have hmem : n ∈ (List.range 90).filter (fun m => decide (Nat.Prime m)) := by rw [List.mem_filter]; exact ⟨List.mem_range.mpr (by omega), by simpa using hp⟩
        rwa [D89_eq_f758] at hmem
      · intro hmem
        have hmem2 : n ∈ (List.range 90).filter (fun m => decide (Nat.Prime m)) := by rw [D89_eq_f758]; exact hmem
        have hn90 : n < 90 := List.mem_range.mp (List.mem_filter.mp hmem2).1
        have hp : Nat.Prime n := by simpa using (List.mem_filter.mp hmem2).2
        exact ⟨⟨hp.two_le, hn90⟩, hp⟩
    rw [hset, List.sum_toFinset _ D89_nodup_f758]
    exact B_up_small_v9n4c
  have hb0 : (∑ n ∈ Finset.Ico 90 4090, H n) = (55957612757 : ℤ) := by
    rw [hH, ← Finset.sum_filter]
    have h := bridge_sum_B_f758 90 4000 (by norm_num) (by norm_num) (fun n => ⌈(((Nat.log 2 (n) : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 5, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((((n) : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 (n)) / ((((n) : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 (n))) ^ (2 * k + 1))) + ((((((n) : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 (n)) ^ 11) / (2 * (((n) : ℕ) : ℚ) * (2 : ℚ) ^ Nat.log 2 (n) * (((((n) : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 (n)) ^ 9))))) * 10 ^ 15 / ((((n) : ℕ) : ℚ) * ((((n) : ℕ) : ℚ) ^ 2 - 1))⌉)
    have e : (Finset.Ico 90 4090).filter Nat.Prime = (Finset.Ico 90 (90 + 4000)).filter Nat.Prime := by norm_num
    rw [e, h]
    exact B_up_blk_0_v9n4c
  have hb1 : (∑ n ∈ Finset.Ico 4090 8192, H n) = (22208573 : ℤ) := by
    rw [hH, ← Finset.sum_filter]
    have h := bridge_sum_B_f758 4090 4102 (by norm_num) (by norm_num) (fun n => ⌈(((Nat.log 2 (n) : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 5, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((((n) : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 (n)) / ((((n) : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 (n))) ^ (2 * k + 1))) + ((((((n) : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 (n)) ^ 11) / (2 * (((n) : ℕ) : ℚ) * (2 : ℚ) ^ Nat.log 2 (n) * (((((n) : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 (n)) ^ 9))))) * 10 ^ 15 / ((((n) : ℕ) : ℚ) * ((((n) : ℕ) : ℚ) ^ 2 - 1))⌉)
    have e : (Finset.Ico 4090 8192).filter Nat.Prime = (Finset.Ico 4090 (4090 + 4102)).filter Nat.Prime := by norm_num
    rw [e, h]
    exact B_up_blk_1_v9n4c
  rw [hsmall, hb0, hb1]
  norm_num

private lemma B_upper_partial_v9n4c :
    (∑ n ∈ (Finset.Ico 2 8192).filter Nat.Prime, Real.log n / ((n : ℝ) * ((n : ℝ) ^ 2 - 1))) ≤ (185405616062346 / 10 ^ 15 : ℝ) := by
  set Q : ℕ → ℚ := fun n => ((Nat.log 2 (n) : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 5, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((((n) : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 (n)) / ((((n) : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 (n))) ^ (2 * k + 1))) + ((((((n) : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 (n)) ^ 11) / (2 * (((n) : ℕ) : ℚ) * (2 : ℚ) ^ Nat.log 2 (n) * (((((n) : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 (n)) ^ 9)))) with hQ
  have hstep : ∀ n ∈ (Finset.Ico 2 8192).filter Nat.Prime,
      Real.log n / ((n : ℝ) * ((n : ℝ) ^ 2 - 1)) ≤ ((⌈(Q n) * 10 ^ 15 / (((n : ℚ)) * (((n : ℚ)) ^ 2 - 1))⌉ : ℤ) : ℝ) / 10 ^ 15 := by
    intro n hnmem
    have hp : Nat.Prime n := (Finset.mem_filter.mp hnmem).2
    have hn2 : 2 ≤ n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hnmem).1).1
    have hlog : Real.log n ≤ (Q n : ℝ) := by
      have h := log_tightQ_narrow_upper_v9n4c n (by omega)
      simpa [Q] using h
    have hdenR : (0 : ℝ) < (n : ℝ) * ((n : ℝ) ^ 2 - 1) := by
      have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      nlinarith
    have hdenQ : (0 : ℚ) < ((n : ℚ)) * (((n : ℚ)) ^ 2 - 1) := by
      have hn2q : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn2
      nlinarith
    have hdenR_eq : ((((n : ℚ)) * (((n : ℚ)) ^ 2 - 1) : ℚ) : ℝ) = (n : ℝ) * ((n : ℝ) ^ 2 - 1) := by push_cast; ring
    calc Real.log n / ((n : ℝ) * ((n : ℝ) ^ 2 - 1))
        ≤ (Q n : ℝ) / ((n : ℝ) * ((n : ℝ) ^ 2 - 1)) := div_le_div_of_nonneg_right hlog hdenR.le
      _ = (Q n : ℝ) / ((((n : ℚ)) * (((n : ℚ)) ^ 2 - 1) : ℚ) : ℝ) := by rw [hdenR_eq]
      _ ≤ ((⌈(Q n) * 10 ^ 15 / (((n : ℚ)) * (((n : ℚ)) ^ 2 - 1))⌉ : ℤ) : ℝ) / 10 ^ 15 := le_div_ceil_rat_v9n4c (Q n) _ hdenQ
  have hsum1 : (∑ n ∈ (Finset.Ico 2 8192).filter Nat.Prime, Real.log n / ((n : ℝ) * ((n : ℝ) ^ 2 - 1))) ≤
      ∑ n ∈ (Finset.Ico 2 8192).filter Nat.Prime, ((⌈(Q n) * 10 ^ 15 / (((n : ℚ)) * (((n : ℚ)) ^ 2 - 1))⌉ : ℤ) : ℝ) / 10 ^ 15 := Finset.sum_le_sum hstep
  have hsum2 : (∑ n ∈ (Finset.Ico 2 8192).filter Nat.Prime, ((⌈(Q n) * 10 ^ 15 / (((n : ℚ)) * (((n : ℚ)) ^ 2 - 1))⌉ : ℤ) : ℝ) / 10 ^ 15) = (185405616062346 / 10 ^ 15 : ℝ) := by
    rw [← Finset.sum_div, ← Int.cast_sum]
    have h := B_upper_sum_v9n4c
    have hQeq : (fun n : ℕ => ⌈(Q n) * 10 ^ 15 / (((n : ℚ)) * (((n : ℚ)) ^ 2 - 1))⌉) =
        (fun n : ℕ => ⌈(((Nat.log 2 (n) : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 5, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((((n) : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 (n)) / ((((n) : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 (n))) ^ (2 * k + 1))) + ((((((n) : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 (n)) ^ 11) / (2 * (((n) : ℕ) : ℚ) * (2 : ℚ) ^ Nat.log 2 (n) * (((((n) : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 (n)) ^ 9))))) * 10 ^ 15 / ((((n) : ℕ) : ℚ) * ((((n) : ℕ) : ℚ) ^ 2 - 1))⌉) := by
      funext n; simp [Q]
    rw [hQeq, h]
    norm_num
  linarith

private lemma B_tail_v9n4c :
    (∑' k : ℕ, (if (k + 8192).Prime then Real.log ((k + 8192 : ℕ) : ℝ) / ((((k + 8192 : ℕ) : ℝ)) * ((((k + 8192 : ℕ) : ℝ)) ^ 2 - 1)) else 0)) ≤
      (2 * (13 * ((6931471805599454 / 10 ^ 16 : ℚ) : ℝ)) + 1) / (3 * (8191 : ℝ) ^ 2) := by
  set bterm : ℕ → ℝ := fun p => if p.Prime then Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) ^ 2 - 1)) else 0 with hbt
  set f : ℝ → ℝ := fun x => (4 / 3) * (Real.log x / x ^ 3) with hf
  have hderiv : ∀ x ∈ Set.Ici (8191 : ℝ), HasDerivAt f ((4 / 3) * (1 - 3 * Real.log x) / x ^ 4) x := by
    intro x hx
    have hx0 : 0 < x := by linarith [Set.mem_Ici.mp hx]
    have hlog := Real.hasDerivAt_log hx0.ne'
    have hpow : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
    have hdiv := (hlog.div hpow (by positivity : x ^ 3 ≠ 0)).const_mul (4 / 3)
    have hdeq : (4 / 3) * ((x⁻¹ * x ^ 3 - Real.log x * (3 * x ^ 2)) / (x ^ 3) ^ 2) =
        (4 / 3) * (1 - 3 * Real.log x) / x ^ 4 := by field_simp [hx0.ne']
    rw [← hdeq]
    simpa [f] using hdiv
  have hcont : ContinuousOn f (Set.Ici (8191 : ℝ)) := by
    intro x hx; exact (hderiv x hx).continuousAt.continuousWithinAt
  have hanti : AntitoneOn f (Set.Ici (8191 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici (8191 : ℝ)) hcont ?_ ?_
    · intro x hx
      have hx' : (8191 : ℝ) < x := by simpa [interior_Ici] using hx
      exact (hderiv x hx'.le).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : (8191 : ℝ) < x := by simpa [interior_Ici] using hx
      rw [(hderiv x hx'.le).deriv]
      have hl2 := log_two_bounds16_f758.1
      have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
      have hnum : 1 - 3 * Real.log x ≤ 0 := by linarith
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hnum) (by positivity)
  have hbound : ∀ x ∈ Set.Ioi (8191 : ℝ), ‖f x‖ ≤ (8 / 3) * x ^ (-(5 / 2) : ℝ) := by
    intro x hx
    have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith [Set.mem_Ioi.mp hx])
    have hfx_nonneg : 0 ≤ f x := by rw [hf]; exact mul_nonneg (by norm_num) (div_nonneg hlog0 (by positivity))
    rw [Real.norm_eq_abs, abs_of_nonneg hfx_nonneg]
    have hlog_le : Real.log x ≤ x ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) := Real.log_le_rpow_div hx0.le (by norm_num)
    have hpow : x ^ (1 / 2 : ℝ) / x ^ 3 = x ^ (-(5 / 2) : ℝ) := by
      rw [show x ^ 3 = x ^ (3 : ℝ) by exact (Real.rpow_natCast x 3).symm]
      rw [← Real.rpow_sub hx0]
      norm_num
    have hx3pos : 0 < x ^ 3 := by positivity
    calc f x = (4 / 3) * (Real.log x / x ^ 3) := rfl
      _ ≤ (4 / 3) * ((x ^ (1 / 2 : ℝ) / (1 / 2 : ℝ)) / x ^ 3) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact div_le_div_of_nonneg_right hlog_le hx3pos.le
      _ = (8 / 3) * (x ^ (1 / 2 : ℝ) / x ^ 3) := by ring
      _ = (8 / 3) * x ^ (-(5 / 2) : ℝ) := by rw [hpow]
  have hint : IntegrableOn f (Set.Ioi (8191 : ℝ)) := by
    have hbase : IntegrableOn (fun x : ℝ => x ^ (-(5 / 2) : ℝ)) (Set.Ioi (8191 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
    refine (hbase.const_mul (8 / 3)).mono' ?_ ?_
    · exact (hcont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact hbound x hx
  have hnonneg : ∀ x ∈ Set.Ioi (8191 : ℝ), 0 ≤ f x := by
    intro x hx
    rw [hf]; exact mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg (by linarith [Set.mem_Ioi.mp hx])) (pow_nonneg (by linarith [Set.mem_Ioi.mp hx] : (0:ℝ) ≤ x) 3))
  set F : ℝ → ℝ := fun x => -(2 / 3) * (Real.log x / x ^ 2) - (1 / 3) * (x ^ 2)⁻¹ with hFdef
  have hFderiv : ∀ x ∈ Set.Ici (8191 : ℝ), HasDerivAt F (f x) x := by
    intro x hx
    have hx0 : 0 < x := by linarith [Set.mem_Ici.mp hx]
    have h1 := hasDerivAt_log_div_sq_f758 x hx0
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have hinv2 : HasDerivAt (fun y : ℝ => (y ^ 2)⁻¹) (-(2 * x) / (x ^ 2) ^ 2) x := by
      have h := hsq.inv (by positivity : (x : ℝ) ^ 2 ≠ 0)
      convert h using 1
    have hF := (h1.const_mul (-(2 / 3))).add (hinv2.const_mul (-(1 / 3)))
    convert hF using 1
    · ext y; simp [hFdef]; ring
    · rw [hf]; field_simp [hx0.ne']; ring
  have hF0 : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hlogdiv : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hinv : Filter.Tendsto (fun x : ℝ => x⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
    have hlogdiv2 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ 2) Filter.atTop (nhds 0) := by
      have := hlogdiv.mul hinv
      rw [mul_zero] at this
      refine this.congr (fun x => ?_)
      field_simp
    have hinv2 : Filter.Tendsto (fun x : ℝ => (x ^ 2)⁻¹) Filter.atTop (nhds 0) := by
      have := hinv.mul hinv
      rw [mul_zero] at this
      refine this.congr (fun x => ?_)
      field_simp
    have hsum := (hlogdiv2.const_mul (-(2 / 3))).add (hinv2.const_mul (-(1 / 3)))
    rw [mul_zero, mul_zero, add_zero] at hsum
    refine hsum.congr (fun x => ?_)
    simp [hFdef]; ring
  have hint_eval : ∫ x in Set.Ioi (8191 : ℝ), f x = (2 * Real.log 8191 + 1) / (3 * (8191 : ℝ) ^ 2) := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hFderiv hint hF0]
    simp [hFdef]; field_simp; ring
  have htsum_f : (∑' k : ℕ, f (((k + 8191 + 1 : ℕ) : ℝ))) ≤ ∫ x in Set.Ioi (8191 : ℝ), f x :=
    hanti.tsum_comp_add_le_integral 8191 hint hnonneg
  have hsumm_b : Summable (fun k : ℕ => bterm (k + 8192)) := by
    have h := (summable_nat_add_iff (f := bterm) 8192).mpr (by rw [hbt]; exact summable_Bterm_v9n4c)
    exact h
  have hsumm_f : Summable (fun k : ℕ => f (((k + 8192 : ℕ) : ℝ))) := by
    have h0 : Summable (fun n : ℕ => f (n : ℝ)) :=
      hanti.summable_of_integrableOn_Ioi (N := 8191) hint hnonneg
    have h := (summable_nat_add_iff (f := fun n : ℕ => f (n : ℝ)) 8192).mpr h0
    refine h.congr (fun k => ?_)
    congr 1
  have hterm_le : ∀ k : ℕ, bterm (k + 8192) ≤ f (((k + 8192 : ℕ) : ℝ)) := by
    intro k
    set p : ℕ := k + 8192 with hpdef
    have hp2 : 2 ≤ p := by omega
    have hp2r : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    have hp_pos : (0 : ℝ) < p := by linarith
    have hp1r : (1 : ℝ) ≤ p := by linarith
    have hp2sq : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith only [hp2r]
    by_cases hprime : p.Prime
    · rw [show bterm p = Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) ^ 2 - 1)) by simp [bterm, hprime]]
      have hlog0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1r
      have hden_sq : 0 < (p : ℝ) ^ 2 - 1 := by linarith
      have hden1 : 0 < (p : ℝ) * ((p : ℝ) ^ 2 - 1) := mul_pos hp_pos hden_sq
      have hden2 : 0 < (p : ℝ) ^ 3 := by positivity
      have hge : ((3 : ℝ) / 4) * (p : ℝ) ^ 3 ≤ (p : ℝ) * ((p : ℝ) ^ 2 - 1) := by
        have hnn : 0 ≤ (p : ℝ) * ((p : ℝ) ^ 2 - 4) := mul_nonneg hp_pos.le (by linarith)
        nlinarith only [hnn]
      have hge' : (p : ℝ) ^ 3 ≤ (4 / 3) * ((p : ℝ) * ((p : ℝ) ^ 2 - 1)) := by linarith
      have hle : Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) ^ 2 - 1)) ≤ (4 / 3) * Real.log (p : ℝ) / (p : ℝ) ^ 3 := by
        rw [div_le_div_iff₀ hden1 hden2]
        have hmm := mul_le_mul_of_nonneg_left hge' hlog0
        nlinarith only [hmm]
      simpa [f, hf, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using hle
    · rw [show bterm p = 0 by simp [bterm, hprime]]
      change (0 : ℝ) ≤ (4 / 3) * (Real.log (p : ℝ) / (p : ℝ) ^ 3)
      exact mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg hp1r) (by positivity))
  have htsum_le_f : (∑' k : ℕ, bterm (k + 8192)) ≤ ∑' k : ℕ, f (((k + 8192 : ℕ) : ℝ)) :=
    hsumm_b.tsum_le_tsum (fun k => hterm_le k) hsumm_f
  have hcongr_idx : (∑' k : ℕ, f (((k + 8192 : ℕ) : ℝ))) = ∑' k : ℕ, f (((k + 8191 + 1 : ℕ) : ℝ)) := by
    apply tsum_congr; intro k; congr 1
  have hint_bound : ∫ x in Set.Ioi (8191 : ℝ), f x ≤ (2 * (13 * ((6931471805599454 / 10 ^ 16 : ℚ) : ℝ)) + 1) / (3 * (8191 : ℝ) ^ 2) := by
    rw [hint_eval]
    have hl2 := log_two_bounds16_f758.2
    have hlog8191 : Real.log 8191 ≤ Real.log 8192 := Real.log_le_log (by norm_num) (by norm_num)
    have hlog8192 : Real.log 8192 = 13 * Real.log 2 := by
      rw [show (8192 : ℝ) = (2 : ℝ) ^ 13 by norm_num, Real.log_pow]; norm_num
    have hlog : Real.log 8191 ≤ 13 * ((6931471805599454 / 10 ^ 16 : ℚ) : ℝ) := by linarith
    have hpos : (0 : ℝ) < 3 * (8191 : ℝ) ^ 2 := by positivity
    exact div_le_div_of_nonneg_right (by linarith) hpos.le
  have hmain : (∑' k : ℕ, bterm (k + 8192)) ≤ (2 * (13 * ((6931471805599454 / 10 ^ 16 : ℚ) : ℝ)) + 1) / (3 * (8191 : ℝ) ^ 2) := by
    calc (∑' k : ℕ, bterm (k + 8192)) ≤ ∑' k : ℕ, f (((k + 8192 : ℕ) : ℝ)) := htsum_le_f
      _ = ∑' k : ℕ, f (((k + 8191 + 1 : ℕ) : ℝ)) := hcongr_idx
      _ ≤ ∫ x in Set.Ioi (8191 : ℝ), f x := htsum_f
      _ ≤ _ := hint_bound
  simpa only [hbt] using hmain

private lemma B_upper_v9n4c :
    (∑' p : ℕ, (if p.Prime then Real.log p / ((p : ℝ) * ((p : ℝ) ^ 2 - 1)) else 0)) ≤ (185405711 / 10 ^ 9 : ℝ) := by
  set bterm : ℕ → ℝ := fun p => if p.Prime then Real.log p / ((p : ℝ) * ((p : ℝ) ^ 2 - 1)) else 0 with hbt
  have hsumm : Summable bterm := by rw [hbt]; exact summable_Bterm_v9n4c
  have hsplit := hsumm.sum_add_tsum_nat_add 8192
  have hpart : (∑ n ∈ Finset.range 8192, bterm n) ≤ (185405616062346 / 10 ^ 15 : ℝ) := by
    rw [hbt, ← Finset.sum_filter]
    have hset : (Finset.range 8192).filter Nat.Prime = (Finset.Ico 2 8192).filter Nat.Prime := by
      ext n; simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨h1, hp⟩; exact ⟨⟨hp.two_le, h1⟩, hp⟩
      · rintro ⟨⟨h2, h1⟩, hp⟩; exact ⟨h1, hp⟩
    rw [hset]
    exact B_upper_partial_v9n4c
  have htail := B_tail_v9n4c
  have htotal : (∑' p : ℕ, bterm p) ≤ (185405616062346 / 10 ^ 15 : ℝ) + (2 * (13 * ((6931471805599454 / 10 ^ 16 : ℚ) : ℝ)) + 1) / (3 * (8191 : ℝ) ^ 2) := by
    linarith
  have hnum : (185405616062346 / 10 ^ 15 : ℝ) + (2 * (13 * ((6931471805599454 / 10 ^ 16 : ℚ) : ℝ)) + 1) / (3 * (8191 : ℝ) ^ 2) ≤ (185405711 / 10 ^ 9 : ℝ) := by norm_num
  have hres : (∑' p : ℕ, bterm p) ≤ (185405711 / 10 ^ 9 : ℝ) := by linarith
  simpa only [hbt] using hres

private lemma A0_prime_sum_upper_v9n4c :
    (∑' p : ℕ, (if p.Prime then Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) else 0)) ≤ (755366705 / 10 ^ 9 : ℝ) := by
  have hSs := summable_Sterm_v9n4c
  have hBs := summable_Bterm_v9n4c
  have hpoint : (fun p : ℕ => (if p.Prime then Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) else 0)) =
      fun p : ℕ => (if p.Prime then Real.log p / ((p : ℝ) ^ 2 - 1) else 0) +
        (if p.Prime then Real.log p / ((p : ℝ) * ((p : ℝ) ^ 2 - 1)) else 0) := by
    funext p
    by_cases hp : p.Prime
    · simp only [if_pos hp]
      have hp2r : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hp0 : (0 : ℝ) < p := by linarith
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have hp2 : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith only [hp2r, hp0]
      field_simp [hp0.ne', hp1, hp2]
      ring
    · simp [hp]
  rw [hpoint, hSs.tsum_add hBs]
  have hS := S_upper_v9n4c
  have hB := B_upper_v9n4c
  norm_num at hS hB ⊢
  linarith

lemma A3_upper_unfolded_v9n4c :
    4 * eulerMascheroniConstant + Real.log 2 +
      4 * (∑' p : ℕ, (if p.Prime then Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) else 0)) ≤
      (602347680 / 10 ^ 8 : ℝ) := by
  have hg := gamma_upper_v9n4c
  have hl := log_two_bounds16_f758.2
  have hA := A0_prime_sum_upper_v9n4c
  linarith


end
end LeanLab.RieselVaughan1983.DecompF6381

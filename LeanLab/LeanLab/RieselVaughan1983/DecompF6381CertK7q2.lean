import Mathlib
import LeanLab.RieselVaughan1983.Lemma2Statements
import LeanLab.RieselVaughan1983.EulerGammaSharp
import LeanLab.RieselVaughan1983.DecompF6381CertK7q2Pure
/-! Sharp lower bound for `A4` of Riesel and Vaughan 1983 display 2.14.
Private helpers for `task10053/S106SplitDecomp93Leaves.lean`.
AI wrote the Lean code. Binary Goldbach is OPEN. -/
namespace LeanLab.RieselVaughan1983.DecompF6381AuxK7q2
open Real Finset Filter Topology MeasureTheory
set_option maxRecDepth 10000000
set_option maxHeartbeats 0
set_option maxErrors 30
noncomputable section
lemma atanh_bounds_k7q2 (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1 / 3) (K : ℕ) :
    (∑ k ∈ Finset.range K, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * z ^ (2 * k + 1)) ≤
      Real.log (1 + z) - Real.log (1 - z) ∧
    Real.log (1 + z) - Real.log (1 - z) ≤
      (∑ k ∈ Finset.range K, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * z ^ (2 * k + 1)) +
        2 * z ^ (2 * K + 1) * (1 - z ^ 2)⁻¹ := by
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
      have hp : z ^ (2 * (k + K) + 1) = z ^ (2 * K + 1) * (z ^ 2) ^ k := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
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
  have hgeom : ∑' k : ℕ, 2 * z ^ (2 * K + 1) * (z ^ 2) ^ k = 2 * z ^ (2 * K + 1) * (1 - z ^ 2)⁻¹ :=
    hg.tsum_eq
  linarith
lemma log_two_bounds16_k7q2 :
    (((6931471805599453 / 10 ^ 16 : ℚ)) : ℝ) ≤ Real.log 2 ∧
      Real.log 2 ≤ (((6931471805599454 / 10 ^ 16 : ℚ)) : ℝ) := by
  have h := atanh_bounds_k7q2 (1 / 3) (by norm_num) (by norm_num) 18
  have he : Real.log (1 + 1 / 3) - Real.log (1 - 1 / 3) = Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; congr 1; norm_num
  rw [he] at h
  have hQlo : ((6931471805599453 / 10 ^ 16 : ℚ) : ℝ) ≤
      ∑ k ∈ Finset.range 18, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * (1 / 3 : ℝ) ^ (2 * k + 1) := by
    norm_num [Finset.sum_range_succ]
  have hQhi : (∑ k ∈ Finset.range 18, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * (1 / 3 : ℝ) ^ (2 * k + 1)) +
      2 * (1 / 3 : ℝ) ^ (2 * 18 + 1) * (1 - (1 / 3 : ℝ) ^ 2)⁻¹ ≤
        ((6931471805599454 / 10 ^ 16 : ℚ) : ℝ) := by
    norm_num [Finset.sum_range_succ]
  constructor
  · linarith [h.1, hQlo]
  · linarith [h.2, hQhi]
lemma log_tight_k7q2 (m K : ℕ) (hm : 1 ≤ m) :
    ((Nat.log 2 m : ℝ) * ((6931471805599453 / 10 ^ 16 : ℚ) : ℝ) +
        (∑ k ∈ Finset.range K, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) *
          (((m : ℝ) - (2 : ℝ) ^ Nat.log 2 m) / ((m : ℝ) + (2 : ℝ) ^ Nat.log 2 m)) ^ (2 * k + 1))) ≤
      Real.log m ∧
    Real.log m ≤ ((Nat.log 2 m : ℝ) * ((6931471805599454 / 10 ^ 16 : ℚ) : ℝ) +
        (∑ k ∈ Finset.range K, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) *
          (((m : ℝ) - (2 : ℝ) ^ Nat.log 2 m) / ((m : ℝ) + (2 : ℝ) ^ Nat.log 2 m)) ^ (2 * k + 1)) +
        3 * (1 / 3 : ℝ) ^ (2 * K + 1)) := by
  set b := Nat.log 2 m
  set p : ℝ := (2 : ℝ) ^ b
  have hp : 0 < p := by dsimp [p]; positivity
  have hpm : p ≤ m := by
    dsimp [p, b]; exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0)
  have hmp : (m : ℝ) ≤ 2 * p := by
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
    have h' : (m : ℝ) < (2 : ℝ) ^ (Nat.log 2 m + 1) := by exact_mod_cast h
    simpa [pow_succ, p, b, mul_comm] using h'.le
  have hmc : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set z : ℝ := ((m : ℝ) - p) / ((m : ℝ) + p)
  have hz : 0 ≤ z := div_nonneg (by linarith) (by positivity)
  have hz' : z ≤ 1 / 3 := by dsimp [z]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨hl, hu⟩ := atanh_bounds_k7q2 z hz hz' K
  have heq : Real.log (1 + z) - Real.log (1 - z) = Real.log m - b * Real.log 2 := by
    have hmz : 0 < 1 - z := by linarith
    rw [← Real.log_div (by positivity) hmz.ne']
    have he : (1 + z) / (1 - z) = (m : ℝ) / p := by dsimp [z]; field_simp [hp.ne']; ring
    rw [he, Real.log_div hmc.ne' hp.ne']
    dsimp [p]; rw [Real.log_pow]
  have hlogm : Real.log m = b * Real.log 2 + (Real.log (1 + z) - Real.log (1 - z)) := by linarith
  have htail : 2 * z ^ (2 * K + 1) * (1 - z ^ 2)⁻¹ ≤ 3 * (1 / 3 : ℝ) ^ (2 * K + 1) := by
    have h1 : z ^ (2 * K + 1) ≤ (1 / 3 : ℝ) ^ (2 * K + 1) := pow_le_pow_left₀ hz hz' _
    have hzz : z ^ 2 ≤ 1 / 9 := by nlinarith
    have hge : (8 / 9 : ℝ) ≤ 1 - z ^ 2 := by linarith
    have h2 : (1 - z ^ 2)⁻¹ ≤ (9 / 8 : ℝ) := by
      have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 8 / 9) hge
      have e : (8 / 9 : ℝ)⁻¹ = 9 / 8 := by norm_num
      simpa [one_div, e] using h
    have h3 : 0 ≤ (1 / 3 : ℝ) ^ (2 * K + 1) := by positivity
    calc 2 * z ^ (2 * K + 1) * (1 - z ^ 2)⁻¹
        ≤ 2 * (1 / 3 : ℝ) ^ (2 * K + 1) * (9 / 8) := by
          have := mul_le_mul h1 h2 (by positivity) (by positivity)
          nlinarith
      _ ≤ 3 * (1 / 3 : ℝ) ^ (2 * K + 1) := by nlinarith
  obtain ⟨h2lo, h2hi⟩ := log_two_bounds16_k7q2
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hzdef : z = ((m : ℝ) - (2 : ℝ) ^ Nat.log 2 m) / ((m : ℝ) + (2 : ℝ) ^ Nat.log 2 m) := by
    simp [z, p, b]
  rw [hzdef]
  constructor
  · linarith [mul_le_mul_of_nonneg_left h2lo hb, hl]
  · linarith [mul_le_mul_of_nonneg_left h2hi hb, hu, htail]
/-- Rational form of the lower logarithm bound. -/
lemma log_lo_le_k7q2 (m K : ℕ) (hm : 1 ≤ m) :
    ((((Nat.log 2 m : ℚ) * (6931471805599453 / 10 ^ 16) +
        (∑ k ∈ Finset.range K, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) *
          ((((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) / ((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m)) ^ (2 * k + 1)))) : ℚ) : ℝ)
      ≤ Real.log m := by
  have h := (log_tight_k7q2 m K hm).1
  have hterm (k : ℕ) :
      (((2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) *
          ((((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) / ((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m)) ^ (2 * k + 1)) : ℚ) : ℝ)
      = (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) *
          (((m : ℝ) - (2 : ℝ) ^ Nat.log 2 m) / ((m : ℝ) + (2 : ℝ) ^ Nat.log 2 m)) ^ (2 * k + 1) := by
    push_cast; ring
  have hsum : (((∑ k ∈ Finset.range K, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) *
      ((((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) / ((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m)) ^ (2 * k + 1))) : ℚ) : ℝ)
      = ∑ k ∈ Finset.range K, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) *
          (((m : ℝ) - (2 : ℝ) ^ Nat.log 2 m) / ((m : ℝ) + (2 : ℝ) ^ Nat.log 2 m)) ^ (2 * k + 1) := by
    rw [Rat.cast_sum]; exact Finset.sum_congr rfl (fun k _ => hterm k)
  have hcl : ((Nat.log 2 m : ℚ) : ℝ) = (Nat.log 2 m : ℝ) := by push_cast; ring
  have e : ((((Nat.log 2 m : ℚ) * (6931471805599453 / 10 ^ 16) +
      (∑ k ∈ Finset.range K, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) *
        ((((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) / ((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m)) ^ (2 * k + 1)))) : ℚ) : ℝ)
      = (Nat.log 2 m : ℝ) * ((6931471805599453 / 10 ^ 16 : ℚ) : ℝ) +
        ∑ k ∈ Finset.range K, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) *
          (((m : ℝ) - (2 : ℝ) ^ Nat.log 2 m) / ((m : ℝ) + (2 : ℝ) ^ Nat.log 2 m)) ^ (2 * k + 1) := by
    rw [Rat.cast_add, Rat.cast_mul, hsum, hcl]
  rw [e]; exact h
/-- Rational form of the upper logarithm bound. -/
lemma log_le_hi_k7q2 (m K : ℕ) (hm : 1 ≤ m) :
    Real.log m ≤ ((((Nat.log 2 m : ℚ) * (6931471805599454 / 10 ^ 16) +
        (∑ k ∈ Finset.range K, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) *
          ((((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) / ((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m)) ^ (2 * k + 1))) +
        3 * (1 / 3 : ℚ) ^ (2 * K + 1)) : ℚ) : ℝ) := by
  have h := (log_tight_k7q2 m K hm).2
  have hterm (k : ℕ) :
      (((2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) *
          ((((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) / ((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m)) ^ (2 * k + 1)) : ℚ) : ℝ)
      = (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) *
          (((m : ℝ) - (2 : ℝ) ^ Nat.log 2 m) / ((m : ℝ) + (2 : ℝ) ^ Nat.log 2 m)) ^ (2 * k + 1) := by
    push_cast; ring
  have hsum : (((∑ k ∈ Finset.range K, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) *
      ((((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) / ((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m)) ^ (2 * k + 1))) : ℚ) : ℝ)
      = ∑ k ∈ Finset.range K, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) *
          (((m : ℝ) - (2 : ℝ) ^ Nat.log 2 m) / ((m : ℝ) + (2 : ℝ) ^ Nat.log 2 m)) ^ (2 * k + 1) := by
    rw [Rat.cast_sum]; exact Finset.sum_congr rfl (fun k _ => hterm k)
  have hcl : ((Nat.log 2 m : ℚ) : ℝ) = (Nat.log 2 m : ℝ) := by push_cast; ring
  have ht : ((3 * (1 / 3 : ℚ) ^ (2 * K + 1) : ℚ) : ℝ) = 3 * (1 / 3 : ℝ) ^ (2 * K + 1) := by
    push_cast; ring
  have e : ((((Nat.log 2 m : ℚ) * (6931471805599454 / 10 ^ 16) +
      (∑ k ∈ Finset.range K, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) *
        ((((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) / ((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m)) ^ (2 * k + 1))) +
      3 * (1 / 3 : ℚ) ^ (2 * K + 1)) : ℚ) : ℝ)
      = (Nat.log 2 m : ℝ) * ((6931471805599454 / 10 ^ 16 : ℚ) : ℝ) +
        ∑ k ∈ Finset.range K, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) *
          (((m : ℝ) - (2 : ℝ) ^ Nat.log 2 m) / ((m : ℝ) + (2 : ℝ) ^ Nat.log 2 m)) ^ (2 * k + 1) +
        3 * (1 / 3 : ℝ) ^ (2 * K + 1) := by
    rw [Rat.cast_add, Rat.cast_add, Rat.cast_mul, hsum, ht, hcl]
  rw [e]; exact h
lemma rat_floor_le_k7q2 (q : ℚ) : (((⌊q⌋ : ℤ)) : ℝ) ≤ (q : ℝ) := by
  have h : (((⌊q⌋ : ℤ)) : ℚ) ≤ q := Int.floor_le q
  exact_mod_cast h
lemma rat_le_ceil_k7q2 (q : ℚ) : (q : ℝ) ≤ (((⌈q⌉ : ℤ)) : ℝ) := by
  have h : q ≤ (((⌈q⌉ : ℤ)) : ℚ) := Int.le_ceil q
  exact_mod_cast h
/-- A floor-scaled rational lower bound transfers to `log m / m`. -/
lemma floor_log_div_le_k7q2 (m : ℕ) (hm : 2 ≤ m) (q : ℚ) (hq : (q : ℝ) ≤ Real.log m) :
    (((⌊q * 10 ^ 18 / (m : ℚ)⌋ : ℤ)) : ℝ) / 10 ^ 18 ≤ Real.log m / (m : ℝ) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  calc (((⌊q * 10 ^ 18 / (m : ℚ)⌋ : ℤ)) : ℝ) / 10 ^ 18
      ≤ (((q * 10 ^ 18 / (m : ℚ)) : ℚ) : ℝ) / 10 ^ 18 :=
        div_le_div_of_nonneg_right (rat_floor_le_k7q2 _) (by norm_num)
    _ = (q : ℝ) / (m : ℝ) := by push_cast; field_simp
    _ ≤ Real.log m / (m : ℝ) := div_le_div_of_nonneg_right hq hm0.le
/-- A ceil-scaled rational upper bound transfers to `log m / m`. -/
lemma log_div_le_ceil_k7q2 (m : ℕ) (hm : 2 ≤ m) (q : ℚ) (hq : Real.log m ≤ (q : ℝ)) :
    Real.log m / (m : ℝ) ≤ (((⌈q * 10 ^ 18 / (m : ℚ)⌉ : ℤ)) : ℝ) / 10 ^ 18 := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have h1 : Real.log m / (m : ℝ) ≤ (q : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right hq hm0.le
  refine h1.trans ?_
  have heq : (q : ℝ) / (m : ℝ) = (((q * 10 ^ 18 / (m : ℚ)) : ℚ) : ℝ) / 10 ^ 18 := by
    push_cast; field_simp
  rw [heq]
  exact div_le_div_of_nonneg_right (rat_le_ceil_k7q2 _) (by norm_num)
lemma floor_log_div_sq_le_k7q2 (m : ℕ) (hm : 2 ≤ m) (q : ℚ) (hq : (q : ℝ) ≤ Real.log m) :
    (((⌊q * 10 ^ 15 / (m : ℚ) ^ 2⌋ : ℤ)) : ℝ) / 10 ^ 15 ≤ Real.log m / (m : ℝ) ^ 2 := by
  have hm0 : (0 : ℝ) < (m : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  calc (((⌊q * 10 ^ 15 / (m : ℚ) ^ 2⌋ : ℤ)) : ℝ) / 10 ^ 15
      ≤ (((q * 10 ^ 15 / (m : ℚ) ^ 2 : ℚ)) : ℝ) / 10 ^ 15 :=
        div_le_div_of_nonneg_right (rat_floor_le_k7q2 _) (by norm_num)
    _ = (q : ℝ) / (m : ℝ) ^ 2 := by push_cast; field_simp
    _ ≤ Real.log m / (m : ℝ) ^ 2 := div_le_div_of_nonneg_right hq hm0.le
lemma log_div_sq_le_plus1_k7q2 (m : ℕ) (hm : 2 ≤ m) (q : ℚ) (hq : Real.log m ≤ (q : ℝ)) :
    Real.log m / (m : ℝ) ^ 2 ≤ (((⌊q * 10 ^ 15 / (m : ℚ) ^ 2⌋ : ℤ)) + 1 : ℝ) / 10 ^ 15 := by
  have hm0 : (0 : ℝ) < (m : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have h1 : Real.log m / (m : ℝ) ^ 2 ≤ (q : ℝ) / (m : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right hq hm0.le
  refine h1.trans ?_
  have hlt : (q * 10 ^ 15 / (m : ℚ) ^ 2 : ℚ) < (((⌊q * 10 ^ 15 / (m : ℚ) ^ 2⌋ : ℤ) : ℚ) + 1) := by
    have := Int.lt_floor_add_one (q * 10 ^ 15 / (m : ℚ) ^ 2)
    simpa using this
  have hltR : (q : ℝ) / (m : ℝ) ^ 2 < ((((⌊q * 10 ^ 15 / (m : ℚ) ^ 2⌋ : ℤ)) : ℝ) + 1) / 10 ^ 15 := by
    have e : (q : ℝ) / (m : ℝ) ^ 2 = (((q * 10 ^ 15 / (m : ℚ) ^ 2 : ℚ)) : ℝ) / 10 ^ 15 := by
      push_cast; field_simp
    rw [e]
    have h2 : (((q * 10 ^ 15 / (m : ℚ) ^ 2 : ℚ)) : ℝ) < ((((⌊q * 10 ^ 15 / (m : ℚ) ^ 2⌋ : ℤ)) : ℝ) + 1) := by
      have := hlt
      have hh : ((((q * 10 ^ 15 / (m : ℚ) ^ 2 : ℚ)) : ℝ)) < (((((⌊q * 10 ^ 15 / (m : ℚ) ^ 2⌋ : ℤ) : ℚ) + 1 : ℚ)) : ℝ) := by exact_mod_cast hlt
      simpa using hh
    exact div_lt_div_of_pos_right h2 (by norm_num)
  linarith
lemma log_sq_div_sq_le_plus1_k7q2 (m : ℕ) (hm : 2 ≤ m) (q : ℚ) (hl : 0 ≤ Real.log m)
    (hq : Real.log m ≤ (q : ℝ)) :
    Real.log m ^ 2 / (m : ℝ) ^ 2 ≤ (((⌊q ^ 2 * 10 ^ 15 / (m : ℚ) ^ 2⌋ : ℤ)) + 1 : ℝ) / 10 ^ 15 := by
  have hm0 : (0 : ℝ) < (m : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have hsq : Real.log m ^ 2 ≤ (q : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ hl hq 2
    simpa using this
  have h1 : Real.log m ^ 2 / (m : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 / (m : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right hsq hm0.le
  refine h1.trans ?_
  have hlt : (q ^ 2 * 10 ^ 15 / (m : ℚ) ^ 2 : ℚ) < (((⌊q ^ 2 * 10 ^ 15 / (m : ℚ) ^ 2⌋ : ℤ) : ℚ) + 1) := by
    have := Int.lt_floor_add_one (q ^ 2 * 10 ^ 15 / (m : ℚ) ^ 2)
    simpa using this
  have hltR : (q : ℝ) ^ 2 / (m : ℝ) ^ 2 < ((((⌊q ^ 2 * 10 ^ 15 / (m : ℚ) ^ 2⌋ : ℤ)) : ℝ) + 1) / 10 ^ 15 := by
    have e : (q : ℝ) ^ 2 / (m : ℝ) ^ 2 = (((q ^ 2 * 10 ^ 15 / (m : ℚ) ^ 2 : ℚ)) : ℝ) / 10 ^ 15 := by
      push_cast; field_simp
    rw [e]
    have h2 : (((q ^ 2 * 10 ^ 15 / (m : ℚ) ^ 2 : ℚ)) : ℝ) < ((((⌊q ^ 2 * 10 ^ 15 / (m : ℚ) ^ 2⌋ : ℤ)) : ℝ) + 1) := by
      have hh : ((((q ^ 2 * 10 ^ 15 / (m : ℚ) ^ 2 : ℚ)) : ℝ)) < (((((⌊q ^ 2 * 10 ^ 15 / (m : ℚ) ^ 2⌋ : ℤ) : ℚ) + 1 : ℚ)) : ℝ) := by exact_mod_cast hlt
      simpa using hh
    exact div_lt_div_of_pos_right h2 (by norm_num)
  linarith
lemma floor_log_sq_div_sq_le_k7q2 (m : ℕ) (hm : 2 ≤ m) (q : ℚ) (hq : (q : ℝ) ≤ Real.log m)
    (hq0 : 0 ≤ (q : ℝ)) :
    (((⌊q ^ 2 * 10 ^ 15 / (m : ℚ) ^ 2⌋ : ℤ)) : ℝ) / 10 ^ 15 ≤ Real.log m ^ 2 / (m : ℝ) ^ 2 := by
  have hm0 : (0 : ℝ) < (m : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have hsq : (q : ℝ) ^ 2 ≤ Real.log m ^ 2 := pow_le_pow_left₀ hq0 hq 2
  calc (((⌊q ^ 2 * 10 ^ 15 / (m : ℚ) ^ 2⌋ : ℤ)) : ℝ) / 10 ^ 15
      ≤ (((q ^ 2 * 10 ^ 15 / (m : ℚ) ^ 2 : ℚ)) : ℝ) / 10 ^ 15 :=
        div_le_div_of_nonneg_right (rat_floor_le_k7q2 _) (by norm_num)
    _ = (q : ℝ) ^ 2 / (m : ℝ) ^ 2 := by push_cast; field_simp
    _ ≤ Real.log m ^ 2 / (m : ℝ) ^ 2 := div_le_div_of_nonneg_right hsq hm0.le
lemma b2_k7q2 :
    (((173286795139986 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 2 / (2 : ℝ) ^ 2 ∧
      Real.log 2 / (2 : ℝ) ^ 2 ≤ (((173286795140871 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊((Nat.log 2 2 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((2 : ℚ) - (2 : ℚ) ^ Nat.log 2 2) / ((2 : ℚ) + (2 : ℚ) ^ Nat.log 2 2)) ^ (2 * k + 1)))) * 10 ^ 15 / (((2 : ℕ) : ℚ)) ^ 2⌋ = (173286795139986 : ℤ) := by decide +kernel
  have hfh : ⌊((Nat.log 2 2 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((2 : ℚ) - (2 : ℚ) ^ Nat.log 2 2) / ((2 : ℚ) + (2 : ℚ) ^ Nat.log 2 2)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) * 10 ^ 15 / (((2 : ℕ) : ℚ)) ^ 2⌋ = (173286795140871 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_div_sq_le_k7q2 2 (by norm_num) ((Nat.log 2 2 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((2 : ℚ) - (2 : ℚ) ^ Nat.log 2 2) / ((2 : ℚ) + (2 : ℚ) ^ Nat.log 2 2)) ^ (2 * k + 1)))) (log_lo_le_k7q2 2 12 (by norm_num)); rw [hfl] at h; exact h, by have h := log_div_sq_le_plus1_k7q2 2 (by norm_num) ((Nat.log 2 2 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((2 : ℚ) - (2 : ℚ) ^ Nat.log 2 2) / ((2 : ℚ) + (2 : ℚ) ^ Nat.log 2 2)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) (log_le_hi_k7q2 2 12 (by norm_num)); rw [hfh] at h; exact h⟩
lemma b3_k7q2 :
    (((122068032074234 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 3 / (3 : ℝ) ^ 2 ∧
      Real.log 3 / (3 : ℝ) ^ 2 ≤ (((122068032074627 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊((Nat.log 2 3 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((3 : ℚ) - (2 : ℚ) ^ Nat.log 2 3) / ((3 : ℚ) + (2 : ℚ) ^ Nat.log 2 3)) ^ (2 * k + 1)))) * 10 ^ 15 / (((3 : ℕ) : ℚ)) ^ 2⌋ = (122068032074234 : ℤ) := by decide +kernel
  have hfh : ⌊((Nat.log 2 3 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((3 : ℚ) - (2 : ℚ) ^ Nat.log 2 3) / ((3 : ℚ) + (2 : ℚ) ^ Nat.log 2 3)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) * 10 ^ 15 / (((3 : ℕ) : ℚ)) ^ 2⌋ = (122068032074627 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_div_sq_le_k7q2 3 (by norm_num) ((Nat.log 2 3 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((3 : ℚ) - (2 : ℚ) ^ Nat.log 2 3) / ((3 : ℚ) + (2 : ℚ) ^ Nat.log 2 3)) ^ (2 * k + 1)))) (log_lo_le_k7q2 3 12 (by norm_num)); rw [hfl] at h; exact h, by have h := log_div_sq_le_plus1_k7q2 3 (by norm_num) ((Nat.log 2 3 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((3 : ℚ) - (2 : ℚ) ^ Nat.log 2 3) / ((3 : ℚ) + (2 : ℚ) ^ Nat.log 2 3)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) (log_le_hi_k7q2 3 12 (by norm_num)); rw [hfh] at h; exact h⟩
lemma b4_k7q2 :
    (((86643397569993 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 4 / (4 : ℝ) ^ 2 ∧
      Real.log 4 / (4 : ℝ) ^ 2 ≤ (((86643397570214 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊((Nat.log 2 4 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((4 : ℚ) - (2 : ℚ) ^ Nat.log 2 4) / ((4 : ℚ) + (2 : ℚ) ^ Nat.log 2 4)) ^ (2 * k + 1)))) * 10 ^ 15 / (((4 : ℕ) : ℚ)) ^ 2⌋ = (86643397569993 : ℤ) := by decide +kernel
  have hfh : ⌊((Nat.log 2 4 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((4 : ℚ) - (2 : ℚ) ^ Nat.log 2 4) / ((4 : ℚ) + (2 : ℚ) ^ Nat.log 2 4)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) * 10 ^ 15 / (((4 : ℕ) : ℚ)) ^ 2⌋ = (86643397570214 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_div_sq_le_k7q2 4 (by norm_num) ((Nat.log 2 4 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((4 : ℚ) - (2 : ℚ) ^ Nat.log 2 4) / ((4 : ℚ) + (2 : ℚ) ^ Nat.log 2 4)) ^ (2 * k + 1)))) (log_lo_le_k7q2 4 12 (by norm_num)); rw [hfl] at h; exact h, by have h := log_div_sq_le_plus1_k7q2 4 (by norm_num) ((Nat.log 2 4 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((4 : ℚ) - (2 : ℚ) ^ Nat.log 2 4) / ((4 : ℚ) + (2 : ℚ) ^ Nat.log 2 4)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) (log_le_hi_k7q2 4 12 (by norm_num)); rw [hfh] at h; exact h⟩
lemma b5_k7q2 :
    (((64377516497364 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 5 / (5 : ℝ) ^ 2 ∧
      Real.log 5 / (5 : ℝ) ^ 2 ≤ (((64377516497505 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊((Nat.log 2 5 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((5 : ℚ) - (2 : ℚ) ^ Nat.log 2 5) / ((5 : ℚ) + (2 : ℚ) ^ Nat.log 2 5)) ^ (2 * k + 1)))) * 10 ^ 15 / (((5 : ℕ) : ℚ)) ^ 2⌋ = (64377516497364 : ℤ) := by decide +kernel
  have hfh : ⌊((Nat.log 2 5 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((5 : ℚ) - (2 : ℚ) ^ Nat.log 2 5) / ((5 : ℚ) + (2 : ℚ) ^ Nat.log 2 5)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) * 10 ^ 15 / (((5 : ℕ) : ℚ)) ^ 2⌋ = (64377516497505 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_div_sq_le_k7q2 5 (by norm_num) ((Nat.log 2 5 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((5 : ℚ) - (2 : ℚ) ^ Nat.log 2 5) / ((5 : ℚ) + (2 : ℚ) ^ Nat.log 2 5)) ^ (2 * k + 1)))) (log_lo_le_k7q2 5 12 (by norm_num)); rw [hfl] at h; exact h, by have h := log_div_sq_le_plus1_k7q2 5 (by norm_num) ((Nat.log 2 5 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((5 : ℚ) - (2 : ℚ) ^ Nat.log 2 5) / ((5 : ℚ) + (2 : ℚ) ^ Nat.log 2 5)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) (log_le_hi_k7q2 5 12 (by norm_num)); rw [hfh] at h; exact h⟩
lemma b6_k7q2 :
    (((49771096367445 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 6 / (6 : ℝ) ^ 2 ∧
      Real.log 6 / (6 : ℝ) ^ 2 ≤ (((49771096367544 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊((Nat.log 2 6 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((6 : ℚ) - (2 : ℚ) ^ Nat.log 2 6) / ((6 : ℚ) + (2 : ℚ) ^ Nat.log 2 6)) ^ (2 * k + 1)))) * 10 ^ 15 / (((6 : ℕ) : ℚ)) ^ 2⌋ = (49771096367445 : ℤ) := by decide +kernel
  have hfh : ⌊((Nat.log 2 6 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((6 : ℚ) - (2 : ℚ) ^ Nat.log 2 6) / ((6 : ℚ) + (2 : ℚ) ^ Nat.log 2 6)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) * 10 ^ 15 / (((6 : ℕ) : ℚ)) ^ 2⌋ = (49771096367544 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_div_sq_le_k7q2 6 (by norm_num) ((Nat.log 2 6 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((6 : ℚ) - (2 : ℚ) ^ Nat.log 2 6) / ((6 : ℚ) + (2 : ℚ) ^ Nat.log 2 6)) ^ (2 * k + 1)))) (log_lo_le_k7q2 6 12 (by norm_num)); rw [hfl] at h; exact h, by have h := log_div_sq_le_plus1_k7q2 6 (by norm_num) ((Nat.log 2 6 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((6 : ℚ) - (2 : ℚ) ^ Nat.log 2 6) / ((6 : ℚ) + (2 : ℚ) ^ Nat.log 2 6)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) (log_le_hi_k7q2 6 12 (by norm_num)); rw [hfh] at h; exact h⟩
lemma b7_k7q2 :
    (((39712452021536 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 7 / (7 : ℝ) ^ 2 ∧
      Real.log 7 / (7 : ℝ) ^ 2 ≤ (((39712452021609 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊((Nat.log 2 7 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((7 : ℚ) - (2 : ℚ) ^ Nat.log 2 7) / ((7 : ℚ) + (2 : ℚ) ^ Nat.log 2 7)) ^ (2 * k + 1)))) * 10 ^ 15 / (((7 : ℕ) : ℚ)) ^ 2⌋ = (39712452021536 : ℤ) := by decide +kernel
  have hfh : ⌊((Nat.log 2 7 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((7 : ℚ) - (2 : ℚ) ^ Nat.log 2 7) / ((7 : ℚ) + (2 : ℚ) ^ Nat.log 2 7)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) * 10 ^ 15 / (((7 : ℕ) : ℚ)) ^ 2⌋ = (39712452021609 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_div_sq_le_k7q2 7 (by norm_num) ((Nat.log 2 7 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((7 : ℚ) - (2 : ℚ) ^ Nat.log 2 7) / ((7 : ℚ) + (2 : ℚ) ^ Nat.log 2 7)) ^ (2 * k + 1)))) (log_lo_le_k7q2 7 12 (by norm_num)); rw [hfl] at h; exact h, by have h := log_div_sq_le_plus1_k7q2 7 (by norm_num) ((Nat.log 2 7 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((7 : ℚ) - (2 : ℚ) ^ Nat.log 2 7) / ((7 : ℚ) + (2 : ℚ) ^ Nat.log 2 7)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) (log_le_hi_k7q2 7 12 (by norm_num)); rw [hfh] at h; exact h⟩
lemma b8_k7q2 :
    (((32491274088747 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 8 / (8 : ℝ) ^ 2 ∧
      Real.log 8 / (8 : ℝ) ^ 2 ≤ (((32491274088802 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊((Nat.log 2 8 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((8 : ℚ) - (2 : ℚ) ^ Nat.log 2 8) / ((8 : ℚ) + (2 : ℚ) ^ Nat.log 2 8)) ^ (2 * k + 1)))) * 10 ^ 15 / (((8 : ℕ) : ℚ)) ^ 2⌋ = (32491274088747 : ℤ) := by decide +kernel
  have hfh : ⌊((Nat.log 2 8 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((8 : ℚ) - (2 : ℚ) ^ Nat.log 2 8) / ((8 : ℚ) + (2 : ℚ) ^ Nat.log 2 8)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) * 10 ^ 15 / (((8 : ℕ) : ℚ)) ^ 2⌋ = (32491274088802 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_div_sq_le_k7q2 8 (by norm_num) ((Nat.log 2 8 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((8 : ℚ) - (2 : ℚ) ^ Nat.log 2 8) / ((8 : ℚ) + (2 : ℚ) ^ Nat.log 2 8)) ^ (2 * k + 1)))) (log_lo_le_k7q2 8 12 (by norm_num)); rw [hfl] at h; exact h, by have h := log_div_sq_le_plus1_k7q2 8 (by norm_num) ((Nat.log 2 8 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((8 : ℚ) - (2 : ℚ) ^ Nat.log 2 8) / ((8 : ℚ) + (2 : ℚ) ^ Nat.log 2 8)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) (log_le_hi_k7q2 8 12 (by norm_num)); rw [hfh] at h; exact h⟩
lemma b9_k7q2 :
    (((27126229349829 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 9 / (9 : ℝ) ^ 2 ∧
      Real.log 9 / (9 : ℝ) ^ 2 ≤ (((27126229349873 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊((Nat.log 2 9 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((9 : ℚ) - (2 : ℚ) ^ Nat.log 2 9) / ((9 : ℚ) + (2 : ℚ) ^ Nat.log 2 9)) ^ (2 * k + 1)))) * 10 ^ 15 / (((9 : ℕ) : ℚ)) ^ 2⌋ = (27126229349829 : ℤ) := by decide +kernel
  have hfh : ⌊((Nat.log 2 9 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((9 : ℚ) - (2 : ℚ) ^ Nat.log 2 9) / ((9 : ℚ) + (2 : ℚ) ^ Nat.log 2 9)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) * 10 ^ 15 / (((9 : ℕ) : ℚ)) ^ 2⌋ = (27126229349873 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_div_sq_le_k7q2 9 (by norm_num) ((Nat.log 2 9 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((9 : ℚ) - (2 : ℚ) ^ Nat.log 2 9) / ((9 : ℚ) + (2 : ℚ) ^ Nat.log 2 9)) ^ (2 * k + 1)))) (log_lo_le_k7q2 9 12 (by norm_num)); rw [hfl] at h; exact h, by have h := log_div_sq_le_plus1_k7q2 9 (by norm_num) ((Nat.log 2 9 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((9 : ℚ) - (2 : ℚ) ^ Nat.log 2 9) / ((9 : ℚ) + (2 : ℚ) ^ Nat.log 2 9)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) (log_le_hi_k7q2 9 12 (by norm_num)); rw [hfh] at h; exact h⟩
lemma b10_k7q2 :
    (((23025850929940 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 10 / (10 : ℝ) ^ 2 ∧
      Real.log 10 / (10 : ℝ) ^ 2 ≤ (((23025850929975 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊((Nat.log 2 10 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((10 : ℚ) - (2 : ℚ) ^ Nat.log 2 10) / ((10 : ℚ) + (2 : ℚ) ^ Nat.log 2 10)) ^ (2 * k + 1)))) * 10 ^ 15 / (((10 : ℕ) : ℚ)) ^ 2⌋ = (23025850929940 : ℤ) := by decide +kernel
  have hfh : ⌊((Nat.log 2 10 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((10 : ℚ) - (2 : ℚ) ^ Nat.log 2 10) / ((10 : ℚ) + (2 : ℚ) ^ Nat.log 2 10)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) * 10 ^ 15 / (((10 : ℕ) : ℚ)) ^ 2⌋ = (23025850929975 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_div_sq_le_k7q2 10 (by norm_num) ((Nat.log 2 10 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((10 : ℚ) - (2 : ℚ) ^ Nat.log 2 10) / ((10 : ℚ) + (2 : ℚ) ^ Nat.log 2 10)) ^ (2 * k + 1)))) (log_lo_le_k7q2 10 12 (by norm_num)); rw [hfl] at h; exact h, by have h := log_div_sq_le_plus1_k7q2 10 (by norm_num) ((Nat.log 2 10 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((10 : ℚ) - (2 : ℚ) ^ Nat.log 2 10) / ((10 : ℚ) + (2 : ℚ) ^ Nat.log 2 10)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) (log_le_hi_k7q2 10 12 (by norm_num)); rw [hfh] at h; exact h⟩
lemma b11_k7q2 :
    (((19817316304118 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 11 / (11 : ℝ) ^ 2 ∧
      Real.log 11 / (11 : ℝ) ^ 2 ≤ (((19817316304148 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊((Nat.log 2 11 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((11 : ℚ) - (2 : ℚ) ^ Nat.log 2 11) / ((11 : ℚ) + (2 : ℚ) ^ Nat.log 2 11)) ^ (2 * k + 1)))) * 10 ^ 15 / (((11 : ℕ) : ℚ)) ^ 2⌋ = (19817316304118 : ℤ) := by decide +kernel
  have hfh : ⌊((Nat.log 2 11 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((11 : ℚ) - (2 : ℚ) ^ Nat.log 2 11) / ((11 : ℚ) + (2 : ℚ) ^ Nat.log 2 11)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) * 10 ^ 15 / (((11 : ℕ) : ℚ)) ^ 2⌋ = (19817316304148 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_div_sq_le_k7q2 11 (by norm_num) ((Nat.log 2 11 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((11 : ℚ) - (2 : ℚ) ^ Nat.log 2 11) / ((11 : ℚ) + (2 : ℚ) ^ Nat.log 2 11)) ^ (2 * k + 1)))) (log_lo_le_k7q2 11 12 (by norm_num)); rw [hfl] at h; exact h, by have h := log_div_sq_le_plus1_k7q2 11 (by norm_num) ((Nat.log 2 11 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((11 : ℚ) - (2 : ℚ) ^ Nat.log 2 11) / ((11 : ℚ) + (2 : ℚ) ^ Nat.log 2 11)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) (log_le_hi_k7q2 11 12 (by norm_num)); rw [hfh] at h; exact h⟩
lemma b12_k7q2 :
    (((17256296179083 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 12 / (12 : ℝ) ^ 2 ∧
      Real.log 12 / (12 : ℝ) ^ 2 ≤ (((17256296179107 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊((Nat.log 2 12 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((12 : ℚ) - (2 : ℚ) ^ Nat.log 2 12) / ((12 : ℚ) + (2 : ℚ) ^ Nat.log 2 12)) ^ (2 * k + 1)))) * 10 ^ 15 / (((12 : ℕ) : ℚ)) ^ 2⌋ = (17256296179083 : ℤ) := by decide +kernel
  have hfh : ⌊((Nat.log 2 12 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((12 : ℚ) - (2 : ℚ) ^ Nat.log 2 12) / ((12 : ℚ) + (2 : ℚ) ^ Nat.log 2 12)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) * 10 ^ 15 / (((12 : ℕ) : ℚ)) ^ 2⌋ = (17256296179107 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_div_sq_le_k7q2 12 (by norm_num) ((Nat.log 2 12 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((12 : ℚ) - (2 : ℚ) ^ Nat.log 2 12) / ((12 : ℚ) + (2 : ℚ) ^ Nat.log 2 12)) ^ (2 * k + 1)))) (log_lo_le_k7q2 12 12 (by norm_num)); rw [hfl] at h; exact h, by have h := log_div_sq_le_plus1_k7q2 12 (by norm_num) ((Nat.log 2 12 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((12 : ℚ) - (2 : ℚ) ^ Nat.log 2 12) / ((12 : ℚ) + (2 : ℚ) ^ Nat.log 2 12)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) (log_le_hi_k7q2 12 12 (by norm_num)); rw [hfh] at h; exact h⟩
lemma b13_k7q2 :
    (((15177215132908 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 13 / (13 : ℝ) ^ 2 ∧
      Real.log 13 / (13 : ℝ) ^ 2 ≤ (((15177215132929 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊((Nat.log 2 13 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((13 : ℚ) - (2 : ℚ) ^ Nat.log 2 13) / ((13 : ℚ) + (2 : ℚ) ^ Nat.log 2 13)) ^ (2 * k + 1)))) * 10 ^ 15 / (((13 : ℕ) : ℚ)) ^ 2⌋ = (15177215132908 : ℤ) := by decide +kernel
  have hfh : ⌊((Nat.log 2 13 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((13 : ℚ) - (2 : ℚ) ^ Nat.log 2 13) / ((13 : ℚ) + (2 : ℚ) ^ Nat.log 2 13)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) * 10 ^ 15 / (((13 : ℕ) : ℚ)) ^ 2⌋ = (15177215132929 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_div_sq_le_k7q2 13 (by norm_num) ((Nat.log 2 13 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((13 : ℚ) - (2 : ℚ) ^ Nat.log 2 13) / ((13 : ℚ) + (2 : ℚ) ^ Nat.log 2 13)) ^ (2 * k + 1)))) (log_lo_le_k7q2 13 12 (by norm_num)); rw [hfl] at h; exact h, by have h := log_div_sq_le_plus1_k7q2 13 (by norm_num) ((Nat.log 2 13 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((13 : ℚ) - (2 : ℚ) ^ Nat.log 2 13) / ((13 : ℚ) + (2 : ℚ) ^ Nat.log 2 13)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) (log_le_hi_k7q2 13 12 (by norm_num)); rw [hfh] at h; exact h⟩
lemma b14_k7q2 :
    (((13464578212322 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 14 / (14 : ℝ) ^ 2 ∧
      Real.log 14 / (14 : ℝ) ^ 2 ≤ (((13464578212340 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊((Nat.log 2 14 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((14 : ℚ) - (2 : ℚ) ^ Nat.log 2 14) / ((14 : ℚ) + (2 : ℚ) ^ Nat.log 2 14)) ^ (2 * k + 1)))) * 10 ^ 15 / (((14 : ℕ) : ℚ)) ^ 2⌋ = (13464578212322 : ℤ) := by decide +kernel
  have hfh : ⌊((Nat.log 2 14 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((14 : ℚ) - (2 : ℚ) ^ Nat.log 2 14) / ((14 : ℚ) + (2 : ℚ) ^ Nat.log 2 14)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) * 10 ^ 15 / (((14 : ℕ) : ℚ)) ^ 2⌋ = (13464578212340 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_div_sq_le_k7q2 14 (by norm_num) ((Nat.log 2 14 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((14 : ℚ) - (2 : ℚ) ^ Nat.log 2 14) / ((14 : ℚ) + (2 : ℚ) ^ Nat.log 2 14)) ^ (2 * k + 1)))) (log_lo_le_k7q2 14 12 (by norm_num)); rw [hfl] at h; exact h, by have h := log_div_sq_le_plus1_k7q2 14 (by norm_num) ((Nat.log 2 14 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((14 : ℚ) - (2 : ℚ) ^ Nat.log 2 14) / ((14 : ℚ) + (2 : ℚ) ^ Nat.log 2 14)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) (log_le_hi_k7q2 14 12 (by norm_num)); rw [hfh] at h; exact h⟩
lemma b15_k7q2 :
    (((12035778671565 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 15 / (15 : ℝ) ^ 2 ∧
      Real.log 15 / (15 : ℝ) ^ 2 ≤ (((12035778671581 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊((Nat.log 2 15 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((15 : ℚ) - (2 : ℚ) ^ Nat.log 2 15) / ((15 : ℚ) + (2 : ℚ) ^ Nat.log 2 15)) ^ (2 * k + 1)))) * 10 ^ 15 / (((15 : ℕ) : ℚ)) ^ 2⌋ = (12035778671565 : ℤ) := by decide +kernel
  have hfh : ⌊((Nat.log 2 15 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((15 : ℚ) - (2 : ℚ) ^ Nat.log 2 15) / ((15 : ℚ) + (2 : ℚ) ^ Nat.log 2 15)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) * 10 ^ 15 / (((15 : ℕ) : ℚ)) ^ 2⌋ = (12035778671581 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_div_sq_le_k7q2 15 (by norm_num) ((Nat.log 2 15 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((15 : ℚ) - (2 : ℚ) ^ Nat.log 2 15) / ((15 : ℚ) + (2 : ℚ) ^ Nat.log 2 15)) ^ (2 * k + 1)))) (log_lo_le_k7q2 15 12 (by norm_num)); rw [hfl] at h; exact h, by have h := log_div_sq_le_plus1_k7q2 15 (by norm_num) ((Nat.log 2 15 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((15 : ℚ) - (2 : ℚ) ^ Nat.log 2 15) / ((15 : ℚ) + (2 : ℚ) ^ Nat.log 2 15)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) (log_le_hi_k7q2 15 12 (by norm_num)); rw [hfh] at h; exact h⟩
lemma b16_k7q2 :
    (((10830424696249 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 16 / (16 : ℝ) ^ 2 ∧
      Real.log 16 / (16 : ℝ) ^ 2 ≤ (((10830424696262 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊((Nat.log 2 16 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((16 : ℚ) - (2 : ℚ) ^ Nat.log 2 16) / ((16 : ℚ) + (2 : ℚ) ^ Nat.log 2 16)) ^ (2 * k + 1)))) * 10 ^ 15 / (((16 : ℕ) : ℚ)) ^ 2⌋ = (10830424696249 : ℤ) := by decide +kernel
  have hfh : ⌊((Nat.log 2 16 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((16 : ℚ) - (2 : ℚ) ^ Nat.log 2 16) / ((16 : ℚ) + (2 : ℚ) ^ Nat.log 2 16)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) * 10 ^ 15 / (((16 : ℕ) : ℚ)) ^ 2⌋ = (10830424696262 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_div_sq_le_k7q2 16 (by norm_num) ((Nat.log 2 16 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((16 : ℚ) - (2 : ℚ) ^ Nat.log 2 16) / ((16 : ℚ) + (2 : ℚ) ^ Nat.log 2 16)) ^ (2 * k + 1)))) (log_lo_le_k7q2 16 12 (by norm_num)); rw [hfl] at h; exact h, by have h := log_div_sq_le_plus1_k7q2 16 (by norm_num) ((Nat.log 2 16 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((16 : ℚ) - (2 : ℚ) ^ Nat.log 2 16) / ((16 : ℚ) + (2 : ℚ) ^ Nat.log 2 16)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) (log_le_hi_k7q2 16 12 (by norm_num)); rw [hfh] at h; exact h⟩
lemma b17_k7q2 :
    (((9803506380817 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 17 / (17 : ℝ) ^ 2 ∧
      Real.log 17 / (17 : ℝ) ^ 2 ≤ (((9803506380829 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊((Nat.log 2 17 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((17 : ℚ) - (2 : ℚ) ^ Nat.log 2 17) / ((17 : ℚ) + (2 : ℚ) ^ Nat.log 2 17)) ^ (2 * k + 1)))) * 10 ^ 15 / (((17 : ℕ) : ℚ)) ^ 2⌋ = (9803506380817 : ℤ) := by decide +kernel
  have hfh : ⌊((Nat.log 2 17 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((17 : ℚ) - (2 : ℚ) ^ Nat.log 2 17) / ((17 : ℚ) + (2 : ℚ) ^ Nat.log 2 17)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) * 10 ^ 15 / (((17 : ℕ) : ℚ)) ^ 2⌋ = (9803506380829 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_div_sq_le_k7q2 17 (by norm_num) ((Nat.log 2 17 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((17 : ℚ) - (2 : ℚ) ^ Nat.log 2 17) / ((17 : ℚ) + (2 : ℚ) ^ Nat.log 2 17)) ^ (2 * k + 1)))) (log_lo_le_k7q2 17 12 (by norm_num)); rw [hfl] at h; exact h, by have h := log_div_sq_le_plus1_k7q2 17 (by norm_num) ((Nat.log 2 17 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((17 : ℚ) - (2 : ℚ) ^ Nat.log 2 17) / ((17 : ℚ) + (2 : ℚ) ^ Nat.log 2 17)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) (log_le_hi_k7q2 17 12 (by norm_num)); rw [hfh] at h; exact h⟩
lemma b18_k7q2 :
    (((8920900487333 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 18 / (18 : ℝ) ^ 2 ∧
      Real.log 18 / (18 : ℝ) ^ 2 ≤ (((8920900487344 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊((Nat.log 2 18 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((18 : ℚ) - (2 : ℚ) ^ Nat.log 2 18) / ((18 : ℚ) + (2 : ℚ) ^ Nat.log 2 18)) ^ (2 * k + 1)))) * 10 ^ 15 / (((18 : ℕ) : ℚ)) ^ 2⌋ = (8920900487333 : ℤ) := by decide +kernel
  have hfh : ⌊((Nat.log 2 18 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((18 : ℚ) - (2 : ℚ) ^ Nat.log 2 18) / ((18 : ℚ) + (2 : ℚ) ^ Nat.log 2 18)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) * 10 ^ 15 / (((18 : ℕ) : ℚ)) ^ 2⌋ = (8920900487344 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_div_sq_le_k7q2 18 (by norm_num) ((Nat.log 2 18 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((18 : ℚ) - (2 : ℚ) ^ Nat.log 2 18) / ((18 : ℚ) + (2 : ℚ) ^ Nat.log 2 18)) ^ (2 * k + 1)))) (log_lo_le_k7q2 18 12 (by norm_num)); rw [hfl] at h; exact h, by have h := log_div_sq_le_plus1_k7q2 18 (by norm_num) ((Nat.log 2 18 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((18 : ℚ) - (2 : ℚ) ^ Nat.log 2 18) / ((18 : ℚ) + (2 : ℚ) ^ Nat.log 2 18)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) (log_le_hi_k7q2 18 12 (by norm_num)); rw [hfh] at h; exact h⟩
lemma b19_k7q2 :
    (((8156340662510 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 19 / (19 : ℝ) ^ 2 ∧
      Real.log 19 / (19 : ℝ) ^ 2 ≤ (((8156340662520 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊((Nat.log 2 19 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((19 : ℚ) - (2 : ℚ) ^ Nat.log 2 19) / ((19 : ℚ) + (2 : ℚ) ^ Nat.log 2 19)) ^ (2 * k + 1)))) * 10 ^ 15 / (((19 : ℕ) : ℚ)) ^ 2⌋ = (8156340662510 : ℤ) := by decide +kernel
  have hfh : ⌊((Nat.log 2 19 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((19 : ℚ) - (2 : ℚ) ^ Nat.log 2 19) / ((19 : ℚ) + (2 : ℚ) ^ Nat.log 2 19)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) * 10 ^ 15 / (((19 : ℕ) : ℚ)) ^ 2⌋ = (8156340662520 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_div_sq_le_k7q2 19 (by norm_num) ((Nat.log 2 19 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((19 : ℚ) - (2 : ℚ) ^ Nat.log 2 19) / ((19 : ℚ) + (2 : ℚ) ^ Nat.log 2 19)) ^ (2 * k + 1)))) (log_lo_le_k7q2 19 12 (by norm_num)); rw [hfl] at h; exact h, by have h := log_div_sq_le_plus1_k7q2 19 (by norm_num) ((Nat.log 2 19 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((19 : ℚ) - (2 : ℚ) ^ Nat.log 2 19) / ((19 : ℚ) + (2 : ℚ) ^ Nat.log 2 19)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) (log_le_hi_k7q2 19 12 (by norm_num)); rw [hfh] at h; exact h⟩
lemma b20_k7q2 :
    (((7489330683884 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 20 / (20 : ℝ) ^ 2 ∧
      Real.log 20 / (20 : ℝ) ^ 2 ≤ (((7489330683893 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊((Nat.log 2 20 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((20 : ℚ) - (2 : ℚ) ^ Nat.log 2 20) / ((20 : ℚ) + (2 : ℚ) ^ Nat.log 2 20)) ^ (2 * k + 1)))) * 10 ^ 15 / (((20 : ℕ) : ℚ)) ^ 2⌋ = (7489330683884 : ℤ) := by decide +kernel
  have hfh : ⌊((Nat.log 2 20 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((20 : ℚ) - (2 : ℚ) ^ Nat.log 2 20) / ((20 : ℚ) + (2 : ℚ) ^ Nat.log 2 20)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) * 10 ^ 15 / (((20 : ℕ) : ℚ)) ^ 2⌋ = (7489330683893 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_div_sq_le_k7q2 20 (by norm_num) ((Nat.log 2 20 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((20 : ℚ) - (2 : ℚ) ^ Nat.log 2 20) / ((20 : ℚ) + (2 : ℚ) ^ Nat.log 2 20)) ^ (2 * k + 1)))) (log_lo_le_k7q2 20 12 (by norm_num)); rw [hfl] at h; exact h, by have h := log_div_sq_le_plus1_k7q2 20 (by norm_num) ((Nat.log 2 20 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((20 : ℚ) - (2 : ℚ) ^ Nat.log 2 20) / ((20 : ℚ) + (2 : ℚ) ^ Nat.log 2 20)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) (log_le_hi_k7q2 20 12 (by norm_num)); rw [hfh] at h; exact h⟩
lemma b21_k7q2 :
    (((6903678997105 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 21 / (21 : ℝ) ^ 2 ∧
      Real.log 21 / (21 : ℝ) ^ 2 ≤ (((6903678997113 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊((Nat.log 2 21 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((21 : ℚ) - (2 : ℚ) ^ Nat.log 2 21) / ((21 : ℚ) + (2 : ℚ) ^ Nat.log 2 21)) ^ (2 * k + 1)))) * 10 ^ 15 / (((21 : ℕ) : ℚ)) ^ 2⌋ = (6903678997105 : ℤ) := by decide +kernel
  have hfh : ⌊((Nat.log 2 21 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((21 : ℚ) - (2 : ℚ) ^ Nat.log 2 21) / ((21 : ℚ) + (2 : ℚ) ^ Nat.log 2 21)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) * 10 ^ 15 / (((21 : ℕ) : ℚ)) ^ 2⌋ = (6903678997113 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_div_sq_le_k7q2 21 (by norm_num) ((Nat.log 2 21 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((21 : ℚ) - (2 : ℚ) ^ Nat.log 2 21) / ((21 : ℚ) + (2 : ℚ) ^ Nat.log 2 21)) ^ (2 * k + 1)))) (log_lo_le_k7q2 21 12 (by norm_num)); rw [hfl] at h; exact h, by have h := log_div_sq_le_plus1_k7q2 21 (by norm_num) ((Nat.log 2 21 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((21 : ℚ) - (2 : ℚ) ^ Nat.log 2 21) / ((21 : ℚ) + (2 : ℚ) ^ Nat.log 2 21)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) (log_le_hi_k7q2 21 12 (by norm_num)); rw [hfh] at h; exact h⟩
lemma b22_k7q2 :
    (((6386451349913 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 22 / (22 : ℝ) ^ 2 ∧
      Real.log 22 / (22 : ℝ) ^ 2 ≤ (((6386451349921 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊((Nat.log 2 22 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((22 : ℚ) - (2 : ℚ) ^ Nat.log 2 22) / ((22 : ℚ) + (2 : ℚ) ^ Nat.log 2 22)) ^ (2 * k + 1)))) * 10 ^ 15 / (((22 : ℕ) : ℚ)) ^ 2⌋ = (6386451349913 : ℤ) := by decide +kernel
  have hfh : ⌊((Nat.log 2 22 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((22 : ℚ) - (2 : ℚ) ^ Nat.log 2 22) / ((22 : ℚ) + (2 : ℚ) ^ Nat.log 2 22)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) * 10 ^ 15 / (((22 : ℕ) : ℚ)) ^ 2⌋ = (6386451349921 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_div_sq_le_k7q2 22 (by norm_num) ((Nat.log 2 22 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((22 : ℚ) - (2 : ℚ) ^ Nat.log 2 22) / ((22 : ℚ) + (2 : ℚ) ^ Nat.log 2 22)) ^ (2 * k + 1)))) (log_lo_le_k7q2 22 12 (by norm_num)); rw [hfl] at h; exact h, by have h := log_div_sq_le_plus1_k7q2 22 (by norm_num) ((Nat.log 2 22 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((22 : ℚ) - (2 : ℚ) ^ Nat.log 2 22) / ((22 : ℚ) + (2 : ℚ) ^ Nat.log 2 22)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) (log_le_hi_k7q2 22 12 (by norm_num)); rw [hfh] at h; exact h⟩
lemma b23_k7q2 :
    (((5927210238051 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 23 / (23 : ℝ) ^ 2 ∧
      Real.log 23 / (23 : ℝ) ^ 2 ≤ (((5927210238058 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊((Nat.log 2 23 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((23 : ℚ) - (2 : ℚ) ^ Nat.log 2 23) / ((23 : ℚ) + (2 : ℚ) ^ Nat.log 2 23)) ^ (2 * k + 1)))) * 10 ^ 15 / (((23 : ℕ) : ℚ)) ^ 2⌋ = (5927210238051 : ℤ) := by decide +kernel
  have hfh : ⌊((Nat.log 2 23 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((23 : ℚ) - (2 : ℚ) ^ Nat.log 2 23) / ((23 : ℚ) + (2 : ℚ) ^ Nat.log 2 23)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) * 10 ^ 15 / (((23 : ℕ) : ℚ)) ^ 2⌋ = (5927210238058 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_div_sq_le_k7q2 23 (by norm_num) ((Nat.log 2 23 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((23 : ℚ) - (2 : ℚ) ^ Nat.log 2 23) / ((23 : ℚ) + (2 : ℚ) ^ Nat.log 2 23)) ^ (2 * k + 1)))) (log_lo_le_k7q2 23 12 (by norm_num)); rw [hfl] at h; exact h, by have h := log_div_sq_le_plus1_k7q2 23 (by norm_num) ((Nat.log 2 23 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((23 : ℚ) - (2 : ℚ) ^ Nat.log 2 23) / ((23 : ℚ) + (2 : ℚ) ^ Nat.log 2 23)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) (log_le_hi_k7q2 23 12 (by norm_num)); rw [hfh] at h; exact h⟩
lemma b24_k7q2 :
    (((5517454566576 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 24 / (24 : ℝ) ^ 2 ∧
      Real.log 24 / (24 : ℝ) ^ 2 ≤ (((5517454566582 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊((Nat.log 2 24 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((24 : ℚ) - (2 : ℚ) ^ Nat.log 2 24) / ((24 : ℚ) + (2 : ℚ) ^ Nat.log 2 24)) ^ (2 * k + 1)))) * 10 ^ 15 / (((24 : ℕ) : ℚ)) ^ 2⌋ = (5517454566576 : ℤ) := by decide +kernel
  have hfh : ⌊((Nat.log 2 24 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((24 : ℚ) - (2 : ℚ) ^ Nat.log 2 24) / ((24 : ℚ) + (2 : ℚ) ^ Nat.log 2 24)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) * 10 ^ 15 / (((24 : ℕ) : ℚ)) ^ 2⌋ = (5517454566582 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_div_sq_le_k7q2 24 (by norm_num) ((Nat.log 2 24 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((24 : ℚ) - (2 : ℚ) ^ Nat.log 2 24) / ((24 : ℚ) + (2 : ℚ) ^ Nat.log 2 24)) ^ (2 * k + 1)))) (log_lo_le_k7q2 24 12 (by norm_num)); rw [hfl] at h; exact h, by have h := log_div_sq_le_plus1_k7q2 24 (by norm_num) ((Nat.log 2 24 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((24 : ℚ) - (2 : ℚ) ^ Nat.log 2 24) / ((24 : ℚ) + (2 : ℚ) ^ Nat.log 2 24)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) (log_le_hi_k7q2 24 12 (by norm_num)); rw [hfh] at h; exact h⟩
lemma b25_k7q2 :
    (((5150201319789 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 25 / (25 : ℝ) ^ 2 ∧
      Real.log 25 / (25 : ℝ) ^ 2 ≤ (((5150201319794 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊((Nat.log 2 25 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((25 : ℚ) - (2 : ℚ) ^ Nat.log 2 25) / ((25 : ℚ) + (2 : ℚ) ^ Nat.log 2 25)) ^ (2 * k + 1)))) * 10 ^ 15 / (((25 : ℕ) : ℚ)) ^ 2⌋ = (5150201319789 : ℤ) := by decide +kernel
  have hfh : ⌊((Nat.log 2 25 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((25 : ℚ) - (2 : ℚ) ^ Nat.log 2 25) / ((25 : ℚ) + (2 : ℚ) ^ Nat.log 2 25)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) * 10 ^ 15 / (((25 : ℕ) : ℚ)) ^ 2⌋ = (5150201319794 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_div_sq_le_k7q2 25 (by norm_num) ((Nat.log 2 25 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((25 : ℚ) - (2 : ℚ) ^ Nat.log 2 25) / ((25 : ℚ) + (2 : ℚ) ^ Nat.log 2 25)) ^ (2 * k + 1)))) (log_lo_le_k7q2 25 12 (by norm_num)); rw [hfl] at h; exact h, by have h := log_div_sq_le_plus1_k7q2 25 (by norm_num) ((Nat.log 2 25 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((25 : ℚ) - (2 : ℚ) ^ Nat.log 2 25) / ((25 : ℚ) + (2 : ℚ) ^ Nat.log 2 25)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) (log_le_hi_k7q2 25 12 (by norm_num)); rw [hfh] at h; exact h⟩
lemma harmonic65536_le_k7q2 : harmonic 65536 ≤ (11667578183235819423 / 10 ^ 18 : ℚ) := by
  have hint := harmonic65536_hi_k7q2
  unfold harmonic
  have hle : (∑ k ∈ Finset.range 65536, ((↑(k + 1) : ℚ))⁻¹) ≤
      ∑ k ∈ Finset.range 65536, ((((10 ^ 18 + k) / (k + 1) : ℕ) : ℚ) / 10 ^ 18) := by
    apply Finset.sum_le_sum
    intro k hk
    have hmod : (10 ^ 18 + k) % (k + 1) ≤ k := Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos k))
    have hprod : (10 ^ 18 : ℕ) ≤ ((10 ^ 18 + k) / (k + 1)) * (k + 1) := by
      have h := Nat.div_add_mod' (10 ^ 18 + k) (k + 1); omega
    have hqprod : (10 ^ 18 : ℚ) ≤ ((((10 ^ 18 + k) / (k + 1) : ℕ) : ℚ)) * (k + 1) := by
      exact_mod_cast hprod
    have hq := div_le_div_of_nonneg_right hqprod (by positivity : (0 : ℚ) ≤ (10 ^ 18 : ℚ) * (k + 1))
    have hkpos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
    have h18 : (10 ^ 18 : ℚ) ≠ 0 := by norm_num
    have e1 : (10 ^ 18 : ℚ) / (10 ^ 18 * (k + 1)) = ((k + 1 : ℕ) : ℚ)⁻¹ := by
      field_simp [hkpos.ne', h18]; push_cast; ring
    have e2 : (((((10 ^ 18 + k) / (k + 1) : ℕ) : ℚ)) * (k + 1)) / (10 ^ 18 * (k + 1)) =
        ((((10 ^ 18 + k) / (k + 1) : ℕ) : ℚ)) / 10 ^ 18 := by field_simp [hkpos.ne', h18]
    rw [e1, e2] at hq
    exact hq
  have hsum_eq : (∑ k ∈ Finset.range 65536, ((((10 ^ 18 + k) / (k + 1) : ℕ) : ℚ) / 10 ^ 18)) =
      (11667578183235819423 / 10 ^ 18 : ℚ) := by
    calc (∑ k ∈ Finset.range 65536, ((((10 ^ 18 + k) / (k + 1) : ℕ) : ℚ) / 10 ^ 18))
        = (((∑ k ∈ Finset.range 65536, ((10 ^ 18 + k) / (k + 1))) : ℕ) : ℚ) / 10 ^ 18 := by
          rw [Nat.cast_sum, Finset.sum_div]
      _ = (11667578183235819423 : ℚ) / 10 ^ 18 := by rw [hint]; norm_num
      _ = (11667578183235819423 / 10 ^ 18 : ℚ) := by norm_num
  exact hle.trans (le_of_eq hsum_eq)
lemma le_harmonic65536_k7q2 : (11667578183235753955 / 10 ^ 18 : ℚ) ≤ harmonic 65536 := by
  have hint := harmonic65536_lo_k7q2
  unfold harmonic
  have hle : (∑ k ∈ Finset.range 65536, ((((10 ^ 18 : ℕ)) / (k + 1) : ℕ) : ℚ) / 10 ^ 18) ≤
      ∑ k ∈ Finset.range 65536, ((↑(k + 1) : ℚ))⁻¹ := by
    apply Finset.sum_le_sum
    intro k hk
    have hkpos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
    have h18 : (0 : ℚ) < (10 ^ 18 : ℚ) := by norm_num
    have hdiv : ((((10 ^ 18 : ℕ)) / (k + 1) : ℕ) : ℚ) ≤ (10 ^ 18 : ℚ) / ((k + 1 : ℕ) : ℚ) := by
      have h : ((((10 ^ 18 : ℕ)) / (k + 1) : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) ≤ (10 ^ 18 : ℚ) := by
        have hnat : ((10 ^ 18 : ℕ) / (k + 1)) * (k + 1) ≤ 10 ^ 18 := Nat.div_mul_le_self _ _
        exact_mod_cast hnat
      rw [le_div_iff₀ hkpos]
      linarith
    calc ((((10 ^ 18 : ℕ)) / (k + 1) : ℕ) : ℚ) / 10 ^ 18
        ≤ ((10 ^ 18 : ℚ) / ((k + 1 : ℕ) : ℚ)) / 10 ^ 18 :=
          div_le_div_of_nonneg_right hdiv (by norm_num)
      _ = ((k + 1 : ℕ) : ℚ)⁻¹ := by field_simp [hkpos.ne', h18.ne']
  have hsum_eq : (∑ k ∈ Finset.range 65536, ((((10 ^ 18 : ℕ)) / (k + 1) : ℕ) : ℚ) / 10 ^ 18) =
      (11667578183235753955 / 10 ^ 18 : ℚ) := by
    calc (∑ k ∈ Finset.range 65536, ((((10 ^ 18 : ℕ)) / (k + 1) : ℕ) : ℚ) / 10 ^ 18)
        = (((∑ k ∈ Finset.range 65536, ((10 ^ 18 : ℕ) / (k + 1))) : ℕ) : ℚ) / 10 ^ 18 := by
          rw [Nat.cast_sum, Finset.sum_div]
      _ = (11667578183235753955 : ℚ) / 10 ^ 18 := by rw [hint]; norm_num
      _ = (11667578183235753955 / 10 ^ 18 : ℚ) := by norm_num
  rw [hsum_eq] at hle
  exact hle
lemma gamma_lo_k7q2 :
    ((((11667578183235753955 : ℚ) / 10 ^ 18) - 16 * (6931471805599454 / 10 ^ 16) - 1 / 131072 : ℚ) : ℝ)
      ≤ eulerMascheroniConstant := by
  have h := LeanLab.RieselVaughan1983.emSeq_le_gamma 65535
  have hH : ((11667578183235753955 / 10 ^ 18 : ℚ) : ℝ) ≤ (harmonic 65536 : ℝ) := by
    exact_mod_cast le_harmonic65536_k7q2
  have hl := log_two_bounds16_k7q2.2
  have he : Real.log (((65535 : ℕ) : ℝ) + 1) = 16 * Real.log 2 := by
    have h65536 : (((65535 : ℕ) : ℝ) + 1) = (65536 : ℝ) := by norm_num
    rw [h65536]
    have h2 : (65536 : ℝ) = (2 : ℝ) ^ 16 := by norm_num
    rw [h2, Real.log_pow]; norm_num
  unfold LeanLab.RieselVaughan1983.emSeq at h
  rw [he] at h
  have h' : eulerMascheroniConstant ≥ (harmonic 65536 : ℝ) - 16 * Real.log 2 - 1 / 131072 := by
    have hh := h
    have hcast : ((65535 : ℕ) : ℝ) + 1 = (65536 : ℝ) := by norm_num
    rw [hcast] at hh
    have e1 : (1 : ℝ) / (2 * (65536 : ℝ)) = 1 / 131072 := by norm_num
    rw [e1] at hh
    simpa only [Nat.reduceAdd] using hh
  have hlog2 : 16 * Real.log 2 ≤ 16 * ((6931471805599454 / 10 ^ 16 : ℚ) : ℝ) :=
    mul_le_mul_of_nonneg_left hl (by norm_num)
  have hrat : ((((11667578183235753955 : ℚ) / 10 ^ 18) - 16 * (6931471805599454 / 10 ^ 16) -
      1 / 131072 : ℚ) : ℝ) = ((11667578183235753955 / 10 ^ 18 : ℚ) : ℝ) -
      16 * ((6931471805599454 / 10 ^ 16 : ℚ) : ℝ) - 1 / 131072 := by push_cast; ring
  rw [hrat]
  linarith
lemma gamma_hi_k7q2 :
    eulerMascheroniConstant ≤
      ((((11667578183235819423 : ℚ) / 10 ^ 18) - 16 * (6931471805599453 / 10 ^ 16) - 1 / 131072 +
        1 / 34359738368 : ℚ) : ℝ) := by
  have h := LeanLab.RieselVaughan1983.gamma_le_emSeq 65535
  have hH : (harmonic 65536 : ℝ) ≤ ((11667578183235819423 / 10 ^ 18 : ℚ) : ℝ) := by
    exact_mod_cast harmonic65536_le_k7q2
  have hl := log_two_bounds16_k7q2.1
  have he : Real.log (((65535 : ℕ) : ℝ) + 1) = 16 * Real.log 2 := by
    have h65536 : (((65535 : ℕ) : ℝ) + 1) = (65536 : ℝ) := by norm_num
    rw [h65536]
    have h2 : (65536 : ℝ) = (2 : ℝ) ^ 16 := by norm_num
    rw [h2, Real.log_pow]; norm_num
  unfold LeanLab.RieselVaughan1983.emSeq at h
  rw [he] at h
  have h' : eulerMascheroniConstant ≤ (harmonic 65536 : ℝ) - 16 * Real.log 2 - 1 / 131072 +
      1 / (8 * (65536 : ℝ) ^ 2) := by
    have hh := h
    have hcast : ((65535 : ℕ) : ℝ) + 1 = (65536 : ℝ) := by norm_num
    rw [hcast] at hh
    have e1 : (1 : ℝ) / (2 * (65536 : ℝ)) = 1 / 131072 := by norm_num
    rw [e1] at hh
    simpa only [Nat.reduceAdd] using hh
  have hlog2 : 16 * ((6931471805599453 / 10 ^ 16 : ℚ) : ℝ) ≤ 16 * Real.log 2 :=
    mul_le_mul_of_nonneg_left hl (by norm_num)
  have h8 : 1 / (8 * (65536 : ℝ) ^ 2) = 1 / 34359738368 := by norm_num
  rw [h8] at h'
  have hrat : ((((11667578183235819423 : ℚ) / 10 ^ 18) - 16 * (6931471805599453 / 10 ^ 16) -
      1 / 131072 + 1 / 34359738368 : ℚ) : ℝ) = ((11667578183235819423 / 10 ^ 18 : ℚ) : ℝ) -
      16 * ((6931471805599453 / 10 ^ 16 : ℚ) : ℝ) - 1 / 131072 + 1 / 34359738368 := by
    push_cast; ring
  rw [hrat]
  linarith
-- ===== Section 3: gamma1 upper bound from cseq at 100000 =====
lemma cseq_step_sharp_k7q2 (k : ℕ) (hk : 2 ≤ k) :
    |cseq (k + 1) - cseq k| ≤ (Real.log k + 2) / (4 * (k : ℝ) ^ 3) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hLs : Lsum (k + 1) = Lsum k + Real.log ((k : ℝ) + 1) / ((k : ℝ) + 1) := by
    unfold Lsum; rw [Finset.sum_Icc_succ_top (by omega)]; push_cast; ring
  have hd1 := log_one_add_inv_ge k (by omega)
  have hd2 := log_one_add_inv_le k (by omega)
  have hlog : Real.log ((k : ℝ) + 1) = Real.log k + Real.log (1 + (k : ℝ)⁻¹) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp
  set l := Real.log (k : ℝ)
  set d := Real.log (1 + (k : ℝ)⁻¹)
  unfold cseq; rw [hLs]; push_cast; rw [hlog]
  have hΔ : Lsum k + (l + d) / (k + 1) - (l + d) ^ 2 / 2 - (l + d) / (2 * (k + 1))
      - (Lsum k - l ^ 2 / 2 - l / (2 * k))
      = l / 2 * (1 / (k + 1) + 1 / k - 2 * d) + (d / (k + 1) - d ^ 2) / 2 := by
    field_simp; ring
  rw [hΔ]
  have hd1' : 2 ≤ d * (2 * k + 1) := by rw [div_le_iff₀ (by positivity)] at hd1; linarith
  have hd2' : d * (6 * (2 * k + 1) * k * (k + 1)) ≤ 12 * k * (k + 1) + 1 := by
    have e : 2 / (2 * (k : ℝ) + 1) + 1 / (6 * (2 * k + 1) * k * (k + 1))
        = (12 * k * (k + 1) + 1) / (6 * (2 * k + 1) * k * (k + 1)) := by field_simp; ring
    rw [e, le_div_iff₀ (by positivity)] at hd2; linarith
  have hP : 1 / ((k : ℝ) + 1) + 1 / k - 2 * d
      = ((2 * k + 1) ^ 2 - 2 * d * k * (k + 1) * (2 * k + 1)) / (k * (k + 1) * (2 * k + 1)) := by
    field_simp; ring
  have hP0 : 0 ≤ (2 * (k : ℝ) + 1) ^ 2 - 2 * d * k * (k + 1) * (2 * k + 1) := by nlinarith
  have hP1 : (2 * (k : ℝ) + 1) ^ 2 - 2 * d * k * (k + 1) * (2 * k + 1) ≤ 1 := by
    nlinarith [mul_pos hk0 (by positivity : (0:ℝ) < k + 1)]
  have hl0 : 0 ≤ l := Real.log_nonneg (by linarith)
  have hdk : 1 / ((k : ℝ) + 1) ≤ d := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have hd0 : 0 ≤ d := le_trans (by positivity) hdk
  -- upper bound on d
  have hdle : d ≤ 1 / k := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + (k:ℝ)⁻¹ by positivity)
    have e : 1 + (k:ℝ)⁻¹ - 1 = 1 / k := by field_simp; ring
    rw [e] at h
    exact h
  set P := 1 / ((k : ℝ) + 1) + 1 / k - 2 * d
  set t1 := l / 2 * P
  set t2 := (d / (k + 1) - d ^ 2) / 2
  have ht1_lo : 0 ≤ t1 := by
    apply mul_nonneg (by positivity)
    rw [hP]; exact div_nonneg hP0 (by positivity)
  have ht1_hi : t1 ≤ l / (4 * (k : ℝ) ^ 3) := by
    have hPe : P ≤ 1 / (k * (k + 1) * (2 * k + 1)) := by
      rw [hP]; apply div_le_div_of_nonneg_right hP1 (by positivity)
    have hstep : t1 ≤ l / 2 * (1 / (k * (k + 1) * (2 * k + 1))) :=
      mul_le_mul_of_nonneg_left hPe (by positivity)
    have hkk : k * (k + 1) * (2 * k + 1) ≥ 2 * (k : ℝ) ^ 3 := by nlinarith [hk', sq_nonneg (k:ℝ)]
    have hpos1 : (0 : ℝ) < k * (k + 1) * (2 * k + 1) := by positivity
    have hle1 : 1 / (k * (k + 1) * (2 * k + 1)) ≤ 1 / (2 * (k : ℝ) ^ 3) := by
      rw [div_le_div_iff₀ hpos1 (by positivity)]
      nlinarith [hkk]
    calc t1 ≤ l / 2 * (1 / (k * (k + 1) * (2 * k + 1))) := hstep
      _ ≤ l / 2 * (1 / (2 * (k : ℝ) ^ 3)) := mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ = l / (4 * (k : ℝ) ^ 3) := by ring
  have ht2_hi : t2 ≤ 0 := by
    have : d / ((k : ℝ) + 1) = d * (1 / (k + 1)) := by ring
    rw [show t2 = (d / ((k:ℝ)+1) - d^2)/2 from rfl, this]
    nlinarith
  have ht2_lo : -(1 / (2 * (k : ℝ) ^ 3)) ≤ t2 := by
    have hn : 0 ≤ d - 1 / ((k : ℝ) + 1) := by linarith
    have hup : d - 1 / ((k : ℝ) + 1) ≤ 1 / (k * (k + 1)) := by
      have e : 1 / ((k : ℝ) + 1) + 1 / (k * (k + 1)) = 1 / k := by field_simp; try ring
      linarith
    have hprod : d * (d - 1 / ((k : ℝ) + 1)) ≤ 1 / (k * (k * (k + 1))) := by
      have h1 : d * (d - 1 / ((k : ℝ) + 1)) ≤ (1 / k) * (1 / (k * (k + 1))) :=
        mul_le_mul hdle hup hn (by positivity)
      refine h1.trans_eq ?_
      field_simp
    have he' : t2 = -(d * (d - 1 / ((k : ℝ) + 1)) / 2) := by
      simp only [t2]; field_simp; try ring
    rw [he', neg_le_neg_iff]
    have h2 : d * (d - 1 / ((k : ℝ) + 1)) / 2 ≤ (1 / (k * (k * (k + 1)))) / 2 :=
      div_le_div_of_nonneg_right hprod (by norm_num)
    refine h2.trans ?_
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hk2 : (2 : ℝ) ≤ k := hk'
    nlinarith [mul_pos hk0 (by positivity : (0:ℝ) < k + 1), pow_pos hk0 3]
  have hup : t1 + t2 ≤ (l + 2) / (4 * (k : ℝ) ^ 3) := by
    have h : (l + 2) / (4 * (k : ℝ) ^ 3) = l / (4 * (k : ℝ) ^ 3) + 1 / (2 * (k : ℝ) ^ 3) := by field_simp; ring
    rw [h]
    have hpos : (0 : ℝ) < 1 / (2 * (k : ℝ) ^ 3) := by positivity
    linarith [ht1_hi, ht2_hi, hpos]
  have hlo : -((l + 2) / (4 * (k : ℝ) ^ 3)) ≤ t1 + t2 := by
    have h : -((l + 2) / (4 * (k : ℝ) ^ 3)) = - l / (4 * (k : ℝ) ^ 3) - 1 / (2 * (k : ℝ) ^ 3) := by field_simp; ring
    rw [h]
    have hnon : (0 : ℝ) ≤ l / (4 * (k : ℝ) ^ 3) := div_nonneg hl0 (by positivity)
    have hlow2 : -(1 / (2 * (k : ℝ) ^ 3)) ≤ t1 + t2 := by linarith [ht1_lo, ht2_lo]
    have hneg : (-l) / (4 * (k : ℝ) ^ 3) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have hmono : -l / (4 * (k : ℝ) ^ 3) - 1 / (2 * (k : ℝ) ^ 3) ≤ -(1 / (2 * (k : ℝ) ^ 3)) := by linarith [hneg]
    exact hmono.trans hlow2
  rw [abs_le]
  exact ⟨hlo, hup⟩
lemma t_step_k7q2 (k : ℕ) (hk : 20 ≤ k) :
    (Real.log k + 2) / (4 * (k : ℝ) ^ 3) ≤
      (Real.log k + 4) / (8 * (k : ℝ) ^ 2) - (Real.log ((k : ℝ) + 1) + 4) / (8 * ((k : ℝ) + 1) ^ 2) := by
  have hk' : (20 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  set l := Real.log (k : ℝ)
  set d := Real.log (((k : ℝ) + 1)) - Real.log (k : ℝ)
  have hd : d = Real.log (1 + (k : ℝ)⁻¹) := by
    have hlog : Real.log (((k : ℝ) + 1)) = Real.log k + Real.log (1 + (k : ℝ)⁻¹) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
    dsimp [d]; rw [hlog]; ring
  have hd0 : 0 ≤ d := by
    rw [hd]; apply Real.log_nonneg
    have hkpos : (0 : ℝ) < k := hk0
    have : (0 : ℝ) < (k : ℝ)⁻¹ := by positivity
    linarith
  have hd1 : d ≤ 1 / k := by
    rw [hd]
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + (k:ℝ)⁻¹ by positivity)
    have e : 1 + (k:ℝ)⁻¹ - 1 = 1 / k := by field_simp; ring
    rw [e] at h; exact h
  have hl : l ≤ k / 2 := by
    have h1 : Real.log ((k : ℝ) / 2) ≤ (k : ℝ) / 2 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h2 : Real.log ((k : ℝ) / 2) = Real.log k - Real.log 2 :=
      Real.log_div (by linarith) (by norm_num)
    have h3 : Real.log 2 ≤ (1 : ℝ) := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
      linarith
    linarith
  have hlog1 : Real.log (((k : ℝ) + 1)) = l + d := by
    simp only [d]; ring
  have ht : (Real.log k + 4) / (8 * (k : ℝ) ^ 2) - (Real.log ((k : ℝ) + 1) + 4) / (8 * ((k : ℝ) + 1) ^ 2)
      = ((l + 4) * (2 * (k : ℝ) + 1) - d * (k : ℝ) ^ 2) / (8 * (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2) := by
    rw [hlog1]
    have h1 : ((k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    have h2 : (k : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [ht]
  have hdk : d * (k : ℝ) ^ 2 ≤ k := by
    calc d * (k:ℝ)^2 ≤ (1/k) * (k:ℝ)^2 := mul_le_mul_of_nonneg_right hd1 (by positivity)
      _ = k := by field_simp
  have hkey : 2 * (l + 2) * ((k : ℝ) + 1) ^ 2 ≤ ((l + 4) * (2 * (k : ℝ) + 1) - d * (k : ℝ) ^ 2) * k := by
    have hmul : ((l + 4) * (2 * (k : ℝ) + 1) - d * (k : ℝ) ^ 2) * k
        ≥ ((l + 4) * (2 * (k : ℝ) + 1) - k) * k := by nlinarith
    have hexp : ((l + 4) * (2 * (k : ℝ) + 1) - k) * k - 2 * (l + 2) * ((k : ℝ) + 1) ^ 2
        = 3 * (k : ℝ) ^ 2 - 3 * l * k - 2 * l - 4 * k - 4 := by ring
    have hpos : 0 ≤ 3 * (k : ℝ) ^ 2 - 3 * l * k - 2 * l - 4 * k - 4 := by nlinarith [hl, hk']
    linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hkey (by positivity : (0:ℝ) ≤ 4 * (k:ℝ)^2)
  have e1 : ((l + 2) * (8 * (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2)) =
      2 * (l + 2) * ((k : ℝ) + 1) ^ 2 * (4 * (k:ℝ)^2) := by ring
  have e2 : (((l + 4) * (2 * (k : ℝ) + 1) - d * (k : ℝ) ^ 2) * (4 * (k : ℝ) ^ 3)) =
      ((l + 4) * (2 * (k : ℝ) + 1) - d * (k : ℝ) ^ 2) * k * (4 * (k:ℝ)^2) := by ring
  rw [e1, e2]
  simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
lemma cseq_add_t_step_k7q2 (k : ℕ) (hk : 20 ≤ k) :
    cseq (k + 1) + (Real.log ((k : ℝ) + 1) + 4) / (8 * ((k : ℝ) + 1) ^ 2) ≤
      cseq k + (Real.log k + 4) / (8 * (k : ℝ) ^ 2) := by
  have h1 := cseq_step_sharp_k7q2 k (by omega)
  have h2 := t_step_k7q2 k hk
  rw [abs_le] at h1
  linarith [h1.2]
lemma cseq_add_t_le_100000_k7q2 (n : ℕ) (hn : 100000 ≤ n) :
    cseq n + (Real.log n + 4) / (8 * (n : ℝ) ^ 2) ≤
      cseq 100000 + (Real.log 100000 + 4) / (8 * (100000 : ℝ) ^ 2) := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
      have hstep := cseq_add_t_step_k7q2 m (by omega)
      push_cast at hstep ⊢
      linarith
lemma stieltjes1_le_cseq_add_k7q2 :
    stieltjes1 ≤ cseq 100000 + (Real.log 100000 + 4) / (8 * (100000 : ℝ) ^ 2) := by
  have hzero : Tendsto (fun n : ℕ => (Real.log n + 4) / (8 * (n : ℝ) ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => Real.log (n:ℝ) / (8 * (n:ℝ))) atTop (𝓝 0) := by
      have h := (Real.tendsto_pow_log_div_mul_add_atTop 8 0 1 (by norm_num)).comp
        tendsto_natCast_atTop_atTop
      simpa [Function.comp_def] using h
    have h2 : Tendsto (fun n : ℕ => (1:ℝ)/(n:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    have hs := h1.add h2
    rw [add_zero] at hs
    refine squeeze_zero' ?_ ?_ hs
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
      have : (0:ℝ) < n := by linarith
      positivity
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
      have hn0 : (0:ℝ) < n := by linarith
      have hln : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg hn1
      have hpos : (0:ℝ) < 8 * (n:ℝ) ^ 2 := by positivity
      rw [div_le_iff₀ hpos]
      have hnne : (n:ℝ) ≠ 0 := hn0.ne'
      have e : (Real.log (n:ℝ)/(8*(n:ℝ)) + 1/(n:ℝ)) * (8*(n:ℝ)^2) =
          (n:ℝ)*Real.log (n:ℝ) + 8*(n:ℝ) := by field_simp; try ring
      rw [e]
      nlinarith [hln, hn1]
  have ht : Tendsto (fun n : ℕ => cseq n + (Real.log n + 4) / (8 * (n : ℝ) ^ 2)) atTop (𝓝 stieltjes1) := by
    have := cseq_tendsto_stieltjes1.add hzero
    rwa [add_zero] at this
  exact le_of_tendsto ht (Filter.eventually_atTop.2 ⟨100000, cseq_add_t_le_100000_k7q2⟩)
private lemma log_div_x_hasDeriv_k7q2 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => Real.log y / y) ((1 - Real.log x) / x ^ 2) x := by
  have hx0 : x ≠ 0 := hx.ne'
  have hlog := Real.hasDerivAt_log hx0
  have h := hlog.div (hasDerivAt_id x) hx0
  have hfun : (Real.log / id : ℝ → ℝ) = fun y : ℝ => Real.log y / y := rfl
  rw [hfun] at h
  convert h using 1
  simp only [id_eq]
  field_simp [hx0]

private lemma log_div_x_convex_k7q2 (hlog2 : (2 : ℝ) / 3 ≤ Real.log 2) :
    ConvexOn ℝ (Set.Ioi (5000 : ℝ)) (fun x : ℝ => Real.log x / x) := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ioi (5000 : ℝ)) ?_ ?_ ?_
  · refine ContinuousOn.div ?_ continuousOn_id ?_
    · refine ContinuousOn.log continuousOn_id ?_
      intro x hx
      have hx0 : 0 < x := by have := Set.mem_Ioi.mp hx; linarith
      exact hx0.ne'
    · intro x hx
      have hx0 : 0 < x := by have := Set.mem_Ioi.mp hx; linarith
      exact hx0.ne'
  · rw [interior_Ioi]
    intro x hx
    have hx0 : 0 < x := by have := Set.mem_Ioi.mp hx; linarith
    exact (log_div_x_hasDeriv_k7q2 x hx0).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    have hFderiv : ∀ x ∈ Set.Ioi (5000 : ℝ),
        deriv (fun x : ℝ => Real.log x / x) x = (1 - Real.log x) / x ^ 2 := by
      intro x hx
      have hx0 : 0 < x := by have := Set.mem_Ioi.mp hx; linarith
      exact (log_div_x_hasDeriv_k7q2 x hx0).deriv
    have hgderiv : ∀ x ∈ Set.Ioi (5000 : ℝ),
        HasDerivAt (fun x : ℝ => (1 - Real.log x) / x ^ 2) ((2 * Real.log x - 3) / x ^ 3) x := by
      intro x hx
      have hxpos : 0 < x := by have := Set.mem_Ioi.mp hx; linarith
      have h1 : HasDerivAt (fun y : ℝ => 1 - Real.log y) (-(x⁻¹)) x := by
        have := (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_log hxpos.ne')
        convert this using 1
        ring
      have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have hdiv := h1.div h2 (pow_ne_zero 2 hxpos.ne')
      convert hdiv using 1
      field_simp [hxpos.ne']
      ring
    have hgmono : MonotoneOn (fun x : ℝ => (1 - Real.log x) / x ^ 2) (Set.Ioi (5000 : ℝ)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioi (5000 : ℝ))
      · intro x hx
        exact (hgderiv x hx).continuousAt.continuousWithinAt
      · rw [interior_Ioi]
        intro x hx
        exact (hgderiv x hx).differentiableAt.differentiableWithinAt
      · rw [interior_Ioi]
        intro x hx
        have hx5000 : (5000 : ℝ) < x := Set.mem_Ioi.mp hx
        rw [(hgderiv x hx).deriv]
        have hlogx : (2 : ℝ) ≤ Real.log x := by
          have h8 : Real.log 8 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
          have hlog8 : Real.log 8 = 3 * Real.log 2 := by
            rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
          rw [hlog8] at h8
          linarith
        have hnum : 0 ≤ 2 * Real.log x - 3 := by linarith
        have hpos : (0 : ℝ) < x ^ 3 := by positivity
        exact div_nonneg hnum hpos.le
    intro a ha b hb hab
    rw [hFderiv a ha, hFderiv b hb]
    exact hgmono ha hb hab

private lemma midpoint_bound_k7q2 (hlog2 : (2 : ℝ) / 3 ≤ Real.log 2) (m : ℕ) (hm : 8192 ≤ m) :
    Real.log (m : ℝ) / (m : ℝ) ≤
      ∫ x in ((m : ℝ) - 1 / 2)..((m : ℝ) + 1 / 2), Real.log x / x := by
  have hmR : (8192 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  set F : ℝ → ℝ := fun x => Real.log x / x with hFdef
  have hmS : (m : ℝ) ∈ Set.Ioi (5000 : ℝ) := by
    show (5000 : ℝ) < (m : ℝ); linarith
  have hderivm : HasDerivAt F ((1 - Real.log (m : ℝ)) / (m : ℝ) ^ 2) (m : ℝ) := by
    rw [hFdef]; exact log_div_x_hasDeriv_k7q2 _ hmpos
  have hFderivm : deriv F (m : ℝ) = (1 - Real.log (m : ℝ)) / (m : ℝ) ^ 2 := hderivm.deriv
  have hconv : ConvexOn ℝ (Set.Ioi (5000 : ℝ)) F := by
    rw [hFdef]; exact log_div_x_convex_k7q2 hlog2
  have htan : ∀ x ∈ Set.Icc ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2),
      F (m : ℝ) + ((1 - Real.log (m : ℝ)) / (m : ℝ) ^ 2) * (x - (m : ℝ)) ≤ F x := by
    intro x hx
    have hxS : x ∈ Set.Ioi (5000 : ℝ) := by
      show (5000 : ℝ) < x; linarith [hx.1]
    rcases lt_trichotomy x (m : ℝ) with hlt | heq | hgt
    · have hle := hconv.slope_le_deriv hxS hmS hlt hderivm.differentiableAt
      rw [hFderivm, slope_def_field] at hle
      have hden : 0 < (m : ℝ) - x := by linarith
      have hmul := (div_le_iff₀ hden).mp hle
      have hmdiff : (m : ℝ) - x = -(x - (m : ℝ)) := by ring
      rw [hmdiff] at hmul
      nlinarith
    · subst heq
      simp
    · have hle := hconv.deriv_le_slope hmS hxS hgt hderivm.differentiableAt
      rw [hFderivm, slope_def_field] at hle
      have hden : 0 < x - (m : ℝ) := by linarith
      have hmul := (le_div_iff₀ hden).mp hle
      nlinarith
  have hint : ∫ x in ((m : ℝ) - 1 / 2)..((m : ℝ) + 1 / 2),
      (F (m : ℝ) + ((1 - Real.log (m : ℝ)) / (m : ℝ) ^ 2) * (x - (m : ℝ))) ≤
      ∫ x in ((m : ℝ) - 1 / 2)..((m : ℝ) + 1 / 2), F x := by
    have hab : ((m : ℝ) - 1 / 2) ≤ ((m : ℝ) + 1 / 2) := by linarith
    have hf : IntervalIntegrable (fun x : ℝ => F (m : ℝ) + ((1 - Real.log (m : ℝ)) / (m : ℝ) ^ 2) * (x - (m : ℝ))) volume ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) := by
      apply Continuous.intervalIntegrable
      fun_prop
    have hg : IntervalIntegrable F volume ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) := by
      apply ContinuousOn.intervalIntegrable
      rw [show F = fun x : ℝ => Real.log x / x from hFdef]
      refine ContinuousOn.div ?_ continuousOn_id ?_
      · refine ContinuousOn.log continuousOn_id ?_
        intro x hx
        rw [Set.mem_uIcc] at hx
        have hxpos : (0 : ℝ) < x := by
          rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · linarith
          · push_cast at h1; linarith
        simpa using hxpos.ne'
      · intro x hx
        rw [Set.mem_uIcc] at hx
        have hxpos : (0 : ℝ) < x := by
          rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · linarith
          · push_cast at h1; linarith
        exact hxpos.ne'
    exact intervalIntegral.integral_mono_on hab hf hg htan
  have hintlin : ∫ x in ((m : ℝ) - 1 / 2)..((m : ℝ) + 1 / 2),
      (F (m : ℝ) + ((1 - Real.log (m : ℝ)) / (m : ℝ) ^ 2) * (x - (m : ℝ))) = F (m : ℝ) := by
    set c : ℝ := (1 - Real.log (m : ℝ)) / (m : ℝ) ^ 2 with hc
    have hG : ∀ x, HasDerivAt (fun y : ℝ => F (m : ℝ) * y + c * (y - (m : ℝ)) ^ 2 / 2)
        (F (m : ℝ) + c * (x - (m : ℝ))) x := by
      intro x
      have h1 : HasDerivAt (fun y : ℝ => F (m : ℝ) * y) (F (m : ℝ)) x := by
        simpa using (hasDerivAt_id x).const_mul (F (m : ℝ))
      have hsub : HasDerivAt (fun y : ℝ => y - (m : ℝ)) 1 x := by
        simpa using (hasDerivAt_id x).sub_const (m : ℝ)
      have h2 : HasDerivAt (fun y : ℝ => (y - (m : ℝ)) ^ 2) (2 * (x - (m : ℝ))) x := by
        have hp := (hasDerivAt_pow 2 (x - (m : ℝ))).comp x hsub
        have hp' : HasDerivAt ((fun x : ℝ => x ^ 2) ∘ fun y : ℝ => y - (m : ℝ)) (2 * (x - (m : ℝ))) x := by
          convert hp using 1
          ring
        convert hp' using 1
        funext y
        rfl
      have h2' := (h2.const_mul c).div_const 2
      convert h1.add h2' using 1
      ring
    have hlin : IntervalIntegrable (fun x : ℝ => F (m : ℝ) + c * (x - (m : ℝ))) volume
        ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) := by
      apply Continuous.intervalIntegrable
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun x : ℝ => F (m : ℝ) + c * (x - (m : ℝ))) (fun x _ => hG x) hlin]
    have e1 : ((m : ℝ) + 1 / 2) - (m : ℝ) = 1 / 2 := by ring
    have e2 : ((m : ℝ) - 1 / 2) - (m : ℝ) = -(1 / 2) := by ring
    simp only [e1, e2]
    ring
  change F (m : ℝ) ≤ _
  rw [← hintlin]
  exact hint

private lemma integral_log_div_x_k7q2 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ x in a..b, Real.log x / x = Real.log b ^ 2 / 2 - Real.log a ^ 2 / 2 := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y : ℝ => Real.log y ^ 2 / 2) (Real.log x / x) x := by
    intro x hx
    have hxpos : 0 < x := by
      rw [Set.mem_uIcc] at hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    have hlog := Real.hasDerivAt_log hxpos.ne'
    have hsq := hlog.pow 2
    convert hsq.div_const 2 using 1
    field_simp [hxpos.ne']
    norm_num
    ring
  have hint : IntervalIntegrable (fun x : ℝ => Real.log x / x) volume a b := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.div ?_ continuousOn_id ?_
    · refine ContinuousOn.log continuousOn_id ?_
      intro x hx
      rw [Set.mem_uIcc] at hx
      have hxpos : (0 : ℝ) < x := by
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      simpa using hxpos.ne'
    · intro x hx
      rw [Set.mem_uIcc] at hx
      have hxpos : (0 : ℝ) < x := by
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      exact hxpos.ne'
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

lemma Lsum_le_100000_k7q2 : Lsum 100000 ≤ (66200968105026021286 : ℝ) / 10 ^ 18 := by
  have hsplit : Lsum 100000 = ∑ m ∈ Finset.Icc (2 : ℕ) 100000, Real.log m / m := by
    unfold Lsum
    have hI : (Finset.Icc 1 100000 : Finset ℕ) = insert 1 (Finset.Icc 2 100000) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.sum_insert (by simp)]
    simp
  have hIcc : (Finset.Icc (2 : ℕ) 100000 : Finset ℕ) = Finset.Ico (2 : ℕ) 100001 := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hsplitIco : (∑ m ∈ Finset.Ico (2 : ℕ) 100001, Real.log m / m) =
      (∑ m ∈ Finset.Ico (2 : ℕ) 8192, Real.log m / m) +
      (∑ m ∈ Finset.Ico (8192 : ℕ) 100001, Real.log m / m) := by
    rw [← Finset.Ico_union_Ico_eq_Ico (by norm_num : (2:ℕ) ≤ 8192) (by norm_num : (8192:ℕ) ≤ 100001)]
    rw [Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 2 8192 100001)]
  have hlog2 : (2 : ℝ) / 3 ≤ Real.log 2 := by
    have hL2 := log_two_bounds16_k7q2.1
    norm_num at hL2
    linarith
  have hpref : (∑ m ∈ Finset.Ico (2 : ℕ) 8192, Real.log m / m) ≤ (40524913838182970042 : ℝ) / 10 ^ 18 := by
    calc ∑ m ∈ Finset.Ico (2 : ℕ) 8192, Real.log m / m
        ≤ ∑ m ∈ Finset.Ico (2 : ℕ) 8192,
            (((⌈((Nat.log 2 m : ℚ) * (6931471805599454 / 10 ^ 16) +
              (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) *
                ((((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) /
                  ((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m)) ^ (2 * k + 1))) +
              3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) * 10 ^ 18 / (m : ℚ)⌉ : ℤ)) : ℝ) / 10 ^ 18 := by
          apply Finset.sum_le_sum
          intro m hm
          have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
          exact log_div_le_ceil_k7q2 m hm2 _ (log_le_hi_k7q2 m 12 (by omega))
      _ = (((∑ m ∈ Finset.Ico (2 : ℕ) 8192,
            ⌈((Nat.log 2 m : ℚ) * (6931471805599454 / 10 ^ 16) +
              (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) *
                ((((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) /
                  ((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m)) ^ (2 * k + 1))) +
              3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) * 10 ^ 18 / (m : ℚ)⌉ : ℤ) : ℤ) : ℝ) / 10 ^ 18 := by
          push_cast
          try rw [Finset.sum_div]
      _ = (40524913838182970042 : ℝ) / 10 ^ 18 := by
          rw [Lsum_up_to_8192_k7q2]
          norm_num
  have htail : (∑ m ∈ Finset.Ico (8192 : ℕ) 100001, Real.log m / m) ≤
      (1151293046496 / 10 ^ 11 : ℝ) ^ 2 / 2 - (901085231026 / 10 ^ 11 : ℝ) ^ 2 / 2 := by
    have hmid : (∑ m ∈ Finset.Ico (8192 : ℕ) 100001, Real.log m / m) ≤
        ∑ m ∈ Finset.Ico (8192 : ℕ) 100001,
          ∫ x in ((m : ℝ) - 1 / 2)..((m : ℝ) + 1 / 2), Real.log x / x := by
      apply Finset.sum_le_sum
      intro m hm
      exact midpoint_bound_k7q2 hlog2 m (Finset.mem_Ico.mp hm).1
    have hint : ∀ k ∈ Set.Ico (8192 : ℕ) 100001,
        IntervalIntegrable (fun x : ℝ => Real.log x / x) volume ((k : ℝ) - 1 / 2) (((k + 1 : ℕ) : ℝ) - 1 / 2) := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := Set.mem_Ico.mp hk
      have hk8192 : (8192 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hk100001 : (k : ℝ) < 100001 := by exact_mod_cast hk2
      apply ContinuousOn.intervalIntegrable
      refine ContinuousOn.div ?_ continuousOn_id ?_
      · refine ContinuousOn.log continuousOn_id ?_
        intro x hx
        rw [Set.mem_uIcc] at hx
        have hxpos : (0 : ℝ) < x := by
          rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · linarith
          · push_cast at h1; linarith
        simpa using hxpos.ne'
      · intro x hx
        rw [Set.mem_uIcc] at hx
        have hxpos : (0 : ℝ) < x := by
          rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · linarith
          · push_cast at h1; linarith
        exact hxpos.ne'
    have htele : (∑ m ∈ Finset.Ico (8192 : ℕ) 100001,
        ∫ x in ((m : ℝ) - 1 / 2)..((m : ℝ) + 1 / 2), Real.log x / x) =
        ∫ x in ((8192 : ℝ) - 1 / 2)..((100001 : ℝ) - 1 / 2), Real.log x / x := by
      have hsummand : ∀ m : ℕ, (∫ x in ((m : ℝ) - 1 / 2)..((m : ℝ) + 1 / 2), Real.log x / x) =
          ∫ x in ((m : ℝ) - 1 / 2)..(((m + 1 : ℕ) : ℝ) - 1 / 2), Real.log x / x := by
        intro m
        congr 1
        push_cast
        ring
      rw [Finset.sum_congr rfl (fun m _ => hsummand m)]
      have htele0 := intervalIntegral.sum_integral_adjacent_intervals_Ico
        (a := fun k : ℕ => (k : ℝ) - 1 / 2)
        (f := fun x : ℝ => Real.log x / x) (μ := volume) (m := 8192) (n := 100001)
        (by norm_num) hint
      simpa using htele0
    have hintval : ∫ x in ((8192 : ℝ) - 1 / 2)..((100001 : ℝ) - 1 / 2), Real.log x / x =
        (Real.log ((200001 : ℝ) / 2)) ^ 2 / 2 - (Real.log ((16383 : ℝ) / 2)) ^ 2 / 2 := by
      rw [integral_log_div_x_k7q2 ((8192:ℝ) - 1/2) ((100001:ℝ) - 1/2) (by norm_num) (by norm_num)]
      have ea : ((8192 : ℝ) - 1/2) = (16383:ℝ)/2 := by norm_num
      have eb : ((100001 : ℝ) - 1/2) = (200001:ℝ)/2 := by norm_num
      rw [ea, eb]
    have hLb : Real.log ((200001 : ℝ) / 2) ≤ (1151293046496 : ℝ) / 10 ^ 11 := by
      have hlogeq : Real.log ((200001 : ℝ) / 2) = Real.log (200001 : ℝ) - Real.log 2 := by
        rw [show ((200001 : ℝ)/2) = (200001:ℝ) / (2:ℝ) by norm_num, Real.log_div (by norm_num) (by norm_num)]
      rw [hlogeq]
      have hb := log_le_hi_k7q2 200001 14 (by norm_num)
      let q : ℚ := (Nat.log 2 200001 : ℚ) * (6931471805599454 / 10 ^ 16) +
        (∑ k ∈ Finset.range 14, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) *
          ((((200001 : ℚ) - (2 : ℚ) ^ Nat.log 2 200001) /
            ((200001 : ℚ) + (2 : ℚ) ^ Nat.log 2 200001)) ^ (2 * k + 1))) +
        3 * (1 / 3 : ℚ) ^ (2 * 14 + 1)
      have hbR : Real.log 200001 ≤ (q : ℝ) := by simpa [q] using hb
      have hqQ : q ≤ ((1151293046496 : ℚ) / 10 ^ 11) + (6931471805599453 / 10 ^ 16) := by
        dsimp [q]
        norm_num [Finset.sum_range_succ]
      have hqR : (q : ℝ) ≤ (1151293046496 : ℝ) / 10 ^ 11 + (6931471805599453 : ℝ) / 10 ^ 16 := by
        have hcast : (q : ℝ) ≤ ((((1151293046496 : ℚ) / 10 ^ 11) + (6931471805599453 / 10 ^ 16) : ℚ) : ℝ) := by
          exact_mod_cast hqQ
        have heq : ((((1151293046496 : ℚ) / 10 ^ 11) + (6931471805599453 / 10 ^ 16) : ℚ) : ℝ) =
            (1151293046496 : ℝ) / 10 ^ 11 + (6931471805599453 : ℝ) / 10 ^ 16 := by
          push_cast; ring
        linarith
      have hL2 := log_two_bounds16_k7q2.1
      norm_num at hL2
      linarith
    have hLa : (901085231026 : ℝ) / 10 ^ 11 ≤ Real.log ((16383 : ℝ) / 2) := by
      have hlogeq : Real.log ((16383 : ℝ) / 2) = Real.log (16383 : ℝ) - Real.log 2 := by
        rw [show ((16383 : ℝ)/2) = (16383:ℝ) / (2:ℝ) by norm_num, Real.log_div (by norm_num) (by norm_num)]
      rw [hlogeq]
      have hlo := log_lo_le_k7q2 16383 14 (by norm_num)
      let q : ℚ := (Nat.log 2 16383 : ℚ) * (6931471805599453 / 10 ^ 16) +
        (∑ k ∈ Finset.range 14, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) *
          ((((16383 : ℚ) - (2 : ℚ) ^ Nat.log 2 16383) /
            ((16383 : ℚ) + (2 : ℚ) ^ Nat.log 2 16383)) ^ (2 * k + 1)))
      have hloR : (q : ℝ) ≤ Real.log 16383 := by simpa [q] using hlo
      have hqQ : ((901085231026 : ℚ) / 10 ^ 11) + (6931471805599454 / 10 ^ 16) ≤ q := by
        dsimp [q]
        norm_num [Finset.sum_range_succ]
      have hqR : (901085231026 : ℝ) / 10 ^ 11 + (6931471805599454 : ℝ) / 10 ^ 16 ≤ (q : ℝ) := by
        have hcast : ((((901085231026 : ℚ) / 10 ^ 11) + (6931471805599454 / 10 ^ 16) : ℚ) : ℝ) ≤ (q : ℝ) := by
          exact_mod_cast hqQ
        have heq : ((((901085231026 : ℚ) / 10 ^ 11) + (6931471805599454 / 10 ^ 16) : ℚ) : ℝ) =
            (901085231026 : ℝ) / 10 ^ 11 + (6931471805599454 : ℝ) / 10 ^ 16 := by
          push_cast; ring
        linarith
      have hL2 := log_two_bounds16_k7q2.2
      norm_num at hL2
      linarith
    have hLbpos : (0 : ℝ) ≤ Real.log ((200001:ℝ)/2) := by
      apply Real.log_nonneg
      norm_num
    have hLapos : (0 : ℝ) ≤ Real.log ((16383:ℝ)/2) := by
      have hA0 : (0:ℝ) < (901085231026 : ℝ)/10^11 := by norm_num
      linarith
    have hs1 : (Real.log ((200001:ℝ)/2))^2 ≤ ((1151293046496 : ℝ)/10^11)^2 :=
      pow_le_pow_left₀ hLbpos hLb 2
    have hs2 : ((901085231026 : ℝ)/10^11)^2 ≤ (Real.log ((16383:ℝ)/2))^2 :=
      pow_le_pow_left₀ (by norm_num) hLa 2
    calc (∑ m ∈ Finset.Ico (8192 : ℕ) 100001, Real.log m / m)
        ≤ ∑ m ∈ Finset.Ico (8192 : ℕ) 100001,
          ∫ x in ((m : ℝ) - 1 / 2)..((m : ℝ) + 1 / 2), Real.log x / x := hmid
      _ = ∫ x in ((8192 : ℝ) - 1 / 2)..((100001 : ℝ) - 1 / 2), Real.log x / x := htele
      _ = (Real.log ((200001 : ℝ) / 2)) ^ 2 / 2 - (Real.log ((16383 : ℝ) / 2)) ^ 2 / 2 := hintval
      _ ≤ (1151293046496 / 10 ^ 11 : ℝ) ^ 2 / 2 - (901085231026 / 10 ^ 11 : ℝ) ^ 2 / 2 := by
          linarith
  have hnum : (40524913838182970042 : ℝ) / 10 ^ 18 +
      ((1151293046496 / 10 ^ 11 : ℝ) ^ 2 / 2 - (901085231026 / 10 ^ 11 : ℝ) ^ 2 / 2)
      ≤ (66200968105026021286 : ℝ) / 10 ^ 18 := by norm_num
  rw [hsplit, hIcc, hsplitIco]
  linarith

lemma g1_le_k7q2 :
    stieltjes1 ≤
      (((66200968105026021286 : ℝ) / 10 ^ 18) - ((11512925464970 : ℝ) / 10 ^ 12) ^ 2 / 2
        - ((11512925464970 : ℝ) / 10 ^ 12) / (2 * 100000)
        + (((11512925464971 : ℝ) / 10 ^ 12) + 4) / (8 * (100000 : ℝ) ^ 2)) := by
  have hbase := stieltjes1_le_cseq_add_k7q2
  have hL := Lsum_le_100000_k7q2
  let qlo : ℚ := (Nat.log 2 100000 : ℚ) * (6931471805599453 / 10 ^ 16) +
      (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) *
        ((((100000 : ℚ) - (2 : ℚ) ^ Nat.log 2 100000) /
          ((100000 : ℚ) + (2 : ℚ) ^ Nat.log 2 100000)) ^ (2 * k + 1)))
  have hlo : ((11512925464970 : ℝ) / 10 ^ 12) ≤ Real.log 100000 := by
    have h1 : (qlo : ℝ) ≤ Real.log 100000 := by
      dsimp [qlo]
      simpa using log_lo_le_k7q2 100000 12 (by norm_num)
    have h2 : ((11512925464970 : ℚ) / 10 ^ 12) ≤ qlo := by
      dsimp [qlo]
      norm_num [Finset.sum_range_succ]
    have h2R : ((((11512925464970 : ℚ) / 10 ^ 12 : ℚ)) : ℝ) ≤ (qlo : ℝ) := by exact_mod_cast h2
    have h2R' : ((11512925464970 : ℝ) / 10 ^ 12) ≤ (qlo : ℝ) := by simpa using h2R
    exact h2R'.trans h1
  let qhi : ℚ := (Nat.log 2 100000 : ℚ) * (6931471805599454 / 10 ^ 16) +
      (∑ k ∈ Finset.range 14, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) *
        ((((100000 : ℚ) - (2 : ℚ) ^ Nat.log 2 100000) /
          ((100000 : ℚ) + (2 : ℚ) ^ Nat.log 2 100000)) ^ (2 * k + 1))) +
      3 * (1 / 3 : ℚ) ^ (2 * 14 + 1)
  have hhi : Real.log 100000 ≤ ((11512925464971 : ℝ) / 10 ^ 12) := by
    have h1 : Real.log 100000 ≤ (qhi : ℝ) := by
      dsimp [qhi]
      simpa using log_le_hi_k7q2 100000 14 (by norm_num)
    have h2 : qhi ≤ ((11512925464971 : ℚ) / 10 ^ 12) := by
      dsimp [qhi]
      norm_num [Finset.sum_range_succ]
    have h2R : (qhi : ℝ) ≤ ((((11512925464971 : ℚ) / 10 ^ 12 : ℚ)) : ℝ) := by exact_mod_cast h2
    have h2R' : (qhi : ℝ) ≤ ((11512925464971 : ℝ) / 10 ^ 12) := by simpa using h2R
    exact h1.trans h2R' 
  have hlo0 : (0 : ℝ) ≤ (11512925464970 : ℝ) / 10 ^ 12 := by norm_num
  have hcseq : cseq 100000 ≤
      (66200968105026021286 : ℝ) / 10 ^ 18 - ((11512925464970 : ℝ) / 10 ^ 12) ^ 2 / 2
        - ((11512925464970 : ℝ) / 10 ^ 12) / (2 * 100000) := by
    unfold cseq
    have hs : Real.log 100000 ^ 2 / 2 ≥ ((11512925464970 : ℝ) / 10 ^ 12) ^ 2 / 2 := by
      have := pow_le_pow_left₀ hlo0 hlo 2
      linarith
    have hs2 : Real.log 100000 / (2 * (100000 : ℝ)) ≥ ((11512925464970 : ℝ) / 10 ^ 12) / (2 * 100000) := by
      apply div_le_div_of_nonneg_right hlo (by norm_num)
    linarith
  have ht : (Real.log 100000 + 4) / (8 * (100000 : ℝ) ^ 2) ≤
      (((11512925464971 : ℝ) / 10 ^ 12) + 4) / (8 * (100000 : ℝ) ^ 2) := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith
  linarith
lemma euler_step_k7q2 (b : ℕ → ℝ) (L : ℝ) (hb : HasSum (fun n => (-1 : ℝ) ^ n * b n) L) : HasSum (fun n => (-1 : ℝ) ^ n * (b n - b (n + 1))) (2 * L - b 0) := by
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
lemma pascal_diff_k7q2 (b : ℕ → ℝ) (K n : ℕ) : (∑ j ∈ Finset.range (K + 2), (-1 : ℝ) ^ j * ((K + 1).choose j : ℝ) * b (n + j)) = (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * b (n + j)) - (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * b (n + 1 + j)) := by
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
lemma summable_D_k7q2 (b : ℕ → ℝ) (hb : Summable b) : ∀ k : ℕ, Summable (fun n => ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * b (n + j)) := by
  intro k
  induction k with
  | zero =>
    simpa using hb
  | succ k ih =>
    have hshift : Summable (fun n => ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * b (n + 1 + j)) := by have h := (summable_nat_add_iff (f := fun n => ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * b (n + j)) 1).mpr ih; exact h.congr (fun n => by simp [add_assoc])
    exact (ih.sub hshift).congr (fun n => (pascal_diff_k7q2 b k n).symm)
lemma euler_identity_k7q2 (b : ℕ → ℝ) (hb : Summable b) : ∀ K : ℕ, (∑' n : ℕ, (-1 : ℝ) ^ n * b n) = (∑ k ∈ Finset.range K, (1 / (2 : ℝ) ^ (k + 1)) * (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * b (0 + j))) + (1 / (2 : ℝ) ^ K) * (∑' n : ℕ, (-1 : ℝ) ^ n * ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * b (n + j)) := by
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    set D : ℕ → ℕ → ℝ := fun k n => ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * b (n + j) with hD
    have hsumD : Summable (D K) := summable_D_k7q2 b hb K
    have hT : HasSum (fun n => (-1 : ℝ) ^ n * D K n) (∑' n, (-1 : ℝ) ^ n * D K n) :=
      hsumD.alternating.hasSum
    have hstep := euler_step_k7q2 (D K) (∑' n, (-1 : ℝ) ^ n * D K n) hT
    have hrec : ∀ n, D K n - D K (n + 1) = D (K + 1) n := by intro n; exact (pascal_diff_k7q2 b K n).symm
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
lemma alt_bound_k7q2 (c : ℕ → ℝ) (hanti : Antitone c) (hsum : Summable c) : |∑' n : ℕ, (-1 : ℝ) ^ n * c n| ≤ c 0 := by have h := alternating_series_error_bound c hanti hsum 0; simpa using h
lemma summable_b_lin_k7q2 : Summable (fun n : ℕ => Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2) := by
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
lemma iteratedDeriv_log_div_sq_k7q2 (j : ℕ) {x : ℝ} (hx : 0 < x) : iteratedDeriv j (fun y : ℝ => Real.log y / y ^ 2) x = (-1 : ℝ) ^ j * ((j + 1).factorial : ℝ) * (Real.log x - ((harmonic (j + 1) : ℚ) : ℝ) + 1) / x ^ (j + 2) := by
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
lemma differentiableAt_iteratedDeriv_log_div_sq_k7q2 (j : ℕ) {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ (iteratedDeriv j (fun y : ℝ => Real.log y / y ^ 2)) x := by
  have heq : iteratedDeriv j (fun y : ℝ => Real.log y / y ^ 2) =ᶠ[nhds x] fun y : ℝ => (-1 : ℝ) ^ j * ((j + 1).factorial : ℝ) * (Real.log y - ((harmonic (j + 1) : ℚ) : ℝ) + 1) / y ^ (j + 2) := by filter_upwards [eventually_gt_nhds hx] with y hy; exact iteratedDeriv_log_div_sq_k7q2 j hy
  have hlog : DifferentiableAt ℝ Real.log x := (Real.hasDerivAt_log hx.ne').differentiableAt
  have hnum : DifferentiableAt ℝ (fun y : ℝ => (-1 : ℝ) ^ j * ((j + 1).factorial : ℝ) * (Real.log y - ((harmonic (j + 1) : ℚ) : ℝ) + 1)) x := by exact (((hlog.sub_const _).add_const 1).const_mul _)
  have hden : DifferentiableAt ℝ (fun y : ℝ => y ^ (j + 2)) x :=
    (hasDerivAt_pow (j + 2) x).differentiableAt
  have hg : DifferentiableAt ℝ (fun y : ℝ => (-1 : ℝ) ^ j * ((j + 1).factorial : ℝ) * (Real.log y - ((harmonic (j + 1) : ℚ) : ℝ) + 1) / y ^ (j + 2)) x :=
    hnum.div hden (pow_ne_zero _ hx.ne')
  exact hg.congr_of_eventuallyEq heq
lemma fd_pascal_k7q2 (h : ℝ → ℝ) (K : ℕ) (x : ℝ) : (∑ j ∈ Finset.range (K + 2), (-1 : ℝ) ^ j * ((K + 1).choose j : ℝ) * h (x + j)) = (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * h (x + j)) - (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * h (x + 1 + j)) := by have := pascal_diff_k7q2 (fun n : ℕ => h (x + n)) K 0; simpa [Nat.cast_zero, zero_add, add_assoc] using this
lemma hasDerivAt_fd_k7q2 (h : ℝ → ℝ) (K : ℕ) (x : ℝ) (hh : ∀ j ≤ K, DifferentiableAt ℝ h (x + j)) : HasDerivAt (fun y : ℝ => ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * h (y + j)) (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * deriv h (x + j)) x := by
  refine HasDerivAt.fun_sum (u := Finset.range (K + 1))
    (A := fun j y => (-1 : ℝ) ^ j * (K.choose j : ℝ) * h (y + j))
    (A' := fun j => (-1 : ℝ) ^ j * (K.choose j : ℝ) * deriv h (x + j)) ?_
  intro j hj
  have hjle : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hcomp0 := (hh j hjle).hasDerivAt.comp x (hasDerivAt_id x |>.add_const (j : ℝ))
  have hcomp : HasDerivAt (fun y : ℝ => h (y + j)) (deriv h (x + j)) x :=
    hcomp0.congr_deriv (by ring)
  exact hcomp.const_mul ((-1 : ℝ) ^ j * (K.choose j : ℝ))
lemma iteratedDeriv_neg_deriv_k7q2 (h : ℝ → ℝ) (j : ℕ) (x : ℝ) : iteratedDeriv j (fun y : ℝ => - deriv h y) x = - iteratedDeriv (j + 1) h x := by
  rw [show (fun y : ℝ => - deriv h y) = - (deriv h : ℝ → ℝ) from rfl, iteratedDeriv_neg,
    iteratedDeriv_succ']
lemma iteratedDeriv_neg_deriv_fun_k7q2 (h : ℝ → ℝ) (j : ℕ) : iteratedDeriv j (fun y : ℝ => - deriv h y) = fun y => - iteratedDeriv (j + 1) h y := by funext y; exact iteratedDeriv_neg_deriv_k7q2 h j y
lemma fd_sign_antitone_k7q2 : ∀ (K N : ℕ), K + 1 ≤ N → ∀ (h : ℝ → ℝ) (X : ℝ), (∀ j ≤ N, ∀ x > X, 0 ≤ (-1 : ℝ) ^ j * iteratedDeriv j h x) → (∀ j ≤ N, ∀ x > X, DifferentiableAt ℝ (iteratedDeriv j h) x) → (∀ x > X, 0 ≤ ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * h (x + j)) ∧ AntitoneOn (fun x => ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * h (x + j)) (Set.Ioi X) := by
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
      rw [fd_pascal_k7q2 h K x]
      have hge := hanti hx (show x + 1 ∈ Set.Ioi X by simp; linarith) (by linarith)
      dsimp only at hge
      linarith
    · have hder_neg : ∀ j ≤ N - 1, ∀ x > X, 0 ≤ (-1 : ℝ) ^ j * iteratedDeriv j (fun y : ℝ => - deriv h y) x := by
        intro j hj x hx
        have hstep := hder (j + 1) (by omega) x hx
        rw [iteratedDeriv_neg_deriv_k7q2 h j x]
        have hs : (-1 : ℝ) ^ j * (- iteratedDeriv (j + 1) h x) = (-1 : ℝ) ^ (j + 1) * iteratedDeriv (j + 1) h x := by rw [pow_succ]; ring
        rw [hs]
        exact hstep
      have hdiff_neg : ∀ j ≤ N - 1, ∀ x > X, DifferentiableAt ℝ (iteratedDeriv j (fun y : ℝ => - deriv h y)) x := by intro j hj x hx; rw [iteratedDeriv_neg_deriv_fun_k7q2 h j]; exact (hdiff (j + 1) (by omega) x hx).neg
      have hKN : K + 1 ≤ N - 1 := by omega
      obtain ⟨hpos2, hanti2⟩ := ih (N - 1) hKN (fun y : ℝ => - deriv h y) X hder_neg hdiff_neg
      have hmono : ∀ x > X, ∀ y > X, x ≤ y → (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * deriv h (x + j)) ≤ (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * deriv h (y + j)) := by
        intro x hx y hy hxy
        have h1 := hanti2 hx hy hxy
        have e : (fun z : ℝ => ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * (fun w : ℝ => - deriv h w) (z + j)) = fun z : ℝ => - (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * deriv h (z + j)) := by funext z; rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro j _; ring
        rw [e] at h1
        linarith
      have hd1 : ∀ x > X, DifferentiableAt ℝ h x := by intro x hx; simpa [iteratedDeriv_zero] using hdiff 0 (by omega) x hx
      have hfd_diff : ∀ x > X, DifferentiableAt ℝ (fun y : ℝ => ∑ j ∈ Finset.range (K + 2), (-1 : ℝ) ^ j * ((K + 1).choose j : ℝ) * h (y + j)) x := by intro x hx; have hx' : X < x := hx; exact (hasDerivAt_fd_k7q2 h (K + 1) x (fun j hj => hd1 (x + j) (by have h0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; linarith))).differentiableAt
      refine antitoneOn_of_deriv_nonpos (convex_Ioi X) ?_ ?_ ?_
      · exact fun x hx => (hfd_diff x hx).continuousAt.continuousWithinAt
      · rw [interior_Ioi]
        exact fun x hx => (hfd_diff x hx).differentiableWithinAt
      · rw [interior_Ioi]
        intro x hx
        have hx' : X < x := hx
        have hfd : HasDerivAt (fun y : ℝ => ∑ j ∈ Finset.range (K + 2), (-1 : ℝ) ^ j * ((K + 1).choose j : ℝ) * h (y + j)) (∑ j ∈ Finset.range (K + 2), (-1 : ℝ) ^ j * ((K + 1).choose j : ℝ) * deriv h (x + j)) x :=
          hasDerivAt_fd_k7q2 h (K + 1) x (fun j hj => hd1 (x + j) (by have h0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; linarith))
        rw [hfd.deriv, fd_pascal_k7q2 (deriv h) K x]
        have hle := hmono x hx (x + 1) (by simp; linarith) (by linarith)
        linarith
lemma hasDerivAt_log_div_sq_k7q2 (x : ℝ) (hx : 0 < x) : HasDerivAt (fun y : ℝ => Real.log y / y ^ 2) ((1 - 2 * Real.log x) / x ^ 3) x := by
  have hlog := Real.hasDerivAt_log hx.ne'
  have hpow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have hdiv := hlog.div hpow (pow_ne_zero 2 hx.ne')
  convert hdiv using 1
  field_simp
lemma norm_feta_k7q2 (n : ℕ) : ‖((-1 : ℂ) ^ (n + 1))‖ = 1 := by rw [norm_pow]; norm_num
lemma LSeriesSummable_eta_k7q2 (s : ℂ) (hs : 1 < s.re) : LSeriesSummable (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s := by refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) ?_ hs; intro n hn; rw [norm_feta_k7q2 n]
lemma eta_abscissa_lt_two_k7q2 : LSeries.abscissaOfAbsConv (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) < (2 : ℂ).re := by
  have habs : LSeries.abscissaOfAbsConv (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) ≤ (1 : EReal) := by apply LSeries.abscissaOfAbsConv_le_of_le_const; refine ⟨1, ?_⟩; intro n hn; rw [norm_feta_k7q2 n]
  rw [show (2 : ℂ).re = 2 by norm_num]
  exact lt_of_le_of_lt habs (EReal.coe_lt_coe_iff.mpr (by norm_num : (1 : ℝ) < 2))
lemma term_eta_even_k7q2 (s : ℂ) (k : ℕ) : LSeries.term (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s (2 * k) = - LSeries.term (1 : ℕ → ℂ) s (2 * k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [LSeries.term_zero]
  · have hn : 2 * k ≠ 0 := by omega
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
    simp only [Pi.one_apply]
    have hpow : (-1 : ℂ) ^ (2 * k + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    rw [hpow]
    ring
lemma term_eta_odd_k7q2 (s : ℂ) (k : ℕ) : LSeries.term (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s (2 * k + 1) = LSeries.term (1 : ℕ → ℂ) s (2 * k + 1) := by
  have hn : 2 * k + 1 ≠ 0 := by omega
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
  simp only [Pi.one_apply]
  have hpow : (-1 : ℂ) ^ (2 * k + 1 + 1) = 1 := by
    have h2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [h2, pow_mul]
    norm_num
  rw [hpow]
lemma term_one_even_k7q2 (s : ℂ) (hs : s ≠ 0) (k : ℕ) : LSeries.term (1 : ℕ → ℂ) s (2 * k) = (2 : ℂ) ^ (-s) * LSeries.term (1 : ℕ → ℂ) s k := by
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
lemma eta_relation_k7q2 (s : ℂ) (hs : 1 < s.re) : LSeries (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have hone : LSeriesSummable (1 : ℕ → ℂ) s := LSeriesSummable_one_iff.mpr hs
  have heta : LSeriesSummable (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s :=
    LSeriesSummable_eta_k7q2 s hs
  set T : ℕ → ℂ := LSeries.term (1 : ℕ → ℂ) s with hT
  have hTe : Summable (fun k : ℕ => T (2 * k)) :=
    hone.comp_injective (by intro a b h; omega)
  have hTo : Summable (fun k : ℕ => T (2 * k + 1)) :=
    hone.comp_injective (by intro a b h; change 2 * a + 1 = 2 * b + 1 at h; omega)
  have hTsplit := tsum_even_add_odd hTe hTo
  have hE : (∑' k : ℕ, T (2 * k)) = (2 : ℂ) ^ (-s) * LSeries (1 : ℕ → ℂ) s := by rw [LSeries, ← tsum_mul_left]; apply tsum_congr; intro k; exact term_one_even_k7q2 s hs0 k
  have hOeq : (∑' k : ℕ, T (2 * k + 1)) = LSeries (1 : ℕ → ℂ) s - (∑' k : ℕ, T (2 * k)) := by have hL1 : LSeries (1 : ℕ → ℂ) s = ∑' k : ℕ, T k := rfl; rw [hL1, ← hTsplit]; ring
  have hEvenEta : (∑' k : ℕ, LSeries.term (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s (2 * k)) = - (∑' k : ℕ, T (2 * k)) := by rw [← tsum_neg]; apply tsum_congr; intro k; exact term_eta_even_k7q2 s k
  have hOddEta : (∑' k : ℕ, LSeries.term (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s (2 * k + 1)) = ∑' k : ℕ, T (2 * k + 1) := by apply tsum_congr; intro k; exact term_eta_odd_k7q2 s k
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
lemma eta_hasDerivAt_k7q2 : HasDerivAt (LSeries (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) (- LSeries (LSeries.logMul (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) 2) 2 :=
  LSeries_hasDerivAt eta_abscissa_lt_two_k7q2
lemma zeta_hasDerivAt_k7q2 : HasDerivAt riemannZeta (- LSeries (LSeries.logMul (1 : ℕ → ℂ)) 2) 2 := by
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
lemma eta_deriv_eq_k7q2 : - LSeries (LSeries.logMul (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) 2 = (1 / 2 : ℂ) * Complex.log 2 * riemannZeta 2 + (1 / 2 : ℂ) * deriv riemannZeta 2 := by
  have hη := eta_hasDerivAt_k7q2
  have hζ := zeta_hasDerivAt_k7q2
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
    exact eta_relation_k7q2 s hs
  rw [hη.deriv, hprod_deriv, hprod.deriv] at heq_deriv
  have hhalf : (1 - (2 : ℂ) ^ (1 - (2 : ℂ))) = (1 / 2 : ℂ) := by rw [hc2]; norm_num
  rw [hhalf] at heq_deriv
  rw [hζ.deriv]
  exact heq_deriv
lemma S_complex_eq_k7q2 : - deriv riemannZeta 2 / riemannZeta 2 = ((Real.log 2 : ℝ) : ℂ) + ((12 / Real.pi ^ 2 : ℝ) : ℂ) * LSeries (LSeries.logMul (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) 2 := by
  have h := eta_deriv_eq_k7q2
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
lemma eta_logmul_realsum_k7q2 : LSeries (LSeries.logMul (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) 2 = ((∑' n : ℕ, ((-1 : ℝ) ^ n * (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2) : ℝ)) : ℂ) := by
  have hl : LSeries.abscissaOfAbsConv (LSeries.logMul (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) < (2 : ℂ).re := by simpa [LSeries.abscissaOfAbsConv_logMul] using eta_abscissa_lt_two_k7q2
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
lemma summable_vonMangoldt_div_sq_k7q2 : Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) := by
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
lemma vonMangoldt_tsum_eq_prime_sum_k7q2 : (∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) = ∑' p : ℕ, (if p.Prime then Real.log p / ((p : ℝ) ^ 2 - 1) else 0) := by
  have hsumm := summable_vonMangoldt_div_sq_k7q2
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
lemma prime_sum_eq_neg_deriv_re_k7q2 : (∑' p : ℕ, (if p.Prime then Real.log p / ((p : ℝ) ^ 2 - 1) else 0)) = (- deriv riemannZeta 2 / riemannZeta 2).re := by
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
  exact (vonMangoldt_tsum_eq_prime_sum_k7q2).symm
-- ===== Section 4: prime-list certificate to 499, Euler transform for Ab, prime sums =====
lemma harmonic_mono_k7q2 {a b : ℕ} (h : a ≤ b) : harmonic a ≤ harmonic b := by
  unfold harmonic
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h)
  intro i _ _
  positivity
lemma prime_dvd_list_prod_le_k7q2 {q B : ℕ} (hq : q.Prime) : ∀ (l : List ℕ),
    (∀ a ∈ l, 0 < a ∧ a ≤ B) → q ∣ l.prod → q ≤ B := by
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
lemma D499_nodup_k7q2 : ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499] : List ℕ).Nodup := by decide +kernel
lemma D499_primes_k7q2 : ∀ p ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499] : List ℕ), Nat.Prime p := by
  intro p hp
  have hmem : p ∈ (List.range 500).filter (fun m => decide (Nat.Prime m)) := by
    rw [D499_eq_k7q2]; exact hp
  simpa using (List.mem_filter.mp hmem).2
lemma D499_le_k7q2 : ∀ p ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499] : List ℕ), p ≤ 499 := by
  intro p hp
  have hmem : p ∈ (List.range 500).filter (fun m => decide (Nat.Prime m)) := by
    rw [D499_eq_k7q2]; exact hp
  have := List.mem_range.mp (List.mem_filter.mp hmem).1
  omega
lemma D499_pos_k7q2 : ∀ p ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499] : List ℕ), 0 < p := by
  intro p hp; exact (D499_primes_k7q2 p hp).pos
lemma mem_D499_of_prime_k7q2 (n : ℕ) (hn : n ≤ 499) (hp : Nat.Prime n) :
    n ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499] : List ℕ) := by
  have hmem : n ∈ (List.range 500).filter (fun m => decide (Nat.Prime m)) := by
    rw [List.mem_filter]; exact ⟨List.mem_range.mpr (by omega), by simpa using hp⟩
  rwa [D499_eq_k7q2] at hmem
lemma M499_eq_k7q2 : (124846525121166472890127769845656706959834701767553316679575342375728606681436245953703527478773456698735316531921607496638484885416740029028542605893861455745313937474271661656548230159065196413238268640890 : ℕ) = ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499] : List ℕ).prod := by decide +kernel
lemma prime_iff_gcd_large_499_k7q2 (n : ℕ) (hn1 : 499 < n) (hn2 : n ≤ 250000) :
    Nat.Prime n ↔ Nat.gcd n (124846525121166472890127769845656706959834701767553316679575342375728606681436245953703527478773456698735316531921607496638484885416740029028542605893861455745313937474271661656548230159065196413238268640890 : ℕ) = 1 := by
  constructor
  · intro hp
    by_contra hg
    have hpos : 0 < Nat.gcd n (124846525121166472890127769845656706959834701767553316679575342375728606681436245953703527478773456698735316531921607496638484885416740029028542605893861455745313937474271661656548230159065196413238268640890 : ℕ) := Nat.gcd_pos_of_pos_right n (by norm_num)
    have hg1 : Nat.gcd n (124846525121166472890127769845656706959834701767553316679575342375728606681436245953703527478773456698735316531921607496638484885416740029028542605893861455745313937474271661656548230159065196413238268640890 : ℕ) ≠ 1 := hg
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hg1
    have hqn : q ∣ n := hqd.trans (Nat.gcd_dvd_left _ _)
    have hqM : q ∣ (124846525121166472890127769845656706959834701767553316679575342375728606681436245953703527478773456698735316531921607496638484885416740029028542605893861455745313937474271661656548230159065196413238268640890 : ℕ) := hqd.trans (Nat.gcd_dvd_right _ _)
    have hq499 : q ≤ 499 := by
      rw [M499_eq_k7q2] at hqM
      exact prime_dvd_list_prod_le_k7q2 (B := 499) hq _ (fun a ha => ⟨D499_pos_k7q2 a ha, D499_le_k7q2 a ha⟩) hqM
    have hqeq : q = n := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqn
    omega
  · intro hg
    by_contra hnp
    have hpos : 0 < n := by omega
    have hmin : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
    have hdv : n.minFac ∣ n := Nat.minFac_dvd n
    have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self hpos hnp
    have hle500 : n.minFac ≤ 500 := by
      have hs1 : n.minFac ≤ Nat.sqrt n := Nat.le_sqrt'.2 hsq
      have hs2 : Nat.sqrt n ≤ 500 := by
        have h := Nat.sqrt_le_sqrt hn2
        have h2 : Nat.sqrt 250000 = 500 := by norm_num
        omega
      omega
    have hle499 : n.minFac ≤ 499 := by
      by_contra h
      have h2 : n.minFac = 500 := by omega
      rw [h2] at hmin
      norm_num at hmin
    have hminD : n.minFac ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499] : List ℕ) := mem_D499_of_prime_k7q2 n.minFac hle499 hmin
    have hmindvd : n.minFac ∣ (124846525121166472890127769845656706959834701767553316679575342375728606681436245953703527478773456698735316531921607496638484885416740029028542605893861455745313937474271661656548230159065196413238268640890 : ℕ) := by
      rw [M499_eq_k7q2]; exact List.dvd_prod hminD
    have hgd : n.minFac ∣ Nat.gcd n (124846525121166472890127769845656706959834701767553316679575342375728606681436245953703527478773456698735316531921607496638484885416740029028542605893861455745313937474271661656548230159065196413238268640890 : ℕ) := Nat.dvd_gcd hdv hmindvd
    rw [hg] at hgd
    have hle1 := Nat.le_of_dvd (by norm_num) hgd
    have h2 := hmin.two_le
    omega
lemma bridge_prime_sum_k7q2 (a len : ℕ) (ha : 500 ≤ a) (hb : a + len ≤ 250001) (F : ℕ → ℝ) :
    (∑ n ∈ (Finset.Ico a (a + len)).filter Nat.Prime, F n) =
      (((List.range len).filter (fun i => decide (Nat.gcd (a + i) (124846525121166472890127769845656706959834701767553316679575342375728606681436245953703527478773456698735316531921607496638484885416740029028542605893861455745313937474271661656548230159065196413238268640890 : ℕ) = 1))).map
        (fun i => F (a + i))).sum := by
  have hnod : ((List.range len).filter (fun i => decide (Nat.gcd (a + i) (124846525121166472890127769845656706959834701767553316679575342375728606681436245953703527478773456698735316531921607496638484885416740029028542605893861455745313937474271661656548230159065196413238268640890 : ℕ) = 1))).Nodup :=
    List.Nodup.filter _ List.nodup_range
  have hset : (((List.range len).filter (fun i => decide (Nat.gcd (a + i) (124846525121166472890127769845656706959834701767553316679575342375728606681436245953703527478773456698735316531921607496638484885416740029028542605893861455745313937474271661656548230159065196413238268640890 : ℕ) = 1))).map
      (fun i => a + i)).toFinset = (Finset.Ico a (a + len)).filter Nat.Prime := by
    ext n
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range,
      Finset.mem_filter, Finset.mem_Ico, decide_eq_true_eq]
    constructor
    · rintro ⟨i, ⟨hi, hg⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, (prime_iff_gcd_large_499_k7q2 (a + i) (by omega) (by omega)).mpr hg⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩
      refine ⟨n - a, ⟨by omega, ?_⟩, by omega⟩
      have hna : a + (n - a) = n := by omega
      rw [hna]
      exact (prime_iff_gcd_large_499_k7q2 n (by omega) (by omega)).mp hp
  have hnod2 : (((List.range len).filter (fun i => decide (Nat.gcd (a + i) (124846525121166472890127769845656706959834701767553316679575342375728606681436245953703527478773456698735316531921607496638484885416740029028542605893861455745313937474271661656548230159065196413238268640890 : ℕ) = 1))).map
      (fun i => a + i)).Nodup := hnod.map (by intro x y h; change a + x = a + y at h; omega)
  rw [← hset, List.sum_toFinset F hnod2, List.map_map]
  rfl
-- ===== Ab lower bound via the Euler transform at X = 12, K = 12 =====
lemma Ab_lower_k7q2 :
    ((-103748176044605459 : ℝ) / 1024000000000000000) ≤
      ∑' n : ℕ, (-1 : ℝ) ^ n * (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2) := by
  set h : ℝ → ℝ := fun y : ℝ => Real.log y / y ^ 2 with hh
  set b : ℕ → ℝ := fun n => Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2 with hb
  set c : ℕ → ℝ := fun n => b (12 + n) with hc
  have hsumm : Summable b := summable_b_lin_k7q2
  have hA : Summable (fun n : ℕ => (-1 : ℝ) ^ n * b n) := by
    refine Summable.of_norm_bounded hsumm (fun n => ?_)
    have hbn : 0 ≤ b n := by
      have hx : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact div_nonneg (Real.log_nonneg hx) (by positivity)
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs, abs_of_nonneg hbn]
  have hsplit := hA.sum_add_tsum_nat_add 12
  have hcsum : Summable c := by
    have h := (summable_nat_add_iff (f := b) 12).mpr hsumm
    exact h.congr (fun n => by simp only [c]; rw [add_comm])
  have hcval : ∀ n : ℕ, c n = h ((n : ℝ) + 13) := by
    intro n
    simp only [hc, hb, hh]
    have e : ((12 + n : ℕ) : ℝ) + 1 = (n : ℝ) + 13 := by push_cast; ring
    rw [e]
  have hshift : (∑' n : ℕ, (-1 : ℝ) ^ n * b n)
      = (∑ n ∈ Finset.range 12, (-1 : ℝ) ^ n * b n) + ∑' n : ℕ, (-1 : ℝ) ^ n * c n := by
    rw [← hsplit]
    congr 1
    apply tsum_congr
    intro n
    simp only [hc]
    rw [show (-1 : ℝ) ^ (n + 12) = (-1 : ℝ) ^ n from by rw [pow_add]; norm_num]
    have e : n + 12 = 12 + n := by omega
    rw [e]; try ring_nf
  have heid := euler_identity_k7q2 c hcsum 12
  have hlog12 : (241 : ℝ) / 100 ≤ Real.log 12 := by
    let q : ℚ := (Nat.log 2 12 : ℚ) * (6931471805599453 / 10 ^ 16) +
      (∑ k ∈ Finset.range 2, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) *
        ((((12 : ℚ) - (2 : ℚ) ^ Nat.log 2 12) / ((12 : ℚ) + (2 : ℚ) ^ Nat.log 2 12)) ^ (2 * k + 1)))
    have h1 : (q : ℝ) ≤ Real.log 12 := by
      dsimp [q]
      simpa using log_lo_le_k7q2 12 2 (by norm_num)
    have h2 : ((241 : ℚ) / 100) ≤ q := by
      dsimp [q]
      norm_num [Finset.sum_range_succ]
    have h2R : ((((241 : ℚ) / 100 : ℚ)) : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2
    have h2R' : ((241 : ℝ) / 100) ≤ (q : ℝ) := by simpa using h2R
    exact h2R'.trans h1
  have hder : ∀ j ≤ 13, ∀ x > 12, 0 ≤ (-1 : ℝ) ^ j * iteratedDeriv j h x := by
    intro j hj x hx
    have hx0 : 0 < x := by linarith
    have heq : (-1 : ℝ) ^ j * iteratedDeriv j h x =
        ((j + 1).factorial : ℝ) * (Real.log x - ((harmonic (j + 1) : ℚ) : ℝ) + 1) / x ^ (j + 2) := by
      rw [show h = fun y : ℝ => Real.log y / y ^ 2 from rfl, iteratedDeriv_log_div_sq_k7q2 j hx0]
      have hp : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
      have e : (-1 : ℝ) ^ j * ((-1 : ℝ) ^ j * ((j + 1).factorial : ℝ) *
          (Real.log x - ((harmonic (j + 1) : ℚ) : ℝ) + 1) / x ^ (j + 2))
          = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) * (((j + 1).factorial : ℝ) *
              (Real.log x - ((harmonic (j + 1) : ℚ) : ℝ) + 1) / x ^ (j + 2)) := by ring
      rw [e, hp, one_mul]
    rw [heq]
    apply div_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) (by positivity)
    have hH : ((harmonic (j + 1) : ℚ) : ℝ) ≤ (341 : ℝ) / 100 := by
      have h1 : harmonic (j + 1) ≤ harmonic 14 := harmonic_mono_k7q2 (by omega)
      have h2 : harmonic 14 ≤ (341 : ℚ) / 100 := by norm_num [harmonic, Finset.sum_range_succ]
      have h3 : ((harmonic (j + 1) : ℚ) : ℝ) ≤ ((harmonic 14 : ℚ) : ℝ) := by exact_mod_cast h1
      have h4 : ((harmonic 14 : ℚ) : ℝ) ≤ (((341 : ℚ) / 100 : ℚ) : ℝ) := by exact_mod_cast h2
      have h5 : (((341 : ℚ) / 100 : ℚ) : ℝ) = (341 : ℝ) / 100 := by norm_num
      linarith
    have hlx : Real.log 12 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hdiff : ∀ j ≤ 13, ∀ x > 12, DifferentiableAt ℝ (iteratedDeriv j h) x := by
    intro j hj x hx
    exact differentiableAt_iteratedDeriv_log_div_sq_k7q2 j (by linarith)
  have hfd := fd_sign_antitone_k7q2 12 13 (by omega) h 12 hder hdiff
  set gfun : ℝ → ℝ := fun x => ∑ j ∈ Finset.range (12 + 1),
    (-1 : ℝ) ^ j * ((12 : ℕ).choose j : ℝ) * h (x + (j : ℝ)) with hgfun
  have hGseq : ∀ n : ℕ, (∑ j ∈ Finset.range (12 + 1),
      (-1 : ℝ) ^ j * ((12 : ℕ).choose j : ℝ) * c (n + j)) = gfun ((n : ℝ) + 13) := by
    intro n
    simp only [hgfun]
    apply Finset.sum_congr rfl
    intro j hj
    have hcj := hcval (n + j)
    have e : (((n : ℝ) + 13) + (j : ℝ)) = ((n + j : ℕ) : ℝ) + 13 := by push_cast; ring
    rw [e, ← hcj]
  have hG0 : gfun 13 = ∑ j ∈ Finset.range 13,
      (-1 : ℝ) ^ j * ((12 : ℕ).choose j : ℝ) * c j := by
    have h0 := hGseq 0
    have e : ((0 : ℕ) : ℝ) + 13 = (13 : ℝ) := by norm_num
    rw [e] at h0
    exact h0.symm
  have hGsumm : Summable (fun n : ℕ => ∑ j ∈ Finset.range (12 + 1),
      (-1 : ℝ) ^ j * ((12 : ℕ).choose j : ℝ) * c (n + j)) := summable_D_k7q2 c hcsum 12
  have hGsumm2 : Summable (fun n : ℕ => gfun ((n : ℝ) + 13)) :=
    hGsumm.congr (fun n => hGseq n)
  have hGanti : Antitone (fun n : ℕ => gfun ((n : ℝ) + 13)) := by
    intro a b hab
    have ha : (12 : ℝ) < (a : ℝ) + 13 := by linarith [Nat.cast_nonneg (α := ℝ) a]
    have hb : (12 : ℝ) < (b : ℝ) + 13 := by linarith [Nat.cast_nonneg (α := ℝ) b]
    have hle : (a : ℝ) + 13 ≤ (b : ℝ) + 13 := by
      have h : a + 13 ≤ b + 13 := by omega
      exact_mod_cast h
    exact hfd.2 ha hb hle
  have hTb := alt_bound_k7q2 (fun n : ℕ => gfun ((n : ℝ) + 13)) hGanti hGsumm2
  have hremlow : -(gfun 13) ≤ ∑' n : ℕ, (-1 : ℝ) ^ n * gfun ((n : ℝ) + 13) := by
    have h := (abs_le.mp hTb).1
    simpa using h
  have hbigg : (∑' n : ℕ, (-1 : ℝ) ^ n * b n)
      = (∑ n ∈ Finset.range 12, (-1 : ℝ) ^ n * b n)
        + (∑ k ∈ Finset.range 12, (1 / (2 : ℝ) ^ (k + 1)) *
            (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * ((k : ℕ).choose j : ℝ) * c j))
        + (1 / (2 : ℝ) ^ 12) * ∑' n : ℕ, (-1 : ℝ) ^ n * gfun ((n : ℝ) + 13) := by
    rw [hshift, heid]
    have hrr : (∑' n : ℕ, (-1 : ℝ) ^ n * ∑ j ∈ Finset.range (12 + 1),
        (-1 : ℝ) ^ j * ((12 : ℕ).choose j : ℝ) * c (n + j))
        = ∑' n : ℕ, (-1 : ℝ) ^ n * gfun ((n : ℝ) + 13) :=
      tsum_congr (fun n => by rw [hGseq n])
    rw [hrr]
    ring
  have hmain : ((-103748176044605459 : ℝ) / 1024000000000000000) ≤
      (∑ n ∈ Finset.range 12, (-1 : ℝ) ^ n * b n)
        + (∑ k ∈ Finset.range 12, (1 / (2 : ℝ) ^ (k + 1)) *
            (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * ((k : ℕ).choose j : ℝ) * c j))
        - (1 / (2 : ℝ) ^ 12) * gfun 13 := by
    rw [hG0]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [hc]
    norm_num
    have hb0 : b 0 = 0 := by dsimp [b]; norm_num
    have hb1 : b 1 = Real.log 2 / (2 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb2 : b 2 = Real.log 3 / (3 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb3 : b 3 = Real.log 4 / (4 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb4 : b 4 = Real.log 5 / (5 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb5 : b 5 = Real.log 6 / (6 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb6 : b 6 = Real.log 7 / (7 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb7 : b 7 = Real.log 8 / (8 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb8 : b 8 = Real.log 9 / (9 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb9 : b 9 = Real.log 10 / (10 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb10 : b 10 = Real.log 11 / (11 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb11 : b 11 = Real.log 12 / (12 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb12 : b 12 = Real.log 13 / (13 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb13 : b 13 = Real.log 14 / (14 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb14 : b 14 = Real.log 15 / (15 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb15 : b 15 = Real.log 16 / (16 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb16 : b 16 = Real.log 17 / (17 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb17 : b 17 = Real.log 18 / (18 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb18 : b 18 = Real.log 19 / (19 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb19 : b 19 = Real.log 20 / (20 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb20 : b 20 = Real.log 21 / (21 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb21 : b 21 = Real.log 22 / (22 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb22 : b 22 = Real.log 23 / (23 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb23 : b 23 = Real.log 24 / (24 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb24 : b 24 = Real.log 25 / (25 : ℝ) ^ 2 := by dsimp [b]; norm_num
    simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15, hb16, hb17, hb18, hb19, hb20, hb21, hb22, hb23, hb24]
    push_cast
    norm_num [Nat.choose]
    linarith [b2_k7q2, b3_k7q2, b4_k7q2, b5_k7q2, b6_k7q2, b7_k7q2, b8_k7q2, b9_k7q2,
      b10_k7q2, b11_k7q2, b12_k7q2, b13_k7q2, b14_k7q2, b15_k7q2, b16_k7q2, b17_k7q2,
      b18_k7q2, b19_k7q2, b20_k7q2, b21_k7q2, b22_k7q2, b23_k7q2, b24_k7q2, b25_k7q2]
  linarith [hbigg, hremlow, hmain]
-- ===== Ab lower bound via the Euler transform at X = 12, K = 12 =====
lemma Ab_upper_k7q2 :
    (∑' n : ℕ, (-1 : ℝ) ^ n * (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2)) ≤
      ((-101316578162136255 : ℝ) / 1000000000000000000) := by
  set h : ℝ → ℝ := fun y : ℝ => Real.log y / y ^ 2 with hh
  set b : ℕ → ℝ := fun n => Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2 with hb
  set c : ℕ → ℝ := fun n => b (12 + n) with hc
  have hsumm : Summable b := summable_b_lin_k7q2
  have hA : Summable (fun n : ℕ => (-1 : ℝ) ^ n * b n) := by
    refine Summable.of_norm_bounded hsumm (fun n => ?_)
    have hbn : 0 ≤ b n := by
      have hx : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact div_nonneg (Real.log_nonneg hx) (by positivity)
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs, abs_of_nonneg hbn]
  have hsplit := hA.sum_add_tsum_nat_add 12
  have hcsum : Summable c := by
    have h := (summable_nat_add_iff (f := b) 12).mpr hsumm
    exact h.congr (fun n => by simp only [c]; rw [add_comm])
  have hcval : ∀ n : ℕ, c n = h ((n : ℝ) + 13) := by
    intro n
    simp only [hc, hb, hh]
    have e : ((12 + n : ℕ) : ℝ) + 1 = (n : ℝ) + 13 := by push_cast; ring
    rw [e]
  have hshift : (∑' n : ℕ, (-1 : ℝ) ^ n * b n)
      = (∑ n ∈ Finset.range 12, (-1 : ℝ) ^ n * b n) + ∑' n : ℕ, (-1 : ℝ) ^ n * c n := by
    rw [← hsplit]
    congr 1
    apply tsum_congr
    intro n
    simp only [hc]
    rw [show (-1 : ℝ) ^ (n + 12) = (-1 : ℝ) ^ n from by rw [pow_add]; norm_num]
    have e : n + 12 = 12 + n := by omega
    rw [e]; try ring_nf
  have heid := euler_identity_k7q2 c hcsum 12
  have hlog12 : (241 : ℝ) / 100 ≤ Real.log 12 := by
    let q : ℚ := (Nat.log 2 12 : ℚ) * (6931471805599453 / 10 ^ 16) +
      (∑ k ∈ Finset.range 2, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) *
        ((((12 : ℚ) - (2 : ℚ) ^ Nat.log 2 12) / ((12 : ℚ) + (2 : ℚ) ^ Nat.log 2 12)) ^ (2 * k + 1)))
    have h1 : (q : ℝ) ≤ Real.log 12 := by
      dsimp [q]
      simpa using log_lo_le_k7q2 12 2 (by norm_num)
    have h2 : ((241 : ℚ) / 100) ≤ q := by
      dsimp [q]
      norm_num [Finset.sum_range_succ]
    have h2R : ((((241 : ℚ) / 100 : ℚ)) : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2
    have h2R' : ((241 : ℝ) / 100) ≤ (q : ℝ) := by simpa using h2R
    exact h2R'.trans h1
  have hder : ∀ j ≤ 13, ∀ x > 12, 0 ≤ (-1 : ℝ) ^ j * iteratedDeriv j h x := by
    intro j hj x hx
    have hx0 : 0 < x := by linarith
    have heq : (-1 : ℝ) ^ j * iteratedDeriv j h x =
        ((j + 1).factorial : ℝ) * (Real.log x - ((harmonic (j + 1) : ℚ) : ℝ) + 1) / x ^ (j + 2) := by
      rw [show h = fun y : ℝ => Real.log y / y ^ 2 from rfl, iteratedDeriv_log_div_sq_k7q2 j hx0]
      have hp : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
      have e : (-1 : ℝ) ^ j * ((-1 : ℝ) ^ j * ((j + 1).factorial : ℝ) *
          (Real.log x - ((harmonic (j + 1) : ℚ) : ℝ) + 1) / x ^ (j + 2))
          = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) * (((j + 1).factorial : ℝ) *
              (Real.log x - ((harmonic (j + 1) : ℚ) : ℝ) + 1) / x ^ (j + 2)) := by ring
      rw [e, hp, one_mul]
    rw [heq]
    apply div_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) (by positivity)
    have hH : ((harmonic (j + 1) : ℚ) : ℝ) ≤ (341 : ℝ) / 100 := by
      have h1 : harmonic (j + 1) ≤ harmonic 14 := harmonic_mono_k7q2 (by omega)
      have h2 : harmonic 14 ≤ (341 : ℚ) / 100 := by norm_num [harmonic, Finset.sum_range_succ]
      have h3 : ((harmonic (j + 1) : ℚ) : ℝ) ≤ ((harmonic 14 : ℚ) : ℝ) := by exact_mod_cast h1
      have h4 : ((harmonic 14 : ℚ) : ℝ) ≤ (((341 : ℚ) / 100 : ℚ) : ℝ) := by exact_mod_cast h2
      have h5 : (((341 : ℚ) / 100 : ℚ) : ℝ) = (341 : ℝ) / 100 := by norm_num
      linarith
    have hlx : Real.log 12 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hdiff : ∀ j ≤ 13, ∀ x > 12, DifferentiableAt ℝ (iteratedDeriv j h) x := by
    intro j hj x hx
    exact differentiableAt_iteratedDeriv_log_div_sq_k7q2 j (by linarith)
  have hfd := fd_sign_antitone_k7q2 12 13 (by omega) h 12 hder hdiff
  set gfun : ℝ → ℝ := fun x => ∑ j ∈ Finset.range (12 + 1),
    (-1 : ℝ) ^ j * ((12 : ℕ).choose j : ℝ) * h (x + (j : ℝ)) with hgfun
  have hGseq : ∀ n : ℕ, (∑ j ∈ Finset.range (12 + 1),
      (-1 : ℝ) ^ j * ((12 : ℕ).choose j : ℝ) * c (n + j)) = gfun ((n : ℝ) + 13) := by
    intro n
    simp only [hgfun]
    apply Finset.sum_congr rfl
    intro j hj
    have hcj := hcval (n + j)
    have e : (((n : ℝ) + 13) + (j : ℝ)) = ((n + j : ℕ) : ℝ) + 13 := by push_cast; ring
    rw [e, ← hcj]
  have hG0 : gfun 13 = ∑ j ∈ Finset.range 13,
      (-1 : ℝ) ^ j * ((12 : ℕ).choose j : ℝ) * c j := by
    have h0 := hGseq 0
    have e : ((0 : ℕ) : ℝ) + 13 = (13 : ℝ) := by norm_num
    rw [e] at h0
    exact h0.symm
  have hGsumm : Summable (fun n : ℕ => ∑ j ∈ Finset.range (12 + 1),
      (-1 : ℝ) ^ j * ((12 : ℕ).choose j : ℝ) * c (n + j)) := summable_D_k7q2 c hcsum 12
  have hGsumm2 : Summable (fun n : ℕ => gfun ((n : ℝ) + 13)) :=
    hGsumm.congr (fun n => hGseq n)
  have hGanti : Antitone (fun n : ℕ => gfun ((n : ℝ) + 13)) := by
    intro a b hab
    have ha : (12 : ℝ) < (a : ℝ) + 13 := by linarith [Nat.cast_nonneg (α := ℝ) a]
    have hb : (12 : ℝ) < (b : ℝ) + 13 := by linarith [Nat.cast_nonneg (α := ℝ) b]
    have hle : (a : ℝ) + 13 ≤ (b : ℝ) + 13 := by
      have h : a + 13 ≤ b + 13 := by omega
      exact_mod_cast h
    exact hfd.2 ha hb hle
  have hTb := alt_bound_k7q2 (fun n : ℕ => gfun ((n : ℝ) + 13)) hGanti hGsumm2
  have hremlow : ∑' n : ℕ, (-1 : ℝ) ^ n * gfun ((n : ℝ) + 13) ≤ gfun 13 := by
    have h := (abs_le.mp hTb).2
    simpa using h
  have hbigg : (∑' n : ℕ, (-1 : ℝ) ^ n * b n)
      = (∑ n ∈ Finset.range 12, (-1 : ℝ) ^ n * b n)
        + (∑ k ∈ Finset.range 12, (1 / (2 : ℝ) ^ (k + 1)) *
            (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * ((k : ℕ).choose j : ℝ) * c j))
        + (1 / (2 : ℝ) ^ 12) * ∑' n : ℕ, (-1 : ℝ) ^ n * gfun ((n : ℝ) + 13) := by
    rw [hshift, heid]
    have hrr : (∑' n : ℕ, (-1 : ℝ) ^ n * ∑ j ∈ Finset.range (12 + 1),
        (-1 : ℝ) ^ j * ((12 : ℕ).choose j : ℝ) * c (n + j))
        = ∑' n : ℕ, (-1 : ℝ) ^ n * gfun ((n : ℝ) + 13) :=
      tsum_congr (fun n => by rw [hGseq n])
    rw [hrr]
    ring
  have hmain : (-101316578162136255 : ℝ) / 1000000000000000000 ≥
      (∑ n ∈ Finset.range 12, (-1 : ℝ) ^ n * b n)
        + (∑ k ∈ Finset.range 12, (1 / (2 : ℝ) ^ (k + 1)) *
            (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * ((k : ℕ).choose j : ℝ) * c j))
        + (1 / (2 : ℝ) ^ 12) * gfun 13 := by
    rw [hG0]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [hc]
    norm_num
    have hb0 : b 0 = 0 := by dsimp [b]; norm_num
    have hb1 : b 1 = Real.log 2 / (2 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb2 : b 2 = Real.log 3 / (3 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb3 : b 3 = Real.log 4 / (4 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb4 : b 4 = Real.log 5 / (5 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb5 : b 5 = Real.log 6 / (6 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb6 : b 6 = Real.log 7 / (7 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb7 : b 7 = Real.log 8 / (8 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb8 : b 8 = Real.log 9 / (9 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb9 : b 9 = Real.log 10 / (10 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb10 : b 10 = Real.log 11 / (11 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb11 : b 11 = Real.log 12 / (12 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb12 : b 12 = Real.log 13 / (13 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb13 : b 13 = Real.log 14 / (14 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb14 : b 14 = Real.log 15 / (15 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb15 : b 15 = Real.log 16 / (16 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb16 : b 16 = Real.log 17 / (17 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb17 : b 17 = Real.log 18 / (18 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb18 : b 18 = Real.log 19 / (19 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb19 : b 19 = Real.log 20 / (20 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb20 : b 20 = Real.log 21 / (21 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb21 : b 21 = Real.log 22 / (22 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb22 : b 22 = Real.log 23 / (23 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb23 : b 23 = Real.log 24 / (24 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb24 : b 24 = Real.log 25 / (25 : ℝ) ^ 2 := by dsimp [b]; norm_num
    simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15, hb16, hb17, hb18, hb19, hb20, hb21, hb22, hb23, hb24]
    push_cast
    norm_num [Nat.choose]
    linarith [b2_k7q2, b3_k7q2, b4_k7q2, b5_k7q2, b6_k7q2, b7_k7q2, b8_k7q2, b9_k7q2,
      b10_k7q2, b11_k7q2, b12_k7q2, b13_k7q2, b14_k7q2, b15_k7q2, b16_k7q2, b17_k7q2,
      b18_k7q2, b19_k7q2, b20_k7q2, b21_k7q2, b22_k7q2, b23_k7q2, b24_k7q2, b25_k7q2]
  rw [hbigg]
  linarith [hremlow, hmain]
-- ===== prime-sum partial sums via the 499 primorial =====
lemma prime_partial_eq_k7q2 (N : ℕ) (hN : 500 ≤ N) (F : ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 2 N, (if Nat.Prime n then F n else 0)) =
      (([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499] : List ℕ).map F).sum + ∑ n ∈ (Finset.Ico 500 (N + 1)).filter Nat.Prime, F n := by
  have h1 : (∑ n ∈ Finset.Icc 2 N, (if Nat.Prime n then F n else 0)) =
      ∑ n ∈ (Finset.Icc 2 N).filter Nat.Prime, F n := by rw [Finset.sum_filter]
  rw [h1]
  have hset : (Finset.Icc 2 N).filter Nat.Prime =
      ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499] : List ℕ).toFinset ∪ (Finset.Ico 500 (N + 1)).filter Nat.Prime := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, List.mem_toFinset]
    constructor
    · intro h
      obtain ⟨⟨hh1, hh2⟩, hp⟩ := h
      by_cases h499 : n ≤ 499
      · exact Or.inl (mem_D499_of_prime_k7q2 n h499 hp)
      · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
    · intro h
      rcases h with h | h
      · exact ⟨⟨(D499_primes_k7q2 n h).two_le, by have := D499_le_k7q2 n h; omega⟩, D499_primes_k7q2 n h⟩
      · exact ⟨⟨le_trans (by norm_num : (2:ℕ) ≤ 500) h.1.1, by have := h.1.2; omega⟩, h.2⟩
  have hdisj : Disjoint (([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499] : List ℕ).toFinset) ((Finset.Ico 500 (N + 1)).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    have hle := D499_le_k7q2 n h1
    have hgt := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1
    omega
  rw [hset, Finset.sum_union hdisj, List.sum_toFinset F D499_nodup_k7q2]
-- termwise comparison lemmas
lemma floor_div_le_of_log_k7q2 (q : ℚ) (n : ℕ) (hn : 2 ≤ n) (D : ℚ) (hD : 0 < D)
    (hDeq : (D : ℝ) = (n : ℝ) * ((n : ℝ) ^ 2 - 1)) (hq : (q : ℝ) ≤ Real.log n) :
    (((⌊q * 10 ^ 15 / D⌋ : ℤ)) : ℝ) / 10 ^ 15 ≤ Real.log n / ((n : ℝ) * ((n : ℝ) ^ 2 - 1)) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hDpos : (0 : ℝ) < (D : ℝ) := by rw [hDeq]; nlinarith
  calc (((⌊q * 10 ^ 15 / D⌋ : ℤ)) : ℝ) / 10 ^ 15
      ≤ (((q * 10 ^ 15 / D : ℚ)) : ℝ) / 10 ^ 15 :=
        div_le_div_of_nonneg_right (rat_floor_le_k7q2 _) (by norm_num)
    _ = (q : ℝ) / (D : ℝ) := by push_cast; field_simp
    _ ≤ Real.log n / (D : ℝ) := div_le_div_of_nonneg_right hq hDpos.le
    _ = Real.log n / ((n : ℝ) * ((n : ℝ) ^ 2 - 1)) := by rw [hDeq]
lemma floor_sq_div_le_of_log_k7q2 (q : ℚ) (n : ℕ) (hn : 2 ≤ n) (D : ℚ) (hD : 0 < D)
    (hDeq : (D : ℝ) = ((n : ℝ) ^ 2 - 1) ^ 2) (hq : (q : ℝ) ≤ Real.log n) (hq0 : 0 ≤ (q : ℝ)) :
    (((⌊q ^ 2 * 10 ^ 15 / D⌋ : ℤ)) : ℝ) / 10 ^ 15 ≤ Real.log n ^ 2 / ((n : ℝ) ^ 2 - 1) ^ 2 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hDpos : (0 : ℝ) < (D : ℝ) := by
    rw [hDeq]
    have h1 : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by nlinarith
    positivity
  have hsq : (q : ℝ) ^ 2 ≤ Real.log n ^ 2 := pow_le_pow_left₀ hq0 hq 2
  calc (((⌊q ^ 2 * 10 ^ 15 / D⌋ : ℤ)) : ℝ) / 10 ^ 15
      ≤ (((q ^ 2 * 10 ^ 15 / D : ℚ)) : ℝ) / 10 ^ 15 :=
        div_le_div_of_nonneg_right (rat_floor_le_k7q2 _) (by norm_num)
    _ = (q : ℝ) ^ 2 / (D : ℝ) := by push_cast; field_simp
    _ ≤ Real.log n ^ 2 / (D : ℝ) := div_le_div_of_nonneg_right hsq hDpos.le
    _ = Real.log n ^ 2 / ((n : ℝ) ^ 2 - 1) ^ 2 := by rw [hDeq]
lemma le_ceil_mul_log_sq_k7q2 (c : ℚ) (n : ℕ) (hn : 2 ≤ n) (hc : 0 ≤ (c : ℝ)) (q : ℚ)
    (hl : 0 ≤ Real.log n) (hq : Real.log n ≤ (q : ℝ)) :
    (c : ℝ) * Real.log n ^ 2 ≤ (((⌈c * q ^ 2 * 10 ^ 15⌉ : ℤ)) : ℝ) / 10 ^ 15 := by
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := le_trans hl hq
  have hsq : Real.log n ^ 2 ≤ (q : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ hl hq 2; simpa using this
  have h1 : (c : ℝ) * Real.log n ^ 2 ≤ (c : ℝ) * (q : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq hc
  refine h1.trans ?_
  have h2 : (c : ℝ) * (q : ℝ) ^ 2 = (((c * q ^ 2 * 10 ^ 15 : ℚ)) : ℝ) / 10 ^ 15 := by
    push_cast; field_simp
  rw [h2]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  have hle := rat_le_ceil_k7q2 (c * q ^ 2 * 10 ^ 15)
  simpa using hle
lemma summable_prime_of_le_k7q2 (f g : ℕ → ℝ) (hg : Summable g) (hf : ∀ n, 0 ≤ f n)
    (h : ∀ n, (if Nat.Prime n then f n else 0) ≤ g n) :
    Summable (fun n => if Nat.Prime n then f n else 0) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) h hg
  split_ifs with hp
  · exact hf n
  · simp
lemma log_le_four_rpow_k7q2 (x : ℝ) (hx : 0 < x) : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have h := Real.log_le_rpow_div (le_of_lt hx) (by norm_num : (0 : ℝ) < 1 / 4)
  calc Real.log x ≤ x ^ (1 / 4 : ℝ) / (1 / 4) := h
    _ = 4 * x ^ (1 / 4 : ℝ) := by ring
lemma summable_nat_rpow_neg_k7q2 (p : ℝ) (hp : p < -1) : Summable (fun n : ℕ => (n : ℝ) ^ p) :=
  (Real.summable_nat_rpow).mpr hp
lemma sum_ge_list_k7q2 (l : List ℕ) (F : ℕ → ℝ) (G : ℕ → ℤ) (c : ℝ) (hc : 0 ≤ c)
    (hl : l.Nodup) (h : ∀ n ∈ l, ((G n : ℤ) : ℝ) * c ≤ F n) :
    (((l.map G).sum : ℤ) : ℝ) * c ≤ (l.map F).sum := by
  rw [← List.sum_toFinset F hl, ← List.sum_toFinset G hl]
  have e : (((l.toFinset.sum G : ℤ)) : ℝ) * c = ∑ n ∈ l.toFinset, ((G n : ℤ) : ℝ) * c := by
    rw [Int.cast_sum, Finset.sum_mul]
  rw [e]
  refine Finset.sum_le_sum ?_
  intro n hn
  exact h n (List.mem_toFinset.mp hn)
lemma sum_le_list_k7q2 (l : List ℕ) (F : ℕ → ℝ) (G : ℕ → ℤ) (c : ℝ) (hc : 0 ≤ c)
    (hl : l.Nodup) (h : ∀ n ∈ l, F n ≤ ((G n : ℤ) : ℝ) * c) :
    (l.map F).sum ≤ (((l.map G).sum : ℤ) : ℝ) * c := by
  rw [← List.sum_toFinset F hl, ← List.sum_toFinset G hl]
  have e : (((l.toFinset.sum G : ℤ)) : ℝ) * c = ∑ n ∈ l.toFinset, ((G n : ℤ) : ℝ) * c := by
    rw [Int.cast_sum, Finset.sum_mul]
  rw [e]
  refine Finset.sum_le_sum ?_
  intro n hn
  exact h n (List.mem_toFinset.mp hn)
lemma B_nonneg_k7q2 (n : ℕ) : 0 ≤ Real.log n / ((n : ℝ) * ((n : ℝ) ^ 2 - 1)) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · simp
    · simp
  · have hnR : (2 : ℝ) ≤ n := by exact_mod_cast h
    exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
lemma B_summable_k7q2 :
    Summable (fun n : ℕ => if Nat.Prime n then Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) ^ 2 - 1)) else 0) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    ((summable_nat_rpow_neg_k7q2 (-(11 / 4)) (by norm_num)).mul_left 8)
  · split_ifs with hp
    · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
      exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
    · exact le_rfl
  · split_ifs with hp
    · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
      have hn0 : (0 : ℝ) < n := by linarith
      have hlog : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := log_le_four_rpow_k7q2 n hn0
      have hden : (n : ℝ) * ((n : ℝ) ^ 2 - 1) ≥ (n : ℝ) ^ 3 / 2 := by
        have h1 : (n : ℝ) ^ 2 / 2 ≤ (n : ℝ) ^ 2 - 1 := by nlinarith
        calc (n : ℝ) * ((n : ℝ) ^ 2 - 1) ≥ (n : ℝ) * ((n : ℝ) ^ 2 / 2) :=
              mul_le_mul_of_nonneg_left h1 hn0.le
          _ = (n : ℝ) ^ 3 / 2 := by ring
      have hdenpos : 0 < (n : ℝ) * ((n : ℝ) ^ 2 - 1) := by nlinarith
      have hinv : 1 / ((n : ℝ) * ((n : ℝ) ^ 2 - 1)) ≤ 2 / (n : ℝ)^3 := by
        rw [div_le_div_iff₀ hdenpos (by positivity)]
        nlinarith [hden]
      calc Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) ^ 2 - 1))
          = Real.log (n : ℝ) * (1 / ((n : ℝ) * ((n : ℝ) ^ 2 - 1))) := by ring
        _ ≤ (4 * (n : ℝ) ^ (1 / 4 : ℝ)) * (2 / (n : ℝ)^3) := by
            apply mul_le_mul hlog hinv (by positivity) (by positivity)
        _ = 8 * ((n : ℝ) ^ (1 / 4 : ℝ) * (1 / (n : ℝ) ^ 3)) := by ring
        _ = 8 * (n : ℝ) ^ (-(11 / 4 : ℝ)) := by
            congr 1
            have h2eq : (1 / (n : ℝ) ^ 3) = (n : ℝ) ^ (-(3 : ℝ)) := by
              rw [show (n : ℝ) ^ 3 = (n : ℝ) ^ ((3 : ℕ) : ℝ) from by rw [Real.rpow_natCast]]
              rw [one_div, Real.rpow_neg hn0.le]; norm_num
            rw [h2eq, ← Real.rpow_add hn0]; norm_num
    · positivity
lemma C_nonneg_k7q2 (n : ℕ) : 0 ≤ (6 * (n : ℝ) ^ 2 - 6 * (n : ℝ) + 4) /
      ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) + 1)) * Real.log n ^ 2 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · simp
    · norm_num
  · have hnR : (2 : ℝ) ≤ n := by exact_mod_cast h
    have h1 : (6 * (n : ℝ) ^ 2 - 6 * (n : ℝ) + 4) ≥ 0 := by nlinarith
    have h2 : (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) + 1) > 0 := by
      have : (n : ℝ) - 1 ≥ 1 := by linarith
      positivity
    have h3 : 0 ≤ Real.log n ^ 2 := sq_nonneg _
    exact mul_nonneg (div_nonneg h1 h2.le) h3
lemma C_summable_k7q2 :
    Summable (fun n : ℕ => if Nat.Prime n then (6 * (n : ℝ) ^ 2 - 6 * (n : ℝ) + 4) /
      ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) + 1)) * Real.log (n : ℝ) ^ 2 else 0) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    ((summable_nat_rpow_neg_k7q2 (-(5 / 2)) (by norm_num)).mul_left 384)
  · split_ifs with hp
    · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
      have h1 : (6 * (n : ℝ) ^ 2 - 6 * (n : ℝ) + 4) ≥ 0 := by nlinarith
      have h2 : (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) + 1) > 0 := by
        have : (n : ℝ) - 1 ≥ 1 := by linarith
        positivity
      exact mul_nonneg (div_nonneg h1 h2.le) (sq_nonneg _)
    · exact le_rfl
  · split_ifs with hp
    · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
      have hn0 : (0 : ℝ) < n := by linarith
      have hlog : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := log_le_four_rpow_k7q2 (n : ℝ) hn0
      have hlog2 : Real.log (n : ℝ) ^ 2 ≤ 16 * (n : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : Real.log (n : ℝ) ^ 2 ≤ (4 * (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
          have := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog 2
          simpa using this
        have h2 : (4 * (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = 16 * (n : ℝ) ^ (1 / 2 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hn0.le]
          norm_num
        linarith
      have hden_ge : (n : ℝ) ^ 5 / 4 ≤ (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) + 1) := by
        have h2 : (n : ℝ) ^ 2 / 4 ≤ ((n : ℝ) - 1) ^ 2 := by nlinarith [hn2]
        have h3 : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
        have h4 : (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 / 4) ≤ (n : ℝ) ^ 2 * (((n : ℝ) - 1) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        have h5 : (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 / 4) * (n : ℝ) ≤
            (n : ℝ) ^ 2 * (((n : ℝ) - 1) ^ 2) * ((n : ℝ) + 1) :=
          mul_le_mul h4 h3 hn0.le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        convert h5 using 1 <;> ring
      have hnum : 6 * (n : ℝ) ^ 2 - 6 * (n : ℝ) + 4 ≤ 6 * (n : ℝ) ^ 2 := by nlinarith
      have hdenpos : 0 < (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) + 1) := by
        have : (n : ℝ) - 1 ≥ 1 := by linarith
        positivity
      have hcoef : (6 * (n : ℝ) ^ 2 - 6 * (n : ℝ) + 4) /
          ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) + 1)) ≤ 24 / (n : ℝ) ^ 3 := by
        rw [div_le_div_iff₀ hdenpos (by positivity)]
        have hnumM : (6 * (n : ℝ) ^ 2 - 6 * (n : ℝ) + 4) * (n : ℝ) ^ 3 ≤ 6 * (n : ℝ) ^ 2 * (n : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right hnum (pow_nonneg hn0.le 3)
        have hgeM : 6 * (n : ℝ) ^ 5 ≤ 24 * ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) + 1)) := by
          nlinarith [hden_ge]
        nlinarith [hnumM, hgeM]
      calc (6 * (n : ℝ) ^ 2 - 6 * (n : ℝ) + 4) /
            ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) + 1)) * Real.log (n : ℝ) ^ 2
          ≤ (24 / (n : ℝ) ^ 3) * (16 * (n : ℝ) ^ (1 / 2 : ℝ)) := by
            apply mul_le_mul hcoef hlog2 (sq_nonneg _) (by positivity)
        _ = 384 * ((n : ℝ) ^ (1 / 2 : ℝ) * (1 / (n : ℝ) ^ 3)) := by ring
        _ = 384 * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
            congr 1
            have h2eq : (1 / (n : ℝ) ^ 3) = (n : ℝ) ^ (-(3 : ℝ)) := by
              rw [show (n : ℝ) ^ 3 = (n : ℝ) ^ ((3 : ℕ) : ℝ) from by rw [Real.rpow_natCast]]
              rw [one_div, Real.rpow_neg hn0.le]; norm_num
            rw [h2eq, ← Real.rpow_add hn0]; norm_num
    · positivity
lemma V_nonneg_k7q2 (n : ℕ) : 0 ≤ Real.log n ^ 2 / ((n : ℝ) ^ 2 - 1) ^ 2 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · simp
    · simp
  · have hnR : (2 : ℝ) ≤ n := by exact_mod_cast h
    exact div_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 1)])
lemma V_summable_k7q2 :
    Summable (fun n : ℕ => if Nat.Prime n then Real.log (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) ^ 2 else 0) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    ((summable_nat_rpow_neg_k7q2 (-(7 / 2)) (by norm_num)).mul_left 64)
  · split_ifs with hp
    · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
      exact div_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 1)])
    · exact le_rfl
  · split_ifs with hp
    · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
      have hn0 : (0 : ℝ) < n := by linarith
      have hlog : Real.log (n : ℝ) ≤ 4 * ((n : ℝ) ^ (1 / 4 : ℝ)) :=
        log_le_four_rpow_k7q2 _ hn0
      have hlog2 : Real.log (n : ℝ) ^ 2 ≤ 16 * ((n : ℝ) ^ (1 / 2 : ℝ)) := by
        have h1 : Real.log (n : ℝ) ^ 2 ≤ (4 * ((n : ℝ) ^ (1 / 4 : ℝ))) ^ 2 := by
          have := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog 2
          simpa using this
        have h2 : (4 * ((n : ℝ) ^ (1 / 4 : ℝ))) ^ 2 = 16 * ((n : ℝ) ^ (1 / 2 : ℝ)) := by
          rw [mul_pow, ← Real.rpow_natCast (((n : ℝ) ^ (1 / 4 : ℝ))) 2, ← Real.rpow_mul hn0.le]
          norm_num
        linarith
      have hden0 : (n : ℝ) ^ 2 - 1 ≥ (n : ℝ) ^ 2 / 2 := by nlinarith
      have hden : ((n : ℝ) ^ 2 - 1) ^ 2 ≥ ((n : ℝ) ^ 2 / 2) ^ 2 :=
        pow_le_pow_left₀ (by nlinarith) hden0 2
      have h1 : Real.log (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) ^ 2 ≤
          Real.log (n : ℝ) ^ 2 / (((n : ℝ) ^ 2 / 2) ^ 2) := by
        apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
      have h2 : Real.log (n : ℝ) ^ 2 / (((n : ℝ) ^ 2 / 2) ^ 2) ≤
          (16 * (n : ℝ) ^ (1 / 2 : ℝ)) / (((n : ℝ) ^ 2 / 2) ^ 2) :=
        div_le_div_of_nonneg_right hlog2 (by positivity)
      have hstep : (16 * (n : ℝ) ^ (1 / 2 : ℝ)) / (((n : ℝ) ^ 2 / 2) ^ 2) =
          64 * ((n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ 4) := by field_simp; ring
      rw [hstep] at h2
      refine h1.trans (h2.trans ?_)
      have hcomb : (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ 4 = (n : ℝ) ^ (-(7 / 2 : ℝ)) := by
        have h2eq : (1 / (n : ℝ) ^ 4) = (n : ℝ) ^ (-(4 : ℝ)) := by
          rw [show (n : ℝ) ^ 4 = (n : ℝ) ^ ((4 : ℕ) : ℝ) from by rw [Real.rpow_natCast]]
          rw [one_div, Real.rpow_neg hn0.le]; norm_num
        rw [div_eq_mul_one_div, h2eq, ← Real.rpow_add hn0]; norm_num
      rw [hcomb]
    · positivity
lemma prime_lower_split_k7q2 (N : ℕ) (hN1 : 500 ≤ N) (hN2 : N ≤ 250000)
    (F : ℕ → ℝ) (G : ℕ → ℤ)
    (hG : ∀ n : ℕ, 2 ≤ n → ((G n : ℤ) : ℝ) * (1 / 10 ^ 15) ≤ F n) :
    ((((([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499] : List ℕ).map G).sum) +
        ((((List.range (N + 1 - 500)).filter (fun i => decide (Nat.gcd (500 + i) (124846525121166472890127769845656706959834701767553316679575342375728606681436245953703527478773456698735316531921607496638484885416740029028542605893861455745313937474271661656548230159065196413238268640890 : ℕ) = 1))).map (fun i => G (500 + i))).sum) : ℤ) : ℝ) * (1 / 10 ^ 15)
      ≤ ∑ n ∈ Finset.Icc 2 N, (if Nat.Prime n then F n else 0) := by
  set l2idx : List ℕ := (List.range (N + 1 - 500)).filter (fun i => decide (Nat.gcd (500 + i) (124846525121166472890127769845656706959834701767553316679575342375728606681436245953703527478773456698735316531921607496638484885416740029028542605893861455745313937474271661656548230159065196413238268640890 : ℕ) = 1)) with hl2
  have hsplit := prime_partial_eq_k7q2 N hN1 F
  rw [hsplit]
  have hbridge := bridge_prime_sum_k7q2 500 (N + 1 - 500) (by norm_num) (by omega) F
  have hNsub : 500 + (N + 1 - 500) = N + 1 := by omega
  rw [hNsub] at hbridge
  rw [hbridge]
  have hnod : l2idx.Nodup := List.Nodup.filter _ List.nodup_range
  have hnod2 : (l2idx.map (fun i => 500 + i)).Nodup := hnod.map (by intro x y h; simp at h; omega)
  have hl1 := sum_ge_list_k7q2 ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499] : List ℕ) F G (1/10^15) (by norm_num) D499_nodup_k7q2
    (fun n hn => hG n (D499_primes_k7q2 n hn).two_le)
  have hl2b := sum_ge_list_k7q2 (l2idx.map (fun i => 500 + i)) F G (1/10^15) (by norm_num) hnod2 (by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
    have hg := (List.mem_filter.mp hi).2
    have hg' : Nat.gcd (500 + i) (124846525121166472890127769845656706959834701767553316679575342375728606681436245953703527478773456698735316531921607496638484885416740029028542605893861455745313937474271661656548230159065196413238268640890 : ℕ) = 1 := by simpa using hg
    have hlt : 500 + i < N + 1 := by
      have := List.mem_range.mp (List.mem_filter.mp hi).1
      omega
    have hgt : 499 < 500 + i := by omega
    have hp : Nat.Prime (500 + i) := (prime_iff_gcd_large_499_k7q2 (500 + i) hgt (by omega)).mpr hg'
    exact hG _ hp.two_le)
  have e1 : ((l2idx.map (fun i => 500 + i)).map F) = l2idx.map (fun i => F (500 + i)) := List.map_map ..
  have e2 : ((l2idx.map (fun i => 500 + i)).map G) = l2idx.map (fun i => G (500 + i)) := List.map_map ..
  rw [e1] at hl2b
  rw [e2] at hl2b
  have hsum : (((([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499] : List ℕ).map G).sum) + ((l2idx.map (fun i => G (500 + i))).sum) : ℤ) =
      ((([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499] : List ℕ).map G).sum) + ((l2idx.map (fun i => G (500 + i))).sum) := rfl
  have hcomb : ((((([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499] : List ℕ).map G).sum) + ((l2idx.map (fun i => G (500 + i))).sum) : ℤ) : ℝ) * (1 / 10 ^ 15) =
      ((((([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499] : List ℕ).map G).sum : ℤ) : ℝ) * (1 / 10 ^ 15)) +
      ((((l2idx.map (fun i => G (500 + i))).sum : ℤ) : ℝ) * (1 / 10 ^ 15)) := by
    push_cast; ring
  rw [hcomb]
  linarith
lemma prime_upper_split_k7q2 (N : ℕ) (hN1 : 500 ≤ N) (hN2 : N ≤ 250000)
    (F : ℕ → ℝ) (G : ℕ → ℤ)
    (hG : ∀ n : ℕ, 2 ≤ n → F n ≤ ((G n : ℤ) : ℝ) * (1 / 10 ^ 15)) :
    (∑ n ∈ Finset.Icc 2 N, (if Nat.Prime n then F n else 0)) ≤
      ((((([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499] : List ℕ).map G).sum) +
        ((((List.range (N + 1 - 500)).filter (fun i => decide (Nat.gcd (500 + i) (124846525121166472890127769845656706959834701767553316679575342375728606681436245953703527478773456698735316531921607496638484885416740029028542605893861455745313937474271661656548230159065196413238268640890 : ℕ) = 1))).map (fun i => G (500 + i))).sum) : ℤ) : ℝ) * (1 / 10 ^ 15) := by
  set l2idx : List ℕ := (List.range (N + 1 - 500)).filter (fun i => decide (Nat.gcd (500 + i) (124846525121166472890127769845656706959834701767553316679575342375728606681436245953703527478773456698735316531921607496638484885416740029028542605893861455745313937474271661656548230159065196413238268640890 : ℕ) = 1)) with hl2
  have hsplit := prime_partial_eq_k7q2 N hN1 F
  rw [hsplit]
  have hbridge := bridge_prime_sum_k7q2 500 (N + 1 - 500) (by norm_num) (by omega) F
  have hNsub : 500 + (N + 1 - 500) = N + 1 := by omega
  rw [hNsub] at hbridge
  rw [hbridge]
  have hnod : l2idx.Nodup := List.Nodup.filter _ List.nodup_range
  have hnod2 : (l2idx.map (fun i => 500 + i)).Nodup := hnod.map (by intro x y h; simp at h; omega)
  have hl1 := sum_le_list_k7q2 ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499] : List ℕ) F G (1/10^15) (by norm_num) D499_nodup_k7q2
    (fun n hn => hG n (D499_primes_k7q2 n hn).two_le)
  have hl2b := sum_le_list_k7q2 (l2idx.map (fun i => 500 + i)) F G (1/10^15) (by norm_num) hnod2 (by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
    have hg := (List.mem_filter.mp hi).2
    have hg' : Nat.gcd (500 + i) (124846525121166472890127769845656706959834701767553316679575342375728606681436245953703527478773456698735316531921607496638484885416740029028542605893861455745313937474271661656548230159065196413238268640890 : ℕ) = 1 := by simpa using hg
    have hlt : 500 + i < N + 1 := by
      have := List.mem_range.mp (List.mem_filter.mp hi).1
      omega
    have hgt : 499 < 500 + i := by omega
    have hp : Nat.Prime (500 + i) := (prime_iff_gcd_large_499_k7q2 (500 + i) hgt (by omega)).mpr hg'
    exact hG _ hp.two_le)
  have e1 : ((l2idx.map (fun i => 500 + i)).map F) = l2idx.map (fun i => F (500 + i)) := List.map_map ..
  have e2 : ((l2idx.map (fun i => 500 + i)).map G) = l2idx.map (fun i => G (500 + i)) := List.map_map ..
  rw [e1] at hl2b
  rw [e2] at hl2b
  have hcomb : ((((([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499] : List ℕ).map G).sum) + ((l2idx.map (fun i => G (500 + i))).sum) : ℤ) : ℝ) * (1 / 10 ^ 15) =
      ((((([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499] : List ℕ).map G).sum : ℤ) : ℝ) * (1 / 10 ^ 15)) +
      ((((l2idx.map (fun i => G (500 + i))).sum : ℤ) : ℝ) * (1 / 10 ^ 15)) := by
    push_cast; ring
  rw [hcomb]
  linarith

lemma log_lo_nonneg_k7q2 (m K : ℕ) (hm : 1 ≤ m) :
    0 ≤ ((Nat.log 2 m : ℚ) * (6931471805599453 / 10 ^ 16) +
      (∑ k ∈ Finset.range K, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) *
        ((((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) / ((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m)) ^ (2 * k + 1)))) := by
  have hm0 : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  have hpm : (2 : ℚ) ^ Nat.log 2 m ≤ (m : ℚ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0)
  have hz0 : 0 ≤ ((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) / ((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m) := by
    apply div_nonneg
    · linarith
    · have hp0 : (0 : ℚ) ≤ (2 : ℚ) ^ Nat.log 2 m := by positivity
      linarith
  have hfirst : 0 ≤ (Nat.log 2 m : ℚ) * (6931471805599453 / 10 ^ 16) :=
    mul_nonneg (Nat.cast_nonneg _) (by norm_num)
  have hsum : 0 ≤ ∑ k ∈ Finset.range K, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) *
      ((((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) / ((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m)) ^ (2 * k + 1)) := by
    apply Finset.sum_nonneg
    intro k hk
    exact mul_nonneg (by positivity) (pow_nonneg hz0 _)
  linarith
lemma log_nonneg_two_k7q2 (m : ℕ) (hm : 2 ≤ m) : 0 ≤ Real.log (m : ℝ) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  exact Real.log_nonneg hm1

lemma b2_2_k7q2 :
    (((120113253479550 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 2 ^ 2 / (2 : ℝ) ^ 2 ∧
      Real.log 2 ^ 2 / (2 : ℝ) ^ 2 ≤ (((120113253480777 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊(((Nat.log 2 2 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((2 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 2) / (((2 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 2)) ^ (2 * k + 1))))) ^ 2 * 10 ^ 15 / (((2 : ℕ) : ℚ)) ^ 2⌋ = (120113253479550 : ℤ) := by decide +kernel
  have hfh : ⌊(((Nat.log 2 2 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((2 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 2) / (((2 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 2)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) ^ 2 * 10 ^ 15 / (((2 : ℕ) : ℚ)) ^ 2⌋ = (120113253480777 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_sq_div_sq_le_k7q2 2 (by norm_num) (((Nat.log 2 2 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((2 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 2) / (((2 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 2)) ^ (2 * k + 1))))) (log_lo_le_k7q2 2 12 (by norm_num)) (by exact_mod_cast log_lo_nonneg_k7q2 2 12 (by omega)); rw [hfl] at h; simpa using h, by have h := log_sq_div_sq_le_plus1_k7q2 2 (by norm_num) (((Nat.log 2 2 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((2 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 2) / (((2 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 2)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) (by simpa using log_nonneg_two_k7q2 2 (by norm_num)) (log_le_hi_k7q2 2 12 (by norm_num)); rw [hfh] at h; simpa using h⟩
lemma b2_3_k7q2 :
    (((134105440090286 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 3 ^ 2 / (3 : ℝ) ^ 2 ∧
      Real.log 3 ^ 2 / (3 : ℝ) ^ 2 ≤ (((134105440091151 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊(((Nat.log 2 3 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((3 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 3) / (((3 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 3)) ^ (2 * k + 1))))) ^ 2 * 10 ^ 15 / (((3 : ℕ) : ℚ)) ^ 2⌋ = (134105440090286 : ℤ) := by decide +kernel
  have hfh : ⌊(((Nat.log 2 3 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((3 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 3) / (((3 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 3)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) ^ 2 * 10 ^ 15 / (((3 : ℕ) : ℚ)) ^ 2⌋ = (134105440091151 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_sq_div_sq_le_k7q2 3 (by norm_num) (((Nat.log 2 3 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((3 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 3) / (((3 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 3)) ^ (2 * k + 1))))) (log_lo_le_k7q2 3 12 (by norm_num)) (by exact_mod_cast log_lo_nonneg_k7q2 3 12 (by omega)); rw [hfl] at h; simpa using h, by have h := log_sq_div_sq_le_plus1_k7q2 3 (by norm_num) (((Nat.log 2 3 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((3 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 3) / (((3 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 3)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) (by simpa using log_nonneg_two_k7q2 3 (by norm_num)) (log_le_hi_k7q2 3 12 (by norm_num)); rw [hfh] at h; simpa using h⟩
lemma b2_4_k7q2 :
    (((120113253479550 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 4 ^ 2 / (4 : ℝ) ^ 2 ∧
      Real.log 4 ^ 2 / (4 : ℝ) ^ 2 ≤ (((120113253480163 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊(((Nat.log 2 4 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((4 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 4) / (((4 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 4)) ^ (2 * k + 1))))) ^ 2 * 10 ^ 15 / (((4 : ℕ) : ℚ)) ^ 2⌋ = (120113253479550 : ℤ) := by decide +kernel
  have hfh : ⌊(((Nat.log 2 4 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((4 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 4) / (((4 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 4)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) ^ 2 * 10 ^ 15 / (((4 : ℕ) : ℚ)) ^ 2⌋ = (120113253480163 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_sq_div_sq_le_k7q2 4 (by norm_num) (((Nat.log 2 4 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((4 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 4) / (((4 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 4)) ^ (2 * k + 1))))) (log_lo_le_k7q2 4 12 (by norm_num)) (by exact_mod_cast log_lo_nonneg_k7q2 4 12 (by omega)); rw [hfl] at h; simpa using h, by have h := log_sq_div_sq_le_plus1_k7q2 4 (by norm_num) (((Nat.log 2 4 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((4 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 4) / (((4 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 4)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) (by simpa using log_nonneg_two_k7q2 4 (by norm_num)) (log_le_hi_k7q2 4 12 (by norm_num)); rw [hfh] at h; simpa using h⟩
lemma b2_5_k7q2 :
    (((103611615759209 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 5 ^ 2 / (5 : ℝ) ^ 2 ∧
      Real.log 5 ^ 2 / (5 : ℝ) ^ 2 ≤ (((103611615759665 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊(((Nat.log 2 5 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((5 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 5) / (((5 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 5)) ^ (2 * k + 1))))) ^ 2 * 10 ^ 15 / (((5 : ℕ) : ℚ)) ^ 2⌋ = (103611615759209 : ℤ) := by decide +kernel
  have hfh : ⌊(((Nat.log 2 5 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((5 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 5) / (((5 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 5)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) ^ 2 * 10 ^ 15 / (((5 : ℕ) : ℚ)) ^ 2⌋ = (103611615759665 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_sq_div_sq_le_k7q2 5 (by norm_num) (((Nat.log 2 5 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((5 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 5) / (((5 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 5)) ^ (2 * k + 1))))) (log_lo_le_k7q2 5 12 (by norm_num)) (by exact_mod_cast log_lo_nonneg_k7q2 5 12 (by omega)); rw [hfl] at h; simpa using h, by have h := log_sq_div_sq_le_plus1_k7q2 5 (by norm_num) (((Nat.log 2 5 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((5 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 5) / (((5 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 5)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) (by simpa using log_nonneg_two_k7q2 5 (by norm_num)) (log_le_hi_k7q2 5 12 (by norm_num)); rw [hfh] at h; simpa using h⟩
lemma b2_6_k7q2 :
    (((89177833210233 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 6 ^ 2 / (6 : ℝ) ^ 2 ∧
      Real.log 6 ^ 2 / (6 : ℝ) ^ 2 ≤ (((89177833210585 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊(((Nat.log 2 6 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((6 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 6) / (((6 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 6)) ^ (2 * k + 1))))) ^ 2 * 10 ^ 15 / (((6 : ℕ) : ℚ)) ^ 2⌋ = (89177833210233 : ℤ) := by decide +kernel
  have hfh : ⌊(((Nat.log 2 6 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((6 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 6) / (((6 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 6)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) ^ 2 * 10 ^ 15 / (((6 : ℕ) : ℚ)) ^ 2⌋ = (89177833210585 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_sq_div_sq_le_k7q2 6 (by norm_num) (((Nat.log 2 6 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((6 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 6) / (((6 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 6)) ^ (2 * k + 1))))) (log_lo_le_k7q2 6 12 (by norm_num)) (by exact_mod_cast log_lo_nonneg_k7q2 6 12 (by omega)); rw [hfl] at h; simpa using h, by have h := log_sq_div_sq_le_plus1_k7q2 6 (by norm_num) (((Nat.log 2 6 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((6 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 6) / (((6 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 6)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) (by simpa using log_nonneg_two_k7q2 6 (by norm_num)) (log_le_hi_k7q2 6 12 (by norm_num)); rw [hfh] at h; simpa using h⟩
lemma b2_7_k7q2 :
    (((77276863432580 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 7 ^ 2 / (7 : ℝ) ^ 2 ∧
      Real.log 7 ^ 2 / (7 : ℝ) ^ 2 ≤ (((77276863432862 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊(((Nat.log 2 7 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((7 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 7) / (((7 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 7)) ^ (2 * k + 1))))) ^ 2 * 10 ^ 15 / (((7 : ℕ) : ℚ)) ^ 2⌋ = (77276863432580 : ℤ) := by decide +kernel
  have hfh : ⌊(((Nat.log 2 7 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((7 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 7) / (((7 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 7)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) ^ 2 * 10 ^ 15 / (((7 : ℕ) : ℚ)) ^ 2⌋ = (77276863432862 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_sq_div_sq_le_k7q2 7 (by norm_num) (((Nat.log 2 7 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((7 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 7) / (((7 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 7)) ^ (2 * k + 1))))) (log_lo_le_k7q2 7 12 (by norm_num)) (by exact_mod_cast log_lo_nonneg_k7q2 7 12 (by omega)); rw [hfl] at h; simpa using h, by have h := log_sq_div_sq_le_plus1_k7q2 7 (by norm_num) (((Nat.log 2 7 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((7 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 7) / (((7 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 7)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) (by simpa using log_nonneg_two_k7q2 7 (by norm_num)) (log_le_hi_k7q2 7 12 (by norm_num)); rw [hfh] at h; simpa using h⟩
lemma b2_8_k7q2 :
    (((67563705082247 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 8 ^ 2 / (8 : ℝ) ^ 2 ∧
      Real.log 8 ^ 2 / (8 : ℝ) ^ 2 ≤ (((67563705082477 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊(((Nat.log 2 8 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((8 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 8) / (((8 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 8)) ^ (2 * k + 1))))) ^ 2 * 10 ^ 15 / (((8 : ℕ) : ℚ)) ^ 2⌋ = (67563705082247 : ℤ) := by decide +kernel
  have hfh : ⌊(((Nat.log 2 8 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((8 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 8) / (((8 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 8)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) ^ 2 * 10 ^ 15 / (((8 : ℕ) : ℚ)) ^ 2⌋ = (67563705082477 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_sq_div_sq_le_k7q2 8 (by norm_num) (((Nat.log 2 8 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((8 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 8) / (((8 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 8)) ^ (2 * k + 1))))) (log_lo_le_k7q2 8 12 (by norm_num)) (by exact_mod_cast log_lo_nonneg_k7q2 8 12 (by omega)); rw [hfl] at h; simpa using h, by have h := log_sq_div_sq_le_plus1_k7q2 8 (by norm_num) (((Nat.log 2 8 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((8 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 8) / (((8 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 8)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) (by simpa using log_nonneg_two_k7q2 8 (by norm_num)) (log_le_hi_k7q2 8 12 (by norm_num)); rw [hfh] at h; simpa using h⟩
lemma b2_9_k7q2 :
    (((59602417817905 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 9 ^ 2 / (9 : ℝ) ^ 2 ∧
      Real.log 9 ^ 2 / (9 : ℝ) ^ 2 ≤ (((59602417818097 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊(((Nat.log 2 9 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((9 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 9) / (((9 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 9)) ^ (2 * k + 1))))) ^ 2 * 10 ^ 15 / (((9 : ℕ) : ℚ)) ^ 2⌋ = (59602417817905 : ℤ) := by decide +kernel
  have hfh : ⌊(((Nat.log 2 9 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((9 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 9) / (((9 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 9)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) ^ 2 * 10 ^ 15 / (((9 : ℕ) : ℚ)) ^ 2⌋ = (59602417818097 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_sq_div_sq_le_k7q2 9 (by norm_num) (((Nat.log 2 9 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((9 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 9) / (((9 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 9)) ^ (2 * k + 1))))) (log_lo_le_k7q2 9 12 (by norm_num)) (by exact_mod_cast log_lo_nonneg_k7q2 9 12 (by omega)); rw [hfl] at h; simpa using h, by have h := log_sq_div_sq_le_plus1_k7q2 9 (by norm_num) (((Nat.log 2 9 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((9 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 9) / (((9 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 9)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) (by simpa using log_nonneg_two_k7q2 9 (by norm_num)) (log_le_hi_k7q2 9 12 (by norm_num)); rw [hfh] at h; simpa using h⟩
lemma b2_10_k7q2 :
    (((53018981104783 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 10 ^ 2 / (10 : ℝ) ^ 2 ∧
      Real.log 10 ^ 2 / (10 : ℝ) ^ 2 ≤ (((53018981104947 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊(((Nat.log 2 10 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((10 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 10) / (((10 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 10)) ^ (2 * k + 1))))) ^ 2 * 10 ^ 15 / (((10 : ℕ) : ℚ)) ^ 2⌋ = (53018981104783 : ℤ) := by decide +kernel
  have hfh : ⌊(((Nat.log 2 10 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((10 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 10) / (((10 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 10)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) ^ 2 * 10 ^ 15 / (((10 : ℕ) : ℚ)) ^ 2⌋ = (53018981104947 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_sq_div_sq_le_k7q2 10 (by norm_num) (((Nat.log 2 10 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((10 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 10) / (((10 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 10)) ^ (2 * k + 1))))) (log_lo_le_k7q2 10 12 (by norm_num)) (by exact_mod_cast log_lo_nonneg_k7q2 10 12 (by omega)); rw [hfl] at h; simpa using h, by have h := log_sq_div_sq_le_plus1_k7q2 10 (by norm_num) (((Nat.log 2 10 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((10 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 10) / (((10 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 10)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) (by simpa using log_nonneg_two_k7q2 10 (by norm_num)) (log_le_hi_k7q2 10 12 (by norm_num)); rw [hfh] at h; simpa using h⟩
lemma b2_11_k7q2 :
    (((47519849085196 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 11 ^ 2 / (11 : ℝ) ^ 2 ∧
      Real.log 11 ^ 2 / (11 : ℝ) ^ 2 ≤ (((47519849085336 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊(((Nat.log 2 11 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((11 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 11) / (((11 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 11)) ^ (2 * k + 1))))) ^ 2 * 10 ^ 15 / (((11 : ℕ) : ℚ)) ^ 2⌋ = (47519849085196 : ℤ) := by decide +kernel
  have hfh : ⌊(((Nat.log 2 11 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((11 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 11) / (((11 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 11)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) ^ 2 * 10 ^ 15 / (((11 : ℕ) : ℚ)) ^ 2⌋ = (47519849085336 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_sq_div_sq_le_k7q2 11 (by norm_num) (((Nat.log 2 11 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((11 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 11) / (((11 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 11)) ^ (2 * k + 1))))) (log_lo_le_k7q2 11 12 (by norm_num)) (by exact_mod_cast log_lo_nonneg_k7q2 11 12 (by omega)); rw [hfl] at h; simpa using h, by have h := log_sq_div_sq_le_plus1_k7q2 11 (by norm_num) (((Nat.log 2 11 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((11 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 11) / (((11 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 11)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) (by simpa using log_nonneg_two_k7q2 11 (by norm_num)) (log_le_hi_k7q2 11 12 (by norm_num)); rw [hfh] at h; simpa using h⟩
lemma b2_12_k7q2 :
    (((42880285126115 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 12 ^ 2 / (12 : ℝ) ^ 2 ∧
      Real.log 12 ^ 2 / (12 : ℝ) ^ 2 ≤ (((42880285126237 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊(((Nat.log 2 12 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((12 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 12) / (((12 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 12)) ^ (2 * k + 1))))) ^ 2 * 10 ^ 15 / (((12 : ℕ) : ℚ)) ^ 2⌋ = (42880285126115 : ℤ) := by decide +kernel
  have hfh : ⌊(((Nat.log 2 12 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((12 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 12) / (((12 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 12)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) ^ 2 * 10 ^ 15 / (((12 : ℕ) : ℚ)) ^ 2⌋ = (42880285126237 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_sq_div_sq_le_k7q2 12 (by norm_num) (((Nat.log 2 12 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((12 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 12) / (((12 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 12)) ^ (2 * k + 1))))) (log_lo_le_k7q2 12 12 (by norm_num)) (by exact_mod_cast log_lo_nonneg_k7q2 12 12 (by omega)); rw [hfl] at h; simpa using h, by have h := log_sq_div_sq_le_plus1_k7q2 12 (by norm_num) (((Nat.log 2 12 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((12 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 12) / (((12 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 12)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) (by simpa using log_nonneg_two_k7q2 12 (by norm_num)) (log_le_hi_k7q2 12 12 (by norm_num)); rw [hfh] at h; simpa using h⟩
lemma b2_13_k7q2 :
    (((38928788203209 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 13 ^ 2 / (13 : ℝ) ^ 2 ∧
      Real.log 13 ^ 2 / (13 : ℝ) ^ 2 ≤ (((38928788203316 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊(((Nat.log 2 13 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((13 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 13) / (((13 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 13)) ^ (2 * k + 1))))) ^ 2 * 10 ^ 15 / (((13 : ℕ) : ℚ)) ^ 2⌋ = (38928788203209 : ℤ) := by decide +kernel
  have hfh : ⌊(((Nat.log 2 13 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((13 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 13) / (((13 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 13)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) ^ 2 * 10 ^ 15 / (((13 : ℕ) : ℚ)) ^ 2⌋ = (38928788203316 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_sq_div_sq_le_k7q2 13 (by norm_num) (((Nat.log 2 13 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((13 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 13) / (((13 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 13)) ^ (2 * k + 1))))) (log_lo_le_k7q2 13 12 (by norm_num)) (by exact_mod_cast log_lo_nonneg_k7q2 13 12 (by omega)); rw [hfl] at h; simpa using h, by have h := log_sq_div_sq_le_plus1_k7q2 13 (by norm_num) (((Nat.log 2 13 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((13 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 13) / (((13 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 13)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) (by simpa using log_nonneg_two_k7q2 13 (by norm_num)) (log_le_hi_k7q2 13 12 (by norm_num)); rw [hfh] at h; simpa using h⟩
lemma b2_14_k7q2 :
    (((35533793821408 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 14 ^ 2 / (14 : ℝ) ^ 2 ∧
      Real.log 14 ^ 2 / (14 : ℝ) ^ 2 ≤ (((35533793821503 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊(((Nat.log 2 14 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((14 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 14) / (((14 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 14)) ^ (2 * k + 1))))) ^ 2 * 10 ^ 15 / (((14 : ℕ) : ℚ)) ^ 2⌋ = (35533793821408 : ℤ) := by decide +kernel
  have hfh : ⌊(((Nat.log 2 14 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((14 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 14) / (((14 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 14)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) ^ 2 * 10 ^ 15 / (((14 : ℕ) : ℚ)) ^ 2⌋ = (35533793821503 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_sq_div_sq_le_k7q2 14 (by norm_num) (((Nat.log 2 14 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((14 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 14) / (((14 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 14)) ^ (2 * k + 1))))) (log_lo_le_k7q2 14 12 (by norm_num)) (by exact_mod_cast log_lo_nonneg_k7q2 14 12 (by omega)); rw [hfl] at h; simpa using h, by have h := log_sq_div_sq_le_plus1_k7q2 14 (by norm_num) (((Nat.log 2 14 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((14 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 14) / (((14 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 14)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) (by simpa using log_nonneg_two_k7q2 14 (by norm_num)) (log_le_hi_k7q2 14 12 (by norm_num)); rw [hfh] at h; simpa using h⟩
lemma b2_15_k7q2 :
    (((32593492851954 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 15 ^ 2 / (15 : ℝ) ^ 2 ∧
      Real.log 15 ^ 2 / (15 : ℝ) ^ 2 ≤ (((32593492852039 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊(((Nat.log 2 15 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((15 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 15) / (((15 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 15)) ^ (2 * k + 1))))) ^ 2 * 10 ^ 15 / (((15 : ℕ) : ℚ)) ^ 2⌋ = (32593492851954 : ℤ) := by decide +kernel
  have hfh : ⌊(((Nat.log 2 15 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((15 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 15) / (((15 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 15)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) ^ 2 * 10 ^ 15 / (((15 : ℕ) : ℚ)) ^ 2⌋ = (32593492852039 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_sq_div_sq_le_k7q2 15 (by norm_num) (((Nat.log 2 15 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((15 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 15) / (((15 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 15)) ^ (2 * k + 1))))) (log_lo_le_k7q2 15 12 (by norm_num)) (by exact_mod_cast log_lo_nonneg_k7q2 15 12 (by omega)); rw [hfl] at h; simpa using h, by have h := log_sq_div_sq_le_plus1_k7q2 15 (by norm_num) (((Nat.log 2 15 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((15 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 15) / (((15 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 15)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) (by simpa using log_nonneg_two_k7q2 15 (by norm_num)) (log_le_hi_k7q2 15 12 (by norm_num)); rw [hfh] at h; simpa using h⟩
lemma b2_16_k7q2 :
    (((30028313369887 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 16 ^ 2 / (16 : ℝ) ^ 2 ∧
      Real.log 16 ^ 2 / (16 : ℝ) ^ 2 ≤ (((30028313369964 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊(((Nat.log 2 16 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((16 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 16) / (((16 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 16)) ^ (2 * k + 1))))) ^ 2 * 10 ^ 15 / (((16 : ℕ) : ℚ)) ^ 2⌋ = (30028313369887 : ℤ) := by decide +kernel
  have hfh : ⌊(((Nat.log 2 16 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((16 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 16) / (((16 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 16)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) ^ 2 * 10 ^ 15 / (((16 : ℕ) : ℚ)) ^ 2⌋ = (30028313369964 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_sq_div_sq_le_k7q2 16 (by norm_num) (((Nat.log 2 16 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((16 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 16) / (((16 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 16)) ^ (2 * k + 1))))) (log_lo_le_k7q2 16 12 (by norm_num)) (by exact_mod_cast log_lo_nonneg_k7q2 16 12 (by omega)); rw [hfl] at h; simpa using h, by have h := log_sq_div_sq_le_plus1_k7q2 16 (by norm_num) (((Nat.log 2 16 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((16 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 16) / (((16 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 16)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) (by simpa using log_nonneg_two_k7q2 16 (by norm_num)) (log_le_hi_k7q2 16 12 (by norm_num)); rw [hfh] at h; simpa using h⟩
lemma b2_17_k7q2 :
    (((27775425096671 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 17 ^ 2 / (17 : ℝ) ^ 2 ∧
      Real.log 17 ^ 2 / (17 : ℝ) ^ 2 ≤ (((27775425096741 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊(((Nat.log 2 17 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((17 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 17) / (((17 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 17)) ^ (2 * k + 1))))) ^ 2 * 10 ^ 15 / (((17 : ℕ) : ℚ)) ^ 2⌋ = (27775425096671 : ℤ) := by decide +kernel
  have hfh : ⌊(((Nat.log 2 17 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((17 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 17) / (((17 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 17)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) ^ 2 * 10 ^ 15 / (((17 : ℕ) : ℚ)) ^ 2⌋ = (27775425096741 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_sq_div_sq_le_k7q2 17 (by norm_num) (((Nat.log 2 17 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((17 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 17) / (((17 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 17)) ^ (2 * k + 1))))) (log_lo_le_k7q2 17 12 (by norm_num)) (by exact_mod_cast log_lo_nonneg_k7q2 17 12 (by omega)); rw [hfl] at h; simpa using h, by have h := log_sq_div_sq_le_plus1_k7q2 17 (by norm_num) (((Nat.log 2 17 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((17 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 17) / (((17 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 17)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) (by simpa using log_nonneg_two_k7q2 17 (by norm_num)) (log_le_hi_k7q2 17 12 (by norm_num)); rw [hfh] at h; simpa using h⟩
lemma b2_18_k7q2 :
    (((25784718823591 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 18 ^ 2 / (18 : ℝ) ^ 2 ∧
      Real.log 18 ^ 2 / (18 : ℝ) ^ 2 ≤ (((25784718823655 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊(((Nat.log 2 18 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((18 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 18) / (((18 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 18)) ^ (2 * k + 1))))) ^ 2 * 10 ^ 15 / (((18 : ℕ) : ℚ)) ^ 2⌋ = (25784718823591 : ℤ) := by decide +kernel
  have hfh : ⌊(((Nat.log 2 18 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((18 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 18) / (((18 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 18)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) ^ 2 * 10 ^ 15 / (((18 : ℕ) : ℚ)) ^ 2⌋ = (25784718823655 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_sq_div_sq_le_k7q2 18 (by norm_num) (((Nat.log 2 18 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((18 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 18) / (((18 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 18)) ^ (2 * k + 1))))) (log_lo_le_k7q2 18 12 (by norm_num)) (by exact_mod_cast log_lo_nonneg_k7q2 18 12 (by omega)); rw [hfl] at h; simpa using h, by have h := log_sq_div_sq_le_plus1_k7q2 18 (by norm_num) (((Nat.log 2 18 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((18 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 18) / (((18 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 18)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) (by simpa using log_nonneg_two_k7q2 18 (by norm_num)) (log_le_hi_k7q2 18 12 (by norm_num)); rw [hfh] at h; simpa using h⟩
lemma b2_19_k7q2 :
    (((24015847374057 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 19 ^ 2 / (19 : ℝ) ^ 2 ∧
      Real.log 19 ^ 2 / (19 : ℝ) ^ 2 ≤ (((24015847374115 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊(((Nat.log 2 19 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((19 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 19) / (((19 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 19)) ^ (2 * k + 1))))) ^ 2 * 10 ^ 15 / (((19 : ℕ) : ℚ)) ^ 2⌋ = (24015847374057 : ℤ) := by decide +kernel
  have hfh : ⌊(((Nat.log 2 19 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((19 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 19) / (((19 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 19)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) ^ 2 * 10 ^ 15 / (((19 : ℕ) : ℚ)) ^ 2⌋ = (24015847374115 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_sq_div_sq_le_k7q2 19 (by norm_num) (((Nat.log 2 19 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((19 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 19) / (((19 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 19)) ^ (2 * k + 1))))) (log_lo_le_k7q2 19 12 (by norm_num)) (by exact_mod_cast log_lo_nonneg_k7q2 19 12 (by omega)); rw [hfl] at h; simpa using h, by have h := log_sq_div_sq_le_plus1_k7q2 19 (by norm_num) (((Nat.log 2 19 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((19 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 19) / (((19 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 19)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) (by simpa using log_nonneg_two_k7q2 19 (by norm_num)) (log_le_hi_k7q2 19 12 (by norm_num)); rw [hfh] at h; simpa using h⟩
lemma b2_20_k7q2 :
    (((22436029637032 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 20 ^ 2 / (20 : ℝ) ^ 2 ∧
      Real.log 20 ^ 2 / (20 : ℝ) ^ 2 ≤ (((22436029637085 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊(((Nat.log 2 20 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((20 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 20) / (((20 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 20)) ^ (2 * k + 1))))) ^ 2 * 10 ^ 15 / (((20 : ℕ) : ℚ)) ^ 2⌋ = (22436029637032 : ℤ) := by decide +kernel
  have hfh : ⌊(((Nat.log 2 20 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((20 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 20) / (((20 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 20)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) ^ 2 * 10 ^ 15 / (((20 : ℕ) : ℚ)) ^ 2⌋ = (22436029637085 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_sq_div_sq_le_k7q2 20 (by norm_num) (((Nat.log 2 20 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((20 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 20) / (((20 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 20)) ^ (2 * k + 1))))) (log_lo_le_k7q2 20 12 (by norm_num)) (by exact_mod_cast log_lo_nonneg_k7q2 20 12 (by omega)); rw [hfl] at h; simpa using h, by have h := log_sq_div_sq_le_plus1_k7q2 20 (by norm_num) (((Nat.log 2 20 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((20 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 20) / (((20 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 20)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) (by simpa using log_nonneg_two_k7q2 20 (by norm_num)) (log_le_hi_k7q2 20 12 (by norm_num)); rw [hfh] at h; simpa using h⟩
lemma b2_21_k7q2 :
    (((21018405609526 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 21 ^ 2 / (21 : ℝ) ^ 2 ∧
      Real.log 21 ^ 2 / (21 : ℝ) ^ 2 ≤ (((21018405609575 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊(((Nat.log 2 21 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((21 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 21) / (((21 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 21)) ^ (2 * k + 1))))) ^ 2 * 10 ^ 15 / (((21 : ℕ) : ℚ)) ^ 2⌋ = (21018405609526 : ℤ) := by decide +kernel
  have hfh : ⌊(((Nat.log 2 21 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((21 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 21) / (((21 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 21)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) ^ 2 * 10 ^ 15 / (((21 : ℕ) : ℚ)) ^ 2⌋ = (21018405609575 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_sq_div_sq_le_k7q2 21 (by norm_num) (((Nat.log 2 21 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((21 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 21) / (((21 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 21)) ^ (2 * k + 1))))) (log_lo_le_k7q2 21 12 (by norm_num)) (by exact_mod_cast log_lo_nonneg_k7q2 21 12 (by omega)); rw [hfl] at h; simpa using h, by have h := log_sq_div_sq_le_plus1_k7q2 21 (by norm_num) (((Nat.log 2 21 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((21 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 21) / (((21 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 21)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) (by simpa using log_nonneg_two_k7q2 21 (by norm_num)) (log_le_hi_k7q2 21 12 (by norm_num)); rw [hfh] at h; simpa using h⟩
lemma b2_22_k7q2 :
    (((19740792248891 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 22 ^ 2 / (22 : ℝ) ^ 2 ∧
      Real.log 22 ^ 2 / (22 : ℝ) ^ 2 ≤ (((19740792248936 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊(((Nat.log 2 22 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((22 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 22) / (((22 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 22)) ^ (2 * k + 1))))) ^ 2 * 10 ^ 15 / (((22 : ℕ) : ℚ)) ^ 2⌋ = (19740792248891 : ℤ) := by decide +kernel
  have hfh : ⌊(((Nat.log 2 22 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((22 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 22) / (((22 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 22)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) ^ 2 * 10 ^ 15 / (((22 : ℕ) : ℚ)) ^ 2⌋ = (19740792248936 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_sq_div_sq_le_k7q2 22 (by norm_num) (((Nat.log 2 22 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((22 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 22) / (((22 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 22)) ^ (2 * k + 1))))) (log_lo_le_k7q2 22 12 (by norm_num)) (by exact_mod_cast log_lo_nonneg_k7q2 22 12 (by omega)); rw [hfl] at h; simpa using h, by have h := log_sq_div_sq_le_plus1_k7q2 22 (by norm_num) (((Nat.log 2 22 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((22 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 22) / (((22 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 22)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) (by simpa using log_nonneg_two_k7q2 22 (by norm_num)) (log_le_hi_k7q2 22 12 (by norm_num)); rw [hfh] at h; simpa using h⟩
lemma b2_23_k7q2 :
    (((18584733418005 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 23 ^ 2 / (23 : ℝ) ^ 2 ∧
      Real.log 23 ^ 2 / (23 : ℝ) ^ 2 ≤ (((18584733418047 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊(((Nat.log 2 23 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((23 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 23) / (((23 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 23)) ^ (2 * k + 1))))) ^ 2 * 10 ^ 15 / (((23 : ℕ) : ℚ)) ^ 2⌋ = (18584733418005 : ℤ) := by decide +kernel
  have hfh : ⌊(((Nat.log 2 23 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((23 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 23) / (((23 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 23)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) ^ 2 * 10 ^ 15 / (((23 : ℕ) : ℚ)) ^ 2⌋ = (18584733418047 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_sq_div_sq_le_k7q2 23 (by norm_num) (((Nat.log 2 23 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((23 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 23) / (((23 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 23)) ^ (2 * k + 1))))) (log_lo_le_k7q2 23 12 (by norm_num)) (by exact_mod_cast log_lo_nonneg_k7q2 23 12 (by omega)); rw [hfl] at h; simpa using h, by have h := log_sq_div_sq_le_plus1_k7q2 23 (by norm_num) (((Nat.log 2 23 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((23 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 23) / (((23 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 23)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) (by simpa using log_nonneg_two_k7q2 23 (by norm_num)) (log_le_hi_k7q2 23 12 (by norm_num)); rw [hfh] at h; simpa using h⟩
lemma b2_24_k7q2 :
    (((17534767619078 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 24 ^ 2 / (24 : ℝ) ^ 2 ∧
      Real.log 24 ^ 2 / (24 : ℝ) ^ 2 ≤ (((17534767619117 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊(((Nat.log 2 24 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((24 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 24) / (((24 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 24)) ^ (2 * k + 1))))) ^ 2 * 10 ^ 15 / (((24 : ℕ) : ℚ)) ^ 2⌋ = (17534767619078 : ℤ) := by decide +kernel
  have hfh : ⌊(((Nat.log 2 24 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((24 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 24) / (((24 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 24)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) ^ 2 * 10 ^ 15 / (((24 : ℕ) : ℚ)) ^ 2⌋ = (17534767619117 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_sq_div_sq_le_k7q2 24 (by norm_num) (((Nat.log 2 24 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((24 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 24) / (((24 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 24)) ^ (2 * k + 1))))) (log_lo_le_k7q2 24 12 (by norm_num)) (by exact_mod_cast log_lo_nonneg_k7q2 24 12 (by omega)); rw [hfl] at h; simpa using h, by have h := log_sq_div_sq_le_plus1_k7q2 24 (by norm_num) (((Nat.log 2 24 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((24 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 24) / (((24 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 24)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) (by simpa using log_nonneg_two_k7q2 24 (by norm_num)) (log_le_hi_k7q2 24 12 (by norm_num)); rw [hfh] at h; simpa using h⟩
lemma b2_25_k7q2 :
    (((16577858521473 : ℤ) : ℝ) / 10 ^ 15 ≤ Real.log 25 ^ 2 / (25 : ℝ) ^ 2 ∧
      Real.log 25 ^ 2 / (25 : ℝ) ^ 2 ≤ (((16577858521509 : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl : ⌊(((Nat.log 2 25 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((25 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 25) / (((25 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 25)) ^ (2 * k + 1))))) ^ 2 * 10 ^ 15 / (((25 : ℕ) : ℚ)) ^ 2⌋ = (16577858521473 : ℤ) := by decide +kernel
  have hfh : ⌊(((Nat.log 2 25 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((25 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 25) / (((25 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 25)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) ^ 2 * 10 ^ 15 / (((25 : ℕ) : ℚ)) ^ 2⌋ = (16577858521509 : ℤ) := by decide +kernel
  exact ⟨by have h := floor_log_sq_div_sq_le_k7q2 25 (by norm_num) (((Nat.log 2 25 : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((25 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 25) / (((25 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 25)) ^ (2 * k + 1))))) (log_lo_le_k7q2 25 12 (by norm_num)) (by exact_mod_cast log_lo_nonneg_k7q2 25 12 (by omega)); rw [hfl] at h; simpa using h, by have h := log_sq_div_sq_le_plus1_k7q2 25 (by norm_num) (((Nat.log 2 25 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((25 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 25) / (((25 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 25)) ^ (2 * k + 1))) + 3 * (1 / 3 : ℚ) ^ (2 * 12 + 1))) (by simpa using log_nonneg_two_k7q2 25 (by norm_num)) (log_le_hi_k7q2 25 12 (by norm_num)); rw [hfh] at h; simpa using h⟩
lemma iteratedDeriv_log2_div_sq_k7q2 (j : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv j (fun y : ℝ => Real.log y ^ 2 / y ^ 2) x =
      (-1 : ℝ) ^ j * ((j + 1).factorial : ℝ) *
        (Real.log x ^ 2 - 2 * (((harmonic (j + 1) : ℚ) : ℝ) - 1) * Real.log x +
          2 * (∑ i ∈ Finset.range j, (((harmonic (i + 1) : ℚ) : ℝ) - 1) / ((i : ℝ) + 2))) / x ^ (j + 2) := by
  induction j generalizing x with
  | zero =>
    simp only [iteratedDeriv_zero, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    have h1 : ((harmonic 1 : ℚ) : ℝ) = 1 := by norm_num [harmonic]
    rw [h1]
    norm_num
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv j (fun y : ℝ => Real.log y ^ 2 / y ^ 2) =ᶠ[nhds x]
        fun y : ℝ => (-1 : ℝ) ^ j * ((j + 1).factorial : ℝ) *
          (Real.log y ^ 2 - 2 * (((harmonic (j + 1) : ℚ) : ℝ) - 1) * Real.log y +
            2 * (∑ i ∈ Finset.range j, (((harmonic (i + 1) : ℚ) : ℝ) - 1) / ((i : ℝ) + 2))) /
          y ^ (j + 2) := by
      filter_upwards [eventually_gt_nhds hx] with y hy
      exact ih hy
    rw [heq.deriv_eq]
    set C : ℝ := (-1 : ℝ) ^ j * ((j + 1).factorial : ℝ) with hC
    set hh : ℝ := ((harmonic (j + 1) : ℚ) : ℝ) - 1 with hhh
    set gg : ℝ := (∑ i ∈ Finset.range j, (((harmonic (i + 1) : ℚ) : ℝ) - 1) / ((i : ℝ) + 2)) with hgg
    have hlog := Real.hasDerivAt_log hx.ne'
    have hpoly : HasDerivAt (fun y : ℝ => Real.log y ^ 2 - 2 * hh * Real.log y + 2 * gg)
        (2 * Real.log x / x - 2 * hh / x) x := by
      have h1 : HasDerivAt (fun y : ℝ => Real.log y ^ 2) (2 * Real.log x / x) x := by
        have hp := hlog.pow 2
        convert hp using 1
        field_simp; ring
      have h2 : HasDerivAt (fun y : ℝ => 2 * hh * Real.log y) (2 * hh / x) x := by
        have hp := hlog.const_mul (2 * hh)
        convert hp using 1
        field_simp; try ring
      exact (h1.sub h2).add_const (2 * gg)
    have hnum : HasDerivAt (fun y : ℝ => C * (Real.log y ^ 2 - 2 * hh * Real.log y + 2 * gg))
        (C * (2 * Real.log x / x - 2 * hh / x)) x := hpoly.const_mul C
    have hden : HasDerivAt (fun y : ℝ => y ^ (j + 2)) (((j : ℝ) + 2) * x ^ (j + 1)) x := by
      have h := hasDerivAt_pow (j + 2) x
      refine h.congr_deriv ?_
      have h1 : j + 2 - 1 = j + 1 := by omega
      rw [h1]; push_cast; try ring
    have hden0 : x ^ (j + 2) ≠ 0 := pow_ne_zero (j + 2) hx.ne'
    have hdiv := hnum.div hden hden0
    have hderiv_eq : deriv (fun y : ℝ => C * (Real.log y ^ 2 - 2 * hh * Real.log y + 2 * gg) / y ^ (j + 2)) x =
        deriv ((fun y : ℝ => C * (Real.log y ^ 2 - 2 * hh * Real.log y + 2 * gg)) / fun y : ℝ => y ^ (j + 2)) x := by
      congr 1
    rw [hderiv_eq, hdiv.deriv]
    have hc : ((harmonic (j + 2) : ℚ) : ℝ) = ((harmonic (j + 1) : ℚ) : ℝ) + 1 / ((j : ℝ) + 2) := by
      rw [show j + 2 = (j + 1) + 1 by omega, harmonic_succ]; push_cast; ring
    have hfac : ((j + 2).factorial : ℝ) = ((j : ℝ) + 2) * ((j + 1).factorial : ℝ) := by
      rw [show j + 2 = (j + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hsign : (-1 : ℝ) ^ (j + 1) = - (-1 : ℝ) ^ j := by rw [pow_succ]; ring
    have hsum_succ : (∑ i ∈ Finset.range (j + 1), (((harmonic (i + 1) : ℚ) : ℝ) - 1) / ((i : ℝ) + 2)) =
        (∑ i ∈ Finset.range j, (((harmonic (i + 1) : ℚ) : ℝ) - 1) / ((i : ℝ) + 2)) +
          (((harmonic (j + 1) : ℚ) : ℝ) - 1) / ((j : ℝ) + 2) := by
      rw [Finset.sum_range_succ]
    have hp2 : x ^ (j + 2) = x ^ (j + 1) * x := by rw [show j + 2 = (j + 1) + 1 by omega, pow_succ]
    have hp3 : x ^ (j + 3) = x ^ (j + 2) * x := by rw [show j + 3 = (j + 2) + 1 by omega, pow_succ]
    have hx1 : x ^ (j + 1) ≠ 0 := pow_ne_zero (j + 1) hx.ne'
    have hx2 : x ^ (j + 2) ≠ 0 := pow_ne_zero (j + 2) hx.ne'
    dsimp only [C, hh, gg]
    rw [hsign, hfac, hsum_succ, hc, show j + 1 + 2 = j + 3 by omega, hp3, hp2]
    field_simp
    ring
lemma differentiableAt_iteratedDeriv_log2_div_sq_k7q2 (j : ℕ) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (iteratedDeriv j (fun y : ℝ => Real.log y ^ 2 / y ^ 2)) x := by
  have heq : iteratedDeriv j (fun y : ℝ => Real.log y ^ 2 / y ^ 2) =ᶠ[nhds x]
      fun y : ℝ => (-1 : ℝ) ^ j * ((j + 1).factorial : ℝ) *
        (Real.log y ^ 2 - 2 * (((harmonic (j + 1) : ℚ) : ℝ) - 1) * Real.log y +
          2 * (∑ i ∈ Finset.range j, (((harmonic (i + 1) : ℚ) : ℝ) - 1) / ((i : ℝ) + 2))) /
        y ^ (j + 2) := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    exact iteratedDeriv_log2_div_sq_k7q2 j hy
  have hlog : DifferentiableAt ℝ Real.log x := (Real.hasDerivAt_log hx.ne').differentiableAt
  have h1 : DifferentiableAt ℝ (fun y : ℝ => Real.log y ^ 2) x := hlog.pow 2
  have h2 : DifferentiableAt ℝ (fun y : ℝ => 2 * (((harmonic (j + 1) : ℚ) : ℝ) - 1) * Real.log y) x :=
    hlog.const_mul _
  have h3 : DifferentiableAt ℝ (fun y : ℝ => Real.log y ^ 2 - 2 * (((harmonic (j + 1) : ℚ) : ℝ) - 1) * Real.log y +
      2 * (∑ i ∈ Finset.range j, (((harmonic (i + 1) : ℚ) : ℝ) - 1) / ((i : ℝ) + 2))) x :=
    (h1.sub h2).add_const _
  have h4 : DifferentiableAt ℝ (fun y : ℝ => (-1 : ℝ) ^ j * ((j + 1).factorial : ℝ) *
      (Real.log y ^ 2 - 2 * (((harmonic (j + 1) : ℚ) : ℝ) - 1) * Real.log y +
        2 * (∑ i ∈ Finset.range j, (((harmonic (i + 1) : ℚ) : ℝ) - 1) / ((i : ℝ) + 2)))) x :=
    h3.const_mul _
  have h5 : DifferentiableAt ℝ (fun y : ℝ => y ^ (j + 2)) x := (hasDerivAt_pow (j + 2) x).differentiableAt
  have hg : DifferentiableAt ℝ (fun y : ℝ => (-1 : ℝ) ^ j * ((j + 1).factorial : ℝ) *
      (Real.log y ^ 2 - 2 * (((harmonic (j + 1) : ℚ) : ℝ) - 1) * Real.log y +
        2 * (∑ i ∈ Finset.range j, (((harmonic (i + 1) : ℚ) : ℝ) - 1) / ((i : ℝ) + 2))) / y ^ (j + 2)) x :=
    h4.div h5 (pow_ne_zero _ hx.ne')
  exact hg.congr_of_eventuallyEq heq
lemma eta_pp_sign_k7q2 :
    ∀ j ≤ 9, ∀ x > 16, 0 ≤ (-1 : ℝ) ^ j * iteratedDeriv j (fun y : ℝ => Real.log y ^ 2 / y ^ 2) x := by
  intro j hj x hx
  have hx0 : 0 < x := by linarith
  have hL : (277 : ℝ) / 100 ≤ Real.log x := by
    have h2 := log_two_bounds16_k7q2.1
    have hlx : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
    have e : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    linarith
  have heq : (-1 : ℝ) ^ j * iteratedDeriv j (fun y : ℝ => Real.log y ^ 2 / y ^ 2) x =
      ((j + 1).factorial : ℝ) *
        (Real.log x ^ 2 - 2 * (((harmonic (j + 1) : ℚ) : ℝ) - 1) * Real.log x +
          2 * (∑ i ∈ Finset.range j, (((harmonic (i + 1) : ℚ) : ℝ) - 1) / ((i : ℝ) + 2))) / x ^ (j + 2) := by
    rw [iteratedDeriv_log2_div_sq_k7q2 j hx0]
    have hp : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
    have e : (-1 : ℝ) ^ j * ((-1 : ℝ) ^ j * ((j + 1).factorial : ℝ) *
        (Real.log x ^ 2 - 2 * (((harmonic (j + 1) : ℚ) : ℝ) - 1) * Real.log x +
          2 * (∑ i ∈ Finset.range j, (((harmonic (i + 1) : ℚ) : ℝ) - 1) / ((i : ℝ) + 2))) / x ^ (j + 2))
        = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) * (((j + 1).factorial : ℝ) *
          (Real.log x ^ 2 - 2 * (((harmonic (j + 1) : ℚ) : ℝ) - 1) * Real.log x +
            2 * (∑ i ∈ Finset.range j, (((harmonic (i + 1) : ℚ) : ℝ) - 1) / ((i : ℝ) + 2))) / x ^ (j + 2)) := by
      ring
    rw [e, hp, one_mul]
  rw [heq]
  apply div_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) (by positivity)
  interval_cases j <;>
    · norm_num [harmonic, Finset.sum_range_succ, Finset.sum_range_zero] at *
      nlinarith [hL]
lemma eta_pp_diff_k7q2 : ∀ j ≤ 9, ∀ x > 16,
    DifferentiableAt ℝ (iteratedDeriv j (fun y : ℝ => Real.log y ^ 2 / y ^ 2)) x := by
  intro j hj x hx
  exact differentiableAt_iteratedDeriv_log2_div_sq_k7q2 j (by linarith)
lemma eta_pp_bounds_k7q2 :
    ((-6448073876557421 : ℝ) / 128000000000000000) ≤
        ∑' n : ℕ, (-1 : ℝ) ^ n * (Real.log ((n : ℝ) + 1) ^ 2 / ((n : ℝ) + 1) ^ 2) ∧
      ∑' n : ℕ, (-1 : ℝ) ^ n * (Real.log ((n : ℝ) + 1) ^ 2 / ((n : ℝ) + 1) ^ 2) ≤
        ((-128961477091343 : ℝ) / 2560000000000000) := by
  set h2 : ℝ → ℝ := fun y : ℝ => Real.log y ^ 2 / y ^ 2 with hh2
  set b : ℕ → ℝ := fun n => Real.log ((n : ℝ) + 1) ^ 2 / ((n : ℝ) + 1) ^ 2 with hb
  set c : ℕ → ℝ := fun n => b (16 + n) with hc
  have hsumm : Summable b := by
    -- b n <= 16 (n+1)^(-3/2)
    have hps : Summable (fun n : ℕ => 16 * (((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)))) := by
      have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ (-(3 / 2 : ℝ)))) :=
        (Real.summable_nat_rpow).mpr (by norm_num)
      have h1 := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ (-(3 / 2 : ℝ)))) 1).mpr h0
      exact (by simpa [Nat.cast_add, Nat.cast_one] using h1.mul_left 16 : Summable (fun n : ℕ => 16 * ((n:ℝ) + 1) ^ (-(3/2:ℝ))))
    refine Summable.of_nonneg_of_le (f := fun n : ℕ => 16 * (((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)))) ?_ ?_ hps
    · intro n
      have hx : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact div_nonneg (sq_nonneg _) (by positivity)
    · intro n
      have hx : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hlog : Real.log ((n : ℝ) + 1) ≤ 4 * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) :=
        log_le_four_rpow_k7q2 _ hx
      have hlog2 : Real.log ((n : ℝ) + 1) ^ 2 ≤ 16 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
        have h1 : Real.log ((n : ℝ) + 1) ^ 2 ≤ (4 * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) ^ 2 := by
          have := pow_le_pow_left₀ (Real.log_nonneg (by linarith [hx])) hlog 2
          simpa using this
        have h2 : (4 * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) ^ 2 = 16 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast (((n : ℝ) + 1) ^ (1 / 4 : ℝ)) 2,
            ← Real.rpow_mul hx.le]
          norm_num
        linarith
      have hd : ((n : ℝ) + 1) ^ 2 ≥ ((n : ℝ) + 1) ^ ((2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
      calc Real.log ((n : ℝ) + 1) ^ 2 / ((n : ℝ) + 1) ^ 2
          ≤ (16 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) / ((n : ℝ) + 1) ^ 2 :=
            div_le_div_of_nonneg_right hlog2 (by positivity)
        _ = 16 * (((n : ℝ) + 1) ^ (1 / 2 : ℝ) / ((n : ℝ) + 1) ^ 2) := by ring
        _ = 16 * (((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
            rw [show ((n : ℝ) + 1) ^ 2 = ((n : ℝ) + 1) ^ ((2 : ℕ) : ℝ) from by rw [Real.rpow_natCast]]
            rw [div_eq_mul_inv, ← Real.rpow_neg hx.le, ← Real.rpow_add hx]
            norm_num
  have hA : Summable (fun n : ℕ => (-1 : ℝ) ^ n * b n) := by
    refine Summable.of_norm_bounded hsumm (fun n => ?_)
    have hbn : 0 ≤ b n := by
      have hx : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact div_nonneg (sq_nonneg _) (by positivity)
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs, abs_of_nonneg hbn]
  have hsplit := hA.sum_add_tsum_nat_add 16
  have hcsum : Summable c := by
    have h := (summable_nat_add_iff (f := b) 16).mpr hsumm
    exact h.congr (fun n => by simp only [c]; rw [add_comm])
  have hcval : ∀ n : ℕ, c n = h2 ((n : ℝ) + 17) := by
    intro n
    simp only [hc, hb, hh2]
    have e : ((16 + n : ℕ) : ℝ) + 1 = (n : ℝ) + 17 := by push_cast; ring
    rw [e]
  have hshift : (∑' n : ℕ, (-1 : ℝ) ^ n * b n)
      = (∑ n ∈ Finset.range 16, (-1 : ℝ) ^ n * b n) + ∑' n : ℕ, (-1 : ℝ) ^ n * c n := by
    rw [← hsplit]
    congr 1
    apply tsum_congr
    intro n
    simp only [hc]
    rw [show (-1 : ℝ) ^ (n + 16) = (-1 : ℝ) ^ n from by rw [pow_add]; norm_num]
    have e : n + 16 = 16 + n := by omega
    rw [e]; try ring_nf
  have heid := euler_identity_k7q2 c hcsum 8
  have hfd := fd_sign_antitone_k7q2 8 9 (by omega) h2 16 eta_pp_sign_k7q2 eta_pp_diff_k7q2
  set gfun : ℝ → ℝ := fun x => ∑ j ∈ Finset.range (8 + 1),
    (-1 : ℝ) ^ j * ((8 : ℕ).choose j : ℝ) * h2 (x + (j : ℝ)) with hgfun
  have hGseq : ∀ n : ℕ, (∑ j ∈ Finset.range (8 + 1),
      (-1 : ℝ) ^ j * ((8 : ℕ).choose j : ℝ) * c (n + j)) = gfun ((n : ℝ) + 17) := by
    intro n
    simp only [hgfun]
    apply Finset.sum_congr rfl
    intro j hj
    have hcj := hcval (n + j)
    have e : (((n : ℝ) + 17) + (j : ℝ)) = ((n + j : ℕ) : ℝ) + 17 := by push_cast; ring
    rw [e, ← hcj]
  have hG0 : gfun 17 = ∑ j ∈ Finset.range 9,
      (-1 : ℝ) ^ j * ((8 : ℕ).choose j : ℝ) * c j := by
    have h0 := hGseq 0
    have e : ((0 : ℕ) : ℝ) + 17 = (17 : ℝ) := by norm_num
    rw [e] at h0
    exact h0.symm
  have hGsumm : Summable (fun n : ℕ => ∑ j ∈ Finset.range (8 + 1),
      (-1 : ℝ) ^ j * ((8 : ℕ).choose j : ℝ) * c (n + j)) := summable_D_k7q2 c hcsum 8
  have hGsumm2 : Summable (fun n : ℕ => gfun ((n : ℝ) + 17)) :=
    hGsumm.congr (fun n => hGseq n)
  have hGanti : Antitone (fun n : ℕ => gfun ((n : ℝ) + 17)) := by
    intro a b hab
    have ha : (16 : ℝ) < (a : ℝ) + 17 := by linarith [Nat.cast_nonneg (α := ℝ) a]
    have hb : (16 : ℝ) < (b : ℝ) + 17 := by linarith [Nat.cast_nonneg (α := ℝ) b]
    have hle : (a : ℝ) + 17 ≤ (b : ℝ) + 17 := by
      have h : a + 17 ≤ b + 17 := by omega
      exact_mod_cast h
    exact hfd.2 ha hb hle
  have hTb := alt_bound_k7q2 (fun n : ℕ => gfun ((n : ℝ) + 17)) hGanti hGsumm2
  have hremlow : -(gfun 17) ≤ ∑' n : ℕ, (-1 : ℝ) ^ n * gfun ((n : ℝ) + 17) := by simpa using (abs_le.mp hTb).1
  have hremup : ∑' n : ℕ, (-1 : ℝ) ^ n * gfun ((n : ℝ) + 17) ≤ gfun 17 := by simpa using (abs_le.mp hTb).2
  have hbigg : (∑' n : ℕ, (-1 : ℝ) ^ n * b n)
      = (∑ n ∈ Finset.range 16, (-1 : ℝ) ^ n * b n)
        + (∑ k ∈ Finset.range 8, (1 / (2 : ℝ) ^ (k + 1)) *
            (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * ((k : ℕ).choose j : ℝ) * c j))
        + (1 / (2 : ℝ) ^ 8) * ∑' n : ℕ, (-1 : ℝ) ^ n * gfun ((n : ℝ) + 17) := by
    rw [hshift, heid]
    have hrr : (∑' n : ℕ, (-1 : ℝ) ^ n * ∑ j ∈ Finset.range (8 + 1),
        (-1 : ℝ) ^ j * ((8 : ℕ).choose j : ℝ) * c (n + j))
        = ∑' n : ℕ, (-1 : ℝ) ^ n * gfun ((n : ℝ) + 17) :=
      tsum_congr (fun n => by rw [hGseq n])
    rw [hrr]
    ring
  have hB0 : (∑ n ∈ Finset.range 16, (-1 : ℝ) ^ n * b n)
        + (∑ k ∈ Finset.range 8, (1 / (2 : ℝ) ^ (k + 1)) *
            (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * ((k : ℕ).choose j : ℝ) * c j))
        - (1 / (2 : ℝ) ^ 8) * gfun 17 ≥ ((-6448073876557421 : ℝ) / 128000000000000000) := by
    rw [hG0]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [hc]
    norm_num
    have hb0 : b 0 = 0 := by dsimp [b]; norm_num
    have hb1 : b 1 = Real.log 2 ^ 2 / (2 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb2 : b 2 = Real.log 3 ^ 2 / (3 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb3 : b 3 = Real.log 4 ^ 2 / (4 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb4 : b 4 = Real.log 5 ^ 2 / (5 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb5 : b 5 = Real.log 6 ^ 2 / (6 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb6 : b 6 = Real.log 7 ^ 2 / (7 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb7 : b 7 = Real.log 8 ^ 2 / (8 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb8 : b 8 = Real.log 9 ^ 2 / (9 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb9 : b 9 = Real.log 10 ^ 2 / (10 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb10 : b 10 = Real.log 11 ^ 2 / (11 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb11 : b 11 = Real.log 12 ^ 2 / (12 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb12 : b 12 = Real.log 13 ^ 2 / (13 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb13 : b 13 = Real.log 14 ^ 2 / (14 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb14 : b 14 = Real.log 15 ^ 2 / (15 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb15 : b 15 = Real.log 16 ^ 2 / (16 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb16 : b 16 = Real.log 17 ^ 2 / (17 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb17 : b 17 = Real.log 18 ^ 2 / (18 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb18 : b 18 = Real.log 19 ^ 2 / (19 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb19 : b 19 = Real.log 20 ^ 2 / (20 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb20 : b 20 = Real.log 21 ^ 2 / (21 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb21 : b 21 = Real.log 22 ^ 2 / (22 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb22 : b 22 = Real.log 23 ^ 2 / (23 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb23 : b 23 = Real.log 24 ^ 2 / (24 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb24 : b 24 = Real.log 25 ^ 2 / (25 : ℝ) ^ 2 := by dsimp [b]; norm_num
    simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15, hb16, hb17, hb18, hb19, hb20, hb21, hb22, hb23, hb24]
    push_cast
    norm_num [Nat.choose]
    linarith [b2_2_k7q2, b2_3_k7q2, b2_4_k7q2, b2_5_k7q2, b2_6_k7q2, b2_7_k7q2, b2_8_k7q2,
      b2_9_k7q2, b2_10_k7q2, b2_11_k7q2, b2_12_k7q2, b2_13_k7q2, b2_14_k7q2, b2_15_k7q2,
      b2_16_k7q2, b2_17_k7q2, b2_18_k7q2, b2_19_k7q2, b2_20_k7q2, b2_21_k7q2, b2_22_k7q2,
      b2_23_k7q2, b2_24_k7q2, b2_25_k7q2]
  have hB1 : (∑ n ∈ Finset.range 16, (-1 : ℝ) ^ n * b n)
        + (∑ k ∈ Finset.range 8, (1 / (2 : ℝ) ^ (k + 1)) *
            (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * ((k : ℕ).choose j : ℝ) * c j))
        + (1 / (2 : ℝ) ^ 8) * gfun 17 ≤ ((-128961477091343 : ℝ) / 2560000000000000) := by
    rw [hG0]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [hc]
    norm_num
    have hb0 : b 0 = 0 := by dsimp [b]; norm_num
    have hb1 : b 1 = Real.log 2 ^ 2 / (2 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb2 : b 2 = Real.log 3 ^ 2 / (3 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb3 : b 3 = Real.log 4 ^ 2 / (4 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb4 : b 4 = Real.log 5 ^ 2 / (5 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb5 : b 5 = Real.log 6 ^ 2 / (6 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb6 : b 6 = Real.log 7 ^ 2 / (7 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb7 : b 7 = Real.log 8 ^ 2 / (8 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb8 : b 8 = Real.log 9 ^ 2 / (9 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb9 : b 9 = Real.log 10 ^ 2 / (10 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb10 : b 10 = Real.log 11 ^ 2 / (11 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb11 : b 11 = Real.log 12 ^ 2 / (12 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb12 : b 12 = Real.log 13 ^ 2 / (13 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb13 : b 13 = Real.log 14 ^ 2 / (14 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb14 : b 14 = Real.log 15 ^ 2 / (15 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb15 : b 15 = Real.log 16 ^ 2 / (16 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb16 : b 16 = Real.log 17 ^ 2 / (17 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb17 : b 17 = Real.log 18 ^ 2 / (18 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb18 : b 18 = Real.log 19 ^ 2 / (19 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb19 : b 19 = Real.log 20 ^ 2 / (20 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb20 : b 20 = Real.log 21 ^ 2 / (21 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb21 : b 21 = Real.log 22 ^ 2 / (22 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb22 : b 22 = Real.log 23 ^ 2 / (23 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb23 : b 23 = Real.log 24 ^ 2 / (24 : ℝ) ^ 2 := by dsimp [b]; norm_num
    have hb24 : b 24 = Real.log 25 ^ 2 / (25 : ℝ) ^ 2 := by dsimp [b]; norm_num
    simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15, hb16, hb17, hb18, hb19, hb20, hb21, hb22, hb23, hb24]
    push_cast
    norm_num [Nat.choose]
    linarith [b2_2_k7q2, b2_3_k7q2, b2_4_k7q2, b2_5_k7q2, b2_6_k7q2, b2_7_k7q2, b2_8_k7q2,
      b2_9_k7q2, b2_10_k7q2, b2_11_k7q2, b2_12_k7q2, b2_13_k7q2, b2_14_k7q2, b2_15_k7q2,
      b2_16_k7q2, b2_17_k7q2, b2_18_k7q2, b2_19_k7q2, b2_20_k7q2, b2_21_k7q2, b2_22_k7q2,
      b2_23_k7q2, b2_24_k7q2, b2_25_k7q2]
  constructor
  · rw [hbigg]
    linarith [hremlow, hB0]
  · rw [hbigg]
    linarith [hremup, hB1]
end
end LeanLab.RieselVaughan1983.DecompF6381AuxK7q2

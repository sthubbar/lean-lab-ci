import LeanLab.Tolev2009.Decomp286aCore_k7q2
import LeanLab.Tolev2009.Decomp286aRemainders_k7q2

open Finset Real MeasureTheory
open LeanLab.PNTPort.BVMax LeanLab.Tolev2009.Displays14to16
open LeanLab.Tolev2009 LeanLab.Tolev2009.Faithful
open K7q2Proof.Decomp314a K7q2Proof.Progression346 K7q2Proof.ScalarEnvelope346
open LeanLab.Tolev2009.Dyadic K7q2Proof.Discrepancy346 LeanLab.HeathBrown1985


-- copied from Decomp346a.lean with namespace K7q2Proof.Decomp346a
/-
AI wrote this Lean code. Codex task346.
Binary Goldbach is open.
Source: Halupczok 2008 page 9, O1.
The scalar rectangular mean is OPEN. The exact assemblies are CONDITIONAL ON it.
-/

open Finset Real MeasureTheory

-- copied from Decomp346b.lean with namespace K7q2Proof.Decomp346b
/-
AI wrote this Lean code. Codex task346.
Binary Goldbach is open.
Source: Halupczok 2008 page 9 to 10, O2.
The scalar rectangular mean is OPEN. The exact assemblies are CONDITIONAL ON it.
-/

open Finset Real MeasureTheory
namespace K7q2Proof.Decomp346b
open LeanLab.Tolev2009 LeanLab.Tolev2009.Faithful
open K7q2Proof.Decomp314a K7q2Proof.Progression346
open K7q2Proof.ScalarEnvelope346
open K7q2Proof.Discrepancy346 LeanLab.HeathBrown1985

set_option maxHeartbeats 1000000

/-- `1 + log K` is nonnegative, including `K = 0`. -/
private theorem one_add_log_nat_nonneg_k7q2 (K : ℕ) : (0 : ℝ) ≤ 1 + Real.log K := by
  rcases Nat.eq_zero_or_pos K with h | h
  · simp [h]
  · have : (0 : ℝ) ≤ Real.log K := Real.log_natCast_nonneg K
    linarith

/-- Harmonic sums against `log`. -/
private theorem sum_Icc_inv_le_k7q2 (K : ℕ) :
    (∑ m ∈ Icc 1 K, ((m : ℝ))⁻¹) ≤ 1 + Real.log K := by
  have h : (harmonic K : ℝ) ≤ 1 + Real.log K := by
    have := harmonic_le_one_add_log K
    exact_mod_cast this
  calc (∑ m ∈ Icc 1 K, ((m : ℝ))⁻¹) = (harmonic K : ℝ) := by
        rw [harmonic_eq_sum_Icc]
        push_cast
        rfl
    _ ≤ _ := h

/-- The divisor count is at most `k / φ k`. -/
private theorem card_divisors_mul_totient_k7q2 (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) ≤ (k.totient : ℝ) * (k.divisors.card : ℝ) := by
  have hsum : (∑ d ∈ k.divisors, (d.totient : ℝ)) = (k : ℝ) := by
    have := Nat.sum_totient k
    exact_mod_cast this
  have hle : (∑ d ∈ k.divisors, (d.totient : ℝ)) ≤
      ∑ _d ∈ k.divisors, (k.totient : ℝ) := by
    refine Finset.sum_le_sum (fun d hd => ?_)
    have hdvd : d ∣ k := (Nat.mem_divisors.mp hd).1
    have hpos : 0 < k.totient := Nat.totient_pos.mpr hk
    have hdvd' : d.totient ∣ k.totient := Nat.totient_dvd_of_dvd hdvd
    have : d.totient ≤ k.totient := Nat.le_of_dvd hpos hdvd'
    exact_mod_cast this
  rw [hsum] at hle
  have hcardsum : (∑ _d ∈ k.divisors, (k.totient : ℝ)) =
      (k.totient : ℝ) * (k.divisors.card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hcardsum] at hle
  exact hle

/-- `1/φ k ≤ τ k / k`. -/
private theorem inv_totient_le_k7q2 (k : ℕ) (hk : 1 ≤ k) :
    ((k.totient : ℝ))⁻¹ ≤ (k.divisors.card : ℝ) / (k : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have ht0 : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.mpr hk
  rw [show ((k.totient : ℝ))⁻¹ = 1 / (k.totient : ℝ) by rw [one_div],
    div_le_div_iff₀ ht0 hk0, one_mul, mul_comm]
  exact card_divisors_mul_totient_k7q2 k hk

/-- A filtered reciprocal sum over a divisibility condition. -/
private theorem sum_filter_dvd_inv_k7q2 (m K : ℕ) (hm : 1 ≤ m) :
    (∑ k ∈ (Icc 1 K).filter (fun k => m ∣ k), ((k : ℝ))⁻¹) =
      ∑ j ∈ Icc 1 (K / m), ((m * j : ℕ) : ℝ)⁻¹ := by
  have hm0 : 0 < m := by omega
  have hset : (Icc 1 K).filter (fun k => m ∣ k) = (Icc 1 (K / m)).image (fun j => m * j) := by
    ext k
    constructor
    · intro hk
      obtain ⟨hkI, hdvd⟩ := Finset.mem_filter.mp hk
      obtain ⟨j, rfl⟩ := hdvd
      have hj1 : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with h | h
        · subst h; simp at hkI
        · exact h
      refine Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, ?_⟩, rfl⟩
      exact (Nat.le_div_iff_mul_le hm0).mpr (by rw [Nat.mul_comm]; exact (Finset.mem_Icc.mp hkI).2)
    · intro hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hmj : 1 ≤ m * j := by simpa using Nat.mul_le_mul hm hj1
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmj, ?_⟩, ⟨j, rfl⟩⟩
      calc m * j ≤ m * (K / m) := Nat.mul_le_mul_left m (Finset.mem_Icc.mp hj).2
        _ ≤ K := Nat.mul_div_le K m
  rw [hset, Finset.sum_image]
  intro a _ b _ hab
  exact Nat.mul_left_cancel hm0 hab

/-- `Σ_{k ≤ K} τ k / k ≪ log² K`. -/
private theorem sum_card_divisors_div_le_k7q2 (K : ℕ) :
    (∑ k ∈ Icc 1 K, (k.divisors.card : ℝ) / (k : ℝ)) ≤ (1 + Real.log K) ^ 2 := by
  have hpoint : ∀ k ∈ Icc 1 K, (k.divisors.card : ℝ) / (k : ℝ) =
      ∑ d ∈ Icc 1 K, if d ∣ k then ((k : ℝ))⁻¹ else 0 := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have kK : k ≤ K := (Finset.mem_Icc.mp hk).2
    have hkk : k ≠ 0 := by omega
    have hdiv : (Icc 1 K).filter (fun d => d ∣ k) = k.divisors := by
      ext d
      constructor
      · intro hd
        exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, hkk⟩
      · intro hd
        have hdk : d ∣ k := (Nat.mem_divisors.mp hd).1
        have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdk (by omega)
        have hdk' : d ≤ k := Nat.le_of_dvd (by omega) hdk
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, by omega⟩, hdk⟩
    have hfil : (∑ d ∈ Icc 1 K, if d ∣ k then ((k : ℝ))⁻¹ else 0) =
        ∑ d ∈ (Icc 1 K).filter (fun d => d ∣ k), ((k : ℝ))⁻¹ := (Finset.sum_filter _ _).symm
    rw [hfil, hdiv, div_eq_mul_inv, Finset.sum_const, nsmul_eq_mul]
  calc (∑ k ∈ Icc 1 K, (k.divisors.card : ℝ) / (k : ℝ))
      = ∑ k ∈ Icc 1 K, ∑ d ∈ Icc 1 K, if d ∣ k then ((k : ℝ))⁻¹ else 0 :=
        Finset.sum_congr rfl hpoint
    _ = ∑ d ∈ Icc 1 K, ∑ k ∈ Icc 1 K, if d ∣ k then ((k : ℝ))⁻¹ else 0 := Finset.sum_comm
    _ ≤ ∑ d ∈ Icc 1 K, ((d : ℝ))⁻¹ * (1 + Real.log K) := by
        refine Finset.sum_le_sum (fun d hd => ?_)
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
        rw [← Finset.sum_filter]
        calc (∑ k ∈ (Icc 1 K).filter (fun k => d ∣ k), ((k : ℝ))⁻¹)
            = ∑ j ∈ Icc 1 (K / d), ((d * j : ℕ) : ℝ)⁻¹ := sum_filter_dvd_inv_k7q2 d K hd1
          _ = ((d : ℝ))⁻¹ * ∑ j ∈ Icc 1 (K / d), ((j : ℝ))⁻¹ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [Nat.cast_mul, mul_inv]
          _ ≤ ((d : ℝ))⁻¹ * (1 + Real.log K) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rcases Nat.eq_zero_or_pos (K / d) with h0 | hpos
              · rw [h0]
                simp only [Finset.Icc_eq_empty_of_lt (by omega : (0 : ℕ) < 1), Finset.sum_empty]
                exact one_add_log_nat_nonneg_k7q2 K
              · have hle : ((K / d : ℕ) : ℝ) ≤ (K : ℝ) := by
                  exact_mod_cast Nat.div_le_self K d
                have hlog : Real.log ((K / d : ℕ) : ℝ) ≤ Real.log K :=
                  Real.log_le_log (by exact_mod_cast hpos) hle
                linarith [sum_Icc_inv_le_k7q2 (K / d)]
    _ = (∑ d ∈ Icc 1 K, ((d : ℝ))⁻¹) * (1 + Real.log K) := by rw [Finset.sum_mul]
    _ ≤ (1 + Real.log K) * (1 + Real.log K) := by
        refine mul_le_mul_of_nonneg_right (sum_Icc_inv_le_k7q2 K) ?_
        linarith [one_add_log_nat_nonneg_k7q2 K]
    _ = (1 + Real.log K) ^ 2 := by ring

/-- `Σ_{k ≤ K} 1/φ(k) ≪ log² K`. -/
private theorem sum_inv_totient_le_k7q2 (K : ℕ) :
    (∑ k ∈ Icc 1 K, ((k.totient : ℝ))⁻¹) ≤ (1 + Real.log K) ^ 2 := by
  refine (Finset.sum_le_sum (fun k hk => inv_totient_le_k7q2 k (Finset.mem_Icc.mp hk).1)).trans
    (sum_card_divisors_div_le_k7q2 K)

/-! ### The degree-two factorization of `scalarMean_k7q2 2` -/

/-- `scalarArc_k7q2 2` at a tripled index is the explicit three-term product. -/
private theorem scalarArc_two_k7q2 (Q : ℝ) (N q k1 k2 k3 : ℕ) :
    ((2 * Q / N) * (if 2 = 1 then (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (![k1, k2, k3] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k1, k2, k3] 0) q) then |thetaN z.1 (Nat.lcm (![k1, k2, k3] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k1, k2, k3] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k1, k2, k3] 1).totient)) * (((N : ℝ) * q / (![k1, k2, k3] 2).totient)) + (((N : ℝ) * q / (![k1, k2, k3] 0).totient)) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (![k1, k2, k3] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k1, k2, k3] 1) q) then |thetaN z.1 (Nat.lcm (![k1, k2, k3] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k1, k2, k3] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k1, k2, k3] 2).totient)) + (((N : ℝ) * q / (![k1, k2, k3] 0).totient)) * (((N : ℝ) * q / (![k1, k2, k3] 1).totient)) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (![k1, k2, k3] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k1, k2, k3] 2) q) then |thetaN z.1 (Nat.lcm (![k1, k2, k3] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k1, k2, k3] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if 2 = 2 then (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (![k1, k2, k3] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k1, k2, k3] 0) q) then |thetaN z.1 (Nat.lcm (![k1, k2, k3] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k1, k2, k3] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (![k1, k2, k3] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k1, k2, k3] 1) q) then |thetaN z.1 (Nat.lcm (![k1, k2, k3] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k1, k2, k3] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k1, k2, k3] 2).totient)) + (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (![k1, k2, k3] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k1, k2, k3] 0) q) then |thetaN z.1 (Nat.lcm (![k1, k2, k3] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k1, k2, k3] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k1, k2, k3] 1).totient)) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (![k1, k2, k3] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k1, k2, k3] 2) q) then |thetaN z.1 (Nat.lcm (![k1, k2, k3] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k1, k2, k3] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) + (((N : ℝ) * q / (![k1, k2, k3] 0).totient)) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (![k1, k2, k3] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k1, k2, k3] 1) q) then |thetaN z.1 (Nat.lcm (![k1, k2, k3] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k1, k2, k3] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (![k1, k2, k3] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k1, k2, k3] 2) q) then |thetaN z.1 (Nat.lcm (![k1, k2, k3] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k1, k2, k3] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if 2 = 3 then (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (![k1, k2, k3] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k1, k2, k3] 0) q) then |thetaN z.1 (Nat.lcm (![k1, k2, k3] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k1, k2, k3] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (![k1, k2, k3] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k1, k2, k3] 1) q) then |thetaN z.1 (Nat.lcm (![k1, k2, k3] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k1, k2, k3] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (![k1, k2, k3] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k1, k2, k3] 2) q) then |thetaN z.1 (Nat.lcm (![k1, k2, k3] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k1, k2, k3] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) else 0)) =
      (2 * Q / (N : ℝ)) *
        (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k1 q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k1 q) then |thetaN z.1 (Nat.lcm k1 q) z.2 - (z.1 : ℝ) / (Nat.lcm k1 q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)) * ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k2 q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k2 q) then |thetaN z.1 (Nat.lcm k2 q) z.2 - (z.1 : ℝ) / (Nat.lcm k2 q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)) * ((N : ℝ) * q / k3.totient) +
         ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k1 q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k1 q) then |thetaN z.1 (Nat.lcm k1 q) z.2 - (z.1 : ℝ) / (Nat.lcm k1 q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)) * ((N : ℝ) * q / k2.totient) * ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k3 q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k3 q) then |thetaN z.1 (Nat.lcm k3 q) z.2 - (z.1 : ℝ) / (Nat.lcm k3 q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)) +
         ((N : ℝ) * q / k1.totient) * ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k2 q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k2 q) then |thetaN z.1 (Nat.lcm k2 q) z.2 - (z.1 : ℝ) / (Nat.lcm k2 q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)) * ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k3 q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k3 q) then |thetaN z.1 (Nat.lcm k3 q) z.2 - (z.1 : ℝ) / (Nat.lcm k3 q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) := by
  simp only [ite_false, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_succ]
  rfl

/-- A product of three one-dimensional sums. -/
private theorem triple_factor_k7q2 {I1 I2 I3 : Finset ℕ} (f1 f2 f3 : ℕ → ℝ) :
    (∑ k1 ∈ I1, ∑ k2 ∈ I2, ∑ k3 ∈ I3, f1 k1 * f2 k2 * f3 k3)
      = (∑ k1 ∈ I1, f1 k1) * (∑ k2 ∈ I2, f2 k2) * (∑ k3 ∈ I3, f3 k3) := by
  have h1 : (∑ k1 ∈ I1, ∑ k2 ∈ I2, ∑ k3 ∈ I3, f1 k1 * f2 k2 * f3 k3)
      = ∑ k1 ∈ I1, ∑ k2 ∈ I2, (f1 k1 * f2 k2) * (∑ k3 ∈ I3, f3 k3) := by
    refine Finset.sum_congr rfl (fun k1 _ => Finset.sum_congr rfl (fun k2 _ => ?_))
    rw [Finset.mul_sum]
  have h2 : (∑ k1 ∈ I1, ∑ k2 ∈ I2, (f1 k1 * f2 k2) * (∑ k3 ∈ I3, f3 k3))
      = (∑ k1 ∈ I1, ∑ k2 ∈ I2, f1 k1 * f2 k2) * (∑ k3 ∈ I3, f3 k3) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k1 _ => ?_)
    rw [Finset.sum_mul]
  have h3 : (∑ k1 ∈ I1, ∑ k2 ∈ I2, f1 k1 * f2 k2)
      = (∑ k1 ∈ I1, f1 k1) * (∑ k2 ∈ I2, f2 k2) :=
    (Finset.sum_mul_sum _ _ _ _).symm
  rw [h1, h2, h3]

/-- Splitting a three-term summand at each of three sum levels. -/
private theorem sum3_add_k7q2 {I : Finset ℕ} (f g h : ℕ → ℝ) :
    (∑ x ∈ I, (f x + g x + h x)) = ∑ x ∈ I, f x + ∑ x ∈ I, g x + ∑ x ∈ I, h x := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]

/-- The degree-two positive polynomial as a sum of three products of sums. -/
private theorem triple_q_k7q2 {I1 I2 I3 : Finset ℕ} (d1 b2 : ℕ → ℝ) :
    (∑ k1 ∈ I1, ∑ k2 ∈ I2, ∑ k3 ∈ I3,
        (d1 k1 * d1 k2 * b2 k3 + d1 k1 * b2 k2 * d1 k3 + b2 k1 * d1 k2 * d1 k3))
      = (∑ k1 ∈ I1, d1 k1) * (∑ k2 ∈ I2, d1 k2) * (∑ k3 ∈ I3, b2 k3)
        + (∑ k1 ∈ I1, d1 k1) * (∑ k2 ∈ I2, b2 k2) * (∑ k3 ∈ I3, d1 k3)
        + (∑ k1 ∈ I1, b2 k1) * (∑ k2 ∈ I2, d1 k2) * (∑ k3 ∈ I3, d1 k3) := by
  simp only [sum3_add_k7q2]
  rw [triple_factor_k7q2, triple_factor_k7q2, triple_factor_k7q2]

/-- A constant pulls out of three `k`-sums. -/
private theorem sum_const_mul_three_k7q2 {I1 I2 I3 : Finset ℕ} (c : ℝ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ k1 ∈ I1, ∑ k2 ∈ I2, ∑ k3 ∈ I3, c * f k1 k2 k3)
      = c * ∑ k1 ∈ I1, ∑ k2 ∈ I2, ∑ k3 ∈ I3, f k1 k2 k3 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k1 _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k2 _ => ?_)
  rw [Finset.mul_sum]

/-- The `q`-sum moves outside three `k`-sums. -/
private theorem swap_four_k7q2 {I1 I2 I3 Iq : Finset ℕ} (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ k1 ∈ I1, ∑ k2 ∈ I2, ∑ k3 ∈ I3, ∑ q ∈ Iq, f k1 k2 k3 q)
      = ∑ q ∈ Iq, ∑ k1 ∈ I1, ∑ k2 ∈ I2, ∑ k3 ∈ I3, f k1 k2 k3 q := by
  have h3 : ∀ k1 k2, (∑ k3 ∈ I3, ∑ q ∈ Iq, f k1 k2 k3 q)
      = ∑ q ∈ Iq, ∑ k3 ∈ I3, f k1 k2 k3 q := fun _ _ => Finset.sum_comm
  have h2 : ∀ k1, (∑ k2 ∈ I2, ∑ q ∈ Iq, ∑ k3 ∈ I3, f k1 k2 k3 q)
      = ∑ q ∈ Iq, ∑ k2 ∈ I2, ∑ k3 ∈ I3, f k1 k2 k3 q := fun _ => Finset.sum_comm
  have h1 : (∑ k1 ∈ I1, ∑ q ∈ Iq, ∑ k2 ∈ I2, ∑ k3 ∈ I3, f k1 k2 k3 q)
      = ∑ q ∈ Iq, ∑ k1 ∈ I1, ∑ k2 ∈ I2, ∑ k3 ∈ I3, f k1 k2 k3 q := Finset.sum_comm
  calc (∑ k1 ∈ I1, ∑ k2 ∈ I2, ∑ k3 ∈ I3, ∑ q ∈ Iq, f k1 k2 k3 q)
      = ∑ k1 ∈ I1, ∑ k2 ∈ I2, ∑ q ∈ Iq, ∑ k3 ∈ I3, f k1 k2 k3 q := by simp only [h3]
    _ = ∑ k1 ∈ I1, ∑ q ∈ Iq, ∑ k2 ∈ I2, ∑ k3 ∈ I3, f k1 k2 k3 q := by simp only [h2]
    _ = _ := h1

/-- The exact degree-two rectangular sum, factorized into `q`-indexed products of
one-dimensional sums of the error and main profiles. -/
private theorem scalarMean_two_eq_k7q2 (A : ℝ) (N : ℕ) :
    (∑ k₁ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N),
    ∑ k₂ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N),
      ∑ k₃ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff3 (10 ^ 4 * A) N),
        (∑ q ∈ Icc 1 ⌊(Qof A N)⌋₊, ((2 * (Qof A N) / N) * (if 2 = 1 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if 2 = 2 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if 2 = 3 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) else 0)))) =
      (2 * Qof A N / (N : ℝ)) * ∑ q ∈ Icc 1 ⌊Qof A N⌋₊,
        (((∑ k ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N), ((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
            * (∑ k ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N), ((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
            * (∑ k ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff3 (10 ^ 4 * A) N), ((N : ℝ) * q / k.totient)))
          + ((∑ k ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N), ((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
            * (∑ k ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N), ((N : ℝ) * q / k.totient))
            * (∑ k ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff3 (10 ^ 4 * A) N), ((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))))
          + ((∑ k ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N), ((N : ℝ) * q / k.totient))
            * (∑ k ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N), ((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
            * (∑ k ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff3 (10 ^ 4 * A) N), ((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))))) := by
  set I1 : Finset ℕ := Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N) with hI1
  set I3 : Finset ℕ := Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff3 (10 ^ 4 * A) N) with hI3
  set Iq : Finset ℕ := Icc 1 ⌊Qof A N⌋₊ with hIq
  have hunfold : (∑ k₁ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N),
    ∑ k₂ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N),
      ∑ k₃ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff3 (10 ^ 4 * A) N),
        (∑ q ∈ Icc 1 ⌊(Qof A N)⌋₊, ((2 * (Qof A N) / N) * (if 2 = 1 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if 2 = 2 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if 2 = 3 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) else 0)))) = ∑ k1 ∈ I1, ∑ k2 ∈ I1, ∑ k3 ∈ I3, ∑ q ∈ Iq,
      ((2 * (Qof A N) / N) * (if 2 = 1 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k1, k2, k3] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k1, k2, k3] 0) q) then |thetaN z.1 (Nat.lcm (![k1, k2, k3] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k1, k2, k3] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k1, k2, k3] 1).totient)) * (((N : ℝ) * q / (![k1, k2, k3] 2).totient)) + (((N : ℝ) * q / (![k1, k2, k3] 0).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k1, k2, k3] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k1, k2, k3] 1) q) then |thetaN z.1 (Nat.lcm (![k1, k2, k3] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k1, k2, k3] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k1, k2, k3] 2).totient)) + (((N : ℝ) * q / (![k1, k2, k3] 0).totient)) * (((N : ℝ) * q / (![k1, k2, k3] 1).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k1, k2, k3] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k1, k2, k3] 2) q) then |thetaN z.1 (Nat.lcm (![k1, k2, k3] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k1, k2, k3] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if 2 = 2 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k1, k2, k3] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k1, k2, k3] 0) q) then |thetaN z.1 (Nat.lcm (![k1, k2, k3] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k1, k2, k3] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k1, k2, k3] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k1, k2, k3] 1) q) then |thetaN z.1 (Nat.lcm (![k1, k2, k3] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k1, k2, k3] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k1, k2, k3] 2).totient)) + (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k1, k2, k3] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k1, k2, k3] 0) q) then |thetaN z.1 (Nat.lcm (![k1, k2, k3] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k1, k2, k3] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k1, k2, k3] 1).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k1, k2, k3] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k1, k2, k3] 2) q) then |thetaN z.1 (Nat.lcm (![k1, k2, k3] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k1, k2, k3] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) + (((N : ℝ) * q / (![k1, k2, k3] 0).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k1, k2, k3] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k1, k2, k3] 1) q) then |thetaN z.1 (Nat.lcm (![k1, k2, k3] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k1, k2, k3] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k1, k2, k3] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k1, k2, k3] 2) q) then |thetaN z.1 (Nat.lcm (![k1, k2, k3] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k1, k2, k3] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if 2 = 3 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k1, k2, k3] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k1, k2, k3] 0) q) then |thetaN z.1 (Nat.lcm (![k1, k2, k3] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k1, k2, k3] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k1, k2, k3] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k1, k2, k3] 1) q) then |thetaN z.1 (Nat.lcm (![k1, k2, k3] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k1, k2, k3] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k1, k2, k3] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k1, k2, k3] 2) q) then |thetaN z.1 (Nat.lcm (![k1, k2, k3] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k1, k2, k3] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) else 0)) := by
    simp only [hI1, hI3, hIq]
  rw [hunfold, swap_four_k7q2]
  simp only [ite_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_succ]
  have hper : ∀ q ∈ Iq,
      (∑ k1 ∈ I1, ∑ k2 ∈ I1, ∑ k3 ∈ I3,
        (2 * Qof A N / (N : ℝ)) *
          (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (k1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k1) q) then |thetaN z.1 (Nat.lcm (k1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)) * ((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (k2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k2) q) then |thetaN z.1 (Nat.lcm (k2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)) *
              ((N : ℝ) * q / (k3).totient) +
            ((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (k1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k1) q) then |thetaN z.1 (Nat.lcm (k1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)) * ((N : ℝ) * q / (k2).totient) *
              ((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (k3) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k3) q) then |thetaN z.1 (Nat.lcm (k3) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k3) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)) +
            ((N : ℝ) * q / (k1).totient) * ((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (k2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k2) q) then |thetaN z.1 (Nat.lcm (k2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)) *
              ((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (k3) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k3) q) then |thetaN z.1 (Nat.lcm (k3) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k3) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))))
        = (2 * Qof A N / (N : ℝ)) *
          (((∑ k ∈ I1, ((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (∑ k ∈ I1, ((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
              * (∑ k ∈ I3, ((N : ℝ) * q / k.totient)))
            + ((∑ k ∈ I1, ((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (∑ k ∈ I1, ((N : ℝ) * q / k.totient))
              * (∑ k ∈ I3, ((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))))
            + ((∑ k ∈ I1, ((N : ℝ) * q / k.totient)) * (∑ k ∈ I1, ((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
              * (∑ k ∈ I3, ((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))))) := by
    intro q _
    rw [sum_const_mul_three_k7q2]
    congr 1
    exact triple_q_k7q2 (d1 := fun k => ((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
      (b2 := fun k => ((N : ℝ) * q / k.totient))
  exact (Finset.sum_congr rfl hper).trans (Finset.mul_sum _ _ _).symm


/-! ### The one-dimensional profile sums -/

/-- The error profile sums to a theta sum plus `K` copies of the log profile. -/
private theorem error_sum_eq_k7q2 (Q : ℝ) (N q K : ℕ) :
    (∑ k ∈ Icc 1 K, ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) =
      (1 + 2 * π) * Q *
        ((∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) +
          (K : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q)) := by
  skip
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
    Nat.add_sub_cancel]

/-- The main profile sums to `N q` times the reciprocal totient sum. -/
private theorem main_sum_eq_k7q2 (N q K : ℕ) :
    (∑ k ∈ Icc 1 K, ((N : ℝ) * q / k.totient))
      = (N : ℝ) * q * ∑ k ∈ Icc 1 K, ((k.totient : ℝ))⁻¹ := by
  skip
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [div_eq_mul_inv]

/-- The averaged squared theta discrepancy at `r = 2` of `product_lcm_average_k7q2`. -/
private theorem theta_sq_average_k7q2 (A : ℝ) (hA : 10 ^ 4 ≤ A) :
    ∃ C : ℝ, ∀ (N : ℕ), 3 ≤ N → 1 ≤ Real.log N → ∀ K : ℕ,
      K ≤ LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N →
        (∑ q ∈ Icc 1 ⌊Qof A N⌋₊,
            (∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) ^ 2 / (q : ℝ) ^ 2) ≤
          Hn ⌊Qof A N⌋₊ ^ 4 * (C * (N : ℝ) / Real.log N ^ (100 * A)) ^ 2 := by
  obtain ⟨C, hC⟩ := K7q2Proof.LcmAverage346.product_lcm_average_k7q2 A hA
  refine ⟨C, fun N hN hL K hK => ?_⟩
  have h := hC N hN hL 2 (by norm_num) (fun _ : Fin 2 => K) (fun _ => hK)
  simpa [Fin.prod_univ_two, Nat.reducePow, pow_two] using h

/-- `log N ≥ 1` at `N ≥ 3`. -/
private theorem one_le_log_k7q2 {N : ℕ} (hN : 3 ≤ N) : 1 ≤ Real.log N := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  linarith [Real.exp_one_lt_d9]

/-- The totient harmonic sum at the first cutoff. -/
private theorem Qof_rpow_eq_k7q2 (A : ℝ) (N : ℕ) : Qof A N = Real.log N ^ (20 * A) := rfl

/-- `Hn` at the first cutoff is at most `21 A log N`. -/
private theorem Hn_le_k7q2 (A : ℝ) (hA : 10 ^ 4 ≤ A) {N : ℕ} (hN : 3 ≤ N) :
    Hn ⌊Qof A N⌋₊ ≤ 21 * A * Real.log N := by
  have hL1 : 1 ≤ Real.log N := one_le_log_k7q2 hN
  have hL : 0 < Real.log N := by linarith
  have hA1 : (1 : ℝ) ≤ A := by linarith
  have hQpos : (0 : ℝ) < Qof A N := Real.rpow_pos_of_pos hL _
  have hQ1 : 1 ≤ Qof A N := Real.one_le_rpow hL1 (by linarith : (0 : ℝ) ≤ 20 * A)
  have hlogQ : Real.log (Qof A N) = 20 * A * Real.log (Real.log N) := by
    rw [Qof_rpow_eq_k7q2 A N, Real.log_rpow hL]
  have hlogL : Real.log (Real.log N) ≤ Real.log N := Real.log_le_self hL.le
  have hstep : Hn ⌊Qof A N⌋₊ ≤ 1 + Real.log (Qof A N) := by
    unfold Hn
    refine (sum_Icc_inv_le_k7q2 ⌊Qof A N⌋₊).trans ?_
    rcases Nat.eq_zero_or_pos ⌊Qof A N⌋₊ with h0 | hpos
    · rw [h0]
      simp only [Nat.cast_zero, Real.log_zero]
      have h0' : (0 : ℝ) ≤ Real.log (Qof A N) := Real.log_nonneg hQ1
      linarith
    · have hle : ((⌊Qof A N⌋₊ : ℕ) : ℝ) ≤ Qof A N := Nat.floor_le hQpos.le
      have hpos' : (0 : ℝ) < ((⌊Qof A N⌋₊ : ℕ) : ℝ) := by exact_mod_cast hpos
      have := Real.log_le_log hpos' hle
      linarith
  rw [hlogQ] at hstep
  nlinarith

/-- `log q ≤ 20 A log N` below the first cutoff. -/
private theorem log_q_le_k7q2 (A : ℝ) (hA : 10 ^ 4 ≤ A) {N q : ℕ} (hN : 3 ≤ N)
    (hq : (q : ℝ) ≤ Qof A N) :
    Real.log q ≤ 20 * A * Real.log N := by
  have hL1 : 1 ≤ Real.log N := one_le_log_k7q2 hN
  have hL : (0 : ℝ) < Real.log N := by linarith
  have h20 : (0 : ℝ) ≤ 20 * A := by linarith
  rcases Nat.eq_zero_or_pos q with h | h
  · subst h
    simp only [Nat.cast_zero, Real.log_zero]
    exact mul_nonneg h20 hL.le
  · have hq0 : (0 : ℝ) < q := by exact_mod_cast h
    have h1 : Real.log q ≤ Real.log (Qof A N) := Real.log_le_log hq0 hq
    have h2 : Real.log (Qof A N) = 20 * A * Real.log (Real.log N) := by
      rw [Qof_rpow_eq_k7q2 A N, Real.log_rpow hL]
    have h3 : Real.log (Real.log N) ≤ Real.log N := Real.log_le_self hL.le
    have h4 := mul_le_mul_of_nonneg_left h3 h20
    rw [h2] at h1
    linarith

/-- The logarithmic profile of one modulus. -/
private theorem c_q_le_k7q2 (A : ℝ) (hA : 10 ^ 4 ≤ A) {N q : ℕ} (hN : 3 ≤ N) (hq1 : 1 ≤ q)
    (hq : (q : ℝ) ≤ Qof A N) :
    (Real.log q / Real.log 2 * Real.log N) / q ≤ 40 * A * Real.log N ^ 2 / q := by
  have hL1 : 1 ≤ Real.log N := one_le_log_k7q2 hN
  have hL : (0 : ℝ) < Real.log N := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by nlinarith [Real.log_two_gt_d9]
  have hlogq := log_q_le_k7q2 A hA hN hq
  have hlq : (0 : ℝ) ≤ Real.log q := Real.log_natCast_nonneg q
  have hratio : Real.log q / Real.log 2 ≤ 2 * Real.log q := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < Real.log 2)]
    nlinarith
  have hA0 : (0 : ℝ) ≤ A := by linarith
  have hnum : Real.log q / Real.log 2 * Real.log N ≤ 40 * A * Real.log N ^ 2 := by
    have h2 : Real.log q / Real.log 2 * Real.log N ≤ 2 * Real.log q * Real.log N :=
      mul_le_mul_of_nonneg_right hratio hL.le
    have h3 : 2 * Real.log q * Real.log N ≤ 2 * (20 * A * Real.log N) * Real.log N := by
      have hL2 : (0 : ℝ) ≤ 2 * Real.log N := by linarith
      nlinarith [hlogq, hL2]
    nlinarith [h2, h3]
  rw [div_le_div_iff_of_pos_right hq0] at *
  exact hnum


/-! ### The rectangular bound -/

private theorem scalarMean_two_bound_k7q2 (A : ℝ) (hA : 10 ^ 4 ≤ A) {N : ℕ} (hN : 3 ≤ N) :
    (∑ k₁ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N),
    ∑ k₂ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N),
      ∑ k₃ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff3 (10 ^ 4 * A) N),
        (∑ q ∈ Icc 1 ⌊(Qof A N)⌋₊, ((2 * (Qof A N) / N) * (if 2 = 1 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if 2 = 2 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if 2 = 3 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) else 0)))) ≤ 12 * (1 + 2 * π) ^ 2 * (Qof A N) ^ 6
      * (∑ k ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N), ((k.totient : ℝ))⁻¹)
      * ((∑ q ∈ Icc 1 ⌊Qof A N⌋₊,
            (∑ k ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N), (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) ^ 2
              / (q : ℝ) ^ 2)
        + (LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N : ℝ) ^ 2 *
          ∑ q ∈ Icc 1 ⌊Qof A N⌋₊,
            ((Real.log q / Real.log 2 * Real.log N) / q) ^ 2 / (q : ℝ) ^ 2) := by
  set Q : ℝ := Qof A N with hQ
  set K : ℕ := LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N with hK
  set K3 : ℕ := LeanLab.Tolev2009.Dyadic.cutoff3 (10 ^ 4 * A) N with hK3
  set Iq : Finset ℕ := Icc 1 ⌊Q⌋₊ with hIq
  set SK : ℝ := ∑ k ∈ Icc 1 K, ((k.totient : ℝ))⁻¹ with hSK
  set Th : ℝ := ∑ q ∈ Iq,
    (∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) ^ 2 / (q : ℝ) ^ 2 with hTh
  set Cs : ℝ := ∑ q ∈ Iq,
    ((Real.log q / Real.log 2 * Real.log N) / q) ^ 2 / (q : ℝ) ^ 2 with hCs
  have hL1 : 1 ≤ Real.log N := one_le_log_k7q2 hN
  have hL0 : 0 < Real.log N := by linarith
  have hQ1 : 1 ≤ Q := by
    rw [hQ]; exact Real.one_le_rpow hL1 (by linarith : (0 : ℝ) ≤ 20 * A)
  have hQ0 : 0 < Q := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hK3K : K3 ≤ K := by
    rw [hK3, hK]
    exact K7q2Proof.Level346.third_cutoff_le_first_k7q2 _ N (by omega)
  have hmono : ∀ (F : ℕ → ℕ → ℝ), (∀ q k, 0 ≤ F q k) → ∀ q,
      (∑ k ∈ Icc 1 K3, F q k) ≤ (∑ k ∈ Icc 1 K, F q k) := by
    intro F hF q
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hK3K)
      (fun x _ _ => hF q x)
  have herr_nn : ∀ q k, 0 ≤ ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)) := fun q k => errorProfile_nonneg_k7q2 Q N q k hQ0.le
  have hmain_nn : ∀ q k : ℕ, 0 ≤ ((N : ℝ) * q / k.totient) := fun q k => mainProfile_nonneg_k7q2 N q k
  -- the factorized rectangular sum
  have hstep : (∑ k₁ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N),
    ∑ k₂ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N),
      ∑ k₃ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff3 (10 ^ 4 * A) N),
        (∑ q ∈ Icc 1 ⌊(Qof A N)⌋₊, ((2 * (Qof A N) / N) * (if 2 = 1 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if 2 = 2 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if 2 = 3 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) else 0)))) = (2 * Q / (N : ℝ)) * ∑ q ∈ Iq,
      ((∑ k ∈ Icc 1 K, ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (∑ k ∈ Icc 1 K, ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
          * (∑ k ∈ Icc 1 K3, ((N : ℝ) * q / k.totient))
        + (∑ k ∈ Icc 1 K, ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (∑ k ∈ Icc 1 K, ((N : ℝ) * q / k.totient))
          * (∑ k ∈ Icc 1 K3, ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
        + (∑ k ∈ Icc 1 K, ((N : ℝ) * q / k.totient)) * (∑ k ∈ Icc 1 K, ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
          * (∑ k ∈ Icc 1 K3, ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))) := by
    rw [scalarMean_two_eq_k7q2 A N]
  -- the pointwise three-term bound
  have hpt : ∀ q ∈ Iq,
      ((∑ k ∈ Icc 1 K, ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (∑ k ∈ Icc 1 K, ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
          * (∑ k ∈ Icc 1 K3, ((N : ℝ) * q / k.totient))
        + (∑ k ∈ Icc 1 K, ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (∑ k ∈ Icc 1 K, ((N : ℝ) * q / k.totient))
          * (∑ k ∈ Icc 1 K3, ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
        + (∑ k ∈ Icc 1 K, ((N : ℝ) * q / k.totient)) * (∑ k ∈ Icc 1 K, ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
          * (∑ k ∈ Icc 1 K3, ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))))
      ≤ 3 * ((1 + 2 * π) * Q *
            ((∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) +
              (K : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q))) ^ 2
          * ((N : ℝ) * q * SK) := by
    intro q hq
    have hD := error_sum_eq_k7q2 Q N q K
    have hB := main_sum_eq_k7q2 N q K
    have hD3 : (∑ k ∈ Icc 1 K3, ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) ≤
        (1 + 2 * π) * Q * ((∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) +
          (K : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q)) := by
      refine (hmono (fun q k => ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) herr_nn q).trans_eq ?_
      exact hD
    have hB3 : (∑ k ∈ Icc 1 K3, ((N : ℝ) * q / k.totient)) ≤ (N : ℝ) * q * SK := by
      refine (hmono (fun q k => ((N : ℝ) * q / k.totient)) hmain_nn q).trans_eq ?_
      exact hB
    have hDnn : 0 ≤ (1 + 2 * π) * Q * ((∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) +
        (K : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q)) := by
      have := hmono (fun q k => ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) herr_nn q
      rw [hD] at this
      exact (Finset.sum_nonneg (fun k _ => herr_nn q k)).trans this
    have hBnn : 0 ≤ (N : ℝ) * q * SK := by
      have := hmono (fun q k => ((N : ℝ) * q / k.totient)) hmain_nn q
      rw [hB] at this
      exact (Finset.sum_nonneg (fun k _ => hmain_nn q k)).trans this
    rw [hD, hB]
    have e1 : (1 + 2 * π) * Q * ((∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) +
          (K : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q)) *
        ((1 + 2 * π) * Q * ((∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) +
          (K : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q))) *
        (∑ k ∈ Icc 1 K3, ((N : ℝ) * q / k.totient)) ≤
      ((1 + 2 * π) * Q * ((∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) +
          (K : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q))) ^ 2 * ((N : ℝ) * q * SK) := by
      have h := mul_le_mul_of_nonneg_left hB3 (mul_nonneg hDnn hDnn)
      calc _ ≤ _ := h
        _ = _ := by ring
    have e2 : (1 + 2 * π) * Q * ((∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) +
          (K : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q)) * ((N : ℝ) * q * SK) *
        (∑ k ∈ Icc 1 K3, ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) ≤
      ((1 + 2 * π) * Q * ((∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) +
          (K : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q))) ^ 2 * ((N : ℝ) * q * SK) := by
      have h := mul_le_mul_of_nonneg_left hD3 (mul_nonneg hDnn hBnn)
      calc _ ≤ _ := h
        _ = _ := by ring
    have e3 : (N : ℝ) * q * SK * ((1 + 2 * π) * Q * ((∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) +
          (K : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q))) *
        (∑ k ∈ Icc 1 K3, ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) ≤
      ((1 + 2 * π) * Q * ((∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) +
          (K : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q))) ^ 2 * ((N : ℝ) * q * SK) := by
      have h := mul_le_mul_of_nonneg_left hD3 (mul_nonneg hBnn hDnn)
      calc _ ≤ _ := h
        _ = _ := by ring
    nlinarith [e1, e2, e3]
  -- sum the pointwise bound
  have hsum1 : (∑ q ∈ Iq,
      ((∑ k ∈ Icc 1 K, ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (∑ k ∈ Icc 1 K, ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
          * (∑ k ∈ Icc 1 K3, ((N : ℝ) * q / k.totient))
        + (∑ k ∈ Icc 1 K, ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (∑ k ∈ Icc 1 K, ((N : ℝ) * q / k.totient))
          * (∑ k ∈ Icc 1 K3, ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
        + (∑ k ∈ Icc 1 K, ((N : ℝ) * q / k.totient)) * (∑ k ∈ Icc 1 K, ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
          * (∑ k ∈ Icc 1 K3, ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))))
      ≤ ∑ q ∈ Iq, 3 * ((1 + 2 * π) * Q *
            ((∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) +
              (K : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q))) ^ 2
          * ((N : ℝ) * q * SK) := Finset.sum_le_sum hpt
  -- split the squared theta-plus-log bound
  have hsum2 : (∑ q ∈ Iq, 3 * ((1 + 2 * π) * Q *
          ((∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) +
            (K : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q))) ^ 2
        * ((N : ℝ) * q * SK))
      ≤ ∑ q ∈ Iq, 3 * (((1 + 2 * π) * Q) ^ 2 *
            (2 * ((∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) ^ 2 +
              ((K : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q)) ^ 2)))
          * ((N : ℝ) * q * SK) := by
    refine Finset.sum_le_sum (fun q hq => ?_)
    have hsplit : ((1 + 2 * π) * Q *
        ((∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) +
          (K : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q))) ^ 2
        ≤ ((1 + 2 * π) * Q) ^ 2 *
            (2 * ((∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) ^ 2 +
              ((K : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q)) ^ 2)) := by
      have h2 : ((∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) +
          (K : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q)) ^ 2 ≤
          2 * ((∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) ^ 2 +
            ((K : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q)) ^ 2) := by
        nlinarith [sq_nonneg ((∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) -
          (K : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q))]
      calc _ = ((1 + 2 * π) * Q) ^ 2 *
            ((∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) +
              (K : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q)) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left hsplit (by norm_num)
  -- pull the constants out
  have hsum3 : (∑ q ∈ Iq, 3 * (((1 + 2 * π) * Q) ^ 2 *
            (2 * ((∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) ^ 2 +
              ((K : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q)) ^ 2)))
          * ((N : ℝ) * q * SK))
      = 6 * ((1 + 2 * π) * Q) ^ 2 * (N : ℝ) * SK * ∑ q ∈ Iq,
          q * ((∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) ^ 2 +
              ((K : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q)) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    ring
  -- shift `q ≤ Q` into the denominator, theta part
  have hqQ : ∀ q ∈ Iq, (q : ℝ) ≤ Q := by
    intro q hq
    have h2 : (q : ℝ) ≤ ((⌊Q⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp hq).2
    exact h2.trans (Nat.floor_le hQ0.le)
  have hhalf1 : (∑ q ∈ Iq, q * (∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) ^ 2)
      ≤ Q ^ 3 * Th := by
    have hpt2 : ∀ q ∈ Iq, q * (∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) ^ 2
        ≤ Q ^ 3 * ((∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) ^ 2 / (q : ℝ) ^ 2) := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
      have hqQ' := hqQ q hq
      have hid : (q : ℝ) * (∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) ^ 2
          = (q : ℝ) ^ 3 * ((∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) ^ 2 / (q : ℝ) ^ 2) := by
        field_simp
      rw [hid]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hqQ' 3)
        (div_nonneg (sq_nonneg _) (by positivity))
    refine (Finset.sum_le_sum hpt2).trans ?_
    rw [← Finset.mul_sum, hTh]
  -- shift `q ≤ Q` into the denominator, log part
  have hhalf2 : (∑ q ∈ Iq, q * ((K : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q)) ^ 2)
      ≤ Q ^ 3 * ((K : ℝ) ^ 2 * Cs) := by
    have hpt2 : ∀ q ∈ Iq, q * ((K : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q)) ^ 2
        ≤ Q ^ 3 * (((K : ℝ) ^ 2 * ((Real.log q / Real.log 2 * Real.log N) / q) ^ 2)
          / (q : ℝ) ^ 2) := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
      have hqQ' := hqQ q hq
      have hid : (q : ℝ) * ((K : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q)) ^ 2
          = (q : ℝ) ^ 3 * (((K : ℝ) ^ 2 * ((Real.log q / Real.log 2 * Real.log N) / q) ^ 2)
            / (q : ℝ) ^ 2) := by
        field_simp
      rw [hid]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hqQ' 3)
        (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity))
    have hkey : (∑ i ∈ Iq, ((K : ℝ) ^ 2 *
          ((Real.log i / Real.log 2 * Real.log N) / i) ^ 2) / (i : ℝ) ^ 2)
        = (K : ℝ) ^ 2 * Cs := by
      rw [hCs, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    refine (Finset.sum_le_sum hpt2).trans ?_
    rw [← Finset.mul_sum, hkey]
  -- combine
  have hsum4 : (∑ q ∈ Iq,
        q * ((∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) ^ 2 +
              ((K : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q)) ^ 2))
      ≤ Q ^ 3 * (Th + (K : ℝ) ^ 2 * Cs) := by
    have hsplit : ∀ q ∈ Iq,
        q * ((∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) ^ 2 +
              ((K : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q)) ^ 2)
          = q * (∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) ^ 2 +
            q * ((K : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q)) ^ 2 := by
      intro q _; ring
    calc (∑ q ∈ Iq, q * ((∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) ^ 2 +
              ((K : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q)) ^ 2))
        = (∑ q ∈ Iq, q * (∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) ^ 2)
          + ∑ q ∈ Iq, q * ((K : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q)) ^ 2 := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun q hq => hsplit q hq)
      _ ≤ Q ^ 3 * Th + Q ^ 3 * ((K : ℝ) ^ 2 * Cs) := add_le_add hhalf1 hhalf2
      _ = Q ^ 3 * (Th + (K : ℝ) ^ 2 * Cs) := by ring
  calc (∑ k₁ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N),
    ∑ k₂ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N),
      ∑ k₃ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff3 (10 ^ 4 * A) N),
        (∑ q ∈ Icc 1 ⌊(Qof A N)⌋₊, ((2 * (Qof A N) / N) * (if 2 = 1 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if 2 = 2 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if 2 = 3 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) else 0))))
      = (2 * Q / (N : ℝ)) * ∑ q ∈ Iq,
        ((∑ k ∈ Icc 1 K, ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (∑ k ∈ Icc 1 K, ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
            * (∑ k ∈ Icc 1 K3, ((N : ℝ) * q / k.totient))
          + (∑ k ∈ Icc 1 K, ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (∑ k ∈ Icc 1 K, ((N : ℝ) * q / k.totient))
            * (∑ k ∈ Icc 1 K3, ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
          + (∑ k ∈ Icc 1 K, ((N : ℝ) * q / k.totient)) * (∑ k ∈ Icc 1 K, ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
            * (∑ k ∈ Icc 1 K3, ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))) := hstep
    _ ≤ (2 * Q / (N : ℝ)) * (∑ q ∈ Iq, 3 * ((1 + 2 * π) * Q *
            ((∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) +
              (K : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q))) ^ 2
          * ((N : ℝ) * q * SK)) := by
        refine mul_le_mul_of_nonneg_left hsum1 ?_
        positivity
    _ ≤ (2 * Q / (N : ℝ)) * (∑ q ∈ Iq, 3 * (((1 + 2 * π) * Q) ^ 2 *
            (2 * ((∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) ^ 2 +
              ((K : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q)) ^ 2)))
          * ((N : ℝ) * q * SK)) := by
        refine mul_le_mul_of_nonneg_left hsum2 ?_
        positivity
    _ = (2 * Q / (N : ℝ)) * (6 * ((1 + 2 * π) * Q) ^ 2 * (N : ℝ) * SK *
          ∑ q ∈ Iq, q * ((∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) ^ 2 +
              ((K : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q)) ^ 2)) := by
        rw [hsum3]
    _ ≤ (2 * Q / (N : ℝ)) * (6 * ((1 + 2 * π) * Q) ^ 2 * (N : ℝ) * SK *
          (Q ^ 3 * (Th + (K : ℝ) ^ 2 * Cs))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine mul_le_mul_of_nonneg_left hsum4 (by positivity)
    _ = 12 * (1 + 2 * π) ^ 2 * Q ^ 6 * SK * (Th + (K : ℝ) ^ 2 * Cs) := by
        field_simp
        ring


/-- Four `rpow` factors multiply, and the exponent comparison is enough. -/
private theorem rpow_prod_four_k7q2 {x : ℝ} (hx : 1 ≤ x) {a b c d e : ℝ} (h : a + b + c + d ≤ e) :
    x ^ a * x ^ b * x ^ c * x ^ d ≤ x ^ e := by
  have hx0 : 0 < x := by linarith
  have e1 : x ^ a * x ^ b = x ^ (a + b) := (Real.rpow_add hx0 a b).symm
  have e2 : x ^ (a + b) * x ^ c = x ^ (a + b + c) := (Real.rpow_add hx0 (a + b) c).symm
  have e3 : x ^ (a + b + c) * x ^ d = x ^ (a + b + c + d) :=
    (Real.rpow_add hx0 (a + b + c) d).symm
  calc x ^ a * x ^ b * x ^ c * x ^ d = x ^ (a + b + c + d) := by rw [e1, e2, e3]
    _ ≤ x ^ e := Real.rpow_le_rpow_of_exponent_le hx (by linarith)

/-- `(log N)^{20 A}` raised to a natural power. -/
private theorem rpow_pow_local_k7q2 {x : ℝ} (hx : 0 ≤ x) (a : ℝ) (n : ℕ) : (x ^ a) ^ n = x ^ (n * a) := by
  rw [← Real.rpow_natCast (x ^ a) n, ← Real.rpow_mul hx]
  congr 1
  ring

/-- Five `rpow` factors multiply to a single one. -/
private theorem rpow_prod_five_k7q2 {x : ℝ} (hx : 0 < x) {a b c d e : ℝ} :
    x ^ a * x ^ b * x ^ c * x ^ d * x ^ e = x ^ (a + b + c + d + e) := by
  have e1 : x ^ a * x ^ b = x ^ (a + b) := (Real.rpow_add hx a b).symm
  have e2 : x ^ (a + b) * x ^ c = x ^ (a + b + c) := (Real.rpow_add hx (a + b) c).symm
  have e3 : x ^ (a + b + c) * x ^ d = x ^ (a + b + c + d) :=
    (Real.rpow_add hx (a + b + c) d).symm
  have e4 : x ^ (a + b + c + d) * x ^ e = x ^ (a + b + c + d + e) :=
    (Real.rpow_add hx (a + b + c + d) e).symm
  calc x ^ a * x ^ b * x ^ c * x ^ d * x ^ e = x ^ (a + b + c + d + e) := by rw [e1, e2, e3, e4]

private theorem quadratic_scalar_mean_proof_k7q2 :
    ∀ A : ℝ, 10 ^ 4 ≤ A → ∃ C N₀ : ℝ, ∀ N : ℕ, Odd N → N₀ ≤ N →
      (∑ k₁ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N),
    ∑ k₂ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N),
      ∑ k₃ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff3 (10 ^ 4 * A) N),
        (∑ q ∈ Icc 1 ⌊(Qof A N)⌋₊, ((2 * (Qof A N) / N) * (if 2 = 1 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if 2 = 2 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if 2 = 3 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) else 0)))) ≤ C * (N : ℝ) ^ 2 * Real.log N ^ (-A) := by
  intro A hA
  obtain ⟨Cθ, hCθ⟩ := theta_sq_average_k7q2 A hA
  refine ⟨96 * (1 + 2 * π) ^ 2 * ((21 * A) ^ 4 * (Cθ ^ 2 + 1) + (40 * A) ^ 2), 3,
    fun N _ hN => ?_⟩
  have hN3 : 3 ≤ N := by exact_mod_cast hN
  set L : ℝ := Real.log N with hL
  set Q : ℝ := Qof A N with hQ
  set K : ℕ := LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N with hK
  have hL1 : 1 ≤ L := by rw [hL]; exact one_le_log_k7q2 hN3
  have hL0 : 0 < L := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hQ1 : 1 ≤ Q := by
    rw [hQ]; exact Real.one_le_rpow hL1 (by linarith : (0 : ℝ) ≤ 20 * A)
  have hQ0 : 0 < Q := by linarith
  have hSK : (∑ k ∈ Icc 1 K, ((k.totient : ℝ))⁻¹) ≤ (1 + L) ^ 2 := by
    rw [hL]
    refine (sum_inv_totient_le_k7q2 K).trans ?_
    have hLN : 1 ≤ Real.log N := by rw [← hL]; exact hL1
    have hKN : K ≤ N := by
      rw [hK]
      exact LeanLab.Tolev2009.Dyadic.cutoff_le (10 ^ 4 * A) N (by positivity) hLN
    have hKle : ((K : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hKN
    have hlog : Real.log K ≤ Real.log N := by
      rcases Nat.eq_zero_or_pos K with h0 | hpos
      · rw [h0]
        simp only [Nat.cast_zero, Real.log_zero]
        exact Real.log_natCast_nonneg N
      · exact Real.log_le_log (Nat.cast_pos.mpr hpos) hKle
    have h1 : (1 + Real.log K) ^ 2 ≤ (1 + Real.log N) ^ 2 := by
      have h0 := one_add_log_nat_nonneg_k7q2 K
      have h2 : 1 + Real.log K ≤ 1 + Real.log N := by linarith
      nlinarith
    exact h1
  have hTh : (∑ q ∈ Icc 1 ⌊Q⌋₊,
        (∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) ^ 2 / (q : ℝ) ^ 2)
      ≤ (Hn ⌊Q⌋₊) ^ 4 * (Cθ * (N : ℝ) * L ^ (-(100 * A))) ^ 2 := by
    have h := hCθ N hN3 hL1 K (le_of_eq hK)
    have hconv : Cθ * (N : ℝ) / Real.log N ^ (100 * A) =
        Cθ * (N : ℝ) * L ^ (-(100 * A)) := by
      rw [hL, Real.rpow_neg hL0.le, div_eq_mul_inv]
    rw [hconv] at h
    exact h
  have hHn : (Hn ⌊Q⌋₊) ^ 4 ≤ (21 * A) ^ 4 * L ^ 4 := by
    have h1 : Hn ⌊Q⌋₊ ≤ 21 * A * L := by
      rw [hL, hQ]
      exact Hn_le_k7q2 A hA hN3
    have h2 : (0 : ℝ) ≤ Hn ⌊Q⌋₊ := Hn_nonneg _
    have h3 : Hn ⌊Q⌋₊ ^ 4 ≤ (21 * A * L) ^ 4 := pow_le_pow_left₀ h2 h1 4
    calc Hn ⌊Q⌋₊ ^ 4 ≤ (21 * A * L) ^ 4 := h3
      _ = (21 * A) ^ 4 * L ^ 4 := by ring
  have hCs : (∑ q ∈ Icc 1 ⌊Q⌋₊,
        ((Real.log q / Real.log 2 * Real.log N) / q) ^ 2 / (q : ℝ) ^ 2)
      ≤ Q * (40 * A * L ^ 2) ^ 2 := by
    have hpt : ∀ q ∈ Icc 1 ⌊Q⌋₊,
        ((Real.log q / Real.log 2 * Real.log N) / q) ^ 2 / (q : ℝ) ^ 2
          ≤ (40 * A * L ^ 2) ^ 2 := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
      have hqQ : (q : ℝ) ≤ Q := by
        have h2 : (q : ℝ) ≤ ((⌊Q⌋₊ : ℕ) : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp hq).2
        exact h2.trans (Nat.floor_le hQ0.le)
      have hc := c_q_le_k7q2 A hA hN3 hq1 hqQ
      have hlog2 : (0 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hc0 : 0 ≤ (Real.log q / Real.log 2 * Real.log N) / q :=
        div_nonneg (mul_nonneg (div_nonneg (Real.log_natCast_nonneg q) hlog2.le) hL0.le) hq0.le
      have hY : (0 : ℝ) ≤ 40 * A * L ^ 2 := by positivity
      have hq1' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      calc ((Real.log q / Real.log 2 * Real.log N) / q) ^ 2 / (q : ℝ) ^ 2
          ≤ ((40 * A * L ^ 2) / q) ^ 2 / (q : ℝ) ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact pow_le_pow_left₀ hc0 hc 2
        _ = (40 * A * L ^ 2) ^ 2 / (q : ℝ) ^ 4 := by
            rw [div_pow]
            ring
        _ ≤ (40 * A * L ^ 2) ^ 2 := by
            rw [div_le_iff₀ (by positivity)]
            have hq4 : (1 : ℝ) ≤ (q : ℝ) ^ 4 := by
              simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hq1' 4
            nlinarith [hY, hq4, sq_nonneg (40 * A * L ^ 2)]
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : ((⌊Q⌋₊ + 1 - 1 : ℕ) : ℝ) ≤ Q := by
      have h1 : ⌊Q⌋₊ + 1 - 1 = ⌊Q⌋₊ := by omega
      rw [h1]
      exact Nat.floor_le hQ0.le
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hK2 : (K : ℝ) ^ 2 ≤ (N : ℝ) * L ^ (-(2 * (10 ^ 4) * A)) := by
    have hKle : (K : ℝ) ≤ Real.sqrt N * Real.log N ^ (-(10 ^ 4 * A)) := by
      rw [hK]
      exact Nat.floor_le (by positivity)
    have hsq : (K : ℝ) ^ 2 ≤ (Real.sqrt N * Real.log N ^ (-(10 ^ 4 * A))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hKle 2
    have hid : (Real.sqrt N * Real.log N ^ (-(10 ^ 4 * A))) ^ 2
        = (N : ℝ) * L ^ (-(2 * (10 ^ 4) * A)) := by
      rw [mul_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ N), hL,
        rpow_pow_local_k7q2 hL0.le,
        show ((2 : ℕ) : ℝ) * (-(10 ^ 4 * A)) = -(2 * (10 ^ 4) * A) from by ring]
    rw [hid] at hsq
    exact hsq
  have hQ6 : Q ^ 6 = L ^ (120 * A) := by
    rw [hQ, hL, Qof_rpow_eq_k7q2, rpow_pow_local_k7q2 hL0.le]
    congr 1
    ring
  have hQ20 : Q = L ^ (20 * A) := by rw [hQ, hL, Qof_rpow_eq_k7q2]
  have h1L : (1 + L) ^ 2 ≤ 4 * L ^ 2 := by nlinarith
  have hC2 : (Cθ * (N : ℝ) * L ^ (-(100 * A))) ^ 2 = Cθ ^ 2 * (N : ℝ) ^ 2 * L ^ (-(200 * A)) := by
    rw [mul_pow, mul_pow, rpow_pow_local_k7q2 hL0.le]
    congr 1
    push_cast
    ring
  have hM : Cθ ^ 2 ≤ Cθ ^ 2 + 1 := by linarith
  have hSKnn : (0 : ℝ) ≤ ∑ k ∈ Icc 1 K, ((k.totient : ℝ))⁻¹ :=
    Finset.sum_nonneg (fun k _ => by positivity)
  have hHnNN : (0 : ℝ) ≤ Hn ⌊Q⌋₊ ^ 4 := by positivity
  have hThnn : (0 : ℝ) ≤ (∑ q ∈ Icc 1 ⌊Q⌋₊,
      (∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) ^ 2 / (q : ℝ) ^ 2) :=
    Finset.sum_nonneg (fun q _ => by positivity)
  have hCsnn : (0 : ℝ) ≤ (∑ q ∈ Icc 1 ⌊Q⌋₊,
      ((Real.log q / Real.log 2 * Real.log N) / q) ^ 2 / (q : ℝ) ^ 2) :=
    Finset.sum_nonneg (fun q _ => by positivity)
  -- piece 1: the averaged theta square
  have hP1 : 12 * (1 + 2 * π) ^ 2 * Q ^ 6 *
        (∑ k ∈ Icc 1 K, ((k.totient : ℝ))⁻¹) *
        ((Hn ⌊Q⌋₊) ^ 4 * (Cθ * (N : ℝ) * L ^ (-(100 * A))) ^ 2)
      ≤ 48 * (1 + 2 * π) ^ 2 * ((21 * A) ^ 4 * (Cθ ^ 2 + 1) + (40 * A) ^ 2) *
        (N : ℝ) ^ 2 * L ^ (-A) := by
    have hcore : L ^ (120 * A) * L ^ 2 * L ^ 4 * L ^ (-(200 * A)) ≤ L ^ (-A) := by
      rw [show L ^ (2 : ℕ) = L ^ ((2 : ℕ) : ℝ) from (Real.rpow_natCast L 2).symm,
        show L ^ (4 : ℕ) = L ^ ((4 : ℕ) : ℝ) from (Real.rpow_natCast L 4).symm]
      refine rpow_prod_four_k7q2 (x := L) hL1 (a := 120 * A) (b := (2 : ℕ)) (c := (4 : ℕ))
        (d := -(200 * A)) (e := -A) ?_
      push_cast
      nlinarith
    have hstep : 12 * (1 + 2 * π) ^ 2 * Q ^ 6 *
          (∑ k ∈ Icc 1 K, ((k.totient : ℝ))⁻¹) *
          ((Hn ⌊Q⌋₊) ^ 4 * (Cθ * (N : ℝ) * L ^ (-(100 * A))) ^ 2)
        ≤ 48 * (1 + 2 * π) ^ 2 * (21 * A) ^ 4 * Cθ ^ 2 * (N : ℝ) ^ 2 *
          (L ^ (120 * A) * L ^ 2 * L ^ 4 * L ^ (-(200 * A))) := by
      rw [hQ6, hC2]
      have h1 : (∑ k ∈ Icc 1 K, ((k.totient : ℝ))⁻¹) ≤ (1 + L) ^ 2 := hSK
      have h2 : Hn ⌊Q⌋₊ ^ 4 ≤ (21 * A) ^ 4 * L ^ 4 := hHn
      have h3 : (1 + L) ^ 2 ≤ 4 * L ^ 2 := h1L
      have hC2nn : (0 : ℝ) ≤ Cθ ^ 2 * (N : ℝ) ^ 2 * L ^ (-(200 * A)) := by positivity
      have hb1 : (∑ k ∈ Icc 1 K, ((k.totient : ℝ))⁻¹) ≤ 4 * L ^ 2 := h1.trans h3
      have hb2 : Hn ⌊Q⌋₊ ^ 4 * (Cθ ^ 2 * (N : ℝ) ^ 2 * L ^ (-(200 * A)))
          ≤ ((21 * A) ^ 4 * L ^ 4) * (Cθ ^ 2 * (N : ℝ) ^ 2 * L ^ (-(200 * A))) :=
        mul_le_mul_of_nonneg_right h2 hC2nn
      have e0 : 12 * (1 + 2 * π) ^ 2 * L ^ (120 * A) *
            (∑ k ∈ Icc 1 K, ((k.totient : ℝ))⁻¹) *
            (Hn ⌊Q⌋₊ ^ 4 * (Cθ ^ 2 * (N : ℝ) ^ 2 * L ^ (-(200 * A))))
          ≤ 12 * (1 + 2 * π) ^ 2 * L ^ (120 * A) * (4 * L ^ 2) *
            ((21 * A) ^ 4 * L ^ 4 * (Cθ ^ 2 * (N : ℝ) ^ 2 * L ^ (-(200 * A)))) := by
        calc 12 * (1 + 2 * π) ^ 2 * L ^ (120 * A) *
              (∑ k ∈ Icc 1 K, ((k.totient : ℝ))⁻¹) *
              (Hn ⌊Q⌋₊ ^ 4 * (Cθ ^ 2 * (N : ℝ) ^ 2 * L ^ (-(200 * A))))
            ≤ 12 * (1 + 2 * π) ^ 2 * L ^ (120 * A) *
              (4 * L ^ 2) *
              (((21 * A) ^ 4 * L ^ 4) * (Cθ ^ 2 * (N : ℝ) ^ 2 * L ^ (-(200 * A)))) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hb1 (by positivity)) hb2
                (by positivity) (by positivity)
          _ = 12 * (1 + 2 * π) ^ 2 * L ^ (120 * A) * (4 * L ^ 2) *
              ((21 * A) ^ 4 * L ^ 4 * (Cθ ^ 2 * (N : ℝ) ^ 2 * L ^ (-(200 * A)))) := by ring
      refine e0.trans ?_
      have hid : 12 * (1 + 2 * π) ^ 2 * L ^ (120 * A) * (4 * L ^ 2) *
            ((21 * A) ^ 4 * L ^ 4 * (Cθ ^ 2 * (N : ℝ) ^ 2 * L ^ (-(200 * A))))
          = (48 * (1 + 2 * π) ^ 2 * (21 * A) ^ 4 * Cθ ^ 2 * (N : ℝ) ^ 2) *
            (L ^ (120 * A) * L ^ 2 * L ^ 4 * L ^ (-(200 * A))) := by ring
      rw [hid]
    refine hstep.trans ?_
    have hc1 : (0 : ℝ) ≤ 48 * (1 + 2 * π) ^ 2 * (21 * A) ^ 4 * Cθ ^ 2 * (N : ℝ) ^ 2 := by
      positivity
    refine (mul_le_mul_of_nonneg_left hcore hc1).trans ?_
    -- replace `Cθ ^ 2` by the larger constant and `L ^ (-A)` by itself
    have hfinal : 48 * (1 + 2 * π) ^ 2 * (21 * A) ^ 4 * Cθ ^ 2 * (N : ℝ) ^ 2 * L ^ (-A)
        ≤ 48 * (1 + 2 * π) ^ 2 * ((21 * A) ^ 4 * (Cθ ^ 2 + 1) + (40 * A) ^ 2) *
          (N : ℝ) ^ 2 * L ^ (-A) := by
      have hY4 : (0 : ℝ) ≤ (40 * A) ^ 2 := by positivity
      have hA4 : (0 : ℝ) ≤ (21 * A) ^ 4 := by positivity
      have hpp : (0 : ℝ) ≤ 48 * (1 + 2 * π) ^ 2 * (N : ℝ) ^ 2 * L ^ (-A) := by positivity
      have hkey : (21 * A) ^ 4 * Cθ ^ 2 ≤ (21 * A) ^ 4 * (Cθ ^ 2 + 1) + (40 * A) ^ 2 := by
        nlinarith [hM, hA4, hY4, sq_nonneg Cθ]
      calc 48 * (1 + 2 * π) ^ 2 * (21 * A) ^ 4 * Cθ ^ 2 * (N : ℝ) ^ 2 * L ^ (-A)
          = (48 * (1 + 2 * π) ^ 2) * ((21 * A) ^ 4 * Cθ ^ 2) *
              ((N : ℝ) ^ 2 * L ^ (-A)) := by ring
        _ ≤ (48 * (1 + 2 * π) ^ 2) *
              ((21 * A) ^ 4 * (Cθ ^ 2 + 1) + (40 * A) ^ 2) *
              ((N : ℝ) ^ 2 * L ^ (-A)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hkey (by positivity)) le_rfl
              (by positivity) (by positivity)
        _ = 48 * (1 + 2 * π) ^ 2 * ((21 * A) ^ 4 * (Cθ ^ 2 + 1) + (40 * A) ^ 2) *
              (N : ℝ) ^ 2 * L ^ (-A) := by ring
    exact hfinal
  -- piece 2: the logarithmic profile
  have hP2 : 12 * (1 + 2 * π) ^ 2 * Q ^ 6 *
        (∑ k ∈ Icc 1 K, ((k.totient : ℝ))⁻¹) *
        ((K : ℝ) ^ 2 * (Q * (40 * A * L ^ 2) ^ 2))
      ≤ 48 * (1 + 2 * π) ^ 2 * ((21 * A) ^ 4 * (Cθ ^ 2 + 1) + (40 * A) ^ 2) *
        (N : ℝ) ^ 2 * L ^ (-A) := by
    have hcore2 : L ^ (120 * A) * L ^ 2 * L ^ (20 * A) * L ^ 4 * L ^ (-(20000 * A))
        = L ^ (6 - 19860 * A) := by
      rw [show L ^ (2 : ℕ) = L ^ ((2 : ℕ) : ℝ) from (Real.rpow_natCast L 2).symm,
        show L ^ (4 : ℕ) = L ^ ((4 : ℕ) : ℝ) from (Real.rpow_natCast L 4).symm]
      rw [rpow_prod_five_k7q2 hL0]
      congr 1
      push_cast
      ring
    have hsplit2 : L ^ (6 - 19860 * A) = L ^ (6 - 19859 * A) * L ^ (-A) := by
      rw [← Real.rpow_add hL0]
      congr 1
      ring
    have hNN : L ^ (6 - 19860 * A) * (N : ℝ) ≤ (N : ℝ) ^ 2 * L ^ (-A) := by
      rw [hsplit2]
      calc L ^ (6 - 19859 * A) * L ^ (-A) * (N : ℝ)
          = L ^ (6 - 19859 * A) * (L ^ (-A) * (N : ℝ)) := by ring
        _ ≤ 1 * (L ^ (-A) * (N : ℝ) ^ 2) := by
            refine mul_le_mul ?_ ?_ (by positivity) (by norm_num)
            · exact Real.rpow_le_one_of_one_le_of_nonpos hL1 (by nlinarith)
            · exact mul_le_mul_of_nonneg_left hN2 (by positivity)
        _ = (N : ℝ) ^ 2 * L ^ (-A) := by ring
    have hstep : 12 * (1 + 2 * π) ^ 2 * Q ^ 6 *
          (∑ k ∈ Icc 1 K, ((k.totient : ℝ))⁻¹) *
          ((K : ℝ) ^ 2 * (Q * (40 * A * L ^ 2) ^ 2))
        ≤ 48 * (1 + 2 * π) ^ 2 * (40 * A) ^ 2 *
          ((L ^ (120 * A) * L ^ 2 * L ^ (20 * A) * L ^ 4 * L ^ (-(20000 * A))) * (N : ℝ)) := by
      rw [hQ6, hQ20]
      have h1 : (∑ k ∈ Icc 1 K, ((k.totient : ℝ))⁻¹) ≤ (1 + L) ^ 2 := hSK
      have h2 : (K : ℝ) ^ 2 ≤ (N : ℝ) * L ^ (-(2 * (10 ^ 4) * A)) := hK2
      have h3 : (1 + L) ^ 2 ≤ 4 * L ^ 2 := h1L
      have h4 : L ^ (-(2 * (10 ^ 4) * A)) = L ^ (-(20000 * A)) := by
        congr 1
        ring
      rw [h4] at h2
      have e0 : 12 * (1 + 2 * π) ^ 2 * L ^ (120 * A) *
            (∑ k ∈ Icc 1 K, ((k.totient : ℝ))⁻¹) *
            ((K : ℝ) ^ 2 * (L ^ (20 * A) * (40 * A * L ^ 2) ^ 2))
          ≤ 12 * (1 + 2 * π) ^ 2 * L ^ (120 * A) * (4 * L ^ 2) *
            (((N : ℝ) * L ^ (-(20000 * A))) * (L ^ (20 * A) * (40 * A * L ^ 2) ^ 2)) := by
        have hc : (0 : ℝ) ≤ 12 * (1 + 2 * π) ^ 2 * L ^ (120 * A) := by positivity
        have hb1 : 12 * (1 + 2 * π) ^ 2 * L ^ (120 * A) *
            (∑ k ∈ Icc 1 K, ((k.totient : ℝ))⁻¹) ≤
            12 * (1 + 2 * π) ^ 2 * L ^ (120 * A) * (4 * L ^ 2) :=
          (mul_le_mul_of_nonneg_left h1 hc).trans (mul_le_mul_of_nonneg_left h3 hc)
        exact mul_le_mul hb1 (mul_le_mul_of_nonneg_right h2 (by positivity))
          (by positivity) (by positivity)
      refine e0.trans ?_
      have hid : 12 * (1 + 2 * π) ^ 2 * L ^ (120 * A) * (4 * L ^ 2) *
            (((N : ℝ) * L ^ (-(20000 * A))) * (L ^ (20 * A) * (40 * A * L ^ 2) ^ 2))
          = 48 * (1 + 2 * π) ^ 2 * (40 * A) ^ 2 *
            ((L ^ (120 * A) * L ^ 2 * L ^ (20 * A) * L ^ 4 * L ^ (-(20000 * A))) * (N : ℝ)) := by
        ring
      rw [hid]
    refine hstep.trans ?_
    have hc2 : (0 : ℝ) ≤ 48 * (1 + 2 * π) ^ 2 * (40 * A) ^ 2 := by positivity
    rw [hcore2]
    have hbig : 48 * (1 + 2 * π) ^ 2 * (40 * A) ^ 2 ≤
        48 * (1 + 2 * π) ^ 2 * ((21 * A) ^ 4 * (Cθ ^ 2 + 1) + (40 * A) ^ 2) := by
      have hA4 : (0 : ℝ) ≤ (21 * A) ^ 4 * (Cθ ^ 2 + 1) := by positivity
      nlinarith [hA4]
    calc 48 * (1 + 2 * π) ^ 2 * (40 * A) ^ 2 * (L ^ (6 - 19860 * A) * (N : ℝ))
        ≤ 48 * (1 + 2 * π) ^ 2 * (40 * A) ^ 2 * ((N : ℝ) ^ 2 * L ^ (-A)) :=
          mul_le_mul_of_nonneg_left hNN hc2
      _ ≤ 48 * (1 + 2 * π) ^ 2 * ((21 * A) ^ 4 * (Cθ ^ 2 + 1) + (40 * A) ^ 2) *
            ((N : ℝ) ^ 2 * L ^ (-A)) := mul_le_mul_of_nonneg_right hbig (by positivity)
      _ = 48 * (1 + 2 * π) ^ 2 * ((21 * A) ^ 4 * (Cθ ^ 2 + 1) + (40 * A) ^ 2) *
            (N : ℝ) ^ 2 * L ^ (-A) := by ring
  -- assemble
  have hmain := scalarMean_two_bound_k7q2 A hA hN3
  have hbr : ((∑ q ∈ Icc 1 ⌊Q⌋₊,
        (∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) ^ 2 / (q : ℝ) ^ 2))
      + (K : ℝ) ^ 2 * (∑ q ∈ Icc 1 ⌊Q⌋₊,
        ((Real.log q / Real.log 2 * Real.log N) / q) ^ 2 / (q : ℝ) ^ 2)
      ≤ (Hn ⌊Q⌋₊) ^ 4 * (Cθ * (N : ℝ) * L ^ (-(100 * A))) ^ 2
        + (K : ℝ) ^ 2 * (Q * (40 * A * L ^ 2) ^ 2) := by
    refine add_le_add hTh ?_
    exact mul_le_mul_of_nonneg_left hCs (by positivity : (0 : ℝ) ≤ (K : ℝ) ^ 2)
  have hQ6nn : (0 : ℝ) ≤ Q ^ 6 := by positivity
  have hfac : (0 : ℝ) ≤ 12 * (1 + 2 * π) ^ 2 * Q ^ 6 *
      (∑ k ∈ Icc 1 K, ((k.totient : ℝ))⁻¹) := by positivity
  calc (∑ k₁ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N),
    ∑ k₂ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N),
      ∑ k₃ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff3 (10 ^ 4 * A) N),
        (∑ q ∈ Icc 1 ⌊(Qof A N)⌋₊, ((2 * (Qof A N) / N) * (if 2 = 1 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if 2 = 2 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if 2 = 3 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) else 0))))
      ≤ 12 * (1 + 2 * π) ^ 2 * Q ^ 6 * (∑ k ∈ Icc 1 K, ((k.totient : ℝ))⁻¹) *
          (((∑ q ∈ Icc 1 ⌊Q⌋₊,
            (∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) ^ 2 / (q : ℝ) ^ 2))
          + (K : ℝ) ^ 2 * (∑ q ∈ Icc 1 ⌊Q⌋₊,
            ((Real.log q / Real.log 2 * Real.log N) / q) ^ 2 / (q : ℝ) ^ 2)) := hmain
    _ ≤ 12 * (1 + 2 * π) ^ 2 * Q ^ 6 * (∑ k ∈ Icc 1 K, ((k.totient : ℝ))⁻¹) *
          ((Hn ⌊Q⌋₊) ^ 4 * (Cθ * (N : ℝ) * L ^ (-(100 * A))) ^ 2
            + (K : ℝ) ^ 2 * (Q * (40 * A * L ^ 2) ^ 2)) :=
        mul_le_mul_of_nonneg_left hbr hfac
    _ = 12 * (1 + 2 * π) ^ 2 * Q ^ 6 * (∑ k ∈ Icc 1 K, ((k.totient : ℝ))⁻¹) *
          ((Hn ⌊Q⌋₊) ^ 4 * (Cθ * (N : ℝ) * L ^ (-(100 * A))) ^ 2)
        + 12 * (1 + 2 * π) ^ 2 * Q ^ 6 * (∑ k ∈ Icc 1 K, ((k.totient : ℝ))⁻¹) *
          ((K : ℝ) ^ 2 * (Q * (40 * A * L ^ 2) ^ 2)) := by ring
    _ ≤ 48 * (1 + 2 * π) ^ 2 * ((21 * A) ^ 4 * (Cθ ^ 2 + 1) + (40 * A) ^ 2) *
          (N : ℝ) ^ 2 * L ^ (-A)
        + 48 * (1 + 2 * π) ^ 2 * ((21 * A) ^ 4 * (Cθ ^ 2 + 1) + (40 * A) ^ 2) *
          (N : ℝ) ^ 2 * L ^ (-A) := add_le_add hP1 hP2
    _ = 96 * (1 + 2 * π) ^ 2 * ((21 * A) ^ 4 * (Cθ ^ 2 + 1) + (40 * A) ^ 2) *
          (N : ℝ) ^ 2 * L ^ (-A) := by ring

/-- LEAF. Halupczok page 9 to 10, O2, the positive scalar rectangular mean.
Only real theta discrepancies, totients, logarithms and natural modulus sums occur.
There are no prime polynomials, rational phases, residue variables, signed weights
or integrals in this arithmetic leaf. The bad prime profile is explicit. OPEN. -/
theorem quadratic_scalar_mean_k7q2 :
    ∀ A : ℝ, 10 ^ 4 ≤ A → ∃ C N₀ : ℝ, ∀ N : ℕ, Odd N → N₀ ≤ N →
      (∑ k₁ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N),
    ∑ k₂ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N),
      ∑ k₃ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff3 (10 ^ 4 * A) N),
        (∑ q ∈ Icc 1 ⌊(Qof A N)⌋₊, ((2 * (Qof A N) / N) * (if 2 = 1 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if 2 = 2 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if 2 = 3 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) else 0)))) ≤ C * (N : ℝ) ^ 2 * Real.log N ^ (-A) := by
  exact quadratic_scalar_mean_proof_k7q2

/-- Halupczok page 9 to 10, O2, after discrete partial summation on page 7.
Estimate only the static positive degree 2 rational prefix discrepancy average.
There is no beta variable, integral or arbitrary lambda. The full prime interval
and the fixed third residue retain the sealed 2009 adaptation.
CONDITIONAL ON quadratic_scalar_mean_k7q2. -/
theorem quadratic_prefix_mean_k7q2 :
    ∀ A : ℝ, 10 ^ 4 ≤ A → ∀ l₃ : ℕ, 1 ≤ l₃ →
      ∃ C N₀ : ℝ, ∀ N : ℕ, Odd N → N₀ ≤ N →
        EF (fun k l => (∑ q ∈ Icc 1 ⌊(Qof A N)⌋₊, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
    ((2 * |1 / ((q : ℝ) * (τof A N))|) * (if 2 = 1 then ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖)))
  else if 2 = 2 then ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖))) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖)))
  else if 2 = 3 then ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖))) else 0))))
          (fun _ => 1) l₃ (10 ^ 4 * A) N ≤ C * (N : ℝ) ^ 2 * Real.log N ^ (-A) := by
  intro A hA l₃ hl₃
  obtain ⟨C, N₀, h⟩ := quadratic_scalar_mean_k7q2 A hA
  refine ⟨C, max N₀ 3, fun N hodd hN => ?_⟩
  have hN3 : (3 : ℝ) ≤ N := (le_max_right _ _).trans hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hL : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN0]
    linarith [Real.exp_one_lt_d9]
  have hQ : 1 ≤ Qof A N := Real.one_le_rpow hL (by linarith)
  exact (prefix_mean_le_scalar_k7q2 2 A N l₃ hQ (by exact_mod_cast (show (1 : ℝ) ≤ N by linarith))).trans
    (h N hodd ((le_max_left _ _).trans hN))

/-- The exact sealed degree 2 remainder statement.
CONDITIONAL ON the static positive prefix mean. No new integral estimate is assumed. -/
theorem quadratic_remainder_mean_k7q2 :
    ∀ A : ℝ, 10 ^ 4 ≤ A → ∀ l₃ : ℕ, 1 ≤ l₃ →
      ∃ C N₀ : ℝ, ∀ lam : ℕ → ℝ, (∀ k, |lam k| ≤ 1) →
        ∀ N : ℕ, Odd N → N₀ ≤ N →
          EF (fun k l => ((∑ q ∈ Icc 1 ⌊(Qof A N)⌋₊, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
    ∫ β in (-1 / ((q : ℝ) * (τof A N)))..(1 / ((q : ℝ) * (τof A N))),
      (if 2 = 1 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if 2 = 2 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if 2 = 3 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) else 0) *
          ee (-((N : ℝ) * ((a : ℝ) / q + β)))).re))
            lam l₃ (10 ^ 4 * A) N ≤ C * (N : ℝ) ^ 2 * Real.log N ^ (-A) := by
  intro A hA l₃ hl₃
  obtain ⟨C, N₀, h⟩ := quadratic_prefix_mean_k7q2 A hA l₃ hl₃
  exact ⟨C, N₀, fun lam hlam N hodd hN =>
    (error_mean_bound_k7q2 2 A lam l₃ N hlam).trans (h N hodd hN)⟩

end K7q2Proof.Decomp346b

-- copied from Decomp346c.lean with namespace K7q2Proof.Decomp346c
/-
AI wrote this Lean code. Codex task346.
Binary Goldbach is open.
Source: Halupczok 2008 page 10 to 11, O3.
The scalar rectangular mean is OPEN. The exact assemblies are CONDITIONAL ON it.
-/

open Finset Real MeasureTheory
namespace K7q2Proof.Decomp346c
open LeanLab.Tolev2009 LeanLab.Tolev2009.Faithful
open K7q2Proof.Decomp314a K7q2Proof.Progression346
open K7q2Proof.ScalarEnvelope346
open LeanLab.Tolev2009.Dyadic
open K7q2Proof.Discrepancy346
open K7q2Proof.LcmAverage346
open LeanLab.HeathBrown1985

theorem cutoff3_le_cutoff_local_k7q2 {B : ℝ} {N : ℕ} (hN : 1 < N) : cutoff3 B N ≤ cutoff B N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hL : (0 : ℝ) < Real.log N := Real.log_pos hN1
  unfold cutoff3 cutoff
  refine Nat.floor_mono ?_
  have hpow : (N : ℝ) ^ ((1 : ℝ) / 3) ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_left_iff hN1).mpr (by norm_num)
  exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hL.le _)

/-- The three `k`-sums of a product factor into a product of sums, with the
`q`-sum outermost. -/
theorem triple_sum_mul_k7q2 {I1 I2 I3 Iq : Finset ℕ} {c : ℝ} {d : ℕ → ℕ → ℝ} :
    (∑ k₁ ∈ I1, ∑ k₂ ∈ I2, ∑ k₃ ∈ I3, ∑ q ∈ Iq, c * (d k₁ q * d k₂ q * d k₃ q))
      = c * ∑ q ∈ Iq,
          (∑ k ∈ I1, d k q) * (∑ k ∈ I2, d k q) * (∑ k ∈ I3, d k q) := by
  have key : ∀ q, (∑ k₁ ∈ I1, d k₁ q) * (∑ k₂ ∈ I2, d k₂ q) * (∑ k₃ ∈ I3, d k₃ q)
      = ∑ k₁ ∈ I1, ∑ k₂ ∈ I2, ∑ k₃ ∈ I3, d k₁ q * d k₂ q * d k₃ q := by
    intro q
    rw [Finset.sum_mul_sum (s := I1) (t := I2) (f := fun k => d k q) (g := fun k => d k q)]
    rw [Finset.sum_mul (s := I1) (f := fun k₁ => ∑ k₂ ∈ I2, d k₁ q * d k₂ q)
      (a := ∑ k₃ ∈ I3, d k₃ q)]
    refine Finset.sum_congr rfl (fun k₁ _ => ?_)
    rw [Finset.sum_mul (s := I2) (f := fun k₂ => d k₁ q * d k₂ q)
      (a := ∑ k₃ ∈ I3, d k₃ q)]
    refine Finset.sum_congr rfl (fun k₂ _ => ?_)
    exact Finset.mul_sum (s := I3) (f := fun k => d k q) (a := d k₁ q * d k₂ q)
  have hq : ∀ q, c * ((∑ k₁ ∈ I1, d k₁ q) * (∑ k₂ ∈ I2, d k₂ q) * (∑ k₃ ∈ I3, d k₃ q))
      = ∑ k₁ ∈ I1, ∑ k₂ ∈ I2, ∑ k₃ ∈ I3, c * (d k₁ q * d k₂ q * d k₃ q) := by
    intro q
    rw [key q, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k₁ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k₂ _ => ?_)
    rw [Finset.mul_sum]
  have e1 : (∑ q ∈ Iq, ∑ k₁ ∈ I1, ∑ k₂ ∈ I2, ∑ k₃ ∈ I3,
        c * (d k₁ q * d k₂ q * d k₃ q))
      = ∑ k₁ ∈ I1, ∑ q ∈ Iq, ∑ k₂ ∈ I2, ∑ k₃ ∈ I3, c * (d k₁ q * d k₂ q * d k₃ q) :=
    Finset.sum_comm
  have e2 : (∑ k₁ ∈ I1, ∑ q ∈ Iq, ∑ k₂ ∈ I2, ∑ k₃ ∈ I3,
        c * (d k₁ q * d k₂ q * d k₃ q))
      = ∑ k₁ ∈ I1, ∑ k₂ ∈ I2, ∑ q ∈ Iq, ∑ k₃ ∈ I3, c * (d k₁ q * d k₂ q * d k₃ q) :=
    Finset.sum_congr rfl (fun k₁ _ => Finset.sum_comm)
  have e3 : (∑ k₁ ∈ I1, ∑ k₂ ∈ I2, ∑ q ∈ Iq, ∑ k₃ ∈ I3,
        c * (d k₁ q * d k₂ q * d k₃ q))
      = ∑ k₁ ∈ I1, ∑ k₂ ∈ I2, ∑ k₃ ∈ I3, ∑ q ∈ Iq, c * (d k₁ q * d k₂ q * d k₃ q) :=
    Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun k₂ _ => Finset.sum_comm))
  have hR : c * ∑ q ∈ Iq,
        (∑ k ∈ I1, d k q) * (∑ k ∈ I2, d k q) * (∑ k ∈ I3, d k q)
      = ∑ k₁ ∈ I1, ∑ k₂ ∈ I2, ∑ k₃ ∈ I3, ∑ q ∈ Iq, c * (d k₁ q * d k₂ q * d k₃ q) := by
    refine ((Finset.mul_sum (s := Iq)
      (f := fun q => (∑ k ∈ I1, d k q) * (∑ k ∈ I2, d k q) * (∑ k ∈ I3, d k q))
      (a := c)).trans ?_).trans ((e1.trans e2).trans e3)
    exact Finset.sum_congr rfl (fun q _ => hq q)
  exact hR.symm

/-- One `k`-sum of error profiles: one theta sum plus `k` copies of the
logarithmic profile. -/
theorem inner_sum_eq_k7q2 (Q : ℝ) (N : ℕ) (q k : ℕ) :
    ∑ k' ∈ Icc 1 k, ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k' q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k' q) then |thetaN z.1 (Nat.lcm k' q) z.2 - (z.1 : ℝ) / (Nat.lcm k' q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)) =
      (1 + 2 * π) * Q *
        (∑ k' ∈ Icc 1 k, (((range (N + 1)).product (range ((Nat.lcm k' q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k' q) then |thetaN z.1 (Nat.lcm k' q) z.2 - (z.1 : ℝ) / (Nat.lcm k' q).totient| else 0)) +
          (k : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q)) := by
  skip
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
    Nat.add_sub_cancel]

/-- Each degree-three arc is the `2Q/N` multiple of the three error profiles. -/
theorem scalarArc_eq_k7q2 (Q : ℝ) (N q k₁ k₂ k₃ : ℕ) :
    ((2 * Q / N) * (if 3 = 1 then (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if 3 = 2 then (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if 3 = 3 then (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) else 0)) =
      (2 * Q / N) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k₁ q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k₁ q) then |thetaN z.1 (Nat.lcm k₁ q) z.2 - (z.1 : ℝ) / (Nat.lcm k₁ q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)) * ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k₂ q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k₂ q) then |thetaN z.1 (Nat.lcm k₂ q) z.2 - (z.1 : ℝ) / (Nat.lcm k₂ q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)) * ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k₃ q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k₃ q) then |thetaN z.1 (Nat.lcm k₃ q) z.2 - (z.1 : ℝ) / (Nat.lcm k₃ q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) := by
  simp only [ite_false, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_succ]
  rfl

/-- The rectangular mean, with the `q`-sum outermost and the `k`-sums factored. -/
theorem scalarMean_eq_k7q2 (A : ℝ) (N : ℕ) :
    (∑ k₁ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N),
    ∑ k₂ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N),
      ∑ k₃ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff3 (10 ^ 4 * A) N),
        (∑ q ∈ Icc 1 ⌊(Qof A N)⌋₊, ((2 * (Qof A N) / N) * (if 3 = 1 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if 3 = 2 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if 3 = 3 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) else 0))))
      = (2 * Qof A N / N) * ∑ q ∈ Icc 1 ⌊Qof A N⌋₊,
          (∑ k ∈ Icc 1 (cutoff (10 ^ 4 * A) N), ((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) *
          (∑ k ∈ Icc 1 (cutoff (10 ^ 4 * A) N), ((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) *
          (∑ k ∈ Icc 1 (cutoff3 (10 ^ 4 * A) N), ((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) := by
  rw [← triple_sum_mul_k7q2 (I1 := Icc 1 (cutoff (10 ^ 4 * A) N))
    (I2 := Icc 1 (cutoff (10 ^ 4 * A) N)) (I3 := Icc 1 (cutoff3 (10 ^ 4 * A) N))
    (Iq := Icc 1 ⌊Qof A N⌋₊) (c := 2 * Qof A N / N)
    (d := fun k q => ((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))]
  skip
  refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun k₂ _ =>
    Finset.sum_congr rfl (fun k₃ _ => Finset.sum_congr rfl (fun q _ => ?_))))
  exact scalarArc_eq_k7q2 (Qof A N) N q k₁ k₂ k₃

/-- The theta sum is monotone in the outer cutoff. -/
theorem theta_sum_mono_k7q2 {N q : ℕ} {k k' : ℕ} (h : k ≤ k') :
    (∑ m ∈ Icc 1 k, (((range (N + 1)).product (range ((Nat.lcm m q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm m q) then |thetaN z.1 (Nat.lcm m q) z.2 - (z.1 : ℝ) / (Nat.lcm m q).totient| else 0))) ≤
      ∑ m ∈ Icc 1 k', (((range (N + 1)).product (range ((Nat.lcm m q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm m q) then |thetaN z.1 (Nat.lcm m q) z.2 - (z.1 : ℝ) / (Nat.lcm m q).totient| else 0)) :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h)
    (fun _ _ _ => thetaError_nonneg_k7q2 _ _)

/-- Three factors bounded by one common nonnegative bound. -/
theorem prod_three_le_k7q2 {a₀ a₁ a₂ b : ℝ} (h₀ : a₀ ≤ b) (h₁ : a₁ ≤ b) (h₂ : a₂ ≤ b)
    (n₁ : 0 ≤ a₁) (n₂ : 0 ≤ a₂) (nb : 0 ≤ b) :
    a₀ * a₁ * a₂ ≤ b ^ 3 := by
  calc a₀ * a₁ * a₂ ≤ b * b * b := by
        refine mul_le_mul (mul_le_mul h₀ h₁ n₁ nb) h₂ n₂ (by positivity)
    _ = b ^ 3 := by ring


/-- Step 1 of the leaf: the three factorized error-profile sums are dominated by
one cube of a theta sum plus the logarithmic profile. -/
theorem mean_le_cube_k7q2 (A : ℝ) (hA : 10 ^ 4 ≤ A) {N : ℕ} (hN : 3 ≤ N) :
    (∑ k₁ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N),
    ∑ k₂ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N),
      ∑ k₃ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff3 (10 ^ 4 * A) N),
        (∑ q ∈ Icc 1 ⌊(Qof A N)⌋₊, ((2 * (Qof A N) / N) * (if 3 = 1 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if 3 = 2 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if 3 = 3 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) else 0)))) ≤
      (2 * Qof A N / N) * ((1 + 2 * π) * Qof A N) ^ 3 *
        ∑ q ∈ Icc 1 ⌊Qof A N⌋₊,
          ((∑ k ∈ Icc 1 (cutoff (10 ^ 4 * A) N), (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) +
            (cutoff (10 ^ 4 * A) N : ℝ) *
              ((Real.log q / Real.log 2 * Real.log N) / q)) ^ 3 := by
  have hN1 : 1 < N := by omega
  have hLnn : (0 : ℝ) ≤ Real.log N := Real.log_natCast_nonneg N
  have hQnn : (0 : ℝ) ≤ Qof A N := Real.rpow_nonneg hLnn _
  have hfac0 : (0 : ℝ) ≤ (1 + 2 * π) * Qof A N := by positivity
  have hK3le : cutoff3 (10 ^ 4 * A) N ≤ cutoff (10 ^ 4 * A) N :=
    cutoff3_le_cutoff_local_k7q2 (B := 10 ^ 4 * A) hN1
  rw [scalarMean_eq_k7q2]
  have hconst : (0 : ℝ) ≤ 2 * Qof A N / N :=
    div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hQnn) (Nat.cast_nonneg N)
  have hinner : (∑ q ∈ Icc 1 ⌊Qof A N⌋₊,
      (∑ k ∈ Icc 1 (cutoff (10 ^ 4 * A) N), ((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) *
      (∑ k ∈ Icc 1 (cutoff (10 ^ 4 * A) N), ((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) *
      (∑ k ∈ Icc 1 (cutoff3 (10 ^ 4 * A) N), ((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))))
      ≤ ∑ q ∈ Icc 1 ⌊Qof A N⌋₊,
          ((1 + 2 * π) * Qof A N) ^ 3 *
            ((∑ k ∈ Icc 1 (cutoff (10 ^ 4 * A) N), (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) +
              (cutoff (10 ^ 4 * A) N : ℝ) *
                ((Real.log q / Real.log 2 * Real.log N) / q)) ^ 3 := by
    refine Finset.sum_le_sum (fun q hq => ?_)
    have hq1 : (1 : ℕ) ≤ q := (Finset.mem_Icc.mp hq).1
    have hS := fun (k : ℕ) => inner_sum_eq_k7q2 (Qof A N) N q k
    rw [hS (cutoff (10 ^ 4 * A) N)]
    rw [hS (cutoff3 (10 ^ 4 * A) N)]
    set c : ℝ := (Real.log q / Real.log 2 * Real.log N) / q with hc
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
    have hc0 : 0 ≤ c := by
      rw [hc]
      exact div_nonneg (mul_nonneg (div_nonneg (Real.log_natCast_nonneg q)
        (by linarith [Real.log_two_gt_d9])) hLnn) hqpos.le
    have hTle : (∑ k ∈ Icc 1 (cutoff3 (10 ^ 4 * A) N), (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) ≤
        ∑ k ∈ Icc 1 (cutoff (10 ^ 4 * A) N), (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) :=
      theta_sum_mono_k7q2 hK3le
    have hcast : ((cutoff3 (10 ^ 4 * A) N : ℝ)) ≤ ((cutoff (10 ^ 4 * A) N : ℝ)) := by
      exact_mod_cast hK3le
    have hX : (∑ k ∈ Icc 1 (cutoff3 (10 ^ 4 * A) N), (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) +
          (cutoff3 (10 ^ 4 * A) N : ℝ) * c ≤
        (∑ k ∈ Icc 1 (cutoff (10 ^ 4 * A) N), (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) +
          (cutoff (10 ^ 4 * A) N : ℝ) * c := by
      exact add_le_add hTle (mul_le_mul_of_nonneg_right hcast hc0)
    have hTnn : (0 : ℝ) ≤ ∑ k ∈ Icc 1 (cutoff (10 ^ 4 * A) N), (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) :=
      Finset.sum_nonneg (fun _ _ => thetaError_nonneg_k7q2 _ _)
    have hT3nn : (0 : ℝ) ≤ ∑ k ∈ Icc 1 (cutoff3 (10 ^ 4 * A) N), (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) :=
      Finset.sum_nonneg (fun _ _ => thetaError_nonneg_k7q2 _ _)
    have hb0 : (0 : ℝ) ≤ (1 + 2 * π) * Qof A N *
        ((∑ k ∈ Icc 1 (cutoff (10 ^ 4 * A) N), (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) +
          (cutoff (10 ^ 4 * A) N : ℝ) * c) := by
      refine mul_nonneg hfac0 ?_
      exact add_nonneg hTnn (mul_nonneg (Nat.cast_nonneg (cutoff (10 ^ 4 * A) N)) hc0)
    have hb2 : (0 : ℝ) ≤ (1 + 2 * π) * Qof A N *
        ((∑ k ∈ Icc 1 (cutoff3 (10 ^ 4 * A) N), (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) +
          (cutoff3 (10 ^ 4 * A) N : ℝ) * c) := by
      refine mul_nonneg hfac0 ?_
      exact add_nonneg hT3nn (mul_nonneg (Nat.cast_nonneg (cutoff3 (10 ^ 4 * A) N)) hc0)
    have hmain := prod_three_le_k7q2 (a₀ := (1 + 2 * π) * Qof A N *
        ((∑ k ∈ Icc 1 (cutoff (10 ^ 4 * A) N), (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) +
          (cutoff (10 ^ 4 * A) N : ℝ) * c))
      (a₁ := (1 + 2 * π) * Qof A N *
        ((∑ k ∈ Icc 1 (cutoff (10 ^ 4 * A) N), (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) +
          (cutoff (10 ^ 4 * A) N : ℝ) * c))
      (a₂ := (1 + 2 * π) * Qof A N *
        ((∑ k ∈ Icc 1 (cutoff3 (10 ^ 4 * A) N), (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) +
          (cutoff3 (10 ^ 4 * A) N : ℝ) * c))
      le_rfl le_rfl (mul_le_mul_of_nonneg_left hX hfac0) hb0 hb2 hb0
    calc (1 + 2 * π) * Qof A N *
          ((∑ k ∈ Icc 1 (cutoff (10 ^ 4 * A) N), (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) +
            (cutoff (10 ^ 4 * A) N : ℝ) * c) *
        ((1 + 2 * π) * Qof A N *
          ((∑ k ∈ Icc 1 (cutoff (10 ^ 4 * A) N), (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) +
            (cutoff (10 ^ 4 * A) N : ℝ) * c)) *
        ((1 + 2 * π) * Qof A N *
          ((∑ k ∈ Icc 1 (cutoff3 (10 ^ 4 * A) N), (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) +
            (cutoff3 (10 ^ 4 * A) N : ℝ) * c)) ≤ _ := hmain
      _ = ((1 + 2 * π) * Qof A N) ^ 3 *
          ((∑ k ∈ Icc 1 (cutoff (10 ^ 4 * A) N), (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) +
            (cutoff (10 ^ 4 * A) N : ℝ) * c) ^ 3 := by ring
  calc (2 * Qof A N / N) * (∑ q ∈ Icc 1 ⌊Qof A N⌋₊,
      (∑ k ∈ Icc 1 (cutoff (10 ^ 4 * A) N), ((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) *
      (∑ k ∈ Icc 1 (cutoff (10 ^ 4 * A) N), ((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) *
      (∑ k ∈ Icc 1 (cutoff3 (10 ^ 4 * A) N), ((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))))
      ≤ (2 * Qof A N / N) * ∑ q ∈ Icc 1 ⌊Qof A N⌋₊,
          ((1 + 2 * π) * Qof A N) ^ 3 *
            ((∑ k ∈ Icc 1 (cutoff (10 ^ 4 * A) N), (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) +
              (cutoff (10 ^ 4 * A) N : ℝ) *
                ((Real.log q / Real.log 2 * Real.log N) / q)) ^ 3 :=
        mul_le_mul_of_nonneg_left hinner hconst
    _ = (2 * Qof A N / N) * ((1 + 2 * π) * Qof A N) ^ 3 *
          ∑ q ∈ Icc 1 ⌊Qof A N⌋₊,
            ((∑ k ∈ Icc 1 (cutoff (10 ^ 4 * A) N), (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) +
              (cutoff (10 ^ 4 * A) N : ℝ) *
                ((Real.log q / Real.log 2 * Real.log N) / q)) ^ 3 := by
        rw [← Finset.mul_sum]
        ring


theorem rpow_pow_local_k7q2 {x : ℝ} (hx : 0 ≤ x) (a : ℝ) (n : ℕ) : (x ^ a) ^ n = x ^ (n * a) := by
  rw [← Real.rpow_natCast (x ^ a) n, ← Real.rpow_mul hx]
  congr 1
  ring

theorem rpow_mul_rpow_local_k7q2 {x : ℝ} (hx : 0 < x) (a b : ℝ) : x ^ a * x ^ b = x ^ (a + b) :=
  (Real.rpow_add hx a b).symm

set_option maxHeartbeats 1000000 in
theorem arith_two_terms_k7q2 {A CL Q L hN h : ℝ} (hA : 10 ^ 4 ≤ A) (hCL0 : 0 ≤ CL)
    (hN3 : (3 : ℝ) ≤ hN) (hLdef : L = Real.log hN) (hQdef : Q = L ^ (20 * A))
    (hK1 : (0 : ℝ) ≤ L ^ (-(10 ^ 4 * A)) * Real.sqrt hN)
    (hHn : h ≤ 40 * A * L) (hh0 : 0 ≤ h) :
    (2 * Q / hN) * ((1 + 2 * π) * Q) ^ 3 *
        (8 * (Q ^ 3 * (h ^ 8 * (CL * hN * L ^ (-(100 * A))) ^ 3)) +
          8 * (Real.sqrt hN * L ^ (-(10 ^ 4 * A))) ^ 3 *
            (8 * L ^ 3 * (20 * A * L) ^ 3 * Q))
      ≤ (16 * (40 * A) ^ 8 * (1 + 2 * π) ^ 3 * CL ^ 3 +
          1024000 * (1 + 2 * π) ^ 3 * A ^ 3) * hN ^ 2 * L ^ (-A) := by
  have hN0 : (0 : ℝ) < hN := by linarith
  have hN1 : (1 : ℝ) < hN := by linarith
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by linarith : (0:ℝ) < hN)]
    nlinarith [Real.exp_one_lt_d9]
  have hLpos : 0 < L := by linarith
  have hLnn : 0 ≤ L := hLpos.le
  have hQnn : 0 ≤ Q := by rw [hQdef]; exact Real.rpow_nonneg hLnn _
  have hQ7 : Q ^ 7 = L ^ (140 * A) := by
    rw [hQdef, rpow_pow_local_k7q2 hLnn]
    congr 1
    ring
  have hQ5 : Q ^ 5 = L ^ (100 * A) := by
    rw [hQdef, rpow_pow_local_k7q2 hLnn]
    congr 1
    ring
  have hs3 : (Real.sqrt hN) ^ 3 = hN ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, rpow_pow_local_k7q2 hN0.le]
    congr 1
    ring
  have hB3 : (L ^ (-(10 ^ 4 * A))) ^ 3 = L ^ (-(3 * (10 ^ 4 * A))) := by
    rw [rpow_pow_local_k7q2 hLnn]
    congr 1
    ring
  -- factor out and split
  have hsplit : (2 * Q / hN) * ((1 + 2 * π) * Q) ^ 3 *
        (8 * (Q ^ 3 * (h ^ 8 * (CL * hN * L ^ (-(100 * A))) ^ 3)) +
          8 * (Real.sqrt hN * L ^ (-(10 ^ 4 * A))) ^ 3 *
            (8 * L ^ 3 * (20 * A * L) ^ 3 * Q))
      = (2 * Q / hN) * ((1 + 2 * π) * Q) ^ 3 *
          (8 * (Q ^ 3 * (h ^ 8 * (CL * hN * L ^ (-(100 * A))) ^ 3)))
        + (2 * Q / hN) * ((1 + 2 * π) * Q) ^ 3 *
          (8 * (Real.sqrt hN * L ^ (-(10 ^ 4 * A))) ^ 3 *
            (8 * L ^ 3 * (20 * A * L) ^ 3 * Q)) := by ring
  rw [hsplit]
  have hCnn : (0 : ℝ) ≤ (2 * Q / hN) * ((1 + 2 * π) * Q) ^ 3 := by positivity
  have hT : (2 * Q / hN) * ((1 + 2 * π) * Q) ^ 3 *
        (8 * (Q ^ 3 * (h ^ 8 * (CL * hN * L ^ (-(100 * A))) ^ 3)))
      ≤ 16 * (40 * A) ^ 8 * (1 + 2 * π) ^ 3 * CL ^ 3 * hN ^ 2 * L ^ (-A) := by
    have hA8 : h ^ 8 ≤ (40 * A * L) ^ 8 := pow_le_pow_left₀ hh0 hHn 8
    have hXnn : (0 : ℝ) ≤ CL * hN * L ^ (-(100 * A)) := by positivity
    have hstep : (2 * Q / hN) * ((1 + 2 * π) * Q) ^ 3 *
          (8 * (Q ^ 3 * (h ^ 8 * (CL * hN * L ^ (-(100 * A))) ^ 3)))
        ≤ (2 * Q / hN) * ((1 + 2 * π) * Q) ^ 3 *
          (8 * (Q ^ 3 * ((40 * A * L) ^ 8 * (CL * hN * L ^ (-(100 * A))) ^ 3))) := by
      refine mul_le_mul_of_nonneg_left ?_ hCnn
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 8)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA8 (by positivity))
        (pow_nonneg hQnn 3)
    refine hstep.trans ?_
    have hp : (CL * hN * L ^ (-(100 * A))) ^ 3 = CL ^ 3 * hN ^ 3 * L ^ (-(300 * A)) := by
      rw [show (CL * hN * L ^ (-(100 * A))) ^ 3 =
        CL ^ 3 * hN ^ 3 * (L ^ (-(100 * A))) ^ 3 from by ring, rpow_pow_local_k7q2 hLnn]
      congr 2
      ring
    have hid : (2 * Q / hN) * ((1 + 2 * π) * Q) ^ 3 *
          (8 * (Q ^ 3 * ((40 * A * L) ^ 8 * (CL * hN * L ^ (-(100 * A))) ^ 3)))
        = 16 * (1 + 2 * π) ^ 3 * (40 * A) ^ 8 * CL ^ 3 * Q ^ 7 * hN ^ 2 *
            (L ^ ((8 : ℕ) : ℝ) * L ^ (-(300 * A))) := by
      rw [hp, show (40 * A * L) ^ 8 = (40 * A) ^ 8 * L ^ 8 from by rw [mul_pow],
        Real.rpow_natCast L 8]
      field_simp
      ring
    rw [hid, hQ7]
    have e1 : L ^ ((8 : ℕ) : ℝ) * L ^ (-(300 * A)) = L ^ (((8 : ℕ) : ℝ) + -(300 * A)) :=
      rpow_mul_rpow_local_k7q2 hLpos _ _
    have e2 : L ^ (140 * A) * L ^ (((8 : ℕ) : ℝ) + -(300 * A)) =
        L ^ (140 * A + (((8 : ℕ) : ℝ) + -(300 * A))) := rpow_mul_rpow_local_k7q2 hLpos _ _
    have hcore : L ^ (140 * A) * (L ^ ((8 : ℕ) : ℝ) * L ^ (-(300 * A))) ≤ L ^ (-A) := by
      rw [e1, e2]
      refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
      push_cast
      nlinarith
    have hfac : 16 * (1 + 2 * π) ^ 3 * (40 * A) ^ 8 * CL ^ 3 * L ^ (140 * A) * hN ^ 2 *
          (L ^ ((8 : ℕ) : ℝ) * L ^ (-(300 * A)))
        = (16 * (1 + 2 * π) ^ 3 * (40 * A) ^ 8 * CL ^ 3 * hN ^ 2) *
            (L ^ (140 * A) * (L ^ ((8 : ℕ) : ℝ) * L ^ (-(300 * A)))) := by ring
    rw [hfac]
    refine (mul_le_mul_of_nonneg_left hcore (by positivity)).trans (le_of_eq ?_)
    ring
  have hB : (2 * Q / hN) * ((1 + 2 * π) * Q) ^ 3 *
        (8 * (Real.sqrt hN * L ^ (-(10 ^ 4 * A))) ^ 3 *
          (8 * L ^ 3 * (20 * A * L) ^ 3 * Q))
      ≤ 1024000 * (1 + 2 * π) ^ 3 * A ^ 3 * hN ^ 2 * L ^ (-A) := by
    have hcube : (Real.sqrt hN * L ^ (-(10 ^ 4 * A))) ^ 3 =
        hN ^ ((3 : ℝ) / 2) * L ^ (-(3 * (10 ^ 4 * A))) := by
      rw [show (Real.sqrt hN * L ^ (-(10 ^ 4 * A))) ^ 3 =
        (Real.sqrt hN) ^ 3 * (L ^ (-(10 ^ 4 * A))) ^ 3 from by ring, hs3, hB3]
    have hN32 : hN ^ ((3 : ℝ) / 2) = hN ^ (1 : ℝ) * hN ^ ((1 : ℝ) / 2) := by
      have e := rpow_mul_rpow_local_k7q2 hN0 (1 : ℝ) ((1 : ℝ) / 2)
      rw [e]
      congr 1
      norm_num
    have hfirst : (2 * Q / hN) * ((1 + 2 * π) * Q) ^ 3 *
          (8 * (hN ^ ((3 : ℝ) / 2) * L ^ (-(3 * (10 ^ 4 * A)))) *
            (8 * L ^ 3 * (20 * A * L) ^ 3 * Q))
        = 128 * (1 + 2 * π) ^ 3 * (20 * A) ^ 3 * Q ^ 5 *
            (hN ^ ((1 : ℝ) / 2) * L ^ (-(3 * (10 ^ 4 * A))) * (L ^ 3 * L ^ 3)) := by
      rw [hN32, show (20 * A * L) ^ 3 = (20 * A) ^ 3 * L ^ 3 from by rw [mul_pow],
        Real.rpow_one]
      field_simp
      ring
    rw [hcube, hfirst]
    have hL6 : L ^ 3 * L ^ 3 = L ^ ((6 : ℕ) : ℝ) := by
      have e : L ^ ((3 : ℕ) : ℝ) * L ^ ((3 : ℕ) : ℝ) = L ^ (((3 : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) :=
        rpow_mul_rpow_local_k7q2 hLpos _ _
      rw [← Real.rpow_natCast L 3, e]
      congr 1
      push_cast
      norm_num
    have hsecond : 128 * (1 + 2 * π) ^ 3 * (20 * A) ^ 3 * Q ^ 5 *
          (hN ^ ((1 : ℝ) / 2) * L ^ (-(3 * (10 ^ 4 * A))) * (L ^ 3 * L ^ 3))
        = 1024000 * (1 + 2 * π) ^ 3 * A ^ 3 * hN ^ ((1 : ℝ) / 2) *
            (L ^ (-(3 * (10 ^ 4 * A))) * (L ^ ((6 : ℕ) : ℝ) * L ^ (100 * A))) := by
      rw [hQ5, hL6]
      ring
    rw [hsecond]
    have e3 : L ^ ((6 : ℕ) : ℝ) * L ^ (100 * A) = L ^ (((6 : ℕ) : ℝ) + 100 * A) :=
      rpow_mul_rpow_local_k7q2 hLpos _ _
    have e4 : L ^ (-(3 * (10 ^ 4 * A))) * L ^ (((6 : ℕ) : ℝ) + 100 * A) =
        L ^ (-(3 * (10 ^ 4 * A)) + (((6 : ℕ) : ℝ) + 100 * A)) := rpow_mul_rpow_local_k7q2 hLpos _ _
    have hcore : L ^ (-(3 * (10 ^ 4 * A))) * (L ^ ((6 : ℕ) : ℝ) * L ^ (100 * A)) ≤ L ^ (-A) := by
      rw [e3, e4]
      refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
      push_cast
      nlinarith
    have hN12 : hN ^ ((1 : ℝ) / 2) ≤ hN ^ 2 := by
      have h := Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num : (1 : ℝ) / 2 ≤ (2 : ℕ))
      rwa [Real.rpow_natCast] at h
    have hc : (0 : ℝ) ≤ 1024000 * (1 + 2 * π) ^ 3 * A ^ 3 := by positivity
    have hprod := mul_le_mul hN12 hcore (by positivity) (by positivity)
    nlinarith [hprod, hc]
  refine (add_le_add hT hB).trans (le_of_eq ?_)
  ring

/-- `log q ≤ 20 A log N` for `q ≤ Q = (log N)^{20 A}`. -/
theorem log_le_log_Q_local_k7q2 {A : ℝ} (hA : 0 ≤ A) {N q : ℕ} (hN : 2 ≤ N)
    (hq : (q : ℝ) ≤ Qof A N) : Real.log q ≤ 20 * A * Real.log N := by
  have hN1 : (1 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hL : (0 : ℝ) < Real.log N := Real.log_pos hN1
  have h20 : (0 : ℝ) ≤ 20 * A := by linarith
  rcases Nat.eq_zero_or_pos q with h | h
  · subst h
    simp only [Nat.cast_zero, Real.log_zero]
    exact mul_nonneg h20 hL.le
  · have hq0 : (0 : ℝ) < q := by exact_mod_cast h
    have h1 : Real.log q ≤ Real.log (Qof A N) := Real.log_le_log hq0 hq
    have h2 : Real.log (Qof A N) = 20 * A * Real.log (Real.log N) := by
      unfold Qof
      rw [Real.log_rpow hL]
    have h3 : Real.log (Real.log N) ≤ Real.log N := Real.log_le_self hL.le
    have h4 := mul_le_mul_of_nonneg_left h3 h20
    linarith

/-- The logarithmic profile costs at most one `(40 A log N)³` per modulus. -/
theorem sum_c_cube_le_k7q2 {A : ℝ} (hA : 10 ^ 4 ≤ A) {N : ℕ} (hN : 3 ≤ N) :
    (∑ q ∈ Icc 1 ⌊Qof A N⌋₊, ((Real.log q / Real.log 2 * Real.log N) / q) ^ 3)
      ≤ 8 * Real.log N ^ 3 * (20 * A * Real.log N) ^ 3 * Qof A N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN3r : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hL1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN0]
    nlinarith [Real.exp_one_lt_d9]
  have hLpos : (0 : ℝ) < Real.log N := by linarith
  have hQnn : (0 : ℝ) ≤ Qof A N := Real.rpow_nonneg hLpos.le _
  have hlog2 : (0 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hpoint : ∀ q ∈ Icc 1 ⌊Qof A N⌋₊,
      ((Real.log q / Real.log 2 * Real.log N) / q) ^ 3 ≤ (40 * A * Real.log N * Real.log N) ^ 3 := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    have hqQ : (q : ℝ) ≤ Qof A N := by
      have h2 : (q : ℝ) ≤ ((⌊Qof A N⌋₊ : ℕ) : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp hq).2
      exact h2.trans (Nat.floor_le hQnn)
    have hlogq : Real.log q ≤ 20 * A * Real.log N :=
      log_le_log_Q_local_k7q2 (by linarith) (by omega) hqQ
    have hlq : (0 : ℝ) ≤ Real.log q := Real.log_natCast_nonneg q
    have hratio : Real.log q / Real.log 2 ≤ 2 * Real.log q := by
      rw [div_le_iff₀ hlog2]
      nlinarith [Real.log_two_gt_d9]
    have hnum : Real.log q / Real.log 2 * Real.log N ≤ 40 * A * Real.log N * Real.log N := by
      have hmul : Real.log q / Real.log 2 * Real.log N ≤ 2 * Real.log q * Real.log N :=
        mul_le_mul_of_nonneg_right hratio hLpos.le
      have h2L : (0 : ℝ) ≤ 2 * Real.log N := by linarith
      have h20 : 2 * Real.log q * Real.log N ≤ 2 * (20 * A * Real.log N) * Real.log N := by
        have hh := mul_le_mul_of_nonneg_left hlogq h2L
        nlinarith [hh]
      have heq : 2 * (20 * A * Real.log N) * Real.log N = 40 * A * Real.log N * Real.log N := by
        ring
      exact hmul.trans (h20.trans (le_of_eq heq))
    have hnum0 : (0 : ℝ) ≤ Real.log q / Real.log 2 * Real.log N := by
      have : (0 : ℝ) ≤ Real.log q / Real.log 2 := div_nonneg hlq hlog2.le
      exact mul_nonneg this hLpos.le
    have hle : (Real.log q / Real.log 2 * Real.log N) / q ≤ 40 * A * Real.log N * Real.log N := by
      rw [div_le_iff₀ hq0]
      have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      have hb0 : (0 : ℝ) ≤ 40 * A * Real.log N * Real.log N := by positivity
      have hle' : 40 * A * Real.log N * Real.log N ≤ 40 * A * Real.log N * Real.log N * q := by
        nlinarith [hb0, hq1']
      linarith [hnum, hle']
    have hle0 : (0 : ℝ) ≤ (Real.log q / Real.log 2 * Real.log N) / q :=
      div_nonneg hnum0 hq0.le
    exact pow_le_pow_left₀ hle0 hle 3
  refine (Finset.sum_le_sum hpoint).trans ?_
  have hcard : (((Icc 1 ⌊Qof A N⌋₊).card : ℕ) : ℝ) ≤ Qof A N := by
    have h1 : (Icc 1 ⌊Qof A N⌋₊).card ≤ ⌊Qof A N⌋₊ := by
      rw [Nat.card_Icc]
      omega
    exact (by exact_mod_cast h1 : ((Icc 1 ⌊Qof A N⌋₊).card : ℝ) ≤ ((⌊Qof A N⌋₊ : ℕ) : ℝ)).trans
      (Nat.floor_le hQnn)
  have hcardle : ∑ _q ∈ Icc 1 ⌊Qof A N⌋₊, (40 * A * Real.log N * Real.log N) ^ 3
      ≤ Qof A N * (40 * A * Real.log N * Real.log N) ^ 3 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  refine hcardle.trans (le_of_eq ?_)
  have hEq : (40 * A * Real.log N * Real.log N) ^ 3 = 8 * Real.log N ^ 3 * (20 * A * Real.log N) ^ 3 := by
    ring
  rw [hEq]
  ring

/-- The averaged theta cube, straight from `product_lcm_average_k7q2` at `r = 3`. -/
theorem sum_T_cube_le_k7q2 {A CL : ℝ} (hA : 10 ^ 4 ≤ A) {N : ℕ} (hN : 3 ≤ N)
    (hCL : ∀ N : ℕ, 3 ≤ N → 1 ≤ Real.log N → ∀ r : ℕ, 1 ≤ r → ∀ K : Fin r → ℕ,
      (∀ i, K i ≤ cutoff (10 ^ 4 * A) N) →
        (∑ q ∈ Icc 1 ⌊Qof A N⌋₊,
          (∏ i : Fin r, ∑ k ∈ Icc 1 (K i), (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) / (q : ℝ) ^ r)
          ≤ Hn ⌊Qof A N⌋₊ ^ 2 ^ r * (CL * (N : ℝ) / Real.log N ^ (100 * A)) ^ r) :
    (∑ q ∈ Icc 1 ⌊Qof A N⌋₊,
        (∑ k ∈ Icc 1 (cutoff (10 ^ 4 * A) N), (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) ^ 3)
      ≤ Qof A N ^ 3 * (Hn ⌊Qof A N⌋₊ ^ 8 *
          (CL * (N : ℝ) * Real.log N ^ (-(100 * A))) ^ 3) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN3r : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hL1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN0]
    nlinarith [Real.exp_one_lt_d9]
  have hLpos : (0 : ℝ) < Real.log N := by linarith
  have hQnn : (0 : ℝ) ≤ Qof A N := Real.rpow_nonneg hLpos.le _
  have hQpos : (0 : ℝ) < Qof A N :=
    lt_of_lt_of_le zero_lt_one (Real.one_le_rpow hL1 (by linarith : (0 : ℝ) ≤ 20 * A))
  have h := hCL N hN hL1 3 (by norm_num) (fun _ : Fin 3 => cutoff (10 ^ 4 * A) N)
    (fun _ => le_rfl)
  have hprod : ∀ q, (∏ i : Fin 3, ∑ k ∈ Icc 1 ((fun _ : Fin 3 => cutoff (10 ^ 4 * A) N) i),
      (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)))
      = (∑ k ∈ Icc 1 (cutoff (10 ^ 4 * A) N), (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) ^ 3 := by
    intro q
    rw [Fin.prod_univ_three]
    ring
  simp only [hprod, show (2 : ℕ) ^ 3 = 8 from by norm_num] at h
  have hconv : (CL * (N : ℝ) / Real.log N ^ (100 * A)) ^ 3 =
      (CL * (N : ℝ) * Real.log N ^ (-(100 * A))) ^ 3 := by
    have h1 : Real.log N ^ (-(100 * A)) = (Real.log N ^ (100 * A))⁻¹ :=
      Real.rpow_neg hLpos.le _
    rw [h1, div_eq_mul_inv]
  rw [hconv] at h
  have hpoint : ∀ q ∈ Icc 1 ⌊Qof A N⌋₊,
      (∑ k ∈ Icc 1 (cutoff (10 ^ 4 * A) N), (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) ^ 3
        ≤ Qof A N ^ 3 * ((∑ k ∈ Icc 1 (cutoff (10 ^ 4 * A) N),
            (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) ^ 3 / (q : ℝ) ^ 3) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    have hqQ : (q : ℝ) ≤ Qof A N := by
      have h2 : (q : ℝ) ≤ ((⌊Qof A N⌋₊ : ℕ) : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp hq).2
      exact h2.trans (Nat.floor_le hQnn)
    have hTc : (0 : ℝ) ≤ (∑ k ∈ Icc 1 (cutoff (10 ^ 4 * A) N),
        (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) ^ 3 :=
      pow_nonneg (Finset.sum_nonneg (fun _ _ => thetaError_nonneg_k7q2 _ _)) 3
    have hid : (∑ k ∈ Icc 1 (cutoff (10 ^ 4 * A) N), (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) ^ 3
        = (q : ℝ) ^ 3 * ((∑ k ∈ Icc 1 (cutoff (10 ^ 4 * A) N),
            (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) ^ 3 / (q : ℝ) ^ 3) := by
      field_simp
    conv_lhs => rw [hid]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq0.le hqQ 3)
      (div_nonneg hTc (pow_nonneg hq0.le 3))
  refine (Finset.sum_le_sum hpoint).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h (pow_nonneg hQnn 3)

/-- A cube of a sum of two nonnegative reals costs eight times the two cubes. -/
theorem add_cube_le_k7q2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ 3 ≤ 8 * (a ^ 3 + b ^ 3) := by
  have hm : max a b = a ∨ max a b = b := max_choice a b
  have h1 : a ≤ max a b := le_max_left a b
  have h2 : b ≤ max a b := le_max_right a b
  have h0 : (0 : ℝ) ≤ max a b := le_trans ha h1
  have hle : a + b ≤ 2 * max a b := by linarith
  have hcube : (a + b) ^ 3 ≤ (2 * max a b) ^ 3 := pow_le_pow_left₀ (by linarith) hle 3
  have ha3 : (0 : ℝ) ≤ a ^ 3 := pow_nonneg ha 3
  have hb3 : (0 : ℝ) ≤ b ^ 3 := pow_nonneg hb 3
  rcases hm with h | h
  · rw [h] at hcube
    nlinarith
  · rw [h] at hcube
    nlinarith

set_option maxHeartbeats 2000000 in
/-- **The leaf, proved.** `cubic_scalar_mean_k7q2`, from the lab's own averaged theta
input `product_lcm_average_k7q2`. -/
theorem cubic_scalar_mean_proof_k7q2 :
    ∀ A : ℝ, 10 ^ 4 ≤ A → ∃ C N₀ : ℝ, ∀ N : ℕ, Odd N → N₀ ≤ N →
      (∑ k₁ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N),
    ∑ k₂ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N),
      ∑ k₃ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff3 (10 ^ 4 * A) N),
        (∑ q ∈ Icc 1 ⌊(Qof A N)⌋₊, ((2 * (Qof A N) / N) * (if 3 = 1 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if 3 = 2 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if 3 = 3 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) else 0)))) ≤ C * (N : ℝ) ^ 2 * Real.log N ^ (-A) := by
  intro A hA
  obtain ⟨CL, hCL⟩ := product_lcm_average_k7q2 A hA
  have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3)]
    nlinarith [Real.exp_one_lt_d9]
  have hQ3 : (1 : ℝ) ≤ Qof A 3 := Real.one_le_rpow hlog3 (by linarith)
  have hfl3 : 1 ≤ ⌊Qof A 3⌋₊ := Nat.le_floor (by simpa using hQ3)
  have hHnpos : 0 < Hn ⌊Qof A 3⌋₊ := by
    have h1 : ((1 : ℕ) : ℝ)⁻¹ ≤ Hn ⌊Qof A 3⌋₊ :=
      Finset.single_le_sum (f := fun j : ℕ => ((j : ℝ))⁻¹) (fun i _ => by positivity)
        (Finset.mem_Icc.mpr ⟨le_rfl, hfl3⟩)
    have h2 : (1 : ℝ) ≤ Hn ⌊Qof A 3⌋₊ := by simpa using h1
    linarith
  have hCL0 : 0 ≤ CL := by
    have h := hCL 3 (by norm_num) hlog3 3 (by norm_num) (fun _ : Fin 3 => 0) (fun _ => by simp)
    have hzero : (∑ q ∈ Icc 1 ⌊Qof A 3⌋₊,
        (∏ i : Fin 3, ∑ k ∈ Icc 1 ((fun _ : Fin 3 => 0) i), (((range (3 + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)))
          / (q : ℝ) ^ (3 : ℕ)) = 0 := by simp
    rw [hzero] at h
    have hx : (0 : ℝ) < (3 : ℝ) / Real.log 3 ^ (100 * A) := by
      have := Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < Real.log 3) (100 * A)
      positivity
    have h8 : (0 : ℝ) ≤ Hn ⌊Qof A 3⌋₊ ^ 8 * (CL * ((3 : ℝ) / Real.log 3 ^ (100 * A))) ^ 3 := by
      convert h using 2 <;> ring
    have hcub : (0 : ℝ) ≤ (CL * ((3 : ℝ) / Real.log 3 ^ (100 * A))) ^ 3 :=
      (mul_nonneg_iff_of_pos_left (pow_pos hHnpos 8)).mp h8
    have hcl : (0 : ℝ) ≤ CL * ((3 : ℝ) / Real.log 3 ^ (100 * A)) := by
      rcases le_total 0 (CL * ((3 : ℝ) / Real.log 3 ^ (100 * A))) with hpos | hneg
      · exact hpos
      · rcases lt_trichotomy (CL * ((3 : ℝ) / Real.log 3 ^ (100 * A))) 0 with hlt | heq | hgt
        · exfalso
          have h2 : (0 : ℝ) < (CL * ((3 : ℝ) / Real.log 3 ^ (100 * A))) *
              (CL * ((3 : ℝ) / Real.log 3 ^ (100 * A))) := by nlinarith
          have h3 : (CL * ((3 : ℝ) / Real.log 3 ^ (100 * A))) ^ 3 < 0 := by
            have h4 : (CL * ((3 : ℝ) / Real.log 3 ^ (100 * A))) ^ 3 =
                (CL * ((3 : ℝ) / Real.log 3 ^ (100 * A))) *
                  (CL * ((3 : ℝ) / Real.log 3 ^ (100 * A))) *
                  (CL * ((3 : ℝ) / Real.log 3 ^ (100 * A))) := by ring
            rw [h4]
            nlinarith
          linarith
        · linarith
        · exact hgt.le
    exact (mul_nonneg_iff_of_pos_right hx).mp hcl
  refine ⟨16 * (40 * A) ^ 8 * (1 + 2 * π) ^ 3 * CL ^ 3 + 1024000 * (1 + 2 * π) ^ 3 * A ^ 3,
    3, fun N hodd hN => ?_⟩
  have hN3 : 3 ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN0]
    nlinarith [Real.exp_one_lt_d9]
  have hLpos : 0 < Real.log N := by linarith
  have hQnn : 0 ≤ Qof A N := Real.rpow_nonneg hLpos.le _
  have hK1le : ((cutoff (10 ^ 4 * A) N : ℕ) : ℝ) ≤
      Real.sqrt N * Real.log N ^ (-(10 ^ 4 * A)) := by
    rw [cutoff]
    exact Nat.floor_le (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hLpos.le _))
  have hHn40 : Hn ⌊Qof A N⌋₊ ≤ 40 * A * Real.log N := by
    have h1 : Hn ⌊Qof A N⌋₊ ≤ 1 + Real.log ((⌊Qof A N⌋₊ : ℕ) : ℝ) := Hn_le _
    have h2 : Real.log ((⌊Qof A N⌋₊ : ℕ) : ℝ) ≤ 20 * A * Real.log N := by
      rcases Nat.eq_zero_or_pos ⌊Qof A N⌋₊ with h | h
      · rw [h]
        simp only [Nat.cast_zero, Real.log_zero]
        nlinarith [hLpos]
      · refine le_trans (Real.log_le_log (by exact_mod_cast h) (Nat.floor_le hQnn)) ?_
        unfold Qof
        rw [Real.log_rpow hLpos]
        have h3 : Real.log (Real.log N) ≤ Real.log N := Real.log_le_self hLpos.le
        exact mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 20 * A)
    have h3 : (1 : ℝ) ≤ 20 * A * Real.log N := by nlinarith [hA, hL1]
    linarith
  have h1 := mean_le_cube_k7q2 A hA hN3
  have hsplit : (∑ q ∈ Icc 1 ⌊Qof A N⌋₊,
      ((∑ k ∈ Icc 1 (cutoff (10 ^ 4 * A) N), (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) +
        (cutoff (10 ^ 4 * A) N : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q)) ^ 3)
      ≤ 8 * (∑ q ∈ Icc 1 ⌊Qof A N⌋₊,
          (∑ k ∈ Icc 1 (cutoff (10 ^ 4 * A) N), (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) ^ 3)
        + 8 * ((cutoff (10 ^ 4 * A) N : ℝ) ^ 3 *
          (∑ q ∈ Icc 1 ⌊Qof A N⌋₊, ((Real.log q / Real.log 2 * Real.log N) / q) ^ 3)) := by
    have hp : ∀ q ∈ Icc 1 ⌊Qof A N⌋₊,
        ((∑ k ∈ Icc 1 (cutoff (10 ^ 4 * A) N), (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) +
          (cutoff (10 ^ 4 * A) N : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q)) ^ 3
        ≤ 8 * ((∑ k ∈ Icc 1 (cutoff (10 ^ 4 * A) N), (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) ^ 3 +
          ((cutoff (10 ^ 4 * A) N : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q)) ^ 3) := by
      intro q hq
      refine add_cube_le_k7q2 ?_ ?_
      · exact Finset.sum_nonneg (fun _ _ => thetaError_nonneg_k7q2 _ _)
      · refine mul_nonneg (Nat.cast_nonneg _) ?_
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
        exact div_nonneg (mul_nonneg (div_nonneg (Real.log_natCast_nonneg q)
          (by linarith [Real.log_two_gt_d9])) hLpos.le) hq0.le
    refine (Finset.sum_le_sum hp).trans (le_of_eq ?_)
    have hstep : ∀ q, 8 * ((∑ k ∈ Icc 1 (cutoff (10 ^ 4 * A) N),
          (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) ^ 3 +
          ((cutoff (10 ^ 4 * A) N : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q)) ^ 3)
        = 8 * (∑ k ∈ Icc 1 (cutoff (10 ^ 4 * A) N), (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) ^ 3
          + (8 * (cutoff (10 ^ 4 * A) N : ℝ) ^ 3) *
            ((Real.log q / Real.log 2 * Real.log N) / q) ^ 3 := by
      intro q
      rw [mul_pow]
      ring
    simp only [hstep, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hT := sum_T_cube_le_k7q2 (A := A) (CL := CL) hA hN3 hCL
  have hc := sum_c_cube_le_k7q2 (A := A) hA hN3
  have hK13 : ((cutoff (10 ^ 4 * A) N : ℕ) : ℝ) ^ 3 ≤
      (Real.sqrt N * Real.log N ^ (-(10 ^ 4 * A))) ^ 3 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hK1le 3
  have hbound : (∑ q ∈ Icc 1 ⌊Qof A N⌋₊,
      ((∑ k ∈ Icc 1 (cutoff (10 ^ 4 * A) N), (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) +
        (cutoff (10 ^ 4 * A) N : ℝ) * ((Real.log q / Real.log 2 * Real.log N) / q)) ^ 3)
      ≤ 8 * (Qof A N ^ 3 * (Hn ⌊Qof A N⌋₊ ^ 8 *
            (CL * (N : ℝ) * Real.log N ^ (-(100 * A))) ^ 3))
        + 8 * (Real.sqrt N * Real.log N ^ (-(10 ^ 4 * A))) ^ 3 *
            (8 * Real.log N ^ 3 * (20 * A * Real.log N) ^ 3 * Qof A N) := by
    refine hsplit.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left hT (by norm_num)
    · have hCs : (0 : ℝ) ≤ ∑ q ∈ Icc 1 ⌊Qof A N⌋₊,
          ((Real.log q / Real.log 2 * Real.log N) / q) ^ 3 :=
        Finset.sum_nonneg (fun q _ => pow_nonneg
          (div_nonneg (mul_nonneg (div_nonneg (Real.log_natCast_nonneg q)
            (by linarith [Real.log_two_gt_d9])) hLpos.le) (by positivity)) 3)
      have hstep1 : 8 * ((cutoff (10 ^ 4 * A) N : ℕ) : ℝ) ^ 3
          ≤ 8 * (Real.sqrt N * Real.log N ^ (-(10 ^ 4 * A))) ^ 3 :=
        mul_le_mul_of_nonneg_left hK13 (by norm_num)
      have hstep2 : 8 * (((cutoff (10 ^ 4 * A) N : ℕ) : ℝ) ^ 3 *
            (∑ q ∈ Icc 1 ⌊Qof A N⌋₊, ((Real.log q / Real.log 2 * Real.log N) / q) ^ 3))
          ≤ 8 * ((Real.sqrt N * Real.log N ^ (-(10 ^ 4 * A))) ^ 3 *
            (∑ q ∈ Icc 1 ⌊Qof A N⌋₊, ((Real.log q / Real.log 2 * Real.log N) / q) ^ 3)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hK13 hCs) (by norm_num)
      have hstep3 : 8 * ((Real.sqrt N * Real.log N ^ (-(10 ^ 4 * A))) ^ 3 *
            (∑ q ∈ Icc 1 ⌊Qof A N⌋₊, ((Real.log q / Real.log 2 * Real.log N) / q) ^ 3))
          ≤ 8 * ((Real.sqrt N * Real.log N ^ (-(10 ^ 4 * A))) ^ 3 *
            (8 * Real.log N ^ 3 * (20 * A * Real.log N) ^ 3 * Qof A N)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hc (by positivity)) (by norm_num)
      refine hstep2.trans (hstep3.trans (le_of_eq ?_))
      ring
  have harith := arith_two_terms_k7q2 (A := A) (CL := CL) (Q := Qof A N) (L := Real.log N)
    (hN := (N : ℝ)) hA hCL0 hN rfl rfl
    (mul_nonneg (Real.rpow_nonneg hLpos.le _) (Real.sqrt_nonneg N)) hHn40 (Hn_nonneg _)
  have hCnn : (0 : ℝ) ≤ (2 * Qof A N / N) * ((1 + 2 * π) * Qof A N) ^ 3 :=
    mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hQnn) (Nat.cast_nonneg N))
      (pow_nonneg (mul_nonneg (by positivity) hQnn) 3)
  exact h1.trans ((mul_le_mul_of_nonneg_left hbound hCnn).trans harith)

/-- LEAF. Halupczok page 10 to 11, O3, the positive scalar rectangular mean.
Only real theta discrepancies, totients, logarithms and natural modulus sums occur.
There are no prime polynomials, rational phases, residue variables, signed weights
or integrals in this arithmetic leaf. The bad prime profile is explicit. OPEN. -/
theorem cubic_scalar_mean_k7q2 :
    ∀ A : ℝ, 10 ^ 4 ≤ A → ∃ C N₀ : ℝ, ∀ N : ℕ, Odd N → N₀ ≤ N →
      (∑ k₁ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N),
    ∑ k₂ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N),
      ∑ k₃ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff3 (10 ^ 4 * A) N),
        (∑ q ∈ Icc 1 ⌊(Qof A N)⌋₊, ((2 * (Qof A N) / N) * (if 3 = 1 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if 3 = 2 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if 3 = 3 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) else 0)))) ≤ C * (N : ℝ) ^ 2 * Real.log N ^ (-A) :=
  cubic_scalar_mean_proof_k7q2

/-- Halupczok page 10 to 11, O3, after discrete partial summation on page 7.
Estimate only the static positive degree 3 rational prefix discrepancy average.
There is no beta variable, integral or arbitrary lambda. The full prime interval
and the fixed third residue retain the sealed 2009 adaptation.
CONDITIONAL ON cubic_scalar_mean_k7q2. -/
theorem cubic_prefix_mean_k7q2 :
    ∀ A : ℝ, 10 ^ 4 ≤ A → ∀ l₃ : ℕ, 1 ≤ l₃ →
      ∃ C N₀ : ℝ, ∀ N : ℕ, Odd N → N₀ ≤ N →
        EF (fun k l => (∑ q ∈ Icc 1 ⌊(Qof A N)⌋₊, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
    ((2 * |1 / ((q : ℝ) * (τof A N))|) * (if 3 = 1 then ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖)))
  else if 3 = 2 then ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖))) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖)))
  else if 3 = 3 then ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖))) else 0))))
          (fun _ => 1) l₃ (10 ^ 4 * A) N ≤ C * (N : ℝ) ^ 2 * Real.log N ^ (-A) := by
  intro A hA l₃ hl₃
  obtain ⟨C, N₀, h⟩ := cubic_scalar_mean_k7q2 A hA
  refine ⟨C, max N₀ 3, fun N hodd hN => ?_⟩
  have hN3 : (3 : ℝ) ≤ N := (le_max_right _ _).trans hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hL : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN0]
    linarith [Real.exp_one_lt_d9]
  have hQ : 1 ≤ Qof A N := Real.one_le_rpow hL (by linarith)
  exact (prefix_mean_le_scalar_k7q2 3 A N l₃ hQ (by exact_mod_cast (show (1 : ℝ) ≤ N by linarith))).trans
    (h N hodd ((le_max_left _ _).trans hN))

/-- The exact sealed degree 3 remainder statement.
CONDITIONAL ON the static positive prefix mean. No new integral estimate is assumed. -/
theorem cubic_remainder_mean_k7q2 :
    ∀ A : ℝ, 10 ^ 4 ≤ A → ∀ l₃ : ℕ, 1 ≤ l₃ →
      ∃ C N₀ : ℝ, ∀ lam : ℕ → ℝ, (∀ k, |lam k| ≤ 1) →
        ∀ N : ℕ, Odd N → N₀ ≤ N →
          EF (fun k l => ((∑ q ∈ Icc 1 ⌊(Qof A N)⌋₊, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
    ∫ β in (-1 / ((q : ℝ) * (τof A N)))..(1 / ((q : ℝ) * (τof A N))),
      (if 3 = 1 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if 3 = 2 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if 3 = 3 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) else 0) *
          ee (-((N : ℝ) * ((a : ℝ) / q + β)))).re))
            lam l₃ (10 ^ 4 * A) N ≤ C * (N : ℝ) ^ 2 * Real.log N ^ (-A) := by
  intro A hA l₃ hl₃
  obtain ⟨C, N₀, h⟩ := cubic_prefix_mean_k7q2 A hA l₃ hl₃
  exact ⟨C, N₀, fun lam hlam N hodd hN =>
    (error_mean_bound_k7q2 3 A lam l₃ N hlam).trans (h N hodd hN)⟩

end K7q2Proof.Decomp346c

namespace K7q2Proof.Bridge

/-- Halupczok pages 7 to 11, progression replacement over the copied model. -/
theorem progression_replacement_k7q2 :
    ∀ A : ℝ, 10 ^ 4 ≤ A → ∀ l₃ : ℕ, 1 ≤ l₃ →
      ∃ C N₀ : ℝ, ∀ lam : ℕ → ℝ, (∀ k, |lam k| ≤ 1) →
        ∀ N : ℕ, Odd N → N₀ ≤ N →
          EF (fun k l => RM (Qof A N) (τof A N) k l N -
            (∑ q ∈ Icc 1 ⌊Qof A N⌋₊,
            ssTerm k l N q / (∏ i : Fin 3, ((k i).totient : ℂ)) *
              (∫ β in (-1 / ((q : ℝ) * (τof A N)))..(1 / ((q : ℝ) * (τof A N))),
                (∑ m ∈ Icc 1 N, ee (β * m)) ^ 3 * ee (-((N : ℝ) * β)))).re) lam l₃ (10 ^ 4 * A) N ≤
              C * (N : ℝ) ^ 2 * Real.log N ^ (-A) := by
  intro A hA l₃ hl₃
  obtain ⟨Ng, hg⟩ := K7q2Proof.Decomp314a.rational_arc_expansion_k7q2 A hA
  obtain ⟨C₁, N₁, h₁⟩ := K7q2Proof.Decomp346a.linear_remainder_mean_k7q2 A hA l₃ hl₃
  obtain ⟨C₂, N₂, h₂⟩ := K7q2Proof.Decomp346b.quadratic_remainder_mean_k7q2 A hA l₃ hl₃
  obtain ⟨C₃, N₃, h₃⟩ := K7q2Proof.Decomp346c.cubic_remainder_mean_k7q2 A hA l₃ hl₃
  refine ⟨C₁ + C₂ + C₃, max Ng (max N₁ (max N₂ N₃)), ?_⟩
  intro lam hlam N hodd hN
  have hNg : Ng ≤ N := (le_max_left _ _).trans hN
  have hNs := (le_max_right _ _).trans hN
  have hN₁ := (le_max_left _ _).trans hNs
  have hNs' := (le_max_right _ _).trans hNs
  have hN₂ := (le_max_left _ _).trans hNs'
  have hN₃ := (le_max_right _ _).trans hNs'
  simp_rw [hg N hNg]
  have hs := EF_add_le
    (fun k l => (((∑ q ∈ Icc 1 ⌊(Qof A N)⌋₊, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
    ∫ β in (-1 / ((q : ℝ) * (τof A N)))..(1 / ((q : ℝ) * (τof A N))),
      (if 1 = 1 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if 1 = 2 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if 1 = 3 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) else 0) *
          ee (-((N : ℝ) * ((a : ℝ) / q + β)))).re)) +
      (((∑ q ∈ Icc 1 ⌊(Qof A N)⌋₊, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
    ∫ β in (-1 / ((q : ℝ) * (τof A N)))..(1 / ((q : ℝ) * (τof A N))),
      (if 2 = 1 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if 2 = 2 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if 2 = 3 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) else 0) *
          ee (-((N : ℝ) * ((a : ℝ) / q + β)))).re)))
    (fun k l => (((∑ q ∈ Icc 1 ⌊(Qof A N)⌋₊, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
    ∫ β in (-1 / ((q : ℝ) * (τof A N)))..(1 / ((q : ℝ) * (τof A N))),
      (if 3 = 1 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if 3 = 2 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if 3 = 3 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) else 0) *
          ee (-((N : ℝ) * ((a : ℝ) / q + β)))).re))) lam l₃ (10 ^ 4 * A) N
  have ht := EF_add_le
    (fun k l => (((∑ q ∈ Icc 1 ⌊(Qof A N)⌋₊, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
    ∫ β in (-1 / ((q : ℝ) * (τof A N)))..(1 / ((q : ℝ) * (τof A N))),
      (if 1 = 1 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if 1 = 2 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if 1 = 3 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) else 0) *
          ee (-((N : ℝ) * ((a : ℝ) / q + β)))).re)))
    (fun k l => (((∑ q ∈ Icc 1 ⌊(Qof A N)⌋₊, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
    ∫ β in (-1 / ((q : ℝ) * (τof A N)))..(1 / ((q : ℝ) * (τof A N))),
      (if 2 = 1 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if 2 = 2 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if 2 = 3 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) else 0) *
          ee (-((N : ℝ) * ((a : ℝ) / q + β)))).re))) lam l₃ (10 ^ 4 * A) N
  have hb₁ := h₁ lam hlam N hodd hN₁
  have hb₂ := h₂ lam hlam N hodd hN₂
  have hb₃ := h₃ lam hlam N hodd hN₃
  nlinarith

end K7q2Proof.Bridge
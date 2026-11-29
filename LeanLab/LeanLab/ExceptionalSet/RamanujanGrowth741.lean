/-
Pintz and Althöfer page 8, display 4.16.
AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.RamanujanResidual741

namespace LeanLab.ExceptionalSet.RamanujanGrowth741

open Finset Real AddCircle BG2026.Decomp522a
open PintzAlthofer2026Model PintzAlthofer2026Coef PintzAlthofer2026Tail LeanLab.Routes.R5060

/-- The model reconstructs the complete Ramanujan series uniformly for positive n up to X. -/
theorem model_growth_series (η : ℝ) (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ X n : ℕ, 4 ≤ X → 1 ≤ n → n ≤ X →
      ‖fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) (n : ℤ) -
        ((Real.exp (-(n:ℝ)/X) * (n:ℝ) * (∑' q : ℕ, bS n q) : ℝ) : ℂ)‖ ≤
        K * (X:ℝ)^(3/4 + η) := by
  obtain ⟨C, hC, h415⟩ := LeanLab.ExceptionalSet.PintzAlthofer2026Sum415.sum415
  obtain ⟨D, hD, hd⟩ := divisor_square_power (η/2) (by positivity)
  let L : ℝ := 1 + 1 / Real.log 2
  let G : ℝ := (1 + 2 / (η/2))^2
  let H : ℝ := 2*C*Real.exp 1*L + 24
  have hL : 0 < L := by dsimp [L]; positivity
  have hG : 0 < G := by dsimp [G]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  refine ⟨H*D*G, by positivity, ?_⟩
  intro X n hX hn hnX
  let P := Nat.sqrt X
  obtain ⟨hp, hpX, h2p, hfour⟩ := sqrt_cutoff_bounds X hX
  have hp1 : 1 ≤ P := by dsimp [P]; omega
  have hp0 : (0:ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hX0 : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hX1 : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hlogX : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg hX1
  have hlogP : 0 ≤ Real.log (P:ℝ) := Real.log_nonneg (by exact_mod_cast hp1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlPX : Real.log (P:ℝ) ≤ Real.log (X:ℝ) :=
    Real.log_le_log hp0 (by exact_mod_cast hpX)
  let T : ℝ := (n.divisors.card:ℝ)^2
  let M : ℝ := (1+Real.log (X:ℝ))^2
  let R : ℝ := (X:ℝ)^(3/4:ℝ)
  have hM : 1 ≤ M := by dsimp [M]; nlinarith [sq_nonneg (Real.log (X:ℝ))]
  have hlogs : (1+Real.log (P:ℝ)/Real.log 2)*(1+Real.log (P:ℝ)) ≤ L*M := by
    have hl : 1+Real.log (P:ℝ)/Real.log 2 ≤ L*(1+Real.log (X:ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right hlPX (inv_nonneg.mpr hlog2.le)
      dsimp [L]
      simp only [div_eq_mul_inv, one_mul]
      nlinarith [inv_nonneg.mpr hlog2.le]
    calc _ ≤ (L*(1+Real.log (X:ℝ)))*(1+Real.log (X:ℝ)) :=
        mul_le_mul hl (by linarith) (by linarith) (by positivity)
      _ = _ := by dsimp [M]; ring
  have hsum : (∑ q ∈ Icc 1 P, (q:ℝ)*|bS n q|) ≤ C*Real.exp 1*L*T*M := by
    calc _ ≤ ∑ q ∈ Icc 1 P,
          (q:ℝ)*|LeanLab.HeathBrown1985.ramanujan q n| /(Nat.totient q:ℝ)^2 := by
            apply sum_le_sum
            intro q hq
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left (abs_bS_le n q (mem_Icc.mp hq).1) (Nat.cast_nonneg _)
      _ ≤ C*(Real.exp 1*(1+Real.log P/Real.log 2))*T*(1+Real.log P) := h415 n P hn
      _ = (C*Real.exp 1*T)*((1+Real.log P/Real.log 2)*(1+Real.log P)) := by ring
      _ ≤ (C*Real.exp 1*T)*(L*M) := mul_le_mul_of_nonneg_left hlogs (by positivity)
      _ = _ := by ring
  obtain ⟨hquot, hsquot⟩ := sqrt_cutoff_quotients X hX
  have hden : (X:ℝ)/(2*Real.pi^2*P) ≤ 2*R := by
    have hpi : (1:ℝ) ≤ 2*Real.pi^2 := by nlinarith [Real.pi_gt_three]
    have hpden : (P:ℝ) ≤ 2*Real.pi^2*P := by
      simpa using mul_le_mul_of_nonneg_right hpi hp0.le
    exact (div_le_div_of_nonneg_left hX0.le hp0 hpden).trans hquot
  have hbeta : (∑ q ∈ Icc 1 P, |bS n q| *((q:ℝ)*X/(2*Real.pi^2*P))) ≤
      (2*R)*(C*Real.exp 1*L*T*M) := by
    calc _ = ((X:ℝ)/(2*Real.pi^2*P)) * ∑ q ∈ Icc 1 P, (q:ℝ)*|bS n q| := by
          rw [mul_sum]
          apply sum_congr rfl
          intro q hq
          ring
      _ ≤ _ := mul_le_mul hden hsum (by positivity) (by positivity)
  have hA : (n:ℝ)*Real.exp (-(n:ℝ)/X) ≤ X := by
    have he : Real.exp (-(n:ℝ)/X) ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hX0.le)
    have hm := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) n)
    have hnXr : (n:ℝ) ≤ X := by exact_mod_cast hnX
    nlinarith
  have htail : ((n:ℝ)*Real.exp (-(n:ℝ)/X)) * (12*T/Real.sqrt P) ≤ 24*T*M*R := by
    calc _ ≤ (X:ℝ) * (12*T/Real.sqrt P) := mul_le_mul_of_nonneg_right hA (by positivity)
      _ = 12*T*((X:ℝ)/Real.sqrt P) := by ring
      _ ≤ 12*T*(2*R) := mul_le_mul_of_nonneg_left hsquot (by positivity)
      _ ≤ 24*T*M*R := by
        have hm := mul_le_mul_of_nonneg_left hM (show 0 ≤ 24*T*R by positivity)
        nlinarith
  have hb := RamanujanResidual741.model_error_series n P X hn hp1 hX0 (by exact_mod_cast h2p)
  have hbase : ‖fourierCoeff (Vfun X P P) (n:ℤ) -
      ((Real.exp (-(n:ℝ)/X)*(n:ℝ)*(∑' q : ℕ, bS n q):ℝ):ℂ)‖ ≤ H*T*M*R := by
    have hh := add_le_add hbeta htail
    exact hb.trans (hh.trans_eq (by dsimp [H]; ring))
  have hdX : T ≤ D*(X:ℝ)^(η/2) := hd n X hn hnX
  have hlX : M ≤ G*(X:ℝ)^(η/2) := log_square_power (η/2) (by positivity) hX1
  calc _ ≤ H*T*M*R := hbase
    _ ≤ H*(D*(X:ℝ)^(η/2))*(G*(X:ℝ)^(η/2))*R := by gcongr
    _ = _ := by
      have he : (X:ℝ)^(η/2)*(X:ℝ)^(η/2)*(X:ℝ)^(3/4:ℝ) = (X:ℝ)^(3/4+η) := by
        rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]
        congr 1
        ring
      dsimp [R]
      calc _ = (H*D*G)*((X:ℝ)^(η/2)*(X:ℝ)^(η/2)*(X:ℝ)^(3/4:ℝ)) := by ring
        _ = _ := by rw [he]

#print axioms model_growth_series

end LeanLab.ExceptionalSet.RamanujanGrowth741

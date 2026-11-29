import LeanLab.ExceptionalSet.PintzAlthofer2026Sup
import LeanLab.ExceptionalSet.PintzAlthofer2026Coef
import LeanLab.ExceptionalSet.Feed1122DivisorEnvelopeTools

/-!
The odd frequencies of the cut arc model. The local factor at two vanishes.
Pintz and Althöfer 2026 page 8 displays 4.14 to 4.16.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwShort

open Finset Real AddCircle
open LeanLab.Routes.R5060 (bS bS_euler one_add_bS_prime)
open LeanLab.ExceptionalSet.PintzAlthofer2026Model (Vfun fourierCoeff_Vfun)
open LeanLab.ExceptionalSet.PintzAlthofer2026Beta (vTrunc vTrunc_approx)
open LeanLab.ExceptionalSet.PintzAlthofer2026Coef (abs_bS_le trunc_eq)
open LeanLab.ExceptionalSet.PintzAlthofer2026Tail (tail_sum)
open LeanLab.ExceptionalSet.PintzAlthofer2026Sum415 (sum415)

/-- Pintz and Althöfer page 8, displays 4.15 and 4.16. The finite Euler product
has zero local factor at two on odd indices. The modulus tail bounds the initial sum. -/
theorem odd_truncated_weight (n Q : ℕ) (hn : 1 ≤ n) (hodd : ¬ Even n) (hQ : 2 ≤ Q) :
    |∑ q ∈ Icc 1 Q, bS n q| ≤ 12 * (n.divisors.card : ℝ) ^ 2 / Real.sqrt Q := by
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hzero : ∑ d ∈ (primorial Q).divisors, bS n d = 0 := by
    rw [bS_euler]
    have hm : 2 ∈ Nat.primesLE Q := Nat.mem_primesLE.mpr ⟨hQ, Nat.prime_two⟩
    apply prod_eq_zero hm
    rw [one_add_bS_prime Nat.prime_two, ite_eq_right (fun h => hodd (even_iff_two_dvd.mpr h))]
    norm_num
  rw [trunc_eq, hzero, zero_sub, abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun q hq => abs_bS_le n q ?_).trans ?_)
  · exact by have := (mem_filter.mp hq).2; omega
  · apply tail_sum n hn hQpos
    intro q hq
    exact_mod_cast (mem_filter.mp hq).2

set_option maxHeartbeats 600000 in
private theorem odd_model_coeff_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 4 ≤ X → ∀ n : ℕ, 1 ≤ n → n ≤ X → ¬ Even n →
      ‖fourierCoeff (Vfun X X.sqrt X.sqrt) n‖ ≤ C * (X : ℝ) ^ (3 / 4 + ε / 2) := by
  let s := ε / 8
  have hs : 0 < s := by dsimp [s]; positivity
  let k := Nat.ceil (1 / s)
  have hk : 1 ≤ k := Nat.one_le_ceil_iff.mpr (by positivity)
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hks : ((k : ℝ)⁻¹) ≤ s := by
    have h := Nat.le_ceil (1 / s)
    rw [← one_div, div_le_iff₀ hkR]
    simpa only [mul_comm] using (div_le_iff₀ hs).mp h
  obtain ⟨D, hD, hτ⟩ := LeanLab.HeathBrown1985.card_divisors_le_rpow k hk
  obtain ⟨A, hA, h415⟩ := sum415
  let L₁ := 1 + 1 / (s * Real.log 2)
  let L₂ := 1 + 1 / s
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL₁ : 0 ≤ L₁ := by dsimp [L₁]; positivity
  have hL₂ : 0 ≤ L₂ := by dsimp [L₂]; positivity
  let K := A * Real.exp 1 * L₁ * D ^ 2 * L₂
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨2 * K + 24 * D ^ 2, by positivity, fun X hX n hn hnX hodd => ?_⟩
  let Q := X.sqrt
  have hQ2 : 2 ≤ Q := Nat.le_sqrt'.mpr (by simpa using hX)
  have hQ2R : (2 : ℝ) ≤ Q := by exact_mod_cast hQ2
  have hQpos : (0 : ℝ) < Q := by linarith
  have hQle : (Q : ℝ) ≤ X := by exact_mod_cast Nat.sqrt_le_self X
  have hQsq : (Q : ℝ) ^ 2 ≤ X := by exact_mod_cast Nat.sqrt_le' X
  have hQbound : (2 : ℝ) * Q ≤ X := by nlinarith [mul_le_mul_of_nonneg_right hQ2R hQpos.le]
  have hQsucc : (X : ℝ) < ((Q : ℝ) + 1) ^ 2 := by
    exact_mod_cast (show X < (Q + 1) ^ 2 from Nat.lt_succ_sqrt' X)
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hRoot : Real.sqrt (X : ℝ) ≤ 2 * Q := by
    have h := (Real.sqrt_lt' (show (0 : ℝ) < Q + 1 by positivity)).mpr hQsucc
    linarith
  let a := (X : ℝ) ^ s
  have ha : 1 ≤ a := Real.one_le_rpow hX1 hs.le
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnXr : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast hnX
  have hτa : (n.divisors.card : ℝ) ≤ D * a := by
    refine (hτ n hn).trans (mul_le_mul_of_nonneg_left ?_ hD.le)
    exact (Real.rpow_le_rpow_of_exponent_le hn1 hks).trans (Real.rpow_le_rpow (by positivity) hnXr hs.le)
  have hQA : Real.log Q ≤ a / s := (Real.log_le_log hQpos hQle).trans (Real.log_le_rpow_div hXpos.le hs)
  have hL₁a : 1 + Real.log Q / Real.log 2 ≤ L₁ * a := by
    calc
      _ ≤ a + (a / s) / Real.log 2 := add_le_add ha (div_le_div_of_nonneg_right hQA hl2.le)
      _ = _ := by dsimp [L₁]; rw [div_div]; ring
  have hL₂a : 1 + Real.log Q ≤ L₂ * a := by
    calc
      _ ≤ a + a / s := add_le_add ha hQA
      _ = _ := by dsimp [L₂]; ring
  have hlogQ : 0 ≤ Real.log Q := Real.log_natCast_nonneg _
  have ha2 : a ^ 2 = (X : ℝ) ^ (2 * s) := by
    dsimp [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
    congr 1
    push_cast
    ring
  have ha4 : a ^ 4 = (X : ℝ) ^ (4 * s) := by
    dsimp [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
    congr 1
    push_cast
    ring
  have hweighted : ∑ q ∈ Icc 1 Q, (q : ℝ) * |bS n q| ≤ K * a ^ 4 := by
    calc
      _ ≤ ∑ q ∈ Icc 1 Q, (q : ℝ) * |LeanLab.HeathBrown1985.ramanujan q n| / (q.totient : ℝ) ^ 2 := by
        refine sum_le_sum fun q hq => ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (abs_bS_le n q (mem_Icc.mp hq).1) (Nat.cast_nonneg _)
      _ ≤ A * (Real.exp 1 * (1 + Real.log Q / Real.log 2)) * (n.divisors.card : ℝ) ^ 2 * (1 + Real.log Q) := h415 n Q hn
      _ ≤ A * (Real.exp 1 * (L₁ * a)) * (D * a) ^ 2 * (L₂ * a) := by gcongr
      _ = _ := by dsimp [K]; ring
  let w : ℕ → ℂ := fun q => (bS n q : ℂ)
  let u := (n : ℝ) * Real.exp (-(n : ℝ) / X)
  have hterm : 0 ≤ u := by dsimp [u]; positivity
  have htermX : u ≤ X := by
    have hexp : Real.exp (-(n : ℝ) / X) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hXpos.le)
    exact ((mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg n)).trans_eq (mul_one _)).trans hnXr
  have hsingle : ‖∑ q ∈ Icc 1 Q, w q‖ ≤ 12 * D ^ 2 * a ^ 2 / Real.sqrt Q := by
    rw [show (∑ q ∈ Icc 1 Q, w q) = ((∑ q ∈ Icc 1 Q, bS n q : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
    refine (odd_truncated_weight n Q hn hodd hQ2).trans ?_
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    calc
      _ ≤ 12 * (D * a) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hτa 2) (by norm_num)
      _ = _ := by ring
  have hXQ : (X : ℝ) / (2 * π ^ 2 * Q) ≤ 2 * Real.sqrt X := by
    have hp : (1 : ℝ) ≤ 2 * π ^ 2 := by nlinarith only [Real.pi_gt_three]
    have hqd : (Q : ℝ) ≤ 2 * π ^ 2 * Q := by nlinarith [mul_le_mul_of_nonneg_right hp hQpos.le]
    refine (div_le_div_of_nonneg_left hXpos.le hQpos hqd).trans ?_
    rw [div_le_iff₀ hQpos]
    calc
      (X : ℝ) = Real.sqrt X * Real.sqrt X := by rw [← pow_two, Real.sq_sqrt hXpos.le]
      _ ≤ Real.sqrt X * (2 * Q) := mul_le_mul_of_nonneg_left hRoot (Real.sqrt_nonneg X)
      _ = _ := by ring
  have her : ‖vTrunc X Q Q w n - (u : ℂ) * ∑ q ∈ Icc 1 Q, w q‖ ≤
      2 * K * (X : ℝ) ^ (3 / 4 + ε / 2) := by
    have he := vTrunc_approx hXpos hQpos (show (0 : ℝ) < n by linarith) Q w
    have heq : (∑ q ∈ Icc 1 Q, ‖w q‖ * (q * (X : ℝ) / (2 * π ^ 2 * Q))) =
        ((X : ℝ) / (2 * π ^ 2 * Q)) * ∑ q ∈ Icc 1 Q, (q : ℝ) * |bS n q| := by
      rw [mul_sum]
      refine sum_congr rfl fun q _ => ?_
      simp only [w, Complex.norm_real, Real.norm_eq_abs]
      ring
    rw [heq] at he
    refine he.trans ?_
    calc
      _ ≤ (2 * Real.sqrt X) * (K * a ^ 4) := mul_le_mul hXQ hweighted (by positivity) (by positivity)
      _ = 2 * K * (X : ℝ) ^ (1 / 2 + 4 * s) := by
        rw [Real.rpow_add hXpos, ← Real.sqrt_eq_rpow, ha4]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (by dsimp [s]; linarith)) (by positivity)
  have hQuarter : (X : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt X) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hXpos.le]
    congr 1
    norm_num
  have hinv : 1 / Real.sqrt Q ≤ 2 / (X : ℝ) ^ (1 / 4 : ℝ) := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hQpos) (by positivity), one_mul, hQuarter]
    calc
      _ ≤ Real.sqrt (2 * Q) := Real.sqrt_le_sqrt hRoot
      _ = Real.sqrt 2 * Real.sqrt Q := Real.sqrt_mul (by norm_num) _
      _ ≤ _ := mul_le_mul_of_nonneg_right ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num)) (Real.sqrt_nonneg _)
  have hmain : ‖(u : ℂ) * ∑ q ∈ Icc 1 Q, w q‖ ≤ 24 * D ^ 2 * (X : ℝ) ^ (3 / 4 + ε / 2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hterm]
    calc
      _ ≤ (X : ℝ) * (12 * D ^ 2 * a ^ 2 / Real.sqrt Q) :=
        mul_le_mul htermX hsingle (norm_nonneg _) hXpos.le
      _ = (12 * D ^ 2 * (X : ℝ) * a ^ 2) * (1 / Real.sqrt Q) := by ring
      _ ≤ (12 * D ^ 2 * (X : ℝ) * a ^ 2) * (2 / (X : ℝ) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 24 * D ^ 2 * (X : ℝ) ^ (3 / 4 + 2 * s) := by
        rw [Real.rpow_add hXpos, ← ha2]
        have hpow : (X : ℝ) / (X : ℝ) ^ (1 / 4 : ℝ) = (X : ℝ) ^ (3 / 4 : ℝ) := by
          conv_lhs => enter [1]; rw [← Real.rpow_one (X : ℝ)]
          rw [← Real.rpow_sub hXpos]
          congr 1
          norm_num
        rw [show (12 * D ^ 2 * (X : ℝ) * a ^ 2) *
          (2 / (X : ℝ) ^ (1 / 4 : ℝ)) = 24 * D ^ 2 *
            ((X : ℝ) / (X : ℝ) ^ (1 / 4 : ℝ)) * a ^ 2 by ring, hpow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (by dsimp [s]; linarith)) (by positivity)
  rw [fourierCoeff_Vfun hXpos hQpos.le hQbound]
  set z := vTrunc X Q Q w n
  set y := (u : ℂ) * ∑ q ∈ Icc 1 Q, w q
  calc
    ‖z‖ = ‖z - y + y‖ := congrArg _ (sub_add_cancel z y).symm
    _ ≤ ‖z - y‖ + ‖y‖ := norm_add_le _ _
    _ ≤ _ := (add_le_add her hmain).trans_eq (by ring)

/-- Pintz and Althöfer 2026 page 8 displays 4.14 to 4.16. The local factor at two and the
finite coefficient estimates give the exact short odd model energy input. -/
theorem odd_model_energy (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if 0 ≤ n ∧ n ≤ (X : ℤ) ∧
          n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ)) then
        ‖fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n‖ ^ 2
        else 0)
        ≤ C * (X : ℝ) ^ (5 / 2 + ε) := by
  obtain ⟨C, hC, hcoeff⟩ := odd_model_coeff_bound ε hε
  refine ⟨2 * C ^ 2, by positivity, 4, fun X hX => ?_⟩
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hXpos : (0 : ℝ) < X := by linarith
  let R := (X : ℝ) ^ (3 / 4 + ε / 2)
  have hpower : (X : ℝ) * R ^ 2 = (X : ℝ) ^ (5 / 2 + ε) := by
    have hsq : R ^ 2 = (X : ℝ) ^ ((3 / 4 + ε / 2) * 2) := by
      dsimp [R]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
      norm_cast
    rw [hsq]
    calc
      _ = (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ ((3 / 4 + ε / 2) * 2) := by rw [Real.rpow_one]
      _ = (X : ℝ) ^ (1 + (3 / 4 + ε / 2) * 2) := (Real.rpow_add hXpos ..).symm
      _ = _ := by congr 1; ring
  apply Real.tsum_le_of_sum_le (fun n => by split_ifs <;> positivity)
  intro S
  rw [← sum_filter]
  let T := S.filter (fun n : ℤ => 0 ≤ n ∧ n ≤ (X : ℤ) ∧
    n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ)))
  have hcard : (T.card : ℝ) ≤ 2 * X := by
    have hsub : T ⊆ Icc (0 : ℤ) X := by
      intro n hn
      have hc := (mem_filter.mp hn).2
      exact mem_Icc.mpr ⟨hc.1, hc.2.1⟩
    have h := card_le_card hsub
    rw [Int.card_Icc] at h
    have h' : T.card ≤ X + 1 := by omega
    have hR : (T.card : ℝ) ≤ (X : ℝ) + 1 := by exact_mod_cast h'
    linarith
  have hterm : ∀ n ∈ T, ‖fourierCoeff (Vfun X X.sqrt X.sqrt) n‖ ^ 2 ≤ (C * R) ^ 2 := by
    intro n hn
    obtain ⟨hn0, hnX, hnot⟩ := (mem_filter.mp hn).2
    have hnat : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn0
    have hnatX : n.toNat ≤ X := by omega
    have hodd : ¬ Even n.toNat := by
      intro he
      exact hnot (mem_image.mpr ⟨n.toNat, mem_filter.mpr ⟨mem_range.mpr (by omega), he⟩, hnat⟩)
    have h1 : 1 ≤ n.toNat := by
      by_contra! hh
      have hz : n.toNat = 0 := by omega
      exact hodd (by simp [hz])
    have hc := hcoeff X hX n.toNat h1 hnatX hodd
    rw [hnat] at hc
    exact pow_le_pow_left₀ (norm_nonneg _) hc 2
  calc
    _ ≤ ∑ _ ∈ T, (C * R) ^ 2 := sum_le_sum hterm
    _ = (T.card : ℝ) * (C * R) ^ 2 := by simp
    _ ≤ (2 * (X : ℝ)) * (C * R) ^ 2 := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * C ^ 2 * ((X : ℝ) * R ^ 2) := by ring
    _ = _ := by rw [hpower]

end LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwShort

#print axioms LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwShort.odd_model_energy

#print axioms LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwShort.odd_truncated_weight

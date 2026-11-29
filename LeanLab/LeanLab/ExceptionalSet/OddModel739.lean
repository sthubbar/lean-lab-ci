import LeanLab.ExceptionalSet.PrimeEnergy739

/-!
Odd coefficients of the model on the short frequency window.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwShort

open Finset Real AddCircle
open LeanLab.Routes.R5060
open LeanLab.ExceptionalSet.PintzAlthofer2026Model
open LeanLab.ExceptionalSet.PintzAlthofer2026Coef
open LeanLab.ExceptionalSet.PintzAlthofer2026Tail

/-- For an odd index the factor at two cancels the primorial main term. -/
theorem odd_singular_partial_bound (n P : ℕ) (hn : Odd n) (hP : 2 ≤ P) :
    |∑ q ∈ Icc 1 P, bS n q| ≤ 12 * (n.divisors.card : ℝ)^2 / Real.sqrt P := by
  have h2 : 2 ∈ Nat.primesLE P := by
    rw [Nat.primesLE, Nat.mem_primesBelow]
    exact ⟨by omega, Nat.prime_two⟩
  have hfactor : 1 + bS n 2 = 0 := by
    rw [one_add_bS_prime Nat.prime_two, ite_eq_right (show ¬ 2 ∣ n from
      fun h => (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr h))]
    norm_num
  rw [trunc_eq, bS_euler, ← mul_prod_erase _ _ h2, hfactor, zero_mul, zero_sub, abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun d hd => abs_bS_le n d
    (show 1 ≤ d by have := (mem_filter.mp hd).2; omega))).trans ?_)
  exact tail_sum n hn.pos (show (0 : ℝ) < P by exact_mod_cast (show 0 < P by omega)) _
    (fun q hq => by exact_mod_cast (mem_filter.mp hq).2)

/-- The model has size at most X to the power 3/4 plus an arbitrary positive loss at odd indices. -/
theorem odd_model_coefficient_growth (η : ℝ) (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ X n : ℕ, 4 ≤ X → 1 ≤ n → Odd n → n ≤ X →
      ‖fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) (n : ℤ)‖ ≤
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
  intro X n hX hn hodd hnX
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
  let w : ℕ → ℂ := fun q => ((bS n q : ℝ) : ℂ)
  let A := (n : ℝ) * Real.exp (-(n : ℝ) / X)
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hmain : ‖(A : ℂ) * ∑ q ∈ Icc 1 P, w q‖ ≤ 24*T*M*R := by
    have hw : (∑ q ∈ Icc 1 P, w q) = ((∑ q ∈ Icc 1 P, bS n q : ℝ) : ℂ) := by simp [w]
    rw [hw, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hA0, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (odd_singular_partial_bound n P hodd hp) hA0).trans htail
  have hbase : ‖fourierCoeff (Vfun X P P) (n : ℤ)‖ ≤ H*T*M*R := by
    rw [fourierCoeff_Vfun hX0 hp0.le (by exact_mod_cast h2p)]
    have hb := LeanLab.ExceptionalSet.PintzAlthofer2026Beta.vTrunc_approx hX0 hp0
      (show (0 : ℝ) < n by exact_mod_cast hn) P w
    have herr := hb.trans (by simpa only [w, Complex.norm_real, Real.norm_eq_abs] using hbeta)
    exact (norm_le_insert' _ _).trans ((add_le_add hmain herr).trans_eq (by dsimp [H]; ring))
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

/-- The short odd model coefficients have the energy required off the even window. -/
theorem odd_model_energy_bound : type_of% @leaf_ofw_short_model := by
  classical
  intro ε hε
  obtain ⟨K, hK, hk⟩ := odd_model_coefficient_growth (ε/2) (by positivity)
  refine ⟨K^2, sq_nonneg _, 4, ?_⟩
  intro X hX
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  let S := (Icc 1 X).filter Odd
  let V := Vfun X (Nat.sqrt X) (Nat.sqrt X)
  have hsum : (∑' n : ℤ, if 0 ≤ n ∧ n ≤ (X : ℤ) ∧
      n ∉ ((range (X+1)).filter Even).image (fun k : ℕ => (k : ℤ))
      then ‖fourierCoeff V n‖^2 else 0) = ∑ k ∈ S, ‖fourierCoeff V (k : ℤ)‖^2 := by
    rw [← odd_window_tsum_eq X (fun k => ‖fourierCoeff V (k : ℤ)‖^2)]
    apply tsum_congr
    intro n
    split_ifs with h
    · rw [Int.toNat_of_nonneg h.1]
    · rfl
  rw [hsum]
  have hcard : (S.card : ℝ) ≤ X := by
    have h := card_le_card (filter_subset Odd (Icc 1 X))
    simpa [S] using (Nat.cast_le (α := ℝ)).mpr h
  calc
    _ ≤ ∑ _k ∈ S, (K * (X : ℝ)^(3/4+ε/2))^2 := by
      apply sum_le_sum
      intro k h
      obtain ⟨hi, ho⟩ := mem_filter.mp h
      obtain ⟨hk1,hkX⟩ := mem_Icc.mp hi
      exact pow_le_pow_left₀ (norm_nonneg _) (hk X k hX hk1 ho hkX) 2
    _ ≤ (X : ℝ) * (K * (X : ℝ)^(3/4+ε/2))^2 := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hx.le]
      calc _ = K^2 * ((X : ℝ)^((1 : ℝ)) * (X : ℝ)^((3/4+ε/2)*(2 : ℝ))) := by
                rw [Real.rpow_one]; ring
           _ = _ := by rw [← Real.rpow_add hx]; congr 2; ring

end LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwShort

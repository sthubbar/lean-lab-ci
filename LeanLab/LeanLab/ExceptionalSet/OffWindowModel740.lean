import LeanLab.ExceptionalSet.RamanujanCutoff740

/-!
Odd coefficients of the finite major arc model.
Pintz and Althöfer page 9 section 4.4 and Bhowmik and Grimmelt page 13 display 3.8.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.BG2026
open Finset Real AddCircle
open LeanLab.Routes.R5060
open LeanLab.ExceptionalSet.PintzAlthofer2026Coef
open LeanLab.ExceptionalSet.PintzAlthofer2026Tail
open LeanLab.ExceptionalSet.PintzAlthofer2026Model
open LeanLab.ExceptionalSet.PintzAlthofer2026Beta
open Decomp522a

/-- The finite arc model has odd frequency energy of order X to the five halves plus epsilon.
The local Euler factor at two vanishes. The arithmetic and integral tails give the error. -/
theorem odd_model_energy (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if 0 ≤ n ∧ n ≤ (X : ℤ) ∧
          n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ)) then
        ‖fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n‖ ^ 2 else 0)
        ≤ C * (X : ℝ) ^ (5 / 2 + ε) := by
  classical
  obtain ⟨C, hC, har⟩ := ramanujan_cutoff_estimates
  obtain ⟨D, hD, hd⟩ := divisor_square_power (ε/2) (by positivity)
  let K : ℝ := (2*C + 24) * D
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K^2, sq_nonneg _, 4, fun X hX => ?_⟩
  let P := Nat.sqrt X
  obtain ⟨hp, hpX, h2p, _⟩ := sqrt_cutoff_bounds X hX
  have hPr : (1 : ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by dsimp [P]; omega)
  have hp0 : (0 : ℝ) < P := by linarith
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hsqrt : 0 < sqrt P := sqrt_pos.mpr hp0
  have hpoint (n : ℕ) (hn : 1 ≤ n) (ho : Odd n) (hnX : n ≤ X) :
      ‖fourierCoeff (Vfun X P P) (n : ℤ)‖ ≤ K * (X : ℝ)^(3/4 + ε/2) := by
    let T := (n.divisors.card : ℝ)^2
    let A := (n : ℝ) * exp (-(n : ℝ)/X)
    let w : ℕ → ℂ := fun q => ((bS n q : ℝ) : ℂ)
    obtain ⟨ht,hsum⟩ := har n P hn hp
    simp only [ite_eq_right (Nat.not_even_iff_odd.mpr ho), sub_zero] at ht
    have hden : (X : ℝ) / (2 * π^2 * P) ≤ X / P := by
      apply div_le_div_of_nonneg_left hX0.le hp0
      have hπ : 1 ≤ 2*π^2 := by nlinarith [pi_gt_three]
      simpa using mul_le_mul_of_nonneg_right hπ hp0.le
    have hA : A ≤ X := by
      have hh := mul_le_mul_of_nonneg_left
        (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg (α:=ℝ) n)) hX0.le))
        (Nat.cast_nonneg (α:=ℝ) n)
      dsimp [A]
      exact (hh.trans_eq (mul_one _)).trans (by exact_mod_cast hnX)
    have hAn : 0 ≤ A := by dsimp [A]; positivity
    have hmain : ‖(A : ℂ) * ∑ q ∈ Icc 1 P, w q‖ ≤ X * (12*T/sqrt P) := by
      have hw : (∑ q ∈ Icc 1 P, w q) = ((∑ q ∈ Icc 1 P, bS n q : ℝ) : ℂ) := by simp [w]
      rw [hw, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hAn]
      exact mul_le_mul hA ht (abs_nonneg _) hX0.le
    have hb := vTrunc_approx hX0 hp0 (show (0 : ℝ) < n by exact_mod_cast (show 0 < n by omega)) P w
    have hβ : (∑ q ∈ Icc 1 P, ‖w q‖ * ((q:ℝ)*X/(2*π^2*P))) =
        ((X:ℝ)/(2*π^2*P)) * ∑ q ∈ Icc 1 P, (q:ℝ)*|bS n q| := by
      rw [mul_sum]
      apply sum_congr rfl
      intro q hq
      simp [w, Complex.norm_real, Real.norm_eq_abs]
      ring
    rw [hβ] at hb
    have hq := (sqrt_cutoff_quotients X hX).2
    have hdiv : (X : ℝ)/P * sqrt P = X/sqrt P := by
      field_simp
      nlinarith [Real.sq_sqrt hp0.le]
    have hcoef : ‖fourierCoeff (Vfun X P P) (n:ℤ)‖ ≤ (C+12)*T*(X/sqrt P) := by
      rw [fourierCoeff_Vfun hX0 hp0.le (by exact_mod_cast h2p)]
      have htri := norm_add_le (vTrunc X P P w n - (A : ℂ) * ∑ q ∈ Icc 1 P, w q)
        ((A : ℂ) * ∑ q ∈ Icc 1 P, w q)
      rw [sub_add_cancel] at htri
      refine htri.trans (add_le_add (hb.trans (mul_le_mul hden hsum (by positivity) (by positivity))) hmain |>.trans_eq ?_)
      linear_combination (C*T) * hdiv
    calc _ ≤ (C+12)*T*(2*(X:ℝ)^(3/4:ℝ)) :=
          hcoef.trans (mul_le_mul_of_nonneg_left hq (by positivity))
      _ ≤ (C+12)*(D*(X:ℝ)^(ε/2))*(2*(X:ℝ)^(3/4:ℝ)) := by
          have hh := hd n X hn hnX
          gcongr
      _ = K*(X:ℝ)^(3/4+ε/2) := by dsimp [K]; rw [Real.rpow_add hX0]; ring
  let S := (Icc 1 X).filter Odd
  have hsupp (n : ℤ) (h0 : 0 ≤ n) (hle : n ≤ (X : ℤ))
      (hne : n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ))) :
      n ∈ S.image (fun k : ℕ => (k : ℤ)) := by
    have hc : (n.toNat : ℤ) = n := Int.toNat_of_nonneg h0
    have hn : n.toNat ≤ X := by omega
    have ho : Odd n.toNat := Nat.not_even_iff_odd.mp fun he =>
      hne (mem_image.mpr ⟨n.toNat, mem_filter.mpr ⟨mem_range.mpr (by omega), he⟩, hc⟩)
    have hp : 1 ≤ n.toNat := by obtain ⟨k, hk⟩ := ho; omega
    exact mem_image.mpr ⟨n.toNat, mem_filter.mpr ⟨mem_Icc.mpr ⟨hp, hn⟩, ho⟩, hc⟩
  rw [tsum_eq_sum (s := S.image (fun k : ℕ => (k : ℤ))) (fun n hn => by
    split_ifs with hc
    · exact False.elim (hn (hsupp n hc.1 hc.2.1 hc.2.2))
    · rfl)]
  rw [Finset.sum_image (by intro a _ b _ hab; exact Int.ofNat.inj hab)]
  have hcard : (S.card : ℝ) ≤ X := by
    have hh := card_le_card (filter_subset Odd (Icc 1 X))
    simpa [S] using (show (S.card : ℝ) ≤ ((Icc 1 X).card : ℕ) by exact_mod_cast hh)
  calc _ ≤ ∑ _n ∈ S, (K * (X : ℝ)^(3/4+ε/2))^2 := by
          apply sum_le_sum
          intro n hn
          obtain ⟨hnI, ho⟩ := mem_filter.mp hn
          split_ifs
          · exact pow_le_pow_left₀ (norm_nonneg _) (hpoint n (mem_Icc.mp hnI).1 ho (mem_Icc.mp hnI).2) 2
          · positivity
    _ ≤ (X : ℝ) * (K * (X : ℝ)^(3/4+ε/2))^2 := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ = _ := by
          rw [mul_pow, ← Real.rpow_mul_natCast hX0.le]
          have he : (5/2+ε) = 1 + (3/4+ε/2)* (2:ℝ) := by ring
          rw [he, Real.rpow_add hX0, Real.rpow_one]
          ring

end LeanLab.ExceptionalSet.BG2026

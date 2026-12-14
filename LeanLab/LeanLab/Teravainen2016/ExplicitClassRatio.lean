import LeanLab.Teravainen2016.EnvelopingNormalization
import LeanLab.Teravainen2016.SingularLower1122d

open Finset Real
open scoped Classical
namespace LeanLab.Teravainen2016
open SingularLower1122d

private theorem prime_bias_from_four (w : ℕ) :
    (∑ p ∈ ((Ioc 4 w).filter Nat.Prime).filter (fun p => p%4=1), (1:ℝ)/p) -
    (∑ p ∈ ((Ioc 4 w).filter Nat.Prime).filter (fun p => p%4=3), (1:ℝ)/p) ≤ 18 := by
  let bias (a b : ℕ) :=
    (∑ p ∈ ((Ioc a b).filter Nat.Prime).filter (fun p => p%4=1), (1:ℝ)/p) -
    (∑ p ∈ ((Ioc a b).filter Nat.Prime).filter (fun p => p%4=3), (1:ℝ)/p)
  change bias 4 w ≤ _
  have hlog : Real.log 1024 = 10*Real.log 2 := by
    rw [show (1024:ℝ)=2^10 by norm_num,Real.log_pow]; norm_num
  have hlow (n : ℕ) (hn : n ≤ 1024) : bias 4 n ≤ 8 := by
    let S := ((Ioc 4 n).filter Nat.Prime).filter (fun p => p%4=1)
    have hsub : S ⊆ Icc 1 1024 := by
      intro p hp
      have h := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    calc bias 4 n ≤ ∑ p ∈ S, (1:ℝ)/p := sub_le_self _ (sum_nonneg fun p _ => by positivity)
         _ ≤ ∑ p ∈ Icc (1:ℕ) 1024, (1:ℝ)/p := sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
         _ = ↑(harmonic 1024) := by simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
         _ ≤ 1 + Real.log 1024 := by simpa only [Nat.cast_ofNat] using harmonic_le_one_add_log 1024
         _ ≤ 8 := by linarith [Real.log_two_lt_d9]
  by_cases hw : w≤1024
  · linarith [hlow w hw]
  have htail := Normalization.prime_class_bias_explicit (1024:ℕ) w (by norm_num) (by exact_mod_cast (by omega : 1024≤w))
  simp only [Nat.floor_natCast] at htail
  have hbig : bias 1024 w ≤ 10 := by
    apply htail.trans
    have h0 : 0 < Real.log (1024:ℕ) := Real.log_pos (by norm_num)
    rw [div_le_iff₀ h0]; norm_num only [Nat.cast_ofNat]; linarith [Real.log_two_gt_d9]
  have he (r : ℕ) : ∑ p ∈ ((Ioc 4 w).filter Nat.Prime).filter (fun p => p%4=r), (1:ℝ)/p =
       (∑ p ∈ ((Ioc 4 1024).filter Nat.Prime).filter (fun p => p%4=r), (1:ℝ)/p) +
       (∑ p ∈ ((Ioc 1024 w).filter Nat.Prime).filter (fun p => p%4=r), (1:ℝ)/p) := by
    rw [← Ioc_union_Ioc_eq_Ioc (by decide : 4 ≤ 1024) (by omega : 1024 ≤ w),
        filter_union,filter_union,sum_union]
    exact (Ioc_disjoint_Ioc_of_le le_rfl).mono
      ((filter_subset _ _).trans (filter_subset _ _)) ((filter_subset _ _).trans (filter_subset _ _))
  have hlo := hlow 1024 le_rfl
  dsimp [bias] at hlo hbig ⊢
  rw [he 1,he 3]; linarith

private theorem prime_class_product_ratio (w : ℕ) (hw : 4 ≤ w) :
    ∏ p ∈ (Sw w).filter (fun p => ¬ p % 4 = 3), (1 - 1 / (p : ℝ))⁻¹ ≤
      (3:ℝ)^19 * ∏ p ∈ (Sw w).filter (fun p => p % 4 = 3), (1 - 1 / (p : ℝ))⁻¹ := by
  let B : ℝ := 18
  have hSw : Sw w = (Ioc 4 w).filter Nat.Prime := by
    ext p; simp only [Sw, mem_filter, mem_Icc, mem_Ioc]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by omega, h2⟩, h3⟩
  have hbias := prime_bias_from_four w
  rw [← hSw] at hbias
  set S := Sw w
  have hS5 : ∀ p ∈ S, p.Prime ∧ 5 ≤ p := fun p hp => Sw_spec w p hp
  have hf1 : S.filter (fun p => ¬ p % 4 = 3) = S.filter (fun p => p % 4 = 1) := by
    refine filter_congr (fun p hp => ?_)
    obtain ⟨hpp, hp5⟩ := hS5 p hp
    have ho := Nat.odd_iff.mp (hpp.odd_of_ne_two (by omega))
    omega
  have hpR : ∀ p ∈ S, (5 : ℝ) ≤ p := fun p hp => by exact_mod_cast (hS5 p hp).2
  -- upper bound for the first product
  have hA1 : ∏ p ∈ S.filter (fun p => ¬ p % 4 = 3), (1 - 1 / (p : ℝ))⁻¹ ≤
      Real.exp (∑ p ∈ S.filter (fun p => ¬ p % 4 = 3), (1 : ℝ) / ((p : ℝ) - 1)) := by
    rw [Real.exp_sum]
    refine prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
    · have := hpR p (mem_filter.mp hp).1
      have : 0 < 1 - 1 / (p : ℝ) := by
        rw [sub_pos, div_lt_one (by linarith)]; linarith
      positivity
    · have := hpR p (mem_filter.mp hp).1
      have e : (1 - 1 / (p : ℝ))⁻¹ = 1 / ((p : ℝ) - 1) + 1 := by
        have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
        have h0 : (p : ℝ) ≠ 0 := by linarith
        field_simp
        ring
      rw [e]; exact Real.add_one_le_exp _
  -- lower bound for the second product
  have hA3 : Real.exp (∑ p ∈ S.filter (fun p => p % 4 = 3), (1 : ℝ) / p) ≤
      ∏ p ∈ S.filter (fun p => p % 4 = 3), (1 - 1 / (p : ℝ))⁻¹ := by
    rw [Real.exp_sum]
    refine prod_le_prod₀ (fun p _ => (Real.exp_pos _).le) (fun p hp => ?_)
    have := hpR p (mem_filter.mp hp).1
    exact exp_le_inv_one_sub (by rw [div_lt_one (by linarith)]; linarith)
  -- the sum of 1/(p-1) against the sum of 1/p
  have htel : ∑ p ∈ S.filter (fun p => ¬ p % 4 = 3), ((1 : ℝ) / ((p : ℝ) - 1) - 1 / p) ≤ 1 / 4 := by
    have hsub : S.filter (fun p => ¬ p % 4 = 3) ⊆ Ioc 4 w := by
      intro p hp
      have := (mem_filter.mp hp).1
      rw [hSw] at this
      exact (mem_filter.mp this).1
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ => ?_)).trans ?_
    · have : (5 : ℝ) ≤ n := by exact_mod_cast (show 5 ≤ n by have := mem_Ioc.mp hn; omega)
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    · rw [telescope_Ioc w hw]
      have : (0 : ℝ) ≤ 1 / w := by positivity
      linarith
  have hsum : ∑ p ∈ S.filter (fun p => ¬ p % 4 = 3), (1 : ℝ) / ((p : ℝ) - 1) ≤
      ∑ p ∈ S.filter (fun p => p % 4 = 3), (1 : ℝ) / p + (B + 1 / 4) := by
    have e : ∑ p ∈ S.filter (fun p => ¬ p % 4 = 3), (1 : ℝ) / ((p : ℝ) - 1) =
        ∑ p ∈ S.filter (fun p => ¬ p % 4 = 3), (1 : ℝ) / p +
          ∑ p ∈ S.filter (fun p => ¬ p % 4 = 3), ((1 : ℝ) / ((p : ℝ) - 1) - 1 / p) := by
      rw [← sum_add_distrib]; exact sum_congr rfl (fun p _ => by ring)
    rw [e]
    rw [hf1] at htel ⊢
    dsimp [B]; linarith
  calc _ ≤ _ := hA1
    _ ≤ Real.exp (∑ p ∈ S.filter (fun p => p % 4 = 3), (1 : ℝ) / p + (B + 1 / 4)) :=
        Real.exp_le_exp.mpr hsum
    _ = Real.exp (B + 1 / 4) * Real.exp (∑ p ∈ S.filter (fun p => p % 4 = 3), (1 : ℝ) / p) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left hA3 (Real.exp_pos _).le

    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (prod_nonneg (fun p hp => by
        have := hpR p (mem_filter.mp hp).1
        apply inv_nonneg.mpr
        rw [sub_nonneg,div_le_one (by linarith)]
        linarith))
      calc Real.exp (B+1/4) ≤ Real.exp (19*1) := Real.exp_le_exp.mpr (by dsimp [B]; norm_num)
           _ = (Real.exp 1)^19 := by rw [← Real.exp_nat_mul]; norm_num
           _ ≤ (3:ℝ)^19 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _

/-- A concrete lower constant for the singular comparison before display 7.1. -/
theorem singular_lower_explicit : ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∀ b : ℤ, Amenable (WW J w) b →
    ∀ Q : ℕ, 1 ≤ Q → ∀ c₀ ∈ QRes Q (WW J w) b,
      (4 / (3 * (3 * (3:ℝ)^19 + 1))) * (((WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ)) ^ ((3 : ℝ) / 2)) *
          ((Q : ℝ) / #(QRes Q (WW J w) b)) ≤
        singularS ((Q : ℤ) * WW J w) (WW J w * c₀ + b) := by
  let M : ℝ := 3^19
  have hM : 0<M := by dsimp [M]; positivity
  have HM := prime_class_product_ratio
  intro J w hJ hw b hb Q hQ c₀ hc
  have hwBig1 : (10 : ℝ) ≤ wBig := by
    calc (10 : ℝ) = (10 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ wBig := Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (Real.one_le_rpow (by norm_num) (by positivity))
  have hw4 : 4 ≤ w := by
    have : (4 : ℝ) ≤ w := by linarith
    exact_mod_cast this
  set S := Sw w with hS
  have hS5 : ∀ p ∈ S, 5 ≤ p := fun p hp => (Sw_spec w p hp).2
  have hpR : ∀ p ∈ S, (5 : ℝ) ≤ p := fun p hp => by exact_mod_cast hS5 p hp
  have h3S : 3 ∉ S := fun h => by have := hS5 3 h; omega
  have h2S : 2 ∉ insert 3 S := by
    rw [mem_insert]; rintro (h | h)
    · omega
    · have := hS5 2 h; omega
  set A1 := ∏ p ∈ S.filter (fun p => ¬ p % 4 = 3), (1 - 1 / (p : ℝ))⁻¹ with hA1
  set A3 := ∏ p ∈ S.filter (fun p => p % 4 = 3), (1 - 1 / (p : ℝ))⁻¹ with hA3
  have hhpos : ∀ p ∈ S, 0 < (1 - 1 / (p : ℝ))⁻¹ := fun p hp => by
    have := hpR p hp
    have : 0 < 1 - 1 / (p : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
    positivity
  have hA1pos : 0 < A1 := prod_pos (fun p hp => hhpos p (mem_filter.mp hp).1)
  have hA3pos : 0 < A3 := prod_pos (fun p hp => hhpos p (mem_filter.mp hp).1)
  have hratio : A1 ≤ M * A3 := HM w hw4
  -- the W part of the singular product
  have hG : 2 * A1 * A3 ^ 2 ≤ ∏ p ∈ insert 2 (insert 3 S), gLoc p := by
    rw [prod_insert h2S, prod_insert h3S,
      ← prod_filter_mul_prod_filter_not S (fun p => p % 4 = 3)]
    have g2 : gLoc 2 = 2 := by unfold gLoc; norm_num
    have g3 : gLoc 3 = 1 := by unfold gLoc; norm_num
    have gn : ∏ p ∈ S.filter (fun p => ¬ p % 4 = 3), gLoc p = A1 := by
      refine prod_congr rfl (fun p hp => ?_)
      unfold gLoc; rw [if_neg (mem_filter.mp hp).2]
    have g3' : A3 ^ 2 ≤ ∏ p ∈ S.filter (fun p => p % 4 = 3), gLoc p := by
      rw [hA3, ← prod_pow]
      refine prod_le_prod₀ (fun p hp => by positivity) (fun p hp => ?_)
      obtain ⟨hpS, h4⟩ := mem_filter.mp hp
      have h5 := hpR p hpS
      have hp3 : p ≠ 3 := by have := hS5 p hpS; omega
      unfold gLoc
      rw [if_pos h4, if_neg hp3, inv_pow]
      have hpos : 0 < 1 - 2 / (p : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
      refine inv_anti₀ hpos ?_
      have : (1 - 1 / (p : ℝ)) ^ 2 = 1 - 2 / p + (1 / p) ^ 2 := by ring
      rw [this]
      have : 0 ≤ (1 / (p : ℝ)) ^ 2 := by positivity
      linarith
    rw [g2, g3, gn]
    nlinarith
  have hX : ∏ p ∈ insert 2 (insert 3 S), (1 - 1 / (p : ℝ))⁻¹ = 3 * (A3 * A1) := by
    rw [prod_insert h2S, prod_insert h3S,
      ← prod_filter_mul_prod_filter_not S (fun p => p % 4 = 3), ← hA3, ← hA1]
    have e2 : ((1 : ℝ) - 1 / ((2 : ℕ) : ℝ))⁻¹ = 2 := by norm_num
    have e3 : ((1 : ℝ) - 1 / ((3 : ℕ) : ℝ))⁻¹ = 3 / 2 := by norm_num
    rw [e2, e3]; ring
  -- the comparison of the W part with (W/φ(W))^{3/2}
  have hkey : 4 / (3 * (3 * M + 1)) * (3 * (A3 * A1)) ^ ((3 : ℝ) / 2) ≤ 2 * A1 * A3 ^ 2 := by
    have hXpos : 0 < 3 * (A3 * A1) := by positivity
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hXpos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    have hsq : Real.sqrt (3 * (A3 * A1)) ≤ (3 * M + 1) / 2 * A3 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have h1 : 3 * (A3 * A1) ≤ 3 * M * A3 ^ 2 := by nlinarith
      have h2 : 3 * M ≤ ((3 * M + 1) / 2) ^ 2 := by nlinarith [sq_nonneg (3 * M - 1)]
      have h3 : 3 * M * A3 ^ 2 ≤ ((3 * M + 1) / 2) ^ 2 * A3 ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      calc 3 * (A3 * A1) ≤ ((3 * M + 1) / 2) ^ 2 * A3 ^ 2 := h1.trans h3
        _ = ((3 * M + 1) / 2 * A3) ^ 2 := by ring
    calc 4 / (3 * (3 * M + 1)) * (3 * (A3 * A1) * Real.sqrt (3 * (A3 * A1)))
        ≤ 4 / (3 * (3 * M + 1)) * (3 * (A3 * A1) * ((3 * M + 1) / 2 * A3)) := by
          gcongr
      _ = 2 * A1 * A3 ^ 2 := by field_simp; ring
  rw [singularS_factor hJ hb hQ hc, W_div_totient hJ, WW_primeFactors hJ, hX]
  have hR : 0 ≤ (Q : ℝ) / #(QRes Q (WW J w) b) := by positivity
  calc 4 / (3 * (3 * M + 1)) * (3 * (A3 * A1)) ^ ((3 : ℝ) / 2) *
        ((Q : ℝ) / #(QRes Q (WW J w) b))
      ≤ 2 * A1 * A3 ^ 2 * ((Q : ℝ) / #(QRes Q (WW J w) b)) :=
        mul_le_mul_of_nonneg_right hkey hR
    _ ≤ ((Q : ℝ) / #(QRes Q (WW J w) b)) * ∏ p ∈ insert 2 (insert 3 S), gLoc p := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hG hR

#print axioms singular_lower_explicit
end LeanLab.Teravainen2016

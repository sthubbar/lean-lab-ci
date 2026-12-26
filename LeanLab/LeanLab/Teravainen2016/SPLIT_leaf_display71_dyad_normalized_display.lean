/-
Split of `leaf_display71_dyad_normalized_display` of `DecompF10414.lean`.
The normalized dyadic display is separated into three leaves: the unnormalized
dyadic display with the singular product on the positive-bracket range, the
lower comparison of the singular product with its main factor, and the
nonnegativity of the main factor. The assembly combines them by a sign split
on the bracket and reuses the proved nonnegativity of the right side.
-/
import LeanLab.Teravainen2016.DecompF10414

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-- LEAF: the dyadic display (7.1) in its unnormalized singular-product form,
restricted to the range `0 < ε ≤ 1`, `6 Q ≤ N`, and to a nonnegative bracket
`∑ χ(t - n) - ε N / Q ≥ 0`. It is the weighted prime lower-bound inequality
before the singular product is compared with its main factor. -/
theorem leaf_display71_dyad_unnormalized_positive_bracket :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ Cc : ℕ, ∃ A : ℕ,
      ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → (Cc : ℝ) ^ 20 ≤ w →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ N₀ : ℕ,
      ∀ χ : ℤ → ℝ, (∀ n, 0 ≤ χ n) →
      ∀ (c : Fin Cc → ℂ) (α : Fin Cc → ℝ), (∀ k, ‖c k‖ ≤ Cc) →
        (∀ n : ℤ, (χ n : ℂ) = ∑ k, c k * eC (α k * n)) →
      ∀ N : ℕ, N₀ ≤ N → ∀ Q : ℕ, 1 ≤ Q →
        (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
        Lemma71Adapted α (WW J w) N (A * (3 * Cc) ^ Cc) A Q →
        6 * Q ≤ N →
        ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b →
        ∀ t : ℤ, |(t : ℝ)| ≤ 5 * (N : ℝ) / 3 → ∀ c₀ ∈ QRes Q (WW J w) b,
          0 ≤ (∑ n ∈ (dyad N).filter (fun n => n % Q = c₀), χ (t - n)) - ε * N / Q →
          δ₀ * singularS ((Q : ℤ) * WW J w) (WW J w * c₀ + b) *
              ((∑ n ∈ (dyad N).filter (fun n => n % Q = c₀), χ (t - n)) - ε * N / Q) ≤
            Real.log ((N : ℝ) / (3 * Q)) ^ ((3 : ℝ) / 2) *
              ∑ n ∈ ((dyad N).filter (fun n : ℕ => Good (WW J w * (n : ℤ) + b))).filter
                (fun n => n % Q = c₀), χ (t - n) := by
  sorry

/-- Private helpers transplanted from `ExplicitClassRatio.lean`, where `singular_lower_explicit`
proves the same bound with no `sorry` in its axioms. -/

private theorem prime_bias_from_four_k7q2 (w : ℕ) :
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

private theorem prime_class_product_ratio_k7q2 (w : ℕ) (hw : 4 ≤ w) :
    ∏ p ∈ (Sw w).filter (fun p => ¬ p % 4 = 3), (1 - 1 / (p : ℝ))⁻¹ ≤
      (3:ℝ)^19 * ∏ p ∈ (Sw w).filter (fun p => p % 4 = 3), (1 - 1 / (p : ℝ))⁻¹ := by
  let B : ℝ := 18
  have hSw : Sw w = (Ioc 4 w).filter Nat.Prime := by
    ext p; simp only [Sw, mem_filter, mem_Icc, mem_Ioc]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by omega, h2⟩, h3⟩
  have hbias := prime_bias_from_four_k7q2 w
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
    · rw [SingularLower1122d.telescope_Ioc w hw]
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

private theorem singular_lower_explicit_k7q2 : ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∀ b : ℤ, Amenable (WW J w) b →
    ∀ Q : ℕ, 1 ≤ Q → ∀ c₀ ∈ QRes Q (WW J w) b,
      (4 / (3 * (3 * (3:ℝ)^19 + 1))) * (((WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ)) ^ ((3 : ℝ) / 2)) *
          ((Q : ℝ) / #(QRes Q (WW J w) b)) ≤
        singularS ((Q : ℤ) * WW J w) (WW J w * c₀ + b) := by
  let M : ℝ := 3^19
  have hM : 0<M := by dsimp [M]; positivity
  have HM := prime_class_product_ratio_k7q2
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
  have hG : 2 * A1 * A3 ^ 2 ≤ ∏ p ∈ insert 2 (insert 3 S), SingularLower1122d.gLoc p := by
    rw [prod_insert h2S, prod_insert h3S,
      ← prod_filter_mul_prod_filter_not S (fun p => p % 4 = 3)]
    have g2 : SingularLower1122d.gLoc 2 = 2 := by unfold SingularLower1122d.gLoc; norm_num
    have g3 : SingularLower1122d.gLoc 3 = 1 := by unfold SingularLower1122d.gLoc; norm_num
    have gn : ∏ p ∈ S.filter (fun p => ¬ p % 4 = 3), SingularLower1122d.gLoc p = A1 := by
      refine prod_congr rfl (fun p hp => ?_)
      unfold SingularLower1122d.gLoc; rw [if_neg (mem_filter.mp hp).2]
    have g3' : A3 ^ 2 ≤ ∏ p ∈ S.filter (fun p => p % 4 = 3), SingularLower1122d.gLoc p := by
      rw [hA3, ← prod_pow]
      refine prod_le_prod₀ (fun p hp => by positivity) (fun p hp => ?_)
      obtain ⟨hpS, h4⟩ := mem_filter.mp hp
      have h5 := hpR p hpS
      have hp3 : p ≠ 3 := by have := hS5 p hpS; omega
      unfold SingularLower1122d.gLoc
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
  rw [SingularLower1122d.singularS_factor hJ hb hQ hc, SingularLower1122d.W_div_totient hJ, SingularLower1122d.WW_primeFactors hJ, hX]
  have hR : 0 ≤ (Q : ℝ) / #(QRes Q (WW J w) b) := by positivity
  calc 4 / (3 * (3 * M + 1)) * (3 * (A3 * A1)) ^ ((3 : ℝ) / 2) *
        ((Q : ℝ) / #(QRes Q (WW J w) b))
      ≤ 2 * A1 * A3 ^ 2 * ((Q : ℝ) / #(QRes Q (WW J w) b)) :=
        mul_le_mul_of_nonneg_right hkey hR
    _ ≤ ((Q : ℝ) / #(QRes Q (WW J w) b)) * ∏ p ∈ insert 2 (insert 3 S), SingularLower1122d.gLoc p := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hG hR

/-- LEAF: the singular-product lower comparison for the shifted linear form
`Q W n + (W c₀ + b)`: an absolute positive constant times
`(W / φ(W))^(3/2) * Q / #(QRes Q W b)` is at most `singularS` of the form.
This is the local-factor estimate that replaces the singular product by its
main factor. -/
theorem leaf_display71_dyad_singular_lower :
    ∃ cS : ℝ, 0 < cS ∧ ∀ J w : ℕ, 5 ≤ J → wBig ≤ w →
      ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b →
      ∀ Q : ℕ, 1 ≤ Q → ∀ c₀ ∈ QRes Q (WW J w) b,
        cS * (((WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ)) ^ ((3 : ℝ) / 2)) *
          ((Q : ℝ) / #(QRes Q (WW J w) b)) ≤
        singularS ((Q : ℤ) * WW J w) (WW J w * c₀ + b) := by
  refine ⟨4 / (3 * (3 * (3 : ℝ) ^ 19 + 1)), ?_, ?_⟩
  · positivity
  · intro J w hJ hw b hb0 hbW hAmen Q hQ c₀ hc₀
    exact singular_lower_explicit_k7q2 J w hJ hw b hAmen Q hQ c₀ hc₀

/-- LEAF: the main factor `(W / φ(W))^(3/2) * Q / #(QRes Q W b)` is
nonnegative for every admissible modulus, shift and residue class, including
the degenerate case of an empty residue set where Lean division is zero. -/
theorem leaf_display71_dyad_main_factor_nonneg (J w Q : ℕ) (b : ℤ) :
    0 ≤ (((WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ)) ^ ((3 : ℝ) / 2)) *
      ((Q : ℝ) / #(QRes Q (WW J w) b)) := by
  have hW : 0 < WW J w := WW_pos' J w
  have hWnat : 0 < (WW J w).toNat := by omega
  have hφnat : 0 < Nat.totient (WW J w).toNat := Nat.totient_pos.mpr hWnat
  have hφ : (0 : ℝ) < (Nat.totient (WW J w).toNat : ℝ) := by exact_mod_cast hφnat
  have hWr : (0 : ℝ) < (WW J w : ℝ) := by exact_mod_cast hW
  have hratio : 0 ≤ (WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ) := by positivity
  have hpow : 0 ≤ ((WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ)) ^ ((3 : ℝ) / 2) :=
    Real.rpow_nonneg hratio _
  have hcard : (0 : ℝ) ≤ (#(QRes Q (WW J w) b) : ℕ) := Nat.cast_nonneg _
  have hq : 0 ≤ (Q : ℝ) / (#(QRes Q (WW J w) b) : ℕ) := div_nonneg (Nat.cast_nonneg Q) hcard
  exact mul_nonneg hpow hq

/-- The sealed statement, from the three leaves: the unnormalized display on
the positive bracket, the singular-product lower comparison, and the
nonnegativity of the main factor; the nonpositive bracket case is controlled by
the already proved nonnegativity of the right side. -/
theorem leaf_display71_dyad_normalized_display_split :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ Cc : ℕ, ∃ A : ℕ,
      ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → (Cc : ℝ) ^ 20 ≤ w →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ N₀ : ℕ,
      ∀ χ : ℤ → ℝ, (∀ n, 0 ≤ χ n) →
      ∀ (c : Fin Cc → ℂ) (α : Fin Cc → ℝ), (∀ k, ‖c k‖ ≤ Cc) →
        (∀ n : ℤ, (χ n : ℂ) = ∑ k, c k * eC (α k * n)) →
      ∀ N : ℕ, N₀ ≤ N → ∀ Q : ℕ, 1 ≤ Q →
        (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
        Lemma71Adapted α (WW J w) N (A * (3 * Cc) ^ Cc) A Q →
        6 * Q ≤ N →
        ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b →
        ∀ t : ℤ, |(t : ℝ)| ≤ 5 * (N : ℝ) / 3 → ∀ c₀ ∈ QRes Q (WW J w) b,
          δ₁ * (((WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ)) ^ ((3 : ℝ) / 2)) *
              ((Q : ℝ) / #(QRes Q (WW J w) b)) *
              (∑ n ∈ (dyad N).filter (fun n => n % Q = c₀), χ (t - n) - ε * N / Q) ≤
            Real.log ((N : ℝ) / (3 * Q)) ^ ((3 : ℝ) / 2) *
              ∑ n ∈ ((dyad N).filter (fun n : ℕ => Good (WW J w * (n : ℤ) + b))).filter
                (fun n => n % Q = c₀), χ (t - n) := by
  obtain ⟨δ₀, hδ₀, Hcore⟩ := leaf_display71_dyad_unnormalized_positive_bracket
  obtain ⟨cS, hcS, Hsing⟩ := leaf_display71_dyad_singular_lower
  refine ⟨δ₀ * cS, mul_pos hδ₀ hcS, ?_⟩
  intro Cc
  obtain ⟨A, HA⟩ := Hcore Cc
  refine ⟨A, ?_⟩
  intro J w hJ hw hCw ε hε hε1
  obtain ⟨N₀, HN₀⟩ := HA J w hJ hw hCw ε hε hε1
  refine ⟨N₀, ?_⟩
  intro χ hχ c α hc hrep N hN Q hQ hQle hAd h6Q b hb0 hbW hAmen t ht c₀ hc₀
  let M : ℝ := (((WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ)) ^ ((3 : ℝ) / 2)) *
      ((Q : ℝ) / #(QRes Q (WW J w) b))
  let B : ℝ := (∑ n ∈ (dyad N).filter (fun n => n % Q = c₀), χ (t - n)) - ε * N / Q
  let R : ℝ := Real.log ((N : ℝ) / (3 * Q)) ^ ((3 : ℝ) / 2) *
      ∑ n ∈ ((dyad N).filter (fun n : ℕ => Good (WW J w * (n : ℤ) + b))).filter
        (fun n => n % Q = c₀), χ (t - n)
  have hM : 0 ≤ M := by
    simpa [M] using leaf_display71_dyad_main_factor_nonneg J w Q b
  have hS : cS * M ≤ singularS ((Q : ℤ) * WW J w) (WW J w * c₀ + b) := by
    have h := Hsing J w hJ hw b hb0 hbW hAmen Q hQ c₀ hc₀
    simpa [M, mul_assoc] using h
  have hR : 0 ≤ R := by
    simpa [R] using leaf_display71_dyad_right_nonnegative N Q hQ h6Q (WW J w) b c₀ t χ hχ
  have hgoal : δ₀ * cS * M * B ≤ R := by
    by_cases hB : 0 ≤ B
    · have hcore := HN₀ χ hχ c α hc hrep N hN Q hQ hQle hAd h6Q b hb0 hbW hAmen t ht c₀ hc₀
        (by simpa [B] using hB)
      have hstep : δ₀ * cS * M * B ≤
          δ₀ * singularS ((Q : ℤ) * WW J w) (WW J w * c₀ + b) * B := by
        have h1 : cS * M * B ≤ singularS ((Q : ℤ) * WW J w) (WW J w * c₀ + b) * B :=
          mul_le_mul_of_nonneg_right hS hB
        have h2 := mul_le_mul_of_nonneg_left h1 hδ₀.le
        calc δ₀ * cS * M * B = δ₀ * ((cS * M) * B) := by ring
          _ ≤ δ₀ * (singularS ((Q : ℤ) * WW J w) (WW J w * c₀ + b) * B) := h2
          _ = δ₀ * singularS ((Q : ℤ) * WW J w) (WW J w * c₀ + b) * B := by ring
      have hcore' : δ₀ * singularS ((Q : ℤ) * WW J w) (WW J w * c₀ + b) * B ≤ R := by
        simpa [B, R] using hcore
      exact le_trans hstep hcore'
    · have hBle : B ≤ 0 := le_of_not_ge hB
      have hcoef : 0 ≤ δ₀ * cS * M := mul_nonneg (mul_nonneg hδ₀.le hcS.le) hM
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos hcoef hBle) hR
  simpa [M, B, R, mul_assoc] using hgoal

end LeanLab.Teravainen2016

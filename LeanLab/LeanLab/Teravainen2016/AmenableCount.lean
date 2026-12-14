import LeanLab.Teravainen2016.ExplicitClassRatio
import LeanLab.Teravainen2016.QResCount1122b
import LeanLab.Teravainen2016.NormalizationSplit

open Finset Real
open scoped Classical
namespace LeanLab.Teravainen2016
open QResCount1122b SingularLower1122d

private theorem local_reciprocal (p : ℕ) (hp : p.Prime) :
    0 ≤ gLoc p ∧ (#{r ∈ range p | Loc 1 0 p r}:ℝ) * gLoc p ≤ p := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [loc_count p 1 0 (by exact_mod_cast hp.not_dvd_one)]
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ)<p := by linarith
  have hcalc (a : ℝ) (ha : a < p) : (p-a)*(1-a/p)⁻¹ = p := by
    have h : 1-a/p ≠ 0 := ne_of_gt (sub_pos.mpr ((div_lt_one hp0).mpr ha))
    field_simp
  unfold gLoc
  by_cases h3 : p%4=3
  · by_cases he : p=3
    · subst p; norm_num
    · have hgt : 2<p := by omega
      simp only [if_pos h3, if_neg he, if_pos (And.intro h3 he),Nat.cast_sub hgt.le,Nat.cast_ofNat]
      have hpr : (2:ℝ)<p := by exact_mod_cast hgt
      exact ⟨inv_nonneg.mpr (sub_nonneg.mpr ((div_le_one hp0).mpr hpr.le)),(hcalc 2 hpr).le⟩
  · simp only [h3,false_and,ite_false,Nat.cast_sub hp.one_le,Nat.cast_one]
    exact ⟨inv_nonneg.mpr (sub_nonneg.mpr ((div_le_one hp0).mpr (by linarith))),(hcalc 1 (by linarith)).le⟩

private theorem count_times_singular (q : ℕ) (hq : 0<q) :
    (#(QRes q 1 0):ℝ)*(∏ p ∈ q.primeFactors,gLoc p) ≤ q := by
  have H := sieve_count (Loc 1 0) q
  rw [← qres_eq_filter q hq.ne' 1 0] at H
  have hR := congrArg (fun a : ℕ => (a:ℝ)) H
  push_cast at hR
  let R := ∏ p ∈ q.primeFactors,(p:ℝ)
  have hR0 : 0<R := prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hbound : (∏ p ∈ q.primeFactors,(#{r ∈ range p | Loc 1 0 p r}:ℝ)) *
      (∏ p ∈ q.primeFactors,gLoc p) ≤ R := by
    rw [← prod_mul_distrib]
    exact prod_le_prod₀ (fun p hp => mul_nonneg (Nat.cast_nonneg _) (local_reciprocal _ (Nat.prime_of_mem_primeFactors hp)).1)
      (fun p hp => (local_reciprocal _ (Nat.prime_of_mem_primeFactors hp)).2)
  apply le_of_mul_le_mul_right (a:=R) _ hR0
  calc _ = ((#(QRes q 1 0):ℝ)*R)*(∏ p ∈ q.primeFactors,gLoc p) := by ring
       _ = _ := congrArg (· * (∏ p ∈ q.primeFactors,gLoc p)) hR
       _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)

set_option maxHeartbeats 260000 in
/-- The explicit count before display 4.6 on page 17. -/
theorem amenable_class_count_explicit (J w : ℕ) (hJ : 5≤J) (hw : wBig ≤ w) :
    (#((Icc (1:ℕ) (WW J w).toNat).filter (fun b : ℕ => Amenable (WW J w) (b:ℤ))) : ℝ) *
      (log w)^((3:ℝ)/2) ≤ 10^10*(WW J w:ℝ) := by
  let c : ℝ := 4 / (3 * (3 * (3:ℝ)^19 + 1))
  have hc : 0 < c := by dsimp [c]; positivity
  have H := singular_lower_explicit
  apply le_trans (b := c⁻¹ * (WW J w:ℝ)) _ (by
    gcongr
    · exact_mod_cast (WW_pos' J w).le
    · dsimp [c]; norm_num)
  let W := (WW J w).toNat
  let S : Finset ℕ := (Icc 1 W).filter (fun b : ℕ => Amenable (WW J w) (b:ℤ))
  have hWz := WW_pos' J w
  have he : (W:ℤ) = WW J w := Int.toNat_of_nonneg hWz.le
  have hW : 0 < W := by exact_mod_cast (show (0:ℤ) < W by rwa [he])
  have her : (W:ℝ) = (WW J w:ℝ) := by exact_mod_cast he
  have hWr : (0:ℝ)<W := by exact_mod_cast hW
  have hφ : (0:ℝ)<Nat.totient W := by exact_mod_cast Nat.totient_pos.mpr hW
  have hsub : S ⊆ QRes W 1 0 := by
    intro b hb
    change b ∈ (Icc 1 W).filter (fun b : ℕ => Amenable (WW J w) (b:ℤ)) at hb
    have ha : Amenable (WW J w) (b:ℤ) := (mem_filter.mp hb).2
    have hB : b ∈ Icc (1:ℕ) W := (mem_filter.mp hb).1
    have hbW : b ≤ W := (mem_Icc.mp hB).2
    have hbW' : b<W := by
      apply lt_of_le_of_ne hbW
      intro e
      have hc' : (6:ℤ)^3 ∣ b := by rw [e,he]; exact ha.2.1
      have hu : (6:ℤ)^3 ∣ 1 := (ha.2.2.1.isUnit_of_dvd' hc' ha.2.1).dvd
      norm_num at hu
    apply mem_filter.mpr
    refine ⟨mem_range.mpr hbW',?_⟩
    simp only [one_mul,add_zero,he]
    refine ⟨ha.2.2.1,fun p hp hp3 hp' hd => ha.2.2.2.1 p hp hp3 hp' ?_⟩
    rw [← he]; exact_mod_cast hd
  by_cases hs : S.Nonempty
  · obtain ⟨b,hb⟩ := hs
    have hamen : Amenable (WW J w) b := (mem_filter.mp hb).2
    have hq1 : QRes 1 (WW J w) b = {0} := by
      ext n
      simp only [QRes,range_one,mem_filter,mem_singleton]
      constructor
      · exact And.left
      · rintro rfl
        refine ⟨rfl,by simp only [Nat.cast_zero,mul_zero,zero_add,Nat.cast_one]; exact isCoprime_one_right,fun p hp _ _ hd => False.elim (hp.not_dvd_one hd)⟩
    have hc0 : 0 ∈ QRes 1 (WW J w) b := by simp [hq1]
    have Hs := H J w hJ hw b hamen 1 le_rfl 0 hc0
    change c * _ * _ ≤ _ at Hs
    rw [singularS_eq_prod hJ hamen le_rfl hc0,hq1] at Hs
    simp only [Nat.cast_one,card_singleton,div_one,mul_one,one_mul,← her] at Hs
    let V := ∏ p ∈ W.primeFactors, gLoc p
    have hVo : 0≤V := prod_nonneg fun p hp => (local_reciprocal _ (Nat.prime_of_mem_primeFactors hp)).1
    have hsl : (S.card:ℝ)*V ≤ W :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsub) hVo).trans (count_times_singular W hW)
    have hwlog : 0 < log w := log_pos (by
      have hh : (10:ℝ) ≤ wBig := by unfold wBig; calc (10:ℝ) = 10^(1:ℝ) := (rpow_one _).symm
                                                    _ ≤ _ := rpow_le_rpow_of_exponent_le (by norm_num) (one_le_rpow (by norm_num) (by positivity))
      linarith)
    have hphi := totient_ratio_le_inv_log J w hJ hw
    change (Nat.totient W:ℝ)/(WW J w:ℝ) ≤ _ at hphi
    rw [← her,div_le_div_iff₀ hWr hwlog] at hphi
    have hl : log w ≤ (W:ℝ)/Nat.totient W := (le_div_iff₀ hφ).mpr (by linarith)
    have hu : c*log w^((3:ℝ)/2) ≤ V := (mul_le_mul_of_nonneg_left
      (rpow_le_rpow hwlog.le hl (by norm_num : (0:ℝ)≤3/2)) hc.le).trans Hs
    change (S.card:ℝ)*log w^((3:ℝ)/2) ≤ c⁻¹*(WW J w:ℝ)
    rw [← her,← div_eq_inv_mul,le_div_iff₀ hc]
    nlinarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg S.card)]
  · have hcard : S.card=0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hs)
    change (S.card:ℝ)*_ ≤ _
    rw [hcard,Nat.cast_zero,zero_mul]
    exact mul_nonneg (inv_nonneg.mpr hc.le) (by exact_mod_cast hWz.le)

/-- The count with an absolute constant for consumers of display 4.6. -/
theorem amenable_class_count :
    ∃ C : ℝ, 0<C ∧ ∀ J w : ℕ, 5≤J → wBig ≤ w →
      (#((Icc (1:ℕ) (WW J w).toNat).filter (fun b : ℕ => Amenable (WW J w) (b:ℤ))) : ℝ) * (log w)^((3:ℝ)/2)
        ≤ C*(WW J w:ℝ) :=
  ⟨10^10,by norm_num,amenable_class_count_explicit⟩

#print axioms amenable_class_count_explicit
#print axioms amenable_class_count
end LeanLab.Teravainen2016

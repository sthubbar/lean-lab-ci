import LeanLab.Teravainen2016.MainInputsRestriction
import LeanLab.ChenPrimeExceptional.Task101MertensBlocks

open Finset Real LeanLab.ChenPrimeExceptional.Task101
open scoped Classical
namespace LeanLab.Teravainen2016

/-- The normalization of a W progression in the proof of Theorem 1.3, page 17. -/
theorem totient_log_lower : ∃ c : ℝ, 0 < c ∧ ∀ J w : ℕ, 3 ≤ w →
    c ≤ Real.log w * ((Nat.totient (WW J w).toNat:ℝ)/WW J w) := by
  let E := 22 / log 2 + 2 / (2:ℝ)
  let c := (1/2:ℝ)*log 2*exp (-E)
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨c,by dsimp [c]; positivity,?_⟩
  intro J w hw
  have hlw : 0 < log w := log_pos (by exact_mod_cast (show 1 < w by omega))
  have he := eulerBlock_log_ratio_error (y:=2) (w:=w) (by decide) (by omega)
  have he1 : log (log 2 / log w) - E ≤ log (eulerBlock 2 w) := by
    have := (abs_le.mp he).1
    change -(22 / log 2 + 2 / (2:ℝ)) ≤ log (eulerBlock 2 w) - log (log 2/log w) at this
    dsimp [E]
    linarith
  have he2 := exp_le_exp.mpr he1
  rw [exp_sub,exp_log (div_pos hl2 hlw), exp_log (eulerBlock_pos (by decide))] at he2
  have hE : log 2*exp (-E) ≤ log w * eulerBlock 2 w := by
    rw [exp_neg, ← div_eq_mul_inv]
    calc _ = (log 2 / log w / exp E) * log w := by field_simp
         _ ≤ _ := by simpa [mul_comm] using mul_le_mul_of_nonneg_right he2 hlw.le
  let n := 2 ^ J * 27 * ∏ p ∈ Sw w, p
  have hW : WW J w = (n:ℤ) := by simp only [WW,Wmod,n]; push_cast; ring
  have hn : n ≠ 0 := mul_ne_zero (by positivity) (prod_ne_zero_iff.mpr fun p hp => (Sw_spec w p hp).1.ne_zero)
  have hn' : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hφ : (Nat.totient n : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
    push_cast at h
    exact h
  rw [hW,Int.toNat_natCast]; push_cast; rw [hφ, mul_div_cancel_left₀ _ hn'.ne']
  let S := (Ioc 2 w).filter Nat.Prime
  have hsub : n.primeFactors ⊆ insert 2 S := by
    intro p hp
    obtain ⟨hpp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    rcases eq_or_ne p 2 with rfl|h2
    · exact mem_insert_self _ _
    apply mem_insert_of_mem
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by have := hpp.two_le; omega,?_⟩,hpp⟩
    change p ∣ 2^J*27*(∏ q ∈ Sw w,q) at hd
    rcases hpp.dvd_mul.mp hd with hd|hd
    · rcases hpp.dvd_mul.mp hd with hd|hd
      · exact (h2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow hd))).elim
      · have hp3 := hpp.dvd_of_dvd_pow (n:=3) (m:=3) (by norm_num at hd ⊢; exact hd)
        have := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp hp3
        omega
    · obtain ⟨q,hq,hpq⟩ := ((Nat.prime_iff.mp hpp).dvd_finsetProd_iff (fun q : ℕ => q)).mp hd
      have := (Nat.prime_dvd_prime_iff_eq hpp (Sw_spec w q hq).1).mp hpq
      exact this ▸ (mem_Icc.mp (mem_filter.mp hq).1).2
  have hpos p (hp : p ∈ insert 2 S) : 0 ≤ 1-(p:ℝ)⁻¹ ∧ 1-(p:ℝ)⁻¹ ≤ 1 := by
    have hpp : p.Prime := by rcases mem_insert.mp hp with rfl|hp; exact Nat.prime_two; exact (mem_filter.mp hp).2
    have h1 : (1:ℝ) ≤ p := by exact_mod_cast hpp.one_le
    exact ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ h1),sub_le_self _ (by positivity)⟩
  have hprod : (∏ p ∈ insert 2 S,(1-(p:ℝ)⁻¹)) ≤ ∏ p ∈ n.primeFactors,(1-(p:ℝ)⁻¹) := by
    rw [← prod_sdiff hsub]
    exact mul_le_of_le_one_left (prod_nonneg fun p hp => (hpos _ (hsub hp)).1)
      (prod_le_one₀ (fun p hp => (hpos _ (sdiff_subset hp)).1) (fun p hp => (hpos _ (sdiff_subset hp)).2))
  have h2 : 2 ∉ S := by simp [S]
  rw [prod_insert h2] at hprod
  change (1-(2:ℝ)⁻¹)* (∏ p ∈ S,(1-(p:ℝ)⁻¹)) ≤ _ at hprod
  have heq : (∏ p ∈ S,(1-(p:ℝ)⁻¹)) = eulerBlock 2 w := by simp [S,eulerBlock,one_div]
  rw [heq] at hprod
  dsimp [c]
  nlinarith [mul_le_mul_of_nonneg_left hprod hlw.le]

#print axioms totient_log_lower
end LeanLab.Teravainen2016

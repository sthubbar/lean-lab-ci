/-
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.ShiftedFareyBounds
import LeanLab.Teravainen2016.SelbergFourierCertificate
import LeanLab.Teravainen2016.SingularLower1122d

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

open LeanLab.PNTPort.LargeSieve

/-- Green and Tao, page 166, the sum of the interval kernels used to verify
the majorant Fourier uniformity. The cutoff Q to the fourth power at most M
bounds the off diagonal sum by an absolute constant. -/
theorem interval_kernel_total {M Q : ℕ} (hM : 1 ≤ M) (hQ : 1 ≤ Q)
    (hQM : (Q:ℝ)^4 ≤ M) (h : ℝ) :
    ∑ p ∈ farey Q, ‖(M:ℂ)⁻¹ * ∑ n ∈ range M,
        eC (-((p.2:ℝ)*(if n = 0 then M else n)/p.1)) * eC (h*n/M)‖ ≤ 9 := by
  classical
  have hM0 : (0:ℝ) < M := by exact_mod_cast hM
  have hQ1 : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have ht := farey_kernel_at_point (M := M) (Q := Q) (H := 1) hM hQ
    (by decide) (t := 1) zero_le_one le_rfl (h/M)
  simp only [sub_self,Real.rpow_zero,one_mul,Nat.cast_one,one_div_one,Real.one_rpow,
    Finset.Icc_self,sum_singleton,inv_one,range_one,sum_singleton,Nat.cast_zero,zero_div,sub_zero] at ht
  have hsh : (∑ j ∈ Icc (-1:ℤ) 1, 2/(1+|(j:ℝ)|) *
      (if distInt (h/M-(j:ℝ)/M) ≤ 1/(M:ℝ) then (1:ℝ) else 0)) ≤ 4 := calc
    _ ≤ ∑ j ∈ Icc (-1:ℤ) 1, 2/(1+|(j:ℝ)|) := by
      apply sum_le_sum
      intro j _
      split_ifs <;> simp [show 0 ≤ 2/(1+|(j:ℝ)|) by positivity]
    _ = _ := by norm_num [show Icc (-1:ℤ) 1 = {-1,0,1} by decide]
  have hcard : (farey Q).card ≤ Q^2 := by
    simpa [farey,sq] using (card_le_card
      (filter_subset (fun p : ℕ × ℕ => p.2 < p.1 ∧ p.2.Coprime p.1) (Icc 1 Q ×ˢ range Q)))
  have hc : ((farey Q).card:ℝ) ≤ M :=
    (show ((farey Q).card:ℝ) ≤ (Q:ℝ)^2 by exact_mod_cast hcard).trans
      ((pow_le_pow_right₀ hQ1 (by decide : 2 ≤ 4)).trans hQM)
  have he := (div_le_one hM0).mpr hQM
  have hcost : ((farey Q).card : ℝ) * (2/M) ≤ 2 := by
    rw [← mul_div_assoc,div_le_iff₀ hM0]; linarith
  calc
    _ ≤ ∑ p ∈ farey Q, (1/max 1 (2*M*distInt (h/M-fareyPt p)) + 2/M) := by
      exact sum_le_sum fun p hp => GT42SmallSet1122d.kernel_pointwise M p.1 p.2 hM (mem_farey.mp hp).1 h
    _ ≤ 9 := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      norm_num at ht
      simp only [one_div,mul_ite,mul_one,mul_zero] at hsh ⊢
      linarith

/-- Every squarefree denominator at most w divides the modulus W in
Teräväinen, page 9, display 3.3. These are the small coefficients killed by
Proposition 4.1 iv on page 14. -/
theorem small_squarefree_divides_modulus {J w q : ℕ} (hJ : 5 ≤ J) (hqw : q ≤ w)
    (hq : Squarefree q) : (q:ℤ) ∣ WW J w := by
  obtain ⟨hW,_,_⟩ := SingularLower1122d.WW_facts (w := w) hJ
  rw [← hW]
  apply Int.natCast_dvd_natCast.mpr
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hq]
  have hpos : 0 < WW J w := Wmod_pos (fun r hr => (Sw_spec w r hr).1)
  apply (Nat.prod_primeFactors_dvd_iff (by omega : (WW J w).toNat ≠ 0)).mpr
  rw [SingularLower1122d.WW_primeFactors hJ]
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpw := (Nat.le_of_dvd hq.ne_zero.bot_lt (Nat.dvd_of_mem_primeFactors hp)).trans hqw
  by_cases h2 : p = 2
  · simp [h2]
  by_cases h3 : p = 3
  · simp [h3]
  have h5 : 5 ≤ p := by
    by_contra! hh
    interval_cases p <;> norm_num at *
  simp [h2,h3,Sw,h5,hpw,hprime]

/-- The raw Selberg majorant has Fourier distance at most an absolute
constant times w to the power minus one half from the constant function one.
This checks Green and Tao display 5.5 in Teräväinen, page 17. -/
theorem raw_selberg_fourier_uniform :
    ∃ K : ℝ, 0 < K ∧ ∀ {J w M : ℕ}, 5 ≤ J → wBig ≤ w → ∀ {b : ℤ}, 0 ≤ b →
      b < WW J w → Amenable (WW J w) b → 1 ≤ M → ∀ ξ < M,
      ‖fhat M (envelopingBeta w (WW J w) b M) ξ - (if ξ = 0 then 1 else 0)‖ ≤
        K * (w:ℝ)^(-(1:ℝ)/2) := by
  classical
  obtain ⟨D,hD,H⟩ := selberg_fourier_certificate
  let d := D (1/2)
  have hd : 0 < d := hD _ (by norm_num)
  refine ⟨9*d,by positivity,?_⟩
  intro J w M hJ hw b hb hbW ha hM ξ hξ
  obtain ⟨v,hv1,hvan,hdec,hexp⟩ := H J w hJ hw b hb hbW ha M hM
  let Q := ⌊(M:ℝ)^((1:ℝ)/5)⌋₊
  let S := Icc 1 Q
  let A := fun q : ℕ => (range q).filter (fun a => a.Coprime q)
  let T := fun (q a : ℕ) => (M:ℂ)⁻¹ * ∑ n ∈ range M,
    eC (-((a:ℝ)*(if n = 0 then M else n)/q)) * eC ((-(ξ:ℝ))*n/M)
  let D0 := d*(w:ℝ)^(-(1:ℝ)/2)
  have hD0 : 0 ≤ D0 := mul_nonneg hd.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hQ : 1 ≤ Q := Nat.le_floor (by simpa using Real.one_le_rpow hM1 (by norm_num : (0:ℝ) ≤ 1/5))
  have hQ4 : (Q:ℝ)^4 ≤ M := calc
    _ ≤ ((M:ℝ)^((1:ℝ)/5))^4 := pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) _
    _ = (M:ℝ)^((1:ℝ)/5*4) := (Real.rpow_mul_natCast (by positivity) _ 4).symm
    _ ≤ _ := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hM1 (show (1:ℝ)/5*4 ≤ 1 by norm_num)
  have hsum : fhat M (envelopingBeta w (WW J w) b M) ξ = ∑ q ∈ S, ∑ a ∈ A q, v q a * T q a := by
    calc
      _ = (M:ℂ)⁻¹ * ∑ n ∈ range M, ∑ q ∈ S, (∑ a ∈ A q, v q a *
            eC (-((a:ℝ)*(if n = 0 then M else n)/q))) * eC ((-(ξ:ℝ))*n/M) := by
        unfold fhat
        congr 1
        apply sum_congr rfl
        intro n hn
        rw [hexp n (mem_range.mp hn),sum_mul]
        simp only [S,A,Q,neg_mul,neg_div]
      _ = _ := by
        rw [sum_comm,mul_sum]
        apply sum_congr rfl
        intro q _
        simp_rw [sum_mul]
        rw [sum_comm,mul_sum]
        apply sum_congr rfl
        intro a _
        simp only [T,mul_sum]
        apply sum_congr rfl
        intro n _
        ring
  have h1 : ∑ a ∈ A 1, v 1 a*T 1 a = (if ξ = 0 then 1 else 0) := by
    have hchar : ∑ n ∈ range M, eC ((-(ξ:ℝ))*n/M) = (if (M:ℤ) ∣ -(ξ:ℤ) then (M:ℂ) else 0) := by
      convert lss_orth M (by omega) (-(ξ:ℤ)) using 2 with n
      push_cast; ring_nf
    have hiff : (M:ℤ) ∣ -(ξ:ℤ) ↔ ξ = 0 := by
      rw [Int.dvd_neg,Int.natCast_dvd_natCast]
      exact ⟨fun h => Nat.eq_zero_of_dvd_of_lt h hξ, fun h => h ▸ dvd_zero _⟩
    have hM0 : (M:ℂ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    simp only [neg_mul] at hchar
    simp [A,T,hv1,show eC 0 = 1 by simp [eC],hchar,hiff,hM0,mul_ite]
  have hS : 1 ∈ S := mem_Icc.mpr ⟨le_rfl,hQ⟩
  have hnorm (q) (hq : q ∈ S.erase 1) (a) (ha : a ∈ A q) : ‖v q a‖ ≤ D0 := by
    obtain ⟨hne,hqS⟩ := mem_erase.mp hq
    by_cases hqw : q ≤ w
    · by_cases hsq : Squarefree q
      · rw [hvan q a (Or.inr (small_squarefree_divides_modulus hJ hqw hsq)) hne,norm_zero]; exact hD0
      · rw [hvan q a (Or.inl hsq) hne,norm_zero]; exact hD0
    · have hv := hdec (1/2) (by norm_num) q (mem_Icc.mp hqS).1 a (mem_range.mp (mem_filter.mp ha).1) (mem_filter.mp ha).2
      have hw0 : (0:ℝ) < w := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<10) _) hw
      rw [show (1:ℝ)/2-1 = -1/2 by norm_num] at hv
      exact hv.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hw0
        (by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hqw))) (by norm_num : (-(1:ℝ)/2) ≤ 0)) hd.le)
  have htotal : ∑ q ∈ S, ∑ a ∈ A q, ‖T q a‖ ≤ 9 := by
    have h := interval_kernel_total hM hQ hQ4 (-(ξ:ℝ))
    rw [farey_sum_eq] at h
    simpa [T,S,A,U,Nat.coprime_comm] using h
  rw [hsum,← sum_erase_add _ _ hS,h1,add_sub_cancel_right]
  calc
    _ ≤ ∑ q ∈ S.erase 1, ∑ a ∈ A q, ‖v q a*T q a‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun q _ => norm_sum_le _ _)
    _ ≤ ∑ q ∈ S.erase 1, ∑ a ∈ A q, D0*‖T q a‖ := by
      apply sum_le_sum
      intro q hq
      exact sum_le_sum fun a ha => (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right (hnorm q hq a ha) (norm_nonneg _))
    _ ≤ D0*(∑ q ∈ S, ∑ a ∈ A q, ‖T q a‖) := by
      simp_rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ hD0
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => sum_nonneg fun _ _ => norm_nonneg _)
    _ ≤ D0*9 := mul_le_mul_of_nonneg_left htotal hD0
    _ = _ := by dsimp [D0];ring

end LeanLab.Teravainen2016

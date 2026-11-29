import LeanLab.ExceptionalSet.PrimeProductWeights731
import LeanLab.ExceptionalSet.UpJ200.Lemma2MV.Lemma55KSum
import LeanLab.ExceptionalSet.UpJ200.Lemma2MV.Lemma55Pi12

/-!
Montgomery and Vaughan 1975, page 365, display 6.20.
Source https://doi.org/10.4064/aa-27-1-353-370
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.PrimeProduct731

open Finset DirichletCharacter
open LeanLab.ExceptionalSet.U1539 (eC)
open Lemma2MVSplit (rem66_cchi rem66_tau_principal rem66_cchi_one_eq_gaussSum lem55_termwise_split pi12_euler)
open Lemma3MV617Integral (crossWeight tauInd ramanujanInd)

set_option maxHeartbeats 500000 in
/-- P0015 page 365 display 6.20. The mixed coefficient series is
absolutely convergent and has the stated conductor and totient bound.
The shared factor case vanishes term by term. In the coprime case use
Lemma 5.5 with the principal character as the first input. -/
theorem mv_620_proved731 : type_of% @Lemma3MV617Integral.mv_620 := by
  classical
  obtain ⟨C₁, hC₁, hTerm⟩ := lem55_termwise_split
  obtain ⟨C₂, hC₂, hKsum⟩ := Lemma2MVKSum.lem55_ksum_proved
  refine ⟨C₁ * C₂, by positivity, ?_⟩
  intro r hrz χ hp hsq _ n hn
  let _ : NeZero r := hrz
  have hr : 1 ≤ r := NeZero.pos r
  let w := fun q : ℕ => crossWeight χ q n
  have hw0 : w 0 = 0 := Lemma3MV617Integral.crossWeight_of_tau χ n (Lemma3MV617Integral.tauInd_zero χ)
  have hno (q : ℕ) (hq : ¬ r ∣ q) : w q = 0 :=
    Lemma3MV617Integral.crossWeight_of_tau χ n (Lemma3MV617Integral.tauInd_of_not_dvd χ hq)
  by_cases hcop : n.Coprime r
  swap
  · have hg : 1 < Int.gcd (n : ℤ) r := by
      have hpos := Nat.gcd_pos_of_pos_left r hn
      have hne : Nat.gcd n r ≠ 1 := hcop
      simpa only [Int.gcd, Int.natAbs_natCast] using (show 1 < Nat.gcd n r by omega)
    have hzero : ∀ q, crossWeight χ q n = 0 := crossWeight_eq_zero731 χ hp n hg
    simp only [hzero, norm_zero, summable_zero, tsum_zero, true_and]
    positivity
  have hgr : Nat.gcd r n = 1 := by rw [Nat.gcd_comm]; exact hcop
  have hχ : ‖χ ((n : ℤ) : ZMod r)‖ = 1 := by
    have hu : IsUnit ((n : ℤ) : ZMod r) := by
      simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime n r).mpr hcop
    rw [← hu.unit_spec, χ.unit_norm_eq_one]
  let K (q : ℕ) : ℝ := if r ∣ q then
    if (q / r).Coprime r ∧ Squarefree (q / r) then
      1 / (((q / r).totient : ℝ) * (((q / r) / Nat.gcd (q / r) n).totient : ℝ))
    else 0 else 0
  let U : ℝ := C₁ * ((r : ℝ) / (r.totient : ℝ) ^ 2)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hker (q : ℕ) (hq : 1 ≤ q) : ‖w q‖ ≤ U * K q := by
    by_cases hd : r ∣ q
    swap
    · simp [K, hd, hno q hd]
    let _ : NeZero q := ⟨by omega⟩
    let ψ := changeLevel hd χ
    have hqψ : ψ ^ 2 = 1 := by dsimp [ψ]; rw [← map_pow, hsq, map_one]
    have hψinv : ψ⁻¹ = ψ := (MulChar.isQuadratic_iff_sq_eq_one.mpr hqψ).inv
    have hτ : tauInd χ q = rem66_cchi ψ 1 := by
      rw [tauInd, dite_eq_left (show r ∣ q ∧ q ≠ 0 from ⟨hd, by omega⟩)]
      exact (rem66_cchi_one_eq_gaussSum ψ).symm
    have hR : ramanujanInd χ q n = rem66_cchi ψ (-(n : ℤ)) := by
      rw [ramanujanInd, dite_eq_left hd, rem66_cchi]
      refine sum_congr rfl (fun j _ => ?_)
      congr 2
      push_cast
      ring
    have H := hTerm 1 r 1 χ le_rfl hr isPrimitive_one_level_one hp (-(n : ℤ)) (by omega) q hq ⟨one_dvd _, hd⟩
    simp only [Nat.lcm_one_left, Int.natAbs_neg, Int.natAbs_natCast, hgr, Nat.div_one,
      changeLevel_one, one_mul, Nat.cast_one, div_one, ← pow_two] at H
    rw [Real.sqrt_sq (Nat.cast_nonneg r)] at H
    dsimp only [U, K]
    rw [ite_eq_left hd]
    change ‖rem66_cchi ψ (-(n : ℤ)) * rem66_cchi (1 : DirichletCharacter ℂ q)⁻¹ 1 *
      rem66_cchi ψ⁻¹ 1‖ / (q.totient : ℝ) ^ 2 ≤ _ at H
    rw [hψinv, rem66_tau_principal q hq] at H
    simpa only [w, crossWeight, hτ, hR, norm_div, norm_pow, Complex.norm_natCast, mul_comm,
      mul_left_comm, mul_assoc] using H
  have hfilter : n.primeFactors.filter (fun p => ¬ p ∣ r) = n.primeFactors := by
    apply filter_true_of_mem
    intro p hp' hpr
    have hd := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp') hpr
    exact (Nat.prime_of_mem_primeFactors hp').ne_one (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ hd))
  have hsum (N : ℕ) : ∑ q ∈ Icc 1 N, K q ≤ C₂ * ((n : ℝ) / (n.totient : ℝ)) := by
    have H := hKsum r hr (-(n : ℤ)) (by omega) N
    simp only [Int.natAbs_neg, Int.natAbs_natCast, hfilter, ← pi12_euler n hn] at H
    exact H
  have hpartial (s : Finset ℕ) : ∑ q ∈ s, ‖w q‖ ≤ U * (C₂ * ((n : ℝ) / (n.totient : ℝ))) := by
    have hz : ∀ q ∈ s, ‖w q‖ ≠ 0 → 1 ≤ q := by
      intro q _ hq
      by_contra! h
      have hq0 : q = 0 := by omega
      rw [hq0, hw0, norm_zero] at hq
      exact hq rfl
    rw [← sum_filter_of_ne hz]
    have hsub : s.filter (fun q : ℕ => 1 ≤ q) ⊆ Icc 1 (s.sup id) := by
      intro q hq
      exact mem_Icc.mpr ⟨(mem_filter.mp hq).2, le_sup (f := id) (mem_filter.mp hq).1⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)).trans ?_
    refine (sum_le_sum fun q hq => hker q (mem_Icc.mp hq).1).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hsum (s.sup id)) hU
  have hw : Summable (fun q => ‖w q‖) := summable_of_sum_le (fun _ => norm_nonneg _) hpartial
  refine ⟨hw, ?_⟩
  calc
    _ ≤ ∑' q, ‖w q‖ := norm_tsum_le_tsum_norm hw
    _ ≤ U * (C₂ * ((n : ℝ) / (n.totient : ℝ))) := Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) hpartial
    _ = _ := by rw [hχ]; dsimp [U]; ring

end LeanLab.ExceptionalSet.UpJ200.PrimeProduct731

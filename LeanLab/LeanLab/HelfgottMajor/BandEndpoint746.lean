import LeanLab.HelfgottMajor.REFUTE_leaf_band_zero_count_at_top_level_one
import Mathlib.NumberTheory.LSeries.HardyZ

/-!
The conductor one obstruction to the bound of thirteen at the top of the first tall band.
The count is the one in Helfgott page 38, display 4.26. The positive ordinates come from
Gram's computation as reported by Edwards, chapter 6, page 96.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp388a
open Real

/-- The eight positive critical ordinates and their conjugates remain above the same
lower cutoff in absolute ordinate. The count is from Helfgott display 4.26. -/
theorem band_endpoint_critical_set_above_of_zeta_zeros
    (a : ℝ) (ha : 0 ≤ a) (γ : Fin 8 ↪ ℝ) (hlower : ∀ k, a < γ k)
    (hbound : ∀ k, γ k ≤ 46)
    (hzero : ∀ k, riemannZeta ((1 / 2 : ℂ) + (γ k : ℂ) * Complex.I) = 0) :
    ∃ Z : Finset ℂ, Z.card = 16 ∧ ∀ ρ ∈ Z, ρ.re = 1 / 2 ∧ a < |ρ.im| ∧
      1 ≤ zeroWeight (1 : DirichletCharacter ℂ 1) (2 * π * exp 1 * exp 1 / ((1 : ℕ) : ℝ)) ρ := by
  classical
  have hpos (k : Fin 8) : 0 < γ k := ha.trans_lt (hlower k)
  let χ : DirichletCharacter ℂ 1 := 1
  let H : ℝ := 2 * π * exp 1 * exp 1 / ((1 : ℕ) : ℝ)
  have hH : (46 : ℝ) < H := RefuteLevelOne.top_height_gt_46
  have hL : DirichletCharacter.LFunction χ = riemannZeta :=
    DirichletCharacter.LFunction_modOne_eq
  let z (p : Fin 8 × Bool) : ℂ :=
    (1 / 2 : ℂ) + ((if p.2 then γ p.1 else -γ p.1 : ℝ) : ℂ) * Complex.I
  have hre (p : Fin 8 × Bool) : (z p).re = 1 / 2 := by simp [z]
  have him (p : Fin 8 × Bool) : (z p).im = if p.2 then γ p.1 else -γ p.1 := by simp [z]
  have hinj : Function.Injective z := by
    rintro ⟨j, b⟩ ⟨k, c⟩ h
    have hi := congrArg Complex.im h
    rw [him, him] at hi
    have hj := hpos j
    have hk := hpos k
    cases b <;> cases c <;> simp at hi
    · exact Prod.ext hi rfl
    · linarith
    · linarith
    · exact Prod.ext hi rfl
  have hz (p : Fin 8 × Bool) : riemannZeta (z p) = 0 := by
    obtain ⟨k, b⟩ := p
    cases b
    · have heq : z (k, false) =
          (starRingEnd ℂ) ((1 / 2 : ℂ) + (γ k : ℂ) * Complex.I) := by
        apply Complex.ext <;> simp [z]
      rw [heq, riemannZeta_conj, hzero k, map_zero]
    · simpa [z] using hzero k
  have hw (p : Fin 8 × Bool) : 1 ≤ zeroWeight χ H (z p) := by
    have hb : |(z p).im| ≤ H := by
      rw [him]
      split_ifs <;> simp only [abs_neg, abs_of_pos (hpos p.1)] <;>
        exact (hbound p.1).trans hH.le
    have hmem : z p ∈ ZeroCount1623.stripZeros χ H :=
      ⟨by rw [hL]; exact hz p, by rw [hre]; norm_num, by rw [hre]; norm_num, hb⟩
    have hne : z p ≠ 1 := by
      intro heq
      have hr := congrArg Complex.re heq
      rw [hre] at hr
      norm_num at hr
    unfold ZeroCount1623.stripZeros at hmem
    rw [zeroWeight, Set.indicator_of_mem hmem, hL]
    exact_mod_cast RefuteLevelOne.one_le_order_zeta (hz p) hne
  let Z := Finset.univ.map (⟨z, hinj⟩ : Fin 8 × Bool ↪ ℂ)
  refine ⟨Z, by simp [Z, Finset.card_univ], ?_⟩
  intro w hwZ
  obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hwZ
  have ha' : a < |(z p).im| := by
    rw [him]
    split_ifs <;> simpa [abs_of_pos (hpos p.1)] using hlower p.1
  exact ⟨hre p, ha', hw p⟩

/-- The eight positive critical ordinates and their conjugates give sixteen distinct points.
Each contributes at least one to the count of Helfgott display 4.26. -/
theorem band_endpoint_critical_set_of_zeta_zeros
    (γ : Fin 8 ↪ ℝ) (hpos : ∀ k, 0 < γ k) (hbound : ∀ k, γ k ≤ 46)
    (hzero : ∀ k, riemannZeta ((1 / 2 : ℂ) + (γ k : ℂ) * Complex.I) = 0) :
    ∃ Z : Finset ℂ, Z.card = 16 ∧ ∀ ρ ∈ Z, ρ.re = 1 / 2 ∧
      1 ≤ zeroWeight (1 : DirichletCharacter ℂ 1) (2 * π * exp 1 * exp 1 / ((1 : ℕ) : ℝ)) ρ := by
  obtain ⟨Z, hcard, hZ⟩ := band_endpoint_critical_set_above_of_zeta_zeros
    0 le_rfl γ hpos hbound hzero
  exact ⟨Z, hcard, fun ρ hρ => ⟨(hZ ρ hρ).1, (hZ ρ hρ).2.2⟩⟩

/-- The conductor one count at the band endpoint is at least sixteen.
CONDITIONAL ON eight distinct positive critical line zeros of zeta at heights at most 46.
The strip zero set is finite by `ZeroCount1623.stripZeros_finite`. -/
theorem band_endpoint_count_ge_sixteen_of_zeta_zeros
    (γ : Fin 8 ↪ ℝ) (hpos : ∀ k, 0 < γ k) (hbound : ∀ k, γ k ≤ 46)
    (hzero : ∀ k, riemannZeta ((1 / 2 : ℂ) + (γ k : ℂ) * Complex.I) = 0) :
    16 ≤ zeroCount (1 : DirichletCharacter ℂ 1) (2 * π * exp 1 * exp 1 / ((1 : ℕ) : ℝ)) := by
  classical
  let χ : DirichletCharacter ℂ 1 := 1
  let H : ℝ := 2 * π * exp 1 * exp 1 / ((1 : ℕ) : ℝ)
  have hsum : Summable (zeroWeight χ H) :=
    summable_of_hasFiniteSupport ((ZeroCount1623.stripZeros_finite χ H).subset
      Set.support_indicator_subset)
  obtain ⟨Z, hcard, hZ⟩ := band_endpoint_critical_set_of_zeta_zeros γ hpos hbound hzero
  change 16 ≤ zeroCount χ H
  calc
    16 = ∑ ρ ∈ Z, (1 : ℝ) := by simp [hcard]
    _ ≤ ∑ ρ ∈ Z, zeroWeight χ H ρ := Finset.sum_le_sum fun ρ hρ => (hZ ρ hρ).2
    _ ≤ zeroCount χ H :=
      hsum.sum_le_tsum _ fun ρ _ => Set.indicator_nonneg (fun _ _ => Nat.cast_nonneg _) ρ

/-- Each critical ordinate in a sign-change interval is above the first sample height. -/
theorem eight_critical_ordinates_above_first_sample (t : Fin 9 → ℝ) (ht : StrictMono t)
    (hbound : t (Fin.last 8) ≤ 46)
    (hsign : ∀ i : Fin 8, hardyZ (t i.castSucc) * hardyZ (t i.succ) < 0) :
    ∃ γ : Fin 8 ↪ ℝ, (∀ k, t 0 < γ k) ∧ (∀ k, γ k ≤ 46) ∧
      ∀ k, riemannZeta ((1 / 2 : ℂ) + (γ k : ℂ) * Complex.I) = 0 := by
  have hh (i : Fin 8) : ∃ u ∈ Set.Ioo (t i.castSucc) (t i.succ), hardyZ u = 0 := by
    have hab := (ht (Fin.castSucc_lt_succ (i := i))).le
    rcases mul_neg_iff.mp (hsign i) with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact intermediate_value_Ioo' hab continuous_hardyZ.continuousOn ⟨hb, ha⟩
    · exact intermediate_value_Ioo hab continuous_hardyZ.continuousOn ⟨ha, hb⟩
  choose γ hγ hzero using hh
  have hγmono : StrictMono γ := by
    intro i j hij
    have hij' : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact hij
    exact (hγ i).2.trans_le ((ht.monotone hij').trans (hγ j).1.le)
  refine ⟨⟨γ, hγmono.injective⟩, ?_, ?_, ?_⟩
  · intro i
    exact (ht.monotone (Fin.zero_le i.castSucc)).trans_lt (hγ i).1
  · intro i
    exact (hγ i).2.le.trans ((ht.monotone (Fin.le_last i.succ)).trans hbound)
  · intro i
    exact (hardyZ_eq_zero_iff _).mp (hzero i)

/-- Each of the eight sign changes yields a distinct positive zeta ordinate on the critical line. -/
theorem eight_critical_ordinates_of_hardy_signs (t : Fin 9 → ℝ) (ht : StrictMono t)
    (hpos : 0 < t 0) (hbound : t (Fin.last 8) ≤ 46)
    (hsign : ∀ i : Fin 8, hardyZ (t i.castSucc) * hardyZ (t i.succ) < 0) :
    ∃ γ : Fin 8 ↪ ℝ, (∀ k, 0 < γ k) ∧ (∀ k, γ k ≤ 46) ∧
      ∀ k, riemannZeta ((1 / 2 : ℂ) + (γ k : ℂ) * Complex.I) = 0 := by
  obtain ⟨γ, hγ, hupper, hzero⟩ := eight_critical_ordinates_above_first_sample
    t ht hbound hsign
  exact ⟨γ, fun k => hpos.trans (hγ k), hupper, hzero⟩

/-- Eight disjoint sign changes of Hardy Z certify the lower count at conductor one.
CONDITIONAL ON the sign changes. The interval method is described by Edwards, chapter 6, page 96. -/
theorem band_endpoint_count_ge_sixteen_of_hardy_signs (t : Fin 9 → ℝ) (ht : StrictMono t)
    (hpos : 0 < t 0) (hbound : t (Fin.last 8) ≤ 46)
    (hsign : ∀ i : Fin 8, hardyZ (t i.castSucc) * hardyZ (t i.succ) < 0) :
    16 ≤ zeroCount (1 : DirichletCharacter ℂ 1) (2 * π * exp 1 * exp 1 / ((1 : ℕ) : ℝ)) := by
  obtain ⟨γ, hγpos, hγbound, hγzero⟩ := eight_critical_ordinates_of_hardy_signs t ht hpos hbound hsign
  exact band_endpoint_count_ge_sixteen_of_zeta_zeros γ hγpos hγbound hγzero

end LeanLab.HelfgottMajor.Decomp388a

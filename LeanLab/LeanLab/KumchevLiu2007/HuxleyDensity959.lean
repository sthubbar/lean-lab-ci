import LeanLab.KumchevLiu2007.HuxleyPositiveCount959
import LeanLab.HelfgottMajor.ZeroCount1623
import LeanLab.PNTPort.DirichletZF.SiegelSigns

/-!
Kumchev and Liu, arXiv 0801.0130, pages 5 and 15.
Huxley, On the Difference between Consecutive Primes, page 164,
displays 1.4 and 1.5 and Section 6. https://doi.org/10.1007/BF01418933
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Task556a

open scoped Classical ComplexConjugate BigOperators

/-- CONDITIONAL on the cited positive ordinate density bound.
The positive half is included directly. Conjugation maps the negative half
into the same count and preserves multiplicities. The real segment contributes no zeros. -/
theorem psc_huxley_density_of_positive_ordinates
    (hDensity : PscHuxleyPositiveDensity) (Z : ℝ → Finset ℂ)
    (hz : ∀ {T : ℝ} {ρ : ℂ}, ρ ∈ Z T →
      riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) :
    ∃ D d : ℝ, 0 < D ∧ ∀ T σ : ℝ, 2 ≤ T → 7 / 12 ≤ σ → σ ≤ 1 →
      (∑ ρ ∈ (Z T).filter (fun ρ => σ ≤ ρ.re),
        (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
          D * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ d := by
  obtain ⟨C, hC, hDensity⟩ := hDensity
  refine ⟨2 * C * 3 ^ (38 : ℕ), 38, by positivity, ?_⟩
  intro T σ hT hσ hσ1
  let W := (Z T).filter (fun ρ => σ ≤ ρ.re)
  let positive (ρ : ℂ) : Prop := 0 < ρ.im
  let reflect : ℂ ↪ ℂ := ⟨conj, fun _ _ h => by simpa using congrArg conj h⟩
  let m (ρ : ℂ) : ℝ := analyticOrderNatAt riemannZeta ρ
  let P := pscPositiveDensityZeros σ T
  have hmem {ρ : ℂ} : ρ ∈ P ↔ riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      0 < ρ.im ∧ ρ.im ≤ T ∧ σ ≤ ρ.re := by
    simp only [P, pscPositiveDensityZeros, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hW {ρ : ℂ} (hρ : ρ ∈ W) :
      (riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) ∧ σ ≤ ρ.re := by
    obtain ⟨hρZ, hσρ⟩ := Finset.mem_filter.mp hρ
    exact ⟨hz hρZ, hσρ⟩
  have hpos : W.filter positive ⊆ P := by
    intro ρ hρ
    obtain ⟨hρW, hρpos⟩ := Finset.mem_filter.mp hρ
    obtain ⟨⟨hzero, hleft, hright, height⟩, hσρ⟩ := hW hρW
    exact hmem.mpr ⟨hzero, hleft, hright, hρpos, (le_abs_self _).trans height, hσρ⟩
  have hneg : (W.filter (fun ρ => ¬ positive ρ)).map reflect ⊆ P := by
    intro z hzP
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_map.mp hzP
    obtain ⟨hρW, hρnonpos⟩ := Finset.mem_filter.mp hρ
    obtain ⟨⟨hzero, hleft, hright, height⟩, hσρ⟩ := hW hρW
    have himne : ρ.im ≠ 0 := by
      intro him
      have hreal : (ρ.re : ℂ) = ρ := Complex.ext (by simp) (by simpa using him.symm)
      have hnegative := (LeanLab.PNTPort.DirichletZF.riemannZeta_real_neg hleft hright).2
      rw [hreal, hzero, Complex.zero_re] at hnegative
      exact (lt_irrefl _ hnegative)
    have him : ρ.im < 0 := (le_of_not_gt hρnonpos).lt_of_ne himne
    change conj ρ ∈ P
    apply hmem.mpr
    refine ⟨by rw [riemannZeta_conj, hzero, map_zero], ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [Complex.conj_re] using hleft
    · simpa only [Complex.conj_re] using hright
    · simpa only [Complex.conj_im, neg_pos] using him
    · simpa only [Complex.conj_im, abs_of_neg him] using height
    · simpa only [Complex.conj_re] using hσρ
  have hreflect :
      (∑ ρ ∈ (W.filter (fun ρ => ¬ positive ρ)).map reflect, m ρ) =
        ∑ ρ ∈ W.filter (fun ρ => ¬ positive ρ), m ρ := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hright := (hW (Finset.mem_filter.mp hρ).1).1.2.2.1
    have hρone : ρ ≠ 1 := by
      intro he
      rw [he, Complex.one_re] at hright
      exact (lt_irrefl _ hright)
    have han : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ hρone
    have hord := LeanLab.HelfgottMajor.ZeroCount1623.order_conj han
    have hfun : (fun z : ℂ => conj (riemannZeta (conj z))) = riemannZeta := by
      funext z
      rw [riemannZeta_conj, Complex.conj_conj]
    rw [hfun] at hord
    exact congrArg (fun n : ℕ∞ => (n.toNat : ℝ)) hord
  have hsum (S : Finset ℂ) (hS : S ⊆ P) : (∑ ρ ∈ S, m ρ) ≤ ∑ ρ ∈ P, m ρ :=
    Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by dsimp [m]; positivity)
  have hsumNeg := hsum _ hneg
  rw [hreflect] at hsumNeg
  have htwo : (∑ ρ ∈ W, m ρ) ≤ 2 * ∑ ρ ∈ P, m ρ := by
    rw [← Finset.sum_filter_add_sum_filter_not W positive m, two_mul]
    exact add_le_add (hsum _ hpos) hsumNeg
  have hTpos : 0 < T := by linarith
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hT
  have hlogLower : (1 / 2 : ℝ) ≤ Real.log T := by linarith [Real.log_two_gt_d9]
  have hlogThree : 1 + Real.log T ≤ 3 * Real.log T := by linarith
  have hlogCost : (1 + Real.log T) ^ (38 : ℕ) ≤ (3 * Real.log T) ^ (38 : ℕ) :=
    pow_le_pow_left₀ (by linarith) hlogThree _
  have hpositiveDensity := hDensity σ ⟨by linarith, hσ1⟩ T hT
  calc
    (∑ ρ ∈ W, m ρ) ≤ 2 * ∑ ρ ∈ P, m ρ := htwo
    _ ≤ 2 * (C * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (1 + Real.log T) ^ (38 : ℕ)) :=
      mul_le_mul_of_nonneg_left hpositiveDensity (by norm_num)
    _ ≤ 2 * (C * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (3 * Real.log T) ^ (38 : ℕ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogCost (by positivity))
        (by norm_num)
    _ = _ := by
      rw [mul_pow, show (38 : ℝ) = ((38 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring

end LeanLab.KumchevLiu2007.Task556a

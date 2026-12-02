/-
P0088 page 12, Case 3 of Lemma 3.4.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_upper_half_order_cut

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory
open scoped BigOperators ENNReal

/-- LEAF. Class EASY. P0088 page 12, Case 3 of Lemma 3.4.
Apply finite comparison removal in L2. The same coefficients work over
the entire measure space. -/
theorem upper_half_order_cuts_energy {Ω ι κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Finset ι) (T : Finset κ) (F : ι → κ → Ω → ℂ)
    (hF : ∀ i k, MemLp (F i k) 2 μ) (J : ℕ)
    (cuts : List ((ι → ℕ) × (κ → ℕ)))
    (hl : ∀ p ∈ cuts, ∀ i ∈ S, p.1 i < 2 ^ J)
    (hr : ∀ p ∈ cuts, ∀ k ∈ T, p.2 k < 2 ^ J)
    (a : ι → ℂ) (b : κ → ℂ) :
    ∃ (a' : ι → ℂ) (b' : κ → ℂ), (∀ i, ‖a' i‖ ≤ ‖a i‖) ∧ (∀ k, ‖b' k‖ ≤ ‖b k‖) ∧
      (∫ t, ‖∑ i ∈ S, ∑ k ∈ T,
        if ∀ p ∈ cuts, p.1 i < p.2 k then a i * b k * F i k t else 0‖ ^ 2 ∂μ) ≤
        (J : ℝ) ^ (2 * cuts.length) * (∫ t, ‖∑ i ∈ S, ∑ k ∈ T,
          a' i * b' k * F i k t‖ ^ 2 ∂μ) := by
  classical
  let K (i : ι) (k : κ) := (hF i k).toLp (F i k)
  have hEnergy (w : ι → κ → ℂ) :
      ‖∑ i ∈ S, ∑ k ∈ T, w i k • K i k‖ ^ 2 =
        ∫ t, ‖∑ i ∈ S, ∑ k ∈ T, w i k * F i k t‖ ^ 2 ∂μ := by
    let G : Lp ℂ 2 μ := ∑ i ∈ S, ∑ k ∈ T, w i k • K i k
    have hInner (i : ι) :
        ⇑(∑ k ∈ T, w i k • K i k) =ᵐ[μ] fun t => ∑ k ∈ T, w i k * F i k t := by
      have hTerms : ∀ᵐ t ∂μ, ∀ k ∈ T, (w i k • K i k) t = w i k * F i k t :=
        (eventually_all_finset T).mpr fun k _ => (Lp.coeFn_smul _ _).trans
          (((hF i k).coeFn_toLp).mono fun t ht => by simp [K, ht, smul_eq_mul])
      exact (Lp.coeFn_fun_finsetSum _ _).trans (hTerms.mono fun _ ht => Finset.sum_congr rfl ht)
    have hG : (⇑G : Ω → ℂ) =ᵐ[μ] fun t => ∑ i ∈ S, ∑ k ∈ T, w i k * F i k t := by
      have hTerms : ∀ᵐ t ∂μ, ∀ i ∈ S,
          (∑ k ∈ T, w i k • K i k) t = ∑ k ∈ T, w i k * F i k t :=
        (eventually_all_finset S).mpr fun i _ => hInner i
      exact (Lp.coeFn_fun_finsetSum _ _).trans (hTerms.mono fun _ ht => Finset.sum_congr rfl ht)
    change ‖G‖ ^ 2 = _
    rw [Lp.norm_def, toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal
      two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable G)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [← one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt
      (integral_nonneg fun _ => sq_nonneg _)]
    exact integral_congr_ae (hG.mono fun t ht => by simp only [ht])
  obtain ⟨a', b', ha', hb', hcut⟩ := upper_half_order_cuts_bound S T K J cuts hl hr a b
  refine ⟨a', b', ha', hb', ?_⟩
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hcut 2
  let w i k := if ∀ p ∈ cuts, p.1 i < p.2 k then a i * b k else 0
  have hw (i : ι) (k : κ) :
      (if ∀ p ∈ cuts, p.1 i < p.2 k then (a i * b k) • K i k else 0) = w i k • K i k := by
    dsimp only [w]
    split <;> simp
  simp only [hw] at hsq
  rw [mul_pow, ← pow_mul, Nat.mul_comm cuts.length 2, hEnergy, hEnergy] at hsq
  simpa only [w, ite_mul, zero_mul] using hsq

end LeanLab.KumchevLiu2007.BlockSplit628

/-
AI wrote this Lean code for CODEX task759. Goldbach is open.
Weighted comparison for a finite prime prefix.
-/
import LeanLab.AlmostPrimeSums.RosserRecursion759
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace LeanLab.AlmostPrimeSums.Decomp1527b
open LeanLab.AlmostPrimeSums.RosserRecursion759
open Finset Real MeasureTheory BoundingSieve
open scoped Interval

/-- Finite partial summation against a positive tail majorant. This is the
comparison step in Iwaniec, Rosser's sieve, p. 198 Lemma 21. -/
theorem weighted_sum_le_of_tail_le759 (P : Finset ℕ) (m : ℕ → ℝ)
    (a b c : ℝ) (R H : ℝ → ℝ) (hab : a ≤ b) (hc : 0 ≤ c)
    (hP : ∀ p ∈ P, (p : ℝ) ∈ Set.Icc a b) (hm : ∀ p ∈ P, 0 ≤ m p)
    (hR : ContinuousOn R (Set.Icc a b)) (hR0 : ∀ t ∈ Set.Icc a b, 0 ≤ R t)
    (hH : ContinuousOn H (Set.Icc a b)) (hH0 : ∀ t ∈ Set.Icc a b, 0 ≤ H t)
    (hmono : MonotoneOn H (Set.Icc a b))
    (htail : ∀ t ∈ Set.Icc a b,
      (∑ p ∈ P.filter (fun p : ℕ => t ≤ (p : ℝ)), m p) ≤ c + ∫ u in t..b, R u) :
    ∑ p ∈ P, m p * H p ≤ c * H b + ∫ t in a..b, R t * H t := by
  classical
  induction P using Finset.induction_on_min generalizing a H with
  | empty =>
    rw [Finset.sum_empty]
    exact add_nonneg (mul_nonneg hc (hH0 b ⟨hab, le_rfl⟩))
      (intervalIntegral.integral_nonneg hab fun t ht => mul_nonneg (hR0 t ht) (hH0 t ht))
  | insert p P hpmin ih =>
    have hpP : p ∉ P := fun hp => lt_irrefl _ (hpmin _ hp)
    have hp := hP p (Finset.mem_insert_self _ _)
    have hsub : Set.Icc (p : ℝ) b ⊆ Set.Icc a b := fun _ ht => ⟨hp.1.trans ht.1, ht.2⟩
    have hinsert : ∀ q ∈ P, q ∈ insert p P := fun _ hq => Finset.mem_insert_of_mem hq
    have hmem : ∀ q ∈ P, (q : ℝ) ∈ Set.Icc (p : ℝ) b := fun q hq =>
      ⟨by exact_mod_cast (hpmin q hq).le, (hP q (hinsert q hq)).2⟩
    have hshift : ∀ t ∈ Set.Icc (p : ℝ) b, 0 ≤ H t - H p := fun t ht =>
      sub_nonneg.mpr (hmono hp (hsub ht) ht.1)
    have hrest := ih p (fun t => H t - H p) hp.2 hmem
      (fun q hq => hm q (hinsert q hq)) (hR.mono hsub) (fun t ht => hR0 t (hsub ht))
      ((hH.mono hsub).sub continuousOn_const) hshift
      (fun x hx y hy hxy => sub_le_sub_right (hmono (hsub hx) (hsub hy) hxy) _)
      (fun t ht => (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ (Finset.subset_insert p P))
        (fun q hq _ => hm q (Finset.mem_filter.mp hq).1)).trans (htail t (hsub ht)))
    have hfilter : (insert p P).filter (fun q : ℕ => (p : ℝ) ≤ (q : ℝ)) = insert p P := by
      refine Finset.filter_eq_self.mpr fun q hq => ?_
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact le_rfl
      · exact (hmem q hq).1
    have htotal := htail p hp
    rw [hfilter] at htotal
    have hdecomp :
        (∑ q ∈ insert p P, m q * H q) =
          H p * (∑ q ∈ insert p P, m q) + ∑ q ∈ P, m q * (H q - H p) := by
      rw [Finset.sum_insert hpP, Finset.sum_insert hpP]
      simp only [mul_add, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
      have hm : (∑ q ∈ P, H p * m q) = ∑ q ∈ P, m q * H p :=
        Finset.sum_congr rfl (fun _ _ => mul_comm ..)
      rw [hm]
      ring
    have hRp : IntervalIntegrable R volume (p : ℝ) b := (hR.mono hsub).intervalIntegrable_of_Icc hp.2
    have hRHp : IntervalIntegrable (fun t => R t * H t) volume (p : ℝ) b := ((hR.mul hH).mono hsub).intervalIntegrable_of_Icc hp.2
    have hsubint :
        (∫ t in (p : ℝ)..b, R t * (H t - H p)) =
          (∫ t in (p : ℝ)..b, R t * H t) - (∫ t in (p : ℝ)..b, R t) * H p := by
      simp only [mul_sub]
      rw [intervalIntegral.integral_sub hRHp (hRp.mul_const (H p)), intervalIntegral.integral_mul_const]
    have hleft : IntervalIntegrable (fun t => R t * H t) volume a (p : ℝ) := ((hR.mul hH).mono
      (fun t (ht : t ∈ Set.Icc a (p : ℝ)) => ⟨ht.1, ht.2.trans hp.2⟩)).intervalIntegrable_of_Icc hp.1
    have hleft0 := intervalIntegral.integral_nonneg (μ := volume) hp.1
      (f := fun t => R t * H t) fun t ht =>
        mul_nonneg (hR0 t ⟨ht.1, ht.2.trans hp.2⟩) (hH0 t ⟨ht.1, ht.2.trans hp.2⟩)
    rw [hdecomp]
    calc
      _ ≤ H p * (c + ∫ t in (p : ℝ)..b, R t) +
          (c * (H b - H p) + ∫ t in (p : ℝ)..b, R t * (H t - H p)) :=
        add_le_add (mul_le_mul_of_nonneg_left htotal (hH0 p hp)) hrest
      _ = c * H b + ∫ t in (p : ℝ)..b, R t * H t := by rw [hsubint]; ring
      _ ≤ _ := by
        rw [← intervalIntegral.integral_add_adjacent_intervals hleft hRHp]
        linarith

/-- The decreasing child profile can be summed against a logarithmic
tail bound. Derived from the partial summation in Iwaniec p. 198
equation 8.2 and the substitution in BJS p. 11 equation 34. -/
theorem weighted_stopping_log_le759 (P : Finset ℕ) (m : ℕ → ℝ)
    (a b L V δ : ℝ) (ha : 1 < a) (hab : a ≤ b) (hL : 0 < L)
    (hV : 0 ≤ V) (hδ : 0 ≤ δ)
    (hP : ∀ p ∈ P, (p : ℝ) ∈ Set.Icc a b) (hm : ∀ p ∈ P, 0 ≤ m p)
    (htail : ∀ t ∈ Set.Icc a b,
      (∑ p ∈ P.filter (fun p : ℕ => t ≤ (p : ℝ)), m p) ≤
        V * ((1 + δ) * log b / log t - 1))
    (H : ℝ → ℝ) (hH : ContinuousOn H (Set.Icc (L / log b) (L / log a)))
    (hH0 : ∀ t ∈ Set.Icc (L / log b) (L / log a), 0 ≤ H t)
    (hmono : AntitoneOn H (Set.Icc (L / log b) (L / log a))) :
    ∑ p ∈ P, m p * H (L / log (p : ℝ)) ≤
      V * (δ * H (L / log b) + ((1 + δ) * log b / L) *
        ∫ t in (L / log b)..(L / log a), H t) := by
  classical
  let F : ℝ → ℝ := fun t => L / log t
  let F' : ℝ → ℝ := fun t => -L * (t⁻¹ / log t ^ 2)
  let R : ℝ → ℝ := fun t => V * (1 + δ) * log b * (t⁻¹ / log t ^ 2)
  have ha0 : 0 < a := by linarith
  have hb : 1 < b := ha.trans_le hab
  have hlogb : 0 < log b := log_pos hb
  have hlog (t : ℝ) (ht : t ∈ Set.Icc a b) : 0 < log t := log_pos (ha.trans_le ht.1)
  have hnonzero (t : ℝ) (ht : t ∈ Set.Icc a b) : t ≠ 0 := (ha0.trans_le ht.1).ne'
  have hnum : 0 ≤ V * (1 + δ) * log b :=
    mul_nonneg (mul_nonneg hV (by linarith)) hlogb.le
  have hbase : ContinuousOn (fun t : ℝ => t⁻¹ / log t ^ 2) (Set.Icc a b) := by
    apply (continuousOn_id.inv₀ hnonzero).div
    · exact (continuousOn_id.log hnonzero).pow _
    · exact fun t ht => pow_ne_zero _ (hlog t ht).ne'
  have hcontR : ContinuousOn R (Set.Icc a b) := hbase.const_mul _
  have hR0 (t : ℝ) (ht : t ∈ Set.Icc a b) : 0 ≤ R t :=
    mul_nonneg hnum (div_nonneg (inv_nonneg.mpr (ha0.trans_le ht.1).le) (sq_nonneg _))
  have hcontF : ContinuousOn F (Set.Icc a b) :=
    continuousOn_const.div (continuousOn_id.log hnonzero) (fun t ht => (hlog t ht).ne')
  have hFanti : AntitoneOn F (Set.Icc a b) := by
    intro x hx y hy hxy
    exact div_le_div_of_nonneg_left hL.le (hlog x hx)
      (log_le_log (ha0.trans_le hx.1) hxy)
  have hmaps : Set.MapsTo F (Set.Icc a b) (Set.Icc (F b) (F a)) := by
    intro t ht
    exact ⟨hFanti ht ⟨hab, le_rfl⟩ ht.2, hFanti ⟨le_rfl, hab⟩ ht ht.1⟩
  have hRf (u : ℝ) (hu : u ∈ Set.Icc a b) :
      V * δ + (∫ t in u..b, R t) = V * ((1 + δ) * log b / log u - 1) := by
    dsimp [R]
    rw [intervalIntegral.integral_const_mul, integral_inv_div_log_sq (ha.trans_le hu.1) hb]
    field_simp [hlogb.ne', (hlog u hu).ne']
    ring
  have hw := weighted_sum_le_of_tail_le759 P m a b (V * δ) R (H ∘ F) hab (mul_nonneg hV hδ)
    hP hm hcontR hR0 (hH.comp hcontF hmaps) (fun t ht => hH0 _ (hmaps ht))
    (fun x hx y hy hxy => hmono (hmaps hy) (hmaps hx) (hFanti hx hy hxy)) (by
      intro t ht
      rw [hRf t ht]
      exact htail t ht)
  have hderiv (t : ℝ) (ht : t ∈ Set.uIcc a b) : HasDerivAt F (F' t) t := by
    rw [Set.uIcc_of_le hab] at ht
    have hd := (hasDerivAt_const t L).div
      (Real.hasDerivAt_log (hnonzero t ht)) (hlog t ht).ne'
    convert hd using 1
    dsimp [F, F']
    ring
  have hF' : ContinuousOn F' (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact hbase.const_mul _
  have hHimage : ContinuousOn H (F '' Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact hH.mono hmaps.image_subset
  have hsub := intervalIntegral.integral_comp_mul_deriv' hderiv hF' hHimage
  have hfactor : (∫ t in a..b, R t * H (F t)) =
      -(V * (1 + δ) * log b / L) * (∫ t in F a..F b, H t) := by
    rw [← hsub, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [F', R]
    field_simp [hL.ne']
  rw [intervalIntegral.integral_symm (f := H) (F b) (F a)] at hfactor
  change ∑ p ∈ P, m p * H (F p) ≤ _ at hw
  rw [show (fun t => R t * (H ∘ F) t) = (fun t => R t * H (F t)) by rfl, hfactor] at hw
  change ∑ p ∈ P, m p * H (F p) ≤
    V * (δ * H (F b) + ((1 + δ) * log b / L) * ∫ t in F b..F a, H t)
  calc
    _ ≤ V * δ * H (F b) + (-(V * (1 + δ) * log b / L)) * (-(∫ t in F b..F a, H t)) := hw
    _ = _ := by ring

/-- One logarithmic partial summation step for the actual finite prime
prefix. It applies to a continuous nonnegative decreasing child profile.
Derived from BJS p. 11 equation 34 and Iwaniec p. 198 equation 8.2. -/
theorem rosser_weighted_stopping_log_le759 (s : BoundingSieve)
    (K a b L : ℝ) (hK : 0 ≤ K) (hden : LinearDensity s K) (ha : 2 ≤ a)
    (hab : a ≤ b) (hL : 0 < L) (H : ℝ → ℝ)
    (hH : ContinuousOn H (Set.Icc (L / log b) (L / log a)))
    (hH0 : ∀ t ∈ Set.Icc (L / log b) (L / log a), 0 ≤ H t)
    (hmono : AntitoneOn H (Set.Icc (L / log b) (L / log a))) :
    (∑ p ∈ s.prodPrimes.primeFactors.filter
        (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b),
      (s.nu p * ∏ q ∈ s.prodPrimes.primeFactors.filter (fun q => q < p), (1 - s.nu q)) *
        H (L / log (p : ℝ))) ≤
      rosserPrefixProduct326 s b *
        ((K / log a) * H (L / log b) + ((1 + K / log a) * log b / L) *
          ∫ t in (L / log b)..(L / log a), H t) := by
  classical
  let P := s.prodPrimes.primeFactors.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b)
  let m : ℕ → ℝ := fun p => s.nu p *
    ∏ q ∈ s.prodPrimes.primeFactors.filter (fun q => q < p), (1 - s.nu q)
  let V := rosserPrefixProduct326 s b
  let δ := K / log a
  have hlb : 0 < log b := log_pos (by linarith)
  have hla : 0 < log a := log_pos (by linarith)
  have hfactor (q : ℕ) (hq : q ∈ s.prodPrimes.primeFactors) : 0 ≤ 1 - s.nu q :=
    (sub_pos.mpr (s.nu_lt_one_of_prime q (Nat.prime_of_mem_primeFactors hq)
      (Nat.dvd_of_mem_primeFactors hq))).le
  have hV : 0 ≤ V := Finset.prod_nonneg fun q hq => hfactor q (Finset.mem_filter.mp hq).1
  have hδ : 0 ≤ δ := div_nonneg hK hla.le
  have hP : ∀ p ∈ P, (p : ℝ) ∈ Set.Icc a b := fun p hp =>
    ⟨(Finset.mem_filter.mp hp).2.1, (Finset.mem_filter.mp hp).2.2.le⟩
  have hm : ∀ p ∈ P, 0 ≤ m p := by
    intro p hp
    have h := (Finset.mem_filter.mp hp).1
    exact mul_nonneg (s.nu_pos_of_prime p (Nat.prime_of_mem_primeFactors h)
      (Nat.dvd_of_mem_primeFactors h)).le
      (Finset.prod_nonneg fun q hq => hfactor q (Finset.mem_filter.mp hq).1)
  have htail (t : ℝ) (ht : t ∈ Set.Icc a b) :
      (∑ p ∈ P.filter (fun p : ℕ => t ≤ (p : ℝ)), m p) ≤
        V * ((1 + δ) * log b / log t - 1) := by
    have hfilter :
        P.filter (fun p : ℕ => t ≤ (p : ℝ)) =
          s.prodPrimes.primeFactors.filter (fun p : ℕ => t ≤ (p : ℝ) ∧ (p : ℝ) < b) := by
      ext p
      simp only [P, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hp, _, hb⟩, htp⟩
        exact ⟨hp, htp, hb⟩
      · rintro ⟨hp, htp, hb⟩
        exact ⟨⟨hp, ht.1.trans htp, hb⟩, htp⟩
    rw [hfilter]
    change rosserIntervalBoundary326 s t b ≤ _
    rcases ht.2.eq_or_lt with he | he
    · subst t
      rw [rosserIntervalBoundary_eq_zero326 s b b le_rfl, mul_div_assoc, div_self hlb.ne',
        mul_one, add_sub_cancel_left]
      exact mul_nonneg hV hδ
    · have hl := log_le_log (by linarith : 0 < a) ht.1
      have hld : K / log t ≤ δ := div_le_div_of_nonneg_left hK hla hl
      refine (rosserIntervalBoundary_le_density326 s K t b hden (ha.trans ht.1) he).trans ?_
      apply mul_le_mul_of_nonneg_left _ hV
      apply sub_le_sub_right _ 1
      rw [mul_div_assoc, mul_comm (1 + δ)]
      apply mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hlb.le (hla.le.trans hl))
  exact weighted_stopping_log_le759 P m a b L V δ (by linarith) hab hL hV hδ
    hP hm htail H hH hH0 hmono

end LeanLab.AlmostPrimeSums.Decomp1527b

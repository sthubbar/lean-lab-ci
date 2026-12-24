import LeanLab.ChirreHagen2025.Decomp536a
import LeanLab.PNTPort.ZetaZeros.Sym
import LeanLab.ChirreHagen2025.Decomp536aSplitMassAuxQ8n4v

/-!
Split of `Decomp536a.verified_reciprocal_mass`, burst-20261122, session S88.
Ramare 2013 page 118 Lemma 4.3, Lemma 4.2 and the first estimate after equation 5.1.
The finite zero set is cut at the verified height 2.44 * 10 ^ 12: the low part is
bounded by the full reciprocal mass 2 + gamma - log 4 pi, about 0.04619, and the
high part by the Lemma 4.2 tail.
AI wrote this Lean code. Goldbach is open.
-/
namespace LeanLab.ChirreHagen2025.Decomp536aSplitMass

/-- LEAF: Ramare 2013 page 118 Lemma 4.3 with the verified zeros, the low-height
reciprocal mass. Every finite set of nontrivial zeros of height at most
2.44 * 10 ^ 12 has multiplicity weighted reciprocal mass at most 0.0462, since the full
sum over all nontrivial zeros of the real part of 1/(rho (1 - rho)) equals
2 + gamma - log 4 pi, all its terms are positive, and on the critical line that real
part equals 1/|rho (rho - 1)|. Class HARD. -/
theorem low_reciprocal_mass (s : Finset ℂ)
    (hs : ∀ z ∈ s, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ 2.44 * 10 ^ 12) :
    (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) / ‖z * (z - 1)‖) ≤ 0.0462 := by
  exact LeanLab.ChirreHagen2025.Decomp536aSplitMassAuxQ8n4v.low_reciprocal_mass_aux_q8n4v s hs

section MassHelpers

open MeasureTheory Complex Set Filter Topology

/-! ### Private helpers towards `high_reciprocal_mass`

`high_reciprocal_mass` asks for the Ramare 2013 Lemma 4.2 tail of the reciprocal mass.
Beyond Mathlib it needs only an explicit Riemann--von Mangoldt style zero count: the
lab's `PNTPort.ZetaZeros` development supplies one from Jensen's formula, but with an
existential constant. The private steps below redo that chain with the constant
tracked, then turn the local window count into a dyadic shell count and sum the shells. -/

/-- Euler--Maclaurin leading term: `‖ζ s - (1 + 1/(s-1))‖ ≤ ‖s‖ / re s`. This is the
quantitative half of `ZetaZeros.norm_zeta_le`, kept without the hypothesis
`1 ≤ ‖s - 1‖`. -/
private lemma norm_zeta_sub_leading_le {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s - (1 + 1 / (s - 1))‖ ≤ ‖s‖ / s.re := by
  have domBound {x : ℝ} (hu : x ∈ Set.Ioi 1) : |Int.fract x| * ‖(x : ℂ) ^ (-s - 1)‖
      ≤ x ^ (-s.re - 1) := by
    rw [Set.mem_Ioi] at hu
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, Int.abs_fract]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) _) (Int.fract_lt_one x).le
  have domIntegral : MeasureTheory.Integrable (fun x : ℝ => x ^ (-s.re - 1))
      (MeasureTheory.volume.restrict (Set.Ioi 1)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hint : ‖∫ (u : ℝ) in Set.Ioi 1, (↑(Int.fract u) : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤
      1 / s.re := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    have hI := integral_Ioi_rpow_of_lt (a := -s.re - 1) (by linarith) one_pos
    simp only [sub_add_cancel, Real.one_rpow, neg_div_neg_eq] at hI
    simp only [Complex.norm_mul, Complex.norm_real, ← hI]
    refine integral_mono_ae (domIntegral.mono' (((measurable_fract.abs).mul
      ((Complex.measurable_ofReal.pow_const _).norm)).aestronglyMeasurable) ?_) domIntegral
      (by filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx using domBound hx)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), Real.norm_eq_abs]
    exact domBound hx
  have hmul : ‖s * ∫ (u : ℝ) in Set.Ioi 1, (↑(Int.fract u) : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤
      ‖s‖ / s.re := by
    rw [norm_mul, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hint (norm_nonneg _)
  rw [ZetaAltFormula hs hs1]
  simp only [riemannZeta1]
  have hsub : (1 + 1 / (s - 1) -
        s * ∫ (u : ℝ) in Set.Ioi 1, (↑(Int.fract u) : ℂ) * (u : ℂ) ^ (-s - 1)) -
        (1 + 1 / (s - 1)) =
      -(s * ∫ (u : ℝ) in Set.Ioi 1, (↑(Int.fract u) : ℂ) * (u : ℂ) ^ (-s - 1)) := by
    ring
  rw [hsub, norm_neg]
  exact hmul

/-- `1/2 ≤ ‖ζ 3‖`. -/
private lemma zeta_three_norm_ge : (1 : ℝ) / 2 ≤ ‖riemannZeta 3‖ := by
  have h := norm_zeta_sub_leading_le (s := (3 : ℂ)) (by norm_num) (by norm_num)
  have hlead : ‖(1 : ℂ) + 1 / ((3 : ℂ) - 1)‖ = 3 / 2 := by
    norm_num
  have hgap : ‖riemannZeta 3 - (1 + 1 / ((3 : ℂ) - 1))‖ ≤ 1 := by
    refine h.trans ?_
    norm_num
  have htriangle := abs_norm_sub_norm_le (riemannZeta 3) ((1 : ℂ) + 1 / ((3 : ℂ) - 1))
  rw [hlead] at htriangle
  linarith [neg_le_of_abs_le htriangle]

/-- `‖ζ (3/2)‖ ≤ 4`. -/
private lemma zeta_three_halves_norm_le : ‖riemannZeta ((3 : ℂ) / 2)‖ ≤ 4 := by
  have h := norm_zeta_sub_leading_le (s := (3 : ℂ) / 2) (by norm_num) (by norm_num)
  have hlead : ‖(1 : ℂ) + 1 / ((3 : ℂ) / 2 - 1)‖ = 3 := by
    norm_num
  have hgap : ‖riemannZeta ((3 : ℂ) / 2) - (1 + 1 / ((3 : ℂ) / 2 - 1))‖ ≤ 1 := by
    refine h.trans ?_
    norm_num
  have hsplit : ‖riemannZeta ((3 : ℂ) / 2)‖ ≤
      ‖(1 : ℂ) + 1 / ((3 : ℂ) / 2 - 1)‖ +
        ‖riemannZeta ((3 : ℂ) / 2) - (1 + 1 / ((3 : ℂ) / 2 - 1))‖ := by
    have := norm_add_le ((1 : ℂ) + 1 / ((3 : ℂ) / 2 - 1))
      (riemannZeta ((3 : ℂ) / 2) - (1 + 1 / ((3 : ℂ) / 2 - 1)))
    simpa using this
  rw [hlead] at hsplit
  linarith

/-- An explicit positive lower bound for `ZetaZeros.m0 = ‖ζ 3 / ζ (3/2)‖`. -/
private lemma m0_ge : (1 : ℝ) / 8 ≤ LeanLab.PNTPort.ZetaZeros.m0 := by
  have h3 := zeta_three_norm_ge
  have h32 := zeta_three_halves_norm_le
  have hden : 0 < ‖riemannZeta ((3 : ℂ) / 2)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by norm_num))
  unfold LeanLab.PNTPort.ZetaZeros.m0
  rw [norm_div, le_div_iff₀ hden]
  nlinarith

end MassHelpers
section MassWindow

open LeanLab.PNTPort.ZetaZeros

/-- The window count of `ZetaZeros.zero_window_count` with the constant made explicit:
for `|t| ≥ 3` the zeros of `ζ` with `1/2 ≤ Re ρ` and `|Im ρ - t| ≤ 2/5` number at most
`100 log |t|`, with multiplicity. -/
private lemma window_count_explicit (t : ℝ) (ht : 3 ≤ |t|) :
    ∃ hfin : (ZW t).Finite,
      (∑ ρ ∈ hfin.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
        100 * Real.log |t| := by
  have hl22 : 0 < Real.log (29 / 22) := Real.log_pos (by norm_num)
  have hfinZ := finiteSetOfZeros_mono (by norm_num : (11 / 15 : ℝ) < 1) (fz_finite_zeros ht)
  have hfin : (ZW t).Finite := by
    apply (hfinZ.image (aff t)).subset
    intro ρ hρ
    exact ⟨affInv t ρ, affInv_mem ht hρ, aff_affInv t ρ⟩
  refine ⟨hfin, ?_⟩
  have hinj : Set.InjOn (affInv t) (hfin.toFinset : Set ℂ) := by
    intro a _ b _ hab
    have h2 := congr_arg (aff t) hab
    rwa [aff_affInv, aff_affInv] at h2
  have hsub : hfin.toFinset.image (affInv t) ⊆ hfinZ.toFinset := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨ρ, hρ, rfl⟩ := hz
    rw [Set.Finite.mem_toFinset] at hρ ⊢
    exact affInv_mem ht hρ
  have hsum : (∑ ρ ∈ hfin.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ)) =
      ∑ z ∈ hfin.toFinset.image (affInv t), (analyticOrderNatAt (fz t) z : ℝ) := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro ρ hρ
    rw [Set.Finite.mem_toFinset] at hρ
    have hm := (affInv_mem ht hρ).1
    rw [ord_fz ht (by linarith), aff_affInv]
  rw [hsum]
  have hcount := fz_count ht
  have hle : (∑ z ∈ hfin.toFinset.image (affInv t), (analyticOrderNatAt (fz t) z : ℝ)) ≤
      ∑ z ∈ hfinZ.toFinset, (analyticOrderNatAt (fz t) z : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
  refine hle.trans (hcount.trans ?_)
  have ht0 : 0 < |t| := by linarith
  have hm : (1 : ℝ) / 8 ≤ m0 := m0_ge
  have hmpos : 0 < m0 := lt_of_lt_of_le (by norm_num) hm
  have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
    have hlt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h := Real.log_le_log (Real.exp_pos 1) hlt.le
    rwa [Real.log_exp] at h
  have hlogt : (1 : ℝ) ≤ Real.log |t| := hlog3.trans (Real.log_le_log (by norm_num) ht)
  have hA : (8 : ℝ) ≤ 100 * Real.log (29 / 22) := by
    have hlow : (7 : ℝ) / 29 ≤ Real.log (29 / 22) := by
      have hinv : Real.log (29 / 22) = -Real.log (22 / 29) := by
        rw [← Real.log_inv]
        norm_num
      have hup : Real.log (22 / 29) ≤ 22 / 29 - 1 :=
        Real.log_le_sub_one_of_pos (by norm_num)
      rw [hinv]
      linarith
    linarith
  have hB : Real.log (Bz t) ≤ Real.log |t| + 7 := by
    have hBpos : 0 < Bz t := by
      unfold Bz
      exact div_pos (by positivity) hmpos
    have h1 : Bz t ≤ |t| * 328 := by
      unfold Bz
      rw [div_le_iff₀ hmpos]
      have h41 : (41 : ℝ) ≤ 328 * m0 := by nlinarith
      nlinarith [abs_nonneg t, le_abs_self t, neg_le_abs t]
    calc Real.log (Bz t) ≤ Real.log (|t| * 328) := Real.log_le_log hBpos h1
      _ = Real.log |t| + Real.log 328 := Real.log_mul ht0.ne' (by norm_num)
      _ ≤ Real.log |t| + 7 := by
          have h328 : Real.log 328 ≤ 7 := by
            have h1 : Real.log 328 ≤ Real.log ((2 : ℝ) ^ 10) :=
              Real.log_le_log (by norm_num) (by norm_num)
            rw [Real.log_pow] at h1
            push_cast at h1
            have := Real.log_two_lt_d9
            linarith
          linarith
  have hlast : Real.log |t| + 7 ≤ 100 * Real.log |t| * Real.log (29 / 22) := by
    have h8 : (8 : ℝ) * Real.log |t| ≤ (100 * Real.log (29 / 22)) * Real.log |t| :=
      mul_le_mul_of_nonneg_right hA (by linarith)
    have h7 : (7 : ℝ) * Real.log |t| ≤ (100 * Real.log (29 / 22)) * Real.log |t| := by
      have : (7 : ℝ) ≤ (100 * Real.log (29 / 22)) := by linarith
      exact mul_le_mul_of_nonneg_right this (by linarith)
    nlinarith
  rw [div_le_iff₀ hl22]
  linarith

end MassWindow
section MassWindowAll

open LeanLab.PNTPort.ZetaZeros

/-- The all-zero window count of `ZetaZeros.zero_count` with an explicit constant: for
`|t| ≥ 3` the zeros of `ζ` with `|Im ρ - t| ≤ 2/5`, both signs of the ordinate and both
sides of the critical line, number at most `200 log |t|`, with multiplicity. -/
private lemma window_all_count_explicit (t : ℝ) (ht : 3 ≤ |t|) :
    ∃ hfin : (ZA t).Finite,
      (∑ ρ ∈ hfin.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
        200 * Real.log |t| := by
  obtain ⟨hfW, hsW⟩ := window_count_explicit t ht
  have ht' : 3 ≤ |-t| := by rwa [abs_neg]
  obtain ⟨hfW', hsW'⟩ := window_count_explicit (-t) ht'
  rw [abs_neg] at hsW'
  have hfL : (ZL t).Finite := by
    apply (hfW'.image (fun z => 1 - z)).subset
    intro ρ hρ
    exact ⟨1 - ρ, ZL_map ht hρ, by ring⟩
  have hfA : (ZA t).Finite := by rw [ZA_eq]; exact hfW.union hfL
  refine ⟨hfA, ?_⟩
  have hsplit : hfA.toFinset ⊆ hfW.toFinset ∪ hfL.toFinset := by
    intro ρ hρ
    rw [Set.Finite.mem_toFinset, ZA_eq] at hρ
    rw [Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
    exact hρ
  have hL : (∑ ρ ∈ hfL.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
      100 * Real.log |t| := by
    have hinj : Set.InjOn (fun z : ℂ => 1 - z) (hfL.toFinset : Set ℂ) := by
      intro a _ b _ hab
      simpa using hab
    have hsub : hfL.toFinset.image (fun z : ℂ => 1 - z) ⊆ hfW'.toFinset := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨ρ, hρ, rfl⟩ := hz
      rw [Set.Finite.mem_toFinset] at hρ ⊢
      exact ZL_map ht hρ
    have heq : (∑ ρ ∈ hfL.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ)) =
        ∑ z ∈ hfL.toFinset.image (fun z : ℂ => 1 - z),
          (analyticOrderNatAt riemannZeta z : ℝ) := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro ρ hρ
      rw [Set.Finite.mem_toFinset] at hρ
      have h0 := ZL_re_pos ht hρ
      rw [ord_one_sub h0 (by linarith [hρ.2.1])]
    rw [heq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)).trans hsW'
  calc (∑ ρ ∈ hfA.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ))
      ≤ ∑ ρ ∈ hfW.toFinset ∪ hfL.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsplit (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ (∑ ρ ∈ hfW.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ)) +
        ∑ ρ ∈ hfL.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ) := by
        have hu := Finset.sum_union_inter (s₁ := hfW.toFinset) (s₂ := hfL.toFinset)
          (f := fun ρ => (analyticOrderNatAt riemannZeta ρ : ℝ))
        have hi : 0 ≤ ∑ ρ ∈ hfW.toFinset ∩ hfL.toFinset,
            (analyticOrderNatAt riemannZeta ρ : ℝ) :=
          Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
        linarith
    _ ≤ 100 * Real.log |t| + 100 * Real.log |t| := add_le_add hsW hL
    _ = 200 * Real.log |t| := by ring

end MassWindowAll
section MassShell

open LeanLab.PNTPort.ZetaZeros

/-- A single window of zeros contributes at most `200 log |t|` to the multiplicity sum. -/
private lemma window_sum_le (t : ℝ) (ht : 3 ≤ |t|) (s : Finset ℂ)
    (hs : ∀ z ∈ s, riemannZeta z = 0 ∧ |z.im - t| ≤ 2 / 5) :
    (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ)) ≤ 200 * Real.log |t| := by
  obtain ⟨hfin, hbound⟩ := window_all_count_explicit t ht
  have hsub : s ⊆ hfin.toFinset := by
    intro z hz
    rw [Set.Finite.mem_toFinset]
    exact ⟨(hs z hz).1, (hs z hz).2⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)).trans hbound

/-- A dyadic shell of zeros `X < |Im ρ| ≤ 2X` counts at most `1000 X log (2X + 2)`, with
multiplicity: the ordinate axis is covered by the `O(X)` windows of half width `2/5`
centred at `± (X + 2/5 + 4j/5)`. -/
private lemma shell_count (X : ℝ) (hX : 3 ≤ X) (s : Finset ℂ)
    (hs : ∀ z ∈ s, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧
      X ≤ |z.im| ∧ |z.im| ≤ 2 * X) :
    (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ)) ≤ 1000 * X * Real.log (2 * X + 2) := by
  classical
  have hX0 : 0 < X := by linarith
  set J : ℕ := Nat.floor (5 * X / 4) with hJdef
  set t : ℕ → ℝ := fun j => X + 2 / 5 + 4 / 5 * (j : ℝ) with htdef
  have htge : ∀ j ∈ Finset.range (J + 1), 3 ≤ |t j| := by
    intro j _
    have hpos : (0 : ℝ) ≤ 4 / 5 * (j : ℝ) := by
      have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      nlinarith
    rw [abs_of_nonneg (by rw [htdef]; simp only; linarith), htdef]
    simp only
    linarith
  have hlogbound : ∀ j ∈ Finset.range (J + 1), Real.log |t j| ≤ Real.log (2 * X + 2) := by
    intro j hj
    have hjle : (j : ℝ) ≤ 5 * X / 4 := by
      have h1 : j ≤ J := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [hJdef] at h1
      exact le_trans (Nat.cast_le.mpr h1) (Nat.floor_le (by positivity))
    have htpos : (0 : ℝ) < t j := by rw [htdef]; simp only; nlinarith
    have hle : |t j| ≤ 2 * X + 2 := by
      rw [abs_of_pos htpos, htdef]; simp only; nlinarith
    exact Real.log_le_log (abs_pos.mpr htpos.ne') hle
  -- every ordinate of the shell lies in a window of one of the two families
  have hwin : ∀ z ∈ s, (∑ j ∈ Finset.range (J + 1),
        if |z.im - t j| ≤ 2 / 5 then (1 : ℝ) else 0) +
      (∑ j ∈ Finset.range (J + 1),
        if |z.im + t j| ≤ 2 / 5 then (1 : ℝ) else 0) ≥ 1 := by
    intro z hz
    obtain ⟨-, -, -, hzX, hz2X⟩ := hs z hz
    set a : ℝ := (|z.im| - X) * 5 / 4 with hadef
    have ha0 : 0 ≤ a := by
      simp only [hadef]; nlinarith [abs_nonneg z.im]
    have hfa : ((Nat.floor a : ℕ) : ℝ) ≤ a := Nat.floor_le ha0
    have hfb : a < ((Nat.floor a : ℕ) : ℝ) + 1 := by
      simpa using Nat.lt_succ_floor a
    have hle : a ≤ 5 * X / 4 := by
      simp only [hadef]; nlinarith [abs_nonneg z.im]
    have hja : Nat.floor a ∈ Finset.range (J + 1) := by
      rw [Finset.mem_range, hJdef]
      exact Nat.lt_succ_of_le (Nat.floor_mono hle)
    have hlo : X + 4 / 5 * ((Nat.floor a : ℕ) : ℝ) ≤ |z.im| := by
      simp only [hadef] at hfa; nlinarith
    have hhi : |z.im| < X + 4 / 5 * ((Nat.floor a : ℕ) : ℝ) + 4 / 5 := by
      simp only [hadef] at hfb; nlinarith
    have hcase : |z.im - t (Nat.floor a)| ≤ 2 / 5 ∨ |z.im + t (Nat.floor a)| ≤ 2 / 5 := by
      rw [htdef]; simp only
      rcases abs_cases z.im with ⟨h, -⟩ | ⟨h, -⟩
      · left; rw [h] at hlo hhi; rw [abs_le]; constructor <;> linarith
      · right; rw [h] at hlo hhi; rw [abs_le]; constructor <;> linarith
    rcases hcase with hcase | hcase
    · have h1 : (1 : ℝ) ≤ ∑ j ∈ Finset.range (J + 1),
          if |z.im - t j| ≤ 2 / 5 then (1 : ℝ) else 0 := by
        have hs1 := Finset.single_le_sum (s := Finset.range (J + 1))
          (f := fun j => if |z.im - t j| ≤ 2 / 5 then (1 : ℝ) else 0)
          (fun i _ => by positivity) hja
        rw [if_pos hcase] at hs1
        simpa using hs1
      have h2 : 0 ≤ ∑ j ∈ Finset.range (J + 1),
          if |z.im + t j| ≤ 2 / 5 then (1 : ℝ) else 0 :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      linarith
    · have h1 : (1 : ℝ) ≤ ∑ j ∈ Finset.range (J + 1),
          if |z.im + t j| ≤ 2 / 5 then (1 : ℝ) else 0 := by
        have hs1 := Finset.single_le_sum (s := Finset.range (J + 1))
          (f := fun j => if |z.im + t j| ≤ 2 / 5 then (1 : ℝ) else 0)
          (fun i _ => by positivity) hja
        rw [if_pos hcase] at hs1
        simpa using hs1
      have h2 : 0 ≤ ∑ j ∈ Finset.range (J + 1),
          if |z.im - t j| ≤ 2 / 5 then (1 : ℝ) else 0 :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      linarith
  have hsplitA : (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) *
        (∑ j ∈ Finset.range (J + 1), if |z.im - t j| ≤ 2 / 5 then (1 : ℝ) else 0)) =
      ∑ j ∈ Finset.range (J + 1), ∑ z ∈ s.filter (fun z => |z.im - t j| ≤ 2 / 5),
        (analyticOrderNatAt riemannZeta z : ℝ) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hL : (∑ x ∈ s, (analyticOrderNatAt riemannZeta x : ℝ) *
          (if |x.im - t j| ≤ 2 / 5 then (1 : ℝ) else 0)) =
        ∑ x ∈ s, if |x.im - t j| ≤ 2 / 5 then
          (analyticOrderNatAt riemannZeta x : ℝ) else 0 := by
      refine Finset.sum_congr rfl (fun z _ => ?_)
      by_cases h : |z.im - t j| ≤ 2 / 5 <;> simp [h]
    rw [hL, ← Finset.sum_filter]
  have hsplitB : (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) *
        (∑ j ∈ Finset.range (J + 1), if |z.im + t j| ≤ 2 / 5 then (1 : ℝ) else 0)) =
      ∑ j ∈ Finset.range (J + 1), ∑ z ∈ s.filter (fun z => |z.im + t j| ≤ 2 / 5),
        (analyticOrderNatAt riemannZeta z : ℝ) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hL : (∑ x ∈ s, (analyticOrderNatAt riemannZeta x : ℝ) *
          (if |x.im + t j| ≤ 2 / 5 then (1 : ℝ) else 0)) =
        ∑ x ∈ s, if |x.im + t j| ≤ 2 / 5 then
          (analyticOrderNatAt riemannZeta x : ℝ) else 0 := by
      refine Finset.sum_congr rfl (fun z _ => ?_)
      by_cases h : |z.im + t j| ≤ 2 / 5 <;> simp [h]
    rw [hL, ← Finset.sum_filter]
  have hb1 : (∑ j ∈ Finset.range (J + 1), ∑ z ∈ s.filter (fun z => |z.im - t j| ≤ 2 / 5),
      (analyticOrderNatAt riemannZeta z : ℝ)) ≤
      ((J + 1 : ℕ) : ℝ) * (200 * Real.log (2 * X + 2)) := by
    have hb : ∀ j ∈ Finset.range (J + 1),
        (∑ z ∈ s.filter (fun z => |z.im - t j| ≤ 2 / 5),
          (analyticOrderNatAt riemannZeta z : ℝ)) ≤ 200 * Real.log (2 * X + 2) := by
      intro j hj
      have h := window_sum_le (t j) (htge j hj) (s.filter (fun z => |z.im - t j| ≤ 2 / 5))
        (fun z hz => by
          rw [Finset.mem_filter] at hz
          exact ⟨(hs z hz.1).1, hz.2⟩)
      exact h.trans (mul_le_mul_of_nonneg_left (hlogbound j hj) (by norm_num))
    calc (∑ j ∈ Finset.range (J + 1), ∑ z ∈ s.filter (fun z => |z.im - t j| ≤ 2 / 5),
          (analyticOrderNatAt riemannZeta z : ℝ))
        ≤ ∑ j ∈ Finset.range (J + 1), 200 * Real.log (2 * X + 2) :=
          Finset.sum_le_sum hb
      _ = ((J + 1 : ℕ) : ℝ) * (200 * Real.log (2 * X + 2)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hb2 : (∑ j ∈ Finset.range (J + 1), ∑ z ∈ s.filter (fun z => |z.im + t j| ≤ 2 / 5),
      (analyticOrderNatAt riemannZeta z : ℝ)) ≤
      ((J + 1 : ℕ) : ℝ) * (200 * Real.log (2 * X + 2)) := by
    have hb : ∀ j ∈ Finset.range (J + 1),
        (∑ z ∈ s.filter (fun z => |z.im + t j| ≤ 2 / 5),
          (analyticOrderNatAt riemannZeta z : ℝ)) ≤ 200 * Real.log (2 * X + 2) := by
      intro j hj
      have h := window_sum_le (-(t j)) (by rw [abs_neg]; exact htge j hj)
        (s.filter (fun z => |z.im + t j| ≤ 2 / 5))
        (fun z hz => by
          rw [Finset.mem_filter] at hz
          exact ⟨(hs z hz.1).1, by rw [sub_neg_eq_add]; exact hz.2⟩)
      refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      rw [abs_neg]
      exact hlogbound j hj
    calc (∑ j ∈ Finset.range (J + 1), ∑ z ∈ s.filter (fun z => |z.im + t j| ≤ 2 / 5),
          (analyticOrderNatAt riemannZeta z : ℝ))
        ≤ ∑ j ∈ Finset.range (J + 1), 200 * Real.log (2 * X + 2) :=
          Finset.sum_le_sum hb
      _ = ((J + 1 : ℕ) : ℝ) * (200 * Real.log (2 * X + 2)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hstep1 : (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ)) ≤
      ∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) *
        ((∑ j ∈ Finset.range (J + 1), if |z.im - t j| ≤ 2 / 5 then (1 : ℝ) else 0) +
         (∑ j ∈ Finset.range (J + 1), if |z.im + t j| ≤ 2 / 5 then (1 : ℝ) else 0)) := by
    refine Finset.sum_le_sum (fun z hz => ?_)
    have hw := hwin z hz
    have hnn : (0 : ℝ) ≤ (analyticOrderNatAt riemannZeta z : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hmid : (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) *
        ((∑ j ∈ Finset.range (J + 1), if |z.im - t j| ≤ 2 / 5 then (1 : ℝ) else 0) +
         (∑ j ∈ Finset.range (J + 1), if |z.im + t j| ≤ 2 / 5 then (1 : ℝ) else 0))) =
      (∑ j ∈ Finset.range (J + 1), ∑ z ∈ s.filter (fun z => |z.im - t j| ≤ 2 / 5),
          (analyticOrderNatAt riemannZeta z : ℝ)) +
      (∑ j ∈ Finset.range (J + 1), ∑ z ∈ s.filter (fun z => |z.im + t j| ≤ 2 / 5),
          (analyticOrderNatAt riemannZeta z : ℝ)) := by
    have hmul : ∀ z : ℂ, (analyticOrderNatAt riemannZeta z : ℝ) *
        ((∑ j ∈ Finset.range (J + 1), if |z.im - t j| ≤ 2 / 5 then (1 : ℝ) else 0) +
         (∑ j ∈ Finset.range (J + 1), if |z.im + t j| ≤ 2 / 5 then (1 : ℝ) else 0)) =
        (analyticOrderNatAt riemannZeta z : ℝ) *
          (∑ j ∈ Finset.range (J + 1), if |z.im - t j| ≤ 2 / 5 then (1 : ℝ) else 0) +
        (analyticOrderNatAt riemannZeta z : ℝ) *
          (∑ j ∈ Finset.range (J + 1), if |z.im + t j| ≤ 2 / 5 then (1 : ℝ) else 0) :=
      fun z => mul_add _ _ _
    simp only [hmul, Finset.sum_add_distrib, hsplitA, hsplitB]
  have hJle : ((J + 1 : ℕ) : ℝ) ≤ 5 * X / 2 := by
    have h1 : ((J : ℕ) : ℝ) ≤ 5 * X / 4 := by
      rw [hJdef]
      exact Nat.floor_le (by positivity)
    push_cast
    linarith
  have hlogpos : 0 ≤ Real.log (2 * X + 2) :=
    (Real.log_pos (by linarith : (1 : ℝ) < 2 * X + 2)).le
  have htotal : (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ)) ≤
      ((J + 1 : ℕ) : ℝ) * (200 * Real.log (2 * X + 2)) * 2 := by
    rw [hmid] at hstep1
    linarith [hstep1, hb1, hb2]
  have hfin : ((J + 1 : ℕ) : ℝ) * (200 * Real.log (2 * X + 2)) * 2 ≤
      1000 * X * Real.log (2 * X + 2) := by
    have h1 : ((J + 1 : ℕ) : ℝ) * (200 * Real.log (2 * X + 2)) ≤
        (5 * X / 2) * (200 * Real.log (2 * X + 2)) :=
      mul_le_mul_of_nonneg_right hJle (mul_nonneg (by norm_num) hlogpos)
    nlinarith [h1]
  linarith [htotal, hfin]

end MassShell
section MassMain

/-- `1 ≤ 2^j` for real powers. -/
private lemma one_le_two_pow (j : ℕ) : (1 : ℝ) ≤ 2 ^ j := by
  induction j with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; nlinarith

/-- `∑_{k<N} 2^{-k} ≤ 2`. -/
private lemma geom_half_sum_le (N : ℕ) :
    (∑ k ∈ Finset.range N, ((1 : ℝ) / 2) ^ k) ≤ 2 := by
  have h : (∑ k ∈ Finset.range N, ((1 : ℝ) / 2) ^ k) = 2 - 2 * ((1 : ℝ) / 2) ^ N := by
    induction N with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
  rw [h]
  have hnn : 0 ≤ 2 * ((1 : ℝ) / 2) ^ N := by positivity
  linarith

/-- `∑_{k<N} (k+1) 2^{-k} ≤ 4`. -/
private lemma geom_half_mul_sum_le (N : ℕ) :
    (∑ k ∈ Finset.range N, ((k : ℝ) + 1) * ((1 : ℝ) / 2) ^ k) ≤ 4 := by
  have h : (∑ k ∈ Finset.range N, ((k : ℝ) + 1) * ((1 : ℝ) / 2) ^ k) =
      4 - (2 * (N : ℝ) + 4) * ((1 : ℝ) / 2) ^ N := by
    induction N with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        push_cast
        ring
  rw [h]
  have hnn : 0 ≤ (2 * (N : ℝ) + 4) * ((1 : ℝ) / 2) ^ N := by positivity
  linarith

/-- `log (2.44 * 10^12) ≤ 29`. -/
private lemma log_mass_cutoff_le : Real.log (2.44 * 10 ^ 12) ≤ 29 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 : (2.44 * 10 ^ 12 : ℝ) ≤ (2.718 : ℝ) ^ 29 := by norm_num
  have h2 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : (2.718 : ℝ) ^ 29 ≤ Real.exp 1 ^ 29 := pow_le_pow_left₀ (by norm_num) h2 29
  have h4 : Real.exp 1 ^ 29 = Real.exp 29 := by
    rw [← Real.exp_nat_mul]
    norm_num
  linarith

/-- Ramare 2013 page 118 Lemma 4.2: the high zero tail of the reciprocal mass, from the
explicit zero count. The shells `2^j T < |Im ρ| ≤ 2^{j+1} T` are counted by `shell_count`
and their contributions are summed against `∑ 2^{-j} ≤ 2` and `∑ (j+1) 2^{-j} ≤ 4`. -/
private lemma high_mass_of_zero_count (s : Finset ℂ)
    (hs : ∀ z ∈ s, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧
      2.44 * 10 ^ 12 < |z.im|) :
    (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) / ‖z * (z - 1)‖) ≤ 0.0008 := by
  classical
  set T : ℝ := 2.44 * 10 ^ 12 with hTdef
  have hT3 : (3 : ℝ) ≤ T := by rw [hTdef]; norm_num
  have hT0 : 0 < T := by linarith
  have hT4 : (100000000 : ℝ) ≤ T := by rw [hTdef]; norm_num
  have hTlog : Real.log T ≤ 29 := by rw [hTdef]; exact log_mass_cutoff_le
  set k : ℂ → ℕ := fun z => Nat.floor (Real.log (|z.im| / T) / Real.log 2) with hkdef
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogT0 : 0 ≤ Real.log T := by
    have : (1 : ℝ) < T := by linarith
    exact (Real.log_pos this).le
  -- the shell of `z` sits between `2^k T` and `2^{k+1} T`
  have hshell : ∀ z ∈ s, 2 ^ (k z) * T ≤ |z.im| ∧ |z.im| ≤ 2 ^ (k z + 1) * T := by
    intro z hz
    obtain ⟨-, -, -, hzT⟩ := hs z hz
    have hzT' : T < |z.im| := by rw [hTdef]; exact hzT
    have hzpos : 0 < |z.im| := by linarith
    have hratio : 1 < |z.im| / T := by
      rw [lt_div_iff₀ hT0]; linarith
    have ha0 : 0 ≤ Real.log (|z.im| / T) / Real.log 2 :=
      div_nonneg (Real.log_pos hratio).le hlog2pos.le
    have hlo : ((k z : ℕ) : ℝ) ≤ Real.log (|z.im| / T) / Real.log 2 := by
      rw [hkdef]; exact Nat.floor_le ha0
    have hhi : Real.log (|z.im| / T) / Real.log 2 < ((k z : ℕ) : ℝ) + 1 := by
      rw [hkdef]
      simpa using Nat.lt_succ_floor (Real.log (|z.im| / T) / Real.log 2)
    constructor
    · have h1 : ((k z : ℕ) : ℝ) * Real.log 2 ≤ Real.log (|z.im| / T) := by
        rw [le_div_iff₀ hlog2pos] at hlo
        linarith
      have h2 : Real.log ((2 : ℝ) ^ (k z)) ≤ Real.log (|z.im| / T) := by
        rw [Real.log_pow]
        exact h1
      have h3 : (2 : ℝ) ^ (k z) ≤ |z.im| / T :=
        (Real.log_le_log_iff (by positivity) (by positivity)).mp h2
      rw [le_div_iff₀ hT0] at h3
      linarith
    · have h1 : Real.log (|z.im| / T) < ((k z : ℕ) : ℝ) * Real.log 2 + Real.log 2 := by
        rw [div_lt_iff₀ hlog2pos] at hhi
        linarith
      have h2 : Real.log (|z.im| / T) < Real.log ((2 : ℝ) ^ (k z + 1)) := by
        rw [Real.log_pow]
        push_cast
        linarith
      have h3 : |z.im| / T < (2 : ℝ) ^ (k z + 1) :=
        (Real.log_lt_log_iff (by positivity) (by positivity)).mp h2
      rw [div_lt_iff₀ hT0] at h3
      linarith
  -- step one: the denominator is at least the square of the shell radius
  have hstep : (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) / ‖z * (z - 1)‖) ≤
      ∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) / (2 ^ (k z) * T) ^ 2 := by
    refine Finset.sum_le_sum (fun z hz => ?_)
    have hd := LeanLab.ChirreHagen2025.Decomp536a.denominator_im_sq z
    have hsh := (hshell z hz).1
    have hXpos : (0 : ℝ) < 2 ^ (k z) * T := by positivity
    have hpos : 0 < (2 ^ (k z) * T) ^ 2 := pow_pos hXpos 2
    have hle : (2 ^ (k z) * T) ^ 2 ≤ ‖z * (z - 1)‖ := by
      have hsq : (2 ^ (k z) * T) ^ 2 ≤ |z.im| ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsh 2
      have him : z.im ^ 2 = |z.im| ^ 2 := by rw [sq_abs]
      linarith
    have hinv : 1 / ‖z * (z - 1)‖ ≤ 1 / ((2 ^ (k z) * T) ^ 2) :=
      one_div_le_one_div_of_le hpos hle
    calc (analyticOrderNatAt riemannZeta z : ℝ) / ‖z * (z - 1)‖
        = (analyticOrderNatAt riemannZeta z : ℝ) * (1 / ‖z * (z - 1)‖) := by ring
      _ ≤ (analyticOrderNatAt riemannZeta z : ℝ) * (1 / ((2 ^ (k z) * T) ^ 2)) :=
          mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _)
      _ = (analyticOrderNatAt riemannZeta z : ℝ) / (2 ^ (k z) * T) ^ 2 := by ring
  -- step two: group by shell
  set N : ℕ := (s.image k).sup id with hNdef
  have hNle : ∀ z ∈ s, k z ≤ N := by
    intro z hz
    rw [hNdef]
    exact Finset.le_sup (f := id) (Finset.mem_image_of_mem k hz)
  have hgroup : (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) / (2 ^ (k z) * T) ^ 2) =
      ∑ j ∈ Finset.range (N + 1), ∑ z ∈ s.filter (fun z => k z = j),
        (analyticOrderNatAt riemannZeta z : ℝ) / (2 ^ j * T) ^ 2 := by
    have step1 : (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) / (2 ^ (k z) * T) ^ 2) =
        ∑ z ∈ s, ∑ j ∈ Finset.range (N + 1),
          if k z = j then (analyticOrderNatAt riemannZeta z : ℝ) / (2 ^ j * T) ^ 2 else 0 := by
      refine Finset.sum_congr rfl (fun z hz => ?_)
      rw [Finset.sum_eq_single (k z)]
      · simp
      · intro j _ hjne
        exact if_neg (Ne.symm hjne)
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hNle z hz))) hnot
    rw [step1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    exact (Finset.sum_filter (s := s) (p := fun z => k z = j)
      (f := fun z => (analyticOrderNatAt riemannZeta z : ℝ) / (2 ^ j * T) ^ 2)).symm
  -- each shell contributes at most `1000 log (2 * 2^j T + 2) / (2^j T)`
  have hshellterm : ∀ j ∈ Finset.range (N + 1),
      (∑ z ∈ s.filter (fun z => k z = j),
        (analyticOrderNatAt riemannZeta z : ℝ) / (2 ^ j * T) ^ 2) ≤
      1000 * Real.log (2 * (2 ^ j * T) + 2) / (2 ^ j * T) := by
    intro j hj
    by_cases hmem : j ∈ s.image k
    · rw [Finset.mem_image] at hmem
      obtain ⟨z0, hz0, hz0j⟩ := hmem
      subst hz0j
      have hX3 : (3 : ℝ) ≤ 2 ^ (k z0) * T := by
        have h1 := one_le_two_pow (k z0)
        nlinarith
      have hb := shell_count (2 ^ (k z0) * T) hX3 (s.filter (fun z => k z = k z0))
        (fun z hz => by
          rw [Finset.mem_filter] at hz
          obtain ⟨hz1, hzk⟩ := hz
          obtain ⟨hlo, hhi⟩ := hshell z hz1
          have hhi' : |z.im| ≤ 2 * (2 ^ k z * T) := by
            rw [pow_succ] at hhi
            push_cast at hhi
            linarith
          exact ⟨(hs z hz1).1, (hs z hz1).2.1, (hs z hz1).2.2.1,
            by rw [← hzk]; exact hlo, by rw [← hzk]; exact hhi'⟩)
      have hfactor : (∑ z ∈ s.filter (fun z => k z = k z0),
          (analyticOrderNatAt riemannZeta z : ℝ) / (2 ^ (k z0) * T) ^ 2) =
          (∑ z ∈ s.filter (fun z => k z = k z0),
            (analyticOrderNatAt riemannZeta z : ℝ)) / (2 ^ (k z0) * T) ^ 2 := by
        rw [Finset.sum_div]
      rw [hfactor]
      calc (∑ z ∈ s.filter (fun z => k z = k z0),
            (analyticOrderNatAt riemannZeta z : ℝ)) / (2 ^ (k z0) * T) ^ 2
          ≤ (1000 * (2 ^ (k z0) * T) * Real.log (2 * (2 ^ (k z0) * T) + 2)) /
              (2 ^ (k z0) * T) ^ 2 :=
            div_le_div_of_nonneg_right hb (by positivity)
        _ = 1000 * Real.log (2 * (2 ^ (k z0) * T) + 2) / (2 ^ (k z0) * T) := by
            have hX : (2 : ℝ) ^ (k z0) * T ≠ 0 := by positivity
            field_simp
    · have hempty : s.filter (fun z => k z = j) = ∅ :=
        Finset.filter_eq_empty_iff.mpr
          (fun z hz hkz => hmem (hkz ▸ Finset.mem_image_of_mem k hz))
      have hXpos : 0 < 2 ^ j * T := by positivity
      have hX1 : (1 : ℝ) ≤ 2 ^ j * T := by
        have h1 := one_le_two_pow j
        nlinarith
      have hlog : (0 : ℝ) ≤ Real.log (2 * (2 ^ j * T) + 2) := by
        apply Real.log_nonneg
        nlinarith
      rw [hempty, Finset.sum_empty]
      exact div_nonneg (by nlinarith) hXpos.le
  -- sum the shell bounds against the geometric series
  have hterm2 : ∀ j ∈ Finset.range (N + 1),
      1000 * Real.log (2 * (2 ^ j * T) + 2) / (2 ^ j * T) ≤
      (1000 / T) * ((Real.log T + (j : ℝ) * Real.log 2 + Real.log 3) * ((1 : ℝ) / 2) ^ j) := by
    intro j hj
    have hXpos : 0 < 2 ^ j * T := by positivity
    have h2le : (2 : ℝ) ≤ 2 ^ j * T := by
      have h1 := one_le_two_pow j
      nlinarith
    have hlog : Real.log (2 * (2 ^ j * T) + 2) ≤
        Real.log T + (j : ℝ) * Real.log 2 + Real.log 3 := by
      have hle : 2 * (2 ^ j * T) + 2 ≤ 3 * (2 ^ j * T) := by nlinarith
      have h1 : Real.log (2 * (2 ^ j * T) + 2) ≤ Real.log (3 * (2 ^ j * T)) :=
        Real.log_le_log (by positivity) hle
      have h2 : Real.log (3 * (2 ^ j * T)) = Real.log T + (j : ℝ) * Real.log 2 +
          Real.log 3 := by
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        ring
      linarith
    have key : (1000 / T) * ((Real.log T + (j : ℝ) * Real.log 2 + Real.log 3) *
        ((1 : ℝ) / 2) ^ j) =
        1000 * (Real.log T + (j : ℝ) * Real.log 2 + Real.log 3) / (2 ^ j * T) := by
      have h1 : ((1 : ℝ) / 2) ^ j = 1 / (2 : ℝ) ^ j := by
        rw [div_pow]
        simp
      rw [h1]
      have h2j : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp
    rw [key]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hsub : s.image k ⊆ Finset.range (N + 1) := by
    intro j hj
    rw [Finset.mem_range]
    rw [Finset.mem_image] at hj
    obtain ⟨z, hz, rfl⟩ := hj
    exact Nat.lt_succ_of_le (hNle z hz)
  have hgeom_sum : (∑ j ∈ Finset.range (N + 1),
      (Real.log T + (j : ℝ) * Real.log 2 + Real.log 3) * ((1 : ℝ) / 2) ^ j) ≤
      2 * Real.log T + 4 * Real.log 2 + 2 * Real.log 3 := by
    have hexp : (∑ j ∈ Finset.range (N + 1),
        (Real.log T + (j : ℝ) * Real.log 2 + Real.log 3) * ((1 : ℝ) / 2) ^ j) =
        Real.log T * (∑ j ∈ Finset.range (N + 1), ((1 : ℝ) / 2) ^ j) +
        Real.log 2 * (∑ j ∈ Finset.range (N + 1), (j : ℝ) * ((1 : ℝ) / 2) ^ j) +
        Real.log 3 * (∑ j ∈ Finset.range (N + 1), ((1 : ℝ) / 2) ^ j) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    rw [hexp]
    have h1 := geom_half_sum_le (N + 1)
    have h2 := geom_half_mul_sum_le (N + 1)
    have h3 : (∑ j ∈ Finset.range (N + 1), (j : ℝ) * ((1 : ℝ) / 2) ^ j) ≤ 4 := by
      refine (Finset.sum_le_sum (fun j _ => ?_)).trans h2
      have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ j := by positivity
      nlinarith
    have h20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h30 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hA1 : Real.log T * (∑ j ∈ Finset.range (N + 1), ((1 : ℝ) / 2) ^ j) ≤
        Real.log T * 2 := mul_le_mul_of_nonneg_left h1 hlogT0
    have hA2 : Real.log 2 * (∑ j ∈ Finset.range (N + 1), (j : ℝ) * ((1 : ℝ) / 2) ^ j) ≤
        Real.log 2 * 4 := mul_le_mul_of_nonneg_left h3 h20
    have hA3 : Real.log 3 * (∑ j ∈ Finset.range (N + 1), ((1 : ℝ) / 2) ^ j) ≤
        Real.log 3 * 2 := mul_le_mul_of_nonneg_left h1 h30
    linarith
  have hlog2le : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hlog3le : Real.log 3 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h]
    nlinarith [Real.exp_one_gt_d9]
  have hfinal : (1000 / T) * (2 * Real.log T + 4 * Real.log 2 + 2 * Real.log 3) ≤ 0.0008 := by
    have hsum : 2 * Real.log T + 4 * Real.log 2 + 2 * Real.log 3 ≤ 66 := by linarith
    have hkey : (1000 / T) * (2 * Real.log T + 4 * Real.log 2 + 2 * Real.log 3) ≤
        (1000 / T) * 66 := mul_le_mul_of_nonneg_left hsum (by positivity)
    refine hkey.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hT0]
    nlinarith [hT4]
  have hchain : (∑ j ∈ Finset.range (N + 1), ∑ z ∈ s.filter (fun z => k z = j),
        (analyticOrderNatAt riemannZeta z : ℝ) / (2 ^ j * T) ^ 2) ≤
      (1000 / T) * (2 * Real.log T + 4 * Real.log 2 + 2 * Real.log 3) := by
    have hA : (∑ j ∈ Finset.range (N + 1), ∑ z ∈ s.filter (fun z => k z = j),
        (analyticOrderNatAt riemannZeta z : ℝ) / (2 ^ j * T) ^ 2) ≤
        ∑ j ∈ Finset.range (N + 1), 1000 * Real.log (2 * (2 ^ j * T) + 2) / (2 ^ j * T) :=
      Finset.sum_le_sum hshellterm
    have hB : (∑ j ∈ Finset.range (N + 1), 1000 * Real.log (2 * (2 ^ j * T) + 2) / (2 ^ j * T)) ≤
        ∑ j ∈ Finset.range (N + 1), (1000 / T) *
          ((Real.log T + (j : ℝ) * Real.log 2 + Real.log 3) * ((1 : ℝ) / 2) ^ j) :=
      Finset.sum_le_sum hterm2
    have hD : (∑ j ∈ Finset.range (N + 1), (1000 / T) *
          ((Real.log T + (j : ℝ) * Real.log 2 + Real.log 3) * ((1 : ℝ) / 2) ^ j)) =
        (1000 / T) * (∑ j ∈ Finset.range (N + 1),
          (Real.log T + (j : ℝ) * Real.log 2 + Real.log 3) * ((1 : ℝ) / 2) ^ j) := by
      rw [Finset.mul_sum]
    have hE : (1000 / T) * (∑ j ∈ Finset.range (N + 1),
          (Real.log T + (j : ℝ) * Real.log 2 + Real.log 3) * ((1 : ℝ) / 2) ^ j) ≤
        (1000 / T) * (2 * Real.log T + 4 * Real.log 2 + 2 * Real.log 3) :=
      mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
    linarith [hA, hB, hD, hE]
  linarith [hstep, hgroup, hchain, hfinal]

end MassMain

/-- LEAF: Ramare 2013 page 118 Lemma 4.2, the tail of the reciprocal mass above the
verified height. Since |rho (rho - 1)| is at least the square of the ordinate, and the
zero counting function gives a sum of 1/gamma^2 over ordinates above T of order
log T / T, every finite set of nontrivial zeros above height 2.44 * 10 ^ 12 has weighted
reciprocal mass at most 0.0008. Class HARD. -/
theorem high_reciprocal_mass (s : Finset ℂ)
    (hs : ∀ z ∈ s, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ 2.44 * 10 ^ 12 < |z.im|) :
    (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) / ‖z * (z - 1)‖) ≤ 0.0008 :=
  high_mass_of_zero_count s hs

/-- Exact parent statement `Decomp536a.verified_reciprocal_mass`.
CONDITIONAL ON the two LEAFs above. -/
theorem verified_reciprocal_mass_of_leaves (s : Finset ℂ)
    (hs : ∀ z ∈ s, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1) :
    (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) / ‖z * (z - 1)‖) ≤ 0.047 := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun z : ℂ => |z.im| ≤ 2.44 * 10 ^ 12)]
  have h1 := low_reciprocal_mass (s.filter (fun z : ℂ => |z.im| ≤ 2.44 * 10 ^ 12))
    (fun z hz => by
      rw [Finset.mem_filter] at hz
      exact ⟨(hs z hz.1).1, (hs z hz.1).2.1, (hs z hz.1).2.2, hz.2⟩)
  have h2 := high_reciprocal_mass (s.filter (fun z : ℂ => ¬ |z.im| ≤ 2.44 * 10 ^ 12))
    (fun z hz => by
      rw [Finset.mem_filter] at hz
      exact ⟨(hs z hz.1).1, (hs z hz.1).2.1, (hs z hz.1).2.2, lt_of_not_ge hz.2⟩)
  linarith

end LeanLab.ChirreHagen2025.Decomp536aSplitMass

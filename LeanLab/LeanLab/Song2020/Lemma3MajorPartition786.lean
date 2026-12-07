/-
AI wrote the Lean code. CODEX task786.
Source: https://arxiv.org/pdf/2012.06322v1, page 3, Lemma 3.
Binary Goldbach is open.
-/
import LeanLab.Song2020.State1562
import LeanLab.Zhan1991.SPLIT_majorAssembly_1122d
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

namespace LeanLab.Song2020.Lemma3MajorPartition786

open LeanLab.Song2020.State1562 LeanLab.Zhan1991 MeasureTheory
open scoped ArithmeticFunction.Moebius

noncomputable section

/-- Song page 3, Lemma 3 and Zhan page 270. Distinct centers with denominators
at most X are separated by at least the reciprocal of the square of X. -/
theorem rational_center_separation786 (X : ℝ) {q r : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hqX : (q : ℝ) ≤ X) (hrX : (r : ℝ) ≤ X) (a b : ℤ)
    (h : (a : ℝ) / q ≠ (b : ℝ) / r) :
    1 / X ^ 2 ≤ |(a : ℝ) / q - (b : ℝ) / r| := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hX : 0 < X := hq0.trans_le hqX
  have heq : (a : ℝ) / q - (b : ℝ) / r =
      ((a * (r : ℤ) - b * (q : ℤ) : ℤ) : ℝ) / ((q : ℝ) * r) := by
    push_cast
    field_simp
  have hn : a * (r : ℤ) - b * (q : ℤ) ≠ 0 := by
    intro hn
    exact h (sub_eq_zero.mp (by simpa only [hn, Int.cast_zero, zero_div] using heq))
  have hn₁ : (1 : ℝ) ≤ |((a * (r : ℤ) - b * (q : ℤ) : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hn
  have hqr : (q : ℝ) * r ≤ X ^ 2 := by
    simpa only [pow_two] using mul_le_mul hqX hrX hr0.le hX.le
  rw [heq, abs_div, abs_of_pos (mul_pos hq0 hr0)]
  exact (one_div_le_one_div_of_le (mul_pos hq0 hr0) hqr).trans
    (div_le_div_of_nonneg_right hn₁ (mul_pos hq0 hr0).le)

/-- The reduced residue indices for one period of the rational arcs on Zhan page 270. -/
def rationalArcIndices786 (X : ℝ) : Finset ((_q : ℕ) × ℕ) :=
  (Finset.Icc 1 ⌊X⌋₊).sigma (fun q => (Finset.range q).filter (fun a => Nat.Coprime a q))

/-- Song page 3, Lemma 3 and Zhan page 270. The shifted fundamental interval
contains one full arc per reduced residue and no split arc at its ends. -/
theorem rational_arcs_partition786 (n : ℕ) (U d w : ℝ)
    (hw : w = Real.log (n : ℝ) ^ (4 : ℝ) / U) (_hw0 : 0 ≤ w)
    (hX : 1 ≤ Real.log (n : ℝ) ^ d) (hsep : 2 * w < 1 / (Real.log (n : ℝ) ^ d) ^ 2) :
    majorArcs110 n U d ∩ Set.Ico (-w) (1 - w) =
      ⋃ i ∈ rationalArcIndices786 (Real.log (n : ℝ) ^ d),
        Set.Icc ((i.2 : ℝ) / i.1 - w) ((i.2 : ℝ) / i.1 + w) := by
  set X := Real.log (n : ℝ) ^ d with hXdef
  have hsmall : 2 * w < 1 / X :=
    hsep.trans_le (one_div_le_one_div_of_le (by linarith) (by nlinarith))
  have hsmallq (q : ℕ) (hq : 1 ≤ q) (hqX : (q : ℝ) ≤ X) : 2 * w < 1 / (q : ℝ) :=
    hsmall.trans_le (one_div_le_one_div_of_le (by exact_mod_cast hq) hqX)
  ext α
  simp only [majorArcs110, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico,
    Set.mem_iUnion, Set.mem_Icc, exists_prop, rationalArcIndices786, Finset.mem_sigma,
    Finset.mem_Icc, Finset.mem_filter, Finset.mem_range, ← hw, ← hXdef]
  constructor
  · rintro ⟨⟨q, hq, hqX, a, ha, hα⟩, hα₁, hα₂⟩
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    obtain ⟨hαL, hαR⟩ := abs_le.mp hα
    have ha0 : 0 ≤ a := by
      by_contra! han
      have ha1 : (a : ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
      have hr := div_le_div_of_nonneg_right ha1 hq0.le
      rw [neg_div] at hr
      linarith [hsmallq q hq hqX]
    have haq : a < (q : ℤ) := by
      have hquot : (a : ℝ) / q < 1 := by linarith
      exact_mod_cast (div_lt_one hq0).mp hquot
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le ha0
    rw [Int.gcd_natCast_natCast] at ha
    push_cast at hαL hαR
    exact ⟨⟨q, a⟩, ⟨⟨hq, Nat.le_floor hqX⟩, by exact_mod_cast haq, ha⟩, by dsimp; linarith,
      by dsimp; linarith⟩
  · rintro ⟨⟨q, a⟩, ⟨⟨hq, hqX⟩, haq, ha⟩, hαL, hαR⟩
    dsimp at *
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    have hqXX : (q : ℝ) ≤ X := (Nat.le_floor_iff (by linarith)).mp hqX
    have ha1 : (a : ℝ) + 1 ≤ q := by exact_mod_cast (show a + 1 ≤ q by omega)
    have haway : (a : ℝ) / q + 1 / q ≤ 1 := by
      rw [← add_div, div_le_one hq0]
      exact ha1
    refine ⟨⟨q, hq, hqXX, (a : ℤ), by simpa only [Int.gcd_natCast_natCast] using ha, ?_⟩,
      by linarith [show 0 ≤ (a : ℝ) / q by positivity], ?_⟩
    · rw [Int.cast_natCast, abs_le]
      constructor <;> linarith
    · linarith [hsmallq q hq hqXX]

/-- Song page 3, Lemma 3 and Zhan page 270. The full rational arcs in a shifted
fundamental interval are disjoint. -/
theorem rational_arcs_disjoint786 (X w : ℝ) (hX : 1 ≤ X) (hsep : 2 * w < 1 / X ^ 2) :
    Set.PairwiseDisjoint (↑(rationalArcIndices786 X) : Set ((_q : ℕ) × ℕ)) fun i =>
      Set.Icc ((i.2 : ℝ) / i.1 - w) ((i.2 : ℝ) / i.1 + w) := by
  rintro ⟨q,a⟩ hqa ⟨r,b⟩ hrb hab
  simp only [Finset.mem_coe, rationalArcIndices786, Finset.mem_sigma, Finset.mem_Icc,
    Finset.mem_filter, Finset.mem_range] at hqa hrb
  have hne : ((a : ℤ) : ℝ) / q ≠ ((b : ℤ) : ℝ) / r := by
    simp only [Int.cast_natCast]
    intro he
    obtain ⟨rfl, rfl⟩ := reduced_frac_eq q r a b hqa.1.1 hrb.1.1 hqa.2.2 hrb.2.2 he
    exact hab rfl
  have hsep' : 2 * w < |(a : ℝ) / q - (b : ℝ) / r| := by
    have hqX : (q : ℝ) ≤ X := (Nat.le_floor_iff (by linarith)).mp hqa.1.2
    have hrX : (r : ℝ) ≤ X := (Nat.le_floor_iff (by linarith)).mp hrb.1.2
    simpa only [Int.cast_natCast] using
      hsep.trans_le (rational_center_separation786 X hqa.1.1 hrb.1.1 hqX hrX a b hne)
  refine Set.disjoint_left.mpr fun x h₁ h₂ => ?_
  obtain ⟨h₁a, h₁b⟩ := Set.mem_Icc.mp h₁
  obtain ⟨h₂a, h₂b⟩ := Set.mem_Icc.mp h₂
  exact (not_le_of_gt hsep') (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- Song page 3, Lemma 3 and Zhan page 270. Integer translation preserves
the periodic rational arc set. -/
theorem mem_rational_arcs_add_one786 (n : ℕ) (U d α : ℝ) :
    α + 1 ∈ majorArcs110 n U d ↔ α ∈ majorArcs110 n U d := by
  constructor
  · rintro ⟨q, hq, hqX, a, hg, hb⟩
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    refine ⟨q, hq, hqX, a + (q : ℤ) * (-1), by simpa only [Int.gcd_add_mul_left_left] using hg, ?_⟩
    convert hb using 2
    push_cast
    field_simp
    ring
  · rintro ⟨q, hq, hqX, a, hg, hb⟩
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    refine ⟨q, hq, hqX, a + (q : ℤ) * 1, by simpa only [Int.gcd_add_mul_left_left] using hg, ?_⟩
    convert hb using 2
    push_cast
    field_simp
    ring

/-- Song page 3, Lemma 3 and Zhan pages 270 and 271. Integrating a periodic
function over the rational arcs of one period gives a sum of whole arc integrals. -/
theorem rational_arc_integral_partition786 (n : ℕ) (U d w : ℝ)
    (hw : w = Real.log (n : ℝ) ^ (4 : ℝ) / U) (hw0 : 0 ≤ w)
    (hX : 1 ≤ Real.log (n : ℝ) ^ d) (hsep : 2 * w < 1 / (Real.log (n : ℝ) ^ d) ^ 2)
    (F : ℝ → ℂ) (hF : Continuous F) (hper : Function.Periodic F 1) :
    (∫ α in majorArcs110 n U d ∩ Set.Ioc (0 : ℝ) 1, F α) =
      ∑ i ∈ rationalArcIndices786 (Real.log (n : ℝ) ^ d),
        ∫ β in (-w)..w, F ((i.2 : ℝ) / i.1 + β) := by
  let M := majorArcs110 n U d
  let G := M.indicator F
  have hm : MeasurableSet M := majorArcs_measurable110 n U d
  have hG : Function.Periodic G 1 := by
    intro x
    have hmem := mem_rational_arcs_add_one786 n U d x
    by_cases hx : x ∈ M
    · rw [show G (x + 1) = F (x + 1) from Set.indicator_of_mem (hmem.mpr hx) _,
        show G x = F x from Set.indicator_of_mem hx _, hper x]
    · have hx' : x + 1 ∉ M := fun h => hx (hmem.mp h)
      simp only [G, Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
  have hleft : (∫ α in M ∩ Set.Ioc (0 : ℝ) 1, F α) = ∫ α in (0 : ℝ)..1, G α := by
    rw [intervalIntegral.integral_of_le (by norm_num), show G = M.indicator F from rfl,
      MeasureTheory.integral_indicator hm, Measure.restrict_restrict hm]
  have hright : (∫ α in (-w)..(1 - w), G α) = ∫ α in M ∩ Set.Ico (-w) (1 - w), F α := by
    rw [intervalIntegral.integral_of_le (by linarith : -w ≤ 1 - w),
      ← integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ico,
      show G = M.indicator F from rfl, MeasureTheory.integral_indicator hm,
      Measure.restrict_restrict hm]
  have hperiod : (∫ α in (0 : ℝ)..1, G α) = ∫ α in (-w)..(1 - w), G α := by
    simpa only [zero_add, sub_eq_add_neg, add_comm 1 (-w)] using hG.intervalIntegral_add_eq 0 (-w)
  rw [hleft, hperiod, hright, rational_arcs_partition786 n U d w hw hw0 hX hsep]
  rw [integral_biUnion_finset _ (fun _ _ => measurableSet_Icc)
    (rational_arcs_disjoint786 _ w hX hsep) (fun _ _ => hF.integrableOn_Icc)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_add_left F]
  congr 1

/-- Song page 3, Lemma 3 and Zhan page 270. At most X squared reduced
fractions have denominator at most X in one period. -/
theorem rational_arc_count786 (X : ℝ) (hX : 0 ≤ X) :
    ((rationalArcIndices786 X).card : ℝ) ≤ X ^ 2 := by
  have hfloor := Nat.floor_le hX
  rw [rationalArcIndices786, Finset.card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ _q ∈ Finset.Icc 1 ⌊X⌋₊, (⌊X⌋₊ : ℝ) := by
      refine Finset.sum_le_sum fun q hq => ?_
      exact_mod_cast (Finset.card_filter_le _ _).trans
        ((Finset.card_range q).trans_le (Finset.mem_Icc.mp hq).2)
    _ = (⌊X⌋₊ : ℝ) ^ 2 := by simp [Nat.card_Icc, pow_two]
    _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) hfloor _

/-- Song page 3, Lemma 3 and Zhan page 271. A local error of size E
on each rational arc yields a total major arc error at the finite model. -/
theorem rational_major_error_of_local786 (n : ℕ) (y U d w E : ℝ)
    (hy : 1 ≤ y) (hE : 0 ≤ E)
    (hw : w = Real.log (n : ℝ) ^ (4 : ℝ) / U) (hw0 : 0 ≤ w)
    (hX : 1 ≤ Real.log (n : ℝ) ^ d) (hsep : 2 * w < 1 / (Real.log (n : ℝ) ^ d) ^ 2)
    (hlocal : ∀ q a : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log (n : ℝ) ^ d → Nat.Coprime a q →
      ∀ β : ℝ, |β| ≤ w →
        ‖gS n y ((a : ℝ) / q + β) -
          (((μ q : ℝ) / (q.totient : ℝ) : ℂ)) * vSum n y β‖ ≤ E) :
    |(∫ α in majorArcs110 n U d ∩ Set.Ioc (0 : ℝ) 1,
      gS n y α ^ 3 * eC (-(n * α))).re -
        singTrunc n (Real.log (n : ℝ) ^ d) * singInt n y w| ≤
      216 * (Real.log (n : ℝ) ^ d) ^ 2 * w * y ^ 2 * E := by
  let X := Real.log (n : ℝ) ^ d
  let s := rationalArcIndices786 X
  let F (α : ℝ) := gS n y α ^ 3 * eC (-(n * α))
  let v (q : ℕ) (β : ℝ) := (((μ q : ℝ) / (q.totient : ℝ) : ℂ)) * vSum n y β
  let P (i : (_q : ℕ) × ℕ) (β : ℝ) := F ((i.2 : ℝ) / i.1 + β)
  let G (i : (_q : ℕ) × ℕ) (β : ℝ) := v i.1 β ^ 3 * eC (-(n * ((i.2 : ℝ) / i.1 + β)))
  have hF : Continuous F := by dsimp [F, gS, eC]; fun_prop
  have hG (i : (_q : ℕ) × ℕ) : Continuous (G i) := by
    dsimp [G, v, vSum, eC, ee]
    fun_prop
  have hper : Function.Periodic F 1 := by
    intro α
    have hh : gS n y (α + 1) = gS n y α := by
      unfold gS
      refine Finset.sum_congr rfl fun p _ => ?_
      change ee ((α + 1) * p) = ee (α * p)
      rw [show (α + 1) * p = α * p + ((p : ℤ) : ℝ) by push_cast; ring,
        ee_add110, ee_intCast_one, mul_one]
    dsimp [F]
    rw [hh]
    change gS n y α ^ 3 * ee (-(n * (α + 1))) = gS n y α ^ 3 * ee (-(n * α))
    rw [show -(n * (α + 1)) = -(n * α) + ((-(n : ℤ)) : ℝ) by push_cast; ring, ee_add110]
    have he : ee (-((n : ℤ) : ℝ)) = 1 := by
      simpa only [Int.cast_neg] using ee_intCast_one (-(n : ℤ))
    rw [he, mul_one]
  have hmajor := rational_arc_integral_partition786 n U d w hw hw0 hX hsep F hF hper
  have hmain : ((∑ i ∈ s, ∫ β in (-w)..w, G i β)).re = singTrunc n X * singInt n y w := by
    have hsum : (∑ i ∈ s, ∫ β in (-w)..w, G i β) =
        (singTrunc n X : ℂ) * ∫ β in (-w)..w, vSum n y β ^ 3 * ee (-(n : ℝ) * β) := by
      change (∑ i ∈ (Finset.Icc 1 ⌊X⌋₊).sigma _, ∫ β in (-w)..w, G i β) = _
      rw [Finset.sum_sigma]
      unfold singTrunc
      rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q hq => ?_
      simpa only [G, v, neg_mul, eC, ee] using arc_main_sum n q (Finset.mem_Icc.mp hq).1 y w
    rw [hsum, Complex.mul_re]
    simp [singInt]
  have hbound (i : (_q : ℕ) × ℕ) (hi : i ∈ s) :
      ‖∫ β in (-w)..w, (P i β - G i β)‖ ≤ 216 * w * y ^ 2 * E := by
    obtain ⟨hq, ha⟩ := Finset.mem_sigma.mp hi
    have hq₁ := (Finset.mem_Icc.mp hq).1
    have hqX := (Nat.le_floor_iff (by linarith : 0 ≤ X)).mp (Finset.mem_Icc.mp hq).2
    have hcop := (Finset.mem_filter.mp ha).2
    have hpt : ∀ β ∈ Set.uIoc (-w) w, ‖P i β - G i β‖ ≤ 108 * y ^ 2 * E := by
      intro β hβ
      rw [Set.uIoc_of_le (by linarith)] at hβ
      have hβ' := abs_le.mpr ⟨hβ.1.le, hβ.2⟩
      let α := (i.2 : ℝ) / i.1 + β
      have hs : ‖gS n y α‖ ≤ 6 * y := by
        unfold gS
        refine (norm_sum_le _ _).trans ?_
        simp only [show ∀ x : ℝ, ‖eC x‖ = 1 from ee_norm110, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact (windowPrimes_card_le139 n y (by linarith)).trans (by linarith)
      have hv : ‖v i.1 β‖ ≤ 6 * y := by
        dsimp [v]
        rw [norm_mul]
        calc
          _ ≤ 1 * (2 * (2 * y + 1)) := mul_le_mul (moebius_div_norm_le _ hq₁)
            (vSum_norm_le n y β (by linarith)) (norm_nonneg _) zero_le_one
          _ ≤ _ := by linarith
      change ‖gS n y α ^ 3 * eC (-(n * α)) - v i.1 β ^ 3 * eC (-(n * α))‖ ≤ _
      rw [← sub_mul, norm_mul, show ‖eC (-(n * α))‖ = 1 from ee_norm110 _, mul_one]
      calc
        _ ≤ 3 * (6 * y) ^ 2 * ‖gS n y α - v i.1 β‖ := cube_diff_norm _ _ _ hs hv
        _ ≤ 3 * (6 * y) ^ 2 * E :=
          mul_le_mul_of_nonneg_left (hlocal i.1 i.2 hq₁ hqX hcop β hβ') (by positivity)
        _ = _ := by ring
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans_eq ?_
    rw [show w - -w = 2 * w by ring, abs_of_nonneg (by positivity : 0 ≤ 2 * w)]
    ring
  have herr : |(∑ i ∈ s, ∫ β in (-w)..w, P i β).re -
      (∑ i ∈ s, ∫ β in (-w)..w, G i β).re| ≤ 216 * X ^ 2 * w * y ^ 2 * E := by
    rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
    have hsub (i : (_q : ℕ) × ℕ) : (∫ β in (-w)..w, P i β) - (∫ β in (-w)..w, G i β) =
        ∫ β in (-w)..w, (P i β - G i β) := by
      have hP : Continuous (P i) := hF.comp (continuous_const.add continuous_id)
      exact (intervalIntegral.integral_sub (hP.intervalIntegrable _ _) ((hG i).intervalIntegrable _ _)).symm
    simp only [hsub]
    calc
      _ ≤ ‖∑ i ∈ s, ∫ β in (-w)..w, (P i β - G i β)‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ i ∈ s, ‖∫ β in (-w)..w, (P i β - G i β)‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ s, 216 * w * y ^ 2 * E := Finset.sum_le_sum hbound
      _ = (s.card : ℝ) * (216 * w * y ^ 2 * E) := by simp
      _ ≤ X ^ 2 * (216 * w * y ^ 2 * E) :=
        mul_le_mul_of_nonneg_right (rational_arc_count786 X (by linarith)) (by positivity)
      _ = _ := by ring
  rw [hmajor, ← hmain]
  exact herr

end

end LeanLab.Song2020.Lemma3MajorPartition786

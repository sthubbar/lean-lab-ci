import LeanLab.Halupczok2012.MinorCharacters804
import LeanLab.Halupczok2012.ScaleChecks804

/-!
Perelli and Pintz 1993 page 47 displays 15 and 20.
Source https://doi.org/10.1112/jlms/s2-47.1.41
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Split398aMinor835

open Finset MeasureTheory
open scoped Classical ArithmeticFunction.Moebius
open LeanLab.Halupczok2012.Decomp398a
open LeanLab.Halupczok2012.Split398aMinor
open LeanLab.Halupczok2012.Task804MinorCharacters (character_endpoint)
open LeanLab.Perelli1996.Decomp88 (characterRemainder)
open LeanLab.Perelli1996.Decomp582a (twistedRemainder)

set_option maxHeartbeats 850000 in
/-- LEAF: PP1993 page 47 display 20, restricted to moduli with only good characters.
The elementary nonunit error is small enough even inside each character integral.
Class MEDIUM. -/
theorem leaf_B8_all_good :
    ∀ ε A : ℝ, 0 < ε → 0 < A → ∃ C N0 : ℝ, ∀ N Y : ℝ,
      N0 ≤ N → N ^ (7 / 12 + ε) ≤ Y → Y ≤ N → ∀ (q : ℕ) [NeZero q] (a : ℕ),
      (q : ℝ) ≤ Qs Y ε → a.Coprime q →
      (∀ χ : DirichletCharacter ℂ q, ¬ badChar N Y ε A χ) →
      ∫ α in fareyArc Y ε q a ∩ minorArcs N Y ε A,
        ‖R2 Y q a (α - (a : ℝ) / q)‖ ^ 2 ≤
        C * ((q : ℝ) / q.totient *
          ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => ¬ badChar N Y ε A χ),
            ∫ η in Set.Icc (-(1 / ((q : ℝ) * Qs Y ε))) (1 / ((q : ℝ) * Qs Y ε)),
              ‖W2 Y χ η‖ ^ 2 + Y * Real.log N ^ (-(2 * A + 3))) := by
  intro ε A hε hA
  let E := 2 * A + 3
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp
    (Split398aMajor.log_rpow_le_eventually (E + 4) (by norm_num : (0 : ℝ) < 7 / 24) one_pos)
  refine ⟨110, max N1 (Real.exp 1), ?_⟩
  intro N Y hN hlo hhi q inst a hqQ ha hgood
  have hNe := (le_max_right _ _).trans hN
  have hNgt : 1 < N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hNpos : 0 < N := by linarith
  let L := Real.log N
  let Q := Qs Y ε
  let P := Y * L ^ (-E)
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le hNpos).mpr hNe
  have hLp : 0 < L := by linarith
  have hYlo : N ^ (7 / 12 : ℝ) ≤ Y :=
    (Real.rpow_le_rpow_of_exponent_le hNgt.le (by linarith)).trans hlo
  have hY1 : 1 ≤ Y := (Real.one_le_rpow hNgt.le (by norm_num)).trans hYlo
  have hYp : 0 < Y := by linarith
  have hεmax : ε ≤ 5 / 12 := by
    have ht := (Real.rpow_le_rpow_left_iff hNgt).mp
      (hlo.trans (hhi.trans_eq (Real.rpow_one N).symm))
    linarith
  have hQp : 0 < Q := by dsimp [Q, Qs, Split398aMinor.Hs]; positivity
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hqY : (q : ℝ) ≤ Real.sqrt Y := by
    have hHs : Split398aMinor.Hs Y ε ≤ Y :=
      (Real.rpow_le_rpow_of_exponent_le hY1 (show 1 / 3 + ε ≤ 1 by linarith)).trans_eq
        (Real.rpow_one Y)
    have h := Real.sqrt_le_sqrt hHs
    exact hqQ.trans (by unfold Qs; linarith [Real.sqrt_nonneg (Split398aMinor.Hs Y ε)])
  have hqN : (q : ℝ) ≤ N := hqY.trans ((Real.sqrt_le_self_iff.mpr (Or.inr hY1)).trans hhi)
  have hlog : L ^ (E + 4) ≤ Real.sqrt Y := by
    have h := hN1 N ((le_max_left _ _).trans hN)
    rw [one_mul] at h
    refine h.trans ?_
    rw [Real.sqrt_eq_rpow, show (7 / 24 : ℝ) = (7 / 12) * (1 / 2) by norm_num,
      Real.rpow_mul hNpos.le]
    exact Real.rpow_le_rpow (by positivity) hYlo (by norm_num)
  have h4 : L ^ 4 ≤ P := by
    have hroot : Real.sqrt Y ≤ Y := Real.sqrt_le_self_iff.mpr (Or.inr hY1)
    calc
      _ = L ^ (E + 4) * L ^ (-E) := by
        rw [← Real.rpow_add hLp, show E + 4 + -E = 4 by ring, Real.rpow_ofNat]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hlog.trans hroot) (by positivity)
  have hqP : (q : ℝ) ≤ P := by
    have hdiv : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt hYp.le
    have heq : Real.sqrt Y * L ^ (E + 4) * L ^ (-E) = Real.sqrt Y * L ^ 4 := by
      rw [mul_assoc, ← Real.rpow_add hLp, show E + 4 + -E = 4 by ring, Real.rpow_ofNat]
    have hstep := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg Y)) (show 0 ≤ L ^ (-E) by positivity)
    rw [hdiv, heq] at hstep
    exact hqY.trans ((le_mul_of_one_le_right (Real.sqrt_nonneg Y) (one_le_pow₀ hL)).trans hstep)
  have hP1 : 1 ≤ P := hq1.trans hqP
  let M := ⌊Y⌋₊
  let K := 2 * Real.log q * Real.log ((M : ℝ) + 1)
  have hK : K ^ 2 ≤ 16 * L ^ 4 := by
    have hqlog := Real.log_le_log (show 0 < (q : ℝ) by linarith) hqN
    have hfloor : (M : ℝ) + 1 ≤ 2 * N := by
      dsimp [M]
      linarith [Nat.floor_le hYp.le]
    have hMlog := Real.log_le_log (show 0 < (M : ℝ) + 1 by positivity) hfloor
    rw [Real.log_mul two_ne_zero hNpos.ne'] at hMlog
    have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
    have hMlog' : Real.log ((M : ℝ) + 1) ≤ 2 * L := by change _ ≤ _ at hMlog; linarith
    have hMlog0 : 0 ≤ Real.log ((M : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M])
    have hK0 : 0 ≤ K := by
      dsimp [K]
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hq1)) hMlog0
    calc
      _ ≤ (2 * L * (2 * L)) ^ 2 := by
        apply pow_le_pow_left₀ hK0 _ 2
        dsimp [K]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hqlog (by norm_num)) hMlog'
          hMlog0 (by positivity)
      _ = _ := by ring
  let f (η : ℝ) : ℝ := ‖R2 Y q a η‖ ^ 2
  let g (η : ℝ) : ℝ := (q : ℝ) / q.totient *
    ∑ χ : DirichletCharacter ℂ q, (‖W2 Y χ η‖ ^ 2 + P)
  have hδ (χ : DirichletCharacter ℂ q) : ‖deltaChi χ‖ ≤ 1 := by
    unfold deltaChi
    split_ifs <;> simp
  have hμ : ‖(μ q : ℂ) / q.totient‖ ≤ 1 := by
    rw [norm_div, Complex.norm_intCast, Complex.norm_natCast, div_le_iff₀ hφ, one_mul]
    exact (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q) : |(μ q : ℝ)| ≤ 1).trans
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr (NeZero.pos q))))
  have hsquare (u v : ℂ) : ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  have hpt (η : ℝ) : f η ≤ 110 * g η := by
    let U := ∑ χ : DirichletCharacter ℂ q, ‖W2 Y χ η‖ ^ 2
    have hcard : (Fintype.card (DirichletCharacter ℂ q) : ℝ) = q.totient := by
      exact_mod_cast (Nat.card_eq_fintype_card.symm.trans
        (DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q))
    have hU : 0 ≤ U := sum_nonneg fun _ _ => sq_nonneg _
    have hW2 (χ : DirichletCharacter ℂ q) :
        ‖twistedRemainder M χ η‖ ^ 2 ≤ 2 * ‖W2 Y χ η‖ ^ 2 + 2 := by
      have he : twistedRemainder M χ η = W2 Y χ η + -deltaChi χ :=
        eq_add_neg_of_add_eq (character_endpoint Y hYp.le q a χ η).2.symm
      have hn := hsquare (W2 Y χ η) (-deltaChi χ)
      rw [← he, norm_neg] at hn
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hδ χ) 2]
    have hsum : (∑ χ : DirichletCharacter ℂ q, ‖twistedRemainder M χ η‖ ^ 2) ≤
        2 * U + 2 * q.totient := by
      refine (sum_le_sum (fun χ _ => hW2 χ)).trans_eq ?_
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Finset.card_univ, hcard]
      ring
    have hp := LeanLab.Perelli1996.Bad1122.pointwise_bound M q (a : ℤ)
      (by simpa using ha) (fun _ => True) η
    simp only [filter_true, not_true_eq_false, filter_false, card_empty, Nat.cast_zero,
      mul_zero, add_zero, sum_empty] at hp
    have hbase : ‖characterRemainder M q (a : ℤ) η‖ ^ 2 ≤
        3 * ((q : ℝ) / q.totient * (2 * U + 2 * q.totient) + K ^ 2) :=
      hp.trans (by gcongr)
    have hrem := hsquare (characterRemainder M q (a : ℤ) η) ((μ q : ℂ) / q.totient)
    rw [← (character_endpoint Y hYp.le q a (1 : DirichletCharacter ℂ q) η).1] at hrem
    have hg : g η = (q : ℝ) / q.totient * U + (q : ℝ) * P := by
      dsimp [g]
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, Finset.card_univ, hcard]
      field_simp
      rfl
    have hR : 0 ≤ (q : ℝ) / q.totient * U := by positivity
    have hProd : P ≤ (q : ℝ) * P := le_mul_of_one_le_left (by linarith) hq1
    have hconst : K ^ 2 ≤ 16 * P := hK.trans (mul_le_mul_of_nonneg_left h4 (by norm_num))
    have he : (q : ℝ) / q.totient * (2 * U + 2 * q.totient) =
        2 * ((q : ℝ) / q.totient * U) + 2 * q := by field_simp
    rw [he] at hbase
    rw [hg]
    dsimp [f]
    nlinarith only [hrem, hbase, hconst, hqP, hP1, hR, hProd,
      pow_le_pow_left₀ (norm_nonneg _) hμ 2]
  let r := 1 / ((q : ℝ) * Q)
  let J := Set.Icc (-r) r
  let u := (a : ℝ) / q
  have hr : 0 < r := by dsimp [r]; positivity
  have hfc : Continuous f := by
    unfold f R2 T2 secondPoly phase LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hGc (χ : DirichletCharacter ℂ q) : Continuous (fun η => ‖W2 Y χ η‖ ^ 2 + P) := by
    unfold W2 phase LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hgc : Continuous g := continuous_const.mul (continuous_finsetSum _ fun χ _ => hGc χ)
  have heval : fareyArc Y ε q a = Set.Icc (-r + u) (r + u) := by
    change Set.Icc (u - r) (u + r) = _
    rw [sub_eq_add_neg, add_comm u (-r), add_comm u r]
  have hshift : (∫ α in fareyArc Y ε q a, f (α - u)) = ∫ η in J, f η := by
    rw [heval, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -r + u ≤ r + u),
      ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
    simpa only [add_sub_cancel_right] using
      (intervalIntegral.integral_comp_add_right (fun α => f (α - u)) (a := -r) (b := r) u).symm
  have hfirst : (∫ α in fareyArc Y ε q a ∩ minorArcs N Y ε A, f (α - u)) ≤
      ∫ η in J, f η := by
    rw [← hshift]
    refine setIntegral_mono_set ?_ (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall Set.inter_subset_left)
    rw [heval]
    exact (hfc.comp (by fun_prop)).integrableOn_Icc
  have hlast : (∫ η in J, f η) ≤ 110 * (∫ η in J, g η) := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hfc.integrableOn_Icc (hgc.integrableOn_Icc.const_mul _)
      measurableSet_Icc (fun η _ => hpt η)
  have hgI : (∫ η in J, g η) =
      (q : ℝ) / q.totient * ∑ χ : DirichletCharacter ℂ q, ∫ η in J, ‖W2 Y χ η‖ ^ 2 + P := by
    unfold g
    rw [integral_const_mul, integral_finsetSum _ (fun χ _ => (hGc χ).integrableOn_Icc)]
  have hfilter : (univ.filter (fun χ : DirichletCharacter ℂ q => ¬ badChar N Y ε A χ)) = univ :=
    filter_true_of_mem (fun χ _ => hgood χ)
  rw [hfilter]
  exact (hfirst.trans hlast).trans_eq (by rw [hgI])

/-- PP1993 page 47 display 17. Given the zero free hypothesis,
all characters with modulus at most the major cutoff are good
for sufficiently large N. -/
theorem all_good_below_cutoff (hZ : ZeroFreeHyp) {ε A : ℝ}
    (hε : 0 < ε) (hA : 0 < A) :
    ∃ N0 : ℝ, ∀ N Y : ℝ, N0 ≤ N → Y ≤ N → ∀ (q : ℕ) [NeZero q],
      (q : ℝ) ≤ Real.log N ^ Bs ε A →
      ∀ χ : DirichletCharacter ℂ q, ¬ badChar N Y ε A χ := by
  let B := Bs ε A
  have hB : 0 < B := by dsimp [B, Bs]; positivity
  obtain ⟨c, Nc, hc, hN⟩ := hZ (1 / (2 * (B + 1))) B (by positivity) hB
  obtain ⟨Nl, hl⟩ := Filter.eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually_gt_atTop c⁻¹)
  refine ⟨max Nc Nl, ?_⟩
  intro N Y hNY hYN q inst hq χ hbad
  obtain ⟨ρ, hρ, hr, hr1, ht⟩ := hbad
  let L := Real.log N
  have hLc : c⁻¹ < L := hl N ((le_max_right _ _).trans hNY)
  have hLp : 0 < L := (inv_pos.mpr hc).trans hLc
  have hB1 : 1 / (2 * (1 / (2 * (B + 1)))) = B + 1 := by field_simp
  have hqbig := hN N ((le_max_left _ _).trans hNY) q χ ρ hρ hr hr1 (ht.trans hYN)
  rw [hB1, Real.rpow_add hLp, Real.rpow_one] at hqbig
  have hcL : 1 < c * L := (mul_inv_cancel₀ hc.ne').symm.trans_lt
    (mul_lt_mul_of_pos_left hLc hc)
  have hb : L ^ B < c * (L ^ B * L) := by
    calc
      _ = L ^ B * 1 := (mul_one _).symm
      _ < L ^ B * (c * L) := mul_lt_mul_of_pos_left hcL (Real.rpow_pos_of_pos hLp B)
      _ = _ := by ring
  exact (not_lt_of_ge hq) (hb.trans_le hqbig)

/-- PP1993 page 47 display 20. On the diagonal, the nested error at
any fixed logarithmic exponent is eventually smaller than the
printed error even after multiplication by any fixed constant. -/
theorem nested_error_strictly_smaller (P D C : ℝ) (hC : 0 < C) :
    ∀ᶠ N : ℝ in Filter.atTop,
      ∀ (q : ℕ) [NeZero q] (G : Finset (DirichletCharacter ℂ q)),
      C * ((q : ℝ) / q.totient * ∑ _χ ∈ G,
        ∫ _η : ℝ in Set.Icc (-(1 / ((q : ℝ) * Qs N (1 / 12))))
          (1 / ((q : ℝ) * Qs N (1 / 12))), N * Real.log N ^ (-D)) <
      N * Real.log N ^ (-P) := by
  have hgap := Task804ScaleChecks.character_error_scale_gap P D
    (show 0 < 2 * C by positivity)
  filter_upwards [hgap, Filter.eventually_ge_atTop (2 : ℝ)] with N hgap hN q inst G
  have hNpos : 0 < N := by linarith
  have hQ : 0 < Qs N (1 / 12) := by unfold Qs Split398aMinor.Hs; positivity
  have hE : 0 ≤ N * Real.log N ^ (-D) :=
    mul_nonneg hNpos.le (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  have h := Task804ScaleChecks.nested_character_error_le G hQ hE
  refine (mul_le_mul_of_nonneg_left h hC.le).trans_lt ?_
  exact lt_of_eq_of_lt (by ring) hgap

end LeanLab.Halupczok2012.Split398aMinor835

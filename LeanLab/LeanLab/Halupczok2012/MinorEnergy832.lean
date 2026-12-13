import LeanLab.Halupczok2012.Split398aMinor
import LeanLab.Halupczok2012.Split398aMajor

/-!
The geometric kernel in Perelli Pintz 1993 page 44 display 3.
https://doi.org/10.1112/jlms/s2-47.1.41
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Split398aMinor

open Finset
open scoped Classical
open LeanLab.Halupczok2012.Decomp398a (phase)
open LeanLab.PNTPort.LargeSieve (e_int)

/-- Perelli Pintz 1993 page 44 display 3. Away from the half integers,
the finite even-frequency sum is bounded by twice the truncated kernel. -/
theorem even_window_kernel_bound (X H θ : ℝ) (hX : 0 ≤ X) (hH : 1 ≤ H)
    (hθ : 0 < nnd (2 * θ)) :
    ‖∑ k ∈ kRange X (H / 2), phase (2 * (k : ℝ) * θ)‖ ≤ 2 * kern H θ := by
  let r := 2 * θ - round (2 * θ)
  have hr : |r| = nnd (2 * θ) := rfl
  have hr0 : 0 < |r| := hr ▸ hθ
  have hr2 : |r| ≤ 1 / 2 := abs_sub_round (2 * θ)
  have hphase (k : ℕ) : phase (2 * (k : ℝ) * θ) = phase ((k : ℝ) * r) := by
    have he : 2 * (k : ℝ) * θ = (k : ℝ) * r + (((k : ℤ) * round (2 * θ) : ℤ) : ℝ) := by
      dsimp [r]
      push_cast
      ring
    rw [he, phase_add, show phase (((k : ℤ) * round (2 * θ) : ℤ) : ℝ) = 1 from e_int _, mul_one]
  simp_rw [hphase]
  rw [kern, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), le_min_iff]
  constructor
  · refine (norm_sum_le _ _).trans ?_
    simp_rw [norm_phase, sum_const, nsmul_eq_mul, mul_one]
    have hcard := card_kRange_le (X := X) (show 0 ≤ H / 2 by linarith)
    linarith
  · have hw := Split398aMajor.window_bound X (H / 2) hX (by linarith) hr0 hr2
    refine hw.trans ?_
    rw [← hr]
    rw [div_le_iff₀ (by positivity : 0 < 2 * |r|)]
    have he : (2 * (1 / |r|)) * (2 * |r|) = 4 := by field_simp; norm_num
    rw [he]
    norm_num



open MeasureTheory
open scoped ArithmeticFunction.vonMangoldt
open LeanLab.Halupczok2012.Decomp398a (firstPoly secondPoly arcBase arcCoeff)
open LeanLab.PNTPort.LargeSieve (e_neg)

/-- Parseval on a shifted unit interval for the prime polynomial in
Perelli Pintz 1993 page 44 display 3. Bound one Mangoldt factor by log N. -/
theorem prime_polynomial_energy (W : Finset ℕ) (u N U : ℝ)
    (hN : 1 ≤ N) (hW : ∀ n ∈ W, (n : ℝ) ≤ N) (hU : (∑ n ∈ W, Λ n) ≤ U) :
    (∫ x in Set.Icc u (u + 1), ‖∑ n ∈ W, (Λ n : ℂ) * phase ((n : ℝ) * x)‖ ^ 2) ≤
      U * Real.log N := by
  let v := u + 1 / 2
  let f (x : ℝ) := ‖∑ n ∈ W, (Λ n : ℂ) * phase ((n : ℝ) * x)‖ ^ 2
  have htrans :
      (∫ x in Set.Icc u (u + 1), f x) = ∫ x in (-(1 / 2 : ℝ))..(1 / 2), f (x + v) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_add_right]
    congr 1 <;> dsimp [v] <;> ring
  let J := W.sup id + 1
  have hWJ : W ⊆ range J := by
    intro n hn
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hn))
  let b (n : ℕ) := if n ∈ W then (Λ n : ℂ) * phase ((n : ℝ) * v) else 0
  have hb (x : ℝ) : f (x + v) =
      ‖∑ n ∈ range J, b n * LeanLab.PNTPort.LargeSieve.e ((n : ℝ) * x)‖ ^ 2 := by
    dsimp only [f, b]
    simp_rw [ite_mul, zero_mul, ← sum_filter]
    have hWin : (range J).filter (fun n => n ∈ W) = W := by
      ext n
      exact ⟨fun hn => (mem_filter.mp hn).2, fun hn => mem_filter.mpr ⟨hWJ hn, hn⟩⟩
    rw [hWin]
    apply congrArg (fun z : ℂ => ‖z‖ ^ 2)
    apply sum_congr rfl
    intro n _
    rw [mul_add, phase_add]
    change _ = (Λ n : ℂ) * phase ((n : ℝ) * v) * phase ((n : ℝ) * x)
    ring
  rw [show (∫ x in Set.Icc u (u + 1), ‖∑ n ∈ W, (Λ n : ℂ) * phase ((n : ℝ) * x)‖ ^ 2) =
    (∫ x in Set.Icc u (u + 1), f x) from rfl, htrans]
  simp_rw [hb]
  rw [LeanLab.PNTPort.Gallagher.parseval]
  have hbb (n : ℕ) : ‖b n‖ ^ 2 = if n ∈ W then (Λ n) ^ 2 else 0 := by
    dsimp [b]
    split_ifs <;> simp [norm_phase, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  simp_rw [hbb, ← sum_filter]
  have hef : (range J).filter (fun n => n ∈ W) = W := by
    ext n
    exact ⟨fun hn => (mem_filter.mp hn).2, fun hn => mem_filter.mpr ⟨hWJ hn, hn⟩⟩
  rw [hef]
  calc
    _ ≤ ∑ n ∈ W, Λ n * Real.log N := by
      apply sum_le_sum
      intro n hn
      have hlog : Λ n ≤ Real.log N := by
        rcases Nat.eq_zero_or_pos n with rfl | hn0
        · simpa [ArithmeticFunction.vonMangoldt_apply] using Real.log_nonneg hN
        · exact ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (Nat.cast_pos.mpr hn0) (hW n hn))
      simpa [sq] using mul_le_mul_of_nonneg_left hlog
        (ArithmeticFunction.vonMangoldt_nonneg (n := n))
    _ = (∑ n ∈ W, Λ n) * Real.log N := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hU (Real.log_nonneg hN)

/-- Perelli Pintz 1993 page 44 display 3. Apply Cauchy Schwarz to the
weighted integral after expanding the finite second moment. -/
theorem leaf_B1_proved : type_of% @leaf_B1 := by
  refine ⟨2, by norm_num, ?_⟩
  intro ε A N Y c M hε hA hN hY hYN hc hM hm₁ hm₂ hWeighted
  let H := Hs Y ε
  have hH : 1 ≤ H := Real.one_le_rpow hY (by linarith)
  let U := minorArcs N Y ε A
  let lo := 1 / Qs Y ε
  let V := Set.Icc lo (lo + 1)
  have hUV : U ⊆ V := by
    intro x hx
    exact ⟨hx.1.1, by simpa only [lo, Qs, Hs, add_comm] using hx.1.2⟩
  have hUfin : volume U < ⊤ := (measure_mono hUV).trans_lt measure_Icc_lt_top
  have hY0 : 0 ≤ Y := by linarith
  let f (t : ℝ) := firstPoly N Y t
  let g (t : ℝ) := secondPoly Y t
  have hf : Continuous f := by dsimp [f, firstPoly, phase, LeanLab.PNTPort.LargeSieve.e]; fun_prop
  have hg : Continuous g := by dsimp [g, secondPoly, phase, LeanLab.PNTPort.LargeSieve.e]; fun_prop
  have hInt {E : Type 0} [NormedAddCommGroup E] {F : ℝ → E} (hF : Continuous F) :
      IntegrableOn F U :=
    hF.integrableOn_Icc.mono_set hUV
  let L := c * Y * Real.log N
  have hL : 0 ≤ L := mul_nonneg (mul_nonneg hc hY0) (Real.log_nonneg (by linarith))
  have hfSq : (∫ α in U, ‖f α‖ ^ 2) ≤ L := by
    refine (setIntegral_mono_set (hf.norm.pow 2).integrableOn_Icc
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hUV)).trans ?_
    exact prime_polynomial_energy _ lo N (c * Y) (by linarith)
      (fun n hn => ((mem_filter.mp hn).2.2).trans_eq (sub_add_cancel N Y)) hm₁
  have hgSq : (∫ α in U, ‖g α‖ ^ 2) ≤ L := by
    refine (setIntegral_mono_set (hg.norm.pow 2).integrableOn_Icc
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hUV)).trans ?_
    exact prime_polynomial_energy _ lo N (c * Y) (by linarith)
      (fun n hn => (by simpa only [zero_add] using (mem_filter.mp hn).2.2 : (n : ℝ) ≤ Y) |>.trans hYN) hm₂
  have hfg : (∫ α in U, ‖f α * g α‖) ≤ L := by
    simp_rw [norm_mul]
    refine (Split398aMajor.cs_set (hInt (hf.norm.pow 2)) (hInt (hg.norm.pow 2))
      (hInt (hf.norm.mul hg.norm))).trans ?_
    calc
      _ ≤ Real.sqrt L * Real.sqrt L := by gcongr
      _ = L := Real.mul_self_sqrt hL
  let W := kRange (N / 2) (H / 2)
  let coeff (k : ℕ) := arcCoeff N Y (2 * k) U
  let P (α : ℝ) := ∑ k ∈ W, (starRingEnd ℂ) (coeff k) * phase (-(2 * (k : ℝ)) * α)
  let F (α : ℝ) := f α * g α
  have hF : Continuous F := hf.mul hg
  have hphase : Continuous phase := by unfold phase LeanLab.PNTPort.LargeSieve.e; fun_prop
  have hP : Continuous P := by dsimp [P]; fun_prop
  have hcoef (k : ℕ) : coeff k = ∫ α in U, F α * phase (-(2 * (k : ℝ)) * α) := by
    simp only [coeff, arcCoeff, F, f, g, Nat.cast_mul, Nat.cast_ofNat]
  have hsum : ((∑ k ∈ W, ‖coeff k‖ ^ 2 : ℝ) : ℂ) = ∫ α in U, F α * P α := by
    dsimp only [P]
    simp_rw [mul_sum]
    rw [integral_finsetSum]
    · push_cast
      refine sum_congr rfl fun k _ => ?_
      rw [← Complex.mul_conj']
      calc
        _ = (∫ α in U, F α * phase (-(2 * (k : ℝ)) * α)) * (starRingEnd ℂ) (coeff k) := by rw [hcoef k]
        _ = _ := by rw [← integral_mul_const]; congr 1; funext α; ring
    · intro k _
      apply hInt (F := fun α => F α * ((starRingEnd ℂ) (coeff k) * phase (-(2 * (k : ℝ)) * α)))
      fun_prop
  have hPform (α : ℝ) : P α =
      ∫ t in U, (starRingEnd ℂ) (F t) * (∑ k ∈ W, phase (2 * (k : ℝ) * (t - α))) := by
    simp_rw [mul_sum]
    rw [integral_finsetSum]
    · refine sum_congr rfl fun k _ => ?_
      rw [hcoef, ← integral_conj, ← integral_mul_const]
      congr 1
      funext t
      rw [map_mul]
      have heNeg (x : ℝ) : (starRingEnd ℂ) (phase x) = phase (-x) := (e_neg x).symm
      rw [heNeg]
      have he : -( -(2 * (k : ℝ)) * t) + (-(2 * (k : ℝ)) * α) =
          2 * (k : ℝ) * (t - α) := by ring
      change _ * phase (-(-(2 * (k : ℝ)) * t)) * phase (-(2 * (k : ℝ)) * α) = _
      rw [mul_assoc, ← phase_add, he]
    · intro k _
      apply hInt (F := fun t => (starRingEnd ℂ) (F t) * phase (2 * (k : ℝ) * (t - α)))
      fun_prop
  have hkerMeas (α : ℝ) : Measurable (fun t : ℝ => kern H (t - α)) := by
    have hround : Measurable (fun r : ℝ => ((round r : ℤ) : ℝ)) := by
      simp_rw [round_eq]
      exact (measurable_of_countable (f := fun z : ℤ => (z : ℝ))).comp
        (Int.measurable_floor.comp (measurable_id.add_const _))
    have hlin : Measurable (fun t : ℝ => 2 * (t - α)) := by fun_prop
    exact measurable_const.min (measurable_const.div (hlin.sub (hround.comp hlin)).abs)
  have hker (t : ℝ) : 0 ≤ kern H t ∧ kern H t ≤ H :=
    ⟨le_min (by linarith) (div_nonneg (by norm_num) (abs_nonneg _)), min_le_left _ _⟩
  have hFb (t : ℝ) : ‖F t‖ ≤ (∑ n ∈ kRange (N - Y) Y, Λ n) *
      (∑ n ∈ kRange 0 Y, Λ n) := by
    have hb (S : Finset ℕ) : ‖∑ n ∈ S, (Λ n : ℂ) * phase ((n : ℝ) * t)‖ ≤ ∑ n ∈ S, Λ n := by
      refine (norm_sum_le _ _).trans_eq ?_
      simp only [norm_mul, norm_phase, mul_one, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    unfold F f g firstPoly secondPoly
    rw [norm_mul]
    exact mul_le_mul (hb _) (hb _) (norm_nonneg _) (sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hPbd (α : ℝ) : ‖P α‖ ≤ 2 * Real.sqrt L * M := by
    let k (t : ℝ) := kern H (t - α)
    have hk : Measurable k := hkerMeas α
    have hkerSq : IntegrableOn (fun t => (‖g t‖ * k t) ^ 2) U := by
      have hgB (t : ℝ) : ‖g t‖ ≤ ∑ n ∈ kRange 0 Y, Λ n := by
        refine (norm_sum_le _ _).trans_eq ?_
        simp only [norm_mul, norm_phase, mul_one, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      refine IntegrableOn.of_bound hUfin (by fun_prop)
        (((∑ n ∈ kRange 0 Y, Λ n) * H) ^ 2) (Filter.Eventually.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (hker _).1)
        (mul_le_mul (hgB t) (hker _).2 (hker _).1
          (sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)) 2
    have hprod : IntegrableOn (fun t => ‖f t‖ * (‖g t‖ * k t)) U := by
      refine IntegrableOn.of_bound hUfin (by fun_prop)
        (((∑ n ∈ kRange (N - Y) Y, Λ n) * ∑ n ∈ kRange 0 Y, Λ n) * H)
        (Filter.Eventually.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (hker _).1)), ← mul_assoc, ← norm_mul]
      exact mul_le_mul (hFb t) (hker _).2 (hker _).1
        (mul_nonneg (sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
          (sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg))
    have hNull : ∀ᵐ t : ℝ, ∀ j : ℤ, t ≠ α + (j : ℝ) / 2 := ae_all_iff.mpr fun j => by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_eq_eq_singleton] using measure_singleton (α + (j : ℝ) / 2)
    have hEdge : ∀ᵐ t ∂volume.restrict U,
        ‖∑ j ∈ W, phase (2 * (j : ℝ) * (t - α))‖ ≤ 2 * k t := by
      apply ae_restrict_of_ae
      filter_upwards [hNull] with t ht
      have hzero : 0 < nnd (2 * (t - α)) := by
        rw [nnd, abs_pos]
        intro he
        have hh := sub_eq_zero.mp he
        exact ht (round (2 * (t - α))) (by linarith)
      exact even_window_kernel_bound _ _ _ (by linarith) hH hzero
    rw [hPform]
    calc
      _ ≤ ∫ t in U, ‖(starRingEnd ℂ) (F t) * (∑ j ∈ W, phase (2 * (j : ℝ) * (t - α)))‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ t in U, 2 * (‖f t‖ * (‖g t‖ * k t)) := by
        have hi : IntegrableOn (fun t => (starRingEnd ℂ) (F t) *
            (∑ j ∈ W, phase (2 * (j : ℝ) * (t - α)))) U := hInt (by fun_prop)
        apply integral_mono_ae hi.norm (hprod.const_mul 2)
        filter_upwards [hEdge] with t ht
        rw [norm_mul, Complex.norm_conj, show ‖F t‖ = ‖f t‖ * ‖g t‖ from norm_mul _ _]
        calc
          _ ≤ _ * (2 * k t) := mul_le_mul_of_nonneg_left ht (by positivity)
          _ = _ := by ring
      _ ≤ 2 * (Real.sqrt L * M) := by
        rw [integral_const_mul]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine (Split398aMajor.cs_set (hInt (hf.norm.pow 2)) hkerSq hprod).trans ?_
        refine mul_le_mul (Real.sqrt_le_sqrt hfSq) ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        have he : (∫ t in U, (‖g t‖ * k t) ^ 2) = weightedS2 N Y ε A α := by
          simp only [weightedS2, U, g, k, H, mul_pow]
        rw [he, ← Real.sqrt_sq hM]
        exact Real.sqrt_le_sqrt (hWeighted α)
      _ = _ := by ring
  have hUse : (∑ k ∈ W, ‖coeff k‖ ^ 2) ≤ (2 * Real.sqrt L * M) * L := by
    calc
      _ = ‖∫ α in U, F α * P α‖ := by
        rw [← hsum, Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
      _ ≤ ∫ α in U, ‖F α * P α‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ α in U, (2 * Real.sqrt L * M) * ‖F α‖ := by
        apply integral_mono ((hInt (hF.mul hP)).norm) ((hInt hF.norm).const_mul _)
        intro α
        change ‖F α * P α‖ ≤ (2 * Real.sqrt L * M) * ‖F α‖
        rw [norm_mul, mul_comm ‖F α‖]
        exact mul_le_mul_of_nonneg_right (hPbd α) (norm_nonneg _)
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hfg (by positivity)
  have he : L ^ (3 / 2 : ℝ) = L * Real.sqrt L := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    by_cases hL0 : L = 0
    · rw [hL0, zero_mul]
      exact Real.zero_rpow (by norm_num)
    · rw [Real.rpow_add (lt_of_le_of_ne hL (Ne.symm hL0)), Real.rpow_one]
  change (∑ k ∈ W, ‖coeff k‖ ^ 2) ≤ 2 * L ^ (3 / 2 : ℝ) * M
  rw [he]
  exact hUse.trans_eq (by ring)

end LeanLab.Halupczok2012.Split398aMinor

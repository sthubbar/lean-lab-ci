import LeanLab.ChirreHagen2025.SelbergPolynomial
import LeanLab.ChirreHagen2025.DecompJ611
import LeanLab.ChirreHagen2025.PrimePowers272
import LeanLab.ChirreHagen2025.FinitePrimePowers272
import LeanLab.ChirreHagen2025.Decomp377c

/-!
P0075 page 5 display 2.9. The cited mean value proof is Proposition 2.11
on pages 102 and 103 of Dona, Helfgott and Zuniga Alterman.
https://doi.org/10.5802/jtnb.1194
AI wrote this Lean code. Goldbach is open.
-/
namespace LeanLab.ChirreHagen2025.Decomp429c
open MeasureTheory ArithmeticFunction Decomp377a
open scoped Matrix Matrix.Norms.L2Operator

/-- P0075 page 5, the two finite coefficient moments after the mean value step. -/
noncomputable def coefficientMoment (T : ℝ) (k : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊T⌋₊, (vonMangoldt n * selbergWeight T n) ^ 2 / (n : ℝ) ^ k

/-- P0075 page 4, the smoothing weight lies between zero and one. -/
theorem selberg_weight_bounds (T : ℝ) (n : ℕ) (hn : 1 ≤ n) (hnT : (n : ℝ) ≤ T) :
    0 ≤ selbergWeight T n ∧ selbergWeight T n ≤ 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hT0 : 0 < T := hn0.trans_le hnT
  unfold selbergWeight
  split_ifs with h
  · norm_num
  · have hlog0 : 0 ≤ Real.log (T / (n : ℝ)) := by
      apply Real.log_nonneg
      exact (le_div_iff₀ hn0).mpr (by simpa using hnT)
    have hnlt : T / Real.exp (2 * 1.278) < (n : ℝ) := lt_of_not_ge h
    have hr : T / (n : ℝ) ≤ Real.exp (2 * 1.278) := by
      apply (div_le_iff₀ hn0).mpr
      have hh := (div_lt_iff₀ (Real.exp_pos (2 * 1.278))).mp hnlt
      linarith
    constructor
    · positivity
    · apply (div_le_one (by norm_num : (0 : ℝ) < 2 * 1.278)).mpr
      exact (Real.log_le_iff_le_exp (by positivity)).mpr hr

/-- P0075 page 5, discarding the weight bounds either finite coefficient moment. -/
theorem coefficientMoment_le (T : ℝ) (k : ℕ) (hT : 0 ≤ T) :
    coefficientMoment T k ≤
      ∑ n ∈ Finset.Icc 1 ⌊T⌋₊, vonMangoldt n ^ 2 / (n : ℝ) ^ k := by
  unfold coefficientMoment
  apply Finset.sum_le_sum
  intro n hn
  have hn' := Finset.mem_Icc.mp hn
  have hnT : (n : ℝ) ≤ T := (by exact_mod_cast hn'.2 : (n : ℝ) ≤ ⌊T⌋₊).trans (Nat.floor_le hT)
  have hw := selberg_weight_bounds T n hn'.1 hnT
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hw2 := pow_le_pow_left₀ hw.1 hw.2 2
  rw [mul_pow]
  nlinarith [sq_nonneg (vonMangoldt n)]

/-- P0075 page 5, the first coefficient moment uses only the stated Appendix bound.
CONDITIONAL ON the supplied Lemma A.2 input. -/
theorem first_moment_of (hA2 : Additional122.lemmaA2) (hRH : RiemannHypothesis)
    (T : ℝ) (hT : 4 * 10 ^ 13 ≤ T) :
    coefficientMoment T 1 ≤ Real.log T ^ 2 / 2 + 6 := by
  have h := coefficientMoment_le T 1 (by linarith)
  simp only [pow_one] at h
  exact h.trans ((hA2 hRH T (by linarith)).trans (by linarith))

/-- P0075 page 5, the second coefficient moment is a finite part of Appendix A.1.
CONDITIONAL ON the supplied numerical bound in Lemma A.1 part 2. -/
theorem second_moment_of (hA1 : Additional122.lemmaA1_part2) (T : ℝ) (hT : 0 ≤ T) :
    coefficientMoment T 2 ≤ 0.8053 := by
  let f : ℕ → ℝ := fun n => vonMangoldt n ^ 2 / (n : ℝ) ^ 2
  have hf : Summable f := by
    apply (summable_nat_add_iff 1).mp
    simpa [f, Nat.cast_add, Nat.cast_one] using hA1.1
  have hsum : (∑' n : ℕ, f n) < 0.8053 := by
    rw [hf.tsum_eq_zero_add]
    simpa [f, Nat.cast_add, Nat.cast_one] using hA1.2
  exact (coefficientMoment_le T 2 hT).trans
    ((hf.sum_le_tsum (Finset.Icc 1 ⌊T⌋₊) (fun n hn => by dsimp [f]; positivity)).trans hsum.le)

/-! Private helper lemmas for the mean value leaf. Names carry the chat tag `q4k7`. -/

private lemma log_gap_pos_q4k7 (n : ℕ) (hn : 1 ≤ n) :
    0 < Real.log (1 + (n : ℝ)⁻¹) := by
  apply Real.log_pos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hn0
  linarith

private lemma log_gap_shift_q4k7 (n : ℕ) (hn : 1 ≤ n) :
    Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) =
      Real.log (1 + (n : ℝ)⁻¹) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [← Real.log_div (by positivity) hn0.ne']
  congr 1
  field_simp [hn0.ne']

private lemma log_gap_le_inv_q4k7 (n : ℕ) (hn : 1 ≤ n) :
    Real.log (1 + (n : ℝ)⁻¹) ≤ (n : ℝ)⁻¹ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx : 0 < 1 + (n : ℝ)⁻¹ := by positivity
  have h := Real.log_le_sub_one_of_pos hx
  linarith

private lemma log_ge_two_mul_sub_div_add_q4k7 (x : ℝ) (hx : 1 ≤ x) :
    2 * (x - 1) / (x + 1) ≤ Real.log x := by
  let f : ℝ → ℝ := fun t => Real.log t - 2 * (t - 1) / (t + 1)
  have hderiv : ∀ t : ℝ, 1 ≤ t →
      HasDerivAt f ((t - 1) ^ 2 / (t * (t + 1) ^ 2)) t := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have ht1 : t + 1 ≠ 0 := by linarith
    have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
    have hnum : HasDerivAt (fun u : ℝ => 2 * (u - 1)) 2 t := by
      simpa using ((hasDerivAt_id t).sub_const (1 : ℝ)).const_mul (2 : ℝ)
    have hden : HasDerivAt (fun u : ℝ => u + 1) 1 t := by
      simpa using (hasDerivAt_id t).add_const (1 : ℝ)
    have hrat : HasDerivAt (fun u : ℝ => 2 * (u - 1) / (u + 1))
        (4 / (t + 1) ^ 2) t := by
      have := hnum.div hden ht1
      convert this using 1
      field_simp [ht1] <;> ring
    have hsub := hlog.sub hrat
    convert hsub using 1
    field_simp [ht0.ne', ht1] <;> ring
  have hcont : ContinuousOn f (Set.Ici (1 : ℝ)) := by
    dsimp only [f]
    have hlogcont : ContinuousOn (fun t : ℝ => Real.log t) (Set.Ici (1 : ℝ)) :=
      continuousOn_id.log (fun t ht => by
        have h1 : (1 : ℝ) ≤ t := Set.mem_Ici.mp ht
        exact ne_of_gt (show (0 : ℝ) < t by linarith))
    have hratcont : ContinuousOn (fun t : ℝ => 2 * (t - 1) / (t + 1)) (Set.Ici (1 : ℝ)) := by
      apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro t ht
      have h1 := Set.mem_Ici.mp ht
      linarith
    exact hlogcont.sub hratcont
  have hdiff : DifferentiableOn ℝ f (interior (Set.Ici (1 : ℝ))) := by
    intro t ht
    have ht1 : 1 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
    exact (hderiv t ht1).differentiableAt.differentiableWithinAt
  have hderiv_nonneg : ∀ t ∈ interior (Set.Ici (1 : ℝ)), 0 ≤ deriv f t := by
    intro t ht
    have ht1 : 1 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
    rw [(hderiv t ht1).deriv]
    positivity
  have hmono : MonotoneOn f (Set.Ici (1 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici (1 : ℝ)) hcont hdiff hderiv_nonneg
  have hf1 : f 1 = 0 := by simp [f]
  have hle := hmono (by simp : (1 : ℝ) ∈ Set.Ici (1 : ℝ)) hx hx
  rw [hf1] at hle
  dsimp only [f] at hle
  linarith

private lemma inv_log_gap_le_linear_q4k7 (n : ℕ) (hn : 1 ≤ n) :
    (Real.log (1 + (n : ℝ)⁻¹))⁻¹ ≤ (n : ℝ) + 1 / 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx : (1 : ℝ) ≤ 1 + (n : ℝ)⁻¹ := by
    have : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hn0
    linarith
  have hlog := log_ge_two_mul_sub_div_add_q4k7 (1 + (n : ℝ)⁻¹) hx
  have heq : 2 * (1 + (n : ℝ)⁻¹ - 1) / (1 + (n : ℝ)⁻¹ + 1) =
      2 / (2 * (n : ℝ) + 1) := by
    field_simp [hn0.ne'] <;> ring
  rw [heq] at hlog
  have hpos := log_gap_pos_q4k7 n hn
  have hden : 0 < 2 * (n : ℝ) + 1 := by positivity
  have hmul : (1 : ℝ) ≤ ((n : ℝ) + 1 / 2) * Real.log (1 + (n : ℝ)⁻¹) := by
    have := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1 / 2)
    have heq2 : ((n : ℝ) + 1 / 2) * (2 / (2 * (n : ℝ) + 1)) = 1 := by
      field_simp [hden.ne']
    rwa [heq2] at this
  exact (inv_le_iff_one_le_mul₀ hpos).mpr hmul

private lemma inv_sum_le_half_q4k7 (i : ℕ) (hi : 2 ≤ i) :
    (∑ m ∈ Finset.Icc 1 (i - 1), ((m : ℝ)⁻¹)) ≤ (i : ℝ) / 2 := by
  induction i, hi using Nat.le_induction with
  | base =>
      norm_num
  | succ i hi ih =>
      have hsum : (∑ m ∈ Finset.Icc 1 ((i + 1) - 1), ((m : ℝ)⁻¹)) =
          (∑ m ∈ Finset.Icc 1 (i - 1), ((m : ℝ)⁻¹)) + (i : ℝ)⁻¹ := by
        have hle : 1 ≤ i := by omega
        have hsub : (i + 1) - 1 = i := by omega
        rw [hsub]
        have := Finset.sum_Icc_succ_top (a := 1) (b := i - 1) (by omega : 1 ≤ (i - 1) + 1)
          (fun m : ℕ => ((m : ℝ)⁻¹))
        have hb : (i - 1) + 1 = i := by omega
        simpa [hb] using this
      rw [hsum]
      have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
      have hi2 : (2 : ℝ) ≤ i := by exact_mod_cast hi
      have hstep : (i : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [one_div]
        exact inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by linarith)
      calc
        (∑ m ∈ Finset.Icc 1 (i - 1), ((m : ℝ)⁻¹)) + (i : ℝ)⁻¹
            ≤ (i : ℝ) / 2 + 1 / 2 := add_le_add ih hstep
        _ = ((i + 1 : ℕ) : ℝ) / 2 := by push_cast; ring

private lemma log_gap_ge_abs_log_q4k7 {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hne : r ≠ s) :
    Real.log (1 + (r : ℝ)⁻¹) ≤ |Real.log (r : ℝ) - Real.log (s : ℝ)| := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- r < s
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
    have habs : |Real.log (r : ℝ) - Real.log (s : ℝ)| =
        Real.log ((s : ℝ) / (r : ℝ)) := by
      rw [Real.log_div hs0.ne' hr0.ne']
      have hmono : Real.log (r : ℝ) ≤ Real.log (s : ℝ) :=
        Real.log_le_log hr0 (by exact_mod_cast hlt.le)
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [habs]
    have hle : (1 : ℝ) + (r : ℝ)⁻¹ ≤ (s : ℝ) / (r : ℝ) := by
      rw [le_div_iff₀ hr0]
      have hs_le : (r : ℝ) + 1 ≤ (s : ℝ) := by
        exact_mod_cast (show r + 1 ≤ s by omega)
      have hmul : ((1 : ℝ) + (r : ℝ)⁻¹) * (r : ℝ) = (r : ℝ) + 1 := by
        field_simp [hr0.ne']
      rw [hmul]
      exact hs_le
    exact Real.log_le_log (by positivity) hle
  · -- s < r
    have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have habs : |Real.log (r : ℝ) - Real.log (s : ℝ)| =
        Real.log ((r : ℝ) / (s : ℝ)) := by
      rw [Real.log_div hr0.ne' hs0.ne']
      have hmono : Real.log (s : ℝ) ≤ Real.log (r : ℝ) :=
        Real.log_le_log hs0 (by exact_mod_cast hgt.le)
      rw [abs_of_nonneg (by linarith)]
    rw [habs]
    have hle : (1 : ℝ) + (r : ℝ)⁻¹ ≤ (r : ℝ) / (s : ℝ) := by
      rw [le_div_iff₀ hs0]
      have hsr1 : (s : ℝ) + 1 ≤ (r : ℝ) := by
        exact_mod_cast (show s + 1 ≤ r by omega)
      have hrdiv : (s : ℝ) / (r : ℝ) ≤ 1 := by
        rw [div_le_one hr0]
        exact_mod_cast hgt.le
      have hmul : ((1 : ℝ) + (r : ℝ)⁻¹) * (s : ℝ) = (s : ℝ) + (s : ℝ) / (r : ℝ) := by
        field_simp [hr0.ne']
      rw [hmul]
      linarith
    exact Real.log_le_log (by positivity) hle

private lemma log_gap_antitone_q4k7 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.log (1 + y⁻¹) ≤ Real.log (1 + x⁻¹) := by
  have hy0 : 0 < y := hx.trans_le hxy
  apply Real.log_le_log (by positivity)
  have : y⁻¹ ≤ x⁻¹ := inv_anti₀ hx hxy
  linarith

private lemma majorant_integrand_antitone_q4k7 {i x y : ℝ} (hi : 0 < i)
    (hx : i < x) (hxy : x ≤ y) :
    (1 : ℝ) / (y * (Real.log (y / i)) ^ 2) ≤
      (1 : ℝ) / (x * (Real.log (x / i)) ^ 2) := by
  have hx0 : 0 < x := hi.trans hx
  have hy0 : 0 < y := hx0.trans_le hxy
  have hlx : 0 < Real.log (x / i) := by
    apply Real.log_pos
    rw [one_lt_div hi]
    exact hx
  have hly : 0 ≤ Real.log (y / i) := by
    apply Real.log_nonneg
    rw [one_le_div hi]
    exact hx.le.trans hxy
  have hxle : Real.log (x / i) ≤ Real.log (y / i) := by
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff_of_pos_right hi]
    exact hxy
  have hsq : (Real.log (x / i)) ^ 2 ≤ (Real.log (y / i)) ^ 2 :=
    pow_le_pow_left₀ hlx.le hxle 2
  have hprod : x * (Real.log (x / i)) ^ 2 ≤ y * (Real.log (y / i)) ^ 2 := by
    calc
      x * (Real.log (x / i)) ^ 2 ≤ y * (Real.log (x / i)) ^ 2 :=
        mul_le_mul_of_nonneg_right hxy (sq_nonneg _)
      _ ≤ y * (Real.log (y / i)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hy0.le
  exact one_div_le_one_div_of_le (mul_pos hx0 (pow_pos hlx 2)) hprod

private lemma hasDerivAt_neg_inv_log_ratio_q4k7 {i x : ℝ} (hi : 0 < i) (hx : i < x) :
    HasDerivAt (fun y : ℝ => -(Real.log (y / i))⁻¹)
      (1 / (x * (Real.log (x / i)) ^ 2)) x := by
  have hx0 : 0 < x := hi.trans hx
  have hdiv : HasDerivAt (fun y : ℝ => y / i) (1 / i) x := by
    simpa using (hasDerivAt_id x).div_const i
  have hlog0 : HasDerivAt (fun y : ℝ => Real.log (y / i))
      ((x / i)⁻¹ * (1 / i)) x := by
    have hcomp : HasDerivAt (Real.log ∘ fun y : ℝ => y / i)
        ((x / i)⁻¹ * (1 / i)) x :=
      (Real.hasDerivAt_log (div_ne_zero hx0.ne' hi.ne')).comp x hdiv
    simpa only [Function.comp_def] using hcomp
  have hlog : HasDerivAt (fun y : ℝ => Real.log (y / i)) (1 / x) x := by
    convert hlog0 using 1
    field_simp [hx0.ne', hi.ne']
  have hne : Real.log (x / i) ≠ 0 := by
    apply ne_of_gt
    apply Real.log_pos
    rw [one_lt_div hi]
    exact hx
  have hinv : HasDerivAt (fun y : ℝ => (Real.log (y / i))⁻¹)
      (-(1 / x) / (Real.log (x / i)) ^ 2) x :=
    hlog.inv hne
  have hneg := hinv.neg
  convert hneg using 1
  field_simp [hx0.ne']

private lemma log_gap_term_le_majorant_q4k7 {i m : ℕ} (hi : 1 ≤ i) (hm : i + 1 ≤ m) :
    Real.log (1 + (m : ℝ)⁻¹) / (Real.log (m : ℝ) - Real.log (i : ℝ)) ^ 2 ≤
      (1 : ℝ) / ((m : ℝ) * (Real.log ((m : ℝ) / (i : ℝ))) ^ 2) := by
  have hi0 : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlogeq : Real.log (m : ℝ) - Real.log (i : ℝ) =
      Real.log ((m : ℝ) / (i : ℝ)) := by
    rw [Real.log_div hm0.ne' hi0.ne']
  have hlogpos : 0 < Real.log ((m : ℝ) / (i : ℝ)) := by
    apply Real.log_pos
    rw [one_lt_div hi0]
    exact_mod_cast (show i < m by omega)
  rw [hlogeq]
  have hle := log_gap_le_inv_q4k7 m hm1
  have hsq : 0 < (Real.log ((m : ℝ) / (i : ℝ))) ^ 2 := pow_pos hlogpos 2
  calc
    Real.log (1 + (m : ℝ)⁻¹) / (Real.log ((m : ℝ) / (i : ℝ))) ^ 2
        ≤ (m : ℝ)⁻¹ / (Real.log ((m : ℝ) / (i : ℝ))) ^ 2 := by
          exact div_le_div_of_nonneg_right hle hsq.le
    _ = (1 : ℝ) / ((m : ℝ) * (Real.log ((m : ℝ) / (i : ℝ))) ^ 2) := by
          field_simp [hm0.ne']

private lemma majorant_step_q4k7 {i m : ℕ} (hi : 1 ≤ i) (hm : i + 2 ≤ m) :
    (1 : ℝ) / ((m : ℝ) * (Real.log ((m : ℝ) / (i : ℝ))) ^ 2) ≤
      (Real.log (((m : ℝ) - 1) / (i : ℝ)))⁻¹ -
        (Real.log ((m : ℝ) / (i : ℝ)))⁻¹ := by
  have hi0 : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have hm0 : (0 : ℝ) < m := by linarith
  have ha : (i : ℝ) < (m : ℝ) - 1 := by
    have hmreal : (i : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hab : (m : ℝ) - 1 < (m : ℝ) := by linarith
  let F : ℝ → ℝ := fun x => -(Real.log (x / (i : ℝ)))⁻¹
  have hderiv : ∀ x ∈ Set.Ioo ((m : ℝ) - 1) (m : ℝ),
      HasDerivAt F (1 / (x * (Real.log (x / (i : ℝ))) ^ 2)) x := by
    intro x hx
    exact hasDerivAt_neg_inv_log_ratio_q4k7 hi0 (lt_trans ha hx.1)
  have hcont : ContinuousOn F (Set.Icc ((m : ℝ) - 1) (m : ℝ)) := by
    intro x hx
    have hxgt : (i : ℝ) < x := lt_of_lt_of_le ha hx.1
    exact (hasDerivAt_neg_inv_log_ratio_q4k7 hi0 hxgt).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hcval⟩ := exists_hasDerivAt_eq_slope
    (f := F) (f' := fun x : ℝ => 1 / (x * (Real.log (x / (i : ℝ))) ^ 2))
    hab hcont hderiv
  have hba : (m : ℝ) - ((m : ℝ) - 1) = 1 := by ring
  rw [hba, div_one] at hcval
  have hanti : (1 : ℝ) / ((m : ℝ) * (Real.log ((m : ℝ) / (i : ℝ))) ^ 2) ≤
      1 / (c * (Real.log (c / (i : ℝ))) ^ 2) :=
    majorant_integrand_antitone_q4k7 hi0 (lt_trans ha hc.1) hc.2.le
  calc
    (1 : ℝ) / ((m : ℝ) * (Real.log ((m : ℝ) / (i : ℝ))) ^ 2)
        ≤ 1 / (c * (Real.log (c / (i : ℝ))) ^ 2) := hanti
    _ = F (m : ℝ) - F ((m : ℝ) - 1) := by
      have := hcval
      dsimp only [F]
      linarith
    _ = (Real.log (((m : ℝ) - 1) / (i : ℝ)))⁻¹ -
        (Real.log ((m : ℝ) / (i : ℝ)))⁻¹ := by
      dsimp only [F]
      ring

private lemma right_spacing_sum_bound_q4k7 (N i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) :
    (∑ m ∈ Finset.Icc (i + 1) N,
      Real.log (1 + (m : ℝ)⁻¹) / (Real.log (m : ℝ) - Real.log (i : ℝ)) ^ 2)
      ≤ 2 / Real.log (1 + (i : ℝ)⁻¹) := by
  have hi0 : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have hδpos := log_gap_pos_q4k7 i hi
  by_cases hN : i + 1 ≤ N
  · let h : ℕ → ℝ := fun m =>
      (1 : ℝ) / ((m : ℝ) * (Real.log ((m : ℝ) / (i : ℝ))) ^ 2)
    let F : ℕ → ℝ := fun n => -(Real.log ((n : ℝ) / (i : ℝ)))⁻¹
    have hterm : ∀ m ∈ Finset.Icc (i + 1) N,
        Real.log (1 + (m : ℝ)⁻¹) / (Real.log (m : ℝ) - Real.log (i : ℝ)) ^ 2 ≤ h m := by
      intro m hm
      have hmi : i + 1 ≤ m := (Finset.mem_Icc.mp hm).1
      exact log_gap_term_le_majorant_q4k7 hi hmi
    have hsum_le : (∑ m ∈ Finset.Icc (i + 1) N,
        Real.log (1 + (m : ℝ)⁻¹) / (Real.log (m : ℝ) - Real.log (i : ℝ)) ^ 2) ≤
        ∑ m ∈ Finset.Icc (i + 1) N, h m :=
      Finset.sum_le_sum hterm
    have hsum_bound : ∀ M : ℕ, i + 1 ≤ M →
        (∑ m ∈ Finset.Icc (i + 1) M, h m) ≤ h (i + 1) + F M - F (i + 1) := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ M hM ih =>
          have hsum1 : (∑ m ∈ Finset.Icc (i + 1) (M + 1), h m) =
              (∑ m ∈ Finset.Icc (i + 1) M, h m) + h (M + 1) := by
            rw [Finset.sum_Icc_succ_top (by omega : i + 1 ≤ M + 1) h]
          rw [hsum1]
          have hstep : h (M + 1) ≤ F (M + 1) - F M := by
            have hm : i + 2 ≤ M + 1 := by omega
            have hms := majorant_step_q4k7 hi hm
            have hcast : (((M + 1 : ℕ) : ℝ) - 1) = (M : ℝ) := by push_cast; ring
            have hF : F (M + 1) - F M =
                (Real.log ((((M + 1 : ℕ) : ℝ) - 1) / (i : ℝ)))⁻¹ -
                  (Real.log ((((M + 1 : ℕ) : ℝ)) / (i : ℝ)))⁻¹ := by
              dsimp only [F]
              rw [hcast]
              ring
            rw [hF]
            dsimp only [h]
            exact hms
          calc
            (∑ m ∈ Finset.Icc (i + 1) M, h m) + h (M + 1)
                ≤ (h (i + 1) + F M - F (i + 1)) + (F (M + 1) - F M) :=
                  add_le_add ih hstep
            _ = h (i + 1) + F (M + 1) - F (i + 1) := by ring
    have hbig := (hsum_le).trans (hsum_bound N hN)
    have hF1 : F (i + 1) = -(Real.log (1 + (i : ℝ)⁻¹))⁻¹ := by
      dsimp only [F]
      have harg : (((i + 1 : ℕ) : ℝ) / (i : ℝ)) = 1 + (i : ℝ)⁻¹ := by
        rw [Nat.cast_add, Nat.cast_one]
        field_simp [hi0.ne']
      rw [harg]
    have hlogNpos : 0 < Real.log ((N : ℝ) / (i : ℝ)) := by
      apply Real.log_pos
      rw [one_lt_div hi0]
      exact_mod_cast (show i < N by omega)
    have hFN_nonpos : F N ≤ 0 := by
      dsimp only [F]
      have hpos : 0 < (Real.log ((N : ℝ) / (i : ℝ)))⁻¹ := inv_pos.mpr hlogNpos
      linarith
    have hfirst : h (i + 1) ≤ (Real.log (1 + (i : ℝ)⁻¹))⁻¹ := by
      dsimp only [h]
      have hlogeq : Real.log (((i + 1 : ℕ) : ℝ) / (i : ℝ)) =
          Real.log (1 + (i : ℝ)⁻¹) := by
        congr 1
        rw [Nat.cast_add, Nat.cast_one]
        field_simp [hi0.ne']
      rw [hlogeq]
      have hge : 1 / ((i : ℝ) + 1) ≤ Real.log (1 + (i : ℝ)⁻¹) := by
        have hx : (1 : ℝ) ≤ 1 + (i : ℝ)⁻¹ := by
          have hi_inv_nonneg : (0 : ℝ) ≤ (i : ℝ)⁻¹ := inv_nonneg.mpr hi0.le
          linarith
        have hlog := log_ge_two_mul_sub_div_add_q4k7 (1 + (i : ℝ)⁻¹) hx
        have heq : 2 * (1 + (i : ℝ)⁻¹ - 1) / (1 + (i : ℝ)⁻¹ + 1) =
            2 / (2 * (i : ℝ) + 1) := by
          field_simp [hi0.ne']; ring
        rw [heq] at hlog
        have hle2 : (1 : ℝ) / ((i : ℝ) + 1) ≤ 2 / (2 * (i : ℝ) + 1) := by
          field_simp [hi0.ne']
          nlinarith [show (1 : ℝ) ≤ i by exact_mod_cast hi]
        exact hle2.trans hlog
      have hmul : (1 : ℝ) ≤ ((i : ℝ) + 1) * Real.log (1 + (i : ℝ)⁻¹) := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < (i : ℝ) + 1)).mp hge
        linarith
      have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hdenpos : 0 < ((i : ℝ) + 1) * (Real.log (1 + (i : ℝ)⁻¹)) ^ 2 := by
        have : 0 < (Real.log (1 + (i : ℝ)⁻¹)) ^ 2 := pow_pos hδpos 2
        positivity
      calc
        (1 : ℝ) / (((i : ℝ) + 1) * (Real.log (1 + (i : ℝ)⁻¹)) ^ 2)
            ≤ (((i : ℝ) + 1) * Real.log (1 + (i : ℝ)⁻¹)) /
                (((i : ℝ) + 1) * (Real.log (1 + (i : ℝ)⁻¹)) ^ 2) :=
              div_le_div_of_nonneg_right hmul hdenpos.le
        _ = (Real.log (1 + (i : ℝ)⁻¹))⁻¹ := by
              field_simp [hδpos.ne']
    have hFbound : F N - F (i + 1) ≤ (Real.log (1 + (i : ℝ)⁻¹))⁻¹ := by
      rw [hF1]
      linarith
    calc
      (∑ m ∈ Finset.Icc (i + 1) N,
          Real.log (1 + (m : ℝ)⁻¹) / (Real.log (m : ℝ) - Real.log (i : ℝ)) ^ 2)
          ≤ (∑ m ∈ Finset.Icc (i + 1) N, h m) := hsum_le
      _ ≤ h (i + 1) + F N - F (i + 1) := hsum_bound N hN
      _ ≤ (Real.log (1 + (i : ℝ)⁻¹))⁻¹ + (Real.log (1 + (i : ℝ)⁻¹))⁻¹ := by
          linarith [hfirst, hFbound]
      _ = 2 / Real.log (1 + (i : ℝ)⁻¹) := by
          field_simp [hδpos.ne']; ring
  · have hempty : Finset.Icc (i + 1) N = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    rw [hempty]
    simp only [Finset.sum_empty]
    exact div_nonneg (by norm_num) hδpos.le

private lemma partial_zeta_two_q4k7 (n : ℕ) :
    (∑ m ∈ Finset.Icc 1 n, ((m : ℝ)⁻¹) ^ 2) ≤ Real.pi ^ 2 / 6 := by
  have hsum : Summable (fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ 2) := hasSum_zeta_two.summable
  have h := hsum.sum_le_tsum (Finset.Icc 1 n) (fun m hm => by positivity)
  rw [hasSum_zeta_two.tsum_eq] at h
  refine le_trans ?_ h
  apply Finset.sum_le_sum
  intro m hm
  rw [inv_pow, one_div]

private lemma sum_Icc_reflect_q4k7 (i : ℕ) (hi : 1 ≤ i) (f : ℕ → ℝ) :
    (∑ m ∈ Finset.Icc 1 (i - 1), f (i - m)) =
      ∑ m ∈ Finset.Icc 1 (i - 1), f m := by
  refine Finset.sum_bij (fun m _ => i - m) ?_ ?_ ?_ ?_
  · intro m hm
    have hm' := Finset.mem_Icc.mp hm
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro m1 hm1 m2 hm2 heq
    have h1 := (Finset.mem_Icc.mp hm1).2
    have h2 := (Finset.mem_Icc.mp hm2).2
    omega
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    refine ⟨i - k, ?_, by omega⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro m hm
    rfl

private lemma sum_inv_sub_reflect_q4k7 (i : ℕ) (hi : 1 ≤ i) :
    (∑ m ∈ Finset.Icc 1 (i - 1), (((i : ℝ) - (m : ℝ))⁻¹)) =
      ∑ m ∈ Finset.Icc 1 (i - 1), ((m : ℝ)⁻¹) := by
  have h := sum_Icc_reflect_q4k7 i hi (fun m : ℕ => (m : ℝ)⁻¹)
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro m hm
  have hmle : m ≤ i := by have := (Finset.mem_Icc.mp hm).2; omega
  rw [← Nat.cast_sub hmle]

private lemma sum_inv_sq_sub_reflect_q4k7 (i : ℕ) (hi : 1 ≤ i) :
    (∑ m ∈ Finset.Icc 1 (i - 1), (((i : ℝ) - (m : ℝ))⁻¹) ^ 2) =
      ∑ m ∈ Finset.Icc 1 (i - 1), ((m : ℝ)⁻¹) ^ 2 := by
  have h := sum_Icc_reflect_q4k7 i hi (fun m : ℕ => ((m : ℝ)⁻¹) ^ 2)
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro m hm
  have hmle : m ≤ i := by have := (Finset.mem_Icc.mp hm).2; omega
  rw [← Nat.cast_sub hmle]

private lemma left_spacing_term_le_q4k7 {i m : ℕ} (hi : 2 ≤ i)
    (hm : m ∈ Finset.Icc 1 (i - 1)) :
    Real.log (1 + (m : ℝ)⁻¹) / (Real.log (i : ℝ) - Real.log (m : ℝ)) ^ 2 *
      Real.log (1 + (i : ℝ)⁻¹)
    ≤ (i : ℝ) / ((m : ℝ) * ((i : ℝ) - (m : ℝ)) ^ 2) := by
  have hm' := Finset.mem_Icc.mp hm
  have hi1 : 1 ≤ i := by omega
  have hm1 : 1 ≤ m := hm'.1
  have hm_lt_i : m < i := by omega
  have hi0 : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hkpos : (0 : ℝ) < (i : ℝ) - (m : ℝ) := by
    have : (m : ℝ) < (i : ℝ) := by exact_mod_cast hm_lt_i
    linarith
  have hratio : (0 : ℝ) < (i : ℝ) / (m : ℝ) := div_pos hi0 hm0
  have hlogeq : Real.log (i : ℝ) - Real.log (m : ℝ) =
      Real.log ((i : ℝ) / (m : ℝ)) := (Real.log_div hi0.ne' hm0.ne').symm
  have hloglow : ((i : ℝ) - (m : ℝ)) / (i : ℝ) ≤
      Real.log ((i : ℝ) / (m : ℝ)) := by
    have h := Real.one_sub_inv_le_log_of_pos hratio
    have heq : 1 - ((i : ℝ) / (m : ℝ))⁻¹ = ((i : ℝ) - (m : ℝ)) / (i : ℝ) := by
      field_simp [hi0.ne', hm0.ne']
    rwa [heq] at h
  have hlkpos : 0 < ((i : ℝ) - (m : ℝ)) / (i : ℝ) := div_pos hkpos hi0
  have hlogpos : 0 < Real.log ((i : ℝ) / (m : ℝ)) := hlkpos.trans_le hloglow
  have hsq_le : (((i : ℝ) - (m : ℝ)) / (i : ℝ)) ^ 2 ≤
      (Real.log ((i : ℝ) / (m : ℝ))) ^ 2 :=
    pow_le_pow_left₀ hlkpos.le hloglow 2
  have hinvlogsq : (((Real.log ((i : ℝ) / (m : ℝ))) ^ 2))⁻¹ ≤
      ((i : ℝ) / ((i : ℝ) - (m : ℝ))) ^ 2 := by
    have hpos2 : 0 < ((i : ℝ) - (m : ℝ)) / (i : ℝ) := hlkpos
    have h1 := one_div_le_one_div_of_le (pow_pos hpos2 2) hsq_le
    have heq : (1 : ℝ) / (((i : ℝ) - (m : ℝ)) / (i : ℝ)) ^ 2 =
        ((i : ℝ) / ((i : ℝ) - (m : ℝ))) ^ 2 := by
      field_simp [hi0.ne', hkpos.ne']
    exact (by simpa [one_div] using h1.trans_eq heq)
  have hδm := log_gap_le_inv_q4k7 m hm1
  have hδi := log_gap_le_inv_q4k7 i hi1
  rw [hlogeq]
  calc
    Real.log (1 + (m : ℝ)⁻¹) / (Real.log ((i : ℝ) / (m : ℝ))) ^ 2 *
        Real.log (1 + (i : ℝ)⁻¹)
        ≤ ((m : ℝ)⁻¹) / (Real.log ((i : ℝ) / (m : ℝ))) ^ 2 * ((i : ℝ)⁻¹) := by
          have h1 : Real.log (1 + (m : ℝ)⁻¹) /
              (Real.log ((i : ℝ) / (m : ℝ))) ^ 2 ≤
              ((m : ℝ)⁻¹) / (Real.log ((i : ℝ) / (m : ℝ))) ^ 2 :=
            div_le_div_of_nonneg_right hδm (pow_nonneg hlogpos.le 2)
          have hδi_nonneg : 0 ≤ Real.log (1 + (i : ℝ)⁻¹) :=
            (log_gap_pos_q4k7 i hi1).le
          exact mul_le_mul h1 hδi hδi_nonneg
            (div_nonneg (inv_nonneg.mpr hm0.le) (pow_nonneg hlogpos.le 2))
    _ ≤ ((m : ℝ)⁻¹) * (((i : ℝ) / ((i : ℝ) - (m : ℝ))) ^ 2) * ((i : ℝ)⁻¹) := by
          have hBnonneg : 0 ≤ ((m : ℝ)⁻¹) * (((i : ℝ) / ((i : ℝ) - (m : ℝ))) ^ 2) :=
            mul_nonneg (inv_nonneg.mpr hm0.le) (sq_nonneg _)
          have h2 : ((m : ℝ)⁻¹) / (Real.log ((i : ℝ) / (m : ℝ))) ^ 2 ≤
              ((m : ℝ)⁻¹) * (((i : ℝ) / ((i : ℝ) - (m : ℝ))) ^ 2) := by
            rw [div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left hinvlogsq (inv_nonneg.mpr hm0.le)
          exact mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hi0.le)
    _ = (i : ℝ) / ((m : ℝ) * ((i : ℝ) - (m : ℝ)) ^ 2) := by
          field_simp [hi0.ne', hm0.ne', hkpos.ne']

private lemma left_spacing_sum_bound_q4k7 (i : ℕ) (hi : 2 ≤ i) :
    (∑ m ∈ Finset.Icc 1 (i - 1),
      Real.log (1 + (m : ℝ)⁻¹) / (Real.log (i : ℝ) - Real.log (m : ℝ)) ^ 2)
      ≤ (Real.pi ^ 2 / 6 + 1) / Real.log (1 + (i : ℝ)⁻¹) := by
  have hi1 : 1 ≤ i := by omega
  have hi0 : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have hδpos := log_gap_pos_q4k7 i hi1
  rw [le_div_iff₀ hδpos]
  rw [Finset.sum_mul]
  have hterm : ∀ m ∈ Finset.Icc 1 (i - 1),
      (i : ℝ) / ((m : ℝ) * ((i : ℝ) - (m : ℝ)) ^ 2) =
        1 / ((i : ℝ) - (m : ℝ)) ^ 2 +
          (1 / (i : ℝ)) * (1 / ((i : ℝ) - (m : ℝ)) + 1 / (m : ℝ)) := by
    intro m hm
    have hm' := Finset.mem_Icc.mp hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hkpos : (0 : ℝ) < (i : ℝ) - (m : ℝ) := by
      have : (m : ℝ) < (i : ℝ) := by
        exact_mod_cast (show m < i by omega)
      linarith
    field_simp [hi0.ne', hm0.ne', hkpos.ne'] <;> ring
  calc
    (∑ m ∈ Finset.Icc 1 (i - 1),
        Real.log (1 + (m : ℝ)⁻¹) / (Real.log (i : ℝ) - Real.log (m : ℝ)) ^ 2 *
          Real.log (1 + (i : ℝ)⁻¹))
        ≤ ∑ m ∈ Finset.Icc 1 (i - 1),
            (i : ℝ) / ((m : ℝ) * ((i : ℝ) - (m : ℝ)) ^ 2) :=
          Finset.sum_le_sum fun m hm => left_spacing_term_le_q4k7 hi hm
    _ = (∑ m ∈ Finset.Icc 1 (i - 1), 1 / ((i : ℝ) - (m : ℝ)) ^ 2) +
        (1 / (i : ℝ)) *
          ((∑ m ∈ Finset.Icc 1 (i - 1), 1 / ((i : ℝ) - (m : ℝ))) +
            (∑ m ∈ Finset.Icc 1 (i - 1), 1 / (m : ℝ))) := by
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_add_distrib]
    _ ≤ (Real.pi ^ 2 / 6) + (1 / (i : ℝ)) * ((i : ℝ) / 2 + (i : ℝ) / 2) := by
          have hsq : (∑ m ∈ Finset.Icc 1 (i - 1), 1 / ((i : ℝ) - (m : ℝ)) ^ 2) =
              ∑ m ∈ Finset.Icc 1 (i - 1), ((m : ℝ)⁻¹) ^ 2 := by
            have := sum_inv_sq_sub_reflect_q4k7 i hi1
            refine Eq.trans ?_ this
            apply Finset.sum_congr rfl
            intro m hm
            rw [one_div, inv_pow]
          have hlin : (∑ m ∈ Finset.Icc 1 (i - 1), 1 / ((i : ℝ) - (m : ℝ))) =
              ∑ m ∈ Finset.Icc 1 (i - 1), ((m : ℝ)⁻¹) := by
            have := sum_inv_sub_reflect_q4k7 i hi1
            refine Eq.trans ?_ this
            apply Finset.sum_congr rfl
            intro m hm
            rw [one_div]
          have hm_inv : (∑ m ∈ Finset.Icc 1 (i - 1), 1 / (m : ℝ)) =
              ∑ m ∈ Finset.Icc 1 (i - 1), ((m : ℝ)⁻¹) := by
            apply Finset.sum_congr rfl
            intro m hm
            rw [one_div]
          rw [hsq, hlin, hm_inv]
          have hz : (∑ m ∈ Finset.Icc 1 (i - 1), ((m : ℝ)⁻¹) ^ 2) ≤
              Real.pi ^ 2 / 6 := partial_zeta_two_q4k7 (i - 1)
          have hH : (∑ m ∈ Finset.Icc 1 (i - 1), ((m : ℝ)⁻¹)) ≤ (i : ℝ) / 2 :=
            inv_sum_le_half_q4k7 i hi
          have hmul : (1 / (i : ℝ)) *
              ((∑ m ∈ Finset.Icc 1 (i - 1), ((m : ℝ)⁻¹)) +
                (∑ m ∈ Finset.Icc 1 (i - 1), ((m : ℝ)⁻¹))) ≤
              (1 / (i : ℝ)) * ((i : ℝ) / 2 + (i : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left (add_le_add hH hH) (by positivity)
          exact add_le_add hz hmul
    _ = Real.pi ^ 2 / 6 + 1 := by
          field_simp [hi0.ne']
          ring

private lemma sum_Icc_split_q4k7 (N i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) (f : ℕ → ℝ) :
    (∑ m ∈ Finset.Icc 1 N, f m) =
      (∑ m ∈ Finset.Icc 1 (i - 1), f m) + f i +
        (∑ m ∈ Finset.Icc (i + 1) N, f m) := by
  have h1 : Finset.Icc 1 N = Finset.Icc 1 (i - 1) ∪ Finset.Icc i N := by
    ext m
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdis1 : Disjoint (Finset.Icc 1 (i - 1)) (Finset.Icc i N) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_Icc] at hm1 hm2
    omega
  have h2 : Finset.Icc i N = insert i (Finset.Icc (i + 1) N) := by
    ext m
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [h1, Finset.sum_union hdis1, h2, Finset.sum_insert (by simp)]
  ring

private lemma gap_left_row_bound_q4k7 (i : ℕ) (hi : 2 ≤ i) :
    (∑ m ∈ Finset.Icc 1 (i - 1),
      Real.log (1 + (m : ℝ)⁻¹) *
        (Real.log (1 + (m : ℝ)⁻¹) + Real.log (1 + (i : ℝ)⁻¹)) /
        (Real.log (i : ℝ) - Real.log (m : ℝ)) ^ 2)
      ≤ 3 * (Real.pi ^ 2 / 6) + 3 := by
  have hi1 : 1 ≤ i := by omega
  have hi0 : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  let dlt : ℕ → ℝ := fun n => Real.log (1 + (n : ℝ)⁻¹)
  have hterm : ∀ m ∈ Finset.Icc 1 (i - 1),
      dlt m * (dlt m + dlt i) / (Real.log (i : ℝ) - Real.log (m : ℝ)) ^ 2 ≤
        1 / (m : ℝ) ^ 2 + 2 / ((i : ℝ) - (m : ℝ)) ^ 2 +
          (3 / (i : ℝ)) * (1 / ((i : ℝ) - (m : ℝ)) + 1 / (m : ℝ)) := by
    intro m hm
    have hm' := Finset.mem_Icc.mp hm
    have hm1 : 1 ≤ m := hm'.1
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hkpos : (0 : ℝ) < (i : ℝ) - (m : ℝ) := by
      have : (m : ℝ) < (i : ℝ) := by exact_mod_cast (show m < i by omega)
      linarith
    have hratio : (0 : ℝ) < (i : ℝ) / (m : ℝ) := div_pos hi0 hm0
    have hlogeq : Real.log (i : ℝ) - Real.log (m : ℝ) =
        Real.log ((i : ℝ) / (m : ℝ)) := (Real.log_div hi0.ne' hm0.ne').symm
    have hloglow : ((i : ℝ) - (m : ℝ)) / (i : ℝ) ≤
        Real.log ((i : ℝ) / (m : ℝ)) := by
      have h := Real.one_sub_inv_le_log_of_pos hratio
      have heq : 1 - ((i : ℝ) / (m : ℝ))⁻¹ = ((i : ℝ) - (m : ℝ)) / (i : ℝ) := by
        field_simp [hi0.ne', hm0.ne']
      rwa [heq] at h
    have hlkpos : 0 < ((i : ℝ) - (m : ℝ)) / (i : ℝ) := div_pos hkpos hi0
    have hlogpos : 0 < Real.log ((i : ℝ) / (m : ℝ)) := hlkpos.trans_le hloglow
    have hinvlog : (Real.log ((i : ℝ) / (m : ℝ)))⁻¹ ≤
        (i : ℝ) / ((i : ℝ) - (m : ℝ)) := by
      have := (inv_le_inv₀ hlogpos hlkpos).2 hloglow
      convert this using 1
      field_simp [hi0.ne', hkpos.ne']
    have hinvlogsq : (((Real.log ((i : ℝ) / (m : ℝ))) ^ 2))⁻¹ ≤
        ((i : ℝ) / ((i : ℝ) - (m : ℝ))) ^ 2 := by
      have hsq_le : (((i : ℝ) - (m : ℝ)) / (i : ℝ)) ^ 2 ≤
          (Real.log ((i : ℝ) / (m : ℝ))) ^ 2 :=
        pow_le_pow_left₀ hlkpos.le hloglow 2
      have h1 := one_div_le_one_div_of_le (pow_pos hlkpos 2) hsq_le
      have heq : (1 : ℝ) / (((i : ℝ) - (m : ℝ)) / (i : ℝ)) ^ 2 =
          ((i : ℝ) / ((i : ℝ) - (m : ℝ))) ^ 2 := by
        field_simp [hi0.ne', hkpos.ne']
      exact (by simpa [one_div] using h1.trans_eq heq)
    have hdltm : dlt m ≤ (m : ℝ)⁻¹ := log_gap_le_inv_q4k7 m hm1
    have hdlti : dlt i ≤ (i : ℝ)⁻¹ := log_gap_le_inv_q4k7 i hi1
    have hdltm_nonneg : 0 ≤ dlt m := (log_gap_pos_q4k7 m hm1).le
    have hdlti_nonneg : 0 ≤ dlt i := (log_gap_pos_q4k7 i hi1).le
    have hsum_le : dlt m + dlt i ≤ (m : ℝ)⁻¹ + (i : ℝ)⁻¹ := add_le_add hdltm hdlti
    have hnum_le : dlt m * (dlt m + dlt i) ≤
        (m : ℝ)⁻¹ * ((m : ℝ)⁻¹ + (i : ℝ)⁻¹) :=
      mul_le_mul hdltm hsum_le (add_nonneg hdltm_nonneg hdlti_nonneg)
        (inv_nonneg.mpr hm0.le)
    have hnum_nonneg : 0 ≤ dlt m * (dlt m + dlt i) :=
      mul_nonneg hdltm_nonneg (add_nonneg hdltm_nonneg hdlti_nonneg)
    rw [hlogeq]
    calc
      dlt m * (dlt m + dlt i) / (Real.log ((i : ℝ) / (m : ℝ))) ^ 2
          ≤ ((m : ℝ)⁻¹ * ((m : ℝ)⁻¹ + (i : ℝ)⁻¹)) /
              (Real.log ((i : ℝ) / (m : ℝ))) ^ 2 :=
            div_le_div_of_nonneg_right hnum_le (pow_nonneg hlogpos.le 2)
      _ ≤ ((m : ℝ)⁻¹ * ((m : ℝ)⁻¹ + (i : ℝ)⁻¹)) *
            ((i : ℝ) / ((i : ℝ) - (m : ℝ))) ^ 2 := by
            rw [div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left hinvlogsq
              (mul_nonneg (inv_nonneg.mpr hm0.le)
                (add_nonneg (inv_nonneg.mpr hm0.le) (inv_nonneg.mpr hi0.le)))
      _ = 1 / (m : ℝ) ^ 2 + 2 / ((i : ℝ) - (m : ℝ)) ^ 2 +
            (3 / (i : ℝ)) * (1 / ((i : ℝ) - (m : ℝ)) + 1 / (m : ℝ)) := by
            field_simp [hi0.ne', hm0.ne', hkpos.ne'] <;> ring
  calc
    (∑ m ∈ Finset.Icc 1 (i - 1),
      dlt m * (dlt m + dlt i) / (Real.log (i : ℝ) - Real.log (m : ℝ)) ^ 2)
        ≤ ∑ m ∈ Finset.Icc 1 (i - 1),
            (1 / (m : ℝ) ^ 2 + 2 / ((i : ℝ) - (m : ℝ)) ^ 2 +
              (3 / (i : ℝ)) * (1 / ((i : ℝ) - (m : ℝ)) + 1 / (m : ℝ))) :=
          Finset.sum_le_sum hterm
    _ = (∑ m ∈ Finset.Icc 1 (i - 1), 1 / (m : ℝ) ^ 2) +
        2 * (∑ m ∈ Finset.Icc 1 (i - 1), 1 / ((i : ℝ) - (m : ℝ)) ^ 2) +
        (3 / (i : ℝ)) *
          ((∑ m ∈ Finset.Icc 1 (i - 1), 1 / ((i : ℝ) - (m : ℝ))) +
            (∑ m ∈ Finset.Icc 1 (i - 1), 1 / (m : ℝ))) := by
          have h1 : (∑ m ∈ Finset.Icc 1 (i - 1),
              (1 / (m : ℝ) ^ 2 + 2 / ((i : ℝ) - (m : ℝ)) ^ 2 +
                (3 / (i : ℝ)) * (1 / ((i : ℝ) - (m : ℝ)) + 1 / (m : ℝ)))) =
              (∑ m ∈ Finset.Icc 1 (i - 1), 1 / (m : ℝ) ^ 2) +
                (∑ m ∈ Finset.Icc 1 (i - 1), 2 / ((i : ℝ) - (m : ℝ)) ^ 2) +
                (∑ m ∈ Finset.Icc 1 (i - 1),
                  (3 / (i : ℝ)) * (1 / ((i : ℝ) - (m : ℝ)) + 1 / (m : ℝ))) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          have h2 : (∑ m ∈ Finset.Icc 1 (i - 1), 2 / ((i : ℝ) - (m : ℝ)) ^ 2) =
              2 * (∑ m ∈ Finset.Icc 1 (i - 1), 1 / ((i : ℝ) - (m : ℝ)) ^ 2) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro m hm
            ring
          have h3 : (∑ m ∈ Finset.Icc 1 (i - 1),
                (3 / (i : ℝ)) * (1 / ((i : ℝ) - (m : ℝ)) + 1 / (m : ℝ))) =
              (3 / (i : ℝ)) *
                ((∑ m ∈ Finset.Icc 1 (i - 1), 1 / ((i : ℝ) - (m : ℝ))) +
                  (∑ m ∈ Finset.Icc 1 (i - 1), 1 / (m : ℝ))) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
          rw [h1, h2, h3]
    _ ≤ (Real.pi ^ 2 / 6) + 2 * (Real.pi ^ 2 / 6) + (3 / (i : ℝ)) * ((i : ℝ) / 2 + (i : ℝ) / 2) := by
          have hsq1 : (∑ m ∈ Finset.Icc 1 (i - 1), 1 / (m : ℝ) ^ 2) ≤ Real.pi ^ 2 / 6 := by
            have hz := partial_zeta_two_q4k7 (i - 1)
            refine le_trans ?_ hz
            apply Finset.sum_le_sum
            intro m hm
            rw [one_div, inv_pow]
          have hsq2 : (∑ m ∈ Finset.Icc 1 (i - 1), 1 / ((i : ℝ) - (m : ℝ)) ^ 2) ≤
              Real.pi ^ 2 / 6 := by
            have hsq_eq : (∑ m ∈ Finset.Icc 1 (i - 1), 1 / ((i : ℝ) - (m : ℝ)) ^ 2) =
                ∑ m ∈ Finset.Icc 1 (i - 1), ((m : ℝ)⁻¹) ^ 2 := by
              have := sum_inv_sq_sub_reflect_q4k7 i hi1
              refine Eq.trans ?_ this
              apply Finset.sum_congr rfl
              intro m hm
              rw [one_div, inv_pow]
            rw [hsq_eq]
            exact partial_zeta_two_q4k7 (i - 1)
          have hlin2 : (∑ m ∈ Finset.Icc 1 (i - 1), 1 / ((i : ℝ) - (m : ℝ))) ≤ (i : ℝ) / 2 := by
            have hlin_eq : (∑ m ∈ Finset.Icc 1 (i - 1), 1 / ((i : ℝ) - (m : ℝ))) =
                ∑ m ∈ Finset.Icc 1 (i - 1), ((m : ℝ)⁻¹) := by
              have := sum_inv_sub_reflect_q4k7 i hi1
              refine Eq.trans ?_ this
              apply Finset.sum_congr rfl
              intro m hm
              rw [one_div]
            rw [hlin_eq]
            exact inv_sum_le_half_q4k7 i hi
          have hlin1 : (∑ m ∈ Finset.Icc 1 (i - 1), 1 / (m : ℝ)) ≤ (i : ℝ) / 2 := by
            have hlin_eq : (∑ m ∈ Finset.Icc 1 (i - 1), 1 / (m : ℝ)) =
                ∑ m ∈ Finset.Icc 1 (i - 1), ((m : ℝ)⁻¹) := by
              apply Finset.sum_congr rfl
              intro m hm
              rw [one_div]
            rw [hlin_eq]
            exact inv_sum_le_half_q4k7 i hi
          have ha := hsq1
          have hb := mul_le_mul_of_nonneg_left hsq2 (by norm_num : (0:ℝ) ≤ 2)
          have hc := mul_le_mul_of_nonneg_left (add_le_add hlin2 hlin1) (by positivity : (0:ℝ) ≤ 3 / (i : ℝ))
          linarith
    _ = 3 * (Real.pi ^ 2 / 6) + 3 := by
          field_simp [hi0.ne'] <;> ring

private lemma gap_right_row_bound_q4k7 (N i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) :
    (∑ m ∈ Finset.Icc (i + 1) N,
      Real.log (1 + (m : ℝ)⁻¹) *
        (Real.log (1 + (m : ℝ)⁻¹) + Real.log (1 + (i : ℝ)⁻¹)) /
        (Real.log (m : ℝ) - Real.log (i : ℝ)) ^ 2)
      ≤ 4 := by
  have hi0 : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have hδi_pos := log_gap_pos_q4k7 i hi
  have hterm : ∀ m ∈ Finset.Icc (i + 1) N,
      Real.log (1 + (m : ℝ)⁻¹) *
        (Real.log (1 + (m : ℝ)⁻¹) + Real.log (1 + (i : ℝ)⁻¹)) /
        (Real.log (m : ℝ) - Real.log (i : ℝ)) ^ 2 ≤
        2 * Real.log (1 + (i : ℝ)⁻¹) *
          (Real.log (1 + (m : ℝ)⁻¹) / (Real.log (m : ℝ) - Real.log (i : ℝ)) ^ 2) := by
    intro m hm
    have hmi : i + 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hδm_le : Real.log (1 + (m : ℝ)⁻¹) ≤ Real.log (1 + (i : ℝ)⁻¹) :=
      log_gap_antitone_q4k7 hi0 (by exact_mod_cast (show i ≤ m by omega))
    have hδm_pos := log_gap_pos_q4k7 m (by omega)
    have hnum : Real.log (1 + (m : ℝ)⁻¹) *
        (Real.log (1 + (m : ℝ)⁻¹) + Real.log (1 + (i : ℝ)⁻¹)) ≤
        2 * Real.log (1 + (i : ℝ)⁻¹) * Real.log (1 + (m : ℝ)⁻¹) := by
      have : Real.log (1 + (m : ℝ)⁻¹) + Real.log (1 + (i : ℝ)⁻¹) ≤
          2 * Real.log (1 + (i : ℝ)⁻¹) := by linarith
      have := mul_le_mul_of_nonneg_left this hδm_pos.le
      linarith
    have hlogpos : 0 < Real.log (m : ℝ) - Real.log (i : ℝ) := by
      have hlogeq : Real.log (m : ℝ) - Real.log (i : ℝ) = Real.log ((m : ℝ) / (i : ℝ)) :=
        (Real.log_div hm0.ne' hi0.ne').symm
      rw [hlogeq]
      apply Real.log_pos
      rw [one_lt_div hi0]
      exact_mod_cast (show i < m by omega)
    have hdiv : Real.log (1 + (m : ℝ)⁻¹) *
        (Real.log (1 + (m : ℝ)⁻¹) + Real.log (1 + (i : ℝ)⁻¹)) /
        (Real.log (m : ℝ) - Real.log (i : ℝ)) ^ 2 ≤
        2 * Real.log (1 + (i : ℝ)⁻¹) * Real.log (1 + (m : ℝ)⁻¹) /
        (Real.log (m : ℝ) - Real.log (i : ℝ)) ^ 2 :=
      div_le_div_of_nonneg_right hnum (pow_nonneg hlogpos.le 2)
    refine hdiv.trans_eq ?_
    ring
  calc
    (∑ m ∈ Finset.Icc (i + 1) N,
      Real.log (1 + (m : ℝ)⁻¹) *
        (Real.log (1 + (m : ℝ)⁻¹) + Real.log (1 + (i : ℝ)⁻¹)) /
        (Real.log (m : ℝ) - Real.log (i : ℝ)) ^ 2)
        ≤ ∑ m ∈ Finset.Icc (i + 1) N,
            2 * Real.log (1 + (i : ℝ)⁻¹) *
              (Real.log (1 + (m : ℝ)⁻¹) / (Real.log (m : ℝ) - Real.log (i : ℝ)) ^ 2) :=
          Finset.sum_le_sum hterm
    _ = 2 * Real.log (1 + (i : ℝ)⁻¹) *
          (∑ m ∈ Finset.Icc (i + 1) N,
            Real.log (1 + (m : ℝ)⁻¹) / (Real.log (m : ℝ) - Real.log (i : ℝ)) ^ 2) := by
          rw [Finset.mul_sum]
    _ ≤ 2 * Real.log (1 + (i : ℝ)⁻¹) * (2 / Real.log (1 + (i : ℝ)⁻¹)) := by
          have hS := right_spacing_sum_bound_q4k7 N i hi hiN
          exact mul_le_mul_of_nonneg_left hS (by positivity)
    _ = 4 := by
          have hLne : Real.log (1 + (i : ℝ)⁻¹) ≠ 0 := hδi_pos.ne'
          rw [mul_assoc, mul_div_cancel₀ 2 hLne]
          norm_num

private lemma diagonal_erase_row_bound_q4k7 (N i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) :
    Real.log (1 + (i : ℝ)⁻¹) *
      (∑ m ∈ (Finset.Icc 1 N).erase i,
        Real.log (1 + (m : ℝ)⁻¹) / (Real.log (m : ℝ) - Real.log (i : ℝ)) ^ 2)
      ≤ Real.pi ^ 2 / 6 + 3 := by
  have hi0 : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have hδpos := log_gap_pos_q4k7 i hi
  let f : ℕ → ℝ := fun m =>
    Real.log (1 + (m : ℝ)⁻¹) / (Real.log (m : ℝ) - Real.log (i : ℝ)) ^ 2
  have hfi : f i = 0 := by simp [f]
  have hsplit := sum_Icc_split_q4k7 N i hi hiN f
  have herase : (∑ m ∈ Finset.Icc 1 N, f m) =
      ∑ m ∈ (Finset.Icc 1 N).erase i, f m := by
    rw [← Finset.sum_erase_add (Finset.Icc 1 N) f (Finset.mem_Icc.mpr ⟨hi, hiN⟩), hfi,
      add_zero]
  change Real.log (1 + (i : ℝ)⁻¹) * (∑ m ∈ (Finset.Icc 1 N).erase i, f m) ≤ _
  rw [← herase, hsplit, hfi, add_zero]
  rw [mul_add]
  have hleft : Real.log (1 + (i : ℝ)⁻¹) *
      (∑ m ∈ Finset.Icc 1 (i - 1), f m) ≤ Real.pi ^ 2 / 6 + 1 := by
    by_cases hi2 : 2 ≤ i
    · have hlb := left_spacing_sum_bound_q4k7 i hi2
      have hsum_eq : (∑ m ∈ Finset.Icc 1 (i - 1), f m) =
          ∑ m ∈ Finset.Icc 1 (i - 1),
            Real.log (1 + (m : ℝ)⁻¹) /
              (Real.log (i : ℝ) - Real.log (m : ℝ)) ^ 2 := by
        apply Finset.sum_congr rfl
        intro m hm
        dsimp only [f]
        rw [show (Real.log (m : ℝ) - Real.log (i : ℝ)) ^ 2 =
          (Real.log (i : ℝ) - Real.log (m : ℝ)) ^ 2 by ring]
      rw [hsum_eq]
      have hmul := mul_le_mul_of_nonneg_left hlb hδpos.le
      have heq : Real.log (1 + (i : ℝ)⁻¹) *
          ((Real.pi ^ 2 / 6 + 1) / Real.log (1 + (i : ℝ)⁻¹)) = Real.pi ^ 2 / 6 + 1 := by
        exact mul_div_cancel₀ (Real.pi ^ 2 / 6 + 1) hδpos.ne'
      exact hmul.trans_eq heq
    · have hi_eq : i = 1 := by omega
      have hempty : Finset.Icc 1 (i - 1) = ∅ := by
        subst i
        simp
      rw [hempty, Finset.sum_empty, mul_zero]
      have hpi2 : 0 ≤ Real.pi ^ 2 / 6 := by positivity
      linarith
  have hright : Real.log (1 + (i : ℝ)⁻¹) *
      (∑ m ∈ Finset.Icc (i + 1) N, f m) ≤ 2 := by
    have hrb := right_spacing_sum_bound_q4k7 N i hi hiN
    have hmul := mul_le_mul_of_nonneg_left hrb hδpos.le
    have heq : Real.log (1 + (i : ℝ)⁻¹) * (2 / Real.log (1 + (i : ℝ)⁻¹)) = 2 := by
      exact mul_div_cancel₀ 2 hδpos.ne'
    exact hmul.trans_eq heq
  linarith

private lemma gap_row_bound_q4k7 (N i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) :
    (∑ m ∈ Finset.Icc 1 N,
      Real.log (1 + (m : ℝ)⁻¹) *
        (Real.log (1 + (m : ℝ)⁻¹) + Real.log (1 + (i : ℝ)⁻¹)) /
        (Real.log (m : ℝ) - Real.log (i : ℝ)) ^ 2)
      ≤ 3 * (Real.pi ^ 2 / 6) + 7 := by
  let f : ℕ → ℝ := fun m =>
    Real.log (1 + (m : ℝ)⁻¹) *
      (Real.log (1 + (m : ℝ)⁻¹) + Real.log (1 + (i : ℝ)⁻¹)) /
      (Real.log (m : ℝ) - Real.log (i : ℝ)) ^ 2
  have hfi : f i = 0 := by simp [f]
  have hsplit := sum_Icc_split_q4k7 N i hi hiN f
  change (∑ m ∈ Finset.Icc 1 N, f m) ≤ _
  rw [hsplit, hfi, add_zero]
  have hleft : (∑ m ∈ Finset.Icc 1 (i - 1), f m) ≤
      3 * (Real.pi ^ 2 / 6) + 3 := by
    by_cases hi2 : 2 ≤ i
    · have hlb := gap_left_row_bound_q4k7 i hi2
      have hsum_eq : (∑ m ∈ Finset.Icc 1 (i - 1), f m) =
          ∑ m ∈ Finset.Icc 1 (i - 1),
            Real.log (1 + (m : ℝ)⁻¹) *
              (Real.log (1 + (m : ℝ)⁻¹) + Real.log (1 + (i : ℝ)⁻¹)) /
              (Real.log (i : ℝ) - Real.log (m : ℝ)) ^ 2 := by
        apply Finset.sum_congr rfl
        intro m hm
        dsimp only [f]
        rw [show (Real.log (m : ℝ) - Real.log (i : ℝ)) ^ 2 =
          (Real.log (i : ℝ) - Real.log (m : ℝ)) ^ 2 by ring]
      rw [hsum_eq]
      exact hlb
    · have hi_eq : i = 1 := by omega
      have hempty : Finset.Icc 1 (i - 1) = ∅ := by
        subst i; simp
      rw [hempty, Finset.sum_empty]
      have : 0 ≤ Real.pi ^ 2 / 6 := by positivity
      linarith
  have hright : (∑ m ∈ Finset.Icc (i + 1) N, f m) ≤ 4 := by
    exact gap_right_row_bound_q4k7 N i hi hiN
  linarith

private lemma hilbert_constant_sq_bound_q4k7 :
    10 + 4 * (Real.pi ^ 2 / 6) ≤ (4.1325 : ℝ) ^ 2 := by
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi2 : Real.pi ^ 2 ≤ (3.15 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((3.15 : ℝ) - Real.pi), hpi_lt, hpi_pos]
  nlinarith

private lemma sqrt_hilbert_constant_le_q4k7 :
    Real.sqrt (10 + 4 * (Real.pi ^ 2 / 6)) ≤ (4.1325 : ℝ) := by
  have h := Real.sqrt_le_sqrt hilbert_constant_sq_bound_q4k7
  rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4.1325)] at h

private lemma schur_quadratic_bound_q4k7 {ι : Type*} [Fintype ι]
    (M : ι → ι → ℝ) (hMnonneg : ∀ i j, 0 ≤ M i j) (hMsym : ∀ i j, M i j = M j i)
    (p t : ι → ℝ) (hp : ∀ i, 0 < p i) (A : ℝ)
    (hrow : ∀ i, (∑ j, M i j * p j) ≤ A * p i) :
    (∑ i, ∑ j, M i j * t i * t j) ≤ A * ∑ i, t i ^ 2 := by
  have hpt : ∀ i j, M i j * t i * t j ≤
      (1 / 2 : ℝ) * (M i j * ((p j / p i) * (t i) ^ 2) +
        M i j * (((p j / p i)⁻¹) * (t j) ^ 2)) := by
    intro i j
    have hε : 0 < p j / p i := div_pos (hp j) (hp i)
    have h2 := two_mul_le_add_mul_sq (a := t i) (b := t j) hε
    have hmul := mul_le_mul_of_nonneg_left h2 (hMnonneg i j)
    nlinarith [hmul]
  have hsum_le : (∑ i, ∑ j, M i j * t i * t j) ≤
      (1 / 2 : ℝ) *
        ((∑ i, ∑ j, M i j * ((p j / p i) * (t i) ^ 2)) +
          (∑ i, ∑ j, M i j * (((p j / p i)⁻¹) * (t j) ^ 2))) := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) fun j _ => hpt i j
    calc
      (∑ i, ∑ j, M i j * t i * t j)
          ≤ ∑ i, ∑ j, (1 / 2 : ℝ) *
              (M i j * ((p j / p i) * (t i) ^ 2) +
                M i j * (((p j / p i)⁻¹) * (t j) ^ 2)) := h
      _ = (1 / 2 : ℝ) *
          ((∑ i, ∑ j, M i j * ((p j / p i) * (t i) ^ 2)) +
            (∑ i, ∑ j, M i j * (((p j / p i)⁻¹) * (t j) ^ 2))) := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have hA : (∑ i, ∑ j, M i j * ((p j / p i) * (t i) ^ 2)) ≤ A * ∑ i, t i ^ 2 := by
    calc
      (∑ i, ∑ j, M i j * ((p j / p i) * (t i) ^ 2))
          = ∑ i, (t i) ^ 2 / p i * (∑ j, M i j * p j) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            field_simp [(hp i).ne', (hp j).ne']
      _ ≤ ∑ i, (t i) ^ 2 / p i * (A * p i) := by
            apply Finset.sum_le_sum
            intro i _
            exact mul_le_mul_of_nonneg_left (hrow i) (div_nonneg (sq_nonneg _) (hp i).le)
      _ = A * ∑ i, t i ^ 2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            field_simp [(hp i).ne']
  have hB : (∑ i, ∑ j, M i j * (((p j / p i)⁻¹) * (t j) ^ 2)) ≤ A * ∑ i, t i ^ 2 := by
    have hrewrite : (∑ i, ∑ j, M i j * (((p j / p i)⁻¹) * (t j) ^ 2)) =
        ∑ j, ∑ i, M i j * ((p i / p j) * (t j) ^ 2) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      have hratio : (p j / p i)⁻¹ = p i / p j := by
        field_simp [(hp i).ne', (hp j).ne']
      rw [hratio]
    rw [hrewrite]
    calc
      (∑ j, ∑ i, M i j * ((p i / p j) * (t j) ^ 2))
          = ∑ j, (t j) ^ 2 / p j * (∑ i, M j i * p i) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            rw [hMsym i j]
            field_simp [(hp i).ne', (hp j).ne']
      _ ≤ ∑ j, (t j) ^ 2 / p j * (A * p j) := by
            apply Finset.sum_le_sum
            intro j _
            exact mul_le_mul_of_nonneg_left (hrow j) (div_nonneg (sq_nonneg _) (hp j).le)
      _ = A * ∑ j, t j ^ 2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            field_simp [(hp j).ne']
  calc
    (∑ i, ∑ j, M i j * t i * t j)
        ≤ (1 / 2 : ℝ) *
          ((∑ i, ∑ j, M i j * ((p j / p i) * (t i) ^ 2)) +
            (∑ i, ∑ j, M i j * (((p j / p i)⁻¹) * (t j) ^ 2))) := hsum_le
    _ ≤ (1 / 2 : ℝ) * (A * ∑ i, t i ^ 2 + A * ∑ i, t i ^ 2) := by
          exact mul_le_mul_of_nonneg_left (add_le_add hA hB) (by norm_num)
    _ = A * ∑ i, t i ^ 2 := by ring

private theorem hilbertMatrix_isHermitian_q4k7 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam δ : ι → ℝ) :
    (Matrix.of (fun i j : ι =>
      ((Real.sqrt (δ i) * Real.sqrt (δ j) * (lam i - lam j)⁻¹ : ℝ) : ℂ) * Complex.I)).IsHermitian := by
  ext i j
  simp only [Matrix.of_apply, Matrix.conjTranspose_apply, star_mul,
    RCLike.star_def, Complex.conj_I, Complex.conj_ofReal]
  rw [show lam j - lam i = -(lam i - lam j) by ring, inv_neg]
  push_cast
  ring

private theorem sum_gap_erase_pair_q4k7 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam δ : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    (∑ r ∈ (Finset.univ.erase i).erase j, δ r * (lam i - lam r)⁻¹) =
      (∑ r, δ r * (lam i - lam r)⁻¹) - δ j * (lam i - lam j)⁻¹ := by
  conv_rhs => rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
  simp only [sub_self, inv_zero, mul_zero, add_zero]
  have hj : j ∈ Finset.univ.erase i := by simp [hij.symm]
  conv_rhs => rw [← Finset.sum_erase_add (Finset.univ.erase i) _ hj]
  rw [add_sub_cancel_right]

private theorem gap_product_offdiag_q4k7 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam δ : ι → ℝ) (hlam : Function.Injective lam) {i j : ι} (hij : i ≠ j) :
    (∑ r, δ r * (lam i - lam r)⁻¹ * (lam r - lam j)⁻¹) =
      ((∑ r, δ r * (lam i - lam r)⁻¹) - (∑ r, δ r * (lam j - lam r)⁻¹) -
        (δ i + δ j) * (lam i - lam j)⁻¹) * (lam i - lam j)⁻¹ := by
  let T := (Finset.univ.erase i).erase j
  have hj : j ∈ Finset.univ.erase i := by simp [hij.symm]
  have h₁ := sum_gap_erase_pair_q4k7 lam δ hij
  have h₂ := sum_gap_erase_pair_q4k7 lam δ hij.symm
  have he : (Finset.univ.erase j).erase i = T := by
    ext r
    simp only [T, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
    constructor <;> intro h <;> exact ⟨h.2, h.1⟩
  have h₂' : (∑ r ∈ T, δ r * (lam j - lam r)⁻¹) =
      (∑ r, δ r * (lam j - lam r)⁻¹) - δ i * (lam j - lam i)⁻¹ := by
    rw [he] at h₂
    exact h₂
  have hT₂ : (∑ r ∈ T, δ r * (lam r - lam j)⁻¹) =
      -(∑ r, δ r * (lam j - lam r)⁻¹) - δ i * (lam i - lam j)⁻¹ := by
    calc
      (∑ r ∈ T, δ r * (lam r - lam j)⁻¹)
          = -∑ r ∈ T, δ r * (lam j - lam r)⁻¹ := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro r _
            rw [show lam r - lam j = -(lam j - lam r) by ring, inv_neg]
            ring
      _ = _ := by
            rw [h₂']
            have hji : (lam j - lam i)⁻¹ = - (lam i - lam j)⁻¹ := by
              rw [show lam j - lam i = -(lam i - lam j) by ring, inv_neg]
            rw [hji]
            ring
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
  simp only [sub_self, inv_zero, mul_zero, zero_mul, add_zero]
  rw [← Finset.sum_erase_add (Finset.univ.erase i) _ hj]
  simp only [sub_self, inv_zero, mul_zero, add_zero]
  change (∑ r ∈ T, δ r * (lam i - lam r)⁻¹ * (lam r - lam j)⁻¹) = _
  calc
    (∑ r ∈ T, δ r * (lam i - lam r)⁻¹ * (lam r - lam j)⁻¹)
        = (∑ r ∈ T, δ r * ((lam i - lam r)⁻¹ + (lam r - lam j)⁻¹)) *
            (lam i - lam j)⁻¹ := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro r hr
          obtain ⟨hrj, hri⟩ := by
            simpa only [T, Finset.mem_erase, Finset.mem_univ, and_true] using hr
          have h₁' : lam i - lam r ≠ 0 := sub_ne_zero.mpr (hlam.ne hri.symm)
          have h₂'' : lam r - lam j ≠ 0 := sub_ne_zero.mpr (hlam.ne hrj)
          have h₃ : lam i - lam j ≠ 0 := sub_ne_zero.mpr (hlam.ne hij)
          field_simp [h₁', h₂'', h₃]
          ring
    _ = _ := by
          simp only [mul_add, Finset.sum_add_distrib]
          rw [h₁, hT₂]
          ring

private theorem hilbertMatrix_square_apply_q4k7 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam δ : ι → ℝ) (hδ : ∀ r, 0 ≤ δ r) (i j : ι) :
    ((Matrix.of (fun a b : ι =>
      ((Real.sqrt (δ a) * Real.sqrt (δ b) * (lam a - lam b)⁻¹ : ℝ) : ℂ) * Complex.I)) *
     (Matrix.of (fun a b : ι =>
      ((Real.sqrt (δ a) * Real.sqrt (δ b) * (lam a - lam b)⁻¹ : ℝ) : ℂ) * Complex.I))) i j =
      -((Real.sqrt (δ i) * Real.sqrt (δ j) : ℝ) : ℂ) *
        ((∑ r, δ r * (lam i - lam r)⁻¹ * (lam r - lam j)⁻¹ : ℝ) : ℂ) := by
  rw [Matrix.mul_apply, Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [Matrix.of_apply]
  push_cast
  have hs : ((Real.sqrt (δ r) : ℝ) : ℂ) ^ 2 = (δ r : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (hδ r)]
  ring_nf
  rw [hs, Complex.I_sq]
  ring

private theorem hilbertMatrix_square_q4k7 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam δ : ι → ℝ) (hlam : Function.Injective lam) (hδ : ∀ r, 0 ≤ δ r) :
    let A := Matrix.of (fun a b : ι =>
      ((Real.sqrt (δ a) * Real.sqrt (δ b) * (lam a - lam b)⁻¹ : ℝ) : ℂ) * Complex.I)
    let G := Matrix.of (fun a b : ι => if a = b then
      ((δ a * ∑ r, δ r * ((lam r - lam a)⁻¹) ^ 2 : ℝ) : ℂ)
      else
      ((Real.sqrt (δ a) * Real.sqrt (δ b) * (δ a + δ b) *
        ((lam a - lam b)⁻¹) ^ 2 : ℝ) : ℂ))
    let P := Matrix.diagonal (fun i => ((∑ r, δ r * (lam i - lam r)⁻¹ : ℝ) : ℂ))
    A * A = G + Complex.I • (P * A - A * P) := by
  dsimp only
  ext i j
  rw [hilbertMatrix_square_apply_q4k7 lam δ hδ]
  have hd : ((Matrix.diagonal fun i => ((∑ r, δ r * (lam i - lam r)⁻¹ : ℝ) : ℂ)) *
        Matrix.of (fun a b : ι =>
          ((Real.sqrt (δ a) * Real.sqrt (δ b) * (lam a - lam b)⁻¹ : ℝ) : ℂ) * Complex.I) -
        Matrix.of (fun a b : ι =>
          ((Real.sqrt (δ a) * Real.sqrt (δ b) * (lam a - lam b)⁻¹ : ℝ) : ℂ) * Complex.I) *
        Matrix.diagonal fun i => ((∑ r, δ r * (lam i - lam r)⁻¹ : ℝ) : ℂ)) i j =
      (((∑ r, δ r * (lam i - lam r)⁻¹ : ℝ) : ℂ) -
        ((∑ r, δ r * (lam j - lam r)⁻¹ : ℝ) : ℂ)) *
        ((((Real.sqrt (δ i) * Real.sqrt (δ j) * (lam i - lam j)⁻¹ : ℝ) : ℂ)) * Complex.I) := by
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, sub_mul,
      Matrix.of_apply]
    ring
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hd]
  by_cases he : i = j
  · subst j
    have hn : (∑ r, δ r * (lam i - lam r)⁻¹ * (lam r - lam i)⁻¹) =
        -∑ r, δ r * ((lam r - lam i)⁻¹) ^ 2 := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro r _
      rw [show lam i - lam r = -(lam r - lam i) by ring, inv_neg]
      ring
    rw [hn, ← pow_two, Real.sq_sqrt (hδ i)]
    simp only [Matrix.of_apply, ite_true, sub_self, zero_mul, mul_zero,
      add_zero, Complex.ofReal_neg, Complex.ofReal_mul]
    ring
  · rw [gap_product_offdiag_q4k7 lam δ hlam he]
    simp only [Matrix.of_apply, ite_eq_right he, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow]
    linear_combination
      -((((Real.sqrt (δ i) : ℝ) : ℂ) * ((Real.sqrt (δ j) : ℝ) : ℂ) *
        (((∑ r, δ r * (lam i - lam r)⁻¹ : ℝ) : ℂ) -
          ((∑ r, δ r * (lam j - lam r)⁻¹ : ℝ) : ℂ)) *
        (((lam i - lam j)⁻¹ : ℝ) : ℂ))) * Complex.I_sq

private theorem gapMajorant_energy_bound_q4k7 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam δ : ι → ℝ) (hδ : ∀ i, 0 < δ i) (v : ι → ℂ) (A D : ℝ)
    (hD : ∀ i, δ i * (∑ r, δ r * ((lam r - lam i)⁻¹) ^ 2) ≤ D)
    (hrow : ∀ i, (∑ j, (if j = i then (0 : ℝ) else
        Real.sqrt (δ j) * Real.sqrt (δ i) * (δ j + δ i) * ((lam j - lam i)⁻¹) ^ 2) *
          Real.sqrt (δ j)) ≤ A * Real.sqrt (δ i)) :
    ‖star v ⬝ᵥ (Matrix.of (fun i j : ι => if i = j then
      ((δ i * ∑ r, δ r * ((lam r - lam i)⁻¹) ^ 2 : ℝ) : ℂ)
      else
      ((Real.sqrt (δ i) * Real.sqrt (δ j) * (δ i + δ j) *
        ((lam i - lam j)⁻¹) ^ 2 : ℝ) : ℂ))) *ᵥ v‖
    ≤ (D + A) * ∑ i, ‖v i‖ ^ 2 := by
  let G : Matrix ι ι ℂ := Matrix.of (fun i j : ι => if i = j then
      ((δ i * ∑ r, δ r * ((lam r - lam i)⁻¹) ^ 2 : ℝ) : ℂ)
      else
      ((Real.sqrt (δ i) * Real.sqrt (δ j) * (δ i + δ j) *
        ((lam i - lam j)⁻¹) ^ 2 : ℝ) : ℂ))
  let M : ι → ι → ℝ := fun i j =>
    if j = i then 0 else
      Real.sqrt (δ j) * Real.sqrt (δ i) * (δ j + δ i) * ((lam j - lam i)⁻¹) ^ 2
  let t : ι → ℝ := fun i => ‖v i‖
  have hMnonneg : ∀ i j, 0 ≤ M i j := by
    intro i j
    dsimp only [M]
    split_ifs
    · norm_num
    · exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (add_nonneg (hδ j).le (hδ i).le)) (sq_nonneg _)
  have hMsym : ∀ i j, M i j = M j i := by
    intro i j
    dsimp only [M]
    by_cases hij : j = i
    · subst j; simp
    · have hji : ¬ i = j := fun h => hij h.symm
      rw [if_neg hij, if_neg hji]
      have hinv : ((lam i - lam j)⁻¹) ^ 2 = ((lam j - lam i)⁻¹) ^ 2 := by
        rw [show lam i - lam j = -(lam j - lam i) by ring, inv_neg, neg_sq]
      rw [hinv]
      ring
  have hrowM : ∀ i, (∑ j, M i j * Real.sqrt (δ j)) ≤ A * Real.sqrt (δ i) := by
    intro i
    exact hrow i
  have hSchur : (∑ i, ∑ j, M i j * t i * t j) ≤ A * ∑ i, t i ^ 2 :=
    schur_quadratic_bound_q4k7 M hMnonneg hMsym (fun i => Real.sqrt (δ i)) t
      (fun i => Real.sqrt_pos.mpr (hδ i)) A hrowM
  have hpt : ∀ i j, ‖star v i * G i j * v j‖ ≤
      (if i = j then D * t i ^ 2 else 0) + M i j * t i * t j := by
    intro i j
    have hGii : G i i = ((δ i * ∑ r, δ r * ((lam r - lam i)⁻¹) ^ 2 : ℝ) : ℂ) := by
      simp [G]
    have hGij : ∀ (hij : i ≠ j), G i j =
        ((Real.sqrt (δ i) * Real.sqrt (δ j) * (δ i + δ j) *
          ((lam i - lam j)⁻¹) ^ 2 : ℝ) : ℂ) := by
      intro hij
      simp [G, hij]
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
      have hMii : M i i = 0 := by simp [M]
      simp only [hMii, zero_mul, add_zero, hGii]
      have hGnonneg : 0 ≤ δ i * ∑ r, δ r * ((lam r - lam i)⁻¹) ^ 2 := by
        apply mul_nonneg (hδ i).le
        apply Finset.sum_nonneg
        intro r _
        exact mul_nonneg (hδ r).le (sq_nonneg _)
      have hnormv : ‖star v i‖ = t i := by
        simp [t]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hGnonneg]
      have hdi := hD i
      calc
        ‖star v i‖ * (δ i * ∑ r, δ r * ((lam r - lam i)⁻¹) ^ 2) * ‖v i‖
            = t i ^ 2 * (δ i * ∑ r, δ r * ((lam r - lam i)⁻¹) ^ 2) := by
              rw [hnormv]; dsimp only [t]; ring
        _ ≤ t i ^ 2 * D := mul_le_mul_of_nonneg_left hdi (sq_nonneg _)
        _ = D * t i ^ 2 := by ring
    · rw [if_neg hij, zero_add]
      have hG := hGij hij
      have hM : M i j = Real.sqrt (δ j) * Real.sqrt (δ i) *
          (δ j + δ i) * ((lam j - lam i)⁻¹) ^ 2 := by
        dsimp only [M]
        rw [if_neg (Ne.symm hij)]
      rw [hG]
      have hGnonneg : 0 ≤ Real.sqrt (δ i) * Real.sqrt (δ j) * (δ i + δ j) *
          ((lam i - lam j)⁻¹) ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (add_nonneg (hδ i).le (hδ j).le)) (sq_nonneg _)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hGnonneg]
      have hnormv (k : ι) : ‖star v k‖ = t k := by simp [t]
      rw [hnormv i, show ‖v j‖ = t j from rfl]
      have hMeq : Real.sqrt (δ i) * Real.sqrt (δ j) * (δ i + δ j) *
          ((lam i - lam j)⁻¹) ^ 2 = M i j := by
        rw [hM]
        have hinv : ((lam i - lam j)⁻¹) ^ 2 = ((lam j - lam i)⁻¹) ^ 2 := by
          rw [show lam i - lam j = -(lam j - lam i) by ring, inv_neg, neg_sq]
        rw [hinv]
        ring
      rw [hMeq]
      exact le_of_eq (by ring)
  have hsum_point : (∑ i, ∑ j, ‖star v i * G i j * v j‖) ≤
      ∑ i, ∑ j, ((if i = j then D * t i ^ 2 else 0) + M i j * t i * t j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
  have hsum_calc : (∑ i, ∑ j, ((if i = j then D * t i ^ 2 else 0) + M i j * t i * t j)) =
      D * ∑ i, t i ^ 2 + ∑ i, ∑ j, M i j * t i * t j := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_ite_eq]
    simp
  have htri : ‖star v ⬝ᵥ G *ᵥ v‖ ≤ ∑ i, ∑ j, ‖star v i * G i j * v j‖ := by
    rw [Matrix.dot_mulVec_eq_sum_sum, Finset.sum_comm]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
  change ‖star v ⬝ᵥ G *ᵥ v‖ ≤ (D + A) * ∑ i, ‖v i‖ ^ 2
  calc
    ‖star v ⬝ᵥ G *ᵥ v‖ ≤ ∑ i, ∑ j, ‖star v i * G i j * v j‖ := htri
    _ ≤ ∑ i, ∑ j, ((if i = j then D * t i ^ 2 else 0) + M i j * t i * t j) := hsum_point
    _ = D * ∑ i, t i ^ 2 + ∑ i, ∑ j, M i j * t i * t j := hsum_calc
    _ ≤ D * ∑ i, t i ^ 2 + A * ∑ i, t i ^ 2 := by
          exact add_le_add_right hSchur (D * ∑ i, t i ^ 2)
    _ = (D + A) * ∑ i, ‖v i‖ ^ 2 := by
          dsimp only [t]; ring

private theorem norm_hilbertMatrix_abstract_q4k7 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam δ : ι → ℝ) (hδ : ∀ i, 0 < δ i) (hlam : Function.Injective lam)
    (D A : ℝ) (hDA : 0 ≤ D + A)
    (hD : ∀ i, δ i * (∑ r, δ r * ((lam r - lam i)⁻¹) ^ 2) ≤ D)
    (hrow : ∀ i, (∑ j, (if j = i then (0 : ℝ) else
        Real.sqrt (δ j) * Real.sqrt (δ i) * (δ j + δ i) * ((lam j - lam i)⁻¹) ^ 2) *
          Real.sqrt (δ j)) ≤ A * Real.sqrt (δ i)) :
    ‖Matrix.of (fun i j : ι =>
      ((Real.sqrt (δ i) * Real.sqrt (δ j) * (lam i - lam j)⁻¹ : ℝ) : ℂ) * Complex.I)‖
    ≤ Real.sqrt (D + A) := by
  let Aₘ : Matrix ι ι ℂ := Matrix.of (fun i j : ι =>
      ((Real.sqrt (δ i) * Real.sqrt (δ j) * (lam i - lam j)⁻¹ : ℝ) : ℂ) * Complex.I)
  let G : Matrix ι ι ℂ := Matrix.of (fun i j : ι => if i = j then
      ((δ i * ∑ r, δ r * ((lam r - lam i)⁻¹) ^ 2 : ℝ) : ℂ)
      else
      ((Real.sqrt (δ i) * Real.sqrt (δ j) * (δ i + δ j) *
        ((lam i - lam j)⁻¹) ^ 2 : ℝ) : ℂ))
  let P : Matrix ι ι ℂ :=
    Matrix.diagonal (fun i => ((∑ r, δ r * (lam i - lam r)⁻¹ : ℝ) : ℂ))
  have hA : Aₘ.IsHermitian := hilbertMatrix_isHermitian_q4k7 lam δ
  have hSquare : Aₘ * Aₘ = G + Complex.I • (P * Aₘ - Aₘ * P) := by
    simpa only [Aₘ, G, P] using hilbertMatrix_square_q4k7 lam δ hlam (fun i => (hδ i).le)
  have hroot (i : ι) : |hA.eigenvalues i| ≤ Real.sqrt (D + A) := by
    let μ := hA.eigenvalues i
    let v := ⇑(hA.eigenvectorBasis i)
    have he : Aₘ *ᵥ v = (μ : ℂ) • v := by
      ext j
      exact congrFun (hA.mulVec_eigenvectorBasis i) j
    have hleft : star v ᵥ* Aₘ = (μ : ℂ) • star v := by
      have hs := congrArg star he
      simpa only [Matrix.star_mulVec, hA.eq, star_smul, RCLike.star_def,
        Complex.conj_ofReal] using hs
    have hcomm : star v ⬝ᵥ (P * Aₘ - Aₘ * P) *ᵥ v = 0 := by
      rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec v P Aₘ, he,
        Matrix.mulVec_smul, dotProduct_smul, ← Matrix.mulVec_mulVec v Aₘ P,
        Matrix.dotProduct_mulVec (star v) Aₘ (P *ᵥ v), hleft, smul_dotProduct,
        sub_self]
    have hvnorm : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
    have hvenergy : ∑ r, ‖v r‖ ^ 2 = 1 := by
      change (∑ r, ‖(hA.eigenvectorBasis i).ofLp r‖ ^ 2) = 1
      rw [← EuclideanSpace.norm_sq_eq, hvnorm, one_pow]
    have hvdot : star v ⬝ᵥ v = 1 := by
      rw [dotProduct_comm]
      simp only [v, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
        hvnorm, one_pow, RCLike.ofReal_one]
    have hsquareDot : (μ : ℂ) ^ 2 = star v ⬝ᵥ G *ᵥ v := by
      have hh := congrArg (fun B : Matrix ι ι ℂ => star v ⬝ᵥ B *ᵥ v) hSquare
      rw [← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul, he, dotProduct_smul,
        dotProduct_smul, hvdot, Matrix.add_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_smul, hcomm] at hh
      simpa only [smul_eq_mul, pow_two, mul_one, mul_zero, add_zero] using hh
    have hb := gapMajorant_energy_bound_q4k7 lam δ hδ v A D hD hrow
    rw [← hsquareDot, norm_pow, Complex.norm_real, Real.norm_eq_abs, hvenergy,
      mul_one] at hb
    have hsqle : |μ| ^ 2 ≤ (Real.sqrt (D + A)) ^ 2 := by
      rw [Real.sq_sqrt hDA]
      exact hb
    exact (sq_le_sq₀ (abs_nonneg μ) (Real.sqrt_nonneg _)).mp hsqle
  change ‖Aₘ‖ ≤ Real.sqrt (D + A)
  rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 (fun i => ?_)
  change ‖(hA.eigenvalues i : ℂ)‖ ≤ _
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hroot i

private theorem hilbert_inequality_abstract_q4k7 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam δ : ι → ℝ) (hδ : ∀ i, 0 < δ i) (hlam : Function.Injective lam)
    (D A : ℝ) (hDA : 0 ≤ D + A)
    (hD : ∀ i, δ i * (∑ r, δ r * ((lam r - lam i)⁻¹) ^ 2) ≤ D)
    (hrow : ∀ i, (∑ j, (if j = i then (0 : ℝ) else
        Real.sqrt (δ j) * Real.sqrt (δ i) * (δ j + δ i) * ((lam j - lam i)⁻¹) ^ 2) *
          Real.sqrt (δ j)) ≤ A * Real.sqrt (δ i))
    (x : ι → ℂ) :
    ‖∑ r, ∑ s ∈ Finset.univ.erase r,
      x r * (starRingEnd ℂ) (x s) / ((lam r - lam s : ℝ) : ℂ)‖ ≤
      Real.sqrt (D + A) * ∑ r, ‖x r‖ ^ 2 / δ r := by
  let v (r : ι) := (starRingEnd ℂ) (x r) / (Real.sqrt (δ r) : ℂ)
  let w : EuclideanSpace ℂ ι := WithLp.toLp 2 v
  let Amat : Matrix ι ι ℂ := Matrix.of (fun i j : ι =>
      ((Real.sqrt (δ i) * Real.sqrt (δ j) * (lam i - lam j)⁻¹ : ℝ) : ℂ) * Complex.I)
  have hs (r : ι) : ((Real.sqrt (δ r) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (hδ r)).ne'
  have hform : star v ⬝ᵥ Amat *ᵥ v =
      Complex.I * ∑ r, ∑ s, x r * (starRingEnd ℂ) (x s) / ((lam r - lam s : ℝ) : ℂ) := by
    rw [Matrix.dot_mulVec_eq_sum_sum, Finset.sum_comm]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    simp only [Pi.star_apply, v, Amat, Matrix.of_apply, RCLike.star_def, map_div₀,
      Complex.conj_ofReal, Complex.conj_conj, Complex.ofReal_mul, Complex.ofReal_inv]
    simp only [div_eq_mul_inv]
    calc
      _ = (((Real.sqrt (δ r) : ℝ) : ℂ) * ((Real.sqrt (δ r) : ℝ) : ℂ)⁻¹) *
          (((Real.sqrt (δ s) : ℝ) : ℂ) * ((Real.sqrt (δ s) : ℝ) : ℂ)⁻¹) *
          (Complex.I * (x r * (starRingEnd ℂ) (x s) * (((lam r - lam s : ℝ) : ℂ))⁻¹)) := by ring
      _ = _ := by simp [hs]
  have hwenergy : ‖w‖ ^ 2 = ∑ r, ‖x r‖ ^ 2 / δ r := by
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro r _
    change ‖v r‖ ^ 2 = _
    rw [show ‖v r‖ = ‖x r‖ / Real.sqrt (δ r) by
      simp only [v, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]]
    rw [div_pow, Real.sq_sqrt (hδ r).le]
  have hdot : ‖star v ⬝ᵥ Amat *ᵥ v‖ ≤ Real.sqrt (D + A) * ‖w‖ ^ 2 := by
    let Aw := (EuclideanSpace.equiv ι ℂ).symm (Amat *ᵥ w)
    have heq : star v ⬝ᵥ Amat *ᵥ v = inner ℂ w Aw := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rfl
    rw [heq]
    calc
      _ ≤ ‖w‖ * ‖Aw‖ := norm_inner_le_norm w Aw
      _ ≤ ‖w‖ * (‖Amat‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec Amat w) (norm_nonneg _)
      _ ≤ ‖w‖ * (Real.sqrt (D + A) * ‖w‖) := by
        gcongr
        exact norm_hilbertMatrix_abstract_q4k7 lam δ hδ hlam D A hDA hD hrow
      _ = _ := by ring
  have hfull : (∑ r, ∑ s, x r * (starRingEnd ℂ) (x s) /
      ((lam r - lam s : ℝ) : ℂ)) =
      ∑ r, ∑ s ∈ Finset.univ.erase r,
        x r * (starRingEnd ℂ) (x s) / ((lam r - lam s : ℝ) : ℂ) := by
    apply Finset.sum_congr rfl
    intro r _
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ r)]
    simp
  rw [← hfull]
  simpa only [hform, norm_mul, Complex.norm_I, one_mul, hwenergy] using hdot

private theorem weighted_hilbert_log_q4k7 (N : ℕ) (hN : 1 ≤ N) (x : ℕ → ℂ) :
    ‖∑ r ∈ Finset.Icc 1 N, ∑ s ∈ (Finset.Icc 1 N).erase r,
      x r * (starRingEnd ℂ) (x s) /
        (((Real.log (r : ℝ) - Real.log (s : ℝ)) : ℝ) : ℂ)‖ ≤
      Real.sqrt (10 + 4 * (Real.pi ^ 2 / 6)) *
        ∑ r ∈ Finset.Icc 1 N, ‖x r‖ ^ 2 / Real.log (1 + (r : ℝ)⁻¹) := by
  let ι := {n : ℕ // n ∈ Finset.Icc 1 N}
  letI hFintype : Fintype {n : ℕ // n ∈ Finset.Icc 1 N} := by infer_instance
  letI hDecEq : DecidableEq {n : ℕ // n ∈ Finset.Icc 1 N} := by infer_instance
  let lam : ι → ℝ := fun r => Real.log ((r : ℕ) : ℝ)
  let δ : ι → ℝ := fun r => Real.log (1 + (((r : ℕ) : ℝ))⁻¹)
  have hmem (r : ι) : 1 ≤ (r : ℕ) := (Finset.mem_Icc.mp r.property).1
  have hmemN (r : ι) : (r : ℕ) ≤ N := (Finset.mem_Icc.mp r.property).2
  have hδ : ∀ i : ι, 0 < δ i := fun i => log_gap_pos_q4k7 i.val (hmem i)
  have hlam : Function.Injective lam := by
    intro a b hab
    apply Subtype.ext
    have ha0 : (0 : ℝ) < ((a : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < (a : ℕ) by have := hmem a; omega)
    have hb0 : (0 : ℝ) < ((b : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < (b : ℕ) by have := hmem b; omega)
    have h := Real.log_injOn_pos (Set.mem_Ioi.mpr ha0) (Set.mem_Ioi.mpr hb0) hab
    exact_mod_cast h
  have hD : ∀ i : ι, δ i * (∑ r : ι, δ r * ((lam r - lam i)⁻¹) ^ 2) ≤
      Real.pi ^ 2 / 6 + 3 := by
    intro i
    have hi1 := hmem i
    have hiN := hmemN i
    have hDi := diagonal_erase_row_bound_q4k7 N i.val hi1 hiN
    have hsum_eq : (∑ r : ι, δ r * ((lam r - lam i)⁻¹) ^ 2) =
        ∑ m ∈ (Finset.Icc 1 N).erase i.val,
          Real.log (1 + (m : ℝ)⁻¹) /
            (Real.log (m : ℝ) - Real.log (i.val : ℝ)) ^ 2 := by
      have hsub := (Finset.sum_subtype (p := fun m : ℕ => m ∈ Finset.Icc 1 N) (F := hFintype) (Finset.Icc 1 N) (fun _ => Iff.rfl)
        (fun m : ℕ => Real.log (1 + (m : ℝ)⁻¹) /
          (Real.log (m : ℝ) - Real.log (i.val : ℝ)) ^ 2)).symm
      have hstep1 : (∑ r : ι, δ r * ((lam r - lam i)⁻¹) ^ 2) =
          ∑ r : ι, Real.log (1 + ((r : ℕ) : ℝ)⁻¹) /
            (Real.log ((r : ℕ) : ℝ) - Real.log (i.val : ℝ)) ^ 2 := by
        apply Finset.sum_congr rfl
        intro r _
        dsimp only [δ, lam]
        rw [div_eq_mul_inv, inv_pow]
      rw [hstep1, hsub]
      have hfi : Real.log (1 + ((i.val : ℕ) : ℝ)⁻¹) /
          (Real.log (i.val : ℝ) - Real.log (i.val : ℝ)) ^ 2 = 0 := by simp
      rw [← Finset.sum_erase_add (Finset.Icc 1 N)
        (fun m : ℕ => Real.log (1 + (m : ℝ)⁻¹) /
          (Real.log (m : ℝ) - Real.log (i.val : ℝ)) ^ 2)
        (Finset.mem_Icc.mpr ⟨hi1, hiN⟩), hfi, add_zero]
    rw [hsum_eq]
    exact hDi
  have hrow : ∀ i : ι, (∑ j : ι, (if j = i then (0 : ℝ) else
        Real.sqrt (δ j) * Real.sqrt (δ i) * (δ j + δ i) * ((lam j - lam i)⁻¹) ^ 2) *
          Real.sqrt (δ j)) ≤ (3 * (Real.pi ^ 2 / 6) + 7) * Real.sqrt (δ i) := by
    intro i
    have hi1 := hmem i
    have hiN := hmemN i
    have hRi := gap_row_bound_q4k7 N i.val hi1 hiN
    have hsum_eq : (∑ j : ι, (if j = i then (0 : ℝ) else
        Real.sqrt (δ j) * Real.sqrt (δ i) * (δ j + δ i) * ((lam j - lam i)⁻¹) ^ 2) *
          Real.sqrt (δ j)) =
        Real.sqrt (δ i) * (∑ m ∈ Finset.Icc 1 N,
          Real.log (1 + (m : ℝ)⁻¹) *
            (Real.log (1 + (m : ℝ)⁻¹) + Real.log (1 + (i.val : ℝ)⁻¹)) /
            (Real.log (m : ℝ) - Real.log (i.val : ℝ)) ^ 2) := by
      have hsub := (Finset.sum_subtype (p := fun m : ℕ => m ∈ Finset.Icc 1 N) (F := hFintype) (Finset.Icc 1 N) (fun _ => Iff.rfl)
        (fun m : ℕ =>
          (Real.log (1 + (m : ℝ)⁻¹) *
            (Real.log (1 + (m : ℝ)⁻¹) + Real.log (1 + (i.val : ℝ)⁻¹)) /
            (Real.log (m : ℝ) - Real.log (i.val : ℝ)) ^ 2))).symm
      have hstep1 : (∑ j : ι, (if j = i then (0 : ℝ) else
          Real.sqrt (δ j) * Real.sqrt (δ i) * (δ j + δ i) * ((lam j - lam i)⁻¹) ^ 2) *
            Real.sqrt (δ j)) =
          ∑ j : ι, Real.sqrt (δ i) *
            (Real.log (1 + ((j : ℕ) : ℝ)⁻¹) *
              (Real.log (1 + ((j : ℕ) : ℝ)⁻¹) + Real.log (1 + (i.val : ℝ)⁻¹)) /
              (Real.log ((j : ℕ) : ℝ) - Real.log (i.val : ℝ)) ^ 2) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hji : j = i
        · subst j
          simp
        · have hneq_real : (((j : ℕ) : ℝ)) ≠ ((i.val : ℕ) : ℝ) := by
            intro hreal
            apply hji
            apply Subtype.ext
            exact_mod_cast hreal
          rw [if_neg hji]
          dsimp only [δ, lam]
          have hsq : Real.sqrt (Real.log (1 + ((j : ℕ) : ℝ)⁻¹)) *
              Real.sqrt (Real.log (1 + ((j : ℕ) : ℝ)⁻¹)) =
              Real.log (1 + ((j : ℕ) : ℝ)⁻¹) :=
            Real.mul_self_sqrt (log_gap_pos_q4k7 j.val (hmem j)).le
          have hfactor :
              (Real.sqrt (Real.log (1 + ((j : ℕ) : ℝ)⁻¹)) *
                Real.sqrt (Real.log (1 + ((i.val : ℕ) : ℝ)⁻¹)) *
                (Real.log (1 + ((j : ℕ) : ℝ)⁻¹) +
                  Real.log (1 + ((i.val : ℕ) : ℝ)⁻¹)) *
                ((Real.log ((j : ℕ) : ℝ) - Real.log ((i.val : ℕ) : ℝ))⁻¹) ^ 2) *
                Real.sqrt (Real.log (1 + ((j : ℕ) : ℝ)⁻¹)) =
              (Real.sqrt (Real.log (1 + ((j : ℕ) : ℝ)⁻¹)) *
                Real.sqrt (Real.log (1 + ((j : ℕ) : ℝ)⁻¹))) *
                Real.sqrt (Real.log (1 + ((i.val : ℕ) : ℝ)⁻¹)) *
                (Real.log (1 + ((j : ℕ) : ℝ)⁻¹) +
                  Real.log (1 + ((i.val : ℕ) : ℝ)⁻¹)) *
                ((Real.log ((j : ℕ) : ℝ) - Real.log ((i.val : ℕ) : ℝ))⁻¹) ^ 2 := by
            ring
          rw [hfactor, hsq, div_eq_mul_inv, inv_pow]
          ring
      rw [hstep1]
      calc
        (∑ j : ι, Real.sqrt (δ i) *
            (Real.log (1 + ((j : ℕ) : ℝ)⁻¹) *
              (Real.log (1 + ((j : ℕ) : ℝ)⁻¹) + Real.log (1 + (i.val : ℝ)⁻¹)) /
              (Real.log ((j : ℕ) : ℝ) - Real.log (i.val : ℝ)) ^ 2))
            = Real.sqrt (δ i) * ∑ j : ι,
                (Real.log (1 + ((j : ℕ) : ℝ)⁻¹) *
                  (Real.log (1 + ((j : ℕ) : ℝ)⁻¹) + Real.log (1 + (i.val : ℝ)⁻¹)) /
                  (Real.log ((j : ℕ) : ℝ) - Real.log (i.val : ℝ)) ^ 2) := by
                rw [Finset.mul_sum]
        _ = Real.sqrt (δ i) * (∑ m ∈ Finset.Icc 1 N,
              Real.log (1 + (m : ℝ)⁻¹) *
                (Real.log (1 + (m : ℝ)⁻¹) + Real.log (1 + (i.val : ℝ)⁻¹)) /
                (Real.log (m : ℝ) - Real.log (i.val : ℝ)) ^ 2) := by
                rw [hsub]
    rw [hsum_eq]
    have hmul := mul_le_mul_of_nonneg_left hRi (Real.sqrt_nonneg (δ i))
    calc
      Real.sqrt (δ i) * (∑ m ∈ Finset.Icc 1 N,
          Real.log (1 + (m : ℝ)⁻¹) *
            (Real.log (1 + (m : ℝ)⁻¹) + Real.log (1 + (i.val : ℝ)⁻¹)) /
            (Real.log (m : ℝ) - Real.log (i.val : ℝ)) ^ 2)
          ≤ Real.sqrt (δ i) * (3 * (Real.pi ^ 2 / 6) + 7) := hmul
      _ = (3 * (Real.pi ^ 2 / 6) + 7) * Real.sqrt (δ i) := by ring
  have hDA : 0 ≤ (Real.pi ^ 2 / 6 + 3) + (3 * (Real.pi ^ 2 / 6) + 7) := by positivity
  have hmain := hilbert_inequality_abstract_q4k7 lam δ hδ hlam
    (Real.pi ^ 2 / 6 + 3) (3 * (Real.pi ^ 2 / 6) + 7) hDA hD hrow
    (fun r : ι => x r.val)
  have hsqrt_eq : Real.sqrt ((Real.pi ^ 2 / 6 + 3) + (3 * (Real.pi ^ 2 / 6) + 7)) =
      Real.sqrt (10 + 4 * (Real.pi ^ 2 / 6)) := by congr 1; ring
  rw [hsqrt_eq] at hmain
  have hE : (∑ r : ι, ‖x r.val‖ ^ 2 / δ r) =
      ∑ r ∈ Finset.Icc 1 N, ‖x r‖ ^ 2 / Real.log (1 + (r : ℝ)⁻¹) := by
    dsimp only [δ]
    exact (Finset.sum_subtype (p := fun m : ℕ => m ∈ Finset.Icc 1 N) (F := hFintype) (Finset.Icc 1 N) (fun _ => Iff.rfl)
      (fun r : ℕ => ‖x r‖ ^ 2 / Real.log (1 + (r : ℝ)⁻¹))).symm
  have hFull : (∑ r : ι, ∑ s ∈ Finset.univ.erase r,
      x r.val * (starRingEnd ℂ) (x s.val) /
        (((Real.log (r.val : ℝ) - Real.log (s.val : ℝ)) : ℝ) : ℂ)) =
      ∑ r ∈ Finset.Icc 1 N, ∑ s ∈ (Finset.Icc 1 N).erase r,
        x r * (starRingEnd ℂ) (x s) /
          (((Real.log (r : ℝ) - Real.log (s : ℝ)) : ℝ) : ℂ) := by
    calc
      (∑ r : ι, ∑ s ∈ Finset.univ.erase r,
          x r.val * (starRingEnd ℂ) (x s.val) /
            (((Real.log (r.val : ℝ) - Real.log (s.val : ℝ)) : ℝ) : ℂ))
          = ∑ r : ι, ∑ s : ι,
              x r.val * (starRingEnd ℂ) (x s.val) /
                (((Real.log (r.val : ℝ) - Real.log (s.val : ℝ)) : ℝ) : ℂ) := by
            apply Finset.sum_congr rfl
            intro r _
            rw [← Finset.sum_erase_add Finset.univ
              (fun s : ι => x r.val * (starRingEnd ℂ) (x s.val) /
                (((Real.log (r.val : ℝ) - Real.log (s.val : ℝ)) : ℝ) : ℂ))
              (Finset.mem_univ r)]
            have hzero : x r.val * (starRingEnd ℂ) (x r.val) /
                (((Real.log (r.val : ℝ) - Real.log (r.val : ℝ)) : ℝ) : ℂ) = 0 := by
              simp
            rw [hzero, add_zero]
      _ = ∑ r : ι, ∑ s ∈ Finset.Icc 1 N,
              x r.val * (starRingEnd ℂ) (x s) /
                (((Real.log (r.val : ℝ) - Real.log (s : ℝ)) : ℝ) : ℂ) := by
            apply Finset.sum_congr rfl
            intro r _
            exact (Finset.sum_subtype (p := fun m : ℕ => m ∈ Finset.Icc 1 N) (F := hFintype) (Finset.Icc 1 N) (fun _ => Iff.rfl)
              (fun s : ℕ => x r.val * (starRingEnd ℂ) (x s) /
                (((Real.log (r.val : ℝ) - Real.log (s : ℝ)) : ℝ) : ℂ))).symm
      _ = ∑ r ∈ Finset.Icc 1 N, ∑ s ∈ Finset.Icc 1 N,
              x r * (starRingEnd ℂ) (x s) /
                (((Real.log (r : ℝ) - Real.log (s : ℝ)) : ℝ) : ℂ) := by
            exact (Finset.sum_subtype (p := fun m : ℕ => m ∈ Finset.Icc 1 N) (F := hFintype) (Finset.Icc 1 N) (fun _ => Iff.rfl)
              (fun r : ℕ => ∑ s ∈ Finset.Icc 1 N,
                x r * (starRingEnd ℂ) (x s) /
                  (((Real.log (r : ℝ) - Real.log (s : ℝ)) : ℝ) : ℂ))).symm
      _ = _ := by
            apply Finset.sum_congr rfl
            intro r hr
            rw [← Finset.sum_erase_add (Finset.Icc 1 N) _
              (Finset.mem_coe.mpr hr)]
            have hzero : x r * (starRingEnd ℂ) (x r) /
                (((Real.log (r : ℝ) - Real.log (r : ℝ)) : ℝ) : ℂ) = 0 := by
              simp
            rw [hzero, add_zero]
  rw [← hFull, ← hE]
  exact hmain

private lemma nat_cpow_one_add_mul_I_q4k7 (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) =
      (n : ℂ) * Complex.exp (Complex.I * ((Real.log n : ℝ) : ℂ) * (t : ℂ)) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hlog : Complex.log (n : ℂ) = ((Real.log n : ℝ) : ℂ) :=
    (Complex.natCast_log (n := n)).symm
  rw [Complex.cpow_def_of_ne_zero hnC, hlog]
  have harg : ((Real.log n : ℝ) : ℂ) * ((1 : ℂ) + (t : ℂ) * Complex.I) =
      ((Real.log n : ℝ) : ℂ) + Complex.I * ((Real.log n : ℝ) : ℂ) * (t : ℂ) := by ring
  rw [harg, Complex.exp_add]
  have hexp : Complex.exp ((Real.log n : ℝ) : ℂ) = (n : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log (by exact_mod_cast hn)]
    simp
  rw [hexp]

private lemma poly_term_eq_q4k7 (T t : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (((vonMangoldt n * selbergWeight T n : ℝ) : ℂ) /
        (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) =
      ((((vonMangoldt n * selbergWeight T n) / (n : ℝ) : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * ((Real.log n : ℝ) : ℂ)) * (t : ℂ)) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [nat_cpow_one_add_mul_I_q4k7 n hn t]
  have hexpneg : Complex.exp (-(Complex.I * ((Real.log n : ℝ) : ℂ)) * (t : ℂ)) =
      (Complex.exp (Complex.I * ((Real.log n : ℝ) : ℂ) * (t : ℂ)))⁻¹ := by
    rw [show -(Complex.I * ((Real.log n : ℝ) : ℂ)) * (t : ℂ) =
      -(Complex.I * ((Real.log n : ℝ) : ℂ) * (t : ℂ)) by ring, Complex.exp_neg]
  rw [hexpneg]
  have hexpE : Complex.exp (Complex.I * ((Real.log n : ℝ) : ℂ) * (t : ℂ)) ≠ 0 :=
    Complex.exp_ne_zero _
  rw [Complex.ofReal_div]
  field_simp [hnC, hexpE]
  norm_cast

private lemma q_integrand_expansion_q4k7 (S : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) :
    ((‖∑ n ∈ S, a n * Complex.exp (-(Complex.I * ((Real.log n : ℝ) : ℂ)) * (t : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      ∑ r ∈ S, ∑ s ∈ S, a r * (starRingEnd ℂ) (a s) *
        Complex.exp (-(Complex.I * ((Real.log r : ℝ) - Real.log s : ℝ) : ℂ) * (t : ℂ)) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun r hr => Finset.sum_congr rfl (fun s hs => ?_))
  have hconj : (starRingEnd ℂ) (Complex.exp (-(Complex.I * ((Real.log s : ℝ) : ℂ)) * (t : ℂ))) =
      Complex.exp ((Complex.I * ((Real.log s : ℝ) : ℂ)) * (t : ℂ)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [map_mul, hconj]
  have hexp_split : Complex.exp (-(Complex.I * ((Real.log r : ℝ) - Real.log s : ℝ) : ℂ) * (t : ℂ)) =
      Complex.exp (-(Complex.I * ((Real.log r : ℝ) : ℂ)) * (t : ℂ)) *
        Complex.exp ((Complex.I * ((Real.log s : ℝ) : ℂ)) * (t : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp_split]
  ring

private lemma q_term_integral_ne_q4k7 (A θ T : ℝ) (hθ : θ ≠ 0) :
    (∫ t in A..T, Complex.exp (-(Complex.I * ((θ : ℝ) : ℂ)) * (t : ℂ))) =
      (Complex.exp (-(Complex.I * ((θ : ℝ) : ℂ)) * (T : ℂ)) -
        Complex.exp (-(Complex.I * ((θ : ℝ) : ℂ)) * (A : ℂ))) /
        (-(Complex.I * ((θ : ℝ) : ℂ))) := by
  have hc : -(Complex.I * ((θ : ℝ) : ℂ)) ≠ 0 := by
    have hθc : (θ : ℂ) ≠ 0 := by exact_mod_cast hθ
    simp [Complex.I_ne_zero, hθc]
  rw [integral_exp_mul_complex hc]

private lemma q_term_integral_zero_q4k7 (A T : ℝ) :
    (∫ t in A..T, Complex.exp (-(Complex.I * ((0 : ℝ) : ℂ)) * (t : ℂ))) =
      ((T - A : ℝ) : ℂ) := by
  simp only [Complex.ofReal_zero, mul_zero, neg_zero, zero_mul, Complex.exp_zero,
    intervalIntegral.integral_const, Complex.real_smul]
  push_cast
  ring

private theorem q_integral_expansion_q4k7 (S : Finset ℕ) (a : ℕ → ℂ)
    (hS : ∀ n ∈ S, 1 ≤ n) (A T : ℝ) :
    (((∫ t in A..T, ‖∑ n ∈ S, a n * Complex.exp (-(Complex.I * ((Real.log n : ℝ) : ℂ)) * (t : ℂ))‖ ^ 2 : ℝ)) : ℂ) =
      ((T - A : ℝ) : ℂ) * ∑ n ∈ S, ((‖a n‖ ^ 2 : ℝ) : ℂ) +
        ∑ r ∈ S, ∑ s ∈ S.erase r,
          a r * (starRingEnd ℂ) (a s) *
            ((Complex.exp (-(Complex.I * ((Real.log r : ℝ) - Real.log s : ℝ) : ℂ) * (T : ℂ)) -
              Complex.exp (-(Complex.I * ((Real.log r : ℝ) - Real.log s : ℝ) : ℂ) * (A : ℂ))) /
              (-(Complex.I * (((Real.log r : ℝ) - Real.log s : ℝ) : ℂ)))) := by
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [q_integrand_expansion_q4k7 S a]
  have hint : ∀ r s : ℕ, IntervalIntegrable (fun t : ℝ => a r * (starRingEnd ℂ) (a s) *
        Complex.exp (-(Complex.I * ((Real.log r : ℝ) - Real.log s : ℝ) : ℂ) * (t : ℂ)))
        MeasureTheory.volume A T := by
    intro r s
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_finsetSum (f := fun r (t : ℝ) => ∑ s ∈ S,
      a r * (starRingEnd ℂ) (a s) *
        Complex.exp (-(Complex.I * ((Real.log r : ℝ) - Real.log s : ℝ) : ℂ) * (t : ℂ)))]
  swap
  · intro r _
    apply Continuous.intervalIntegrable
    fun_prop
  have hin : ∀ r ∈ S, (∫ t in A..T, ∑ s ∈ S,
        a r * (starRingEnd ℂ) (a s) *
          Complex.exp (-(Complex.I * ((Real.log r : ℝ) - Real.log s : ℝ) : ℂ) * (t : ℂ))) =
      ∑ s ∈ S, ∫ t in A..T,
        a r * (starRingEnd ℂ) (a s) *
          Complex.exp (-(Complex.I * ((Real.log r : ℝ) - Real.log s : ℝ) : ℂ) * (t : ℂ)) := by
    intro r _
    exact intervalIntegral.integral_finsetSum (fun s _ => hint r s)
  rw [Finset.sum_congr rfl hin]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  rw [← Finset.add_sum_erase S _ hr]
  have hdiag : (∫ t in A..T, a r * (starRingEnd ℂ) (a r) *
      Complex.exp (-(Complex.I * ((Real.log r : ℝ) - Real.log r : ℝ) : ℂ) * (t : ℂ))) =
      ((T - A : ℝ) : ℂ) * ((‖a r‖ ^ 2 : ℝ) : ℂ) := by
    have hzero : (Real.log r : ℝ) - Real.log r = 0 := sub_self _
    rw [hzero, intervalIntegral.integral_const_mul, q_term_integral_zero_q4k7]
    have hconj : ((‖a r‖ ^ 2 : ℝ) : ℂ) = a r * (starRingEnd ℂ) (a r) := by
      rw [Complex.mul_conj', Complex.ofReal_pow]
    rw [hconj]
    ring
  rw [hdiag]
  refine congrArg (fun z : ℂ => ((T - A : ℝ) : ℂ) * ((‖a r‖ ^ 2 : ℝ) : ℂ) + z) ?_
  apply Finset.sum_congr rfl
  intro s hs
  have hsr : s ≠ r := Finset.ne_of_mem_erase hs
  have hs1 : 1 ≤ s := hS s (Finset.mem_of_mem_erase hs)
  have hr1 : 1 ≤ r := hS r hr
  have hθ : (Real.log r : ℝ) - Real.log s ≠ 0 := by
    intro h
    apply hsr
    have h1 : Real.log (s : ℝ) = Real.log (r : ℝ) := by linarith
    have hpos_s : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    have hpos_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hlogs := Real.log_injOn_pos (Set.mem_Ioi.mpr hpos_s) (Set.mem_Ioi.mpr hpos_r) h1
    exact_mod_cast hlogs
  rw [intervalIntegral.integral_const_mul]
  have hintf := q_term_integral_ne_q4k7 A ((Real.log r : ℝ) - Real.log s) T hθ
  rw [hintf]

/-- LEAF. P0075 page 5, mean value display before display 2.9.
Dona, Helfgott and Zuniga Alterman Proposition 2.11 on pages 102 and 103
bounds the finite polynomial by its two coefficient moments. Its proof
uses the improved Hilbert inequality of Preissmann. This leaf has no
Appendix numerical coefficient estimate and no zeta remainder. -/
theorem polynomial_mean_value (T : ℝ) (hT : 10000 ≤ T) :
    (∫ t in (10 ^ 4 : ℝ)..T, ‖polynomial T t‖ ^ 2) ≤
      (T - 10000 + 4.133) * coefficientMoment T 2 + 8.265 * coefficientMoment T 1 := by
  have hT0 : 0 ≤ T := by linarith
  have hN10000 : 10000 ≤ ⌊T⌋₊ := by
    by_contra h
    have hlt : ⌊T⌋₊ < 10000 := Nat.lt_of_not_ge h
    have hTlt : T < (10000 : ℝ) := by
      simpa using Nat.lt_of_floor_lt hlt
    linarith
  set N : ℕ := ⌊T⌋₊ with hNdef
  have hN1 : 1 ≤ N := by omega
  set A : ℝ := (10 ^ 4 : ℝ) with hAdef
  have hA10000 : A = 10000 := by norm_num [A]
  have hAleT : A ≤ T := by rw [hA10000]; linarith
  let c : ℕ → ℝ := fun n => vonMangoldt n * selbergWeight T n
  let x : ℕ → ℝ := fun n => c n / (n : ℝ)
  let S : Finset ℕ := Finset.Icc 1 N
  let q : ℝ → ℂ := fun t => ∑ n ∈ S, ((x n : ℝ) : ℂ) *
    Complex.exp (-(Complex.I * ((Real.log n : ℝ) : ℂ)) * (t : ℂ))
  have hS_pos : ∀ n ∈ S, 1 ≤ n := by
    intro n hn
    exact (Finset.mem_Icc.mp hn).1
  have hpoly : ∀ t : ℝ, polynomial T t = q t := by
    intro t
    dsimp only [q, S, N]
    unfold polynomial
    apply Finset.sum_congr rfl
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have h := poly_term_eq_q4k7 T t n hn1
    dsimp only [x, c] at h ⊢
    rw [h]
  have hIntEq : (∫ t in A..T, ‖polynomial T t‖ ^ 2) =
      ∫ t in A..T, ‖q t‖ ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t _
    change ‖polynomial T t‖ ^ 2 = ‖q t‖ ^ 2
    rw [hpoly t]
  let I : ℝ := ∫ t in A..T, ‖polynomial T t‖ ^ 2
  have hI_nonneg : 0 ≤ I := by
    dsimp only [I]
    rw [hIntEq]
    exact intervalIntegral.integral_nonneg hAleT (fun t _ => by positivity)
  let raw : ℂ := ∑ r ∈ S, ∑ s ∈ S.erase r,
    ((x r : ℝ) : ℂ) * (starRingEnd ℂ) (((x s : ℝ) : ℂ)) *
      ((Complex.exp (-(Complex.I * ((Real.log r : ℝ) - Real.log s : ℝ) : ℂ) * (T : ℂ)) -
        Complex.exp (-(Complex.I * ((Real.log r : ℝ) - Real.log s : ℝ) : ℂ) * (A : ℂ))) /
        (-(Complex.I * (((Real.log r : ℝ) - Real.log s : ℝ) : ℂ))))
  have hIcplx : (I : ℂ) =
      ((T - A : ℝ) : ℂ) * ∑ n ∈ S, ((‖((x n : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) + raw := by
    dsimp only [I, raw]
    rw [hIntEq]
    have hexp := q_integral_expansion_q4k7 S (fun n : ℕ => ((x n : ℝ) : ℂ)) hS_pos A T
    simpa only [q] using hexp
  have hsum_norm_sq : (∑ n ∈ S, ((‖((x n : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ)) =
      ((∑ n ∈ S, (x n) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hIcplx' : (I : ℂ) =
      (((T - A) * (∑ n ∈ S, (x n) ^ 2) : ℝ) : ℂ) + raw := by
    rw [hIcplx, hsum_norm_sq, ← Complex.ofReal_mul]
  let z : ℝ → ℕ → ℂ := fun U r =>
    ((x r : ℝ) : ℂ) * Complex.exp (-(Complex.I * ((Real.log r : ℝ) : ℂ)) * (U : ℂ))
  let B : ℝ → ℂ := fun U => ∑ r ∈ S, ∑ s ∈ S.erase r,
    z U r * (starRingEnd ℂ) (z U s) /
      (((Real.log r : ℝ) - Real.log s : ℝ) : ℂ)
  have hraw_eq : raw = (B T - B A) / (-Complex.I) := by
    dsimp only [raw, B, z]
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro r hr
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s hs
    have hsr : s ≠ r := Finset.ne_of_mem_erase hs
    have hs1 : 1 ≤ s := hS_pos s (Finset.mem_of_mem_erase hs)
    have hr1 : 1 ≤ r := hS_pos r hr
    have hθ : (Real.log r : ℝ) - Real.log s ≠ 0 := by
      intro h
      apply hsr
      have h1 : Real.log (s : ℝ) = Real.log (r : ℝ) := by linarith
      have hpos_s : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
      have hpos_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
      have hlogs := Real.log_injOn_pos (Set.mem_Ioi.mpr hpos_s) (Set.mem_Ioi.mpr hpos_r) h1
      exact_mod_cast hlogs
    have hz_exp : ∀ U : ℝ,
        z U r * (starRingEnd ℂ) (z U s) =
          ((x r : ℝ) : ℂ) * ((x s : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * (((Real.log r : ℝ) - Real.log s : ℝ) : ℂ)) * (U : ℂ)) := by
      intro U
      dsimp only [z]
      have hconj_exp : (starRingEnd ℂ)
          (Complex.exp (-(Complex.I * ((Real.log s : ℝ) : ℂ)) * (U : ℂ))) =
          Complex.exp ((Complex.I * ((Real.log s : ℝ) : ℂ)) * (U : ℂ)) := by
        rw [← Complex.exp_conj]
        congr 1
        simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
        ring
      rw [map_mul, Complex.conj_ofReal, hconj_exp]
      have hmul_exp : Complex.exp (-(Complex.I * ((Real.log r : ℝ) : ℂ)) * (U : ℂ)) *
          Complex.exp ((Complex.I * ((Real.log s : ℝ) : ℂ)) * (U : ℂ)) =
          Complex.exp (-(Complex.I * (((Real.log r : ℝ) - Real.log s : ℝ) : ℂ)) * (U : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc
        ((x r : ℝ) : ℂ) * Complex.exp (-(Complex.I * ((Real.log r : ℝ) : ℂ)) * (U : ℂ)) *
            (((x s : ℝ) : ℂ) * Complex.exp ((Complex.I * ((Real.log s : ℝ) : ℂ)) * (U : ℂ)))
            = ((x r : ℝ) : ℂ) * ((x s : ℝ) : ℂ) *
                (Complex.exp (-(Complex.I * ((Real.log r : ℝ) : ℂ)) * (U : ℂ)) *
                  Complex.exp ((Complex.I * ((Real.log s : ℝ) : ℂ)) * (U : ℂ))) := by ring
        _ = _ := by rw [hmul_exp]
    rw [hz_exp T, hz_exp A]
    simp only [Complex.conj_ofReal]
    have hden : (((Real.log r : ℝ) - Real.log s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hθ
    have hI0 : (-Complex.I : ℂ) ≠ 0 := by simp
    have hden2 : (-(Complex.I * (((Real.log r : ℝ) - Real.log s : ℝ) : ℂ))) ≠ 0 := by
      rw [neg_ne_zero]
      exact mul_ne_zero Complex.I_ne_zero hden
    field_simp [hden, hI0, hden2]
  have hB_bound (U : ℝ) :
      ‖B U‖ ≤ Real.sqrt (10 + 4 * (Real.pi ^ 2 / 6)) *
        ∑ r ∈ S, (x r) ^ 2 / Real.log (1 + (r : ℝ)⁻¹) := by
    have h := weighted_hilbert_log_q4k7 N hN1 (z U)
    have hB_eq : B U = ∑ r ∈ Finset.Icc 1 N, ∑ s ∈ (Finset.Icc 1 N).erase r,
        z U r * (starRingEnd ℂ) (z U s) /
          (((Real.log r : ℝ) - Real.log s : ℝ) : ℂ) := by
      simp only [B, S]
    rw [hB_eq]
    refine h.trans_eq ?_
    congr 1
    apply Finset.sum_congr rfl
    intro r hr
    have hnorm : ‖z U r‖ ^ 2 = (x r) ^ 2 := by
      dsimp only [z]
      have hre : (-(Complex.I * ((Real.log r : ℝ) : ℂ)) * (U : ℂ)).re = 0 := by
        have h1 : (-(Complex.I * ((Real.log r : ℝ) : ℂ)) * (U : ℂ)) =
            Complex.I * ((-(Real.log r * U) : ℝ) : ℂ) := by
          push_cast
          ring
        rw [h1, Complex.I_mul_re, Complex.ofReal_im]
        norm_num
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, hre,
        Real.exp_zero, mul_one, sq_abs]
    rw [hnorm]
  have hraw_norm : ‖raw‖ ≤ 2 * Real.sqrt (10 + 4 * (Real.pi ^ 2 / 6)) *
      (∑ r ∈ S, (x r) ^ 2 / Real.log (1 + (r : ℝ)⁻¹)) := by
    rw [hraw_eq]
    have hnorm_div : ‖(B T - B A) / (-Complex.I)‖ = ‖B T - B A‖ := by
      rw [norm_div]
      simp
    rw [hnorm_div]
    calc
      ‖B T - B A‖ ≤ ‖B T‖ + ‖B A‖ := norm_sub_le _ _
      _ ≤ Real.sqrt (10 + 4 * (Real.pi ^ 2 / 6)) *
            (∑ r ∈ S, (x r) ^ 2 / Real.log (1 + (r : ℝ)⁻¹)) +
          Real.sqrt (10 + 4 * (Real.pi ^ 2 / 6)) *
            (∑ r ∈ S, (x r) ^ 2 / Real.log (1 + (r : ℝ)⁻¹)) :=
          add_le_add (hB_bound T) (hB_bound A)
      _ = 2 * Real.sqrt (10 + 4 * (Real.pi ^ 2 / 6)) *
            (∑ r ∈ S, (x r) ^ 2 / Real.log (1 + (r : ℝ)⁻¹)) := by ring
  have hsum_x_nonneg : 0 ≤ ∑ r ∈ S, (x r) ^ 2 :=
    Finset.sum_nonneg fun r hr => sq_nonneg _
  have hstep1 : I ≤ (T - A) * (∑ r ∈ S, (x r) ^ 2) + ‖raw‖ := by
    have h := norm_add_le
      ((((T - A) * (∑ r ∈ S, (x r) ^ 2) : ℝ) : ℂ)) raw
    rw [← hIcplx'] at h
    have hIeq : ‖(I : ℂ)‖ = I := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hI_nonneg]
    have hfirstnorm : ‖(((T - A) * (∑ r ∈ S, (x r) ^ 2) : ℝ) : ℂ)‖ =
        (T - A) * (∑ r ∈ S, (x r) ^ 2) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      exact mul_nonneg (by linarith) hsum_x_nonneg
    rw [hIeq, hfirstnorm] at h
    exact h
  have hstep2 : I ≤ (T - A) * (∑ r ∈ S, (x r) ^ 2) +
      2 * Real.sqrt (10 + 4 * (Real.pi ^ 2 / 6)) *
        (∑ r ∈ S, (x r) ^ 2 / Real.log (1 + (r : ℝ)⁻¹)) := by
    exact hstep1.trans (add_le_add_right hraw_norm _)
  have hM2 : (∑ r ∈ S, (x r) ^ 2) = coefficientMoment T 2 := by
    unfold coefficientMoment
    dsimp only [S, N, x, c]
    apply Finset.sum_congr rfl
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [div_pow]
  have hM1M2 : (∑ r ∈ S, (x r) ^ 2 / Real.log (1 + (r : ℝ)⁻¹)) ≤
      coefficientMoment T 1 + (1 / 2) * coefficientMoment T 2 := by
    have hterm : ∀ n ∈ S,
        (x n) ^ 2 / Real.log (1 + (n : ℝ)⁻¹) ≤
          c n ^ 2 / (n : ℝ) + (1 / 2) * (c n ^ 2 / (n : ℝ) ^ 2) := by
      intro n hn
      have hn1 : 1 ≤ n := hS_pos n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hinv := inv_log_gap_le_linear_q4k7 n hn1
      calc
        (x n) ^ 2 / Real.log (1 + (n : ℝ)⁻¹)
            = (x n) ^ 2 * (Real.log (1 + (n : ℝ)⁻¹))⁻¹ := by rw [div_eq_mul_inv]
        _ ≤ (x n) ^ 2 * ((n : ℝ) + 1 / 2) :=
              mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
        _ = c n ^ 2 / (n : ℝ) + (1 / 2) * (c n ^ 2 / (n : ℝ) ^ 2) := by
              dsimp only [x]
              field_simp [hn0.ne']
    calc
      (∑ r ∈ S, (x r) ^ 2 / Real.log (1 + (r : ℝ)⁻¹))
          ≤ ∑ r ∈ S, (c r ^ 2 / (r : ℝ) + (1 / 2) * (c r ^ 2 / (r : ℝ) ^ 2)) :=
            Finset.sum_le_sum hterm
      _ = coefficientMoment T 1 + (1 / 2) * coefficientMoment T 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            unfold coefficientMoment
            dsimp only [S, N, c]
            congr 1
            apply Finset.sum_congr rfl
            intro n hn
            simp only [pow_one]
  have hM1_nonneg : 0 ≤ coefficientMoment T 1 := by
    unfold coefficientMoment
    apply Finset.sum_nonneg
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact div_nonneg (sq_nonneg _) (pow_nonneg hnpos.le _)
  have hM2_nonneg : 0 ≤ coefficientMoment T 2 := by
    unfold coefficientMoment
    apply Finset.sum_nonneg
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact div_nonneg (sq_nonneg _) (pow_nonneg hnpos.le _)
  have hC := sqrt_hilbert_constant_le_q4k7
  have hC_nonneg : 0 ≤ Real.sqrt (10 + 4 * (Real.pi ^ 2 / 6)) := Real.sqrt_nonneg _
  have hstep3 : I ≤ (T - A) * coefficientMoment T 2 +
      2 * Real.sqrt (10 + 4 * (Real.pi ^ 2 / 6)) *
        (coefficientMoment T 1 + (1 / 2) * coefficientMoment T 2) := by
    calc
      I ≤ (T - A) * (∑ r ∈ S, (x r) ^ 2) +
          2 * Real.sqrt (10 + 4 * (Real.pi ^ 2 / 6)) *
            (∑ r ∈ S, (x r) ^ 2 / Real.log (1 + (r : ℝ)⁻¹)) := hstep2
      _ ≤ (T - A) * coefficientMoment T 2 +
          2 * Real.sqrt (10 + 4 * (Real.pi ^ 2 / 6)) *
            (coefficientMoment T 1 + (1 / 2) * coefficientMoment T 2) := by
            rw [hM2]
            exact add_le_add_right
              (mul_le_mul_of_nonneg_left hM1M2
                (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))) _
  have h1 : (T - A) * coefficientMoment T 2 ≤ (T - 10000) * coefficientMoment T 2 := by
    apply mul_le_mul_of_nonneg_right _ hM2_nonneg
    linarith [hA10000]
  have h2 : 2 * Real.sqrt (10 + 4 * (Real.pi ^ 2 / 6)) *
      (coefficientMoment T 1 + (1 / 2) * coefficientMoment T 2) ≤
      8.265 * coefficientMoment T 1 + 4.133 * coefficientMoment T 2 := by
    have h2C : 2 * Real.sqrt (10 + 4 * (Real.pi ^ 2 / 6)) ≤ 8.265 := by linarith
    have hC4 : Real.sqrt (10 + 4 * (Real.pi ^ 2 / 6)) ≤ 4.133 := by linarith
    have hmul1 := mul_le_mul_of_nonneg_right h2C hM1_nonneg
    have hmul2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC4 hM2_nonneg) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    nlinarith
  have hleftI := hstep3.trans (add_le_add h1 h2)
  dsimp only [I] at hleftI
  have hEq : (T - 10000) * coefficientMoment T 2 +
      (8.265 * coefficientMoment T 1 + 4.133 * coefficientMoment T 2) =
      (T - 10000 + 4.133) * coefficientMoment T 2 + 8.265 * coefficientMoment T 1 := by ring
  exact hleftI.trans (le_of_eq hEq)


/-- P0075 page 5 display 2.9 from the mean value input and the two Appendix inputs.
CONDITIONAL ON all three supplied inputs. -/
theorem polynomial_mean_square_of (hA1 : Additional122.lemmaA1_part2)
    (hA2 : Additional122.lemmaA2) (hRH : RiemannHypothesis) (T : ℝ)
    (hT : 4 * 10 ^ 13 ≤ T) :
    (∫ t in (10 ^ 4 : ℝ)..T, ‖polynomial T t‖ ^ 2) ≤
      0.8053 * T + 4.1325 * Real.log T ^ 2 - 8000 := by
  exact (polynomial_mean_value T (by linarith)).trans
    (mean_value_budget T _ _ (by linarith) (second_moment_of hA1 T (by linarith))
      (first_moment_of hA2 hRH T hT))

/-- Exact existing Decomp377a.polynomial_mean_square statement.
CONDITIONAL ON polynomial_mean_value and the inherited Appendix numerical
and prime-sum inputs. Proved finite identities replace their old sorry leaves.
The inherited Appendix arithmetic questions remain. -/
theorem polynomial_mean_square (hRH : RiemannHypothesis) (T : ℝ)
    (hT : 4 * 10 ^ 13 ≤ T) :
    (∫ t in (10 ^ 4 : ℝ)..T, ‖polynomial T t‖ ^ 2) ≤
      0.8053 * T + 4.1325 * Real.log T ^ 2 - 8000 := by
  have hA1 : Additional122.lemmaA1_part2 := by
    refine ⟨Additional122.mangoldt_sq_summable, ?_⟩
    exact DecompJ207.mangoldt_sum_bound PrimePowers272.mangoldt_sum_eq_prime_sum
      Summability272.prime_sum_le_part3 DecompJ207.lemmaA1_part3_assumed.2
  have hA2 : Additional122.lemmaA2 := by
    intro hRH' x hx
    have hsplit := Decomp377c.leaf_sum_split x hx
    have hpowers := FinitePrimePowers272.leaf_sum_prime_powers x hx
    have htheta := DecompJ611.leaf_theta_integral x hx hRH'
    have hnum := DecompJ207.lemmaA1_part3_assumed.2
    linarith
  exact polynomial_mean_square_of hA1 hA2 hRH T hT

end LeanLab.ChirreHagen2025.Decomp429c

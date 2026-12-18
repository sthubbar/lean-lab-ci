import LeanLab.LanguascoPintzZaccagnini2007.JutilaAveragedPrincipal864
import LeanLab.LanguascoPintzZaccagnini2007.JutilaCovarianceResidue869
import LeanLab.LanguascoPintzZaccagnini2007.JutilaLogCutoffs869
import LeanLab.LanguascoPintzZaccagnini2007.JutilaNativeCovariance869
import LeanLab.LanguascoPintzZaccagnini2007.JutilaPrincipalMean864
import LeanLab.LanguascoPintzZaccagnini2007.JutilaSmoothedCutoff869
import LeanLab.LanguascoPintzZaccagnini2007.JutilaWeightedRemainder864

/-!
Jutila 1977 pages 52 to 54, displays 3.4, 3.5 and 3.7.
The averaged covariance bounds the finite square at the inner endpoints.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Complex MeasureTheory
open scoped ComplexConjugate

set_option maxHeartbeats 1800000 in
/-- LEAF: Jutila 1977 pages 52 to 54, the upper bound for the bilinear form on the right of
display 3.7 with the weights `C(m, χ)` and `|η_j| = q_j / φ(q_j)` of page 54. This is the part
that page 54 does not print: it only says "starting from (3.7) and arguing as before". It adapts
the printed page 52 and 53 evaluation. Stated after the integration over `ξ, η` of 3.4 and 3.5 as
a mean value: some `M` and `N` in those ranges make the form `≪ J log² D + J² x^(2α - 2)`.
See the note above. Class HARD. -/
theorem leaf_jutila_bilinear_p54_1129 :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 100 → ∃ C D₀ : ℝ, 0 ≤ C ∧ ∀ α T Q : ℝ, 1 - ε ≤ α → α ≤ 1 → 1 ≤ T →
      D₀ ≤ Q ^ 2 * T →
      ∀ S : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ S, z ∈ jutilaRect481 α T Q ∧ z.1 ≠ 1) →
        (∀ z ∈ S, ∀ w ∈ S, z ≠ w →
          (⟨z.1, z.2.1⟩ : Σ r : ℕ, DirichletCharacter ℂ r) = ⟨w.1, w.2.1⟩ →
          1 / Real.log (Q ^ 2 * T) ≤ |z.2.2.im - w.2.2.im|) →
        ∀ η : (Σ r : ℕ, DirichletCharacter ℂ r × ℂ) → ℂ,
          (∀ z ∈ S, ‖η z‖ = (z.1 : ℝ) / Nat.totient z.1) →
          ∃ M N : ℝ, 0 < M ∧ M < N ∧
            jutZ1_1129 ε (Q ^ 2 * T) ^ (1 - ε) ≤ M ∧ M ≤ jutZ1_1129 ε (Q ^ 2 * T) ∧
            jutx1129 ε (Q ^ 2 * T) ≤ N ∧ N ≤ jutx1129 ε (Q ^ 2 * T) ^ (1 + ε) ∧
            ∑ m ∈ jutIdx1129 ε (Q ^ 2 * T), jutB1129 M N m *
                ‖∑ z ∈ S, η z * jutV1129 ε (Q ^ 2 * T) α z m‖ ^ 2 ≤
              C * ((S.card : ℝ) * Real.log (Q ^ 2 * T) ^ 2 +
                (S.card : ℝ) ^ 2 * jutx1129 ε (Q ^ 2 * T) ^ (2 * α - 2)) := by
  classical
  intro ε hε hε₁
  obtain ⟨K, hK, hpair⟩ := jutila_covariance_residue869 ε hε hε₁
  obtain ⟨Kp, hKp, hprincipal⟩ := jutila_averaged_principal_total864
  obtain ⟨Ke, hKe, herror⟩ := jutila_weighted_remainder_total864 ε hε hε₁
  let κ := ε / 2
  let Cp := Kp * (4 + κ⁻¹)
  let Ce := Ke * K
  refine ⟨Cp + Ce, Real.exp 3, by dsimp [Cp, Ce, κ]; positivity, ?_⟩
  intro α T Q hα hα₁ hT hD S hS hspace η hη
  let Z := Σ q : ℕ, DirichletCharacter ℂ q × ℂ
  let D := Q ^ 2 * T
  let R := jutR1129 ε D
  let z₁ := jutZ1_1129 ε D
  let x₁ := jutx1129 ε D
  let a := (1 - ε) * Real.log z₁
  let b := Real.log z₁
  let u := Real.log x₁
  let v := (1 + ε) * u
  let s (j : Z) := j.2.2 - (α : ℂ)
  let t (j k : Z) := s j + conj (s k)
  let label (j : Z) : Σ q : ℕ, DirichletCharacter ℂ q := ⟨j.1, j.2.1⟩
  let B (q : ℕ) := (range (⌊R⌋₊ + 1)).filter (fun r => r.Coprime q ∧ Squarefree r)
  let A (q : ℕ) := ∑ r ∈ B q, (Nat.totient r : ℝ) / (r : ℝ) ^ 2
  let euler (q : ℕ) : ℂ := ∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹)
  let G := jutSmoothCovariance869 ε D α
  let residueAt (j k : Z) (x y : ℝ) :=
    residue (fun w => Lfun481 (1 : DirichletCharacter ℂ j.1) (1 + t j k + w) *
      ((Real.exp y : ℂ) ^ w - (Real.exp x : ℂ) ^ w) * Gamma w) (-t j k)
  let P (j k : Z) (y : ℝ) := if label j = label k then (A j.1 : ℂ) * residueAt j k 0 y else 0
  let E (j k : Z) (y : ℝ) := G j k y - P j k y
  let mean (F : ℝ → ℂ) :=
    (∫ y : ℝ in u..v, F y) / (↑(v - u) : ℂ) -
      (∫ x : ℝ in a..b, F x) / (↑(b - a) : ℂ)
  let J (z : ℂ) := if z = 0 then (↑((u + v - a - b) / 2) : ℂ)
    else Gamma (-z) *
      ((∫ x : ℝ in u..v, Complex.exp ((-z) * x)) / (↑(v - u) : ℂ) -
        (∫ x : ℝ in a..b, Complex.exp ((-z) * x)) / (↑(b - a) : ℂ))
  have hDexp : Real.exp 3 ≤ D := hD
  have hDpos := (Real.exp_pos 3).trans_le hDexp
  have hD4 : 4 ≤ D := (by linarith [Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num)] :
    (4 : ℝ) ≤ Real.exp 3).trans hDexp
  have hD1 : 1 < D := by linarith
  have hlog := Real.log_pos hD1
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hR : R ≤ D := Real.rpow_le_self_of_one_le hD1.le (by linarith)
  have hz₁ : 0 < z₁ := Real.rpow_pos_of_pos hDpos _
  have hx₁ : 0 < x₁ := by change 0 < D ^ (1 + 12 * ε) * Real.log D ^ 2; positivity
  obtain ⟨ha, hbu, hab', huv', hspan⟩ := jutila_log_cutoff_bounds869 hε hε₁ hDexp
  have hab : a < b := sub_pos.mp ((mul_pos hκ hlog).trans_le hab')
  have huv : u < v := sub_pos.mp ((mul_pos hκ hlog).trans_le huv')
  have hMa : Real.exp a = z₁ ^ (1 - ε) := by
    change Real.exp ((1 - ε) * Real.log z₁) = _
    rw [Real.rpow_def_of_pos hz₁, mul_comm]
  have hMb : Real.exp b = z₁ := Real.exp_log hz₁
  have hNu : Real.exp u = x₁ := Real.exp_log hx₁
  have hNv : Real.exp v = x₁ ^ (1 + ε) := by
    change Real.exp ((1 + ε) * Real.log x₁) = _
    rw [Real.rpow_def_of_pos hx₁, mul_comm]
  have hq (j : Z) (hj : j ∈ S) : 1 ≤ j.1 ∧ (j.1 : ℝ) ≤ D := by
    have hj' := (hS j hj).1
    have hq1 : (1 : ℝ) ≤ j.1 := by exact_mod_cast hj'.1
    have hQ1 : 1 ≤ Q := hq1.trans hj'.2.1
    have hQ2 : Q ≤ Q ^ 2 := by
      rw [pow_two]
      exact le_mul_of_one_le_right (zero_le_one.trans hQ1) hQ1
    exact ⟨hj'.1, hj'.2.1.trans (hQ2.trans (le_mul_of_one_le_right (sq_nonneg Q) hT))⟩
  have hs (j : Z) (hj : j ∈ S) : 0 ≤ (s j).re ∧ (s j).re ≤ 1 / 4 := by
    simp only [s, sub_re, ofReal_re]
    constructor
    · exact sub_nonneg.mpr (hS j hj).1.2.2.2.2.1
    · linarith [(hS j hj).1.2.2.2.2.2.1]
  have hspacing (j : Z) (hj : j ∈ S) (k : Z) (hk : k ∈ S) (hne : j ≠ k)
      (hl : label j = label k) : 1 / Real.log D ≤ |(s j).im - (s k).im| := by
    simpa only [s, sub_im, ofReal_im, sub_zero] using hspace j hj k hk hne hl
  have ht (j : Z) (hj : j ∈ S) (k : Z) (hk : k ∈ S) : (t j k).re < 1 := by
    simp only [t, add_re, conj_re]
    linarith [(hs j hj).2, (hs k hk).2]
  let g (z : ℂ) (y : ℝ) := if z = 0 then (y : ℂ) else Gamma (-z) * Complex.exp ((-z) * y)
  have hres (j : Z) (hj : j ∈ S) (k : Z) (hk : k ∈ S) (x y : ℝ) :
      residueAt j k x y = euler j.1 * (g (t j k) y - g (t j k) x) := by
    letI : NeZero j.1 := ⟨Nat.ne_of_gt (hq j hj).1⟩
    dsimp only [residueAt]
    simp only [Lfun481, NeZero.ne j.1, dite_false]
    rw [jutila_principal_pole_residue864 j.1 (t j k) (ht j hj k hk) _ _
      (Real.exp_pos _) (Real.exp_pos _)]
    have hpow (r : ℝ) : (Real.exp r : ℂ) ^ (-t j k) =
        Complex.exp ((-t j k) * r) := by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos r).ne'),
        ← Complex.ofReal_log (Real.exp_pos r).le, Real.log_exp, mul_comm]
    by_cases hz : t j k = 0
    · simp [g, euler, hz]
    · simp only [g, euler, ite_eq_right hz]
      rw [hpow, hpow, mul_sub]
  have hP (j : Z) (hj : j ∈ S) (k : Z) (hk : k ∈ S) : Continuous (P j k) := by
    unfold P
    split_ifs with he
    · simp_rw [hres j hj k hk]
      have hg : Continuous (g (t j k)) := by
        by_cases hz : t j k = 0 <;> simp only [g, hz, ite_true, ite_false] <;> fun_prop
      exact continuous_const.mul (continuous_const.mul (hg.sub continuous_const))
    · exact continuous_const
  have hG (j : Z) (hj : j ∈ S) (k : Z) (hk : k ∈ S) {l r : ℝ} (hlr : l ≤ r) :
      IntervalIntegrable (G j k) volume l r :=
    jutila_smooth_covariance_integrable869 hDpos.le hlr j k
      (sub_nonneg.mp (hs j hj).1) (sub_nonneg.mp (hs k hk).1)
  have hGdiff (j : Z) (hj : j ∈ S) (k : Z) (hk : k ∈ S) (x y : ℝ) :
      G j k y - G j k x = ∑' n : ℕ, (jutB1129 (Real.exp x) (Real.exp y) n : ℂ) *
        (jutV1129 ε D α j n * conj (jutV1129 ε D α k n)) :=
    jutila_smooth_covariance_difference869 (ε := ε) (α := α) hDpos.le j k
      (sub_nonneg.mp (hs j hj).1) (sub_nonneg.mp (hs k hk).1)
  have hE (j : Z) (hj : j ∈ S) (k : Z) (hk : k ∈ S) :
      ‖mean (E j k)‖ ≤ K * D ^ (1 / 2 : ℝ) * (Real.exp a) ^ (ε - 1) * R ^ 2 := by
    apply jutila_average_pair_error869 hab huv (E j k)
      ((hG j hj k hk hab.le).sub ((hP j hj k hk).intervalIntegrable a b))
      ((hG j hj k hk huv.le).sub ((hP j hj k hk).intervalIntegrable u v))
    intro x hx y hy
    have hxy : x ≤ y := hx.2.le.trans (hbu.le.trans hy.1.le)
    have hv := hpair α T Q (Real.exp x) (Real.exp y) hα hT (Real.exp_pos _)
      (Real.exp_le_exp.mpr hxy) j k (hS j hj).1 (hS k hk).1
    have hp : P j k y - P j k x =
        if label j = label k then (A j.1 : ℂ) * residueAt j k x y else 0 := by
      unfold P
      split_ifs
      · simp_rw [hres j hj k hk]
        ring
      · simp
    change ‖G j k y - P j k y - (G j k x - P j k x)‖ ≤ _
    rw [show G j k y - P j k y - (G j k x - P j k x) =
      (G j k y - G j k x) - (P j k y - P j k x) by ring, hp, hGdiff j hj k hk x y]
    refine hv.trans ?_
    have hrpow := Real.rpow_le_rpow_of_nonpos (Real.exp_pos a)
      (Real.exp_le_exp.mpr hx.1.le) (show ε - 1 ≤ 0 by linarith)
    gcongr
  have hPmean (j : Z) (hj : j ∈ S) (k : Z) (hk : k ∈ S) :
      mean (P j k) = if label j = label k then (A j.1 : ℂ) * euler j.1 * J (t j k) else 0 := by
    by_cases h : label j = label k
    · letI : NeZero j.1 := ⟨Nat.ne_of_gt (hq j hj).1⟩
      have hm := jutila_principal_residue_average864 (q := j.1) (t j k)
        (ht j hj k hk) 0 a b u v hab huv
      change _ = euler j.1 * J (t j k) at hm
      have hm' : mean (residueAt j k 0) = euler j.1 * J (t j k) := by
        simpa only [mean, residueAt, Lfun481, NeZero.ne j.1, dite_false] using hm
      simp only [mean, P, ite_eq_left h, intervalIntegral.integral_const_mul]
      change (A j.1 : ℂ) * _ / _ - (A j.1 : ℂ) * _ / _ =
        (A j.1 : ℂ) * euler j.1 * J (t j k)
      rw [mul_div_assoc, mul_div_assoc, ← mul_sub]
      change (A j.1 : ℂ) * mean (residueAt j k 0) = _
      rw [hm', mul_assoc]
    · simp [mean, P, h]
  have hA (q : ℕ) : 0 ≤ A q := sum_nonneg fun _ _ => by positivity
  have heuler (q : ℕ) (hq : 1 ≤ q) : ‖euler q‖ = (Nat.totient q : ℝ) / q := by
    have heq : euler q = (↑(∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)) : ℂ) := by
      simp [euler, Complex.ofReal_prod]
    rw [heq, ← jut_totient_prod1129 q hq, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  have hsplit (j : Z) (hj : j ∈ S) (k : Z) (hk : k ∈ S) :
      mean (G j k) = mean (P j k) + mean (E j k) := by
    change mean (G j k) = mean (P j k) + mean (fun y => G j k y - P j k y)
    dsimp only [mean]
    rw [intervalIntegral.integral_sub (hG j hj k hk huv.le) ((hP j hj k hk).intervalIntegrable u v),
      intervalIntegral.integral_sub (hG j hj k hk hab.le) ((hP j hj k hk).intervalIntegrable a b)]
    ring
  let c (j k : Z) := η j * conj (η k)
  have hpairP :
      (∑ j ∈ S, ∑ k ∈ S, ‖c j k * mean (P j k)‖) ≤ Cp * (S.card : ℝ) * Real.log D ^ 2 := by
    have hp := hprincipal S label (fun (z : Σ q : ℕ, DirichletCharacter ℂ q) => z.1)
      s D R κ 4 a b u v hD4 hR hκ (by norm_num) ha hbu.le hab' huv' hspan hq hs hspacing
    refine le_trans ?_ hp
    apply sum_le_sum
    intro j hj
    rw [Finset.sum_filter]
    apply sum_le_sum
    intro k hk
    rw [hPmean j hj k hk]
    by_cases hl : label k = label j
    · have hqeq : k.1 = j.1 :=
        congrArg (fun w : Σ q : ℕ, DirichletCharacter ℂ q => w.1) hl
      have hdiag : (∑ r ∈ B j.1, ∑ r' ∈ B j.1,
          (∑ d ∈ (r * r').divisors, jutH1129 (fun p => 1 - (p : ℝ)) r r' d / d) /
            ((r : ℝ) * r')) = A j.1 := by
        simpa only [B, A, and_assoc, and_left_comm, and_comm, and_self] using
          jutila_c_diagonal_task855 R j.1 j.1
      rw [ite_eq_left hl, ite_eq_left hl.symm]
      change ‖c j k * ((A j.1 : ℂ) * euler j.1 * J (t j k))‖ ≤
        ((j.1 : ℝ) / Nat.totient j.1) ^ 2 * ((Nat.totient j.1 : ℝ) / j.1) *
          (∑ r ∈ B j.1, ∑ r' ∈ B j.1,
            (∑ d ∈ (r * r').divisors, jutH1129 (fun p => 1 - (p : ℝ)) r r' d / d) /
              ((r : ℝ) * r')) * ‖J (t j k)‖
      simp only [c, norm_mul, norm_conj, hη j hj, hη k hk, hqeq, Complex.norm_real,
        Real.norm_of_nonneg (hA _), heuler _ (hq j hj).1, hdiag]
      ring_nf
      exact le_rfl
    · simp [hl, Ne.symm hl, c]
  have hpairE :
      (∑ j ∈ S, ∑ k ∈ S, ‖c j k * mean (E j k)‖) ≤
        Ce * (S.card : ℝ) ^ 2 * x₁ ^ (2 * α - 2) := by
    have hDexp1 : Real.exp 1 ≤ D := (Real.exp_le_exp.mpr (by norm_num)).trans hDexp
    have hbnd := herror S (fun j : Z => j.1) η (fun j k => mean (E j k)) D α (Real.exp a) K
      hDexp1 hα hα₁ (le_of_eq hMa.symm) hK.le (fun j hj => ⟨(hq j hj).1, (hq j hj).2, hη j hj⟩) hE
    simpa only [c, norm_mul, norm_conj, Ce, x₁] using hbnd
  let V (n : ℕ) := ‖∑ j ∈ S, η j * jutV1129 ε D α j n‖ ^ 2
  let F := ∑ n ∈ jutIdx1129 ε D, V n * jutB1129 (Real.exp b) (Real.exp u) n
  let C (y : ℝ) := ∑ j ∈ S, ∑ k ∈ S, c j k * G j k y
  have hInner {l r : ℝ} (hlr : l ≤ r) (j : Z) (hj : j ∈ S) :
      IntervalIntegrable (fun y => ∑ k ∈ S, c j k * G j k y) volume l r := by
    have hf : (∑ k ∈ S, fun y => c j k * G j k y) =
        fun y => ∑ k ∈ S, c j k * G j k y := by
      funext y
      simp only [Finset.sum_apply]
    rw [← hf]
    exact IntervalIntegrable.sum S (fun k hk => (hG j hj k hk hlr).const_mul (c j k))
  have hC {l r : ℝ} (hlr : l ≤ r) : IntervalIntegrable C volume l r := by
    have hf : (∑ j ∈ S, fun y => ∑ k ∈ S, c j k * G j k y) = C := by
      funext y
      simp only [C, Finset.sum_apply]
    rw [← hf]
    exact IntervalIntegrable.sum S (hInner hlr)
  have hCmean : mean C = ∑ j ∈ S, ∑ k ∈ S, c j k * mean (G j k) := by
    dsimp only [mean, C]
    rw [intervalIntegral.integral_finsetSum (hInner huv.le),
        intervalIntegral.integral_finsetSum (hInner hab.le)]
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [intervalIntegral.integral_finsetSum (fun k hk => (hG j hj k hk huv.le).const_mul _),
        intervalIntegral.integral_finsetSum (fun k hk => (hG j hj k hk hab.le).const_mul _)]
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  have hF : F ≤ (mean C).re := by
    apply jutila_average_pair_lower869 hab huv C (hC hab.le) (hC huv.le)
    intro x hx y hy
    have hxy := hx.2.trans (hbu.trans hy.1)
    have hcut := jutila_native_covariance_extension869 ε D α (Real.exp x) (Real.exp y)
      hDpos.le (Real.exp_pos _) (Real.exp_lt_exp.mpr hxy) S η
      (fun j hj => sub_nonneg.mp (hs j hj).1)
    have hxy' (n : ℕ) : jutB1129 (Real.exp b) (Real.exp u) n ≤
        jutB1129 (Real.exp x) (Real.exp y) n := by
      have hmono (t r : ℝ) (h : t ≤ r) :
          Real.exp (-((n : ℝ) / Real.exp t)) ≤ Real.exp (-((n : ℝ) / Real.exp r)) :=
        Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left (Nat.cast_nonneg n)
          (Real.exp_pos _) (Real.exp_le_exp.mpr h)))
      unfold jutB1129
      exact div_le_div_of_nonneg_right (sub_le_sub (hmono u y hy.1.le) (hmono x b hx.2.le))
        (Nat.cast_nonneg n)
    refine (sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hxy' n) (sq_nonneg _)).trans ?_
    have hrewrite : C y - C x = ∑ j ∈ S, ∑ k ∈ S, c j k * (G j k y - G j k x) := by
      simp only [C, mul_sub, Finset.sum_sub_distrib]
    rw [hrewrite]
    have hcut' : (∑ n ∈ jutIdx1129 ε D, V n * jutB1129 (Real.exp x) (Real.exp y) n) ≤
        (∑ j ∈ S, ∑ k ∈ S, c j k * ∑' n,
          (jutB1129 (Real.exp x) (Real.exp y) n : ℂ) *
            (jutV1129 ε D α j n * conj (jutV1129 ε D α k n))).re := by
      simpa only [V, c, mul_comm (jutB1129 (Real.exp x) (Real.exp y) _)] using hcut
    refine hcut'.trans_eq ?_
    congr 1
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro k hk
    rw [hGdiff j hj k hk x y]
  have hcap : (mean C).re ≤ Cp * (S.card : ℝ) * Real.log D ^ 2 +
      Ce * (S.card : ℝ) ^ 2 * x₁ ^ (2 * α - 2) := by
    rw [hCmean]
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    calc
      _ ≤ ∑ j ∈ S, ∑ k ∈ S, ‖c j k * mean (G j k)‖ :=
        sum_le_sum fun _ _ => norm_sum_le _ _
      _ ≤ (∑ j ∈ S, ∑ k ∈ S, ‖c j k * mean (P j k)‖) +
          ∑ j ∈ S, ∑ k ∈ S, ‖c j k * mean (E j k)‖ := by
        simp only [← Finset.sum_add_distrib]
        exact sum_le_sum fun j hj => sum_le_sum fun k hk => by
          rw [hsplit j hj k hk, mul_add]
          exact norm_add_le _ _
      _ ≤ _ := add_le_add hpairP hpairE
  refine ⟨Real.exp b, Real.exp u, Real.exp_pos _, Real.exp_lt_exp.mpr hbu, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hMa]
    exact Real.exp_le_exp.mpr hab.le
  · exact le_of_eq hMb
  · exact le_of_eq hNu.symm
  · rw [← hNv]
    exact Real.exp_le_exp.mpr huv.le
  · simp only [mul_comm (jutB1129 (Real.exp b) (Real.exp u) _)]
    refine (hF.trans hcap).trans ?_
    have hp : 0 ≤ (S.card : ℝ) * Real.log D ^ 2 := by positivity
    have he : 0 ≤ (S.card : ℝ) ^ 2 * x₁ ^ (2 * α - 2) := by positivity
    have hp' : 0 ≤ Cp := by dsimp [Cp]; positivity
    have he' : 0 ≤ Ce := by dsimp [Ce]; positivity
    nlinarith only [mul_nonneg hp he', mul_nonneg he hp']

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.leaf_jutila_bilinear_p54_1129

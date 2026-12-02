import LeanLab.ExceptionalSet.SPLIT_s5_S5_04b_large_m
import LeanLab.KumchevLiu2007.QuadraticEnergy674

/-! The quadratic case of Karacuba's Weyl sum estimate. AI wrote the Lean code. -/

namespace LeanLab.ExceptionalSet.Task753

open Finset
open LeanLab.ExceptionalSet.U1539
open LeanLab.ExceptionalSet.U1539.KaracubaSplit
open LeanLab.PNTPort.LargeSieve (e e_add e_neg e_zero norm_e)
open LeanLab.PNTPort.Vinogradov (G G_mono G_nonneg norm_sum_Ioc_e_le sum_G_le)

/-- One Weyl difference bounds the square of the norm by a capped reciprocal sum.
Vaughan 1981, pages 10 and 11, Lemma 2.3. -/
theorem quadratic_sum_sq_le (P m : ℕ) (hm : 0 < m) (A B : ℝ) :
    ‖∑ x ∈ Icc 1 P, eC ((m : ℝ) * (A * x ^ 2 + B * x))‖ ^ 2 ≤
      P + 2 * ∑ j ∈ Icc 1 (2 * m * P), G P (A * j) := by
  let f (j : ℕ) : ℝ := (m : ℝ) * (A * (j + 1 : ℝ) ^ 2 + B * (j + 1 : ℝ))
  let F (i j : ℕ) : ℝ := (e (f j - f i)).re
  have hphase (x : ℝ) : eC x = e x := by
    unfold eC e
    congr 1
    push_cast
    ring
  have hsum : (∑ x ∈ Icc 1 P, eC ((m : ℝ) * (A * x ^ 2 + B * x))) =
      ∑ j ∈ range P, e (f j) := by
    refine sum_nbij' (fun x : ℕ => x - 1) (fun j : ℕ => j + 1) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_Icc, mem_range] at *
      omega
    · intro j hj
      simp only [mem_Icc, mem_range] at *
      omega
    · intro x hx
      simp only [mem_Icc] at hx
      omega
    · intro j _
      omega
    · intro x hx
      simp only [mem_Icc] at hx
      rw [hphase]
      have hidx : ((x - 1 : ℕ) : ℝ) + 1 = (x : ℝ) := by
        rw [Nat.cast_sub hx.1, Nat.cast_one, sub_add_cancel]
      simp only [f, hidx]
  have hsym (i j : ℕ) : F i j = F j i := by
    dsimp [F]
    rw [show f j - f i = -(f i - f j) by ring, e_neg]
    exact Complex.conj_re _
  have hsq : ‖∑ j ∈ range P, e (f j)‖ ^ 2 =
      ∑ i ∈ range P, ∑ j ∈ range P, F i j := by
    let S := ∑ j ∈ range P, e (f j)
    have h := congrArg Complex.re (Complex.mul_conj' S)
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at h
    rw [← h]
    simp only [S, map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hsym i j]
    change (e (f i) * (starRingEnd ℂ) (e (f j))).re = (e (f i - f j)).re
    rw [← e_neg, ← e_add, sub_eq_add_neg]
  have hdiag : (∑ i ∈ range P, F i i) = (P : ℝ) := by
    simp [F, e_zero]
  have hgap (d : ℕ) :
      (∑ i ∈ range (P - d), F i (i + d)) ≤ G P (A * (2 * m * d : ℕ)) := by
    let t : ℝ := A * (2 * m * d : ℕ)
    let c : ℝ := (m : ℝ) * (A * (d : ℝ) ^ 2 + B * d)
    have hdiff (i : ℕ) : f (i + d) - f i = (i + 1 : ℝ) * t + c := by
      dsimp [f, t, c]
      push_cast
      ring
    have hlinear :
        (∑ i ∈ range (P - d), e ((i + 1 : ℝ) * t)) =
          ∑ x ∈ Ioc 0 (0 + (P - d)), e ((x : ℝ) * t) := by
      refine sum_nbij' (fun i : ℕ => i + 1) (fun x : ℕ => x - 1) ?_ ?_ ?_ ?_ ?_
      · intro i hi
        simp only [mem_range, mem_Ioc] at *
        omega
      · intro x hx
        simp only [mem_range, mem_Ioc] at *
        omega
      · intro i _
        omega
      · intro x hx
        simp only [mem_Ioc] at hx
        omega
      · intro i _
        simp
    calc
      _ = ((∑ i ∈ range (P - d), e ((i + 1 : ℝ) * t)) * e c).re := by
        rw [Finset.sum_mul, Complex.re_sum]
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [F]
        rw [← e_add, hdiff]
      _ ≤ ‖(∑ i ∈ range (P - d), e ((i + 1 : ℝ) * t)) * e c‖ := Complex.re_le_norm _
      _ = ‖∑ x ∈ Ioc 0 (0 + (P - d)), e ((x : ℝ) * t)‖ := by
        rw [norm_mul, norm_e, mul_one, hlinear]
      _ ≤ G (P - d : ℕ) t := norm_sum_Ioc_e_le 0 (P - d) t
      _ ≤ G P t := G_mono (by exact_mod_cast Nat.sub_le P d) t
  have hinj : Function.Injective fun d : ℕ => 2 * m * d := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide) hm) hij
  have hsubset : (Icc 1 P).image (fun d : ℕ => 2 * m * d) ⊆ Icc 1 (2 * m * P) := by
    intro j hj
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hj
    have ⟨hd1, hdP⟩ := mem_Icc.mp hd
    exact mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos (by decide) hm) (by omega),
      Nat.mul_le_mul_left _ hdP⟩
  have hnonneg (j : ℕ) : 0 ≤ G P (A * j) := G_nonneg (Nat.cast_nonneg P) _
  rw [hsum, hsq, LeanLab.KumchevLiu2007.Task674.sum_symmetric_pairs_by_gap F P hsym, hdiag]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc
    _ ≤ ∑ d ∈ Icc 1 P, G P (A * (2 * m * d : ℕ)) :=
      Finset.sum_le_sum fun d _ => hgap d
    _ = ∑ j ∈ (Icc 1 P).image (fun d : ℕ => 2 * m * d), G P (A * j) :=
      by rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun j _ _ => hnonneg j)


/-- In the small frequency range the quadratic estimate absorbs a shift loss of two. -/
theorem quadratic_small_m_with_margin (m P : ℕ) (hm : 0 < m) (hP : 0 < P) (A B : ℝ)
    (a : ℤ) (q : ℕ) (θ : ℝ) (hg : Int.gcd a q = 1)
    (hq : 1 < q) (hqP : (q : ℝ) < (P : ℝ) ^ (2 : ℕ)) (hθ : |θ| ≤ 1)
    (hA : A = a / q + θ / (q : ℝ) ^ 2)
    (hsmall : (m : ℝ) < (P : ℝ) ^ (karTau P q 2 / 2)) :
    let τ := karTau P q 2
    let l := Real.log (24 / τ)
    let ρ := τ / (3 * l)
    ‖∑ x ∈ Icc 1 P, eC ((m : ℝ) * (A * x ^ 2 + B * x))‖ + 2 <
      (8 : ℝ) ^ (l / 2) * (m : ℝ) ^ (2 * ρ / τ) * (P : ℝ) ^ (1 - ρ) := by
  intro τ l ρ
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hPr : (1 : ℝ) < P := by
    have hPN : 1 < P := by
      by_contra h
      have hP1 : P = 1 := by omega
      rw [hP1, Nat.cast_one, one_pow] at hqP
      exact (not_lt_of_ge (by exact_mod_cast hq.le : (1 : ℝ) ≤ q)) hqP
    exact_mod_cast hPN
  have hp0 : (0 : ℝ) < P := by linarith
  have hqr : (1 : ℝ) < q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  obtain ⟨hτ0, hτ1⟩ := s5_04_karTau_pos_le_one P q 2 hPr hqr hqP
  change 0 < τ at hτ0
  change τ ≤ 1 at hτ1
  have hm_small : (m : ℝ) ≤ (P : ℝ) ^ (τ / 2) := hsmall.le
  obtain ⟨hql, hqu⟩ : (P : ℝ) ^ τ ≤ q ∧ (q : ℝ) ≤ (P : ℝ) ^ (2 - τ) := by
    have hpow : (P : ℝ) ^ (Real.log q / Real.log P) = q := by
      rw [Real.rpow_def_of_pos hp0, mul_div_cancel₀ _ (Real.log_pos hPr).ne', Real.exp_log hq0]
    have hleft : (P : ℝ) ^ τ ≤ P := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hPr.le hτ1
    have hright : (P : ℝ) ≤ (P : ℝ) ^ (2 - τ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hPr.le (show (1 : ℝ) ≤ 2 - τ by linarith)
    by_cases h : (q : ℝ) ≤ P
    · refine ⟨?_, h.trans hright⟩
      simpa [τ, karTau, h] using hpow.le
    · refine ⟨hleft.trans (le_of_lt (lt_of_not_ge h)), ?_⟩
      dsimp [τ]
      unfold karTau
      rw [ite_eq_right h, show (2 : ℕ) - 1 = 1 by decide, pow_one, ite_eq_right h]
      push_cast
      rw [show 2 - ((2 : ℝ) - Real.log q / Real.log P) = Real.log q / Real.log P by ring, hpow]
  have hPl : (P : ℝ) ≤ (P : ℝ) ^ (2 - τ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hPr.le (show (1 : ℝ) ≤ 2 - τ by linarith)
  have hpq : (P : ℝ) ^ (2 : ℕ) / q ≤ (P : ℝ) ^ (2 - τ) := by
    rw [← Real.rpow_two, Real.rpow_sub hp0]
    exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hp0 _) hql
  have hApprox : |A - a / q| ≤ 1 / (q : ℝ) ^ 2 := by
    rw [hA, add_sub_cancel_left, abs_div, abs_of_nonneg (by positivity : 0 ≤ (q : ℝ) ^ 2)]
    exact div_le_div_of_nonneg_right hθ (by positivity)
  have hG := sum_G_le (by omega : 1 ≤ q) (Int.isCoprime_iff_gcd_eq_one.mpr hg) hApprox
    (2 * m * P) (Y := (P : ℝ)) (Nat.cast_nonneg P)
  push_cast at hG
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg hqr.le
  have hlogP : 0 ≤ Real.log P := Real.log_nonneg hPr.le
  have hlogqP : Real.log q ≤ 2 * Real.log P := by
    calc
      _ ≤ Real.log ((P : ℝ) ^ (2 : ℕ)) := Real.log_le_log hq0 hqP.le
      _ = _ := by rw [Real.log_pow]; norm_num
  let S := ‖∑ x ∈ Icc 1 P, eC ((m : ℝ) * (A * x ^ 2 + B * x))‖
  have hS : S ^ 2 ≤ (31 + 12 * Real.log P) * (m : ℝ) * (P : ℝ) ^ (2 - τ) := by
    calc
      _ ≤ (P : ℝ) + 2 * ∑ j ∈ Icc 1 (2 * m * P), G P (A * j) :=
        quadratic_sum_sq_le P m hm A B
      _ ≤ P + 2 * (((2 * m * P : ℝ) / q + 1) * (4 * P + q * (1 + Real.log q))) := by
        gcongr
      _ = 9 * P + 16 * m * ((P : ℝ) ^ 2 / q) +
          4 * m * (1 + Real.log q) * P + 2 * (1 + Real.log q) * q := by
        field_simp
        ring
      _ ≤ 9 * (P : ℝ) ^ (2 - τ) + 16 * m * (P : ℝ) ^ (2 - τ) +
          4 * m * (1 + Real.log q) * (P : ℝ) ^ (2 - τ) +
          2 * (1 + Real.log q) * (P : ℝ) ^ (2 - τ) := by
        gcongr
      _ ≤ (31 + 12 * Real.log P) * m * (P : ℝ) ^ (2 - τ) := by
        have h1 : 0 ≤ (P : ℝ) ^ (2 - τ) := by positivity
        have h2 : 0 ≤ 1 + Real.log q := by linarith
        have hlm := mul_le_mul_of_nonneg_right hlogqP hm0
        have hqm := mul_le_mul_of_nonneg_left hm1 h2
        have hpre : 9 + 16 * (m : ℝ) + 4 * m * (1 + Real.log q) + 2 * (1 + Real.log q) ≤
            (31 + 12 * Real.log P) * m := by linarith
        calc
          _ = (9 + 16 * (m : ℝ) + 4 * m * (1 + Real.log q) + 2 * (1 + Real.log q)) *
              (P : ℝ) ^ (2 - τ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hpre h1
  have hR : 1 ≤ (P : ℝ) ^ (τ / 4) := Real.one_le_rpow hPr.le (by positivity)
  have hlP : Real.log P ≤ (4 / τ) * (P : ℝ) ^ (τ / 4) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp0 (τ / 4))
    rw [Real.log_rpow hp0] at h
    rw [show 4 / τ * (P : ℝ) ^ (τ / 4) = (P : ℝ) ^ (τ / 4) / (τ / 4) by ring,
      le_div_iff₀ (by positivity : 0 < τ / 4)]
    linarith
  have hconst : 31 + 12 * Real.log P ≤ (79 / τ) * (P : ℝ) ^ (τ / 4) := by
    have h31 : (31 : ℝ) ≤ 31 / τ := by
      rw [le_div_iff₀ hτ0]
      linarith
    have h31' : (31 : ℝ) ≤ (31 / τ) * (P : ℝ) ^ (τ / 4) := by
      exact h31.trans (le_mul_of_one_le_right (by positivity) hR)
    calc
      _ ≤ (31 / τ) * (P : ℝ) ^ (τ / 4) + 12 * ((4 / τ) * (P : ℝ) ^ (τ / 4)) :=
        add_le_add h31' (mul_le_mul_of_nonneg_left hlP (by norm_num))
      _ = _ := by ring
  have hS' : S ^ 2 ≤ (79 / τ) * (P : ℝ) ^ (2 - τ / 4) := by
    refine hS.trans ?_
    calc
      _ ≤ ((79 / τ) * (P : ℝ) ^ (τ / 4)) * (P : ℝ) ^ (τ / 2) *
          (P : ℝ) ^ (2 - τ) := by gcongr
      _ = (79 / τ) * (((P : ℝ) ^ (τ / 4) * (P : ℝ) ^ (τ / 2)) * (P : ℝ) ^ (2 - τ)) := by
        ring
      _ = _ := by
        rw [← Real.rpow_add hp0, ← Real.rpow_add hp0]
        congr 2
        ring
  have h24 : (24 : ℝ) ≤ 24 / τ := by
    rw [le_div_iff₀ hτ0]
    linarith
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hl : 8 / 3 < l := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 16) (show 16 ≤ 24 / τ by linarith)
    rw [hlog16] at h
    change 8 / 3 < Real.log (24 / τ)
    linarith [Real.log_two_gt_d9]
  have hl0 : 0 < l := by linarith
  have hρ : 0 ≤ ρ := by
    change 0 ≤ τ / (3 * l)
    apply div_nonneg hτ0.le
    positivity
  have hρ2 : 2 * ρ ≤ τ / 4 := by
    change 2 * (τ / (3 * l)) ≤ τ / 4
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 3 * l)]
    nlinarith [mul_nonneg hτ0.le (sub_nonneg.mpr hl.le)]
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hC : 316 / τ < (8 : ℝ) ^ l := by
    have hbase : 1 ≤ 24 / τ := by linarith
    have hpow : (24 / τ : ℝ) ^ (2 : ℝ) ≤ (24 / τ : ℝ) ^ Real.log 8 :=
      Real.rpow_le_rpow_of_exponent_le hbase (by rw [hlog8]; linarith [Real.log_two_gt_d9])
    have heq : (24 / τ : ℝ) ^ Real.log 8 = (8 : ℝ) ^ l := by
      rw [Real.rpow_def_of_pos (by positivity : 0 < (24 / τ : ℝ)),
        Real.rpow_def_of_pos (by norm_num : 0 < (8 : ℝ))]
      change Real.exp (Real.log (24 / τ) * Real.log 8) =
        Real.exp (Real.log 8 * Real.log (24 / τ))
      rw [mul_comm]
    refine lt_of_lt_of_le ?_ (hpow.trans_eq heq)
    rw [Real.rpow_two, div_pow]
    have hτsq : (0 : ℝ) < τ ^ 2 := by positivity
    rw [div_lt_div_iff₀ hτ0 hτsq]
    nlinarith [mul_nonneg hτ0.le (sub_nonneg.mpr hτ1)]
  have hPexp : (P : ℝ) ^ (2 - τ / 4) ≤ (P : ℝ) ^ (2 * (1 - ρ)) :=
    Real.rpow_le_rpow_of_exponent_le hPr.le (by linarith)
  have hMexp : 1 ≤ (m : ℝ) ^ (2 * ρ / τ) := by
    apply Real.one_le_rpow hm1
    exact div_nonneg (mul_nonneg (by norm_num) hρ) hτ0.le
  have hsquare : (2 * S) ^ 2 <
      ((8 : ℝ) ^ (l / 2) * (m : ℝ) ^ (2 * ρ / τ) * (P : ℝ) ^ (1 - ρ)) ^ 2 := by
    calc
      _ ≤ 4 * ((79 / τ) * (P : ℝ) ^ (2 - τ / 4)) := by
        rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
        exact mul_le_mul_of_nonneg_left hS' (by norm_num)
      _ = (316 / τ) * (P : ℝ) ^ (2 - τ / 4) := by ring
      _ < (8 : ℝ) ^ l * (P : ℝ) ^ (2 - τ / 4) :=
        mul_lt_mul_of_pos_right hC (by positivity)
      _ ≤ (8 : ℝ) ^ l * (P : ℝ) ^ (2 * (1 - ρ)) := by gcongr
      _ = ((8 : ℝ) ^ (l / 2) * (P : ℝ) ^ (1 - ρ)) ^ 2 := by
        rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 8),
          ← Real.rpow_mul_natCast hp0.le]
        push_cast
        congr 2 <;> ring
      _ ≤ _ := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) hMexp
  have htwice := lt_of_pow_lt_pow_left₀ 2 (by positivity) hsquare
  have h₈ : (8 : ℝ) ≤ (8 : ℝ) ^ (l / 2) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 8) (by linarith : (1 : ℝ) ≤ l / 2)
  have hPX : 1 ≤ (P : ℝ) ^ (1 - ρ) :=
    Real.one_le_rpow hPr.le (by linarith only [hρ2, hτ1])
  have h4 : (4 : ℝ) < (8 : ℝ) ^ (l / 2) * (m : ℝ) ^ (2 * ρ / τ) * (P : ℝ) ^ (1 - ρ) := by
    have h1 := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ (8 : ℝ) ^ (l / 2)) hMexp
    have h2 := le_mul_of_one_le_right
      (by positivity : (0 : ℝ) ≤ (8 : ℝ) ^ (l / 2) * (m : ℝ) ^ (2 * ρ / τ)) hPX
    exact (by norm_num : (4 : ℝ) < 8).trans_le (h₈.trans (h1.trans h2))
  change S + 2 < _
  linarith only [htwice, h4]

/-- Karacuba 1971, pages 243 and 244, Lemma 2 in degree two. -/
theorem karLemma2_degree_two (m P : ℕ) (hm : 0 < m) (hP : 0 < P) (A B : ℝ)
    (a : ℤ) (q : ℕ) (θ : ℝ) (hg : Int.gcd a q = 1)
    (hq : 1 < q) (hqP : (q : ℝ) < (P : ℝ) ^ (2 : ℕ)) (hθ : |θ| ≤ 1)
    (hA : A = a / q + θ / (q : ℝ) ^ 2) :
    let τ := karTau P q 2
    let l := Real.log (24 / τ)
    let ρ := τ / (3 * l)
    ‖∑ x ∈ Icc 1 P, eC ((m : ℝ) * (A * x ^ 2 + B * x))‖ <
      (8 : ℝ) ^ (l / 2) * (m : ℝ) ^ (2 * ρ / τ) * (P : ℝ) ^ (1 - ρ) := by
  intro τ l ρ
  by_cases hbig : (P : ℝ) ^ (τ / 2) ≤ (m : ℝ)
  · let α : ℕ → ℝ := fun j => if j = 1 then B else A
    have hα : α 2 = a / q + θ / (q : ℝ) ^ 2 := by simpa [α] using hA
    have h := karLemma2_large_m_s5_04b 1 m P (by decide) hm hP α 2 (by decide)
      (by decide) a q θ hg hq hqP hθ hα hbig
    have hs (x : ℕ) :
        (∑ j ∈ Icc 1 (1 + 1), α j * (x : ℝ) ^ j) = A * (x : ℝ) ^ 2 + B * x := by
      rw [show Icc 1 (1 + 1) = ({1, 2} : Finset ℕ) by decide]
      simp [α]
      ring
    simp_rw [hs] at h
    norm_num at h
    simpa only [τ, l, ρ, div_eq_mul_inv, one_mul, mul_comm (2⁻¹ : ℝ)] using h
  have h := quadratic_small_m_with_margin m P hm hP A B a q θ hg hq hqP hθ hA
    (lt_of_not_ge hbig)
  linarith

/-- Padding from a small degree to parameter twelve strictly lowers the saving exponent
of Karacuba 1971, page 243, Lemma 2 at a fixed rational approximation parameter. -/
theorem karLemma2_padding_smaller_saving (n : ℕ) (hn : 1 ≤ n) (hn12 : n < 12)
    (τ : ℝ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    τ / (3 * (12 : ℝ) ^ 2 * Real.log (12 * 12 * (12 + 1) / τ)) <
      τ / (3 * (n : ℝ) ^ 2 * Real.log (12 * n * (n + 1) / τ)) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn12R : (n : ℝ) < 12 := by exact_mod_cast hn12
  have hbase : (1 : ℝ) < 12 * n * (n + 1) / τ := by
    rw [lt_div_iff₀ hτ]
    nlinarith [mul_nonneg (sub_nonneg.mpr hnR) (show 0 ≤ (n : ℝ) by positivity)]
  have hlog : 0 < Real.log (12 * n * (n + 1) / τ) := Real.log_pos hbase
  have hbase_le : (12 * (n : ℝ) * (n + 1)) / τ ≤ 12 * 12 * (12 + 1) / τ := by
    apply div_le_div_of_nonneg_right _ hτ.le
    gcongr
  have hlog_le := Real.log_le_log (zero_lt_one.trans hbase) hbase_le
  have hsq : 3 * (n : ℝ) ^ 2 < 3 * (12 : ℝ) ^ 2 := by
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hn12R hn0.le (by decide)) (by norm_num)
  apply div_lt_div_of_pos_left hτ (by positivity)
  refine (mul_lt_mul_of_pos_right hsq hlog).trans_le ?_
  exact mul_le_mul_of_nonneg_left hlog_le (by positivity)

end LeanLab.ExceptionalSet.Task753

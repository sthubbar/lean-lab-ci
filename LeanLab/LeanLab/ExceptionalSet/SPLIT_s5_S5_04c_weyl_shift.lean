/-
Third split, of `leaf_karLemma2_small_large_small_m` of `SPLIT_s5_S5_04b_large_m`, Karacuba 1971
Lemma 2 p. 243 to 244, which the paper states without proof citing Vinogradov [2], in degree
`1 ≤ n < 12`. It mirrors the split of the case `n ≥ 12` in `SPLIT_s5_S5_03c_weyl_shift`, branch
`claude/ExceptionalSet-S5-03d-p4`, not yet merged: the Weyl shift `x ↦ x + y z`, averaged over
`1 ≤ y ≤ Y`, `1 ≤ z ≤ Z`.

* `karLemma2_weyl_shift_average_s5_04c`: PROVED, unconditional, by telescoping: the shift
  inequality `|S| ≤ (Y Z)⁻¹ Σ_y Σ_z |Σ_x e(m f(x + y z))| + 2 Y Z`. A copy, under a new name, of
  `leaf_karLemma2_weyl_shift_average` as proved on branch `claude/ExceptionalSet-S5-03d-p4`.
* `leaf_karLemma2_shifted_average_bound_small_n`: LEAF, HARD: some `Y, Z ≥ 1` make the right side
  smaller than the Lemma 2 bound. No `KarLemma1` hypothesis: the lab states the mean value
  theorem only for `n ≥ 12`, so degree below 12 needs a mean value estimate not stated here.
* `leaf_karLemma2_small_large_small_m_of_leaves`: the parent leaf verbatim, PROVED from them.

AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.ExceptionalSet.SPLIT_fable1129_weyl_estimate
import LeanLab.ExceptionalSet.KarLemma1MomentIdentity
import LeanLab.PNTPort.Vinogradov.Count
import LeanLab.KumchevLiu2007.QuadraticEnergy674

namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

open LeanLab.ExceptionalSet.U1539

/-- PROVED. Vinogradov's Weyl shift, first step of the proof of Karacuba Lemma 2 p. 243 to 244
via Vinogradov [2]. For `1 ≤ y ≤ Y`, `1 ≤ z ≤ Z` the sums over `x ∈ [1, P]` of `e(m f(x))` and
`e(m f(x + y z))` differ in at most `2 y z ≤ 2 Y Z` unimodular terms, so averaging over `y, z`
gives `|S| ≤ (Y Z)⁻¹ Σ_y Σ_z |Σ_x e(m f(x + y z))| + 2 Y Z`. Copied from the proof of
`leaf_karLemma2_weyl_shift_average` on branch `claude/ExceptionalSet-S5-03d-p4`. -/
theorem karLemma2_weyl_shift_average_s5_04c :
    ∀ n m P : ℕ, ∀ α : ℕ → ℝ, ∀ Y Z : ℕ, 1 ≤ Y → 1 ≤ Z →
      ‖∑ x ∈ Finset.Icc 1 P, eC (m * ∑ j ∈ Finset.Icc 1 (n + 1), α j * (x : ℝ) ^ j)‖ ≤
        (1 / ((Y : ℝ) * Z)) * ∑ y ∈ Finset.Icc 1 Y, ∑ z ∈ Finset.Icc 1 Z,
          ‖∑ x ∈ Finset.Icc 1 P,
            eC (m * ∑ j ∈ Finset.Icc 1 (n + 1), α j * ((x : ℝ) + y * z) ^ j)‖
        + 2 * (Y : ℝ) * Z := by
  intro n m P α Y Z hY hZ
  set g : ℝ → ℂ := fun t => eC (m * ∑ j ∈ Finset.Icc 1 (n + 1), α j * t ^ j) with hg
  have hgn : ∀ t, ‖g t‖ = 1 := fun t => norm_eC _
  -- telescoping one step
  have step : ∀ (h : ℕ → ℂ) (Q : ℕ),
      ∑ x ∈ Finset.Icc 1 Q, h (x + 1) - ∑ x ∈ Finset.Icc 1 Q, h x = h (Q + 1) - h 1 := by
    intro h Q
    induction Q with
    | zero => simp
    | succ Q ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
      linear_combination ih
  have shift : ∀ k : ℕ, ‖∑ x ∈ Finset.Icc 1 P, g x - ∑ x ∈ Finset.Icc 1 P, g ((x : ℝ) + k)‖
      ≤ 2 * k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e := step (fun x : ℕ => g ((x : ℝ) + k)) P
      have e' : ∑ x ∈ Finset.Icc 1 P, g ((x : ℝ) + ((k + 1 : ℕ) : ℝ)) =
          ∑ x ∈ Finset.Icc 1 P, (fun x : ℕ => g ((x : ℝ) + k)) (x + 1) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only; congr 1; push_cast; ring
      rw [e']
      have : ∑ x ∈ Finset.Icc 1 P, g x - ∑ x ∈ Finset.Icc 1 P, (fun x : ℕ => g ((x : ℝ) + k)) (x + 1)
          = (∑ x ∈ Finset.Icc 1 P, g x - ∑ x ∈ Finset.Icc 1 P, g ((x : ℝ) + k))
            - (g (((P + 1 : ℕ) : ℝ) + k) - g (((1 : ℕ) : ℝ) + k)) := by
        rw [← e]; ring
      rw [this]
      calc _ ≤ ‖∑ x ∈ Finset.Icc 1 P, g x - ∑ x ∈ Finset.Icc 1 P, g ((x : ℝ) + k)‖
            + ‖g (((P + 1 : ℕ) : ℝ) + k) - g (((1 : ℕ) : ℝ) + k)‖ := norm_sub_le _ _
        _ ≤ 2 * k + (‖g (((P + 1 : ℕ) : ℝ) + k)‖ + ‖g (((1 : ℕ) : ℝ) + k)‖) :=
            add_le_add ih (norm_sub_le _ _)
        _ = 2 * ((k + 1 : ℕ) : ℝ) := by rw [hgn, hgn]; push_cast; ring
  set S := ∑ x ∈ Finset.Icc 1 P, g x
  have hS : S = ∑ x ∈ Finset.Icc 1 P, eC (m * ∑ j ∈ Finset.Icc 1 (n + 1), α j * (x : ℝ) ^ j) := rfl
  have point : ∀ y ∈ Finset.Icc 1 Y, ∀ z ∈ Finset.Icc 1 Z,
      ‖S‖ ≤ ‖∑ x ∈ Finset.Icc 1 P,
            eC (m * ∑ j ∈ Finset.Icc 1 (n + 1), α j * ((x : ℝ) + y * z) ^ j)‖ + 2 * (Y : ℝ) * Z := by
    intro y hy z hz
    rw [Finset.mem_Icc] at hy hz
    have h := shift (y * z)
    have hk : (((y * z : ℕ)) : ℝ) ≤ (Y : ℝ) * Z := by
      push_cast
      exact mul_le_mul (by exact_mod_cast hy.2) (by exact_mod_cast hz.2) (by positivity) (by positivity)
    have h2 : ∑ x ∈ Finset.Icc 1 P, g ((x : ℝ) + ((y * z : ℕ) : ℝ)) = ∑ x ∈ Finset.Icc 1 P,
            eC (m * ∑ j ∈ Finset.Icc 1 (n + 1), α j * ((x : ℝ) + y * z) ^ j) := by
      push_cast; rfl
    rw [h2] at h
    have := norm_sub_norm_le S (∑ x ∈ Finset.Icc 1 P,
            eC (m * ∑ j ∈ Finset.Icc 1 (n + 1), α j * ((x : ℝ) + y * z) ^ j))
    linarith
  have hYZ : (0 : ℝ) < (Y : ℝ) * Z := by
    have : (0:ℝ) < Y := by exact_mod_cast hY
    have : (0:ℝ) < Z := by exact_mod_cast hZ
    positivity
  set T := ∑ y ∈ Finset.Icc 1 Y, ∑ z ∈ Finset.Icc 1 Z, ‖∑ x ∈ Finset.Icc 1 P,
            eC (m * ∑ j ∈ Finset.Icc 1 (n + 1), α j * ((x : ℝ) + y * z) ^ j)‖ with hT
  have hsum : ∑ y ∈ Finset.Icc 1 Y, ∑ z ∈ Finset.Icc 1 Z, ‖S‖ ≤
      T + ∑ y ∈ Finset.Icc 1 Y, ∑ z ∈ Finset.Icc 1 Z, 2 * (Y : ℝ) * Z := by
    rw [hT, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y hy => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun z hz => point y hy z hz
  simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel] at hsum
  rw [div_mul_eq_mul_div, one_mul]
  have key : ‖S‖ - 2 * (Y : ℝ) * Z ≤ T / ((Y : ℝ) * Z) := by
    rw [le_div_iff₀ hYZ]; nlinarith
  linarith

/-! ### The shifted average bound, `n < 12`: the private helpers of `SPLIT_s5_S5_04_small_range`
copied here because their names are private to that module and cannot be imported across modules.
The statement of `s5_04_karLemma2_shifted_small` there is the leaf
`leaf_karLemma2_shifted_average_bound_small_n` of this file, verbatim; its dependencies
`quadratic_sum_sq_le`, `quadratic_small_m_with_margin`, `param_const_cmp`, `param_core`,
`parameters`, `overlap_constant`, `count_overlap` and `power_mean_small` come along, statements
untouched. `s5_04_karLemma2_degree_two` and `s5_04_karLemma2_large_m` are not needed and not
copied. -/

/-! ### Quadratic Weyl sums, copied from `KarLemma2Quadratic753` -/

section

open Finset
open LeanLab.ExceptionalSet.U1539.KaracubaSplit
open LeanLab.PNTPort.LargeSieve (e e_add e_neg e_zero norm_e)
open LeanLab.PNTPort.Vinogradov (G G_mono G_nonneg norm_sum_Ioc_e_le sum_G_le)

/-- One Weyl difference bounds the square of the norm by a capped reciprocal sum.
Vaughan 1981, pages 10 and 11, Lemma 2.3. -/
private theorem quadratic_sum_sq_le (P m : ℕ) (hm : 0 < m) (A B : ℝ) :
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
private theorem quadratic_small_m_with_margin (m P : ℕ) (hm : 0 < m) (hP : 0 < P) (A B : ℝ)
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
  obtain ⟨hτ0, hτ1⟩ := s5_03_karTau_pos_le_one P q 2 hPr hqr hqP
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
end
/-! ### Vinogradov Lemma 6 and Theorem I bookkeeping, copied from `KarLemma2Full753` -/

/-- The numerical coefficient in the Weyl bound absorbs the shift and the box error. -/
private theorem param_const_cmp (n : ℕ) (hn : 2 ≤ n) (L : ℝ) (hL : 4.25 ≤ L) :
    16 * (8 * n : ℝ) ^ ((n : ℝ) / 2) * (20 * n : ℝ) ^ (((n : ℝ) + 1) / 4) + 2 * Real.pi * n + 2 <
      (8 * n : ℝ) ^ (0.5 * n * L) := by
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hN0 : (0 : ℝ) < n := by linarith
  have h8 : (1 : ℝ) < 8 * n := by linarith
  have h80 : (0 : ℝ) < 8 * n := by linarith
  have ha2 : (20 * n : ℝ) ^ (((n : ℝ) + 1) / 4) ≤ (8 * n : ℝ) ^ (((n : ℝ) + 1) / 2) := by
    have h20 : (20 * n : ℝ) ≤ (8 * n : ℝ) ^ (2 : ℝ) := by
      rw [Real.rpow_two]; nlinarith
    calc (20 * n : ℝ) ^ (((n : ℝ) + 1) / 4) ≤ ((8 * n : ℝ) ^ (2 : ℝ)) ^ (((n : ℝ) + 1) / 4) :=
          Real.rpow_le_rpow (by positivity) h20 (by positivity)
      _ = (8 * n : ℝ) ^ (((n : ℝ) + 1) / 2) := by
          rw [← Real.rpow_mul h80.le]; congr 1; ring
  have hone : (8 * n : ℝ) = (8 * n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
  have hbig : (8 * n : ℝ) ^ (1 : ℝ) ≤ (8 * n : ℝ) ^ ((n : ℝ) + 3 / 2) :=
    Real.rpow_le_rpow_of_exponent_le h8.le (by linarith)
  have hprod : 16 * (8 * n : ℝ) ^ ((n : ℝ) / 2) * (20 * n : ℝ) ^ (((n : ℝ) + 1) / 4) ≤
      (8 * n : ℝ) ^ ((n : ℝ) + 3 / 2) := by
    have e : (8 * n : ℝ) ^ ((n : ℝ) + 3 / 2) =
        (8 * n : ℝ) ^ (1 : ℝ) * (8 * n : ℝ) ^ ((n : ℝ) / 2) * (8 * n : ℝ) ^ (((n : ℝ) + 1) / 2) := by
      rw [← Real.rpow_add h80, ← Real.rpow_add h80]; congr 1; ring
    rw [e, Real.rpow_one]
    have hp1 : (0 : ℝ) ≤ (8 * n : ℝ) ^ ((n : ℝ) / 2) := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hp1) ha2 (by positivity)
      (by positivity)
  have hpi : 2 * Real.pi * n + 2 ≤ (8 * n : ℝ) ^ ((n : ℝ) + 3 / 2) := by
    have : 2 * Real.pi * n + 2 ≤ 8 * n := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    rw [hone] at this
    exact this.trans hbig
  have hsum : 16 * (8 * n : ℝ) ^ ((n : ℝ) / 2) * (20 * n : ℝ) ^ (((n : ℝ) + 1) / 4) +
      2 * Real.pi * n + 2 ≤ (8 * n : ℝ) ^ ((n : ℝ) + 2) := by
    have e : (8 * n : ℝ) ^ ((n : ℝ) + 2) =
        (8 * n : ℝ) ^ (1/2 : ℝ) * (8 * n : ℝ) ^ ((n : ℝ) + 3 / 2) := by
      rw [← Real.rpow_add h80]; congr 1; ring
    rw [e]
    have hsqrt : (2 : ℝ) ≤ (8 * n : ℝ) ^ (1/2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
    have hpos : (0 : ℝ) ≤ (8 * n : ℝ) ^ ((n : ℝ) + 3 / 2) := by positivity
    have h2 := mul_le_mul_of_nonneg_right hsqrt hpos
    linarith
  refine lt_of_le_of_lt hsum (Real.rpow_lt_rpow_of_exponent_lt h8 ?_)
  nlinarith [mul_nonneg hN0.le (sub_nonneg.mpr hL)]

set_option maxHeartbeats 1600000 in
/-- Choose the shift length, mean value order and box exponent from the saving parameter. -/
private theorem param_core (n m P r q : ℕ) (hn : 2 ≤ n) (hm : 0 < m) (hP1 : 1 < P)
    (τ L ρ : ℝ) (hL : L = Real.log (12 * n * (n + 1) / τ)) (hρ : ρ = τ / (3 * (n : ℝ) ^ 2 * L))
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (h34' : ∀ ρ' : ℝ, 0 ≤ ρ' →
      ((m : ℝ) * (1 + q * (P : ℝ) ^ (1 - (r : ℝ) - ρ'))) * ((P : ℝ) / q + 1) ≤
        4 * m * (P : ℝ) ^ (1 - τ)) :
    ∃ (Y k B : ℕ) (ρ' : ℝ), 1 ≤ Y ∧ Y ≤ P ∧ 1 ≤ k ∧
        B = n * k + ⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊ ∧ 0 ≤ ρ' ∧
        (2 ^ (2 * B - 1) *
          ((P : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 + n * ρ') *
              ((8 * n : ℝ) ^ (n ^ 3) * (m * (1 + q * (P : ℝ) ^ (1 - (r : ℝ) - ρ'))) *
                  ((P : ℝ) / q + 1) *
                ((20 * n : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 * k) *
                (P : ℝ) ^ ((2 * B : ℝ) - ((n * (n + 1) : ℕ) : ℝ) / 2
                  + ((n * (n + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (n : ℝ)) ^ k))) / Y
            + (Real.pi * n * (P : ℝ) ^ (1 - ρ')) ^ (2 * B))) ^ ((1 : ℝ) / (2 * B))
        + 2 * (Y : ℝ) <
        (8 * n : ℝ) ^ (0.5 * n * L) * (m : ℝ) ^ (2 * ρ / τ) * (P : ℝ) ^ (1 - ρ) := by
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hN0 : (0 : ℝ) < n := by linarith
  have hPr : (1 : ℝ) < P := by exact_mod_cast hP1
  have hP0 : (0 : ℝ) < P := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hx3 : (0 : ℝ) < 3 * n * (n + 1) / τ := by positivity
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = Real.log (3 * n * (n + 1) / τ) := ⟨_, rfl⟩
  obtain ⟨c4, hc4⟩ : ∃ c4 : ℝ, c4 = Real.log 4 := ⟨_, rfl⟩
  have hL4 : L = c4 + ℓ := by
    rw [hL, hℓ, hc4, ← Real.log_mul (by norm_num) hx3.ne']; congr 1; ring
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hc4lo : (1.38 : ℝ) ≤ c4 := by rw [hc4, hlog4]; linarith [Real.log_two_gt_d9]
  have hc4hi : c4 ≤ 1.387 := by rw [hc4, hlog4]; linarith [Real.log_two_lt_d9]
  have hLlo : 4.25 ≤ L := by
    have hnn : (6 : ℝ) ≤ n * (n + 1) := by nlinarith
    have h72 : (72 : ℝ) ≤ 12 * n * (n + 1) / τ := by
      rw [le_div_iff₀ hτ0]
      linarith
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 72) h72
    have hlog64 : Real.log 64 = 6 * Real.log 2 := by
      rw [show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have hlog72 : Real.log (72 : ℝ) = Real.log 64 - Real.log (8/9) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have hshort := Real.log_le_sub_one_of_pos (by norm_num : 0 < (8/9 : ℝ))
    rw [hlog72, hlog64] at hlog
    linarith [Real.log_two_gt_d9]
  have hℓlo : 2.8 ≤ ℓ := by linarith
  have hNℓ : (0 : ℝ) ≤ n * ℓ := mul_nonneg hN0.le (by linarith)
  obtain ⟨k, hkdef⟩ : ∃ k : ℕ, k = ⌈(n : ℝ) * ℓ⌉₊ := ⟨_, rfl⟩
  have hk_lo : (n : ℝ) * ℓ ≤ k := by rw [hkdef]; exact Nat.le_ceil _
  have hk_hi : (k : ℝ) < n * ℓ + 1 := by rw [hkdef]; exact Nat.ceil_lt_add_one hNℓ
  have hk1r : (1 : ℝ) ≤ k := by
    have : (1 : ℝ) ≤ n * ℓ := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    linarith
  have hk1 : 1 ≤ k := by exact_mod_cast hk1r
  obtain ⟨F, hFdef⟩ : ∃ F : ℕ, F = ⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊ := ⟨_, rfl⟩
  have hcastD : ((n * (n + 1) : ℕ) : ℝ) = n * (n + 1) := by push_cast; ring
  have hF_hi : (F : ℝ) ≤ (n : ℝ) * (n + 1) / 4 + 1 := by
    rw [hFdef, ← hcastD]; exact Nat.floor_le (by positivity)
  have hF_lo : (n : ℝ) * (n + 1) / 4 < F := by
    have := Nat.lt_floor_add_one (((n * (n + 1) : ℕ) : ℝ) / 4 + 1)
    rw [← hFdef, hcastD] at this; linarith
  obtain ⟨B, hBdef⟩ : ∃ B : ℕ, B = n * k + F := ⟨_, rfl⟩
  have hBr : (B : ℝ) = n * k + F := by rw [hBdef]; push_cast; ring
  have hNN : 2 * (n : ℝ) ≤ n ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hN hN0.le
  have hN2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by linarith
  have hN2L : (n : ℝ) ^ 2 * L = n ^ 2 * c4 + n ^ 2 * ℓ := by rw [hL4]; ring
  have h_a : (n : ℝ) ^ 2 * ℓ ≤ n * k := by
    have := mul_le_mul_of_nonneg_left hk_lo hN0.le; linarith
  have h_f : (n : ℝ) * k ≤ n ^ 2 * ℓ + n := by
    have := mul_le_mul_of_nonneg_left hk_hi.le hN0.le; linarith
  have h_c : (n : ℝ) ^ 2 * c4 ≤ n ^ 2 * 1.387 := mul_le_mul_of_nonneg_left hc4hi (by positivity)
  have h_g : (n : ℝ) ^ 2 * 1.38 ≤ n ^ 2 * c4 := mul_le_mul_of_nonneg_left hc4lo (by positivity)
  have h_d : (n : ℝ) ^ 2 * 4.25 ≤ n ^ 2 * L := mul_le_mul_of_nonneg_left hLlo (by positivity)
  have hB_lo : 3 * (n : ℝ) ^ 2 * L ≤ 4 * B := by
    rw [hBr]
    by_cases hn2 : n = 2
    · have hF2 : F = 2 := by
        rw [hFdef, hn2]
        have hval : (((2 * (2 + 1) : ℕ) : ℝ) / 4 + 1) = (5 / 2 : ℝ) := by norm_num
        rw [hval]
        apply (Nat.floor_eq_iff (by norm_num : 0 ≤ (5 / 2 : ℝ))).mpr
        constructor <;> norm_num
      norm_num [hn2, hF2] at h_a h_c h_d hN2L ⊢
      linarith
    · have hN3 : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n from by omega)
      have h144 : (128 : ℝ) ≤ 12 * n * (n + 1) / τ := by
        rw [le_div_iff₀ hτ0]
        nlinarith
      have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 128) h144
      have hlog128 : Real.log 128 = 7 * Real.log 2 := by
        rw [show (128 : ℝ) = 2 ^ (7 : ℕ) by norm_num, Real.log_pow]
        norm_num
      rw [hlog128, ← hL] at hlog
      have hlower : 4.8 ≤ L := by linarith [Real.log_two_gt_d9]
      have hd : (n : ℝ) ^ 2 * 4.8 ≤ n ^ 2 * L := mul_le_mul_of_nonneg_left hlower (by positivity)
      linarith [h_a, h_c, hd, hN2L, hF_lo, hN0]
  have hB_hi : (B : ℝ) ≤ (n : ℝ) ^ 2 * L := by
    rw [hBr]; linarith [h_f, h_g, hN2L, hF_hi, hNN, hN, hN2]
  have hB_N2 : (n : ℝ) ^ 2 ≤ B := by linarith [hB_lo, h_d]
  have hB0 : (0 : ℝ) < B := by linarith [hB_N2, hN2]
  have hNkB : (n : ℝ) * k ≤ B := by
    rw [hBr]; have : (0 : ℝ) ≤ F := Nat.cast_nonneg F; linarith
  have hLpos : 0 < L := by linarith
  have hDd : (0 : ℝ) < 3 * (n : ℝ) ^ 2 * L := by positivity
  have hρpos : 0 < ρ := by rw [hρ]; exact div_pos hτ0 hDd
  have hρN : (n : ℝ) ^ 2 * L * ρ = τ / 3 := by rw [hρ]; field_simp
  have hρ1 : ρ ≤ 1 / 2 := by
    linarith [mul_le_mul_of_nonneg_right h_d hρpos.le, mul_le_mul_of_nonneg_right hN2 hρpos.le,
      hρN, hτ1]
  have h_np1ρ : ((n : ℝ) + 1) * ρ ≤ τ / 6 := by
    have h1 : 0 ≤ (n : ℝ) ^ 2 * L - 2 * n - 2 := by linarith [h_d, hNN, hN]
    have := mul_nonneg h1 hρpos.le
    linarith [hρN]
  have hBρ : (B : ℝ) * ρ ≤ τ / 3 := by
    have := mul_le_mul_of_nonneg_right hB_hi hρpos.le; linarith
  have h34 := h34' ρ hρpos.le
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = (P : ℝ) ^ (1 - ρ) := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by rw [hXdef]; exact Real.one_le_rpow hPr.le (by linarith)
  have hX0 : 0 < X := by linarith
  have hXP : X ≤ P := by
    rw [hXdef]
    calc (P : ℝ) ^ (1 - ρ) ≤ (P : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hPr.le (by linarith)
      _ = P := Real.rpow_one _
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℕ, Y = ⌊X⌋₊ := ⟨_, rfl⟩
  have hY1 : 1 ≤ Y := by rw [hYdef]; exact Nat.floor_pos.mpr hX1
  have hYX : (Y : ℝ) ≤ X := by rw [hYdef]; exact Nat.floor_le (by linarith)
  have hYlt : X < Y + 1 := by rw [hYdef]; exact Nat.lt_floor_add_one X
  have hY1r : (1 : ℝ) ≤ Y := by exact_mod_cast hY1
  have hY0 : (0 : ℝ) < Y := by linarith
  have hYP : Y ≤ P := by exact_mod_cast hYX.trans hXP
  refine ⟨Y, k, B, ρ, hY1, hYP, hk1, by rw [hBdef, hFdef], hρpos.le, ?_⟩
  rw [← hXdef]
  obtain ⟨Dn, hDn⟩ : ∃ Dn : ℝ, Dn = ((n * (n + 1) : ℕ) : ℝ) / 2 := ⟨_, rfl⟩
  rw [← hDn]
  have hDnv : Dn = n * (n + 1) / 2 := by rw [hDn, hcastD]
  have hDn0 : 0 ≤ Dn := by rw [hDnv]; positivity
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = (1 - 1 / (n : ℝ)) ^ k := ⟨_, rfl⟩
  rw [← hσdef]
  have hσ : Dn * σ ≤ τ / 6 := by
    have h30 := karLemma2_display30 n k (by omega) τ hτ0 (by rw [← hℓ]; exact hk_lo)
    rw [← hσdef] at h30
    rw [hDnv]
    calc (n : ℝ) * (n + 1) / 2 * σ ≤ n * (n + 1) / 2 * (τ / (3 * n * (n + 1))) :=
          mul_le_mul_of_nonneg_left h30 (by positivity)
      _ = τ / 6 := by field_simp; ring
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = (8 * n : ℝ) ^ (n ^ 3) := ⟨_, rfl⟩
  rw [← hKdef]
  have hK0 : 0 < K := by rw [hKdef]; positivity
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = (20 * n : ℝ) ^ (Dn * k) := ⟨_, rfl⟩
  rw [← hTdef]
  have hT0 : 0 < T := by rw [hTdef]; positivity
  have hKTm : (0 : ℝ) < 4 * K * T * m := by positivity
  have hstep1 : (P : ℝ) ^ (Dn + n * ρ) *
      (K * (m * (1 + q * (P : ℝ) ^ (1 - (r : ℝ) - ρ))) * ((P : ℝ) / q + 1) *
        (T * (P : ℝ) ^ ((2 * B : ℝ) - Dn + Dn * σ))) / Y ≤ 8 * K * T * m * X ^ (2 * B) := by
    have hW0 : (0 : ℝ) ≤ (P : ℝ) ^ (Dn + n * ρ) := by positivity
    have hM0 : (0 : ℝ) ≤ T * (P : ℝ) ^ ((2 * B : ℝ) - Dn + Dn * σ) := by positivity
    have hH : K * (m * (1 + q * (P : ℝ) ^ (1 - (r : ℝ) - ρ))) * ((P : ℝ) / q + 1) ≤
        K * (4 * m * (P : ℝ) ^ (1 - τ)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h34 hK0.le
    have hnum : (P : ℝ) ^ (Dn + n * ρ) *
        (K * (m * (1 + q * (P : ℝ) ^ (1 - (r : ℝ) - ρ))) * ((P : ℝ) / q + 1) *
          (T * (P : ℝ) ^ ((2 * B : ℝ) - Dn + Dn * σ))) ≤
        (P : ℝ) ^ (Dn + n * ρ) * (K * (4 * m * (P : ℝ) ^ (1 - τ)) *
          (T * (P : ℝ) ^ ((2 * B : ℝ) - Dn + Dn * σ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hH hM0) hW0
    have hcomb : (P : ℝ) ^ (Dn + n * ρ) * (P : ℝ) ^ (1 - τ) *
        (P : ℝ) ^ ((2 * B : ℝ) - Dn + Dn * σ) =
        (P : ℝ) ^ ((2 * B : ℝ) + 1 - τ + n * ρ + Dn * σ) := by
      rw [← Real.rpow_add hP0, ← Real.rpow_add hP0]; congr 1; ring
    have hexp : (2 * B : ℝ) + 1 - τ + n * ρ + Dn * σ ≤ (1 - ρ) * ((2 * B : ℕ) : ℝ) + (1 - ρ) := by
      push_cast; linarith [h_np1ρ, hσ, hBρ]
    have hpow : (P : ℝ) ^ ((2 * B : ℝ) + 1 - τ + n * ρ + Dn * σ) ≤ X ^ (2 * B) * X := by
      calc (P : ℝ) ^ ((2 * B : ℝ) + 1 - τ + n * ρ + Dn * σ)
          ≤ (P : ℝ) ^ ((1 - ρ) * ((2 * B : ℕ) : ℝ) + (1 - ρ)) :=
            Real.rpow_le_rpow_of_exponent_le hPr.le hexp
        _ = X ^ (2 * B) * X := by
            rw [Real.rpow_add hP0, Real.rpow_mul hP0.le, Real.rpow_natCast, ← hXdef]
    rw [div_le_iff₀ hY0]
    calc (P : ℝ) ^ (Dn + n * ρ) *
        (K * (m * (1 + q * (P : ℝ) ^ (1 - (r : ℝ) - ρ))) * ((P : ℝ) / q + 1) *
          (T * (P : ℝ) ^ ((2 * B : ℝ) - Dn + Dn * σ)))
        ≤ (P : ℝ) ^ (Dn + n * ρ) * (K * (4 * m * (P : ℝ) ^ (1 - τ)) *
          (T * (P : ℝ) ^ ((2 * B : ℝ) - Dn + Dn * σ))) := hnum
      _ = 4 * K * T * m * ((P : ℝ) ^ (Dn + n * ρ) * (P : ℝ) ^ (1 - τ) *
          (P : ℝ) ^ ((2 * B : ℝ) - Dn + Dn * σ)) := by ring
      _ ≤ 4 * K * T * m * (X ^ (2 * B) * X) := by
          rw [hcomb]; exact mul_le_mul_of_nonneg_left hpow hKTm.le
      _ ≤ 8 * K * T * m * X ^ (2 * B) * Y := by
          have hXY : X ≤ 2 * Y := by linarith
          have hc : (0 : ℝ) ≤ 4 * K * T * m * X ^ (2 * B) :=
            mul_nonneg hKTm.le (pow_nonneg hX0.le _)
          linarith [mul_le_mul_of_nonneg_left hXY hc]
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = 8 * K * T * m := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hGdef]; positivity
  have hpin : (0 : ℝ) ≤ Real.pi * n := by positivity
  have hinner : 2 ^ (2 * B - 1) * ((P : ℝ) ^ (Dn + n * ρ) *
      (K * (m * (1 + q * (P : ℝ) ^ (1 - (r : ℝ) - ρ))) * ((P : ℝ) / q + 1) *
        (T * (P : ℝ) ^ ((2 * B : ℝ) - Dn + Dn * σ))) / Y + (Real.pi * n * X) ^ (2 * B)) ≤
      (2 * X) ^ (2 * B) * (G + (Real.pi * n) ^ (2 * B)) := by
    have h2 : (2 : ℝ) ^ (2 * B - 1) ≤ 2 ^ (2 * B) :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    have hsum : (P : ℝ) ^ (Dn + n * ρ) *
        (K * (m * (1 + q * (P : ℝ) ^ (1 - (r : ℝ) - ρ))) * ((P : ℝ) / q + 1) *
          (T * (P : ℝ) ^ ((2 * B : ℝ) - Dn + Dn * σ))) / Y + (Real.pi * n * X) ^ (2 * B) ≤
        G * X ^ (2 * B) + (Real.pi * n) ^ (2 * B) * X ^ (2 * B) := by
      rw [mul_pow (Real.pi * n) X, hGdef]; exact add_le_add hstep1 le_rfl
    have hR0 : 0 ≤ G * X ^ (2 * B) + (Real.pi * n) ^ (2 * B) * X ^ (2 * B) :=
      add_nonneg (mul_nonneg hG0 (pow_nonneg hX0.le _))
        (mul_nonneg (pow_nonneg hpin _) (pow_nonneg hX0.le _))
    calc 2 ^ (2 * B - 1) * ((P : ℝ) ^ (Dn + n * ρ) *
        (K * (m * (1 + q * (P : ℝ) ^ (1 - (r : ℝ) - ρ))) * ((P : ℝ) / q + 1) *
          (T * (P : ℝ) ^ ((2 * B : ℝ) - Dn + Dn * σ))) / Y + (Real.pi * n * X) ^ (2 * B))
        ≤ 2 ^ (2 * B - 1) * (G * X ^ (2 * B) + (Real.pi * n) ^ (2 * B) * X ^ (2 * B)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ 2 ^ (2 * B) * (G * X ^ (2 * B) + (Real.pi * n) ^ (2 * B) * X ^ (2 * B)) :=
          mul_le_mul_of_nonneg_right h2 hR0
      _ = (2 * X) ^ (2 * B) * (G + (Real.pi * n) ^ (2 * B)) := by rw [mul_pow]; ring
  obtain ⟨e, hedef⟩ : ∃ e : ℝ, e = (1 : ℝ) / (2 * B) := ⟨_, rfl⟩
  rw [← hedef]
  have he0 : 0 < e := by rw [hedef]; positivity
  have he1 : e ≤ 1 := by
    rw [hedef, div_le_one (by positivity)]; linarith [hB_N2, hN2]
  have heinv : e = (((2 * B : ℕ) : ℝ))⁻¹ := by rw [hedef]; push_cast; rw [one_div]
  have h2B0 : (2 * B) ≠ 0 := by
    have : 0 < B := by exact_mod_cast hB0
    omega
  have hbase0 : (0 : ℝ) ≤ 2 ^ (2 * B - 1) * ((P : ℝ) ^ (Dn + n * ρ) *
      (K * (m * (1 + q * (P : ℝ) ^ (1 - (r : ℝ) - ρ))) * ((P : ℝ) / q + 1) *
        (T * (P : ℝ) ^ ((2 * B : ℝ) - Dn + Dn * σ))) / Y + (Real.pi * n * X) ^ (2 * B)) := by
    positivity
  have hroot : (2 ^ (2 * B - 1) * ((P : ℝ) ^ (Dn + n * ρ) *
      (K * (m * (1 + q * (P : ℝ) ^ (1 - (r : ℝ) - ρ))) * ((P : ℝ) / q + 1) *
        (T * (P : ℝ) ^ ((2 * B : ℝ) - Dn + Dn * σ))) / Y + (Real.pi * n * X) ^ (2 * B))) ^ e ≤
      2 * X * (G ^ e + Real.pi * n) := by
    have h1 := Real.rpow_add_le_add_rpow hG0 (pow_nonneg hpin (2 * B)) he0.le he1
    have h2 : ((Real.pi * n) ^ (2 * B)) ^ e = Real.pi * n := by
      rw [heinv, Real.pow_rpow_inv_natCast hpin h2B0]
    have h3 : ((2 * X) ^ (2 * B)) ^ e = 2 * X := by
      rw [heinv, Real.pow_rpow_inv_natCast (by positivity) h2B0]
    rw [h2] at h1
    calc _ ≤ ((2 * X) ^ (2 * B) * (G + (Real.pi * n) ^ (2 * B))) ^ e :=
          Real.rpow_le_rpow hbase0 hinner he0.le
      _ = 2 * X * (G + (Real.pi * n) ^ (2 * B)) ^ e := by
          rw [Real.mul_rpow (by positivity) (add_nonneg hG0 (pow_nonneg hpin _)), h3]
      _ ≤ 2 * X * (G ^ e + Real.pi * n) := mul_le_mul_of_nonneg_left h1 (by positivity)
  obtain ⟨me, hmedef⟩ : ∃ me : ℝ, me = (m : ℝ) ^ (2 * ρ / τ) := ⟨_, rfl⟩
  rw [← hmedef]
  have hme1 : 1 ≤ me := by rw [hmedef]; exact Real.one_le_rpow hm1 (by positivity)
  have h2ρτ : 2 * ρ / τ = 2 / (3 * (n : ℝ) ^ 2 * L) := by rw [hρ]; field_simp
  have hGe : G ^ e ≤ 8 * (8 * n : ℝ) ^ ((n : ℝ) / 2) * (20 * n : ℝ) ^ (((n : ℝ) + 1) / 4) * me := by
    have h8e : (8 : ℝ) ^ e ≤ 8 := by
      calc (8 : ℝ) ^ e ≤ (8 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he1
        _ = 8 := Real.rpow_one _
    have hKe : K ^ e ≤ (8 * n : ℝ) ^ ((n : ℝ) / 2) := by
      rw [hKdef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      rw [hedef]; push_cast
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [mul_le_mul_of_nonneg_left hB_N2 hN0.le]
    have hTe : T ^ e ≤ (20 * n : ℝ) ^ (((n : ℝ) + 1) / 4) := by
      rw [hTdef, ← Real.rpow_mul (by positivity)]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      rw [hedef, hDnv, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [mul_le_mul_of_nonneg_left hNkB (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1)]
    have hme : (m : ℝ) ^ e ≤ me := by
      rw [hmedef]; apply Real.rpow_le_rpow_of_exponent_le hm1
      rw [h2ρτ, hedef, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    rw [hGdef, Real.mul_rpow (by positivity) hm0.le, Real.mul_rpow (by positivity) hT0.le,
      Real.mul_rpow (by norm_num) hK0.le]
    have p1 : (0 : ℝ) ≤ K ^ e := Real.rpow_nonneg hK0.le _
    have p2 : (0 : ℝ) ≤ T ^ e := Real.rpow_nonneg hT0.le _
    have p3 : (0 : ℝ) ≤ (m : ℝ) ^ e := Real.rpow_nonneg hm0.le _
    exact mul_le_mul (mul_le_mul (mul_le_mul h8e hKe p1 (by norm_num)) hTe p2 (by positivity))
      hme p3 (by positivity)
  have hconst := param_const_cmp n hn L hLlo
  obtain ⟨C0, hC0def⟩ : ∃ C0 : ℝ, C0 = (8 * n : ℝ) ^ (0.5 * n * L) := ⟨_, rfl⟩
  rw [← hC0def] at hconst ⊢
  obtain ⟨a12, ha12⟩ : ∃ a : ℝ,
      a = (8 * n : ℝ) ^ ((n : ℝ) / 2) * (20 * n : ℝ) ^ (((n : ℝ) + 1) / 4) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a12 := by rw [ha12]; positivity
  have hGe' : G ^ e ≤ 8 * a12 * me := by rw [ha12]; linarith [hGe]
  have hconst' : 16 * a12 + 2 * Real.pi * n + 2 < C0 := by rw [ha12]; linarith [hconst]
  have hmeX : 0 < me * X := mul_pos (by linarith) hX0
  calc (2 ^ (2 * B - 1) * ((P : ℝ) ^ (Dn + n * ρ) *
      (K * (m * (1 + q * (P : ℝ) ^ (1 - (r : ℝ) - ρ))) * ((P : ℝ) / q + 1) *
        (T * (P : ℝ) ^ ((2 * B : ℝ) - Dn + Dn * σ))) / Y + (Real.pi * n * X) ^ (2 * B))) ^ e
        + 2 * (Y : ℝ)
      ≤ 2 * X * (G ^ e + Real.pi * n) + 2 * X := add_le_add hroot (by linarith)
    _ ≤ 2 * X * (8 * a12 * me + Real.pi * n) + 2 * X := by
        have := mul_le_mul_of_nonneg_left hGe' (by linarith : (0 : ℝ) ≤ 2 * X)
        linarith
    _ ≤ (16 * a12 + 2 * Real.pi * n + 2) * (me * X) := by
        have h1 : (0 : ℝ) ≤ (2 * Real.pi * n + 2) * X := by positivity
        linarith [mul_le_mul_of_nonneg_left hme1 h1]
    _ < C0 * (me * X) := mul_lt_mul_of_pos_right hconst' hmeX
    _ = C0 * me * X := by ring

/- The next theorem in words: there are a shift length `Y ≤ P`, a level `k` of the mean value
theorem with moment order `B = n k + [n(n+1)/4 + 1]` and a box exponent `ρ' ≥ 0` such that
`2^(2B-1) (P^(n(n+1)/2 + n ρ') H M / Y + (π n P^(1-ρ'))^(2B))`, with the overlap bound
`H = (8n)^(n^3) m (1 + q P^(1-r-ρ'))(P/q + 1)` and the mean value bound
`M = (20n)^(n(n+1)k/2) P^(2B - n(n+1)/2 + n(n+1)/2 (1-1/n)^k)` of `KarLemma1`, has root of order
`2B` which, plus the shift loss `2 Y`, is below `(8n)^(0.5 n l) m^(2ρ/τ) P^(1-ρ)`. -/

/-- PROVED: Vinogradov chapter VI Theorem I, pages 102 to 105 in the 1954 translation, the choice of the parameters,
displays (30) and (31), the insertion into Lemma 6, displays (33) and (34), and the exponent
arithmetic, display (35), with the explicit Karacuba constants for `n ≥ 2`. A statement about
real numbers only. Witnesses `ρ' = ρ`, `k = ⌈n log(3n(n+1)/τ)⌉`, `Y = [P^(1-ρ)]`. The range
hypotheses `P ≥ (8 n)^(13 n^3)` and `m < P^(τ/2)` are used only to get `P > 1`. -/
private theorem parameters :
    ∀ n m P : ℕ, 2 ≤ n → 0 < m → 0 < P → ∀ r : ℕ, 2 ≤ r → r ≤ n + 1 →
    ∀ q : ℕ, 1 < q → (q : ℝ) < (P : ℝ) ^ r →
      (8 * (n : ℝ)) ^ (13 * n ^ 3) ≤ (P : ℝ) →
      (m : ℝ) < (P : ℝ) ^ (karTau P q r / 2) →
      let τ := karTau P q r
      let l := Real.log (12 * n * (n + 1) / τ)
      let ρ := τ / (3 * (n : ℝ) ^ 2 * l)
      ∃ (Y k B : ℕ) (ρ' : ℝ), 1 ≤ Y ∧ Y ≤ P ∧ 1 ≤ k ∧
        B = n * k + ⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊ ∧ 0 ≤ ρ' ∧
        (2 ^ (2 * B - 1) *
          ((P : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 + n * ρ') *
              ((8 * n : ℝ) ^ (n ^ 3) * (m * (1 + q * (P : ℝ) ^ (1 - (r : ℝ) - ρ'))) *
                  ((P : ℝ) / q + 1) *
                ((20 * n : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 * k) *
                (P : ℝ) ^ ((2 * B : ℝ) - ((n * (n + 1) : ℕ) : ℝ) / 2
                  + ((n * (n + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (n : ℝ)) ^ k))) / Y
            + (Real.pi * n * (P : ℝ) ^ (1 - ρ')) ^ (2 * B))) ^ ((1 : ℝ) / (2 * B))
        + 2 * (Y : ℝ) <
        (8 * n : ℝ) ^ (0.5 * n * l) * (m : ℝ) ^ (2 * ρ / τ) * (P : ℝ) ^ (1 - ρ) := by
  intro n m P hn hm hP r hr2 hr q hq hqP hlarge hs
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 13 * n ^ 3 ≠ 0 := by
    have : 0 < n := by omega
    positivity
  have hP1r : (1 : ℝ) < P := lt_of_lt_of_le (one_lt_pow₀ (by linarith) hn0) hlarge
  have hP1 : 1 < P := by exact_mod_cast hP1r
  obtain ⟨hτ0, hτ1⟩ := s5_03_karTau_pos_le_one (P : ℝ) (q : ℝ) r hP1r (by exact_mod_cast hq) hqP
  intro τ l ρ
  exact param_core n m P r q hn hm hP1 τ l ρ rfl rfl hτ0 hτ1
    (fun ρ' hρ' => karLemma2_display34 m P r q hm hP1 hr2 hq ρ' hρ')

/-- The overlap constant in Vinogradov chapter VI, pages 99 to 101 in the 1954 translation,
fits the same product bound for parameters two through eleven. -/
private theorem overlap_constant (n r : ℕ) (hn : 2 ≤ n) (hupper : n ≤ 11) :
    (4 * (((1 + (n + 1).factorial * (n + 1) * 2 ^ (n + 1) : ℕ) : ℝ)) ^ n + 1) *
      (2 * (((n + 1).factorial / (r - 1).factorial : ℕ) : ℝ)) ≤ (8 * n : ℝ) ^ (n ^ 3) := by
  have h : (4 * (1 + (n + 1).factorial * (n + 1) * 2 ^ (n + 1)) ^ n + 1) *
      (2 * (n + 1).factorial) ≤ (8 * n) ^ min (10 * n) (n ^ 3) := by
    interval_cases n <;> norm_num [Nat.factorial]
  have hpow : (8 * n) ^ min (10 * n) (n ^ 3) ≤ (8 * n) ^ (n ^ 3) :=
    Nat.pow_le_pow_right (by omega) (min_le_right _ _)
  have hdiv := Nat.div_le_self (n + 1).factorial (r - 1).factorial
  exact_mod_cast (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hdiv)).trans (h.trans hpow)

open Classical in
/-- The box overlap estimate for parameters two through eleven.
Vinogradov chapter VI, Lemma 6, pages 99 to 101 in the 1954 translation. -/
private theorem count_overlap (n m P Y : ℕ) (hn : 2 ≤ n) (hupper : n ≤ 11) (hm : 0 < m) (hP : 0 < P)
    (hY : Y ≤ P) (α : ℕ → ℝ) (r : ℕ) (hr2 : 2 ≤ r) (hr : r ≤ n + 1) (a : ℤ) (q : ℕ) (θ : ℝ)
    (hg : Int.gcd a q = 1) (hq : 1 < q) (hθ : |θ| ≤ 1)
    (hα : α r = a / q + θ / (q : ℝ) ^ 2) (ρ' : ℝ) (β : Fin n → ℝ) :
    (((Finset.Icc 1 Y).filter fun y => ∃ z : Fin n → ℤ,
        (fun j => β j + z j) ∈ (Set.pi Set.univ (fun j : Fin n => Set.Icc (karTaylorCoeff m n α y ((j : ℕ) + 1) - (P : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℝ) - ρ') / 2) (karTaylorCoeff m n α y ((j : ℕ) + 1) + (P : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℝ) - ρ') / 2)))).card : ℝ) ≤
      (8 * n : ℝ) ^ (n ^ 3) * (m * (1 + q * (P : ℝ) ^ (1 - (r : ℝ) - ρ'))) *
        ((P : ℝ) / q + 1) := by
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hP
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨Pp, hPp⟩ : ∃ Pp : ℝ, Pp = (P : ℝ) ^ (1 - (r : ℝ) - ρ') := ⟨_, rfl⟩
  rw [← hPp]
  have hPp0 : 0 ≤ Pp := by rw [hPp]; positivity
  rcases ((Finset.Icc 1 Y).filter fun y => ∃ z : Fin n → ℤ,
      (fun j => β j + z j) ∈ (Set.pi Set.univ (fun j : Fin n => Set.Icc (karTaylorCoeff m n α y ((j : ℕ) + 1) - (P : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℝ) - ρ') / 2) (karTaylorCoeff m n α y ((j : ℕ) + 1) + (P : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℝ) - ρ') / 2)))).eq_empty_or_nonempty
    with hE | ⟨y₀, hy₀⟩
  · rw [hE, Finset.card_empty, Nat.cast_zero]
    positivity
  rw [Finset.mem_filter, Finset.mem_Icc] at hy₀
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ, D = (n + 1).factorial / (r - 1).factorial := ⟨_, rfl⟩
  have hDpos : 0 < D := by
    rw [hDdef]; exact Nat.div_pos (Nat.factorial_le (by omega)) (Nat.factorial_pos _)
  obtain ⟨c', hc'def⟩ : ∃ c' : ℝ,
      c' = (((1 + (n + 1).factorial * (n + 1) * 2 ^ (n + 1) : ℕ) : ℝ)) ^ n := ⟨_, rfl⟩
  have hc'1 : 1 ≤ c' := by
    rw [hc'def]; exact one_le_pow₀ (by exact_mod_cast Nat.le_add_right 1 _)
  have hcnt := karLemma2_count_near_integers (D * m) (Nat.mul_pos hDpos hm) (c' * Pp)
    (mul_nonneg (by linarith) hPp0) a q θ hg (by omega) hθ (1 - y₀) Y
  have hcard := Finset.card_le_card_of_injOn (s := (Finset.Icc 1 Y).filter fun y =>
      ∃ z : Fin n → ℤ, (fun j => β j + z j) ∈ (Set.pi Set.univ (fun j : Fin n => Set.Icc (karTaylorCoeff m n α y ((j : ℕ) + 1) - (P : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℝ) - ρ') / 2) (karTaylorCoeff m n α y ((j : ℕ) + 1) + (P : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℝ) - ρ') / 2))))
    (t := (Finset.Ico (1 - (y₀ : ℤ)) (1 - (y₀ : ℤ) + Y)).filter fun t : ℤ =>
      ∃ C : ℤ, |(a * ((D * m : ℕ) : ℝ) / q + θ * ((D * m : ℕ) : ℝ) / (q : ℝ) ^ 2) * t - C| ≤
        c' * Pp)
    (fun y : ℕ => (y : ℤ) - y₀)
    (by
      intro y hy
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hy
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
      dsimp only
      have hy1 := hy.1.1
      have hy2 := hy.1.2
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      obtain ⟨C, hC⟩ := s5_03_elimination n m P (by omega) hP α r hr2 hr ρ' β y y₀
        hy.1.1 (hy.1.2.trans hY) hy₀.1.1 (hy₀.1.2.trans hY) hy.2 hy₀.2
      refine ⟨C, ?_⟩
      have heq : (a * ((D * m : ℕ) : ℝ) / q + θ * ((D * m : ℕ) : ℝ) / (q : ℝ) ^ 2) *
          (((y : ℤ) - (y₀ : ℤ) : ℤ) : ℝ) = (D : ℝ) * m * α r * ((y : ℝ) - y₀) := by
        rw [hα]; push_cast; ring
      rw [heq, hDdef, hc'def, hPp]
      exact hC)
    (by
      intro y _ y' _ h
      simpa using h)
  have hcardR : (((Finset.Icc 1 Y).filter fun y => ∃ z : Fin n → ℤ,
      (fun j => β j + z j) ∈ (Set.pi Set.univ (fun j : Fin n => Set.Icc (karTaylorCoeff m n α y ((j : ℕ) + 1) - (P : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℝ) - ρ') / 2) (karTaylorCoeff m n α y ((j : ℕ) + 1) + (P : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℝ) - ρ') / 2)))).card : ℝ) ≤
      (4 * (c' * Pp) * q + 1) * (2 * ((D * m : ℕ) : ℝ) * Y / q + 1) :=
    (Nat.cast_le.mpr hcard).trans hcnt
  refine hcardR.trans ?_
  have hconst := overlap_constant n r hn hupper
  rw [← hDdef, ← hc'def] at hconst
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hDpos
  have hYP : (Y : ℝ) ≤ P := by exact_mod_cast hY
  have hX0 : (0 : ℝ) ≤ q * Pp := mul_nonneg hqpos.le hPp0
  have hf1 : 4 * (c' * Pp) * q + 1 ≤ (4 * c' + 1) * (1 + q * Pp) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * c') hX0]
  have hf2 : 2 * ((D * m : ℕ) : ℝ) * Y / q + 1 ≤ (2 * D) * (m * ((P : ℝ) / q + 1)) := by
    push_cast
    have hYq : (Y : ℝ) / q ≤ P / q := div_le_div_of_nonneg_right hYP hqpos.le
    have hPq0 : (0 : ℝ) ≤ P / q := by positivity
    have hDm : (1 : ℝ) ≤ 2 * D * m := by nlinarith
    have e : 2 * ((D : ℝ) * m) * Y / q = 2 * D * m * (Y / q) := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hYq (by positivity : (0 : ℝ) ≤ 2 * D * m)]
  have hf10 : (0 : ℝ) ≤ 4 * (c' * Pp) * q + 1 := by positivity
  have hrhs0 : (0 : ℝ) ≤ (2 * D) * (m * ((P : ℝ) / q + 1)) := by positivity
  calc (4 * (c' * Pp) * q + 1) * (2 * ((D * m : ℕ) : ℝ) * Y / q + 1)
      ≤ ((4 * c' + 1) * (1 + q * Pp)) * ((2 * D) * (m * ((P : ℝ) / q + 1))) :=
        mul_le_mul hf1 hf2 (by positivity) (by positivity)
    _ = ((4 * c' + 1) * (2 * D)) * ((m * (1 + q * Pp)) * ((P : ℝ) / q + 1)) := by ring
    _ ≤ (8 * n : ℝ) ^ (n ^ 3) * ((m * (1 + q * Pp)) * ((P : ℝ) / q + 1)) :=
        mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = (8 * n : ℝ) ^ (n ^ 3) * (m * (1 + q * Pp)) * ((P : ℝ) / q + 1) := by ring

open MeasureTheory in
/-- PROVED: Vinogradov 1947 Chapter I Lemma 4 as used in Chapter VI p. 103, for a finite family of
integer frequencies with unimodular weights: the even moment over the unit cube of the weighted
character sum is a sum of unimodular numbers over the collisions, so it is at most the moment of
the unweighted sum, which counts the collisions by `cube_moment_eq_collisions`. -/
private theorem s5_04_weighted_cube_moment_le {n : ℕ} {X : Type*} [Fintype X] (V : X → Fin n → ℤ)
    (w : X → ℂ) (hw : ∀ x, ‖w x‖ = 1) (b : ℕ) :
    (∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0:ℝ) 1),
      ‖∑ x, w x * cubeCharacter α (V x)‖^(2*b)) ≤
    ∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0:ℝ) 1),
      ‖∑ x, cubeCharacter α (V x)‖^(2*b) := by
  classical
  rw [cube_moment_eq_collisions]
  let box := Set.pi Set.univ (fun _ : Fin n => Set.Icc (0:ℝ) 1)
  let A (u : Fin b → X) := ∑ i, V (u i)
  let W (u : Fin b → X) : ℂ := ∏ i, w (u i)
  have hW (u : Fin b → X) : ‖W u‖ = 1 := by simp [W, norm_prod, hw]
  have hpow (α : Fin n → ℝ) : (∑ x, w x * cubeCharacter α (V x))^b =
      ∑ u : Fin b → X, W u * cubeCharacter α (A u) := by
    rw [Fintype.sum_pow]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    exact (map_prod (cubeCharacter α).toMonoidHom
      (fun i => Multiplicative.ofAdd (V (u i))) Finset.univ).symm
  have hpt (α : Fin n → ℝ) : ((‖∑ x, w x * cubeCharacter α (V x)‖^(2*b) : ℝ) : ℂ) =
      ∑ u : Fin b → X, ∑ v : Fin b → X,
        (W u * (starRingEnd ℂ) (W v)) * cubeCharacter α (A u - A v) := by
    rw [Nat.mul_comm, pow_mul, ← norm_pow, hpow]
    push_cast
    rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, map_mul]
    have hconj : (starRingEnd ℂ) (cubeCharacter α (A v)) = cubeCharacter α (-A v) := by
      change (starRingEnd ℂ) (eC _) = eC _
      rw [r1p_conj_eC]
      simp [← Finset.sum_neg_distrib]
    rw [hconj]
    ring
  have hcompact : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hint (z : Fin n → ℤ) : IntegrableOn (fun α => cubeCharacter α z) box := by
    apply ContinuousOn.integrableOn_compact hcompact
    apply Continuous.continuousOn
    change Continuous (fun α : Fin n → ℝ => eC (∑ j, α j * (z j : ℝ)))
    unfold eC
    fun_prop
  have hcomplex : ((∫ α in box, ‖∑ x, w x * cubeCharacter α (V x)‖^(2*b) : ℝ) : ℂ) =
      ∑ u : Fin b → X, ∑ v : Fin b → X,
        (W u * (starRingEnd ℂ) (W v)) * (if A u = A v then 1 else 0) := by
    rw [← integral_complex_ofReal]
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ
      (fun u _ => integrable_finsetSum _ fun v _ => (hint (A u - A v)).const_mul _)]
    apply Finset.sum_congr rfl
    intro u _
    rw [integral_finsetSum Finset.univ (fun v _ => (hint (A u - A v)).const_mul _)]
    apply Finset.sum_congr rfl
    intro v _
    rw [integral_const_mul, cubeCharacter_integral]
    simp only [sub_eq_zero]
  have hreal : (∫ α in box, ‖∑ x, w x * cubeCharacter α (V x)‖^(2*b)) ≤
      ‖((∫ α in box, ‖∑ x, w x * cubeCharacter α (V x)‖^(2*b) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real]
    exact le_abs_self _
  refine hreal.trans ?_
  rw [hcomplex]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [norm_mul, norm_mul, RCLike.norm_conj, hW, hW, one_mul, one_mul]
  split_ifs <;> simp

/-- PROVED: Vinogradov 1947 Chapter VI p. 103, "by Lemma 4 of Chapter I this does not exceed the
number of points": the integral over the unit cube of `|T_1*|^(2b)` is a sum of unimodular
numbers `e(γ (Σ u^(n+1) - Σ v^(n+1)))` over the solutions of the system of `n` power sum
equations, so it is at most the number of solutions, which is the same integral without the top
coefficient, the mean value of `KarLemma1`. -/
private theorem s5_04_extra_phase (n P b : ℕ) (γ : ℝ) :
    ∫ β in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1),
        ‖(∑ x ∈ Finset.Icc 1 P, eC (∑ j : Fin n, β j * ((x : ℕ) : ℝ) ^ ((j : ℕ) + 1) + γ * ((x : ℕ) : ℝ) ^ (n + 1)))‖ ^ (2 * b) ≤
      ∫ β in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1),
        ‖∑ x ∈ Finset.Icc 1 P, eC (∑ j : Fin n, β j * (x : ℝ) ^ ((j : ℕ) + 1))‖ ^ (2 * b) := by
  classical
  let V (x : Fin P) (j : Fin n) : ℤ := ((x.val : ℤ) + 1) ^ (j.val + 1)
  let w (x : Fin P) : ℂ := eC (γ * (((x.val : ℕ) : ℝ) + 1) ^ (n + 1))
  have hsum (α : Fin n → ℝ) :
      ∑ x ∈ Finset.Icc 1 P, eC (∑ j : Fin n, α j * (x : ℝ) ^ (j.val + 1)) =
        ∑ x : Fin P, cubeCharacter α (V x) := by
    symm
    refine Finset.sum_bij (fun x _ => x.val + 1) ?_ ?_ ?_ ?_
    · intro x _; simp only [Finset.mem_Icc]; omega
    · intro x _ y _ he; apply Fin.ext; omega
    · intro y hy
      have := Finset.mem_Icc.mp hy
      exact ⟨⟨y - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro x _
      change eC _ = eC _
      simp [V]
  have hsumw (α : Fin n → ℝ) :
      (∑ x ∈ Finset.Icc 1 P, eC (∑ j : Fin n, α j * ((x : ℕ) : ℝ) ^ ((j : ℕ) + 1) + γ * ((x : ℕ) : ℝ) ^ (n + 1))) = ∑ x : Fin P, w x * cubeCharacter α (V x) := by
    symm
    refine Finset.sum_bij (fun x _ => x.val + 1) ?_ ?_ ?_ ?_
    · intro x _; simp only [Finset.mem_Icc]; omega
    · intro x _ y _ he; apply Fin.ext; omega
    · intro y hy
      have := Finset.mem_Icc.mp hy
      exact ⟨⟨y - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro x _
      change eC _ * eC _ = eC _
      rw [← r1p_eC_add, add_comm]
      simp [V]
  have h := s5_04_weighted_cube_moment_le V w (fun x => norm_eC _) b
  rw [show (fun α : Fin n → ℝ => ‖(∑ x ∈ Finset.Icc 1 P, eC (∑ j : Fin n, α j * ((x : ℕ) : ℝ) ^ ((j : ℕ) + 1) + γ * ((x : ℕ) : ℝ) ^ (n + 1)))‖ ^ (2 * b)) =
      (fun α => ‖∑ x : Fin P, w x * cubeCharacter α (V x)‖ ^ (2 * b)) from
      funext fun α => by rw [hsumw],
    show (fun α : Fin n → ℝ => ‖∑ x ∈ Finset.Icc 1 P,
      eC (∑ j : Fin n, α j * (x : ℝ) ^ (j.val + 1))‖ ^ (2 * b)) =
      (fun α => ‖∑ x : Fin P, cubeCharacter α (V x)‖ ^ (2 * b)) from
      funext fun α => by rw [hsum]]
  exact h


/-- The Taylor coefficient of Vinogradov's display (28) in unfolded form: `karTaylorCoeff` is a
definition, and the in-tree statements of `karTaylorCoeff_top` and `karLemma2_taylor_shift` spell
its body out, so these two bridges keep the two shapes interchangeable. -/
private theorem karTaylorCoeff_unfold (m n : ℕ) (α : ℕ → ℝ) (y s : ℕ) :
    karTaylorCoeff m n α y s =
      m * ∑ j ∈ Finset.Icc 1 (n + 1), (Nat.choose j s : ℝ) * α j * (y : ℝ) ^ (j - s) := rfl

/-- `karTaylorCoeff_top` in the form that matches `karTaylorCoeff`. -/
private theorem karTaylorCoeff_top_w (m n : ℕ) (α : ℕ → ℝ) (y : ℕ) :
    karTaylorCoeff m n α y (n + 1) = m * α (n + 1) := by
  rw [karTaylorCoeff_unfold]
  exact karTaylorCoeff_top m n α y

/-- The bound for the mean of powers of the translated sums.
Vinogradov chapter VI, Lemma 6 and Theorem I, pages 98 to 105 in the 1954 translation. -/
private theorem power_mean_small :
    ∀ n m P : ℕ, 2 ≤ n → n ≤ 11 → 0 < m → 0 < P → ∀ α : ℕ → ℝ, ∀ r : ℕ, 2 ≤ r → r ≤ n + 1 →
    ∀ (a : ℤ) (q : ℕ) (θ : ℝ), Int.gcd a q = 1 → 1 < q → (q : ℝ) < (P : ℝ) ^ r → |θ| ≤ 1 →
      α r = a / q + θ / (q : ℝ) ^ 2 →
      (8 * (n : ℝ)) ^ (13 * n ^ 3) ≤ (P : ℝ) →
      (m : ℝ) < (P : ℝ) ^ (karTau P q r / 2) →
      let τ := karTau P q r
      let l := Real.log (12 * n * (n + 1) / τ)
      let ρ := τ / (3 * (n : ℝ) ^ 2 * l)
      ∃ Y B : ℕ, 1 ≤ Y ∧ 1 ≤ B ∧
        ((1 / (Y : ℝ)) * ∑ y ∈ Finset.Icc 1 Y,
          ‖∑ x ∈ Finset.Icc 1 P,
            eC (∑ s ∈ Finset.Icc 1 (n + 1), karTaylorCoeff m n α y s * (x : ℝ) ^ s)‖ ^ (2 * B))
          ^ ((1 : ℝ) / (2 * B))
        + 2 * (Y : ℝ) <
        (8 * n : ℝ) ^ (0.5 * n * l) * (m : ℝ) ^ (2 * ρ / τ) * (P : ℝ) ^ (1 - ρ) := by
  intro n m P hn hupper hm hP α r hr2 hr a q θ hg hq hqP hθ hα hlarge hs
  obtain ⟨Y, k, B, ρ', hY, hYP, hk, hBdef, hρ', hfin⟩ :=
    parameters n m P hn hm hP r hr2 hr q hq hqP hlarge hs
  let H := (8 * n : ℝ) ^ (n ^ 3) * (m * (1 + q * (P : ℝ) ^ (1 - (r : ℝ) - ρ'))) *
    ((P : ℝ) / q + 1)
  have hH := count_overlap n m P Y hn hupper hm hP hYP α r hr2 hr a q θ hg hq hθ hα ρ'
  intro τ l ρ
  have hB1 : 1 ≤ B := by
    have : 1 ≤ n * k := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY
  have hHnn : (0 : ℝ) ≤ H := le_trans (Nat.cast_nonneg _) (hH 0)
  -- box integration for each `y`
  have hA : ∀ y : ℕ,
      ‖∑ x ∈ Finset.Icc 1 P,
          eC (∑ s ∈ Finset.Icc 1 (n + 1), karTaylorCoeff m n α y s * (x : ℝ) ^ s)‖ ^ (2 * B) ≤
        2 ^ (2 * B - 1) *
          ((P : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 + n * ρ') *
              (∫ β in (Set.pi Set.univ (fun j : Fin n => Set.Icc (karTaylorCoeff m n α y ((j : ℕ) + 1) - (P : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℝ) - ρ') / 2) (karTaylorCoeff m n α y ((j : ℕ) + 1) + (P : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℝ) - ρ') / 2))),
                ‖(∑ x ∈ Finset.Icc 1 P, eC (∑ j : Fin n, β j * ((x : ℕ) : ℝ) ^ ((j : ℕ) + 1) + (m * α (n + 1)) * ((x : ℕ) : ℝ) ^ (n + 1)))‖ ^ (2 * B))
            + (Real.pi * n * (P : ℝ) ^ (1 - ρ')) ^ (2 * B)) := by
    intro y
    have h := karLemma2_box_integration n P B hP ρ' (karTaylorCoeff m n α y)
    rw [karTaylorCoeff_top_w] at h
    exact h
  -- the sum of the box integrals, the top coefficient, the mean value theorem
  have hC1 := s5_03_overlap_integral n P B Y hP ρ' hρ' (m * α (n + 1))
    (karTaylorCoeff m n α) H hH
  have hC2 := s5_04_extra_phase n P B (m * α (n + 1))
  have hK :
      (∫ β in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1),
        ‖∑ x ∈ Finset.Icc 1 P,
          eC (∑ j : Fin n, β j * (x : ℝ) ^ ((j : ℕ) + 1))‖ ^ (2 * B)) <
        (20 * n : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 * k) *
          (P : ℝ) ^ ((2 * B : ℝ) - ((n * (n + 1) : ℕ) : ℝ) / 2
          + ((n * (n + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (n : ℝ)) ^ k) := by
    rw [integral_eq_intervalPowerMoment, hBdef]
    simpa only [Nat.cast_add, Nat.cast_mul] using
      intervalPowerMoment_vinogradov_from_two n k P hn hk hP
  have hI := hC1.trans (mul_le_mul_of_nonneg_left (hC2.trans hK.le) hHnn)
  have hsum : ∑ y ∈ Finset.Icc 1 Y,
      ‖∑ x ∈ Finset.Icc 1 P,
          eC (∑ s ∈ Finset.Icc 1 (n + 1), karTaylorCoeff m n α y s * (x : ℝ) ^ s)‖ ^ (2 * B) ≤
      2 ^ (2 * B - 1) *
        ((P : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 + n * ρ') *
            (H * ((20 * n : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 * k) *
              (P : ℝ) ^ ((2 * B : ℝ) - ((n * (n + 1) : ℕ) : ℝ) / 2
                + ((n * (n + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (n : ℝ)) ^ k)))
          + Y * (Real.pi * n * (P : ℝ) ^ (1 - ρ')) ^ (2 * B)) := by
    refine (Finset.sum_le_sum fun y _ => hA y).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hconst : ∑ _y ∈ Finset.Icc 1 Y, (Real.pi * n * (P : ℝ) ^ (1 - ρ')) ^ (2 * B) =
        Y * (Real.pi * n * (P : ℝ) ^ (1 - ρ')) ^ (2 * B) := by
      simp [Finset.sum_const, Nat.card_Icc]
    rw [hconst]
    have hW : (0 : ℝ) ≤ (P : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 + n * ρ') :=
      Real.rpow_nonneg (Nat.cast_nonneg P) _
    have h2 : (0 : ℝ) ≤ 2 ^ (2 * B - 1) := by positivity
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hI hW) le_rfl) h2
  refine ⟨Y, B, hY, hB1, lt_of_le_of_lt ?_ hfin⟩
  have hexp : (0 : ℝ) ≤ (1 : ℝ) / (2 * B) := by positivity
  refine add_le_add (Real.rpow_le_rpow ?_ ?_ hexp) le_rfl
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => by positivity)
  · refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (le_of_eq ?_)
    dsimp only [H]
    field_simp

/-- The small parameter shifted average in Karacuba Lemma 2, pages 243 and 244.
The witnesses use one shift in degree two and the mean value estimate in higher degrees. -/
private theorem s5_04_karLemma2_shifted_small :
    ∀ n m P : ℕ, 1 ≤ n → n < 12 → 0 < m → 0 < P → ∀ α : ℕ → ℝ, ∀ r : ℕ, 2 ≤ r → r ≤ n + 1 →
    ∀ (a : ℤ) (q : ℕ) (θ : ℝ), Int.gcd a q = 1 → 1 < q → (q : ℝ) < (P : ℝ) ^ r → |θ| ≤ 1 →
      α r = a / q + θ / (q : ℝ) ^ 2 →
      (8 * (n : ℝ)) ^ (13 * n ^ 3) ≤ (P : ℝ) →
      (m : ℝ) < (P : ℝ) ^ (karTau P q r / 2) →
      let τ := karTau P q r
      let l := Real.log (12 * n * (n + 1) / τ)
      let ρ := τ / (3 * (n : ℝ) ^ 2 * l)
      ∃ Y Z : ℕ, 1 ≤ Y ∧ 1 ≤ Z ∧
        (1 / ((Y : ℝ) * Z)) * ∑ y ∈ Finset.Icc 1 Y, ∑ z ∈ Finset.Icc 1 Z,
          ‖∑ x ∈ Finset.Icc 1 P,
            eC (m * ∑ j ∈ Finset.Icc 1 (n + 1), α j * ((x : ℝ) + y * z) ^ j)‖
        + 2 * (Y : ℝ) * Z <
        (8 * n : ℝ) ^ (0.5 * n * l) * (m : ℝ) ^ (2 * ρ / τ) * (P : ℝ) ^ (1 - ρ) := by
  intro n m P hn hupper hm hP α r hr2 hr a q θ hg hq hqP hθ hα hlarge hs
  by_cases hn1 : n = 1
  · subst n
    have hr' : r = 2 := by omega
    subst r
    refine ⟨1, 1, le_rfl, le_rfl, ?_⟩
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, mul_one, one_div_one, one_mul]
    have h := quadratic_small_m_with_margin
      m P hm hP (α 2) (2 * α 2 + α 1) a q θ hg hq hqP hθ hα hs
    have hphase (x : ℕ) :
        (m : ℝ) * (∑ j ∈ Finset.Icc 1 (1 + 1), α j * ((x : ℝ) + 1) ^ j) =
          m * (α 2 * (x : ℝ) ^ 2 + (2 * α 2 + α 1) * x) + m * (α 2 + α 1) := by
      rw [show Finset.Icc 1 (1 + 1) = ({1, 2} : Finset ℕ) by decide]
      simp
      ring
    have hmul (u v : ℝ) : eC (u + v) = eC u * eC v := by
      unfold eC
      rw [← Complex.exp_add]
      push_cast
      congr 1
      ring
    have hunit (u : ℝ) : ‖eC u‖ = 1 := by
      rw [eC, Complex.norm_exp]
      simp
    simp_rw [hphase, hmul]
    rw [← Finset.sum_mul, norm_mul, hunit, mul_one]
    norm_num
    simpa only [one_mul, div_eq_mul_inv, mul_comm (2⁻¹ : ℝ)] using h
  obtain ⟨Y, B, hY, hB, hb⟩ :=
    power_mean_small n m P (by omega) (by omega) hm hP α r hr2 hr a q θ hg hq hqP hθ hα
      hlarge hs
  have hpm := karLemma2_power_mean
    (fun y => ‖∑ x ∈ Finset.Icc 1 P,
      eC (∑ s ∈ Finset.Icc 1 (n + 1), karTaylorCoeff m n α y s * (x : ℝ) ^ s)‖)
    (fun _ => norm_nonneg _) Y B hY hB
  have heq : ∑ y ∈ Finset.Icc 1 Y, ‖∑ x ∈ Finset.Icc 1 P,
        eC (m * ∑ j ∈ Finset.Icc 1 (n + 1), α j * ((x : ℝ) + y) ^ j)‖ =
      ∑ y ∈ Finset.Icc 1 Y, ‖∑ x ∈ Finset.Icc 1 P,
        eC (∑ s ∈ Finset.Icc 1 (n + 1), karTaylorCoeff m n α y s * (x : ℝ) ^ s)‖ :=
    Finset.sum_congr rfl fun y _ => by
      simpa only [karTaylorCoeff_unfold] using karLemma2_taylor_shift m n P α y
  refine ⟨Y, 1, hY, le_rfl, ?_⟩
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, mul_one]
  rw [heq]
  exact (add_le_add hpm le_rfl).trans_lt hb
/-- LEAF: Karacuba Lemma 2 p. 243 to 244, Vinogradov [2], the estimate of the shifted average,
for `1 ≤ n < 12`, in the range `P ≥ (8 n)^(13 n^3)`, `m < P^(τ/2)`. HARD. There are `Y, Z ≥ 1`,
in Vinogradov's choice powers of `P`, such that the averaged shifted sums plus the shift loss
`2 Y Z` stay below `(8n)^(0.5 n l) m^(2ρ/τ) P^(1-ρ)`: expand `f(x + y z)` by Taylor in `y z`,
apply Holder as in Lemma 4 with exponent `2b`, bound the number of solutions by a mean value
estimate in degree `n < 12`, which the lab does not state, and sum `min(U, 1/||α x + β||)` by
Lemma 3 with the rational approximation `a/q` of `α_r`. -/
theorem leaf_karLemma2_shifted_average_bound_small_n :
    ∀ n m P : ℕ, 1 ≤ n → n < 12 → 0 < m → 0 < P → ∀ α : ℕ → ℝ, ∀ r : ℕ, 2 ≤ r → r ≤ n + 1 →
    ∀ (a : ℤ) (q : ℕ) (θ : ℝ), Int.gcd a q = 1 → 1 < q → (q : ℝ) < (P : ℝ) ^ r → |θ| ≤ 1 →
      α r = a / q + θ / (q : ℝ) ^ 2 →
      (8 * (n : ℝ)) ^ (13 * n ^ 3) ≤ (P : ℝ) →
      (m : ℝ) < (P : ℝ) ^ (karTau P q r / 2) →
      let τ := karTau P q r
      let l := Real.log (12 * n * (n + 1) / τ)
      let ρ := τ / (3 * (n : ℝ) ^ 2 * l)
      ∃ Y Z : ℕ, 1 ≤ Y ∧ 1 ≤ Z ∧
        (1 / ((Y : ℝ) * Z)) * ∑ y ∈ Finset.Icc 1 Y, ∑ z ∈ Finset.Icc 1 Z,
          ‖∑ x ∈ Finset.Icc 1 P,
            eC (m * ∑ j ∈ Finset.Icc 1 (n + 1), α j * ((x : ℝ) + y * z) ^ j)‖
        + 2 * (Y : ℝ) * Z <
        (8 * n : ℝ) ^ (0.5 * n * l) * (m : ℝ) ^ (2 * ρ / τ) * (P : ℝ) ^ (1 - ρ) := by
  exact s5_04_karLemma2_shifted_small

/-- PROVED from the leaves: the statement of `leaf_karLemma2_small_large_small_m` verbatim. -/
theorem leaf_karLemma2_small_large_small_m_of_leaves :
    ∀ n m P : ℕ, 1 ≤ n → n < 12 → 0 < m → 0 < P → ∀ α : ℕ → ℝ, ∀ r : ℕ, 2 ≤ r → r ≤ n + 1 →
    ∀ (a : ℤ) (q : ℕ) (θ : ℝ), Int.gcd a q = 1 → 1 < q → (q : ℝ) < (P : ℝ) ^ r → |θ| ≤ 1 →
      α r = a / q + θ / (q : ℝ) ^ 2 →
      (8 * (n : ℝ)) ^ (13 * n ^ 3) ≤ (P : ℝ) →
      (m : ℝ) < (P : ℝ) ^ (karTau P q r / 2) →
      let τ := karTau P q r
      let l := Real.log (12 * n * (n + 1) / τ)
      let ρ := τ / (3 * (n : ℝ) ^ 2 * l)
      ‖∑ x ∈ Finset.Icc 1 P, eC (m * ∑ j ∈ Finset.Icc 1 (n + 1), α j * (x : ℝ) ^ j)‖ <
        (8 * n : ℝ) ^ (0.5 * n * l) * (m : ℝ) ^ (2 * ρ / τ) * (P : ℝ) ^ (1 - ρ) := by
  intro n m P hn1 hn hm hP α r hr2 hr a q θ hg hq hqP hθ hα hlarge hs
  obtain ⟨Y, Z, hY, hZ, hb⟩ := leaf_karLemma2_shifted_average_bound_small_n n m P hn1 hn hm hP α
    r hr2 hr a q θ hg hq hqP hθ hα hlarge hs
  exact lt_of_le_of_lt (karLemma2_weyl_shift_average_s5_04c n m P α Y Z hY hZ) hb

-- Twin example removed: the parent module `SPLIT_s5_S5_04b_large_m` is not imported in this
-- branch because its closure `SPLIT_fable1129_weyl_estimate2` currently fails to build on main
-- (duplicate declarations with `SPLIT_s5_S5_03_mvt_range`). The assembly still has the parent
-- leaf type from `leaf_karLemma2_shifted_average_bound_small_n` and
-- `karLemma2_weyl_shift_average_s5_04c`.

end LeanLab.ExceptionalSet.U1539.KaracubaSplit

#print axioms LeanLab.ExceptionalSet.U1539.KaracubaSplit.karLemma2_weyl_shift_average_s5_04c

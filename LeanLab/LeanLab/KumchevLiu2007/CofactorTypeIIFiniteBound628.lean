/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.CofactorTypeIIPairs628
import LeanLab.KumchevLiu2007.CofactorTypeIIMultiplicity628

namespace LeanLab.KumchevLiu2007.BlockSplit628

open LeanLab.PNTPort.Vinogradov
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Liu and Zhan 1997 pages 382 and 383. Square the coefficient-free rows,
bound the equal first factors and group the unequal factors by the
product of the gap and difference of squares. -/
theorem cofactor_typeII_rows_finite_bound (Q : ℕ) (x H α R : ℝ)
    (hx : 0 < x) (hH : 0 ≤ H) (hR : 1 ≤ R) :
    (∑ r ∈ Finset.Icc 1 ⌊H / (2 * Real.sqrt x * R)⌋₊,
      ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (3 * x) / R⌋₊, ‖cofactorTypeIIRow Q x H α R r n‖ ^ 2) ≤
      3 * H ^ 3 / R + 14 * H ^ 2 *
        ∑ j ∈ Finset.Icc 1 ⌊2 * H * R / Real.sqrt x⌋₊,
          (j.divisors.card : ℝ) ^ 2 * G (4 * H / j) (α * (2 * j)) := by
  let D := ⌊H / (2 * Real.sqrt x * R)⌋₊
  let U := ⌊Real.sqrt (3 * x) / R⌋₊
  let T := ⌊2 * H * R / Real.sqrt x⌋₊
  let M := cofactorTypeIIBlock R
  let f (r n m : ℕ) := cofactorTypeIIRowTerm Q x H α m r n
  let F (r a b : ℕ) := ∑ n ∈ Finset.Icc 1 U, (f r n b * (starRingEnd ℂ) (f r n a)).re
  let p (r a b : ℕ) := r * (b - a) * (b + a)
  let g (n : ℕ) := G (4 * H / n) (α * (2 * n))
  have hs := Real.sqrt_pos.2 hx
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hD : (D : ℝ) ≤ H / (2 * Real.sqrt x * R) := Nat.floor_le (by positivity)
  have hT : (T : ℝ) ≤ 2 * H * R / Real.sqrt x := Nat.floor_le (by positivity)
  have hU : (U : ℝ) ≤ 2 * Real.sqrt x / R := by
    refine (Nat.floor_le (by positivity : 0 ≤ Real.sqrt (3 * x) / R)).trans ?_
    apply div_le_div_of_nonneg_right _ hR0.le
    calc
      _ ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  have hMup (b : ℕ) (hb : b ∈ M) : (b : ℝ) < 2 * R := (Finset.mem_filter.mp hb).2.2
  have hM : (M.card : ℝ) ≤ 3 * R := by
    have hc : M.card ≤ ⌊2 * R⌋₊ + 1 := by
      simpa [M, cofactorTypeIIBlock] using (Finset.card_filter_le (Finset.range (⌊2 * R⌋₊ + 1))
        (fun m : ℕ => R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R))
    have hc' : (M.card : ℝ) ≤ (⌊2 * R⌋₊ : ℕ) + 1 := by exact_mod_cast hc
    linarith [Nat.floor_le (by positivity : 0 ≤ 2 * R)]
  have hfreq (r : ℕ) (hr : r ∈ Finset.Icc 1 D) (a b : ℕ) (hb : b ∈ M) (hab : a < b) : p r a b ≤ T := by
    apply (Nat.le_floor_iff (by positivity)).2
    have hDiff : (b : ℝ) ^ 2 - (a : ℝ) ^ 2 ≤ 4 * R ^ 2 := by
      nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg b) (hMup b hb).le 2, sq_nonneg (a : ℝ)]
    have hrD : (r : ℝ) ≤ D := by exact_mod_cast (Finset.mem_Icc.mp hr).2
    calc
      (p r a b : ℝ) = (r : ℝ) * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) := by
        dsimp [p]
        push_cast [Nat.cast_sub hab.le]
        ring
      _ ≤ (H / (2 * Real.sqrt x * R)) * (4 * R ^ 2) :=
        mul_le_mul (hrD.trans hD) hDiff
          (sub_nonneg.mpr (pow_le_pow_left₀ (Nat.cast_nonneg a) (by exact_mod_cast hab.le) 2)) (by positivity)
      _ = _ := by field_simp; ring
  have hdif (r : ℕ) (hr : r ∈ Finset.Icc 1 D) (a b : ℕ) (hb : b ∈ M) (hab : a < b) :
      F r a b ≤ 7 * H ^ 2 * g (p r a b) := by
    have hp : 0 < p r a b := Nat.mul_pos (Nat.mul_pos (Finset.mem_Icc.mp hr).1 (Nat.sub_pos_of_lt hab)) (by omega)
    have hpr : (p r a b : ℝ) ≤ T := by exact_mod_cast hfreq r hr a b hb hab
    have hUp : (U : ℝ) ≤ 4 * H / (p r a b : ℝ) := by
      apply (le_div_iff₀ (by exact_mod_cast hp)).2
      calc
        _ ≤ (2 * Real.sqrt x / R) * (2 * H * R / Real.sqrt x) :=
          mul_le_mul hU (hpr.trans hT) (Nat.cast_nonneg _) (by positivity)
        _ = _ := by field_simp; ring
    have hpair := cofactor_typeII_pair_sum_le Q a b r U x H α hH hab.le
    unfold F
    rw [← Complex.re_sum]
    refine (Complex.re_le_norm _).trans (hpair.trans ?_)
    exact mul_le_mul_of_nonneg_left (G_mono hUp _) (by positivity)
  have hdiag (r a : ℕ) : F r a a ≤ (U : ℝ) * H ^ 2 := by
    have hpoint (n : ℕ) : (f r n a * (starRingEnd ℂ) (f r n a)).re ≤ H ^ 2 := by
      obtain ⟨hw, _⟩ := cofactor_typeII_overlap_variation Q a r n 0 x H hH
      have hwa := hw 0
      simp only [Nat.add_zero] at hwa
      rw [Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm]
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa [f, cofactorTypeIIRowTerm, norm_smul, Real.norm_eq_abs, abs_of_nonneg hwa.1,
        LeanLab.PNTPort.LargeSieve.norm_e] using hwa.2
    calc
      _ ≤ ∑ _ ∈ Finset.Icc 1 U, H ^ 2 := Finset.sum_le_sum (fun n _ => hpoint n)
      _ = _ := by simp [nsmul_eq_mul, Nat.card_Icc]
  have hsym (r a b : ℕ) : F r a b = F r b a := by
    refine Finset.sum_congr rfl (fun n _ => ?_)
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hsplit (r : ℕ) : (∑ a ∈ M, ∑ b ∈ M, F r a b) =
      (∑ a ∈ M, F r a a) + 2 * (∑ a ∈ M, ∑ b ∈ M.filter (a < ·), F r a b) := by
    have hd (a b : ℕ) : F r a b =
        (if a = b then F r a a else 0) + (if a < b then F r a b else 0) + (if b < a then F r b a else 0) := by
      rcases lt_trichotomy a b with h | h | h
      · simp [h, h.ne, not_lt_of_ge h.le]
      · subst b
        simp
      · simp [h, h.ne.symm, not_lt_of_ge h.le, hsym r a b]
    have hSwap : (∑ a ∈ M, ∑ b ∈ M, if b < a then F r b a else 0) =
        ∑ a ∈ M, ∑ b ∈ M, if a < b then F r a b else 0 := Finset.sum_comm
    have he : (∑ a ∈ M, ∑ b ∈ M, F r a b) =
        ∑ a ∈ M, ∑ b ∈ M, ((if a = b then F r a a else 0) + (if a < b then F r a b else 0) +
          (if b < a then F r b a else 0)) :=
      Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hd a b))
    rw [he]
    simp only [Finset.sum_filter, Finset.sum_add_distrib]
    rw [hSwap]
    have hDiag : (∑ a ∈ M, ∑ b ∈ M, if a = b then F r a a else 0) = ∑ a ∈ M, F r a a := by
      refine Finset.sum_congr rfl (fun a ha => ?_)
      simp [ha]
    rw [hDiag]
    ring
  have hrow (r : ℕ) : (∑ n ∈ Finset.Icc 1 U, ‖cofactorTypeIIRow Q x H α R r n‖ ^ 2) =
      ∑ a ∈ M, ∑ b ∈ M, F r a b := by
    have hpoint (n : ℕ) : ‖cofactorTypeIIRow Q x H α R r n‖ ^ 2 =
        ∑ a ∈ M, ∑ b ∈ M, (f r n b * (starRingEnd ℂ) (f r n a)).re := by
      rw [cofactor_typeII_row_eq_sum, Complex.sq_norm]
      change Complex.normSq (∑ a ∈ M, f r n a) = _
      have hh := congrArg Complex.re (Complex.mul_conj (∑ a ∈ M, f r n a))
      simp only [Complex.ofReal_re] at hh
      rw [← hh]
      simp only [map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
    simp_rw [hpoint]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
  have hper (r : ℕ) (hr : r ∈ Finset.Icc 1 D) :
      (∑ n ∈ Finset.Icc 1 U, ‖cofactorTypeIIRow Q x H α R r n‖ ^ 2) ≤
        (M.card : ℝ) * ((U : ℝ) * H ^ 2) + 14 * H ^ 2 * (∑ a ∈ M, ∑ b ∈ M.filter (a < ·), g (p r a b)) := by
    rw [hrow, hsplit]
    apply add_le_add
    · rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum (fun a _ => hdiag r a)
    · have he : (∑ a ∈ M, ∑ b ∈ M.filter (a < ·), F r a b) ≤
          7 * H ^ 2 * (∑ a ∈ M, ∑ b ∈ M.filter (a < ·), g (p r a b)) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b hb =>
          hdif r hr a b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2))
      exact (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
  have hmass : (D : ℝ) * ((M.card : ℝ) * ((U : ℝ) * H ^ 2)) ≤ 3 * H ^ 3 / R := by
    calc
      _ ≤ (H / (2 * Real.sqrt x * R)) * (3 * R * ((2 * Real.sqrt x / R) * H ^ 2)) := by
        gcongr
      _ = _ := by field_simp
  have hc := cofactor_typeII_frequency_multiplicity M D T g (fun _ => G_nonneg (by positivity) _)
    (fun r hr a _ b hb hab => hfreq r hr a b hb hab)
  change (∑ r ∈ Finset.Icc 1 D, ∑ n ∈ Finset.Icc 1 U, ‖cofactorTypeIIRow Q x H α R r n‖ ^ 2) ≤ _
  refine (Finset.sum_le_sum hper).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, ← Finset.mul_sum]
  simp only [Nat.add_sub_cancel]
  exact add_le_add hmass (mul_le_mul_of_nonneg_left hc (by positivity))

end LeanLab.KumchevLiu2007.BlockSplit628

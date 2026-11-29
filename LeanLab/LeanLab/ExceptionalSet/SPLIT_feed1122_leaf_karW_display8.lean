/-
Split of `leaf_karW_display8` of `LeanLab.ExceptionalSet.SPLIT_leaf_karW_taylor_sum_bound`, display (8)
of A. A. Karacuba, Trudy Mat. Inst. Steklov 112 (1971), p. 245-247, the analytic core of the case
`n ≥ n0` of Theorem 1. Read from the page images of journal p. 246 and p. 247.

Pieces, with `M = P2 = karP2 c1 n P`, `B_s = f^{(s)}(a)/s!` and `ρ = min(c1/3, c3, c4)`.
* `leaf_karW_display5`: p. 246, Lemma 4 a for the power `2k`, the expansion of `|Σ_z e(...)|^{2k}`
  through the integrals `J_k(λ)`, Lemma 4 b for the power `2k` again, the properties a, b, c of
  `J_k`, giving display (5) and the factorization of its right side into the sums `𝔖_s`, written
  here with the geometric sums still in place of `min(2kP2^s+1, 1/⟨B_s μ⟩)`. LEAF, HARD.
* `leaf_karW_lemma1_J`: Lemma 1 applied to `J_k(0)` with `b = k`, p. 247, with the term `y = 0` split
  off, which costs the factor `4^k`. PROVED, CONDITIONAL ON `KarLemma1`.
* `leaf_karW_display7`: p. 246 bottom to p. 247, display (6) for each factor, Lemma 3 for
  `s = s_j` and the trivial bound otherwise, display (7) and the estimate of its product, with an
  allowance `2^{8k²}` for the factors `2^s`, `2^{2s}` and the sign of `μ` that the paper drops.
  LEAF, HARD.
* `karW_display8_combine`: the bookkeeping of p. 247 from the three bounds to display (8),
  `C0 = 16`. Pure real arithmetic.
* `karW_P2_le_sqrt`: `P2 ≤ P^{1/2}`, proved.
* `leaf_karW_display8_split_feed1122`: the exact statement of `leaf_karW_display8`, proved from the pieces.

AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.ExceptionalSet.SPLIT_leaf_karW_taylor_sum_bound
import LeanLab.ExceptionalSet.SPLIT_feed1122p2_leaf_karW_display5

namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

open LeanLab.ExceptionalSet.U1539

/-! ### Display (5): the proof of `leaf_karW_display5`

Taken from the sibling split `SPLIT_feed1122p2_leaf_karW_display5` (branch
`omos/ExceptionalSet-SPLIT_feed1122p2_leaf_karW_display5`, commit `9e2eb508`), which proves the
statement below from `karW_holder_y` and the inner leaf; carried here so that this file needs no
new import. -/

/-- Lemma 4 a of Karacuba p. 243 for the power `2k` over `0 ≤ y ≤ M`, the power mean inequality. -/
theorem karW_holder_y (M k : ℕ) (hk : 1 ≤ k) (a : ℕ → ℝ) (ha : ∀ y, 0 ≤ a y) :
    (∑ y ∈ Finset.range (M + 1), a y) ^ (2 * k)
      ≤ ((M : ℝ) + 1) ^ (2 * k - 1) * ∑ y ∈ Finset.range (M + 1), a y ^ (2 * k) := by
  have h := _root_.pow_sum_div_card_le_sum_pow (s := Finset.range (M + 1)) (f := a)
    (fun y _ => ha y) (2 * k - 1)
  have e : 2 * k - 1 + 1 = 2 * k := by omega
  rw [e, Finset.card_range] at h
  have hM : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) ^ (2 * k - 1) := by positivity
  rw [div_le_iff₀ hM] at h
  push_cast at h
  linarith




/-! ### small `eC` lemmas for the inner leaf of display (5) -/

private lemma karWp_eC_zero : eC 0 = 1 := by simp [eC]

private lemma karWp_eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC
  rw [← Complex.exp_add]
  push_cast
  ring_nf

private lemma karWp_eC_conj (x : ℝ) : (starRingEnd ℂ) (eC x) = eC (-x) := by
  unfold eC
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat]
  push_cast
  ring

private lemma karWp_eC_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    eC (∑ i ∈ s, f i) = ∏ i ∈ s, eC (f i) := by
  unfold eC
  rw [show (2 * (Real.pi : ℂ) * Complex.I) * ((∑ i ∈ s, f i : ℝ) : ℂ)
        = ∑ i ∈ s, (2 * (Real.pi : ℂ) * Complex.I) * ((f i : ℝ) : ℂ) by
      push_cast
      rw [Finset.mul_sum]]
  rw [Complex.exp_sum]

private lemma karWp_norm_eC_pow (x : ℝ) (m : ℕ) : ‖eC x‖ ^ m = 1 := by
  rw [norm_eC x, one_pow]

/-- Expand `(Σ_{z∈S} e(z))^k` over `k`-tuples. -/
private lemma karWp_pow_expand (k : ℕ) (φ : ℕ → ℝ) (S : Finset ℕ) :
    (∑ z ∈ S, eC (φ z)) ^ k
      = ∑ u ∈ Fintype.piFinset (fun _ : Fin k => S), eC (∑ i : Fin k, φ (u i)) := by
  rw [Finset.sum_pow']
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [karWp_eC_sum]

/-- The conjugate of the same expansion. -/
private lemma karWp_pow_expand_conj (k : ℕ) (φ : ℕ → ℝ) (S : Finset ℕ) :
    (starRingEnd ℂ) ((∑ z ∈ S, eC (φ z)) ^ k)
      = ∑ u ∈ Fintype.piFinset (fun _ : Fin k => S), eC (-(∑ i : Fin k, φ (u i))) := by
  rw [karWp_pow_expand, map_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [karWp_eC_conj]

/-- The power-sum difference of a pair of `k`-tuples, summed against the coefficients. -/
private lemma karWp_phi_diff (n k : ℕ) (β : Fin n → ℝ) (u u' : Fin k → ℕ) :
    ∑ i : Fin k, ((∑ j : Fin n, β j * (u i : ℝ) ^ ((j : ℕ) + 1))
                - (∑ j : Fin n, β j * (u' i : ℝ) ^ ((j : ℕ) + 1)))
      = ∑ j : Fin n, β j * (((∑ i : Fin k,
          ((u i : ℤ) ^ ((j : ℕ) + 1) - (u' i : ℤ) ^ ((j : ℕ) + 1))) : ℤ) : ℝ) := by
  have h1 : ∀ i : Fin k, ((∑ j : Fin n, β j * (u i : ℝ) ^ ((j : ℕ) + 1))
      - (∑ j : Fin n, β j * (u' i : ℝ) ^ ((j : ℕ) + 1)))
      = ∑ j : Fin n, (β j * (u i : ℝ) ^ ((j : ℕ) + 1)
          - β j * (u' i : ℝ) ^ ((j : ℕ) + 1)) := by
    intro i
    rw [Finset.sum_sub_distrib]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  congr 1
  push_cast
  ring

/-- The expansion of `‖Σ_z e(φ z)‖^(2k)` into a sum over pairs of `k`-tuples:
the mod-square is `T^k` times its conjugate, and both powers expand over tuples. -/
private lemma karWp_exp (n k M : ℕ) (β : Fin n → ℝ) :
    ((‖∑ z ∈ Finset.range (M + 1),
        eC (∑ j : Fin n, β j * (z : ℝ) ^ ((j : ℕ) + 1))‖ : ℝ) ^ (2 * k) : ℂ)
      = ∑ w ∈ Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)) ×ˢ
                Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)),
          eC (∑ j : Fin n, β j * (((∑ i : Fin k,
              ((w.1 i : ℤ) ^ ((j : ℕ) + 1) - (w.2 i : ℤ) ^ ((j : ℕ) + 1))) : ℤ) : ℝ)) := by
  classical
  set T : ℂ := ∑ z ∈ Finset.range (M + 1),
      eC (∑ j : Fin n, β j * (z : ℝ) ^ ((j : ℕ) + 1)) with hT
  set P : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)) with hP
  set Φ : ℕ → ℝ := fun z => ∑ j : Fin n, β j * (z : ℝ) ^ ((j : ℕ) + 1) with hΦ
  have hsq : ((‖T‖ : ℝ) ^ 2 : ℂ) = T * (starRingEnd ℂ) T := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  have hpow : ((‖T‖ : ℝ) ^ (2 * k) : ℂ) = (T * (starRingEnd ℂ) T) ^ k := by
    rw [pow_mul, hsq]
  have hTk : T ^ k = ∑ u ∈ P, eC (∑ i : Fin k, Φ (u i)) := by
    rw [hT, hΦ, hP]; exact karWp_pow_expand k Φ (Finset.range (M + 1))
  have hCk : (starRingEnd ℂ) (T ^ k) = ∑ u ∈ P, eC (-(∑ i : Fin k, Φ (u i))) := by
    rw [hT, hΦ, hP]; exact karWp_pow_expand_conj k Φ (Finset.range (M + 1))
  have key : (T * (starRingEnd ℂ) T) ^ k
      = ∑ u ∈ P, ∑ v ∈ P, eC (∑ i : Fin k, (Φ (u i) - Φ (v i))) := by
    rw [mul_pow, ← map_pow, hCk, hTk, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    rw [← karWp_eC_add]
    congr 1
    rw [show ∑ i : Fin k, (Φ (a i) - Φ (b i))
        = ∑ i : Fin k, Φ (a i) + -∑ i : Fin k, Φ (b i) by
      rw [Finset.sum_sub_distrib, sub_eq_add_neg]]
  rw [hpow, key, Finset.sum_product]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  simp only [hΦ]
  rw [karWp_phi_diff]



/-! ### orthogonality on the unit cube -/

private lemma karWp_integral_eC_int (k : ℤ) :
    ∫ x in Set.Icc (0 : ℝ) 1, eC (x * (k : ℝ)) = if k = 0 then 1 else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  split_ifs with hk
  · subst hk; simp [eC]
  · have hc : (2 * Real.pi * Complex.I * (k : ℂ)) ≠ 0 := by
      have hkk : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [Complex.I_ne_zero, hpi, hkk]
    have h := integral_exp_mul_complex (a := 0) (b := 1) hc
    have e : (fun α : ℝ => eC (α * (k : ℝ)))
        = fun α : ℝ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) := by
      funext α; unfold eC; congr 1; push_cast; ring
    rw [e, h]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((1 : ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_one, mul_one,
        show (2 * Real.pi * Complex.I * (k : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [h1]; simp

private lemma karWp_cube_integral (n : ℕ) (f : Fin n → ℝ → ℂ) :
    ∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1), ∏ j, f j (α j)
      = ∏ j, ∫ x in Set.Icc (0 : ℝ) 1, f j x := by
  rw [show Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1)
      = Set.univ.pi (fun _ : Fin n => Set.Icc (0 : ℝ) 1) from rfl]
  rw [MeasureTheory.volume_pi]
  rw [MeasureTheory.Measure.restrict_pi_pi (fun _ : Fin n => Set.Icc (0 : ℝ) 1)
    (μ := fun _ => (MeasureTheory.volume : MeasureTheory.Measure ℝ))]
  rw [MeasureTheory.integral_fintype_prod_eq_prod]

private lemma karWp_cube_eC (n : ℕ) (c : Fin n → ℤ) :
    ∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1),
        eC (∑ j : Fin n, α j * (c j : ℝ))
      = ∏ j : Fin n, (if c j = 0 then (1:ℂ) else 0) := by
  have hpt : ∀ α : Fin n → ℝ, eC (∑ j : Fin n, α j * (c j : ℝ))
      = ∏ j : Fin n, (fun (j : Fin n) (x : ℝ) => eC (x * (c j : ℝ))) j (α j) :=
    fun α => karWp_eC_sum _ _
  have hmain := karWp_cube_integral n (fun j x => eC (x * (c j : ℝ)))
  simp only [hpt]
  exact hmain.trans (Finset.prod_congr rfl (fun j _ => karWp_integral_eC_int (c j)))


/-! ### the Fourier coefficient identity on the cube -/

/-- The unit cube `[0,1]^n` has volume `1`; a private copy of `karW_cube_volume` of this file,
which is stated below its first use here. -/
private lemma karWp_cube_volume (n : ℕ) :
    MeasureTheory.volume (Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1)) = 1 := by
  rw [MeasureTheory.volume_pi_pi]
  simp [Real.volume_Icc]

private lemma karWp_integral_identity (n k M : ℕ) (μ : Fin n → ℤ) :
    ∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1),
        (((‖∑ y ∈ Finset.range (M + 1),
            eC (∑ j : Fin n, α j * (y : ℝ) ^ ((j : ℕ) + 1))‖ : ℝ) ^ (2 * k) : ℂ)
          * eC (-(∑ j : Fin n, α j * (μ j : ℝ))))
      = ((Finset.filter (fun w : (Fin k → ℕ) × (Fin k → ℕ) =>
            ∀ j : Fin n, (∑ i : Fin k,
              ((w.1 i : ℤ) ^ ((j : ℕ) + 1) - (w.2 i : ℤ) ^ ((j : ℕ) + 1))) = μ j)
          (Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)) ×ˢ
           Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)))).card : ℂ) := by
  classical
  set cu : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1) with hcu
  set W : Finset ((Fin k → ℕ) × (Fin k → ℕ)) :=
    Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)) ×ˢ
    Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)) with hW
  set cr : ((Fin k → ℕ) × (Fin k → ℕ)) → Fin n → ℤ := fun w j =>
    ∑ i : Fin k, ((w.1 i : ℤ) ^ ((j : ℕ) + 1) - (w.2 i : ℤ) ^ ((j : ℕ) + 1)) with hcr
  have hfinite : MeasureTheory.IsFiniteMeasure
      ((MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)).restrict cu) := by
    rw [MeasureTheory.isFiniteMeasure_restrict, hcu,
      show (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
          (Set.pi Set.univ (fun _ : Fin n => Set.Icc (0:ℝ) 1)) = 1 from karWp_cube_volume n]
    simp
  haveI := hfinite
  have hpt : ∀ α : Fin n → ℝ,
      ((‖∑ y ∈ Finset.range (M + 1),
          eC (∑ j : Fin n, α j * (y : ℝ) ^ ((j : ℕ) + 1))‖ : ℝ) ^ (2 * k) : ℂ)
        * eC (-(∑ j : Fin n, α j * (μ j : ℝ)))
      = ∑ w ∈ W, eC (∑ j : Fin n, α j * (((cr w j - μ j : ℤ)) : ℝ)) := by
    intro α
    have hexp := karWp_exp n k M (fun j => α j)
    rw [hW, hexp, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [← karWp_eC_add]
    congr 1
    simp only [hcr]
    push_cast
    simp only [mul_sub]
    rw [Finset.sum_sub_distrib]
    ring
  have hint : ∀ w ∈ W, MeasureTheory.Integrable
      (fun α : Fin n → ℝ => eC (∑ j : Fin n, α j * (((cr w j - μ j : ℤ)) : ℝ)))
      ((MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)).restrict cu) := by
    intro w _
    refine MeasureTheory.Integrable.of_bound ?_ 1 ?_
    · have hcont : Continuous
          (fun α : Fin n → ℝ => eC (∑ j : Fin n, α j * (((cr w j - μ j : ℤ)) : ℝ))) := by
        unfold eC; fun_prop
      exact hcont.aestronglyMeasurable
    · filter_upwards with α
      rw [norm_eC]
  have hterm : ∀ w : (Fin k → ℕ) × (Fin k → ℕ),
      ∫ α in cu, eC (∑ j : Fin n, α j * (((cr w j - μ j : ℤ)) : ℝ))
        = ((if (∀ j : Fin n, cr w j = μ j) then (1:ℂ) else 0)) := by
    intro w
    have h := karWp_cube_eC n (fun j => (cr w j - μ j : ℤ))
    rw [show cu = Set.pi Set.univ (fun _ : Fin n => Set.Icc (0:ℝ) 1) from hcu, h]
    trans ∏ j : Fin n, (if (cr w j = μ j) then (1:ℂ) else 0)
    · refine Finset.prod_congr rfl (fun j _ => ?_)
      by_cases h : cr w j = μ j
      · rw [if_pos (sub_eq_zero.mpr h), if_pos h]
      · rw [if_neg (fun hh => h (sub_eq_zero.mp hh)), if_neg h]
    · by_cases hall : ∀ j : Fin n, cr w j = μ j
      · rw [if_pos hall]
        exact Finset.prod_eq_one (fun j _ => if_pos (hall j))
      · rw [if_neg hall]
        obtain ⟨j, hj⟩ := not_forall.mp hall
        exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
  calc ∫ α in cu,
        (((‖∑ y ∈ Finset.range (M + 1),
            eC (∑ j : Fin n, α j * (y : ℝ) ^ ((j : ℕ) + 1))‖ : ℝ) ^ (2 * k) : ℂ)
          * eC (-(∑ j : Fin n, α j * (μ j : ℝ))))
      = ∫ α in cu, ∑ w ∈ W, eC (∑ j : Fin n, α j * (((cr w j - μ j : ℤ)) : ℝ)) := by
        exact MeasureTheory.integral_congr_ae (Filter.EventuallyEq.of_eq (funext hpt))
    _ = ∑ w ∈ W, ∫ α in cu,
          eC (∑ j : Fin n, α j * (((cr w j - μ j : ℤ)) : ℝ)) :=
        MeasureTheory.integral_finsetSum W hint
    _ = ∑ w ∈ W, ((if (∀ j : Fin n, cr w j = μ j) then (1:ℂ) else 0)) :=
        Finset.sum_congr rfl (fun w _ => hterm w)
    _ = ((Finset.filter (fun w : (Fin k → ℕ) × (Fin k → ℕ) =>
            ∀ j : Fin n, (∑ i : Fin k,
              ((w.1 i : ℤ) ^ ((j : ℕ) + 1) - (w.2 i : ℤ) ^ ((j : ℕ) + 1))) = μ j) W).card : ℂ) := by
        rw [Finset.sum_boole]






/-! ### the two corollaries of the coefficient identity -/

private lemma karWp_integral_fiber_zero (n k M : ℕ) :
    ∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1),
        (‖∑ y ∈ Finset.range (M + 1),
          eC (∑ j : Fin n, α j * (y : ℝ) ^ ((j : ℕ) + 1))‖ : ℝ) ^ (2 * k)
      = ((Finset.filter (fun w : (Fin k → ℕ) × (Fin k → ℕ) => ∀ j : Fin n,
            (∑ i : Fin k, ((w.1 i : ℤ) ^ ((j : ℕ) + 1) - (w.2 i : ℤ) ^ ((j : ℕ) + 1))) = 0)
          (Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)) ×ˢ
           Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)))).card : ℝ) := by
  have h := karWp_integral_identity n k M (fun _ => (0 : ℤ))
  simp only [Int.cast_zero, mul_zero, Finset.sum_const_zero, neg_zero, karWp_eC_zero,
    mul_one] at h
  have key : ∀ (g : (Fin n → ℝ) → ℝ),
      Complex.ofReal (∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1), g α)
        = ∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1), Complex.ofReal (g α) :=
    fun g => integral_ofReal.symm
  refine Complex.ofReal_injective ?_
  have h2 : ∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1),
        Complex.ofReal ((‖∑ y ∈ Finset.range (M + 1),
          eC (∑ j : Fin n, α j * (y : ℝ) ^ ((j : ℕ) + 1))‖ : ℝ) ^ (2 * k))
      = Complex.ofReal (((Finset.filter (fun w : (Fin k → ℕ) × (Fin k → ℕ) => ∀ j : Fin n,
            (∑ i : Fin k, ((w.1 i : ℤ) ^ ((j : ℕ) + 1) - (w.2 i : ℤ) ^ ((j : ℕ) + 1))) = 0)
          (Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)) ×ˢ
           Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)))).card : ℝ)) := by
    push_cast
    exact h
  exact (key _).trans h2

private lemma karWp_fiber_le_j (n k M : ℕ) (ν : Fin n → ℤ) :
    ((Finset.filter (fun w : (Fin k → ℕ) × (Fin k → ℕ) => ∀ j : Fin n,
          (∑ i : Fin k, ((w.1 i : ℤ) ^ ((j : ℕ) + 1) - (w.2 i : ℤ) ^ ((j : ℕ) + 1))) = ν j)
        (Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)) ×ˢ
         Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)))).card : ℝ)
      ≤ ((Finset.filter (fun w : (Fin k → ℕ) × (Fin k → ℕ) => ∀ j : Fin n,
            (∑ i : Fin k, ((w.1 i : ℤ) ^ ((j : ℕ) + 1) - (w.2 i : ℤ) ^ ((j : ℕ) + 1))) = 0)
          (Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)) ×ˢ
           Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)))).card : ℝ) := by
  classical
  set cu : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1) with hcu
  set W : Finset ((Fin k → ℕ) × (Fin k → ℕ)) :=
    Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)) ×ˢ
    Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)) with hW
  set cr : ((Fin k → ℕ) × (Fin k → ℕ)) → Fin n → ℤ := fun w j =>
    ∑ i : Fin k, ((w.1 i : ℤ) ^ ((j : ℕ) + 1) - (w.2 i : ℤ) ^ ((j : ℕ) + 1)) with hcr
  set Fa : (Fin n → ℝ) → ℝ := fun α =>
    (‖∑ y ∈ Finset.range (M + 1),
      eC (∑ j : Fin n, α j * (y : ℝ) ^ ((j : ℕ) + 1))‖ : ℝ) ^ (2 * k) with hFa
  have hid := karWp_integral_identity n k M ν
  have h0 := karWp_integral_fiber_zero n k M
  have hidF : ∫ α in cu, ((Fa α : ℂ) * eC (-(∑ j : Fin n, α j * (ν j : ℝ))))
      = ((Finset.filter (fun w => ∀ j : Fin n, cr w j = ν j) W).card : ℂ) := by
    have hcu' : cu = Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1) := hcu
    rw [hcu']
    simp only [hFa, hW, hcr]
    push_cast
    exact hid
  have h0F : ∫ α in cu, Fa α = ((Finset.filter (fun w => ∀ j : Fin n, cr w j = 0) W).card : ℝ) := by
    have hcu' : cu = Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1) := hcu
    rw [hcu']
    simp only [hFa, hW, hcr]
    push_cast
    exact h0
  have hK0 : (0 : ℝ) ≤ ((Finset.filter (fun w => ∀ j : Fin n, cr w j = 0) W).card : ℝ) := by
    positivity
  calc ((Finset.filter (fun w => ∀ j : Fin n, cr w j = ν j) W).card : ℝ)
      = ‖((Finset.filter (fun w => ∀ j : Fin n, cr w j = ν j) W).card : ℂ)‖ := by
        rw [Complex.norm_natCast]
    _ = ‖∫ α in cu, ((Fa α : ℂ) * eC (-(∑ j : Fin n, α j * (ν j : ℝ))))‖ := by rw [hidF]
    _ ≤ ∫ α in cu, ‖(Fa α : ℂ) * eC (-(∑ j : Fin n, α j * (ν j : ℝ)))‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ = ∫ α in cu, Fa α := by
        refine MeasureTheory.integral_congr_ae (Filter.EventuallyEq.of_eq (funext (fun α => ?_)))
        have hnn : 0 ≤ Fa α := by rw [hFa]; positivity
        rw [norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    _ = ((Finset.filter (fun w => ∀ j : Fin n, cr w j = 0) W).card : ℝ) := h0F

/-! ### reindexing `Icc 1 n` against `Fin n` -/

private lemma karWp_sum_Icc_fin {A : Type*} [AddCommMonoid A] (n : ℕ) (g : ℕ → A) :
    ∑ s ∈ Finset.Icc 1 n, g s = ∑ j : Fin n, g ((j : ℕ) + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => g (i + 1)) n]
  refine Finset.sum_bij (fun s _ => s - 1) (fun s hs => ?_) (fun a ha b hb h => ?_)
    (fun b hb => ?_) (fun s hs => ?_)
  · simp only [Finset.mem_Icc] at hs; simp only [Finset.mem_range]; omega
  · simp only [Finset.mem_Icc] at ha hb; omega
  · simp only [Finset.mem_range] at hb
    exact ⟨b + 1, by simp only [Finset.mem_Icc]; omega, by show b + 1 - 1 = b; omega⟩
  · simp only [Finset.mem_Icc] at hs
    show g s = g (s - 1 + 1); congr 1; omega

private lemma karWp_prod_Icc_fin {A : Type*} [CommMonoid A] (n : ℕ) (g : ℕ → A) :
    ∏ s ∈ Finset.Icc 1 n, g s = ∏ j : Fin n, g ((j : ℕ) + 1) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => g (i + 1)) n]
  refine Finset.prod_bij (fun s _ => s - 1) (fun s hs => ?_) (fun a ha b hb h => ?_)
    (fun b hb => ?_) (fun s hs => ?_)
  · simp only [Finset.mem_Icc] at hs; simp only [Finset.mem_range]; omega
  · simp only [Finset.mem_Icc] at ha hb; omega
  · simp only [Finset.mem_range] at hb
    exact ⟨b + 1, by simp only [Finset.mem_Icc]; omega, by show b + 1 - 1 = b; omega⟩
  · simp only [Finset.mem_Icc] at hs
    show g s = g (s - 1 + 1); congr 1; omega

/-! ### the per-`y` reduction of the inner sum -/

private lemma karWp_inner_eq (n M : ℕ) (c : ℝ) (B : ℕ → ℝ) (y : ℕ) :
    ‖∑ z ∈ Finset.range (M + 1),
        eC (c + ∑ s ∈ Finset.Icc 1 n, B s * (((y * z : ℕ) : ℝ) ^ s))‖
      = ‖∑ z ∈ Finset.range (M + 1),
          eC (∑ j : Fin n, (B ((j : ℕ) + 1) * (y : ℝ) ^ ((j : ℕ) + 1))
            * (z : ℝ) ^ ((j : ℕ) + 1))‖ := by
  have hsum : ∀ z : ℕ, (∑ s ∈ Finset.Icc 1 n, B s * (((y * z : ℕ) : ℝ) ^ s))
      = ∑ j : Fin n, (B ((j : ℕ) + 1) * (y : ℝ) ^ ((j : ℕ) + 1))
          * (z : ℝ) ^ ((j : ℕ) + 1) := by
    intro z
    rw [karWp_sum_Icc_fin (A := ℝ) n (fun s => B s * (((y * z : ℕ) : ℝ) ^ s))]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    push_cast
    rw [mul_pow]
    ring
  have h1 : ∀ z : ℕ, eC (c + ∑ s ∈ Finset.Icc 1 n, B s * (((y * z : ℕ) : ℝ) ^ s))
      = eC c * eC (∑ j : Fin n, (B ((j : ℕ) + 1) * (y : ℝ) ^ ((j : ℕ) + 1))
          * (z : ℝ) ^ ((j : ℕ) + 1)) := by
    intro z
    rw [karWp_eC_add, hsum z]
  simp only [h1, ← Finset.mul_sum, norm_mul, norm_eC, one_mul]

/-! ### the box membership of the power-sum difference -/

private lemma karWp_cr_bound (k M : ℕ) (w : (Fin k → ℕ) × (Fin k → ℕ))
    (h1 : w.1 ∈ Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)))
    (h2 : w.2 ∈ Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1))) (j : ℕ) :
    -(((k * M ^ j : ℕ)) : ℤ) ≤ ∑ i : Fin k, ((w.1 i : ℤ) ^ j - (w.2 i : ℤ) ^ j)
      ∧ ∑ i : Fin k, ((w.1 i : ℤ) ^ j - (w.2 i : ℤ) ^ j) ≤ (((k * M ^ j : ℕ)) : ℤ) := by
  have hm : ∀ i : Fin k, w.1 i ≤ M ∧ w.2 i ≤ M := by
    intro i
    refine ⟨?_, ?_⟩
    · have := (Fintype.mem_piFinset.mp h1) i
      simp only [Finset.mem_range] at this; omega
    · have := (Fintype.mem_piFinset.mp h2) i
      simp only [Finset.mem_range] at this; omega
  have hpow : ∀ (i : Fin k) (c : ℕ), c ≤ M → (c : ℤ) ^ j ≤ ((M ^ j : ℕ) : ℤ) := by
    intro i c hc
    have h : (c : ℤ) ≤ (M : ℤ) := by exact_mod_cast hc
    have := pow_le_pow_left₀ (by positivity : (0:ℤ) ≤ (c : ℤ)) h j
    simpa using this
  have hnn : ∀ (c : ℕ), (0:ℤ) ≤ (c : ℤ) ^ j := fun c => by positivity
  constructor
  · have hterm : ∀ i : Fin k, -(((M ^ j : ℕ)) : ℤ) ≤ (w.1 i : ℤ) ^ j - (w.2 i : ℤ) ^ j := by
      intro i
      have hb := hpow i (w.2 i) (hm i).2
      have hc := hnn (w.1 i)
      omega
    calc -(((k * M ^ j : ℕ)) : ℤ) = ∑ _i : Fin k, (-(((M ^ j : ℕ)) : ℤ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ ∑ i : Fin k, ((w.1 i : ℤ) ^ j - (w.2 i : ℤ) ^ j) := Finset.sum_le_sum (fun i _ => hterm i)
  · have hterm : ∀ i : Fin k, (w.1 i : ℤ) ^ j - (w.2 i : ℤ) ^ j ≤ (((M ^ j : ℕ)) : ℤ) := by
      intro i
      have hb := hpow i (w.1 i) (hm i).1
      have hc := hnn (w.2 i)
      omega
    calc ∑ i : Fin k, ((w.1 i : ℤ) ^ j - (w.2 i : ℤ) ^ j)
        ≤ ∑ _i : Fin k, (((M ^ j : ℕ)) : ℤ) := Finset.sum_le_sum (fun i _ => hterm i)
      _ = (((k * M ^ j : ℕ)) : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring

private lemma karWp_cr_mem (n k M : ℕ) (w : (Fin k → ℕ) × (Fin k → ℕ))
    (hw : w ∈ Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)) ×ˢ
           Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1))) :
    (fun j : Fin n => ∑ i : Fin k,
        ((w.1 i : ℤ) ^ ((j : ℕ) + 1) - (w.2 i : ℤ) ^ ((j : ℕ) + 1)))
      ∈ Fintype.piFinset (fun j : Fin n =>
          Finset.Icc (-(((k * M ^ ((j : ℕ) + 1) : ℕ)) : ℤ)) (((k * M ^ ((j : ℕ) + 1) : ℕ)) : ℤ)) := by
  rw [Fintype.mem_piFinset]
  intro j
  rw [Finset.mem_Icc]
  exact karWp_cr_bound k M w (Finset.mem_product.mp hw).1 (Finset.mem_product.mp hw).2 ((j : ℕ) + 1)


/-! ### grouping a sum over `W` by the power-sum difference -/

private lemma karWp_group_le (n k M : ℕ) (J : ℝ) (f : (Fin n → ℤ) → ℝ)
    (hJ : J = ((Finset.filter (fun w : (Fin k → ℕ) × (Fin k → ℕ) => ∀ j : Fin n,
            (∑ i : Fin k, ((w.1 i : ℤ) ^ ((j : ℕ) + 1) - (w.2 i : ℤ) ^ ((j : ℕ) + 1))) = 0)
          (Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)) ×ˢ
           Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)))).card : ℝ))
    (hf : ∀ ν, 0 ≤ f ν) :
    ∑ w ∈ Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)) ×ˢ
           Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)),
        f (fun j => ∑ i : Fin k,
            ((w.1 i : ℤ) ^ ((j : ℕ) + 1) - (w.2 i : ℤ) ^ ((j : ℕ) + 1)))
      ≤ J * ∑ ν ∈ Fintype.piFinset (fun j : Fin n =>
            Finset.Icc (-(((k * M ^ ((j : ℕ) + 1) : ℕ)) : ℤ)) (((k * M ^ ((j : ℕ) + 1) : ℕ)) : ℤ)), f ν := by
  classical
  set W : Finset ((Fin k → ℕ) × (Fin k → ℕ)) :=
    Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)) ×ˢ
    Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)) with hW
  set Box : Finset (Fin n → ℤ) := Fintype.piFinset (fun j : Fin n =>
    Finset.Icc (-(((k * M ^ ((j : ℕ) + 1) : ℕ)) : ℤ)) (((k * M ^ ((j : ℕ) + 1) : ℕ)) : ℤ)) with hBox
  set cr : ((Fin k → ℕ) × (Fin k → ℕ)) → Fin n → ℤ := fun w j =>
    ∑ i : Fin k, ((w.1 i : ℤ) ^ ((j : ℕ) + 1) - (w.2 i : ℤ) ^ ((j : ℕ) + 1)) with hcr
  have hfib : ∀ ν : Fin n → ℤ, ((W.filter (fun w => cr w = ν)).card : ℝ) ≤ J := by
    intro ν
    have h1 := karWp_fiber_le_j n k M ν
    simp only [← hW, ← hcr] at h1
    rw [hJ]
    rw [show W.filter (fun w => cr w = ν) = W.filter (fun w => ∀ j : Fin n, cr w j = ν j) from
      Finset.filter_congr (fun w _ => funext_iff)]
    exact h1
  have hmem : ∀ w ∈ W, cr w ∈ Box := by
    intro w hw
    have h2 : (fun j : Fin n => ∑ i : Fin k,
        ((w.1 i : ℤ) ^ ((j : ℕ) + 1) - (w.2 i : ℤ) ^ ((j : ℕ) + 1))) ∈ Box := by
      rw [hBox]
      exact karWp_cr_mem n k M w (by rw [hW] at hw; exact hw)
    rwa [hcr]
  calc ∑ w ∈ W, f (cr w)
      = ∑ ν ∈ Box, ∑ w ∈ W.filter (fun w => cr w = ν), f (cr w) :=
        (Finset.sum_fiberwise_of_maps_to hmem (fun w => f (cr w))).symm
    _ = ∑ ν ∈ Box, ((W.filter (fun w => cr w = ν)).card : ℝ) * f ν := by
        refine Finset.sum_congr rfl (fun ν _ => ?_)
        rw [show ∑ w ∈ W.filter (fun w => cr w = ν), f (cr w)
            = ∑ _w ∈ W.filter (fun w => cr w = ν), f ν from by
          refine Finset.sum_congr rfl (fun w hw => ?_)
          rw [(Finset.mem_filter.mp hw).2]]
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ ν ∈ Box, J * f ν :=
        Finset.sum_le_sum (fun ν _ => mul_le_mul_of_nonneg_right (hfib ν) (hf ν))
    _ = J * ∑ ν ∈ Box, f ν := (Finset.mul_sum _ _ _).symm


/-! ### the second expansion: the sum over the box -/

private lemma karWp_box_sum_le (n k M : ℕ) (B : ℕ → ℝ) (J : ℝ)
    (T : (Fin n → ℤ) → ℂ)
    (hT : ∀ μ, T μ = ∑ y ∈ Finset.range (M + 1),
        eC (∑ j : Fin n, (B ((j : ℕ) + 1) * (μ j : ℝ)) * (y : ℝ) ^ ((j : ℕ) + 1)))
    (hJ : J = ((Finset.filter (fun w : (Fin k → ℕ) × (Fin k → ℕ) => ∀ j : Fin n,
            (∑ i : Fin k, ((w.1 i : ℤ) ^ ((j : ℕ) + 1) - (w.2 i : ℤ) ^ ((j : ℕ) + 1))) = 0)
          (Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)) ×ˢ
           Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)))).card : ℝ)) :
    ∑ μ ∈ Fintype.piFinset (fun j : Fin n =>
          Finset.Icc (-(((k * M ^ ((j : ℕ) + 1) : ℕ)) : ℤ)) (((k * M ^ ((j : ℕ) + 1) : ℕ)) : ℤ)),
        ‖T μ‖ ^ (2 * k)
      ≤ J * ∏ j : Fin n,
          ∑ μ ∈ Finset.Icc (-(((k * M ^ ((j : ℕ) + 1) : ℕ)) : ℤ)) (((k * M ^ ((j : ℕ) + 1) : ℕ)) : ℤ),
            ‖∑ t ∈ Finset.Icc (-(((k * M ^ ((j : ℕ) + 1) : ℕ)) : ℤ)) (((k * M ^ ((j : ℕ) + 1) : ℕ)) : ℤ),
              eC (B ((j : ℕ) + 1) * (t : ℝ) * (μ : ℝ))‖ := by
  classical
  set Lb : Fin n → ℤ := fun j => (((k * M ^ ((j : ℕ) + 1) : ℕ)) : ℤ) with hLb
  set W : Finset ((Fin k → ℕ) × (Fin k → ℕ)) :=
    Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)) ×ˢ
    Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)) with hW
  set Box : Finset (Fin n → ℤ) := Fintype.piFinset (fun j : Fin n => Finset.Icc (-(Lb j)) (Lb j)) with hBox
  set cr : ((Fin k → ℕ) × (Fin k → ℕ)) → Fin n → ℤ := fun w j =>
    ∑ i : Fin k, ((w.1 i : ℤ) ^ ((j : ℕ) + 1) - (w.2 i : ℤ) ^ ((j : ℕ) + 1)) with hcr
  set Gi : Fin n → ℤ → ℝ := fun j ν =>
    ‖∑ μ ∈ Finset.Icc (-(Lb j)) (Lb j), eC (B ((j : ℕ) + 1) * (μ : ℝ) * (ν : ℝ))‖ with hGi
  have hexp : ∀ μ : Fin n → ℤ, ((‖T μ‖ : ℝ) ^ (2 * k) : ℂ)
      = ∑ w ∈ W, ∏ j : Fin n, eC (B ((j : ℕ) + 1) * (μ j : ℝ) * (cr w j : ℝ)) := by
    intro μ
    rw [hT μ]
    rw [karWp_exp n k M (fun j => B ((j : ℕ) + 1) * (μ j : ℝ))]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [karWp_eC_sum]
  have hstep1 : ((∑ μ ∈ Box, (‖T μ‖ : ℝ) ^ (2 * k) : ℝ) : ℂ)
      = ∑ μ ∈ Box, ∑ w ∈ W, ∏ j : Fin n, eC (B ((j : ℕ) + 1) * (μ j : ℝ) * (cr w j : ℝ)) := by
    push_cast
    exact Finset.sum_congr rfl (fun μ _ => hexp μ)
  have hstep2 : (∑ μ ∈ Box, ∑ w ∈ W, ∏ j : Fin n,
        eC (B ((j : ℕ) + 1) * (μ j : ℝ) * (cr w j : ℝ)))
      = ∑ w ∈ W, ∑ μ ∈ Box, ∏ j : Fin n, eC (B ((j : ℕ) + 1) * (μ j : ℝ) * (cr w j : ℝ)) :=
    Finset.sum_comm
  have hstep3 : ∀ w : (Fin k → ℕ) × (Fin k → ℕ),
      (∑ μ ∈ Box, ∏ j : Fin n, eC (B ((j : ℕ) + 1) * (μ j : ℝ) * (cr w j : ℝ)))
        = ∏ j : Fin n, (∑ μ ∈ Finset.Icc (-(Lb j)) (Lb j),
            eC (B ((j : ℕ) + 1) * (μ : ℝ) * (cr w j : ℝ))) := by
    intro w
    rw [hBox, Finset.prod_univ_sum]
  have hGF : ∀ (w : (Fin k → ℕ) × (Fin k → ℕ)),
      (∏ j : Fin n, ‖∑ μ ∈ Finset.Icc (-(Lb j)) (Lb j),
          eC (B ((j : ℕ) + 1) * (μ : ℝ) * (cr w j : ℝ))‖) = ∏ j : Fin n, Gi j (cr w j) := by
    intro w
    exact Finset.prod_congr rfl (fun j _ => rfl)
  calc ∑ μ ∈ Box, (‖T μ‖ : ℝ) ^ (2 * k)
      = ‖((∑ μ ∈ Box, (‖T μ‖ : ℝ) ^ (2 * k) : ℝ) : ℂ)‖ := by
        have hnn : (0:ℝ) ≤ ∑ μ ∈ Box, (‖T μ‖ : ℝ) ^ (2 * k) :=
          Finset.sum_nonneg (fun μ _ => by positivity)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    _ = ‖∑ w ∈ W, ∏ j : Fin n, (∑ μ ∈ Finset.Icc (-(Lb j)) (Lb j),
            eC (B ((j : ℕ) + 1) * (μ : ℝ) * (cr w j : ℝ)))‖ := by
        rw [hstep1, hstep2]
        congr 1
        exact Finset.sum_congr rfl (fun w _ => hstep3 w)
    _ ≤ ∑ w ∈ W, ‖∏ j : Fin n, (∑ μ ∈ Finset.Icc (-(Lb j)) (Lb j),
            eC (B ((j : ℕ) + 1) * (μ : ℝ) * (cr w j : ℝ)))‖ :=
        norm_sum_le _ _
    _ = ∑ w ∈ W, ∏ j : Fin n, Gi j (cr w j) := by
        refine Finset.sum_congr rfl (fun w _ => ?_)
        rw [norm_prod]
    _ ≤ J * ∑ ν ∈ Box, ∏ j : Fin n, Gi j (ν j) :=
        karWp_group_le n k M J (fun ν => ∏ j : Fin n, Gi j (ν j)) hJ
          (fun ν => Finset.prod_nonneg (fun j _ => norm_nonneg _))
    _ = J * ∏ j : Fin n, (∑ ν ∈ Finset.Icc (-(Lb j)) (Lb j), Gi j ν) := by
        rw [hBox, Finset.prod_univ_sum]
    _ = J * ∏ j : Fin n, (∑ μ ∈ Finset.Icc (-(Lb j)) (Lb j),
            ‖∑ t ∈ Finset.Icc (-(Lb j)) (Lb j), eC (B ((j : ℕ) + 1) * (t : ℝ) * (μ : ℝ))‖) := by
        rw [hGi]

/-- LEAF: the rest of display (5) of Karacuba p. 246, class HARD. With
`a_y = |Σ_{z ≤ M} e(c + Σ_j B_j (yz)^j)|` and `J_k(0) = ∫_{[0,1]^n} |Σ_{y ≤ M} e(α_1 y + ... + α_n y^n)|^{2k}`:
`(Σ_y a_y^{2k})^{2k} ≤ (M+1)^{4k²-2k} J_k(0)² ∏_{s=1}^n Σ_{|μ| ≤ kM^s} |Σ_{|λ| ≤ kM^s} e(B_s λ μ)|`.
Steps: `a_y^{2k} = |Σ_λ J_k(λ) e(Σ_j B_j y^j λ_j)|`; Lemma 4 b with weights `J_k(λ)` and
`Σ_λ J_k(λ) = (M+1)^{2k}`; `J_k(λ) ≤ J_k(0)`; the second expansion over `μ` and `|λ_s| ≤ kM^s`. -/
theorem leaf_karW_display5_inner (n k M : ℕ) (hk : 1 ≤ k) (c : ℝ) (B : ℕ → ℝ) :
    (∑ y ∈ Finset.range (M + 1), ‖∑ z ∈ Finset.range (M + 1),
        eC (c + ∑ j ∈ Finset.Icc 1 n, B j * (((y * z : ℕ) : ℝ) ^ j))‖ ^ (2 * k)) ^ (2 * k)
      ≤ ((M : ℝ) + 1) ^ (4 * k ^ 2 - 2 * k) *
        (∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1),
          ‖∑ y ∈ Finset.range (M + 1), eC (∑ j : Fin n, α j * (y : ℝ) ^ ((j : ℕ) + 1))‖ ^ (2 * k)) ^ 2 *
        ∏ s ∈ Finset.Icc 1 n, ∑ μ ∈ Finset.Icc (-((k * M ^ s : ℕ) : ℤ)) ((k * M ^ s : ℕ) : ℤ),
          ‖∑ t ∈ Finset.Icc (-((k * M ^ s : ℕ) : ℤ)) ((k * M ^ s : ℕ) : ℤ),
            eC (B s * (t : ℝ) * (μ : ℝ))‖ := by
  classical
  set S : Finset ℕ := Finset.range (M + 1) with hS
  set W : Finset ((Fin k → ℕ) × (Fin k → ℕ)) :=
    Fintype.piFinset (fun _ : Fin k => S) ×ˢ Fintype.piFinset (fun _ : Fin k => S) with hW
  set cr : ((Fin k → ℕ) × (Fin k → ℕ)) → Fin n → ℤ := fun w j =>
    ∑ i : Fin k, ((w.1 i : ℤ) ^ ((j : ℕ) + 1) - (w.2 i : ℤ) ^ ((j : ℕ) + 1)) with hcr
  set T : (Fin n → ℤ) → ℂ := fun μ => ∑ y ∈ S,
    eC (∑ j : Fin n, (B ((j : ℕ) + 1) * (μ j : ℝ)) * (y : ℝ) ^ ((j : ℕ) + 1)) with hT
  set Lb : Fin n → ℤ := fun j => (((k * M ^ ((j : ℕ) + 1) : ℕ)) : ℤ) with hLb
  set Box : Finset (Fin n → ℤ) := Fintype.piFinset (fun j : Fin n => Finset.Icc (-(Lb j)) (Lb j)) with hBox
  set Sb : Fin n → ℝ := fun j => ∑ μ ∈ Finset.Icc (-(Lb j)) (Lb j),
    ‖∑ t ∈ Finset.Icc (-(Lb j)) (Lb j), eC (B ((j : ℕ) + 1) * (t : ℝ) * (μ : ℝ))‖ with hSb
  set J : ℝ := ∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1),
    (‖∑ y ∈ S, eC (∑ j : Fin n, α j * (y : ℝ) ^ ((j : ℕ) + 1))‖ : ℝ) ^ (2 * k) with hJ
  rw [show (∏ s ∈ Finset.Icc 1 n,
        ∑ μ ∈ Finset.Icc (-((k * M ^ s : ℕ) : ℤ)) ((k * M ^ s : ℕ) : ℤ),
          ‖∑ t ∈ Finset.Icc (-((k * M ^ s : ℕ) : ℤ)) ((k * M ^ s : ℕ) : ℤ),
            eC (B s * (t : ℝ) * (μ : ℝ))‖)
      = ∏ j : Fin n, Sb j from by
    rw [← karWp_prod_Icc_fin (A := ℝ) n (fun s =>
      ∑ μ ∈ Finset.Icc (-((k * M ^ s : ℕ) : ℤ)) ((k * M ^ s : ℕ) : ℤ),
        ‖∑ t ∈ Finset.Icc (-((k * M ^ s : ℕ) : ℤ)) ((k * M ^ s : ℕ) : ℤ),
          eC (B s * (t : ℝ) * (μ : ℝ))‖)]]
  have hJ0 : J = ((W.filter (fun w => ∀ j : Fin n, cr w j = 0)).card : ℝ) := by
    rw [hJ, hS, hW, hcr]
    exact karWp_integral_fiber_zero n k M
  have hJnn : 0 ≤ J := by rw [hJ0]; positivity
  -- step 1: the sum over `y`
  have hstep1 : ∑ y ∈ S, ‖∑ z ∈ S,
        eC (c + ∑ s ∈ Finset.Icc 1 n, B s * (((y * z : ℕ) : ℝ) ^ s))‖ ^ (2 * k)
      = ‖∑ w ∈ W, T (cr w)‖ := by
    have hexp : ∀ y ∈ S, ((‖∑ z ∈ S,
          eC (c + ∑ s ∈ Finset.Icc 1 n, B s * (((y * z : ℕ) : ℝ) ^ s))‖ : ℝ) ^ (2 * k) : ℂ)
        = ∑ w ∈ W, eC (∑ j : Fin n,
            (B ((j : ℕ) + 1) * (cr w j : ℝ)) * (y : ℝ) ^ ((j : ℕ) + 1)) := by
      intro y _
      rw [hS, karWp_inner_eq n M c B y, hW]
      rw [karWp_exp n k M (fun j => B ((j : ℕ) + 1) * (y : ℝ) ^ ((j : ℕ) + 1))]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    have hL : ((∑ y ∈ S, (‖∑ z ∈ S,
          eC (c + ∑ s ∈ Finset.Icc 1 n, B s * (((y * z : ℕ) : ℝ) ^ s))‖ : ℝ) ^ (2 * k) : ℝ) : ℂ)
        = ∑ y ∈ S, ∑ w ∈ W, eC (∑ j : Fin n,
            (B ((j : ℕ) + 1) * (cr w j : ℝ)) * (y : ℝ) ^ ((j : ℕ) + 1)) := by
      have hcast : ((∑ y ∈ S, (‖∑ z ∈ S,
            eC (c + ∑ s ∈ Finset.Icc 1 n, B s * (((y * z : ℕ) : ℝ) ^ s))‖ : ℝ) ^ (2 * k) : ℝ) : ℂ)
          = ∑ y ∈ S, ((‖∑ z ∈ S,
            eC (c + ∑ s ∈ Finset.Icc 1 n, B s * (((y * z : ℕ) : ℝ) ^ s))‖ : ℝ) ^ (2 * k) : ℂ) := by
        push_cast
        ring
      rw [hcast]
      exact Finset.sum_congr rfl (fun y hy => hexp y hy)
    have hR : (∑ y ∈ S, ∑ w ∈ W, eC (∑ j : Fin n,
          (B ((j : ℕ) + 1) * (cr w j : ℝ)) * (y : ℝ) ^ ((j : ℕ) + 1)))
        = ∑ w ∈ W, T (cr w) := by
      rw [Finset.sum_comm]
    have hnn : (0:ℝ) ≤ ∑ y ∈ S, (‖∑ z ∈ S,
        eC (c + ∑ s ∈ Finset.Icc 1 n, B s * (((y * z : ℕ) : ℝ) ^ s))‖ : ℝ) ^ (2 * k) :=
      Finset.sum_nonneg (fun y _ => by positivity)
    calc ∑ y ∈ S, ‖∑ z ∈ S,
          eC (c + ∑ s ∈ Finset.Icc 1 n, B s * (((y * z : ℕ) : ℝ) ^ s))‖ ^ (2 * k)
        = ‖((∑ y ∈ S, (‖∑ z ∈ S,
            eC (c + ∑ s ∈ Finset.Icc 1 n, B s * (((y * z : ℕ) : ℝ) ^ s))‖ : ℝ) ^ (2 * k) : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      _ = ‖∑ y ∈ S, ∑ w ∈ W, eC (∑ j : Fin n,
            (B ((j : ℕ) + 1) * (cr w j : ℝ)) * (y : ℝ) ^ ((j : ℕ) + 1))‖ := by rw [hL]
      _ = ‖∑ w ∈ W, T (cr w)‖ := by rw [hR]
  -- the cardinality of `W`
  have hcard : (W.card : ℝ) = ((M : ℝ) + 1) ^ (2 * k) := by
    have hP : ((Fintype.piFinset (fun _ : Fin k => S)).card : ℝ) = ((M : ℝ) + 1) ^ k := by
      rw [Fintype.card_piFinset, hS]
      simp [Finset.card_range, Finset.prod_const, Fintype.card_fin]
    rw [hW, Finset.card_product]
    push_cast
    rw [hP]
    ring
  -- the power mean over `W`
  have hPM : (∑ w ∈ W, ‖T (cr w)‖) ^ (2 * k)
      ≤ (W.card : ℝ) ^ (2 * k - 1) * ∑ w ∈ W, ‖T (cr w)‖ ^ (2 * k) := by
    have h := pow_sum_div_card_le_sum_pow (s := W) (f := fun w => ‖T (cr w)‖)
      (fun w _ => norm_nonneg _) (2 * k - 1)
    have e : 2 * k - 1 + 1 = 2 * k := by omega
    rw [e] at h
    have hpos : (0:ℝ) < (W.card : ℝ) ^ (2 * k - 1) := by
      have : 0 < (W.card : ℝ) := by
        rw [hcard]; positivity
      positivity
    rw [div_le_iff₀ hpos] at h
    simpa [Nat.mul_comm, mul_comm, mul_assoc] using h
  -- the grouping and the second expansion
  have hgroup := karWp_group_le n k M J (fun ν => ‖T ν‖ ^ (2 * k)) hJ0
    (fun ν => by positivity)
  have hbox := karWp_box_sum_le n k M B J T (fun μ => by rw [hT, hS]) hJ0
  have hbox2 : ∑ μ ∈ Box, ‖T μ‖ ^ (2 * k) ≤ J * ∏ j : Fin n, Sb j := by
    rw [hBox, hSb, hLb]
    exact hbox
  calc (∑ y ∈ Finset.range (M + 1), ‖∑ z ∈ Finset.range (M + 1),
        eC (c + ∑ j ∈ Finset.Icc 1 n, B j * (((y * z : ℕ) : ℝ) ^ j))‖ ^ (2 * k)) ^ (2 * k)
      = (∑ y ∈ S, ‖∑ z ∈ S,
          eC (c + ∑ s ∈ Finset.Icc 1 n, B s * (((y * z : ℕ) : ℝ) ^ s))‖ ^ (2 * k)) ^ (2 * k) := by
        rw [hS]
    _ = ‖∑ w ∈ W, T (cr w)‖ ^ (2 * k) := by rw [hstep1]
    _ ≤ (∑ w ∈ W, ‖T (cr w)‖) ^ (2 * k) :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ (W.card : ℝ) ^ (2 * k - 1) * ∑ w ∈ W, ‖T (cr w)‖ ^ (2 * k) := hPM
    _ ≤ (W.card : ℝ) ^ (2 * k - 1) * (J * ∑ μ ∈ Box, ‖T μ‖ ^ (2 * k)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hgroup
    _ ≤ (W.card : ℝ) ^ (2 * k - 1) * (J * (J * ∏ j : Fin n, Sb j)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hbox2 hJnn
    _ = ((M : ℝ) + 1) ^ (4 * k ^ 2 - 2 * k) *
          ((∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1),
            ‖∑ y ∈ Finset.range (M + 1), eC (∑ j : Fin n, α j * (y : ℝ) ^ ((j : ℕ) + 1))‖ ^ (2 * k)) ^ 2 *
          ∏ j : Fin n, Sb j) := by
        rw [hJ, hcard]
        have hpow : (((M : ℝ) + 1) ^ (2 * k)) ^ (2 * k - 1) = ((M : ℝ) + 1) ^ (4 * k ^ 2 - 2 * k) := by
          rw [← pow_mul]
          have hidx : 2 * k * (2 * k - 1) = 4 * k ^ 2 - 2 * k := by
            rw [Nat.mul_sub, Nat.mul_one]
            congr 1
            ring
          rw [hidx]
        rw [hpow]
        ring
    _ = ((M : ℝ) + 1) ^ (4 * k ^ 2 - 2 * k) *
        (∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1),
          ‖∑ y ∈ Finset.range (M + 1), eC (∑ j : Fin n, α j * (y : ℝ) ^ ((j : ℕ) + 1))‖ ^ (2 * k)) ^ 2 *
        ∏ j : Fin n, Sb j := by
        ring


/-- The exact statement of `leaf_karW_display5`, from the pieces. -/
theorem leaf_karW_display5_of_leaves (n k M : ℕ) (hk : 1 ≤ k) (c : ℝ) (B : ℕ → ℝ) :
    ‖∑ y ∈ Finset.range (M + 1), ∑ z ∈ Finset.range (M + 1),
        eC (c + ∑ j ∈ Finset.Icc 1 n, B j * (((y * z : ℕ) : ℝ) ^ j))‖ ^ (4 * k ^ 2)
      ≤ ((M : ℝ) + 1) ^ (8 * k ^ 2 - 4 * k) *
        (∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1),
          ‖∑ y ∈ Finset.range (M + 1), eC (∑ j : Fin n, α j * (y : ℝ) ^ ((j : ℕ) + 1))‖ ^ (2 * k)) ^ 2 *
        ∏ s ∈ Finset.Icc 1 n, ∑ μ ∈ Finset.Icc (-((k * M ^ s : ℕ) : ℤ)) ((k * M ^ s : ℕ) : ℤ),
          ‖∑ t ∈ Finset.Icc (-((k * M ^ s : ℕ) : ℤ)) ((k * M ^ s : ℕ) : ℤ),
            eC (B s * (t : ℝ) * (μ : ℝ))‖ := by
  set a : ℕ → ℝ := fun y => ‖∑ z ∈ Finset.range (M + 1),
      eC (c + ∑ j ∈ Finset.Icc 1 n, B j * (((y * z : ℕ) : ℝ) ^ j))‖ with ha
  set R : ℝ := (∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1),
          ‖∑ y ∈ Finset.range (M + 1), eC (∑ j : Fin n, α j * (y : ℝ) ^ ((j : ℕ) + 1))‖ ^ (2 * k)) ^ 2 *
        ∏ s ∈ Finset.Icc 1 n, ∑ μ ∈ Finset.Icc (-((k * M ^ s : ℕ) : ℤ)) ((k * M ^ s : ℕ) : ℤ),
          ‖∑ t ∈ Finset.Icc (-((k * M ^ s : ℕ) : ℤ)) ((k * M ^ s : ℕ) : ℤ),
            eC (B s * (t : ℝ) * (μ : ℝ))‖ with hR
  have hinner : (∑ y ∈ Finset.range (M + 1), a y ^ (2 * k)) ^ (2 * k)
      ≤ ((M : ℝ) + 1) ^ (4 * k ^ 2 - 2 * k) * R := by
    have := leaf_karW_display5_inner n k M hk c B
    simpa only [ha, hR, mul_assoc] using this
  have hW : ‖∑ y ∈ Finset.range (M + 1), ∑ z ∈ Finset.range (M + 1),
        eC (c + ∑ j ∈ Finset.Icc 1 n, B j * (((y * z : ℕ) : ℝ) ^ j))‖
      ≤ ∑ y ∈ Finset.range (M + 1), a y := norm_sum_le _ _
  have hm1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [M.cast_nonneg (α := ℝ)]
  have hW2 : ‖∑ y ∈ Finset.range (M + 1), ∑ z ∈ Finset.range (M + 1),
        eC (c + ∑ j ∈ Finset.Icc 1 n, B j * (((y * z : ℕ) : ℝ) ^ j))‖ ^ (2 * k)
      ≤ ((M : ℝ) + 1) ^ (2 * k - 1) * ∑ y ∈ Finset.range (M + 1), a y ^ (2 * k) :=
    (pow_le_pow_left₀ (norm_nonneg _) hW _).trans
      (karW_holder_y M k hk a (fun y => norm_nonneg _))
  have he : 4 * k ^ 2 = 2 * k * (2 * k) := by ring
  rw [he, pow_mul]
  have hS0 : 0 ≤ ∑ y ∈ Finset.range (M + 1), a y ^ (2 * k) :=
    Finset.sum_nonneg (fun y _ => pow_nonneg (norm_nonneg _) _)
  calc (‖∑ y ∈ Finset.range (M + 1), ∑ z ∈ Finset.range (M + 1),
        eC (c + ∑ j ∈ Finset.Icc 1 n, B j * (((y * z : ℕ) : ℝ) ^ j))‖ ^ (2 * k)) ^ (2 * k)
      ≤ (((M : ℝ) + 1) ^ (2 * k - 1) * ∑ y ∈ Finset.range (M + 1), a y ^ (2 * k)) ^ (2 * k) :=
        pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) hW2 _
    _ = ((M : ℝ) + 1) ^ ((2 * k - 1) * (2 * k)) *
          (∑ y ∈ Finset.range (M + 1), a y ^ (2 * k)) ^ (2 * k) := by
        rw [mul_pow, ← pow_mul]
    _ ≤ ((M : ℝ) + 1) ^ ((2 * k - 1) * (2 * k)) * (((M : ℝ) + 1) ^ (4 * k ^ 2 - 2 * k) * R) := by
        gcongr
    _ = ((M : ℝ) + 1) ^ (8 * k ^ 2 - 4 * k) * R := by
        rw [← mul_assoc, ← pow_add]
        congr 2
        have h1 : 2 * k - 1 + 1 = 2 * k := by omega
        zify [show 1 ≤ 2 * k by omega, show 2 * k ≤ 4 * k ^ 2 by nlinarith,
          show 4 * k ≤ 8 * k ^ 2 by nlinarith]
        ring
    _ = _ := by rw [hR]; ring

/-! ### Display (7): the proof of `leaf_karW_display7`

Taken from the sibling split `SPLIT_feed1122p2_leaf_karW_display7` (branch
`omos/ExceptionalSet-SPLIT_feed1122p2_leaf_karW_display7`, commit `a272f891`). -/

/-- `‖e(x)‖ = 1`. -/
theorem karW_eC_norm (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The trivial bound for `𝔖_s`, Karacuba p. 247, used for `s ∉ T`: each inner sum has at most
`2K+1` terms of modulus one. -/
theorem karW_frak_trivial (K : ℕ) (b : ℝ) :
    ∑ μ ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        ‖∑ t ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), eC (b * (t : ℝ) * (μ : ℝ))‖
      ≤ ((2 * K + 1 : ℕ) : ℝ) ^ 2 := by
  have hcard : ((Finset.Icc (-(K : ℤ)) (K : ℤ)).card : ℝ) = ((2 * K + 1 : ℕ) : ℝ) := by
    rw [Int.card_Icc]
    congr 1
    omega
  calc ∑ μ ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        ‖∑ t ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), eC (b * (t : ℝ) * (μ : ℝ))‖
      ≤ ∑ _μ ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ((Finset.Icc (-(K : ℤ)) (K : ℤ)).card : ℝ) := by
        apply Finset.sum_le_sum
        intro μ _
        refine (norm_sum_le _ _).trans ?_
        simp [karW_eC_norm]
    _ = ((2 * K + 1 : ℕ) : ℝ) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring

set_option maxHeartbeats 8000000 in
/-- `e(x + y) = e(x) e(y)`. -/
private theorem karW7_eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 8000000 in
/-- The centred geometric sum over `[-(K:ℤ), K]` has the same norm as the sum over `[1, 2K+1]`. -/
private theorem karW7_inner_norm (K : ℕ) (β : ℝ) :
    ‖∑ t ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), eC (β * (t : ℝ))‖ =
      ‖∑ x ∈ Finset.Icc 1 (2 * K + 1), eC (β * (x : ℝ))‖ := by
  have h₁ : ∑ x ∈ Finset.Icc 1 (2 * K + 1), eC (β * ((x : ℝ) - ((K : ℝ) + 1))) =
      ∑ t ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), eC (β * (t : ℝ)) := by
    apply Finset.sum_bij (fun (x : ℕ) _ => (x : ℤ) - ((K : ℤ) + 1))
    · intro x hx
      simp only [Finset.mem_Icc] at hx ⊢
      omega
    · intro x _ y _ hxy
      omega
    · intro t ht
      refine ⟨(t + ((K : ℤ) + 1)).toNat, ?_, ?_⟩
      · simp only [Finset.mem_Icc] at ht ⊢
        omega
      · simp only [Finset.mem_Icc] at ht
        omega
    · intro x _
      congr 1
      push_cast
      ring
  have h₂ : ∑ x ∈ Finset.Icc 1 (2 * K + 1), eC (β * ((x : ℝ) - ((K : ℝ) + 1))) =
      eC (-(β * ((K : ℝ) + 1))) * ∑ x ∈ Finset.Icc 1 (2 * K + 1), eC (β * (x : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← karW7_eC_add]
    congr 1
    ring
  have h₃ : ∑ t ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), eC (β * (t : ℝ)) =
      eC (-(β * ((K : ℝ) + 1))) * ∑ x ∈ Finset.Icc 1 (2 * K + 1), eC (β * (x : ℝ)) :=
    h₁.symm.trans h₂
  rw [h₃, norm_mul, karW_eC_norm, one_mul]

set_option maxHeartbeats 4000000 in
/-- LEAF: display (6) and Lemma 3 for one index `s ∈ T`, Karacuba p. 246 bottom to p. 247, class
HARD. With `M = P2`, `B_s = f^{(s)}(a)/s!`, `ρ = min(c1/3, c3, c4)` and `k ≥ n(n+1)/4`:
`𝔖_s ≤ 2^{8k} 30k² 9n log P (P2+1)^{2s} P^{-ρ s}`. Steps: the geometric sum bound
`≤ min(2kP2^s+1, 1/(2⟨B_s μ⟩))`; the approximation `B_s = 1/Q_s + θ_s/Q_s²` with
`P^{c2 s} - 1 ≤ Q_s ≤ P^{c2 s}` from `KarHyp` and Lemma 3; the bounds `Q_s^{-1} ≤ 2P^{-c3 s}`,
`P2^{-1} ≤ 2P^{-c1/3}`, `P2^{-2s}Q_s ≤ 2^{2s}P^{-c4 s}` from `n ≥ karN0`. The factor `2^{8k}`
covers the powers of `2` the paper drops. -/
theorem leaf_karW_display7_factor (h3 : KarLemma3) :
    ∀ c0 c1 c2 c3 c4 : ℝ, 0 < c0 → 0 < c1 → 0 < c2 → 0 < c3 → 0 < c4 →
      c0 < 1 → c1 < 1 → c2 + c4 < c1 →
      ∃ cc0 : ℝ, 0 < cc0 ∧
        ∀ (N P n : ℕ) (f : ℝ → ℝ) (T : Finset ℕ) (a k : ℕ), 0 < P → 2 ≤ n →
          karN0 c1 c2 c4 ≤ n → Real.exp (cc0 * (n : ℝ) ^ 2) ≤ P →
          KarHyp c0 c1 c2 c3 N P n f T → N ≤ a → a + karP2 c1 n P ^ 2 ≤ N + P →
          n * (n + 1) ≤ 4 * k → ∀ s ∈ T,
              ∑ μ ∈ Finset.Icc (-((k * karP2 c1 n P ^ s : ℕ) : ℤ)) ((k * karP2 c1 n P ^ s : ℕ) : ℤ),
                ‖∑ t ∈ Finset.Icc (-((k * karP2 c1 n P ^ s : ℕ) : ℤ)) ((k * karP2 c1 n P ^ s : ℕ) : ℤ),
                  eC (iteratedDeriv s f (a : ℝ) / (s.factorial : ℝ) * (t : ℝ) * (μ : ℝ))‖
            ≤ 2 ^ (8 * k) * (30 * (k : ℝ) ^ 2) * (9 * (n : ℝ)) *
              Real.log (P : ℝ) * ((karP2 c1 n P : ℝ) + 1) ^ (2 * s) *
              (P : ℝ) ^ (-(min (c1 / 3) (min c3 c4) * (s : ℝ))) := by
  intro c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 hc01 hc11 hc241
  refine ⟨1 + 100 / c1, by positivity, ?_⟩
  intro N P n f T a k hP hn hn0 hbig hH ha haP hnk s hsT
  have hPr : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnr : (0 : ℝ) < (n : ℝ) := by linarith
  have hn12 : 12 ≤ n := by
    have h : (12 : ℝ) ≤ (n : ℝ) := le_trans (le_max_left _ _) hn0
    exact_mod_cast h
  have hn12R : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn12
  have hlogP : (1 + 100 / c1) * (n : ℝ) ^ 2 ≤ Real.log (P : ℝ) := by
    have hpos : (0 : ℝ) < Real.exp ((1 + 100 / c1) * (n : ℝ) ^ 2) := Real.exp_pos _
    have h := Real.log_le_log hpos hbig
    rwa [Real.log_exp] at h
  have h0n : karN0 c1 c2 c4 ≤ (n : ℝ) := hn0
  have hsqrt : 1 / Real.sqrt c1 ≤ (n : ℝ) := by
    refine le_trans ?_ h0n
    rw [karN0]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hbrt : 1 / (c1 - (c2 + c4)) ^ ((1 : ℝ) / 3) ≤ (n : ℝ) := by
    refine le_trans ?_ h0n
    rw [karN0]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hscale : 1 ≤ c1 * (n : ℝ) ^ 2 := LeanLab.ExceptionalSet.Decomp538a.karacuba_large_order_scale c1 n hc1 hsqrt
  have hcpos : 0 < c1 - (c2 + c4) := by linarith
  have hn3pos : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  have hcd : 1 / (n : ℝ) ^ 3 ≤ c1 - (c2 + c4) := by
    have hx : 0 < (c1 - (c2 + c4)) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hcpos _
    have h1 : 1 ≤ (n : ℝ) * (c1 - (c2 + c4)) ^ ((1 : ℝ) / 3) := by
      rw [div_le_iff₀ hx] at hbrt
      linarith
    have h3c : ((c1 - (c2 + c4)) ^ ((1 : ℝ) / 3)) ^ 3 = c1 - (c2 + c4) := by
      rw [← Real.rpow_mul_natCast hcpos.le,
        show ((1 : ℝ) / 3) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    have h4 : 1 ≤ ((n : ℝ) * (c1 - (c2 + c4)) ^ ((1 : ℝ) / 3)) ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h1 3
      simpa using h
    have h5 : ((n : ℝ) * (c1 - (c2 + c4)) ^ ((1 : ℝ) / 3)) ^ 3
        = (n : ℝ) ^ 3 * (c1 - (c2 + c4)) := by
      rw [mul_pow, h3c]
    rw [h5] at h4
    rw [div_le_iff₀ hn3pos]
    linarith
  have hkey : c2 + c4 + 1 / ((n : ℝ) ^ 2 * (n + 1)) ≤ c1 := by
    have hle : 1 / ((n : ℝ) ^ 2 * (n + 1)) ≤ 1 / (n : ℝ) ^ 3 := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [sq_nonneg (n : ℝ), hnr.le]
    linarith
  have hsI := Finset.mem_Icc.1 (hH.2.2.1 hsT)
  have hs2 : 2 ≤ s := hsI.1
  have hsn : s ≤ n := hsI.2
  have hs2R : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
  have hsnR : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsn
  have hnkR : (n : ℝ) ≤ (k : ℝ) := by
    have h : ((n * (n + 1) : ℕ) : ℝ) ≤ ((4 * k : ℕ) : ℝ) := by exact_mod_cast hnk
    push_cast at h
    nlinarith [hnr.le, h]
  have hnkNat : n ≤ k := by exact_mod_cast hnkR
  have hk7 : (7 : ℝ) ≤ (k : ℝ) := by
    have h : (12 : ℝ) ≤ (k : ℝ) := le_trans hn12R hnkR
    linarith
  have hs8k : s ≤ 8 * k := by omega
  set M : ℕ := karP2 c1 n P with hM
  set e : ℝ := c1 / 2 - 1 / (2 * ((n : ℝ) ^ 2 * (n + 1))) with he
  have hMval : M = ⌊(P : ℝ) ^ e⌋₊ := by simp only [hM, karP2, he]
  have he_ge : c1 / 3 ≤ e := by
    have hd : 0 < 2 * ((n : ℝ) ^ 2 * (n + 1)) := by positivity
    have h3 : (3 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hnn0 : (0 : ℝ) ≤ c1 * (n : ℝ) ^ 2 := by positivity
    have hmul : (1 : ℝ) * 3 ≤ (c1 * (n : ℝ) ^ 2) * ((n : ℝ) + 1) :=
      mul_le_mul hscale h3 (by norm_num) hnn0
    have hi : 1 / (2 * ((n : ℝ) ^ 2 * (n + 1))) ≤ c1 / 6 := by
      rw [div_le_iff₀ hd]
      linarith [hmul]
    simp only [he]
    linarith
  have hlog2 : Real.log 2 ≤ e * Real.log (P : ℝ) := by
    have hnn0 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
    have h1 : (c1 / 3) * ((1 + 100 / c1) * (n : ℝ) ^ 2) ≤ e * Real.log (P : ℝ) :=
      mul_le_mul he_ge hlogP (by positivity) (by linarith)
    have h2 : (c1 / 3) * ((1 + 100 / c1) * (n : ℝ) ^ 2)
        = (c1 / 3 + 100 / 3) * (n : ℝ) ^ 2 := by
      field_simp
    have h3 : (33 : ℝ) ≤ c1 / 3 + 100 / 3 := by linarith
    have h4 : (144 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h5 : (4752 : ℝ) ≤ (c1 / 3 + 100 / 3) * (n : ℝ) ^ 2 := by nlinarith [h3, h4]
    have h6 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    rw [h2] at h1
    linarith
  have hPe2 : (2 : ℝ) ≤ (P : ℝ) ^ e := by
    rw [Real.rpow_def_of_pos hPr]
    have h1 : Real.log 2 ≤ Real.log (P : ℝ) * e := by rw [mul_comm]; exact hlog2
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (Real.log (P : ℝ) * e) := Real.exp_le_exp.2 h1
  have hMgt : (P : ℝ) ^ e - 1 < (M : ℝ) := by
    have h := Nat.lt_floor_add_one ((P : ℝ) ^ e)
    rw [hMval]
    linarith
  have hMge : (P : ℝ) ^ e / 2 ≤ (M : ℝ) := by linarith
  have hMinv : (1 : ℝ) / (M : ℝ) ≤ 2 * (P : ℝ) ^ (-e) := by
    have h2 : (0 : ℝ) < (P : ℝ) ^ e / 2 := by linarith
    have h3 := one_div_le_one_div_of_le h2 hMge
    refine h3.trans_eq ?_
    rw [Real.rpow_neg hPr.le]
    field_simp
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by
    have h : (1 : ℝ) ≤ (P : ℝ) ^ e / 2 := by linarith
    linarith
  set X : ℝ := (M : ℝ) ^ s with hX
  have hX1 : (1 : ℝ) ≤ X := by rw [hX]; exact one_le_pow₀ hM1
  have hXpos : (0 : ℝ) < X := by linarith
  have hX2le : X ^ 2 ≤ ((M : ℝ) + 1) ^ (2 * s) := by
    have hbase : (M : ℝ) ^ s ≤ ((M : ℝ) + 1) ^ s :=
      pow_le_pow_left₀ (by positivity) (by linarith) s
    calc X ^ 2 = ((M : ℝ) ^ s) ^ 2 := by rw [hX]
      _ ≤ (((M : ℝ) + 1) ^ s) ^ 2 := pow_le_pow_left₀ (by positivity) hbase 2
      _ = ((M : ℝ) + 1) ^ (2 * s) := by rw [← pow_mul, mul_comm]
  have haI : (a : ℝ) ∈ Set.Icc (N : ℝ) ((N : ℝ) + (P : ℝ)) := by
    refine ⟨by exact_mod_cast ha, ?_⟩
    have h : a ≤ N + P := le_trans (Nat.le_add_right a (M ^ 2)) haP
    exact_mod_cast h
  obtain ⟨hBlo, hBhi⟩ := hH.2.2.2.2 s hsT (a : ℝ) haI
  set B : ℝ := iteratedDeriv s f (a : ℝ) / (s.factorial : ℝ) with hB
  have hBlo' : (P : ℝ) ^ (-(c2 * (s : ℝ))) ≤ |B| := by rw [hB]; exact hBlo
  have hBhi' : |B| ≤ (P : ℝ) ^ (-(c3 * (s : ℝ))) := by rw [hB]; exact hBhi
  have hBabs1 : |B| ≤ 1 := by
    refine hBhi'.trans ?_
    calc (P : ℝ) ^ (-(c3 * (s : ℝ))) ≤ (P : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hP1 (by nlinarith [hc3, hs2R])
      _ = 1 := Real.rpow_zero _
  have hBne : B ≠ 0 := by
    intro h0
    have h1 : |B| = 0 := by rw [h0]; simp
    have h2 : (0 : ℝ) < (P : ℝ) ^ (-(c2 * (s : ℝ))) := Real.rpow_pos_of_pos hPr _
    rw [h1] at hBlo'
    linarith
  set q : ℕ := ⌊|B|⁻¹⌋₊ with hq
  have happrox := LeanLab.ExceptionalSet.Decomp538a.signed_reciprocal_floor_approx B hBne hBabs1
  simp only [← hq] at happrox
  obtain ⟨hq1, -, -, a', θ, hgcd, hθ, hBeq⟩ := happrox
  have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hden := LeanLab.ExceptionalSet.Decomp538a.coefficient_denominator_bounds (P : ℝ) (c2 * (s : ℝ)) (c3 * (s : ℝ)) |B| hPr
    (abs_pos.mpr hBne) hBabs1 hBlo' hBhi'
  have hqinv : (1 : ℝ) / (q : ℝ) ≤ 2 * (P : ℝ) ^ (-(c3 * (s : ℝ))) := by
    have h := hden.1
    simp only [← hq] at h
    exact h
  have hqle : (q : ℝ) ≤ (P : ℝ) ^ (c2 * (s : ℝ)) := by
    have h := hden.2
    simp only [← hq] at h
    exact h
  have hlogq0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1R
  have hlogq : Real.log (q : ℝ) ≤ c2 * (s : ℝ) * Real.log (P : ℝ) := by
    have h := Real.log_le_log hqpos hqle
    rw [Real.log_rpow hPr] at h
    exact h
  set K : ℕ := k * M ^ s with hK
  have hKR : ((K : ℕ) : ℝ) = (k : ℝ) * X := by
    rw [hK, hX]
    push_cast
    ring
  have hUeq : ((2 * K + 1 : ℕ) : ℝ) = 2 * (k : ℝ) * X + 1 := by
    have h : ((2 * K + 1 : ℕ) : ℝ) = 2 * (K : ℝ) + 1 := by push_cast; ring
    rw [h, hKR]
    ring
  have hUpos : (0 : ℝ) < ((2 * K + 1 : ℕ) : ℝ) := by positivity
  have hpoint : ∀ μ ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      ‖∑ t ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), eC (B * (t : ℝ) * (μ : ℝ))‖ ≤
        (if Int.fract ((a' / q + θ / (q : ℝ) ^ 2) * (μ : ℝ)) = 0
            then ((2 * K + 1 : ℕ) : ℝ)
          else min ((2 * K + 1 : ℕ) : ℝ)
            (1 / min (Int.fract ((a' / q + θ / (q : ℝ) ^ 2) * (μ : ℝ)))
              (1 - Int.fract ((a' / q + θ / (q : ℝ) ^ 2) * (μ : ℝ))))) := by
    intro μ _
    have hα : B * (μ : ℝ) = (a' / q + θ / (q : ℝ) ^ 2) * (μ : ℝ) := by rw [hBeq]
    have h1 : ∑ t ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), eC (B * (t : ℝ) * (μ : ℝ)) =
        ∑ t ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), eC ((B * (μ : ℝ)) * (t : ℝ)) :=
      Finset.sum_congr rfl (fun t _ => by
        rw [show B * (t : ℝ) * (μ : ℝ) = (B * (μ : ℝ)) * (t : ℝ) by ring])
    rw [h1, karW7_inner_norm K (B * (μ : ℝ)), ← hα]
    exact LeanLab.ExceptionalSet.Decomp538a.geometric_sum_bound (2 * K + 1) (B * (μ : ℝ))
  have hsum1 : ∑ μ ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        ‖∑ t ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), eC (B * (t : ℝ) * (μ : ℝ))‖ ≤
      ∑ μ ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        (if Int.fract ((a' / q + θ / (q : ℝ) ^ 2) * (μ : ℝ)) = 0
            then ((2 * K + 1 : ℕ) : ℝ)
          else min ((2 * K + 1 : ℕ) : ℝ)
            (1 / min (Int.fract ((a' / q + θ / (q : ℝ) ^ 2) * (μ : ℝ)))
              (1 - Int.fract ((a' / q + θ / (q : ℝ) ^ 2) * (μ : ℝ))))) :=
    Finset.sum_le_sum hpoint
  have hsum2 : ∑ μ ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        (if Int.fract ((a' / q + θ / (q : ℝ) ^ 2) * (μ : ℝ)) = 0
            then ((2 * K + 1 : ℕ) : ℝ)
          else min ((2 * K + 1 : ℕ) : ℝ)
            (1 / min (Int.fract ((a' / q + θ / (q : ℝ) ^ 2) * (μ : ℝ)))
              (1 - Int.fract ((a' / q + θ / (q : ℝ) ^ 2) * (μ : ℝ)))))
      ≤ 6 * (((2 * K + 1 : ℕ) : ℝ) + (q : ℝ) * Real.log (q : ℝ)) *
          ((((2 * K + 1 : ℕ) : ℝ)) / (q : ℝ) + 1) := by
    have h := LeanLab.ExceptionalSet.Decomp538a.signed_interval_reciprocal_bound ((2 * K + 1 : ℕ) : ℝ) K a' q θ 0 hUpos hq1 hgcd hθ
    simpa only [add_zero] using h
  have hsum := hsum1.trans hsum2
  have hstep3 : 6 * (((2 * K + 1 : ℕ) : ℝ) + (q : ℝ) * Real.log (q : ℝ)) *
        ((((2 * K + 1 : ℕ) : ℝ)) / (q : ℝ) + 1)
      ≤ 30 * (k : ℝ) ^ 2 * X ^ 2 *
          ((1 : ℝ) / (q : ℝ) + X⁻¹ * Real.log (q : ℝ)
            + (X ^ 2)⁻¹ * (q : ℝ) * Real.log (q : ℝ)) := by
    have h := LeanLab.ExceptionalSet.Decomp538a.karacuba_factor_thirty (k : ℝ) X q hk7 hX1 hq1
    rw [hUeq]
    exact h
  set ρ : ℝ := min (c1 / 3) (min c3 c4) with hρ
  have hρc1 : ρ ≤ c1 / 3 := by rw [hρ]; exact min_le_left _ _
  have hρc3 : ρ ≤ c3 := by
    rw [hρ]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hρc4 : ρ ≤ c4 := by
    rw [hρ]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hρe : ρ ≤ e := le_trans hρc1 he_ge
  have hpow_e : ∀ y : ℝ, ((P : ℝ) ^ y) ^ s = (P : ℝ) ^ (y * (s : ℝ)) := fun y =>
    (Real.rpow_mul_natCast hPr.le y s).symm
  have hXinv_e : X⁻¹ ≤ (2 : ℝ) ^ s * (P : ℝ) ^ (-e * (s : ℝ)) := by
    have h1 : X⁻¹ = ((1 : ℝ) / (M : ℝ)) ^ s := by
      rw [hX, ← inv_pow, one_div]
    rw [h1]
    calc ((1 : ℝ) / (M : ℝ)) ^ s ≤ (2 * (P : ℝ) ^ (-e)) ^ s :=
          pow_le_pow_left₀ (by positivity) hMinv s
      _ = (2 : ℝ) ^ s * ((P : ℝ) ^ (-e)) ^ s := mul_pow _ _ _
      _ = (2 : ℝ) ^ s * (P : ℝ) ^ (-e * (s : ℝ)) := by rw [hpow_e]
  have hlogP0 : 0 ≤ Real.log (P : ℝ) := Real.log_nonneg hP1
  have hlog1 : (1 : ℝ) ≤ Real.log (P : ℝ) := by
    have hcc : (1 : ℝ) ≤ 1 + 100 / c1 := by
      have h : (0 : ℝ) < 100 / c1 := by positivity
      linarith
    have hnn : (144 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hmul : (144 : ℝ) ≤ (1 + 100 / c1) * (n : ℝ) ^ 2 := by
      calc (144 : ℝ) ≤ (n : ℝ) ^ 2 := hnn
        _ ≤ (1 + 100 / c1) * (n : ℝ) ^ 2 := le_mul_of_one_le_left (by positivity) hcc
    linarith
  have hnlogP : (0 : ℝ) ≤ (n : ℝ) * Real.log (P : ℝ) := mul_nonneg (by positivity) hlogP0
  have h1nlogP : (1 : ℝ) ≤ (n : ℝ) * Real.log (P : ℝ) := by nlinarith
  set Pp : ℝ := (P : ℝ) ^ (-(ρ * (s : ℝ))) with hPp
  set L : ℝ := c2 * (s : ℝ) * Real.log (P : ℝ) with hL
  set R : ℝ := 2 ^ (8 * k) * 9 * (n : ℝ) * Real.log (P : ℝ) * Pp with hR
  have hPp0 : 0 ≤ Pp := by rw [hPp]; positivity
  have hL0 : 0 ≤ L := by
    rw [hL]
    exact mul_nonneg (by positivity) hlogP0
  have hp8k : (0 : ℝ) < 2 ^ (8 * k) := by positivity
  have hp8k9 : (0 : ℝ) ≤ 2 ^ (8 * k) * (9 * ((n : ℝ) * Real.log (P : ℝ))) :=
    mul_nonneg hp8k.le (mul_nonneg (by norm_num) hnlogP)
  have h4s : (4 : ℝ) ^ s ≤ 2 ^ (8 * k) := by
    have h : (4 : ℝ) ^ s = (2 : ℝ) ^ (2 * s) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h2s4s : (2 : ℝ) ^ s ≤ (4 : ℝ) ^ s :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) s
  have ht1 : (1 : ℝ) / (q : ℝ) ≤ 2 * Pp := by
    have h : -(c3 * (s : ℝ)) ≤ -(ρ * (s : ℝ)) := by
      have h' : ρ * (s : ℝ) ≤ c3 * (s : ℝ) := mul_le_mul_of_nonneg_right hρc3 (by positivity)
      linarith
    have h1 := Real.rpow_le_rpow_of_exponent_le hP1 h
    have h2 : 2 * (P : ℝ) ^ (-(c3 * (s : ℝ))) ≤ 2 * Pp := by
      rw [hPp]
      linarith
    exact hqinv.trans h2
  have ht2 : X⁻¹ * Real.log (q : ℝ) ≤ ((4 : ℝ) ^ s * L) * Pp := by
    have hlogqL : Real.log (q : ℝ) ≤ L := by rw [hL]; exact hlogq
    have h1 : X⁻¹ * Real.log (q : ℝ) ≤ ((2 : ℝ) ^ s * (P : ℝ) ^ (-e * (s : ℝ))) * L :=
      mul_le_mul hXinv_e hlogqL hlogq0 (by
        apply mul_nonneg (by positivity)
        exact Real.rpow_nonneg hPr.le _)
    have hPe : (P : ℝ) ^ (-e * (s : ℝ)) ≤ Pp := by
      rw [hPp]
      apply Real.rpow_le_rpow_of_exponent_le hP1
      have h' : ρ * (s : ℝ) ≤ e * (s : ℝ) := mul_le_mul_of_nonneg_right hρe (by positivity)
      linarith
    have h2 : ((2 : ℝ) ^ s * (P : ℝ) ^ (-e * (s : ℝ))) * L ≤ ((4 : ℝ) ^ s * L) * Pp := by
      have hmul : (2 : ℝ) ^ s * (P : ℝ) ^ (-e * (s : ℝ)) ≤ (4 : ℝ) ^ s * Pp :=
        mul_le_mul h2s4s hPe (Real.rpow_nonneg hPr.le _) (by positivity)
      calc ((2 : ℝ) ^ s * (P : ℝ) ^ (-e * (s : ℝ))) * L ≤ ((4 : ℝ) ^ s * Pp) * L :=
            mul_le_mul_of_nonneg_right hmul hL0
        _ = ((4 : ℝ) ^ s * L) * Pp := by ring
    exact h1.trans h2
  have ht3 : (X ^ 2)⁻¹ * (q : ℝ) * Real.log (q : ℝ) ≤ ((4 : ℝ) ^ s * L) * Pp := by
    have hXs : (X ^ 2)⁻¹ ≤ (4 : ℝ) ^ s * (P : ℝ) ^ (-e * (s : ℝ) * 2) := by
      have h1 : (X ^ 2)⁻¹ = (X⁻¹) ^ 2 := (inv_pow X 2).symm
      rw [h1]
      have hA2 : ((2 : ℝ) ^ s) ^ 2 = (4 : ℝ) ^ s := by
        have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        rw [h4, ← pow_mul, ← pow_mul, mul_comm]
      have hB2 : ((P : ℝ) ^ (-e * (s : ℝ))) ^ 2 = (P : ℝ) ^ (-e * (s : ℝ) * 2) := by
        rw [← Real.rpow_mul_natCast hPr.le]
        norm_num
      calc (X⁻¹) ^ 2 ≤ ((2 : ℝ) ^ s * (P : ℝ) ^ (-e * (s : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hXinv_e 2
        _ = ((2 : ℝ) ^ s) ^ 2 * ((P : ℝ) ^ (-e * (s : ℝ))) ^ 2 := mul_pow _ _ _
        _ = (4 : ℝ) ^ s * (P : ℝ) ^ (-e * (s : ℝ) * 2) := by rw [hA2, hB2]
    have hpowc : (P : ℝ) ^ (-e * (s : ℝ) * 2) * (P : ℝ) ^ (c2 * (s : ℝ)) ≤ Pp := by
      rw [hPp, ← Real.rpow_add hPr]
      apply Real.rpow_le_rpow_of_exponent_le hP1
      have heq2 : e = c1 / 2 - (1 / 2) * (1 / ((n : ℝ) ^ 2 * (n + 1))) := by
        simp only [he]
        field_simp
      have h' : c2 + c4 ≤ 2 * e := by
        rw [heq2]
        linarith [hkey]
      have h2' : (c2 + c4) * (s : ℝ) ≤ 2 * e * (s : ℝ) :=
        mul_le_mul_of_nonneg_right h' (by positivity)
      have h3' : c2 * (s : ℝ) + c4 * (s : ℝ) = (c2 + c4) * (s : ℝ) := by ring
      have h4' : ρ * (s : ℝ) ≤ c4 * (s : ℝ) :=
        mul_le_mul_of_nonneg_right hρc4 (by positivity)
      nlinarith [h2', h3', h4']
    have hql : (q : ℝ) * Real.log (q : ℝ) ≤ (P : ℝ) ^ (c2 * (s : ℝ)) * L :=
      mul_le_mul hqle (by rw [hL]; exact hlogq) hlogq0 (Real.rpow_nonneg hPr.le _)
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := le_trans zero_le_one hq1R
    calc (X ^ 2)⁻¹ * (q : ℝ) * Real.log (q : ℝ)
        = (X ^ 2)⁻¹ * ((q : ℝ) * Real.log (q : ℝ)) := by ring
      _ ≤ ((4 : ℝ) ^ s * (P : ℝ) ^ (-e * (s : ℝ) * 2)) *
            ((P : ℝ) ^ (c2 * (s : ℝ)) * L) :=
          mul_le_mul hXs hql (mul_nonneg hq0 hlogq0) (by
            apply mul_nonneg (by positivity)
            exact Real.rpow_nonneg hPr.le _)
      _ = ((4 : ℝ) ^ s * L) * ((P : ℝ) ^ (-e * (s : ℝ) * 2) * (P : ℝ) ^ (c2 * (s : ℝ))) := by
          ring
      _ ≤ ((4 : ℝ) ^ s * L) * Pp := mul_le_mul_of_nonneg_left hpowc (by positivity)
  have hmain : (1 : ℝ) / (q : ℝ) + X⁻¹ * Real.log (q : ℝ)
      + (X ^ 2)⁻¹ * (q : ℝ) * Real.log (q : ℝ) ≤ (2 + 2 * ((4 : ℝ) ^ s * L)) * Pp := by
    have hb : X⁻¹ * Real.log (q : ℝ) + (X ^ 2)⁻¹ * (q : ℝ) * Real.log (q : ℝ)
        ≤ 2 * (((4 : ℝ) ^ s * L) * Pp) := by linarith [ht2, ht3]
    nlinarith [ht1, hb]
  have hLn : L ≤ (n : ℝ) * Real.log (P : ℝ) := by
    rw [hL]
    have h1 : c2 * (s : ℝ) ≤ (n : ℝ) := by nlinarith [hc2, hsnR]
    exact mul_le_mul_of_nonneg_right h1 hlogP0
  have hkey2 : 2 + 2 * ((4 : ℝ) ^ s * L) ≤ 2 ^ (8 * k) * 9 * (n : ℝ) * Real.log (P : ℝ) := by
    have h4sL : (4 : ℝ) ^ s * L ≤ 2 ^ (8 * k) * ((n : ℝ) * Real.log (P : ℝ)) :=
      mul_le_mul h4s hLn hL0 hp8k.le
    have h2r : 2 * ((4 : ℝ) ^ s * L) ≤ 2 * (2 ^ (8 * k) * ((n : ℝ) * Real.log (P : ℝ))) :=
      mul_le_mul_of_nonneg_left h4sL (by norm_num)
    have hX1 : (1 : ℝ) ≤ 2 ^ (8 * k) * ((n : ℝ) * Real.log (P : ℝ)) :=
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ 2 ^ (8 * k) * ((n : ℝ) * Real.log (P : ℝ)) :=
            mul_le_mul (one_le_pow₀ (by norm_num)) h1nlogP (by norm_num) hp8k.le
    have hstep : 2 ^ (8 * k) * 9 * (n : ℝ) * Real.log (P : ℝ)
        = 9 * (2 ^ (8 * k) * ((n : ℝ) * Real.log (P : ℝ))) := by ring
    rw [hstep]
    linarith
  have hcoef : (2 + 2 * ((4 : ℝ) ^ s * L)) * Pp ≤ R := by
    calc (2 + 2 * ((4 : ℝ) ^ s * L)) * Pp ≤
          (2 ^ (8 * k) * 9 * (n : ℝ) * Real.log (P : ℝ)) * Pp :=
          mul_le_mul_of_nonneg_right hkey2 hPp0
      _ = R := by rw [hR]
  have hfinal : (1 : ℝ) / (q : ℝ) + X⁻¹ * Real.log (q : ℝ)
      + (X ^ 2)⁻¹ * (q : ℝ) * Real.log (q : ℝ) ≤ R := hmain.trans hcoef
  have hT0 : (0 : ℝ) ≤ (1 : ℝ) / (q : ℝ) + X⁻¹ * Real.log (q : ℝ)
      + (X ^ 2)⁻¹ * (q : ℝ) * Real.log (q : ℝ) := by
    have h1 : (0 : ℝ) ≤ (1 : ℝ) / (q : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ X⁻¹ * Real.log (q : ℝ) := by
      have h3 : (0 : ℝ) ≤ X⁻¹ := by positivity
      exact mul_nonneg h3 hlogq0
    have h3 : (0 : ℝ) ≤ (X ^ 2)⁻¹ * (q : ℝ) * Real.log (q : ℝ) := by
      have h4 : (0 : ℝ) ≤ (X ^ 2)⁻¹ := by positivity
      have h5 : (0 : ℝ) ≤ (q : ℝ) := le_trans zero_le_one hq1R
      exact mul_nonneg (mul_nonneg h4 h5) hlogq0
    linarith
  calc ∑ μ ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        ‖∑ t ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), eC (B * (t : ℝ) * (μ : ℝ))‖
      ≤ 30 * (k : ℝ) ^ 2 * X ^ 2 *
          ((1 : ℝ) / (q : ℝ) + X⁻¹ * Real.log (q : ℝ)
            + (X ^ 2)⁻¹ * (q : ℝ) * Real.log (q : ℝ)) := hsum.trans hstep3
    _ ≤ 30 * (k : ℝ) ^ 2 * ((M : ℝ) + 1) ^ (2 * s) *
          ((1 : ℝ) / (q : ℝ) + X⁻¹ * Real.log (q : ℝ)
            + (X ^ 2)⁻¹ * (q : ℝ) * Real.log (q : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ hT0
        exact mul_le_mul_of_nonneg_left hX2le (by positivity)
    _ ≤ 30 * (k : ℝ) ^ 2 * ((M : ℝ) + 1) ^ (2 * s) * R :=
        mul_le_mul_of_nonneg_left hfinal (by positivity)
    _ = 2 ^ (8 * k) * (30 * (k : ℝ) ^ 2) * (9 * (n : ℝ)) * Real.log (P : ℝ) *
          ((M : ℝ) + 1) ^ (2 * s) *
          (P : ℝ) ^ (-(min (c1 / 3) (min c3 c4) * (s : ℝ))) := by
        rw [← hρ, hR, hPp]
        ring


/-- `Σ_{s=1}^n 2s = n(n+1)`. -/
theorem karW_sum_two_s (n : ℕ) : ∑ s ∈ Finset.Icc 1 n, 2 * s = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    ring

/-- The exact statement of `leaf_karW_display7`, from the pieces. -/
theorem leaf_karW_display7_of_leaves (h3 : KarLemma3) :
    ∀ c0 c1 c2 c3 c4 : ℝ, 0 < c0 → 0 < c1 → 0 < c2 → 0 < c3 → 0 < c4 →
      c0 < 1 → c1 < 1 → c2 + c4 < c1 →
      ∃ cc0 : ℝ, 0 < cc0 ∧
        ∀ (N P n : ℕ) (f : ℝ → ℝ) (T : Finset ℕ) (a k : ℕ), 0 < P → 2 ≤ n →
          karN0 c1 c2 c4 ≤ n → Real.exp (cc0 * (n : ℝ) ^ 2) ≤ P →
          KarHyp c0 c1 c2 c3 N P n f T → N ≤ a → a + karP2 c1 n P ^ 2 ≤ N + P →
          n * (n + 1) ≤ 4 * k →
          ∏ s ∈ Finset.Icc 1 n,
              ∑ μ ∈ Finset.Icc (-((k * karP2 c1 n P ^ s : ℕ) : ℤ)) ((k * karP2 c1 n P ^ s : ℕ) : ℤ),
                ‖∑ t ∈ Finset.Icc (-((k * karP2 c1 n P ^ s : ℕ) : ℤ)) ((k * karP2 c1 n P ^ s : ℕ) : ℤ),
                  eC (iteratedDeriv s f (a : ℝ) / (s.factorial : ℝ) * (t : ℝ) * (μ : ℝ))‖
            ≤ 2 ^ (8 * k ^ 2) * (30 * (k : ℝ) ^ 2) ^ n * (9 * (n : ℝ)) ^ n *
              (Real.log (P : ℝ)) ^ n * ((karP2 c1 n P : ℝ) + 1) ^ (n * (n + 1)) *
              (P : ℝ) ^ (-(min (c1 / 3) (min c3 c4) * (∑ s ∈ T, (s : ℝ)))) := by
  intro c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 hc01 hc11 hc241
  obtain ⟨cc1, hcc1, H⟩ :=
    leaf_karW_display7_factor h3 c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 hc01 hc11 hc241
  refine ⟨max cc1 1, by positivity, ?_⟩
  intro N P n f T a k hP hn hn0 hbig hH ha haP hnk
  have hbig1 : Real.exp (cc1 * (n : ℝ) ^ 2) ≤ P :=
    le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
      hbig
  have hlogP : (n : ℝ) ^ 2 ≤ Real.log P := by
    have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
    rw [Real.le_log_iff_exp_le hP0]
    refine le_trans (Real.exp_le_exp.2 ?_) hbig
    have : (1 : ℝ) ≤ max cc1 1 := le_max_right _ _
    nlinarith [sq_nonneg (n : ℝ)]
  have hT : T ⊆ Finset.Icc 2 n := hH.2.2.1
  set M : ℕ := karP2 c1 n P with hM
  set ρ : ℝ := min (c1 / 3) (min c3 c4) with hρ
  set A : ℝ := 2 ^ (8 * k) * (30 * (k : ℝ) ^ 2) * (9 * (n : ℝ)) * Real.log (P : ℝ) with hA
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk1 : 1 ≤ k := by nlinarith
  have hA1 : 9 * (k : ℝ) ^ 2 ≤ A := by
    have h2 : (1 : ℝ) ≤ 2 ^ (8 * k) := one_le_pow₀ (by norm_num)
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hL : 1 ≤ 9 * (n : ℝ) * Real.log P := by nlinarith
    have : 30 * (k : ℝ) ^ 2 ≤ A := by
      rw [hA]
      have h0 : 0 ≤ 30 * (k : ℝ) ^ 2 := by positivity
      calc 30 * (k : ℝ) ^ 2 = 1 * (30 * (k : ℝ) ^ 2) * 1 := by ring
        _ ≤ 2 ^ (8 * k) * (30 * (k : ℝ) ^ 2) * (9 * (n : ℝ) * Real.log P) := by gcongr
        _ = _ := by ring
    nlinarith [sq_nonneg (k : ℝ)]
  set g : ℕ → ℝ := fun s => A * ((M : ℝ) + 1) ^ (2 * s) *
    (if s ∈ T then (P : ℝ) ^ (-(ρ * (s : ℝ))) else 1) with hg
  have hfac : ∀ s ∈ Finset.Icc 1 n,
      0 ≤ ∑ μ ∈ Finset.Icc (-((k * M ^ s : ℕ) : ℤ)) ((k * M ^ s : ℕ) : ℤ),
                ‖∑ t ∈ Finset.Icc (-((k * M ^ s : ℕ) : ℤ)) ((k * M ^ s : ℕ) : ℤ),
                  eC (iteratedDeriv s f (a : ℝ) / (s.factorial : ℝ) * (t : ℝ) * (μ : ℝ))‖ :=
    fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hle : ∀ s ∈ Finset.Icc 1 n,
      ∑ μ ∈ Finset.Icc (-((k * M ^ s : ℕ) : ℤ)) ((k * M ^ s : ℕ) : ℤ),
                ‖∑ t ∈ Finset.Icc (-((k * M ^ s : ℕ) : ℤ)) ((k * M ^ s : ℕ) : ℤ),
                  eC (iteratedDeriv s f (a : ℝ) / (s.factorial : ℝ) * (t : ℝ) * (μ : ℝ))‖
        ≤ g s := by
    intro s hs
    by_cases hsT : s ∈ T
    · have := H N P n f T a k hP hn hn0 hbig1 hH ha haP hnk s hsT
      simp only [hg, if_pos hsT]
      rw [hA]; simpa [hM, hρ, mul_assoc] using this
    · simp only [hg, if_neg hsT, mul_one]
      refine (karW_frak_trivial _ _).trans ?_
      have hb : ((2 * (k * M ^ s) + 1 : ℕ) : ℝ) ≤ 3 * (k : ℝ) * ((M : ℝ) + 1) ^ s := by
        push_cast
        have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        have hMs : (M : ℝ) ^ s ≤ ((M : ℝ) + 1) ^ s := pow_le_pow_left₀ (by positivity) (by linarith) s
        have hMs1 : (1 : ℝ) ≤ ((M : ℝ) + 1) ^ s := one_le_pow₀ (by linarith [M.cast_nonneg (α := ℝ)])
        nlinarith
      calc ((2 * (k * M ^ s) + 1 : ℕ) : ℝ) ^ 2 ≤ (3 * (k : ℝ) * ((M : ℝ) + 1) ^ s) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hb 2
        _ = 9 * (k : ℝ) ^ 2 * ((M : ℝ) + 1) ^ (2 * s) := by ring
        _ ≤ A * ((M : ℝ) + 1) ^ (2 * s) := by gcongr
  have hprod := Finset.prod_le_prod₀ hfac hle
  refine hprod.trans ?_
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hTI : Finset.Icc 1 n ∩ T = T := by
    apply Finset.inter_eq_right.2
    intro x hx
    have := hT hx
    simp only [Finset.mem_Icc] at this ⊢
    omega
  have hite : ∏ s ∈ Finset.Icc 1 n, (if s ∈ T then (P : ℝ) ^ (-(ρ * (s : ℝ))) else 1)
      = (P : ℝ) ^ (-(ρ * (∑ s ∈ T, (s : ℝ)))) := by
    rw [Finset.prod_ite_mem, hTI, ← Real.rpow_sum_of_pos hP0, Finset.mul_sum,
      Finset.sum_neg_distrib]
  have hpowsum : ∏ s ∈ Finset.Icc 1 n, ((M : ℝ) + 1) ^ (2 * s) = ((M : ℝ) + 1) ^ (n * (n + 1)) := by
    rw [Finset.prod_pow_eq_pow_sum, karW_sum_two_s]
  have hprodg : ∏ s ∈ Finset.Icc 1 n, g s
      = A ^ n * ((M : ℝ) + 1) ^ (n * (n + 1)) * (P : ℝ) ^ (-(ρ * (∑ s ∈ T, (s : ℝ)))) := by
    simp only [hg]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hite, hpowsum, Finset.prod_const,
      Nat.card_Icc, Nat.add_sub_cancel]
  rw [hprodg]
  have hnk' : n ≤ k := by nlinarith
  have h2 : ((2 : ℝ) ^ (8 * k)) ^ n ≤ 2 ^ (8 * k ^ 2) := by
    rw [← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    nlinarith
  have hAn : A ^ n = ((2 : ℝ) ^ (8 * k)) ^ n * ((30 * (k : ℝ) ^ 2) ^ n * (9 * (n : ℝ)) ^ n *
      (Real.log (P : ℝ)) ^ n) := by
    rw [hA]; simp only [mul_pow]; ring
  have hlog0 : 0 ≤ Real.log (P : ℝ) := le_trans (by positivity) hlogP
  have hR0 : 0 ≤ (30 * (k : ℝ) ^ 2) ^ n * (9 * (n : ℝ)) ^ n * (Real.log (P : ℝ)) ^ n := by
    positivity
  have hQ0 : 0 ≤ ((M : ℝ) + 1) ^ (n * (n + 1)) * (P : ℝ) ^ (-(ρ * (∑ s ∈ T, (s : ℝ)))) := by
    have := Real.rpow_nonneg hP0.le (-(ρ * (∑ s ∈ T, (s : ℝ))))
    positivity
  calc A ^ n * ((M : ℝ) + 1) ^ (n * (n + 1)) * (P : ℝ) ^ (-(ρ * (∑ s ∈ T, (s : ℝ))))
      = ((2 : ℝ) ^ (8 * k)) ^ n * ((30 * (k : ℝ) ^ 2) ^ n * (9 * (n : ℝ)) ^ n *
          (Real.log (P : ℝ)) ^ n) *
          (((M : ℝ) + 1) ^ (n * (n + 1)) * (P : ℝ) ^ (-(ρ * (∑ s ∈ T, (s : ℝ))))) := by
        rw [hAn]; ring
    _ ≤ 2 ^ (8 * k ^ 2) * ((30 * (k : ℝ) ^ 2) ^ n * (9 * (n : ℝ)) ^ n *
          (Real.log (P : ℝ)) ^ n) *
          (((M : ℝ) + 1) ^ (n * (n + 1)) * (P : ℝ) ^ (-(ρ * (∑ s ∈ T, (s : ℝ))))) := by
        gcongr
    _ = _ := by ring

/-- LEAF: display (5) of Karacuba p. 246 and the factorization that leads to display (6), class HARD.
For any real coefficients `B_j` and integers `k ≥ 1`, `M ≥ 0`:
`|W_1|^{4k²} ≤ (M+1)^{8k²-4k} J_k(0)² ∏_{s=1}^n Σ_{|μ|≤kM^s} |Σ_{|λ|≤kM^s} e(B_s λ μ)|`, where
`W_1 = Σ_{y,z≤M} e(c + Σ_j B_j (yz)^j)` and `J_k(0) = ∫_{[0,1]^n} |Σ_{y≤M} e(α_1 y + ... + α_n y^n)|^{2k}`.
Steps: Lemma 4 a with power `2k` over `y`; `|Σ_z e(Σ_j β_j z^j)|^{2k} = Σ_λ J_k(λ) e(β·λ)`; Lemma 4 b
with weights `J_k(λ)`, `Σ_λ J_k(λ) = (M+1)^{2k}`; `J_k(λ) ≤ J_k(0)`, `|λ_s| ≤ kM^s`. -/
theorem leaf_karW_display5 (n k M : ℕ) (hk : 1 ≤ k) (c : ℝ) (B : ℕ → ℝ) :
    ‖∑ y ∈ Finset.range (M + 1), ∑ z ∈ Finset.range (M + 1),
        eC (c + ∑ j ∈ Finset.Icc 1 n, B j * (((y * z : ℕ) : ℝ) ^ j))‖ ^ (4 * k ^ 2)
      ≤ ((M : ℝ) + 1) ^ (8 * k ^ 2 - 4 * k) *
        (∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1),
          ‖∑ y ∈ Finset.range (M + 1), eC (∑ j : Fin n, α j * (y : ℝ) ^ ((j : ℕ) + 1))‖ ^ (2 * k)) ^ 2 *
        ∏ s ∈ Finset.Icc 1 n, ∑ μ ∈ Finset.Icc (-((k * M ^ s : ℕ) : ℤ)) ((k * M ^ s : ℕ) : ℤ),
          ‖∑ t ∈ Finset.Icc (-((k * M ^ s : ℕ) : ℤ)) ((k * M ^ s : ℕ) : ℤ),
            eC (B s * (t : ℝ) * (μ : ℝ))‖ := by
  exact leaf_karW_display5_of_leaves n k M hk c B

/-- The integrand `‖Σ_{y∈F} e(α_1 y + ... + α_n y^n)‖^{2k}` of Karacuba's `J_k(0)` is continuous in `α`. -/
theorem karW_cont_norm_sum_eC_pow (n : ℕ) (k : ℕ) (F : Finset ℕ) :
    Continuous (fun α : Fin n → ℝ =>
      ‖∑ y ∈ F, eC (∑ j : Fin n, α j * (y : ℝ) ^ ((j : ℕ) + 1))‖ ^ (2 * k)) := by
  unfold eC
  fun_prop

/-- The unit cube `[0,1]^n` has volume `1`. -/
theorem karW_cube_volume (n : ℕ) :
    MeasureTheory.volume (Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1)) = 1 := by
  rw [MeasureTheory.volume_pi_pi]
  simp [Real.volume_Icc]

/-- Lemma 1 for `J_k(0)`, Karacuba p. 247 line 3 from below. PROVED, CONDITIONAL ON `KarLemma1`;
it was a LEAF of class MEDIUM, closed in burst-20261122. With
`k = nl + [n(n+1)/4 + 1]`, `n ≥ 12`, `l ≥ 1`:
`J_k(0) ≤ 4^k D_l (M+1)^{2k - n(n+1)/2 + n(n+1)/2 (1-1/n)^l}`, `D_l = (20n)^{n(n+1)l/2}`.
The sum runs over `0 ≤ y ≤ M`; `|1 + S|^{2k} ≤ 2^{2k-1}(1 + |S|^{2k})` reduces it to `KarLemma1` with
`P = M` when `M ≥ 1`, and `M = 0` is direct. -/
theorem leaf_karW_lemma1_J (h1 : KarLemma1) (n l k M : ℕ) (hn : 12 ≤ n) (hl : 1 ≤ l)
    (hk : k = n * l + ⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊) :
    ∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1),
        ‖∑ y ∈ Finset.range (M + 1), eC (∑ j : Fin n, α j * (y : ℝ) ^ ((j : ℕ) + 1))‖ ^ (2 * k)
      ≤ 4 ^ k * (20 * n : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 * l) *
        ((M : ℝ) + 1) ^ ((2 * k : ℝ) - ((n * (n + 1) : ℕ) : ℝ) / 2
          + ((n * (n + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (n : ℝ)) ^ l) := by
  set Q := Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1) with hQ
  set nn : ℝ := ((n * (n + 1) : ℕ) : ℝ) with hnn
  set e : ℝ := (2 * k : ℝ) - nn / 2 + nn / 2 * (1 - 1 / (n : ℝ)) ^ l with he
  set D : ℝ := (20 * n : ℝ) ^ (nn / 2 * l) with hD
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  -- e ≥ 0
  have hq0 : 0 ≤ (1 - 1 / (n : ℝ)) ^ l := by
    apply pow_nonneg
    have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn0]; exact_mod_cast (by omega : 1 ≤ n)
    linarith
  have hfl : nn ≤ 4 * (k : ℝ) := by
    have h := Nat.lt_floor_add_one (nn / 4 + 1)
    have hk' : (k : ℝ) = (n * l : ℕ) + (⌊nn / 4 + 1⌋₊ : ℝ) := by rw [hk]; push_cast; ring
    have : (0 : ℝ) ≤ (n * l : ℕ) := by positivity
    rw [hk']; linarith
  have he0 : 0 ≤ e := by rw [he]; nlinarith
  have hD1 : 1 ≤ D := by
    rw [hD]; apply Real.one_le_rpow
    · have : (12 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    · positivity
  have hm1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by have := M.cast_nonneg (α := ℝ); linarith
  have hme1 : 1 ≤ ((M : ℝ) + 1) ^ e := Real.one_le_rpow hm1 he0
  have hQm : MeasurableSet Q := MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have hQv : MeasureTheory.volume Q = 1 := karW_cube_volume n
  have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict Q) := by
    constructor; rw [MeasureTheory.Measure.restrict_apply_univ, hQv]; exact ENNReal.one_lt_top
  -- S part
  set S : (Fin n → ℝ) → ℝ := fun α =>
    ‖∑ y ∈ Finset.Icc 1 M, eC (∑ j : Fin n, α j * (y : ℝ) ^ ((j : ℕ) + 1))‖ ^ (2 * k) with hS
  have hSint : MeasureTheory.IntegrableOn S Q := by
    have hc := karW_cont_norm_sum_eC_pow n k (Finset.Icc 1 M)
    exact hc.continuousOn.integrableOn_compact (isCompact_univ_pi (fun _ => isCompact_Icc))
  have hSbound : ∫ α in Q, S α ≤ D * ((M : ℝ) + 1) ^ e := by
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM
      have hk1 : 1 ≤ k := by rw [hk]; nlinarith
      have : S = fun _ => 0 := by
        funext α; rw [hS]; simp; omega
      rw [this]; simp; positivity
    · have := h1 n hn l hl k (le_of_eq hk.symm) M hM
      refine this.le.trans ?_
      rw [← hnn, ← he, ← hD]
      gcongr
      linarith
  have hk1 : 1 ≤ k := by
    have hnn0 : 0 ≤ nn := by positivity
    have : 1 ≤ ⌊nn / 4 + 1⌋₊ := Nat.le_floor (by push_cast; linarith)
    rw [hk]; omega
  have hsplit : ∀ α : Fin n → ℝ,
      ∑ y ∈ Finset.range (M + 1), eC (∑ j : Fin n, α j * (y : ℝ) ^ ((j : ℕ) + 1))
        = 1 + ∑ y ∈ Finset.Icc 1 M, eC (∑ j : Fin n, α j * (y : ℝ) ^ ((j : ℕ) + 1)) := by
    intro α
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    congr 1
    · simp [eC]
  have hpt : ∀ α ∈ Q,
      ‖∑ y ∈ Finset.range (M + 1), eC (∑ j : Fin n, α j * (y : ℝ) ^ ((j : ℕ) + 1))‖ ^ (2 * k)
        ≤ 2 ^ (2 * k - 1) * (1 + S α) := by
    intro α _
    rw [hsplit α, hS]
    calc ‖1 + ∑ y ∈ Finset.Icc 1 M, eC (∑ j : Fin n, α j * (y : ℝ) ^ ((j : ℕ) + 1))‖ ^ (2 * k)
        ≤ (1 + ‖∑ y ∈ Finset.Icc 1 M, eC (∑ j : Fin n, α j * (y : ℝ) ^ ((j : ℕ) + 1))‖) ^ (2 * k) := by
          gcongr
          exact (norm_add_le _ _).trans (by simp)
      _ ≤ 2 ^ (2 * k - 1) * (1 ^ (2 * k) +
            ‖∑ y ∈ Finset.Icc 1 M, eC (∑ j : Fin n, α j * (y : ℝ) ^ ((j : ℕ) + 1))‖ ^ (2 * k)) :=
          add_pow_le zero_le_one (norm_nonneg _) _
      _ = _ := by rw [one_pow]
  have hIint : MeasureTheory.IntegrableOn (fun α : Fin n → ℝ =>
      ‖∑ y ∈ Finset.range (M + 1), eC (∑ j : Fin n, α j * (y : ℝ) ^ ((j : ℕ) + 1))‖ ^ (2 * k)) Q :=
    (karW_cont_norm_sum_eC_pow n k (Finset.range (M + 1))).continuousOn.integrableOn_compact
      (isCompact_univ_pi (fun _ => isCompact_Icc))
  have hRint : MeasureTheory.IntegrableOn (fun α => (2 : ℝ) ^ (2 * k - 1) * (1 + S α)) Q :=
    ((MeasureTheory.integrableOn_const (by rw [hQv]; exact ENNReal.one_ne_top)).add hSint).const_mul _
  calc (∫ α in Q, ‖∑ y ∈ Finset.range (M + 1),
          eC (∑ j : Fin n, α j * (y : ℝ) ^ ((j : ℕ) + 1))‖ ^ (2 * k))
      ≤ ∫ α in Q, (2 : ℝ) ^ (2 * k - 1) * (1 + S α) :=
        MeasureTheory.setIntegral_mono_on hIint hRint hQm hpt
    _ = (2 : ℝ) ^ (2 * k - 1) * (1 + ∫ α in Q, S α) := by
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add
          (MeasureTheory.integrable_const _) hSint]
        simp [MeasureTheory.Measure.real, hQv]
    _ ≤ (2 : ℝ) ^ (2 * k - 1) * (D * ((M : ℝ) + 1) ^ e + D * ((M : ℝ) + 1) ^ e) := by
        gcongr
        nlinarith
    _ = 4 ^ k * D * ((M : ℝ) + 1) ^ e := by
        have : (4 : ℝ) ^ k = 2 ^ (2 * k - 1) * 2 := by
          rw [← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega, pow_mul]; norm_num
        rw [this]; ring

/-- LEAF: displays (6) and (7) of Karacuba p. 246-247 and the estimate of the product (7), class HARD.
With `M = P2`, `B_s = f^{(s)}(a)/s!`, `ρ = min(c1/3, c3, c4)` and `k ≥ n(n+1)/4`:
`∏_{s=1}^n 𝔖_s ≤ 2^{8k²} (30k²)^n (9n)^n (log P)^n (P2+1)^{n(n+1)} P^{-ρ(s_1+...+s_r)}`, where
`𝔖_s = Σ_{|μ|≤kP2^s} |Σ_{|λ|≤kP2^s} e(B_s λ μ)|`. Steps: the geometric sum bound
`≤ min(2kP2^s+1, 1/(2⟨B_s μ⟩))`; for `s ∈ T` the approximation `B_s = 1/Q_s + θ_s/Q_s²` with
`P^{c2 s} - 1 ≤ Q_s ≤ P^{c2 s}` from `KarHyp` and Lemma 3; the bounds `Q_s^{-1} ≤ 2P^{-c3 s}`,
`P2^{-1} ≤ 2P^{-c1/3}`, `P2^{-2s}Q_s ≤ 2^{2s}P^{-c4 s}` from `n ≥ karN0`; for `s ∉ T` the trivial
bound `(2kP2^s+1)²`. The factor `2^{8k²}` covers the powers of `2` the paper drops. -/
theorem leaf_karW_display7 (h3 : KarLemma3) :
    ∀ c0 c1 c2 c3 c4 : ℝ, 0 < c0 → 0 < c1 → 0 < c2 → 0 < c3 → 0 < c4 →
      c0 < 1 → c1 < 1 → c2 + c4 < c1 →
      ∃ cc0 : ℝ, 0 < cc0 ∧
        ∀ (N P n : ℕ) (f : ℝ → ℝ) (T : Finset ℕ) (a k : ℕ), 0 < P → 2 ≤ n →
          karN0 c1 c2 c4 ≤ n → Real.exp (cc0 * (n : ℝ) ^ 2) ≤ P →
          KarHyp c0 c1 c2 c3 N P n f T → N ≤ a → a + karP2 c1 n P ^ 2 ≤ N + P →
          n * (n + 1) ≤ 4 * k →
          ∏ s ∈ Finset.Icc 1 n,
              ∑ μ ∈ Finset.Icc (-((k * karP2 c1 n P ^ s : ℕ) : ℤ)) ((k * karP2 c1 n P ^ s : ℕ) : ℤ),
                ‖∑ t ∈ Finset.Icc (-((k * karP2 c1 n P ^ s : ℕ) : ℤ)) ((k * karP2 c1 n P ^ s : ℕ) : ℤ),
                  eC (iteratedDeriv s f (a : ℝ) / (s.factorial : ℝ) * (t : ℝ) * (μ : ℝ))‖
            ≤ 2 ^ (8 * k ^ 2) * (30 * (k : ℝ) ^ 2) ^ n * (9 * (n : ℝ)) ^ n *
              (Real.log (P : ℝ)) ^ n * ((karP2 c1 n P : ℝ) + 1) ^ (n * (n + 1)) *
              (P : ℝ) ^ (-(min (c1 / 3) (min c3 c4) * (∑ s ∈ T, (s : ℝ)))) := by
  exact leaf_karW_display7_of_leaves h3

/-- `P2 ≤ P^{1/2}`: the exponent of `karP2` is below `1/2` because `c1 < 1`. -/
theorem karW_P2_le_sqrt {c1 : ℝ} (hc1 : c1 < 1) (n P : ℕ) (hP : 1 ≤ (P : ℝ)) :
    (karP2 c1 n P : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 2) := by
  unfold karP2
  refine le_trans (Nat.floor_le (by positivity)) ?_
  apply Real.rpow_le_rpow_of_exponent_le hP
  have : 0 ≤ 1 / (2 * ((n : ℝ) ^ 2 * (n + 1))) := by positivity
  linarith

/-- The bookkeeping of Karacuba p. 247 from the bounds (5), Lemma 1 and (7) to display (8), pure real
arithmetic: collect the powers of `M+1`, use `n(n+1)(1-1/n)^l ≤ x` and
`M + 1 ≤ 2P^{1/2}`, and take the `4k²`-th root; the constant `16` absorbs `2^{8k²+8k}`. -/
theorem karW_display8_combine (n l k M : ℕ) (P x Wn J S : ℝ) (hk : 1 ≤ k)
    (hnk : n * (n + 1) ≤ 4 * k) (hn : 1 ≤ n) (hP : 1 < P) (hM : (M : ℝ) ≤ P ^ ((1 : ℝ) / 2))
    (hW0 : 0 ≤ Wn) (hJ0 : 0 ≤ J) (hS0 : 0 ≤ S)
    (hA : Wn ^ (4 * k ^ 2) ≤ ((M : ℝ) + 1) ^ (8 * k ^ 2 - 4 * k) * J ^ 2 * S)
    (hB : J ≤ 4 ^ k * (20 * n : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 * l) *
        ((M : ℝ) + 1) ^ ((2 * k : ℝ) - ((n * (n + 1) : ℕ) : ℝ) / 2
          + ((n * (n + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (n : ℝ)) ^ l))
    (hC : S ≤ 2 ^ (8 * k ^ 2) * (30 * (k : ℝ) ^ 2) ^ n * (9 * (n : ℝ)) ^ n *
        (Real.log P) ^ n * ((M : ℝ) + 1) ^ (n * (n + 1)) * P ^ (-x))
    (hx : ((n * (n + 1) : ℕ) : ℝ) * (1 - 1 / (n : ℝ)) ^ l ≤ x) :
    Wn ≤ 16 *
      ((30 * (k : ℝ) ^ 2) ^ n * (9 * (n : ℝ)) ^ n * (20 * (n : ℝ)) ^ (n * (n + 1) * l) *
        (Real.log P) ^ n) ^ (1 / (4 * (k : ℝ) ^ 2)) *
      ((M : ℝ) + 1) ^ 2 * P ^ (-(x / (8 * (k : ℝ) ^ 2))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hP0 : 0 < P := by linarith
  have hlog : 0 ≤ Real.log P := (Real.log_pos hP).le
  set m : ℝ := (M : ℝ) + 1 with hm
  have hm1 : 1 ≤ m := by rw [hm]; have := M.cast_nonneg (α := ℝ); linarith
  have hm0 : 0 < m := by linarith
  have hsq1 : 1 ≤ P ^ ((1 : ℝ) / 2) := Real.one_le_rpow hP.le (by norm_num)
  have hm2 : m ≤ 2 * P ^ ((1 : ℝ) / 2) := by rw [hm]; linarith
  set nn : ℝ := ((n * (n + 1) : ℕ) : ℝ) with hnn
  have hnn4 : nn ≤ 4 * k := by rw [hnn]; exact_mod_cast hnk
  have hnn0 : 0 ≤ nn := by positivity
  have hq0 : 0 ≤ 1 - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn0]; exact_mod_cast hn
    linarith
  have hq1 : 1 - 1 / (n : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (n : ℝ) := by positivity
    linarith
  set q : ℝ := (1 - 1 / (n : ℝ)) ^ l with hq
  have hqa : 0 ≤ q := pow_nonneg hq0 l
  have hqb : q ≤ 1 := pow_le_one₀ hq0 hq1
  set D : ℝ := (20 * n : ℝ) ^ (nn / 2 * l) with hD
  have hD0 : 0 ≤ D := Real.rpow_nonneg (by positivity) _
  have hD2 : D ^ 2 = (20 * (n : ℝ)) ^ (n * (n + 1) * l) := by
    rw [hD, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
    congr 1; rw [hnn]; push_cast; ring
  set e : ℝ := (2 * k : ℝ) - nn / 2 + nn / 2 * q with he
  have hJ2 : J ^ 2 ≤ 16 ^ k * D ^ 2 * m ^ (2 * e) := by
    calc J ^ 2 ≤ (4 ^ k * D * m ^ e) ^ 2 := pow_le_pow_left₀ hJ0 hB 2
      _ = 16 ^ k * D ^ 2 * m ^ (2 * e) := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast (m ^ e), ← Real.rpow_mul hm0.le]
        have h16 : ((4 : ℝ) ^ k) ^ 2 = 16 ^ k := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [h16]; congr 2; push_cast; ring
  set G : ℝ := (30 * (k : ℝ) ^ 2) ^ n * (9 * (n : ℝ)) ^ n with hG
  have hG0 : 0 ≤ G := by positivity
  have hL0 : 0 ≤ (Real.log P) ^ n := pow_nonneg hlog n
  have hmain : Wn ^ (4 * k ^ 2) ≤ m ^ (8 * k ^ 2 - 4 * k) * (16 ^ k * D ^ 2 * m ^ (2 * e)) *
      (2 ^ (8 * k ^ 2) * G * (Real.log P) ^ n * m ^ (n * (n + 1)) * P ^ (-x)) := by
    refine hA.trans ?_
    have hC' : S ≤ 2 ^ (8 * k ^ 2) * G * (Real.log P) ^ n * m ^ (n * (n + 1)) * P ^ (-x) := by
      rw [hG]; simpa only [mul_assoc] using hC
    exact mul_le_mul (mul_le_mul_of_nonneg_left hJ2 (by positivity)) hC' hS0 (by positivity)
  have hmexp : m ^ (8 * k ^ 2 - 4 * k) * m ^ (2 * e) * m ^ (n * (n + 1))
      = m ^ (8 * k ^ 2) * m ^ (nn * q) := by
    rw [← Real.rpow_natCast m (8 * k ^ 2 - 4 * k), ← Real.rpow_natCast m (n * (n + 1)),
      ← Real.rpow_natCast m (8 * k ^ 2), ← Real.rpow_add hm0, ← Real.rpow_add hm0,
      ← Real.rpow_add hm0]
    congr 1
    rw [Nat.cast_sub (by nlinarith), he, hnn]; push_cast; ring
  have hmX : m ^ (nn * q) * P ^ (-x) ≤ 2 ^ (4 * k) * P ^ (-(x / 2)) := by
    have hX0 : 0 ≤ nn * q := mul_nonneg hnn0 hqa
    have hXn : nn * q ≤ 4 * k := le_trans (mul_le_of_le_one_right hnn0 hqb) hnn4
    have hXx : nn * q ≤ x := by rw [hnn, hq]; exact hx
    have h1 : m ^ (nn * q) ≤ 2 ^ (nn * q) * P ^ (nn * q / 2) := by
      calc m ^ (nn * q) ≤ (2 * P ^ ((1 : ℝ) / 2)) ^ (nn * q) :=
            Real.rpow_le_rpow hm0.le hm2 hX0
        _ = 2 ^ (nn * q) * P ^ (nn * q / 2) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hP0.le]
            congr 2; ring
    have h2 : (2 : ℝ) ^ (nn * q) ≤ 2 ^ (4 * k) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast; linarith
    have h3 : P ^ (nn * q / 2) ≤ P ^ (x / 2) :=
      Real.rpow_le_rpow_of_exponent_le hP.le (by linarith)
    have h4 : P ^ (x / 2) * P ^ (-x) = P ^ (-(x / 2)) := by
      rw [← Real.rpow_add hP0]; congr 1; ring
    calc m ^ (nn * q) * P ^ (-x) ≤ (2 ^ (nn * q) * P ^ (nn * q / 2)) * P ^ (-x) := by
          gcongr
      _ ≤ (2 ^ (4 * k) * P ^ (x / 2)) * P ^ (-x) := by gcongr
      _ = 2 ^ (4 * k) * P ^ (-(x / 2)) := by rw [mul_assoc, h4]
  set Bp : ℝ := (30 * (k : ℝ) ^ 2) ^ n * (9 * (n : ℝ)) ^ n * (20 * (n : ℝ)) ^ (n * (n + 1) * l) *
      (Real.log P) ^ n with hBp
  have hBp0 : 0 ≤ Bp := by
    rw [hBp]; exact mul_nonneg (by positivity) hL0
  have hconst : (16 : ℝ) ^ k * 2 ^ (8 * k ^ 2) * 2 ^ (4 * k) ≤ 16 ^ (4 * k ^ 2) := by
    have e1 : (16 : ℝ) ^ k * 2 ^ (8 * k ^ 2) * 2 ^ (4 * k) = 2 ^ (8 * k + 8 * k ^ 2) := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul, ← pow_add, ← pow_add]; ring_nf
    have e2 : (16 : ℝ) ^ (4 * k ^ 2) = 2 ^ (16 * k ^ 2) := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul]; ring_nf
    rw [e1, e2]
    apply pow_le_pow_right₀ (by norm_num)
    nlinarith
  have hstep : Wn ^ (4 * k ^ 2) ≤ 16 ^ (4 * k ^ 2) * Bp * m ^ (8 * k ^ 2) * P ^ (-(x / 2)) := by
    refine hmain.trans ?_
    have hre : m ^ (8 * k ^ 2 - 4 * k) * (16 ^ k * D ^ 2 * m ^ (2 * e)) *
        (2 ^ (8 * k ^ 2) * G * (Real.log P) ^ n * m ^ (n * (n + 1)) * P ^ (-x))
        = (16 ^ k * 2 ^ (8 * k ^ 2)) * (G * D ^ 2 * (Real.log P) ^ n) *
          (m ^ (8 * k ^ 2 - 4 * k) * m ^ (2 * e) * m ^ (n * (n + 1))) * P ^ (-x) := by ring
    have hBp' : G * D ^ 2 * (Real.log P) ^ n = Bp := by rw [hD2, hG, hBp]
    rw [hre, hmexp, hBp']
    have hm8 : 0 ≤ m ^ (8 * k ^ 2) := by positivity
    calc 16 ^ k * 2 ^ (8 * k ^ 2) * Bp * (m ^ (8 * k ^ 2) * m ^ (nn * q)) * P ^ (-x)
        = 16 ^ k * 2 ^ (8 * k ^ 2) * Bp * m ^ (8 * k ^ 2) * (m ^ (nn * q) * P ^ (-x)) := by ring
      _ ≤ 16 ^ k * 2 ^ (8 * k ^ 2) * Bp * m ^ (8 * k ^ 2) * (2 ^ (4 * k) * P ^ (-(x / 2))) := by
          gcongr
      _ = (16 ^ k * 2 ^ (8 * k ^ 2) * 2 ^ (4 * k)) * Bp * m ^ (8 * k ^ 2) * P ^ (-(x / 2)) := by
          ring
      _ ≤ 16 ^ (4 * k ^ 2) * Bp * m ^ (8 * k ^ 2) * P ^ (-(x / 2)) := by gcongr
  have hK : (4 * k ^ 2 : ℕ) ≠ 0 := by positivity
  have hKr : ((4 * k ^ 2 : ℕ) : ℝ) = 4 * (k : ℝ) ^ 2 := by push_cast; ring
  have hK0 : (0 : ℝ) < 4 * (k : ℝ) ^ 2 := by positivity
  have htarget : (16 * Bp ^ (1 / (4 * (k : ℝ) ^ 2)) * m ^ 2 * P ^ (-(x / (8 * (k : ℝ) ^ 2)))) ^
      (4 * k ^ 2) = 16 ^ (4 * k ^ 2) * Bp * m ^ (8 * k ^ 2) * P ^ (-(x / 2)) := by
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul]
    rw [← Real.rpow_natCast (Bp ^ (1 / (4 * (k : ℝ) ^ 2))), ← Real.rpow_mul hBp0, hKr,
      ← Real.rpow_natCast (P ^ (-(x / (8 * (k : ℝ) ^ 2)))), ← Real.rpow_mul hP0.le, hKr]
    have ea : 1 / (4 * (k : ℝ) ^ 2) * (4 * (k : ℝ) ^ 2) = 1 := by field_simp
    have eb : -(x / (8 * (k : ℝ) ^ 2)) * (4 * (k : ℝ) ^ 2) = -(x / 2) := by field_simp; ring
    rw [ea, eb, Real.rpow_one]
    ring_nf
  have htn : 0 ≤ 16 * Bp ^ (1 / (4 * (k : ℝ) ^ 2)) * m ^ 2 * P ^ (-(x / (8 * (k : ℝ) ^ 2))) := by
    have := Real.rpow_nonneg hBp0 (1 / (4 * (k : ℝ) ^ 2))
    positivity
  rw [← htarget] at hstep
  exact (pow_le_pow_iff_left₀ hW0 htn hK).1 hstep

/-- The split of `leaf_karW_display8`: its exact statement, from the leaves above, `C0 = 16`.
Renamed from `leaf_karW_display8_split` in burst-20261122 S149, statement unchanged: main now holds
a proved `leaf_karW_display8_split` in `SPLIT_leaf_karW_display8`, which this file imports through
`SPLIT_leaf_karW_taylor_sum_bound`, so the old name no longer builds. -/
theorem leaf_karW_display8_split_feed1122 (h1 : KarLemma1) (h3 : KarLemma3) (h4 : KarLemma4) :
    ∀ c0 c1 c2 c3 c4 : ℝ, 0 < c0 → 0 < c1 → 0 < c2 → 0 < c3 → 0 < c4 →
      c0 < 1 → c1 < 1 → c2 + c4 < c1 →
      ∃ C0 cc0 : ℝ, 0 < C0 ∧ 0 < cc0 ∧
        ∀ (N P n : ℕ) (f : ℝ → ℝ) (T : Finset ℕ) (a l : ℕ), 0 < P → 2 ≤ n →
          karN0 c1 c2 c4 ≤ n → Real.exp (cc0 * (n : ℝ) ^ 2) ≤ P →
          KarHyp c0 c1 c2 c3 N P n f T → N ≤ a → a + karP2 c1 n P ^ 2 ≤ N + P → 1 ≤ l →
          ((n * (n + 1) : ℕ) : ℝ) * (1 - 1 / (n : ℝ)) ^ l
            ≤ min (c1 / 3) (min c3 c4) * (∑ s ∈ T, (s : ℝ)) →
          min (c1 / 3) (min c3 c4) * (∑ s ∈ T, (s : ℝ))
            < ((n * (n + 1) : ℕ) : ℝ) * (1 - 1 / (n : ℝ)) ^ (l - 1) →
          ‖∑ y ∈ Finset.range (karP2 c1 n P + 1), ∑ z ∈ Finset.range (karP2 c1 n P + 1),
            eC (f (a : ℝ) + ∑ j ∈ Finset.Icc 1 n,
              iteratedDeriv j f (a : ℝ) / (j.factorial : ℝ) * (((y * z : ℕ) : ℝ) ^ j))‖
          ≤ C0 *
            ((30 * (((n * l + ⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊ : ℕ) : ℝ)) ^ 2) ^ n *
              (9 * (n : ℝ)) ^ n * (20 * (n : ℝ)) ^ (n * (n + 1) * l) *
              (Real.log (P : ℝ)) ^ n) ^
              (1 / (4 * (((n * l + ⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊ : ℕ) : ℝ)) ^ 2)) *
            ((karP2 c1 n P : ℝ) + 1) ^ 2 *
            (P : ℝ) ^ (-(min (c1 / 3) (min c3 c4) * (∑ s ∈ T, (s : ℝ)) /
              (8 * (((n * l + ⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊ : ℕ) : ℝ)) ^ 2))) := by
  intro c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 hc01 hc11 hc241
  obtain ⟨cc0, hcc0, h7⟩ := leaf_karW_display7 h3 c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 hc01 hc11 hc241
  refine ⟨16, cc0, by norm_num, hcc0, ?_⟩
  intro N P n f T a l hP hn hn0 hbig hH ha haP hl hlo _hhi
  have hn12r : (12 : ℝ) ≤ n := le_trans (le_max_left _ _) hn0
  have hn12 : 12 ≤ n := by exact_mod_cast hn12r
  set k : ℕ := n * l + ⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊ with hk
  have hfl : n * (n + 1) ≤ 4 * ⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊ := by
    have h : ((n * (n + 1) : ℕ) : ℝ) / 4 + 1 < (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    generalize ⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊ = F at h ⊢
    have h' : ((n * (n + 1) : ℕ) : ℝ) ≤ ((4 * F : ℕ) : ℝ) := by
      rw [Nat.cast_mul 4 F]; push_cast at h ⊢; linarith
    exact_mod_cast h'
  have hnk : n * (n + 1) ≤ 4 * k := by rw [hk]; nlinarith
  have hk1 : 1 ≤ k := by nlinarith
  have hP1 : (1 : ℝ) < P := by
    refine lt_of_lt_of_le ?_ hbig
    rw [← Real.exp_zero]; apply Real.exp_lt_exp.2
    have : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    positivity
  have hA := leaf_karW_display5 n k (karP2 c1 n P) hk1 (f (a : ℝ))
    (fun j => iteratedDeriv j f (a : ℝ) / (j.factorial : ℝ))
  have hB := leaf_karW_lemma1_J h1 n l k (karP2 c1 n P) hn12 hl hk
  have hC := h7 N P n f T a k hP hn hn0 hbig hH ha haP hnk
  have hJ0 : 0 ≤ ∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1),
      ‖∑ y ∈ Finset.range (karP2 c1 n P + 1),
        eC (∑ j : Fin n, α j * (y : ℝ) ^ ((j : ℕ) + 1))‖ ^ (2 * k) :=
    MeasureTheory.setIntegral_nonneg (MeasurableSet.univ_pi (fun _ => measurableSet_Icc))
      (fun _ _ => by positivity)
  have hcomb := karW_display8_combine n l k (karP2 c1 n P) (P : ℝ)
    (min (c1 / 3) (min c3 c4) * (∑ s ∈ T, (s : ℝ))) _ _ _ hk1 hnk (by omega) hP1
    (karW_P2_le_sqrt hc11 n P hP1.le) (norm_nonneg _) hJ0
    (Finset.prod_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))) hA hB hC hlo
  simpa using hcomb

end LeanLab.ExceptionalSet.U1539.KaracubaSplit

import LeanLab.ExceptionalSet.REPAIR_s5_16c_long_block_partition
import LeanLab.ExceptionalSet.SmallCaseRepair1122

/-!
Corrected split of the sealed statement `leaf_small_case` of
`LeanLab.ExceptionalSet.KaracubaSplit`, the case `2 ≤ n < n0` of Karacuba's Theorem 1,
chapter I section 2, p. 244, proved on p. 248, by CLOUD S5 burst-20261127, unit S5-16d.

The LEAF `leaf_small_block_sum_bound` of `SPLIT_leaf_small_case` is false, see
`FALSE_s5_16b_small_block_sum_bound.lean` and `FALSE_s5_16_polynomial_block_sum.lean`: it
asks for the saving on blocks of every length `m ≤ [P^(c1 - c4/2)]`, and a quadratic phase
does not move on a short block. The saving of p. 248 needs the denominator bound
`q_s ≤ P^(c2 s) < m^s`, which holds only for `m` near `P^(c1 - c4/2)`. The LEAF here asks for
the bound on blocks of the full length `L = [P^(c1 - c4/2)]` only, which is what the partition
of p. 248 uses, and the leftover block is bounded trivially by
`REPAIR_s5_16c_long_block_partition.block_partition_bound_full`.

The counterexample of S5-16b does not apply: there `L = t^7` and the phase is `t^(-2) y^2`, a
quadratic Weyl sum with `q = t^2 < L^2` that does oscillate on the full block.

The full block bound is CONDITIONAL ON `KarLemma2` through the existing large cutoff
estimate and the trivial bound for bounded cutoffs. The assembly `leaf_small_case_of_leaves`
keeps the statement of `leaf_small_case` verbatim.

AI wrote the Lean code. Binary Goldbach is OPEN.
-/

namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit.SplitS5d

open LeanLab.ExceptionalSet.U1539 LeanLab.ExceptionalSet.U1539.KaracubaSplit

private theorem norm_eC_s5d (x : ℝ) : ‖eC x‖ = 1 := by
  unfold LeanLab.ExceptionalSet.U1539.eC
  have : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

/-- LEAF: Karacuba ch. I section 2, p. 248, with Lemma 2 of p. 243-244, class HARD.
For a block `[a, a+L)` of the full length `L = [P^(c1 - c4/2)]` inside `[N, N+P]`,
`|Σ e(f x)| ≤ A0 L^(1-ρ)`, constants depending on `c0, ..., c4` only. Proof: Taylor to order
`n` at the left end, remainder `≤ P^(-(n+1)c4/2)`; Dirichlet for the `s`-th coefficient,
`s ∈ T`, with `P^(c3 s)/2 ≤ q ≤ P^(c2 s) < L^s`; Lemma 2; `n < n0` bounds `n² l`. Small `P` is
the trivial bound. Only the full length is asked, unlike the refuted short block leaf. -/
theorem leaf_full_block_sum_bound (h2 : KarLemma2) :
    ∀ c0 c1 c2 c3 c4 : ℝ, 0 < c0 → 0 < c1 → 0 < c2 → 0 < c3 → 0 < c4 →
      c0 < 1 → c1 < 1 → c2 + c4 < c1 →
      ∃ A0 ρ : ℝ, 0 < A0 ∧ 0 < ρ ∧ ρ < 1 ∧
        ∀ N P n : ℕ, 0 < P → 2 ≤ n → (n : ℝ) < karN0 c1 c2 c4 →
          ∀ (f : ℝ → ℝ) (T : Finset ℕ), KarHyp c0 c1 c2 c3 N P n f T →
            ∀ a : ℕ, N ≤ a → a + ⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊ ≤ N + P →
              ‖∑ x ∈ Finset.Ico a (a + ⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊), eC (f x)‖ ≤
                A0 * ((⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊ : ℕ) : ℝ) ^ (1 - ρ) := by
  intro c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 hc01 hc11 h241
  obtain ⟨K, ρ, P0, hK, hρ, hρ1, hP0, hblock⟩ :=
    fixed_block_bound_r1122 h2 c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 hc01 hc11 h241
  refine ⟨K + P0 + 1, ρ, by linarith, hρ, hρ1, ?_⟩
  intro N P n hP hn hn0 f T hH a ha haL
  rcases le_or_gt P0 (P : ℝ) with hlarge | hsmall
  · refine (hblock N P n hn hn0 hlarge f T hH a ha haL).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · let L : ℕ := ⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊
    have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
    have hA : 0 < c1 - c4 / 2 := by linarith
    have hLA : (L : ℝ) ≤ (P : ℝ) ^ (c1 - c4 / 2) := Nat.floor_le (by positivity)
    have hLP : (L : ℝ) ≤ P := by
      refine hLA.trans ?_
      calc (P : ℝ) ^ (c1 - c4 / 2) ≤ (P : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
        _ = _ := Real.rpow_one _
    have hL1 : (1 : ℝ) ≤ L := by
      have : 1 ≤ L := Nat.le_floor (by exact_mod_cast (Real.one_le_rpow hP1 hA.le))
      exact_mod_cast this
    have hLpow : 1 ≤ (L : ℝ) ^ (1 - ρ) := Real.one_le_rpow hL1 (by linarith)
    have hcard : ‖∑ x ∈ Finset.Ico a (a + L), eC (f x)‖ ≤ (L : ℝ) := by
      calc _ ≤ ∑ x ∈ Finset.Ico a (a + L), ‖eC (f x)‖ := norm_sum_le _ _
        _ = _ := by simp [norm_eC_s5d]
    refine hcard.trans (hLP.trans (hsmall.le.trans ?_))
    exact le_trans (by linarith : P0 ≤ K + P0 + 1)
      (le_mul_of_one_le_right (by linarith) hLpow)



/-- The charged statement `leaf_small_case`, verbatim, from the full block LEAF, the full
block partition `block_partition_bound_full` and the proved bookkeeping leaves of
`SPLIT_leaf_small_case`. -/
theorem leaf_small_case_of_leaves (h2 : KarLemma2) :
    ∀ c0 c1 c2 c3 c4 : ℝ, 0 < c0 → 0 < c1 → 0 < c2 → 0 < c3 → 0 < c4 →
      c0 < 1 → c1 < 1 → c2 + c4 < c1 →
      KarCase c0 c1 c2 c3 (fun n => (n : ℝ) < karN0 c1 c2 c4) := by
  intro c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 hc01 hc11 h241
  obtain ⟨A0, ρ, hA0, hρ, hρ1, hblk⟩ :=
    leaf_full_block_sum_bound h2 c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 hc01 hc11 h241
  have hApos : 0 < c1 - c4 / 2 := by linarith
  have hAlt : c1 - c4 / 2 < 1 := by linarith
  have hl2 : 0 < Real.log 2 / (c1 - c4 / 2) :=
    div_pos (Real.log_pos (by norm_num)) hApos
  have hMpos : 0 < min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) :=
    lt_min (mul_pos hApos hρ) (by linarith)
  have hMle1 : min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) ≤ 1 :=
    (min_le_right _ _).trans (by linarith)
  have hγpos : 0 < min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) / 2 :=
    div_pos hMpos two_pos
  have hccpos : 0 < 8 * (Real.log 2 / (c1 - c4 / 2)) /
      min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) :=
    div_pos (mul_pos (by norm_num) hl2) hMpos
  refine ⟨A0 + 1, min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) / 2,
    8 * (Real.log 2 / (c1 - c4 / 2)) / min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)),
    by linarith, hγpos, hccpos, ?_⟩
  intro N P n hP hn hpred hbig f T hH P₁ hP₁ hP₁P
  have hPr : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hn2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  -- the threshold of the leaves is below the hypothesis on `P`
  have hcc_ge : Real.log 2 / (c1 - c4 / 2) ≤
      8 * (Real.log 2 / (c1 - c4 / 2)) /
        min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) * (n : ℝ) ^ 2 := by
    have hM1 : Real.log 2 / (c1 - c4 / 2) * min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2))
        ≤ Real.log 2 / (c1 - c4 / 2) := by nlinarith [hMle1, hl2.le]
    have hstep : Real.log 2 / (c1 - c4 / 2) ≤
        8 * (Real.log 2 / (c1 - c4 / 2)) * (n : ℝ) ^ 2 := by
      nlinarith [hn2, hl2.le]
    have hq : Real.log 2 / (c1 - c4 / 2) ≤
        (8 * (Real.log 2 / (c1 - c4 / 2)) * (n : ℝ) ^ 2) /
          min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) := by
      rw [le_div_iff₀ hMpos]
      nlinarith [hMle1, hl2.le, hstep]
    calc Real.log 2 / (c1 - c4 / 2)
        ≤ (8 * (Real.log 2 / (c1 - c4 / 2)) * (n : ℝ) ^ 2) /
            min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) := hq
      _ = 8 * (Real.log 2 / (c1 - c4 / 2)) /
            min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) * (n : ℝ) ^ 2 := by ring
  have hbig2 : Real.exp (Real.log 2 / (c1 - c4 / 2)) ≤ (P : ℝ) :=
    (Real.exp_le_exp.2 hcc_ge).trans hbig
  -- hence `P^(c1-c4/2) ≥ 2`
  have hPA2 : (2 : ℝ) ≤ (P : ℝ) ^ (c1 - c4 / 2) := by
    have hlog : Real.log 2 / (c1 - c4 / 2) ≤ Real.log (P : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos _) hbig2
      simpa using h
    have hmul : Real.log 2 ≤ (c1 - c4 / 2) * Real.log (P : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hlog hApos.le
      have h2 : (c1 - c4 / 2) * (Real.log 2 / (c1 - c4 / 2)) = Real.log 2 := by
        field_simp
        exact div_self (by linarith : c1 * 2 - c4 ≠ 0)
      rwa [h2] at h
    rw [Real.rpow_def_of_pos hPr]
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (Real.log (P : ℝ) * (c1 - c4 / 2)) := by
          apply Real.exp_le_exp.2
          linarith
  -- the block length
  set L : ℕ := ⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊ with hLdef
  have hLA : (L : ℝ) ≤ (P : ℝ) ^ (c1 - c4 / 2) :=
    Nat.floor_le (Real.rpow_nonneg hPr.le _)
  have hLA2 : (P : ℝ) ^ (c1 - c4 / 2) / 2 ≤ (L : ℝ) :=
    leaf_block_length_ge (c1 - c4 / 2) hApos hAlt.le P hbig2
  have hL1r : (1 : ℝ) ≤ (L : ℝ) := le_trans (by linarith) hLA2
  have hLpos : 0 < L := by exact_mod_cast hL1r
  have hL1 : 1 ≤ L := hLpos
  have hW0 : (0 : ℝ) ≤ A0 * (L : ℝ) ^ (1 - ρ) :=
    mul_nonneg hA0.le (Real.rpow_nonneg (by positivity) _)
  have hblk' : ∀ a : ℕ, N ≤ a → a + L ≤ N + P →
      ‖∑ x ∈ Finset.Ico a (a + L), eC (f x)‖ ≤ A0 * (L : ℝ) ^ (1 - ρ) := by
    intro a ha haL
    exact hblk N P n hP hn hpred f T hH a ha haL
  have hpart := RepairS5.block_partition_bound_full (fun x => eC (f x)) (A0 * (L : ℝ) ^ (1 - ρ))
    L hLpos hW0 N (N + P) (fun x => (norm_eC_s5d (f x)).le) hblk' P₁ N le_rfl (by omega)
  have hbook := leaf_small_bookkeeping (c1 - c4 / 2) ρ
    (min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) / 2) hApos hAlt hρ hρ1.le hγpos
    (le_refl _) n P L hn hP hbig hLA hLA2 hL1
  have hmono : (P₁ : ℝ) / (L : ℝ) ≤ ((P : ℝ) / (L : ℝ) + 1) := by
    have hle : (P₁ : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP₁P
    have hq : (P₁ : ℝ) / (L : ℝ) ≤ (P : ℝ) / (L : ℝ) :=
      div_le_div_of_nonneg_right hle (by positivity)
    linarith
  -- the leftover term `L ≤ P^A ≤ P^(1 - γ/n²)`
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hγn : min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) / 2 / (n : ℝ) ^ 2
      ≤ 1 - (c1 - c4 / 2) - min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) / 2 / (n : ℝ) ^ 2 + 
        min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) / 2 / (n : ℝ) ^ 2 := by
    have hm2 : min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) ≤ 1 - (c1 - c4 / 2) := min_le_right _ _
    have hdiv : min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) / 2 / (n : ℝ) ^ 2
        ≤ min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) / 2 := by
      apply div_le_self hγpos.le
      linarith
    linarith
  have hexp : c1 - c4 / 2 ≤ 1 - min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) / 2 / (n : ℝ) ^ 2 := by
    linarith
  have hLle : (L : ℝ) ≤ (P : ℝ) ^ (1 - min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) / 2 / (n : ℝ) ^ 2) :=
    hLA.trans (Real.rpow_le_rpow_of_exponent_le hP1 hexp)
  refine hpart.trans ?_
  calc (P₁ : ℝ) / (L : ℝ) * (A0 * (L : ℝ) ^ (1 - ρ)) + L
      ≤ ((P : ℝ) / (L : ℝ) + 1) * (A0 * (L : ℝ) ^ (1 - ρ)) + L := by
        have := mul_le_mul_of_nonneg_right hmono hW0
        linarith
    _ = A0 * (((P : ℝ) / (L : ℝ) + 1) * (L : ℝ) ^ (1 - ρ)) + L := by ring
    _ ≤ A0 * (P : ℝ) ^ (1 - min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) / 2 / (n : ℝ) ^ 2) +
          (P : ℝ) ^ (1 - min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) / 2 / (n : ℝ) ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hbook hA0.le) hLle
    _ = (A0 + 1) * (P : ℝ) ^ (1 - min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) / 2 / (n : ℝ) ^ 2) := by
        ring

example : type_of% @LeanLab.ExceptionalSet.U1539.KaracubaSplit.leaf_small_case :=
  leaf_small_case_of_leaves

end LeanLab.ExceptionalSet.U1539.KaracubaSplit.SplitS5d

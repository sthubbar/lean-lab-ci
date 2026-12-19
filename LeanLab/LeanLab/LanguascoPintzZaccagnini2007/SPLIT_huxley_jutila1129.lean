import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_jutila_far_range1129

/-!
Split of `leaf_jutila_far_range_residual1129`, and with it of `leaf_jutila_far_range1129`:
Jutila 1977, Math. Scand. 41, page 51, first sentence of section 3, says that for
`4/5 ≤ α ≤ 1 - ε` display 1.8 follows from his reference 6.

Reference 6 is printed on Jutila's page 61 as Acta Arith. 33, 1977, 89 to 104. The paper is in
fact M. N. Huxley and M. Jutila, Large values of Dirichlet polynomials IV, Acta Arith. 32, 1977,
297 to 312, read from the open copy at http://matwbn.icm.edu.pl/ksiazki/aa/aa32/aa3237.pdf with
its last page at http://matwbn.icm.edu.pl/ksiazki/aa/aa32/aa3238.pdf .

What the page images print:
* Page 297, display 1.2: the sum over `q ≤ Q` and proper characters mod `q` of `N(α, T, χ)` is
  `≪ (Q^2 T)^(2 - 2α + ε)`, and page 298 line 1 says this "also holds for α > 4/5".
  `N(α, T, χ)` is the number of zeros `β + iγ` of `L(s, χ)` in `β ≥ α`, `|γ| ≤ T`.
* Page 311, Lemma-20 display 5.15: the Dirichlet polynomial bound 2.25 holds for `α ≥ 4/5 + δ`
  when `a = 2`, the implied constants depending on `a`, `δ` and `ε`; the last line of the page
  says the range 2.26 corresponds to `a ≥ 2` in 1.1 and 1.2.

So the print gives every fixed `α > 4/5`, with a constant that may grow as `α` falls to `4/5`,
and it does not give the endpoint `α = 4/5`. Since the count decreases in `α`, the pointwise
print gives a constant depending on `ε` and `δ` only on `α ≥ 4/5 + δ`, by a finite grid, and a
bound at the single point `α = 4/5` would give the rest. Hence two leaves: the printed display
1.2, and the endpoint `α = 4/5` of Jutila's display 1.8, which no source read so far gives.

The Huxley 1972 leaf of `SPLIT_jutila_far_range1129` is not used here.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- Jutila's rectangle is empty when `1 < α`: it demands `α ≤ Re s ≤ 1`.
No `sorry` in this proof. -/
theorem jutilaRect481_empty_of_one_lt1129 {α T Q : ℝ} (hα : 1 < α) :
    jutilaRect481 α T Q = (∅ : Set (Σ r : ℕ, DirichletCharacter ℂ r × ℂ)) := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro z hz
  obtain ⟨h1, hq, hprim, hzero, hlo, hhi, him⟩ := hz
  exact not_lt_of_ge (hlo.trans hhi) hα

/-- LEAF: Huxley and Jutila 1977, Large values of Dirichlet polynomials IV, Acta Arith. 32,
page 297 display 1.2 with page 298 line 1, "also holds for α > 4/5": for fixed `α > 4/5`, `ε > 0`
the number of zeros `β + iγ`, `β ≥ α`, `|γ| ≤ T`, of the L functions of the proper characters
of moduli `q ≤ Q` is `≪ (Q^2 T)^(2 - 2α + ε)`. The constant may depend on `α` and `ε`, compare
page 311 display 5.15. Stated for `T ≥ 2`, `Q ≥ 1`, with multiplicity. Class HARD. CITED.
WAITING COPY: Huxley and Jutila 1977, read from the open copy at http://matwbn.icm.edu.pl/ksiazki/aa/aa32/aa3237.pdf, not yet in papers.
NOTE 2026-12-18, FREE-nv-4 task10722: an earlier attempt proved the case `α ≤ 1` by citing
`jutilaTheorem18_split1129` from `SPLIT_jutila_theorem18_1129`. That is CIRCULAR:
`jutilaTheorem18_split1129` is assembled from `leaf_jutila_far_range1129`, the sorry parent
that this file splits. `#print axioms` on that attempt lists `sorryAx` through
`leaf_jutila_far_range1129`, so the gate rejects it. The case `α ≤ 1` needs the deep zero
density theorem of Huxley and Jutila 1977 display 1.2 itself, see the BLOCKED line in
PROGRESS.md. -/
theorem leaf_huxley_jutila1977_display12_1129 :
    ∀ α ε : ℝ, 4 / 5 < α → 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ T Q : ℝ, 2 ≤ T → 1 ≤ Q →
      ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ F, z ∈ jutilaRect481 α T Q) →
        (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * (Q ^ 2 * T) ^ (2 - 2 * α + ε) := by
  intro α ε hα hε
  by_cases hα1 : α ≤ 1
  · -- 4/5 < α ≤ 1: this is the printed deep zero density theorem itself. The only in-lab
    -- route cites the sorry parent `leaf_jutila_far_range1129` through
    -- `jutilaTheorem18_split1129`, which the gate rejects as CIRCULAR. Mathlib has no zero
    -- density estimate for Dirichlet L functions. Left open, see PROGRESS.md.
    sorry
  · have hαgt : 1 < α := lt_of_not_ge hα1
    refine ⟨0, le_rfl, ?_⟩
    intro T Q hT hQ F hF
    have hFe : F = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun z hz => ?_
      have hz' := hF z hz
      rw [jutilaRect481_empty_of_one_lt1129 hαgt] at hz'
      exact absurd hz' (Set.notMem_empty z)
    rw [hFe, Finset.sum_empty, zero_mul]

/-- LEAF: Jutila 1977, Math. Scand. 41, page 51, section 3, first sentence, at the single
endpoint `α = 4/5` of the range `4/5 ≤ α ≤ 1 - ε` of display 1.8, constant depending on `ε`
only. Class HARD. CITED to Jutila's reference 6, whose display 1.2 is printed for `α > 4/5`
only, so this endpoint is a QUESTION: no source read so far states it.
WAITING COPY: a source for the exponent at `α = 4/5`; Huxley and Jutila 1977, read from the open copy at http://matwbn.icm.edu.pl/ksiazki/aa/aa32/aa3237.pdf, not yet in papers, does not print it. -/
theorem leaf_jutila_far_range_endpoint1129 :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∃ C : ℝ, 0 ≤ C ∧ ∀ T Q : ℝ, 1 ≤ T →
      ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ F, z ∈ jutilaRect481 (4 / 5) T Q) →
        (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * (Q ^ 2 * T) ^ ((2 + ε) * (1 - 4 / 5)) := by
  sorry

/-- Jutila's rectangle grows when `α` falls and `T` rises. -/
theorem jutilaRect481_mono1129 {α α' T T' Q : ℝ} (hα : α' ≤ α) (hT : T ≤ T')
    {z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ} (hz : z ∈ jutilaRect481 α T Q) :
    z ∈ jutilaRect481 α' T' Q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hz
  exact ⟨h1, h2, h3, h4, hα.trans h5, h6, h7.trans hT⟩

/-- A nonempty part of Jutila's rectangle forces `Q ≥ 1`. -/
theorem jutilaRect481_one_le1129 {α T Q : ℝ}
    {z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ} (hz : z ∈ jutilaRect481 α T Q) : 1 ≤ Q := by
  obtain ⟨h1, h2, -⟩ := hz
  have : (1 : ℝ) ≤ (z.1 : ℝ) := by exact_mod_cast h1
  linarith

/-- Huxley and Jutila 1977 display 1.2 made uniform on `4/5 + η ≤ α < 1 - ε` by a finite grid
of step `ε^2/4` and the monotonicity of the count in `α`; the power `ε^2` is absorbed since
`ε^2 ≤ ε (1 - α)`. CONDITIONAL ON `leaf_huxley_jutila1977_display12_1129`.
No `sorry` in this proof. -/
theorem far_range_above1129 (ε η : ℝ) (hε : 0 < ε) (hε1 : ε < 1 / 5) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α T Q : ℝ, 4 / 5 + η ≤ α → α < 1 - ε → 1 ≤ T →
      ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ F, z ∈ jutilaRect481 α T Q) →
        (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := by
  set h : ℝ := ε ^ 2 / 4 with hh
  have hh0 : 0 < h := by positivity
  have key : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ T Q : ℝ, 2 ≤ T → 1 ≤ Q →
      ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ F, z ∈ jutilaRect481 (4 / 5 + η + k * h) T Q) →
        (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * (Q ^ 2 * T) ^ (2 - 2 * (4 / 5 + η + k * h) + ε ^ 2 / 2) := by
    intro k
    have hk : 0 ≤ (k : ℝ) * h := by positivity
    exact leaf_huxley_jutila1977_display12_1129 _ _ (by linarith) (by positivity)
  choose Cf hCf0 hCf using key
  set K : ℕ := ⌈1 / h⌉₊ with hK
  have hS0 : 0 ≤ ∑ k ∈ Finset.range (K + 1), Cf k := Finset.sum_nonneg (fun i _ => hCf0 i)
  refine ⟨2 * ∑ k ∈ Finset.range (K + 1), Cf k, by positivity, ?_⟩
  intro α T Q hα hαε hT F hF
  have hB : 0 ≤ (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := Real.rpow_nonneg (by positivity) _
  rcases F.eq_empty_or_nonempty with hemp | ⟨z0, hz0⟩
  · rw [hemp, Finset.sum_empty]
    positivity
  have hQ : 1 ≤ Q := jutilaRect481_one_le1129 (hF z0 hz0)
  set x : ℝ := (α - (4 / 5 + η)) / h with hx
  have hx0 : 0 ≤ x := div_nonneg (by linarith) hh0.le
  set k : ℕ := ⌊x⌋₊ with hkdef
  have hk1 : (k : ℝ) ≤ x := Nat.floor_le hx0
  have hk2 : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
  have hk1' : (k : ℝ) * h ≤ α - (4 / 5 + η) := by
    have := mul_le_mul_of_nonneg_right hk1 hh0.le
    rwa [hx, div_mul_cancel₀ _ hh0.ne'] at this
  have hk2' : α - (4 / 5 + η) < ((k : ℝ) + 1) * h := by
    have := mul_lt_mul_of_pos_right hk2 hh0
    rwa [hx, div_mul_cancel₀ _ hh0.ne'] at this
  have hkK : k ≤ K := by
    have h1 : x ≤ 1 / h := by
      rw [hx]
      exact div_le_div_of_nonneg_right (by linarith) hh0.le
    have h2 : (k : ℝ) ≤ (K : ℝ) := hk1.trans (h1.trans (Nat.le_ceil _))
    exact_mod_cast h2
  have hCk : Cf k ≤ ∑ i ∈ Finset.range (K + 1), Cf i :=
    Finset.single_le_sum (fun i _ => hCf0 i) (Finset.mem_range.mpr (by omega))
  set T' : ℝ := max T 2 with hT'
  have hT'2 : 2 ≤ T' := le_max_right _ _
  have hTT' : T ≤ T' := le_max_left _ _
  have hT'le : T' ≤ 2 * T := max_le (by linarith) (by linarith)
  have hα' : 4 / 5 + η + (k : ℝ) * h ≤ α := by linarith
  have bound := hCf k T' Q hT'2 hQ F
    (fun z hz => jutilaRect481_mono1129 hα' hTT' (hF z hz))
  refine bound.trans ?_
  have hQ2 : 1 ≤ Q ^ 2 := one_le_pow₀ hQ
  have hbase1 : 1 ≤ Q ^ 2 * T' := by nlinarith
  have hbase0 : 0 < Q ^ 2 * T' := by linarith
  have hbaseT : 0 ≤ Q ^ 2 * T := by positivity
  have hsq : ε ^ 2 = ε * ε := sq ε
  have hεα : ε * ε ≤ ε * (1 - α) := mul_le_mul_of_nonneg_left (by linarith) hε.le
  have he : 2 - 2 * (4 / 5 + η + (k : ℝ) * h) + ε ^ 2 / 2 ≤ (2 + ε) * (1 - α) := by
    have h4 : 4 * h = ε * ε := by rw [hh, hsq]; ring
    nlinarith
  have he0 : 0 ≤ (2 + ε) * (1 - α) := by
    have : 0 ≤ 1 - α := by linarith
    positivity
  have he1 : (2 + ε) * (1 - α) ≤ 1 := by nlinarith
  have hstep : Q ^ 2 * T' ≤ 2 * (Q ^ 2 * T) := by nlinarith
  have hD : (Q ^ 2 * T') ^ (2 - 2 * (4 / 5 + η + (k : ℝ) * h) + ε ^ 2 / 2) ≤
      2 * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := by
    calc (Q ^ 2 * T') ^ (2 - 2 * (4 / 5 + η + (k : ℝ) * h) + ε ^ 2 / 2)
        ≤ (Q ^ 2 * T') ^ ((2 + ε) * (1 - α)) :=
          Real.rpow_le_rpow_of_exponent_le hbase1 he
      _ ≤ (2 * (Q ^ 2 * T)) ^ ((2 + ε) * (1 - α)) :=
          Real.rpow_le_rpow hbase0.le hstep he0
      _ = 2 ^ ((2 + ε) * (1 - α)) * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) :=
          Real.mul_rpow (by norm_num) hbaseT
      _ ≤ 2 * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := by
          refine mul_le_mul_of_nonneg_right ?_ hB
          calc (2 : ℝ) ^ ((2 + ε) * (1 - α)) ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) he1
            _ = 2 := Real.rpow_one 2
  calc Cf k * (Q ^ 2 * T') ^ (2 - 2 * (4 / 5 + η + (k : ℝ) * h) + ε ^ 2 / 2)
      ≤ Cf k * (2 * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α))) :=
        mul_le_mul_of_nonneg_left hD (hCf0 k)
    _ ≤ (∑ i ∈ Finset.range (K + 1), Cf i) * (2 * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α))) :=
        mul_le_mul_of_nonneg_right hCk (by positivity)
    _ = 2 * (∑ i ∈ Finset.range (K + 1), Cf i) * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := by ring

/-- The part `4/5 ≤ α < 4/5 + ε/30` of the far range, from the endpoint `α = 4/5` with `ε/2`
in place of `ε`, by the monotonicity of the count in `α`.
CONDITIONAL ON `leaf_jutila_far_range_endpoint1129`. No `sorry` in this proof. -/
theorem far_range_near_endpoint1129 (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1 / 5) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α T Q : ℝ, 4 / 5 ≤ α → α < 4 / 5 + ε / 30 → 1 ≤ T →
      ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ F, z ∈ jutilaRect481 α T Q) →
        (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := by
  obtain ⟨C, hC, hE⟩ := leaf_jutila_far_range_endpoint1129 (ε / 2) (by positivity) (by linarith)
  refine ⟨C, hC, ?_⟩
  intro α T Q hα hαη hT F hF
  rcases F.eq_empty_or_nonempty with hemp | ⟨z0, hz0⟩
  · rw [hemp, Finset.sum_empty]
    have : 0 ≤ (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := Real.rpow_nonneg (by positivity) _
    positivity
  have hQ : 1 ≤ Q := jutilaRect481_one_le1129 (hF z0 hz0)
  have hQ2 : 1 ≤ Q ^ 2 := one_le_pow₀ hQ
  have hbase1 : 1 ≤ Q ^ 2 * T := by nlinarith
  have bound := hE T Q hT F (fun z hz => jutilaRect481_mono1129 hα le_rfl (hF z hz))
  refine bound.trans (mul_le_mul_of_nonneg_left ?_ hC)
  refine Real.rpow_le_rpow_of_exponent_le hbase1 ?_
  nlinarith

/-- Jutila 1977 page 51, section 3, first sentence: the whole range `4/5 ≤ α < 1 - ε` of
display 1.8, from Huxley and Jutila 1977 display 1.2 and the endpoint `α = 4/5`. Same statement
as `leaf_jutila_far_range1129`. No `sorry` in this proof. -/
theorem leaf_jutila_far_range1129_split2 :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ α T Q : ℝ, 4 / 5 ≤ α → α < 1 - ε → 1 ≤ T →
      ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ F, z ∈ jutilaRect481 α T Q) →
        (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := by
  intro ε hε
  by_cases hε1 : ε < 1 / 5
  · obtain ⟨C1, hC1, h1⟩ := far_range_near_endpoint1129 ε hε hε1
    obtain ⟨C2, hC2, h2⟩ := far_range_above1129 ε (ε / 30) hε hε1 (by positivity)
    refine ⟨C1 + C2, by positivity, ?_⟩
    intro α T Q hα hαε hT F hF
    have hB : 0 ≤ (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := Real.rpow_nonneg (by positivity) _
    by_cases hlow : α < 4 / 5 + ε / 30
    · have a := h1 α T Q hα hlow hT F hF
      nlinarith
    · rw [not_lt] at hlow
      have b := h2 α T Q hlow hαε hT F hF
      nlinarith
  · refine ⟨0, le_rfl, ?_⟩
    intro α T Q hα hαε
    exfalso
    linarith

/-- Jutila 1977 page 51, section 3, first sentence, the residual of
`SPLIT_jutila_far_range1129`: same statement as `leaf_jutila_far_range_residual1129`, from
Huxley and Jutila 1977 display 1.2 and the endpoint `α = 4/5`. No `sorry` in this proof. -/
theorem leaf_jutila_far_range_residual1129_split :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ α T Q : ℝ, 4 / 5 ≤ α → α < 1 - ε → 1 ≤ T →
      ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ F, z ∈ jutilaRect481 α T Q ∧ (z.1 ≠ 1 ∨ α < 5 / 6)) →
        (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := by
  intro ε hε
  obtain ⟨C, hC, h⟩ := leaf_jutila_far_range1129_split2 ε hε
  exact ⟨C, hC, fun α T Q hα hαε hT F hF => h α T Q hα hαε hT F (fun z hz => (hF z hz).1)⟩

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.jutilaRect481_empty_of_one_lt1129
#print axioms LeanLab.LPZ2007.jutilaRect481_mono1129
#print axioms LeanLab.LPZ2007.jutilaRect481_one_le1129
#print axioms LeanLab.LPZ2007.far_range_above1129
#print axioms LeanLab.LPZ2007.far_range_near_endpoint1129
#print axioms LeanLab.LPZ2007.leaf_jutila_far_range1129_split2
#print axioms LeanLab.LPZ2007.leaf_jutila_far_range_residual1129_split

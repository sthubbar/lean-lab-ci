/-
Split of the four Table 1 lower bounds for Psi2. For each of the four parameter rows the
estimate separates into two pieces: a bound on the three J integrals and the two K
integrals, which involves only the fixed rational parameters, and a bound on the sum of
the thirteen I2 terms. The assembly adds the two pieces row by row and then performs the
finite case split over the four rows.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.ChenDoubleSieve.Burst4Split
import LeanLab.ChenDoubleSieve.Burst9Psi2

noncomputable section
open Real Set MeasureTheory
namespace LeanLab.ChenDoubleSieve.Burst4Split
open Wu04Functional

private theorem isBuchstab_trunc_below_one_z6n4p {ω : ℝ → ℝ} (hω : IsBuchstab ω) :
    IsBuchstab (fun u : ℝ => if u < 1 then (0 : ℝ) else ω u) := by
  refine ⟨?_, ?_, ?_⟩
  · refine hω.1.congr fun u hu => ?_
    have hu' : ¬ u < 1 := not_lt.mpr hu
    simp [hu']
  · intro u h1 h2
    have hu' : ¬ u < 1 := not_lt.mpr h1
    simp only [hu', ite_false]
    exact hω.2.1 u h1 h2
  · intro u hu
    have hu' : ¬ u - 1 < 1 := by linarith
    have hd := hω.2.2 u hu
    have he : (fun v : ℝ => v * (if v < 1 then (0 : ℝ) else ω v)) =ᶠ[nhds u] (fun v => v * ω v) := by
      filter_upwards [isOpen_Ioi.mem_nhds (show (1 : ℝ) < u by linarith)] with v hv
      have hv' : ¬ v < 1 := not_lt.mpr (le_of_lt hv)
      simp [hv']
    have hval : (fun u : ℝ => if u < 1 then (0 : ℝ) else ω u) (u - 1) = ω (u - 1) := by
      simp [hu']
    rw [hval]
    exact hd.congr_of_eventuallyEq he

private theorem arg_ge_one_of_hi_sum_le_two_z6n4p {n : ℕ}
    (lo hi : Fin (n + 2) → ℝ) (hlo : ∀ j, 0 < lo j)
    (hhi2 : (∑ j, hi j) + hi ⟨n, by omega⟩ ≤ 2) :
    ∀ x ∈ Wu04Functional.domain lo hi,
      1 ≤ (2 - ∑ j, x j) / x ⟨n, by omega⟩ := by
  intro x hx
  have hxpos : 0 < x ⟨n, by omega⟩ := (hlo _).trans_le (hx.2 _).1
  rw [le_div_iff₀ hxpos]
  have hsum : ∑ j, x j ≤ ∑ j, hi j := Finset.sum_le_sum fun j _ => (hx.2 j).2
  have hxn : x ⟨n, by omega⟩ ≤ hi ⟨n, by omega⟩ := (hx.2 _).2
  linarith

private theorem buchstabSup_eq_trunc_of_arg_ge_one_z6n4p {ω : ℝ → ℝ} {n : ℕ}
    (lo hi : Fin (n + 2) → ℝ) (hlo : ∀ j, 0 < lo j)
    (harg : ∀ x ∈ Wu04Functional.domain lo hi,
      1 ≤ (2 - ∑ j, x j) / x ⟨n, by omega⟩) :
    Wu04Functional.buchstabSup ω n lo hi =
      Wu04Functional.buchstabSup (fun u : ℝ => if u < 1 then (0 : ℝ) else ω u) n lo hi := by
  have hInt : ∀ φ : ℝ, 2 ≤ φ →
      Wu04Functional.buchstabIntegral ω n lo hi φ =
        Wu04Functional.buchstabIntegral (fun u : ℝ => if u < 1 then (0 : ℝ) else ω u) n lo hi φ := by
    intro φ hφ
    unfold Wu04Functional.buchstabIntegral
    refine setIntegral_congr_fun (Wu04I1.domain_isCompact lo hi).measurableSet ?_
    intro x hx
    have hxpos : 0 < x ⟨n, by omega⟩ := (hlo _).trans_le (hx.2 _).1
    have h1 : 1 ≤ (φ - ∑ j, x j) / x ⟨n, by omega⟩ := by
      have h2 : (2 - ∑ j, x j) / x ⟨n, by omega⟩ ≤ (φ - ∑ j, x j) / x ⟨n, by omega⟩ :=
        div_le_div_of_nonneg_right (by linarith) hxpos.le
      exact (harg x hx).trans h2
    have hu : ¬ (φ - ∑ j, x j) / x ⟨n, by omega⟩ < 1 := not_lt.mpr h1
    simp [hu]
  unfold Wu04Functional.buchstabSup
  congr 1
  ext v
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨φ, hφ, (hInt φ hφ)⟩
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨φ, hφ, (hInt φ hφ).symm⟩

private theorem buchstabSup_eq_trunc_of_pinned_z6n4p {ω : ℝ → ℝ} {n : ℕ}
    (lo hi : Fin (n + 2) → ℝ) (hpin : ∃ j, lo j = hi j) :
    Wu04Functional.buchstabSup ω n lo hi =
      Wu04Functional.buchstabSup (fun u : ℝ => if u < 1 then (0 : ℝ) else ω u) n lo hi := by
  obtain ⟨j0, hj0⟩ := hpin
  have hnull : volume (Wu04Functional.domain lo hi) = 0 := by
    have hsub : Wu04Functional.domain lo hi ⊆ (fun x : Fin (n + 2) → ℝ => x j0) ⁻¹' {hi j0} := by
      intro x hx
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      have h := hx.2 j0
      rw [hj0] at h
      exact le_antisymm h.2 h.1
    refine measure_mono_null hsub ?_
    rw [MeasureTheory.volume_pi]
    exact Measure.pi_eval_preimage_null (μ := fun _ : Fin (n + 2) => (volume : Measure ℝ)) (by simp)
  have hzero : ∀ (f : ℝ → ℝ) (φ : ℝ),
      Wu04Functional.buchstabIntegral f n lo hi φ = 0 := by
    intro f φ
    unfold Wu04Functional.buchstabIntegral
    exact setIntegral_measure_zero _ hnull
  have hset : ∀ f : ℝ → ℝ, {v : ℝ | ∃ φ : ℝ, 2 ≤ φ ∧
      v = Wu04Functional.buchstabIntegral f n lo hi φ} = {0} := by
    intro f
    ext v
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      simp [hzero f φ]
    · intro hv
      rw [Set.mem_singleton_iff] at hv
      subst hv
      exact ⟨2, le_rfl, (hzero f 2).symm⟩
  unfold Wu04Functional.buchstabSup
  rw [hset ω, hset (fun u : ℝ => if u < 1 then (0 : ℝ) else ω u)]

private theorem i2_row3_eq_trunc_z6n4p {ω : ℝ → ℝ} :
    (∑ j : Fin 13, Wu04Functional.I2 ω (tableParams 3) j) =
      ∑ j : Fin 13, Wu04Functional.I2 (fun u : ℝ => if u < 1 then (0 : ℝ) else ω u) (tableParams 3) j := by
  apply Finset.sum_congr rfl
  intro j _
  fin_cases j
  · norm_num [Wu04Functional.I2]
    exact buchstabSup_eq_trunc_of_arg_ge_one_z6n4p _ _
      (by intro k; fin_cases k <;> norm_num [tableParams])
      (arg_ge_one_of_hi_sum_le_two_z6n4p _ _
        (by intro k; fin_cases k <;> norm_num [tableParams])
        (by norm_num [tableParams, Fin.sum_univ_succ]))
  · norm_num [Wu04Functional.I2]
    exact buchstabSup_eq_trunc_of_arg_ge_one_z6n4p _ _
      (by intro k; fin_cases k <;> norm_num [tableParams])
      (arg_ge_one_of_hi_sum_le_two_z6n4p _ _
        (by intro k; fin_cases k <;> norm_num [tableParams])
        (by norm_num [tableParams, Fin.sum_univ_succ]))
  · norm_num [Wu04Functional.I2]
    exact buchstabSup_eq_trunc_of_arg_ge_one_z6n4p _ _
      (by intro k; fin_cases k <;> norm_num [tableParams])
      (arg_ge_one_of_hi_sum_le_two_z6n4p _ _
        (by intro k; fin_cases k <;> norm_num [tableParams])
        (by norm_num [tableParams, Fin.sum_univ_succ]))
  · norm_num [Wu04Functional.I2]
    exact buchstabSup_eq_trunc_of_arg_ge_one_z6n4p _ _
      (by intro k; fin_cases k <;> norm_num [tableParams])
      (arg_ge_one_of_hi_sum_le_two_z6n4p _ _
        (by intro k; fin_cases k <;> norm_num [tableParams])
        (by norm_num [tableParams, Fin.sum_univ_succ]))
  · norm_num [Wu04Functional.I2]
    exact buchstabSup_eq_trunc_of_arg_ge_one_z6n4p _ _
      (by intro k; fin_cases k <;> norm_num [tableParams])
      (arg_ge_one_of_hi_sum_le_two_z6n4p _ _
        (by intro k; fin_cases k <;> norm_num [tableParams])
        (by norm_num [tableParams, Fin.sum_univ_succ]))
  · norm_num [Wu04Functional.I2]
    exact buchstabSup_eq_trunc_of_arg_ge_one_z6n4p _ _
      (by intro k; fin_cases k <;> norm_num [tableParams])
      (arg_ge_one_of_hi_sum_le_two_z6n4p _ _
        (by intro k; fin_cases k <;> norm_num [tableParams])
        (by norm_num [tableParams, Fin.sum_univ_succ]))
  · norm_num [Wu04Functional.I2]
    exact buchstabSup_eq_trunc_of_arg_ge_one_z6n4p _ _
      (by intro k; fin_cases k <;> norm_num [tableParams])
      (arg_ge_one_of_hi_sum_le_two_z6n4p _ _
        (by intro k; fin_cases k <;> norm_num [tableParams])
        (by norm_num [tableParams, Fin.sum_univ_succ]))
  · norm_num [Wu04Functional.I2]
    exact buchstabSup_eq_trunc_of_arg_ge_one_z6n4p _ _
      (by intro k; fin_cases k <;> norm_num [tableParams])
      (arg_ge_one_of_hi_sum_le_two_z6n4p _ _
        (by intro k; fin_cases k <;> norm_num [tableParams])
        (by norm_num [tableParams, Fin.sum_univ_succ]))
  · norm_num [Wu04Functional.I2]
    exact buchstabSup_eq_trunc_of_arg_ge_one_z6n4p _ _
      (by intro k; fin_cases k <;> norm_num [tableParams])
      (arg_ge_one_of_hi_sum_le_two_z6n4p _ _
        (by intro k; fin_cases k <;> norm_num [tableParams])
        (by norm_num [tableParams, Fin.sum_univ_succ]))
  · norm_num [Wu04Functional.I2]
    exact buchstabSup_eq_trunc_of_arg_ge_one_z6n4p _ _
      (by intro k; fin_cases k <;> norm_num [tableParams])
      (arg_ge_one_of_hi_sum_le_two_z6n4p _ _
        (by intro k; fin_cases k <;> norm_num [tableParams])
        (by norm_num [tableParams, Fin.sum_univ_succ]))
  · norm_num [Wu04Functional.I2]
    exact buchstabSup_eq_trunc_of_arg_ge_one_z6n4p _ _
      (by intro k; fin_cases k <;> norm_num [tableParams])
      (arg_ge_one_of_hi_sum_le_two_z6n4p _ _
        (by intro k; fin_cases k <;> norm_num [tableParams])
        (by norm_num [tableParams, Fin.sum_univ_succ]))
  · norm_num [Wu04Functional.I2]
    exact buchstabSup_eq_trunc_of_pinned_z6n4p _ _ ⟨1, by norm_num [tableParams]⟩
  · norm_num [Wu04Functional.I2]
    exact buchstabSup_eq_trunc_of_pinned_z6n4p _ _ ⟨0, by norm_num [tableParams]⟩


/-- LEAF. Row 1 scalar step. The three J integrals contribute upper bounds and the two
K integrals contribute lower bounds, so their weighted combination is at least the target
value plus two fifths of the I2 sum budget of row 1. -/
theorem leaf_table1_Psi2_scalar_row0 :
(0.015826357 : ℝ) + 2 / 5 * (70617826659731 / 885780500000000 : ℝ) ≤
      -2 / 5 * J 2 ((tableParams 0).sp - 1) - 2 / 5 * J 2 ((tableParams 0).k1 - 1) -
        1 / 5 * J 2 ((tableParams 0).k2 - 1) +
        1 / 5 * K (tableParams 0).sp (1 - 1 / (tableParams 0).s) (1 - 1 / (tableParams 0).sp) +
        1 / 5 * K (tableParams 0).k1 (1 - 1 / (tableParams 0).k3) (1 - 1 / (tableParams 0).k1) := by
  have hs := LeanLab.ChenDoubleSieve.Burst9Psi2.scalar_row0
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  norm_num [tableParams] at h1 h2 h3 h4 h5 ⊢
  linarith

/-- LEAF. Row 1 I2 sum step. The sum of the thirteen I2 terms of row 1 is at most the
rational budget implied by the thirteen upper bounds on its interval domains. -/
theorem leaf_table1_Psi2_i2sum_row0 {ω : ℝ → ℝ} (hω : IsBuchstab ω) :
    ∑ j : Fin 13, I2 ω (tableParams 0) j ≤ (70617826659731 / 885780500000000 : ℝ) := by
  sorry

/-- LEAF. Row 2 scalar step. The three J integrals contribute upper bounds and the two
K integrals contribute lower bounds, so their weighted combination is at least the target
value plus two fifths of the I2 sum budget of row 2. -/
theorem leaf_table1_Psi2_scalar_row1 :
(0.015247971 : ℝ) + 2 / 5 * (14142319035748283 / 222053833500000000 : ℝ) ≤
      -2 / 5 * J 2 ((tableParams 1).sp - 1) - 2 / 5 * J 2 ((tableParams 1).k1 - 1) -
        1 / 5 * J 2 ((tableParams 1).k2 - 1) +
        1 / 5 * K (tableParams 1).sp (1 - 1 / (tableParams 1).s) (1 - 1 / (tableParams 1).sp) +
        1 / 5 * K (tableParams 1).k1 (1 - 1 / (tableParams 1).k3) (1 - 1 / (tableParams 1).k1) := by
  have hs := LeanLab.ChenDoubleSieve.Burst9Psi2.scalar_row1
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  norm_num [tableParams] at h1 h2 h3 h4 h5 ⊢
  linarith

/-- LEAF. Row 2 I2 sum step. The sum of the thirteen I2 terms of row 2 is at most the
rational budget implied by the thirteen upper bounds on its interval domains. -/
theorem leaf_table1_Psi2_i2sum_row1 {ω : ℝ → ℝ} (hω : IsBuchstab ω) :
    ∑ j : Fin 13, I2 ω (tableParams 1) j ≤ (14142319035748283 / 222053833500000000 : ℝ) := by
  sorry

/-- LEAF. Row 3 scalar step. The three J integrals contribute upper bounds and the two
K integrals contribute lower bounds, so their weighted combination is at least the target
value plus two fifths of the I2 sum budget of row 3. -/
theorem leaf_table1_Psi2_scalar_row2 :
(0.013898757 : ℝ) + 2 / 5 * (51245049 / 1000000000 : ℝ) ≤
      -2 / 5 * J 2 ((tableParams 2).sp - 1) - 2 / 5 * J 2 ((tableParams 2).k1 - 1) -
        1 / 5 * J 2 ((tableParams 2).k2 - 1) +
        1 / 5 * K (tableParams 2).sp (1 - 1 / (tableParams 2).s) (1 - 1 / (tableParams 2).sp) +
        1 / 5 * K (tableParams 2).k1 (1 - 1 / (tableParams 2).k3) (1 - 1 / (tableParams 2).k1) := by
  have hs := LeanLab.ChenDoubleSieve.Burst9Psi2.scalar_row2
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  norm_num [tableParams] at h1 h2 h3 h4 h5 ⊢
  linarith

/-- LEAF. Row 3 I2 sum step. The sum of the thirteen I2 terms of row 3 is at most the
rational budget implied by the thirteen upper bounds on its interval domains. -/
theorem leaf_table1_Psi2_i2sum_row2 {ω : ℝ → ℝ} (hω : IsBuchstab ω) :
    ∑ j : Fin 13, I2 ω (tableParams 2) j ≤ (51245049 / 1000000000 : ℝ) := by
  sorry

/-- LEAF. Row 4 scalar step. The three J integrals contribute upper bounds and the two
K integrals contribute lower bounds, so their weighted combination is at least the target
value plus two fifths of the I2 sum budget of row 4. -/
theorem leaf_table1_Psi2_scalar_row3 :
(0.011776059 : ℝ) + 2 / 5 * (32262113 / 1000000000 : ℝ) ≤
      -2 / 5 * J 2 ((tableParams 3).sp - 1) - 2 / 5 * J 2 ((tableParams 3).k1 - 1) -
        1 / 5 * J 2 ((tableParams 3).k2 - 1) +
        1 / 5 * K (tableParams 3).sp (1 - 1 / (tableParams 3).s) (1 - 1 / (tableParams 3).sp) +
        1 / 5 * K (tableParams 3).k1 (1 - 1 / (tableParams 3).k3) (1 - 1 / (tableParams 3).k1) := by
  have hs := LeanLab.ChenDoubleSieve.Burst9Psi2.scalar_row3
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  norm_num [tableParams] at h1 h2 h3 h4 h5 ⊢
  linarith

/-- LEAF. Row 4 I2 sum step. The sum of the thirteen I2 terms of row 4 is at most the
rational budget implied by the thirteen upper bounds on its interval domains. -/
theorem leaf_table1_Psi2_i2sum_row3 {ω : ℝ → ℝ} (hω : IsBuchstab ω) :
    ∑ j : Fin 13, I2 ω (tableParams 3) j ≤ (32262113 / 1000000000 : ℝ) := by
  let W : ℝ → ℝ := fun u => if u < 1 then (0 : ℝ) else ω u
  have hW : IsBuchstab W := isBuchstab_trunc_below_one_z6n4p hω
  have hzW : ZeroBelowOne W := by intro u hu; simp [W, hu]
  have hsum := LeanLab.ChenDoubleSieve.Burst9Psi2.I2_sum_row3 hW hzW
  rw [i2_row3_eq_trunc_z6n4p (ω := ω)]
  simpa [W] using hsum

/-- Assembly. Unfolding Psi2, the scalar estimate and the I2 sum estimate of each row
give the row inequality by linear arithmetic, and the four rows cover the index type. -/
theorem table1_Psi2_split {ω : ℝ → ℝ} (hω : IsBuchstab ω) :
    ∀ i : Fin 4, tablePsi ⟨i.val, by omega⟩ ≤ Psi2 ω (tableParams i) := by
  have hS0 := leaf_table1_Psi2_scalar_row0
  have hS1 := leaf_table1_Psi2_scalar_row1
  have hS2 := leaf_table1_Psi2_scalar_row2
  have hS3 := leaf_table1_Psi2_scalar_row3
  have hI0 := leaf_table1_Psi2_i2sum_row0 hω
  have hI1 := leaf_table1_Psi2_i2sum_row1 hω
  have hI2 := leaf_table1_Psi2_i2sum_row2 hω
  have hI3 := leaf_table1_Psi2_i2sum_row3 hω
  intro i
  fin_cases i
  · norm_num [tablePsi]
    unfold Psi2
    linarith
  · norm_num [tablePsi]
    unfold Psi2
    linarith
  · norm_num [tablePsi]
    unfold Psi2
    linarith
  · norm_num [tablePsi]
    unfold Psi2
    linarith



end LeanLab.ChenDoubleSieve.Burst4Split

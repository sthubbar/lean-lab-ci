/-
Pintz 2018 pages 28 to 32, displays 9.2 and 9.13 to 9.16.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.LPZ2007.TruncationCoefficients839

namespace LeanLab.LPZ2007

open Finset Real

open MeasureTheory in
/-- The product of two primitive models is controlled by the two sums of
conductor-width norms. -/
theorem eq25_mixed_model_energy839 :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : ℕ} (r : Fin (K + 1) → ℕ)
      (χ : (i : Fin (K + 1)) → DirichletCharacter ℂ (r i))
      (u v : Fin (K + 1) → ℝ → ℂ) (X P : ℝ) (n : ℕ),
      0 < X → 0 ≤ P → 0 < n → Even n →
      (∀ i, 0 < r i) → (∀ i, (χ i).IsPrimitive) →
      (∀ i, Continuous (u i)) → (∀ i, Continuous (v i)) →
      let U t α := ∑ i, Aw i * eq25CellCoefficient836 t (χ i) * u i (α - (t.2 : ℝ) / (t.1 + 1))
      let V t α := ∑ i, Aw i * eq25CellCoefficient836 t (χ i) * v i (α - (t.2 : ℝ) / (t.1 + 1))
      let E (f : Fin (K + 1) → ℝ → ℂ) :=
        ∑ i, √(∫ η in -(P / (X * r i))..(P / (X * r i)), ‖f i η‖ ^ 2)
      ‖∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, U t α * V t α * e (-(n * α))‖ ≤
        C * sing n * (E u * E v) := by
  obtain ⟨C, hC, hpair⟩ := eq25_short_pair_l2_bound839
  refine ⟨C, hC, ?_⟩
  intro K r χ u v X P n hX hP hn heven hr hχ hu hv U V E
  let term (t : ℕ × ℕ) (i j : Fin (K + 1)) (α : ℝ) :=
    eq25CellCoefficient836 t (χ i) * u i (α - (t.2 : ℝ) / (t.1 + 1)) *
    (eq25CellCoefficient836 t (χ j) * v j (α - (t.2 : ℝ) / (t.1 + 1))) * e (-(n * α))
  have hcont (t : ℕ × ℕ) (i j : Fin (K + 1)) :
      Continuous (fun α => (Aw i * Aw j) * term t i j α) := by
    unfold term e
    fun_prop (disch := first | exact hu _ | exact hv _)
  have hexpand (t : ℕ × ℕ) (α : ℝ) :
      U t α * V t α * e (-(n * α)) = ∑ i, ∑ j, (Aw i * Aw j) * term t i j α := by
    simp only [U, V, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      dsimp [term]
      ring
  have hpairs :
      (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, U t α * V t α * e (-(n * α))) =
      ∑ i, ∑ j, (Aw i * Aw j) * eq25ShortPair836 (χ i) (χ j) X P n (u i) (v j) := by
    calc
      _ = ∑ t ∈ eq25ArcIndices P, ∑ i, ∑ j, (Aw i * Aw j) *
          ∫ α in eq25ArcCell X P t, term t i j α := by
        apply sum_congr rfl
        intro t _
        simp_rw [hexpand]
        rw [integral_finsetSum]
        · apply sum_congr rfl
          intro i _
          rw [integral_finsetSum]
          · simp only [integral_const_mul]
          · exact fun j _ => (hcont t i j).integrableOn_Icc
        · exact fun i _ => (continuous_finsetSum _ fun j _ => hcont t i j).integrableOn_Icc
      _ = _ := by
        rw [Finset.sum_comm]
        apply sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        apply sum_congr rfl
        intro j _
        rw [← Finset.mul_sum]
        rfl
  let eu (i : Fin (K + 1)) := √(∫ η in -(P / (X * r i))..(P / (X * r i)), ‖u i η‖ ^ 2)
  let ev (i : Fin (K + 1)) := √(∫ η in -(P / (X * r i))..(P / (X * r i)), ‖v i η‖ ^ 2)
  have hAw (i : Fin (K + 1)) : ‖Aw i‖ = 1 := by unfold Aw; split_ifs <;> simp
  rw [hpairs]
  calc
    _ ≤ ∑ i, ∑ j, ‖Aw i * Aw j * eq25ShortPair836 (χ i) (χ j) X P n (u i) (v j)‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun i _ => norm_sum_le ..)
    _ ≤ ∑ i, ∑ j, C * sing n * (eu i * ev j) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      simpa only [norm_mul, hAw, one_mul] using
        hpair (χ i) (χ j) (hr i) (hr j) (hχ i) (hχ j) hn heven hX hP (u i) (v j) (hu i) (hv j)
    _ = ∑ i, ((C * sing n) * eu i) * (∑ j, ev j) := by
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      exact sum_congr rfl (fun j _ => by ring)
    _ = _ := by
      change _ = C * sing n * ((∑ i, eu i) * (∑ j, ev j))
      rw [← sum_mul, ← mul_sum]
      ring


open MeasureTheory in
/-- A decaying norm sum for the discarded near-line rows gives the same
decay for the difference of the two squared models. -/
theorem eq25_near_model_exp_error839 :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : ℕ} (r : Fin (K + 1) → ℕ)
      (χ : (i : Fin (K + 1)) → DirichletCharacter ℂ (r i))
      (u v : Fin (K + 1) → ℝ → ℂ) (X P : ℝ) (n : ℕ),
      0 < X → 0 ≤ P → 0 < n → Even n →
      (∀ i, 0 < r i) → (∀ i, (χ i).IsPrimitive) →
      (∀ i, Continuous (u i)) → (∀ i, Continuous (v i)) →
      ∀ A B c H : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ c → 0 ≤ H →
      let U t α := ∑ i, Aw i * eq25CellCoefficient836 t (χ i) * u i (α - (t.2 : ℝ) / (t.1 + 1))
      let V t α := ∑ i, Aw i * eq25CellCoefficient836 t (χ i) * v i (α - (t.2 : ℝ) / (t.1 + 1))
      let E (f : Fin (K + 1) → ℝ → ℂ) :=
        ∑ i, √(∫ η in -(P / (X * r i))..(P / (X * r i)), ‖f i η‖ ^ 2)
      E u ≤ A * √X * Real.exp (-c * H) → E v ≤ B * √X →
      ‖(∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, (V t α + U t α) ^ 2 * e (-(n * α))) -
        ∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, (V t α) ^ 2 * e (-(n * α))‖ ≤
        C * sing n * (A * (A + 2 * B) * X * Real.exp (-c * H)) := by
  obtain ⟨C, hC, hmix⟩ := eq25_mixed_model_energy839
  refine ⟨C, hC, ?_⟩
  intro K r χ u v X P n hX hP hn heven hr hχ hu hv A B c H hA hB hc hH U V E hNearMass hKeepMass
  let block (f g : ℕ × ℕ → ℝ → ℂ) :=
    ∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, f t α * g t α * e (-(n * α))
  have hU (t : ℕ × ℕ) : Continuous (U t) := by dsimp [U]; fun_prop (disch := exact hu _)
  have hV (t : ℕ × ℕ) : Continuous (V t) := by dsimp [V]; fun_prop (disch := exact hv _)
  have hexpand :
      (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, (V t α + U t α) ^ 2 * e (-(n * α))) =
        block V V + (2 * block U V + block U U) := by
    dsimp only [block]
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    let f (a : ℝ) := V t a * V t a * e (-(n * a))
    let g (a : ℝ) := U t a * V t a * e (-(n * a))
    let h (a : ℝ) := U t a * U t a * e (-(n * a))
    have hf : Continuous f := by unfold f e; fun_prop
    have hg : Continuous g := by unfold g e; fun_prop
    have hh : Continuous h := by unfold h e; fun_prop
    change _ = (∫ α in eq25ArcCell X P t, f α) +
      (2 * (∫ α in eq25ArcCell X P t, g α) + ∫ α in eq25ArcCell X P t, h α)
    let μ := volume.restrict (eq25ArcCell X P t)
    have hfI : Integrable f μ := hf.integrableOn_Icc
    have hgI : Integrable (fun α => (2 : ℂ) * g α) μ := (hg.const_mul _).integrableOn_Icc
    have hhI : Integrable h μ := hh.integrableOn_Icc
    have hghI : Integrable (fun a => (2 : ℂ) * g a + h a) μ := hgI.add hhI
    rw [← integral_const_mul, ← integral_add hgI hhI, ← integral_add hfI hghI]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun α => by dsimp [f, g, h]; ring
  rw [hexpand]
  simp only [pow_two]
  change ‖block V V + (2 * block U V + block U U) - block V V‖ ≤ _
  rw [add_sub_cancel_left]
  have hη0 : 0 < Real.exp (-c * H) := Real.exp_pos _
  have hη : Real.exp (-c * H) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hc hH])
  have hEu : 0 ≤ E u := sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hEv : 0 ≤ E v := sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hS := Lemma62Port.sing_nonneg' n
  have hUU : ‖block U U‖ ≤ C * sing n * (E u * E u) :=
    hmix r χ u u X P n hX hP hn heven hr hχ hu hu
  have hUV : ‖block U V‖ ≤ C * sing n * (E u * E v) :=
    hmix r χ u v X P n hX hP hn heven hr hχ hu hv
  calc
    _ ≤ 2 * ‖block U V‖ + ‖block U U‖ := by
      simpa only [norm_mul, Complex.norm_two] using norm_add_le ((2 : ℂ) * block U V) (block U U)
    _ ≤ 2 * (C * sing n * (E u * E v)) + C * sing n * (E u * E u) := by gcongr
    _ ≤ 2 * (C * sing n * ((A * √X * Real.exp (-c * H)) * (B * √X))) +
        C * sing n * ((A * √X * Real.exp (-c * H)) * (A * √X)) := by
      have hsmall : E u ≤ A * √X :=
        hNearMass.trans (mul_le_of_le_one_right (by positivity) hη)
      gcongr
    _ = _ := by
      ring_nf
      rw [show (√X) ^ 2 = X from Real.sq_sqrt hX.le]
      ring

end LeanLab.LPZ2007

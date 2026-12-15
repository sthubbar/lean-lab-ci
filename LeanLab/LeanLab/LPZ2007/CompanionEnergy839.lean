/-
Pintz 2018 pages 16 and 27 and 28, displays 6.1 and 8.25 to 8.28.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.LPZ2007.SPLIT_Eq25_major_to_R3

namespace LeanLab.LPZ2007

open Finset MeasureTheory Real
open scoped ArithmeticFunction.vonMangoldt

/-- On the original disjoint cells, the companion energy is bounded
by the prime sum energy and the residual energy. -/
theorem eq25_companion_energy_of_residual839 {X : ℕ} (hX : 1 ≤ X) {P Y : ℝ}
    (hP : 0 < P) (hPX : P ≤ X) (hsep : 2 * P ^ 2 < X) (hcut : P ≤ Y)
    (g : ℕ × ℕ → ℝ → ℂ) (hg : ∀ t, Continuous (g t)) :
    let f := fun (t : ℕ × ℕ) (α : ℝ) =>
      eq25PrimitivePrimeArc (t.1 + 1) t.2 X Y (α - (t.2 : ℝ) / (t.1 + 1))
    (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖f t α + g t α‖ ^ 2) ≤
      144 * X * log X + 2 *
        (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖f t α - g t α‖ ^ 2) := by
  intro f
  classical
  have hX0 : 0 < (X : ℝ) := by exact_mod_cast zero_lt_one.trans_le hX
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  let w (m : ℕ) : ℂ := ((if m.Prime ∧ Y < m then Λ m else 0 : ℝ) : ℂ)
  let F (α : ℝ) := ∑ m ∈ range (X + 1), w m * e (m * α)
  have hF : Continuous F := by unfold F e; fun_prop
  have heq (t : ℕ × ℕ) (ht : t ∈ eq25ArcIndices P) (α : ℝ) : f t α = F α := by
    have hden := mem_range.mp (mem_product.mp (mem_filter.mp ht).1).1
    have htP : ((t.1 + 1 : ℕ) : ℝ) ≤ P :=
      (show ((t.1 + 1 : ℕ) : ℝ) ≤ ⌊P⌋₊ by exact_mod_cast (show t.1 + 1 ≤ ⌊P⌋₊ by omega)).trans
        (Nat.floor_le hP.le)
    have hp := eq25_prime_arc_dissection (t.1 + 1) t.2 X Y
      (α - (t.2 : ℝ) / (t.1 + 1)) (htP.trans hcut)
    push_cast at hp
    rw [add_sub_cancel] at hp
    exact hp.symm
  have hPrime : (∑ t ∈ eq25ArcIndices P,
      ∫ α in eq25ArcCell X P t, ‖f t α‖ ^ 2) ≤ 18 * X * log X := by
    have hcont : Continuous (fun α => ‖F α‖ ^ 2) := hF.norm.pow 2
    calc
      _ = ∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖F α‖ ^ 2 := by
        apply sum_congr rfl
        intro t ht
        exact setIntegral_congr_fun measurableSet_Icc (fun α _ => by rw [heq t ht α])
      _ = ∫ α in majorArcs X P, ‖F α‖ ^ 2 := by
        rw [eq25_major_arcs_cells hX0 hP, integral_biUnion_finset (s := eq25ArcCell X P)
          (μ := volume) _ (fun _ _ => measurableSet_Icc) (eq25_major_cells_disjoint hX0 hP hsep)
          (fun _ _ => hcont.integrableOn_Icc)]
      _ ≤ ∫ α in Set.Icc (-1 : ℝ) 2, ‖F α‖ ^ 2 :=
        setIntegral_mono_set hcont.integrableOn_Icc
          (.of_forall fun _ => sq_nonneg _) (eq25_arc_enclosure hP hPX).eventuallyLE
      _ = 3 * ∑ m ∈ range (X + 1), ‖w m‖ ^ 2 := eq25_enclosure_energy X w
      _ ≤ 3 * ∑ m ∈ range (X + 1), Λ m ^ 2 := by
        apply mul_le_mul_of_nonneg_left (sum_le_sum fun m _ => ?_) (by norm_num)
        unfold w
        split_ifs <;> simp [Complex.norm_real, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      _ ≤ _ := by
        have hvm := MinorBessel.sum_vonMangoldt_sq_le hX1
        rw [Nat.floor_natCast] at hvm
        have h4 : log 4 ≤ 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
          norm_num only [Nat.cast_ofNat]
          linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        refine mul_le_mul_of_nonneg_left hvm (by norm_num) |>.trans ?_
        calc
          _ ≤ 3 * ((2 + 4) * X * log X) := by gcongr
          _ = _ := by ring
  have hcell (t : ℕ × ℕ) (ht : t ∈ eq25ArcIndices P) :
      (∫ α in eq25ArcCell X P t, ‖f t α + g t α‖ ^ 2) ≤
        8 * (∫ α in eq25ArcCell X P t, ‖f t α‖ ^ 2) +
          2 * (∫ α in eq25ArcCell X P t, ‖f t α - g t α‖ ^ 2) := by
    have hfun : f t = F := funext (heq t ht)
    have hf : Continuous (f t) := hfun.symm ▸ hF
    have h1 : Continuous (fun α => 8 * ‖f t α‖ ^ 2) := continuous_const.mul (hf.norm.pow 2)
    have h2 : Continuous (fun α => 2 * ‖f t α - g t α‖ ^ 2) :=
      continuous_const.mul ((hf.sub (hg t)).norm.pow 2)
    have hi1 : IntegrableOn (fun α => 8 * ‖f t α‖ ^ 2) (eq25ArcCell X P t) := h1.integrableOn_Icc
    have hi2 : IntegrableOn (fun α => 2 * ‖f t α - g t α‖ ^ 2) (eq25ArcCell X P t) := h2.integrableOn_Icc
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi1 hi2]
    apply setIntegral_mono_on ((hf.add (hg t)).norm.pow 2).integrableOn_Icc
      (h1.add h2).integrableOn_Icc measurableSet_Icc
    intro α _
    change ‖f t α + g t α‖ ^ 2 ≤ 8 * ‖f t α‖ ^ 2 + 2 * ‖f t α - g t α‖ ^ 2
    have hnorm : ‖f t α + g t α‖ ≤ 2 * ‖f t α‖ + ‖f t α - g t α‖ := by
      rw [show f t α + g t α = (2 : ℂ) * f t α - (f t α - g t α) by ring]
      simpa [norm_mul] using norm_sub_le ((2 : ℂ) * f t α) (f t α - g t α)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    nlinarith only [hsq, sq_nonneg (2 * ‖f t α‖ - ‖f t α - g t α‖)]
  calc
    _ ≤ ∑ t ∈ eq25ArcIndices P, (8 * (∫ α in eq25ArcCell X P t, ‖f t α‖ ^ 2) +
          2 * (∫ α in eq25ArcCell X P t, ‖f t α - g t α‖ ^ 2)) := sum_le_sum hcell
    _ = 8 * (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖f t α‖ ^ 2) +
        2 * (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖f t α - g t α‖ ^ 2) := by
      simp only [sum_add_distrib, mul_sum]
    _ ≤ _ := by linarith only [hPrime]

end LeanLab.LPZ2007

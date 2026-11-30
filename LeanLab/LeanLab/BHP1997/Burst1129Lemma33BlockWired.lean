/-
P0069 Baker Harman Pintz 1997, pages 12 and 48, read from papers/P0069-original.pdf.
Burst burst-20261129, unit S2-05d, the wiring of Lemma 33 on one block.

The chain on the stack for kept52_lemma33_block of Prep1122KeptWellspacedSplit52.lean is
block from the R and P1 LEAFs, each of those from its centred LEAF, and each centred LEAF
proved from Theorem 4 in Burst1129Lemma33RFromThm4.lean. The assemblies call the sorry LEAFs
by name, so their axiom lists show sorryAx. This file restates the two intermediate assemblies
with the LEAF statements as explicit hypotheses, the proof bodies copied unchanged, and
composes them with the two proved twins. The result kept52_lemma33_block_proved has the exact
statement of kept52_lemma33_block and no sorry in its axiom list.

It is CONDITIONAL on Theorem 4 of page 12, cited, taken as the hypothesis Thm4.Theorem4Paper
that is already in the statement of the unit. The sorry in the existing file
Prep1122KeptWellspacedSplit52.lean stays until a later unit rewires imports.

New file, no new definition, no existing statement changed, no sorry. AI wrote the Lean code.
Goldbach is open.
-/
import LeanLab.BHP1997.Burst1129Lemma33RFromThm4

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- P0069 page 48, "if t is in [T, T + T2]": the statement of kept52_lemma33_R from the
statement of its centred form taken as a hypothesis, by the move of the block to the origin.
The proof is that of kept52_lemma33_R_of_centred with the LEAF call replaced by the
hypothesis. PROVED, no sorry. -/
theorem kept52_lemma33_R_of_centred_hyp (hRc : type_of% @kept52_lemma33_R_centred) :
    type_of% @kept52_lemma33_R := by
  intro h4 ε hε hε8 B c₁ c₂ hc₁ hc₂ K A hA
  obtain ⟨C, hC⟩ := hRc h4 hε hε8 B c₁ c₂ hc₁ hc₂ K A hA
  refine ⟨C, ?_⟩
  intro x hx q hq hqQ a b hab hlen S hS hsp β₁ β₂ h1 h2 h3 h5 eL eM eN hL hM hN h32
  obtain ⟨T0, hT0⟩ : ∃ T0 : ℝ, T0 = (a + b) / 2 := ⟨_, rfl⟩
  have key := hC x hx q hq hqQ ((b - a) / 2) (by linarith) (by linarith)
    (S.image (fun t => t - T0)) (shift_image_abs hS hT0) (shift_image_spaced T0 hsp)
    β₁ β₂ h1 h2 h3 h5
    (fun n => eL n * (n : ℂ) ^ (-((T0 : ℂ) * I))) (fun n => eM n * (n : ℂ) ^ (-((T0 : ℂ) * I)))
    (fun n => eN n * (n : ℂ) ^ (-((T0 : ℂ) * I)))
    (kept52_coeffBound_shift hL T0) (kept52_coeffBound_shift hM T0)
    (kept52_coeffBound_shift hN T0)
    (fun A' hA' s hs => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      rw [← kept52_dirPoly_shift eM, sub_add_cancel]
      exact h32 A' hA' t ht)
  rw [shift_sum] at key
  exact key

/-- P0069 page 48, "if t is in [T, T + T2]": the statement of kept52_lemma33_P1 from the
statement of its centred form taken as a hypothesis, by the move of the block to the origin.
The proof is that of kept52_lemma33_P1_of_centred with the LEAF call replaced by the
hypothesis. PROVED, no sorry. -/
theorem kept52_lemma33_P1_of_centred_hyp (hPc : type_of% @kept52_lemma33_P1_centred) :
    type_of% @kept52_lemma33_P1 := by
  intro h4 ε hε hε8 B c₁ c₂ hc₁ hc₂ K A hA
  obtain ⟨C, hC⟩ := hPc h4 hε hε8 B c₁ c₂ hc₁ hc₂ K A hA
  refine ⟨C, ?_⟩
  intro x hx q hq hqQ a b hab hlen S hS hsp β₁ β₂ h1 h2 h3 eL eM eN hL hM hN h32
  obtain ⟨T0, hT0⟩ : ∃ T0 : ℝ, T0 = (a + b) / 2 := ⟨_, rfl⟩
  have key := hC x hx q hq hqQ ((b - a) / 2) (by linarith) (by linarith)
    (S.image (fun t => t - T0)) (shift_image_abs hS hT0) (shift_image_spaced T0 hsp)
    β₁ β₂ h1 h2 h3
    (fun n => eL n * (n : ℂ) ^ (-((T0 : ℂ) * I))) (fun n => eM n * (n : ℂ) ^ (-((T0 : ℂ) * I)))
    (fun n => eN n * (n : ℂ) ^ (-((T0 : ℂ) * I)))
    (kept52_coeffBound_shift hL T0) (kept52_coeffBound_shift hM T0)
    (kept52_coeffBound_shift hN T0)
    (fun A' hA' s hs => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      rw [← kept52_dirPoly_shift eN, sub_add_cancel]
      exact h32 A' hA' t ht)
  rw [shift_sum] at key
  exact key

/-- P0069 page 48, Lemma 33 on one block: the statement of kept52_lemma33_block from the
statements of kept52_lemma33_R and kept52_lemma33_P1 taken as hypotheses. R and P1 directly,
P2 from P1 by the change of variable beta1 to 1 - beta1 - beta2. The proof is that of
kept52_lemma33_block_of_leaves with the LEAF calls replaced by the hypotheses. PROVED,
no sorry. -/
theorem kept52_lemma33_block_of_hyp (hRl : type_of% @kept52_lemma33_R)
    (hPl : type_of% @kept52_lemma33_P1) : type_of% @kept52_lemma33_block := by
  intro h4 ε hε hε8 B c₁ c₂ hc₁ hc₂ K A hA
  obtain ⟨CR, hR⟩ := hRl h4 hε hε8 B c₁ c₂ hc₁ hc₂ K A hA
  obtain ⟨CP, hP⟩ := hPl h4 hε hε8 B c₁ c₂ hc₁ hc₂ K A hA
  refine ⟨max (max CR CP) 1, ?_⟩
  intro x hx q hq hqQ a b hab hlen S hS hsp β₁ β₂ hreg eL eM eN hL hM hN h32M h32N
  have hxR : CR ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxP : CP ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hpos : 0 ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  have hmono : ∀ C' : ℝ, C' ≤ max (max CR CP) 1 →
      C' * x ^ (11 / 20 + ε) * Real.log x ^ (-A) ≤
        max (max CR CP) 1 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    intro C' hC'
    have := mul_le_mul_of_nonneg_right hC' hpos
    linarith
  have hCR : CR ≤ max (max CR CP) 1 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCP : CP ≤ max (max CR CP) 1 := le_trans (le_max_right _ _) (le_max_left _ _)
  obtain ⟨hnm, hm, hn1, hn2, hcase⟩ := hreg
  rcases hcase with ⟨h1, h2⟩ | h | h
  · exact le_trans (hR x hxR q hq hqQ a b hab hlen S hS hsp β₁ β₂ hnm hn1 h1 h2
      eL eM eN hL hM hN h32M) (hmono CR hCR)
  · exact le_trans (hP x hxP q hq hqQ a b hab hlen S hS hsp β₁ β₂ hn1 hn2 h
      eL eM eN hL hM hN h32N) (hmono CP hCP)
  · have habs : |4*(1 - β₁ - β₂)+3*β₂-2| ≤ 2*(1/16-1/10^5)-ε := by
      have e : 4*(1 - β₁ - β₂)+3*β₂-2 = -(4*β₁+β₂-2) := by ring
      rw [e, abs_neg]
      exact h
    have key := hP x hxP q hq hqQ a b hab hlen S hS hsp (1 - β₁ - β₂) β₂ hn1 hn2 habs
      eM eL eN hM hL hN h32N
    have e : 1 - (1 - β₁ - β₂) - β₂ = β₁ := by ring
    rw [e] at key
    refine le_trans (le_of_eq ?_) (le_trans key (hmono CP hCP))
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [mul_comm (Thm4.dirPoly eL _ _ _ _ _) (Thm4.dirPoly eM _ _ _ _ _)]

/-- P0069 page 48, Lemma 33 on one block, for (beta1, beta2) in R, P1 or P2: the exact
statement of the unit kept52_lemma33_block of Prep1122KeptWellspacedSplit52, with no sorry in
its axiom list. Composed from kept52_lemma33_R_centred_of_leaves and
kept52_lemma33_P1_centred_of_leaves, the two applications of Theorem 4, through the move of
the block and the split by region. CONDITIONAL on Theorem 4 of page 12, cited, which is the
hypothesis Thm4.Theorem4Paper in the statement. -/
theorem kept52_lemma33_block_proved : type_of% @kept52_lemma33_block :=
  kept52_lemma33_block_of_hyp
    (kept52_lemma33_R_of_centred_hyp @kept52_lemma33_R_centred_of_leaves)
    (kept52_lemma33_P1_of_centred_hyp @kept52_lemma33_P1_centred_of_leaves)

#print axioms kept52_lemma33_block_proved

end LeanLab.BHP1997.DecompC165d

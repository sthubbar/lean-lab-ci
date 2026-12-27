/-
P0069 Baker Harman Pintz 1997, pages 11, 48, 50 and 53, read from papers/P0069-original.pdf.
Burst burst-20261129, unit S2-04 on the LEAF kept52_box_reduce of
Prep1122KeptWellspacedSplit52.lean.

That LEAF is the reduction on page 53 of the kept part of k_m to products LMN to which Lemma 33
applies. This file splits it once:
1. kept52_box_decomp, LEAF, HARD: the cutting of the kept part of k_m into boxes. On the
   well-spaced set S the kept polynomial equals a sum over at most L^D inner boxes of products
   LMN with (beta1, beta2) in R, P1 or P2, coefficients with (3.1), M and N with (3.2) by
   Lemma 5, plus a remainder from the boundary boxes whose mean square is small by Lemma 1.
   On an inner box the region test of upperPrimeCovered is constant and psi(n4, p3) is replaced
   by psi(n4, P3) at the box corner. The remainder E collects the boxes that meet the edge of
   J, the edge of the region, the diagonals p3 < p2 < p1 or the cut of psi.
2. box_cauchy, PROVED: Cauchy Schwarz over the boxes.
kept52_box_reduce_of_leaves has the exact statement of kept52_box_reduce and is PROVED from the
LEAF: Lemma 33 is applied to every inner box with A + 2D in place of A, and the number of boxes,
a power of L, is absorbed.

New file, no new definition, no existing statement changed. AI wrote the Lean code.
Goldbach is open.
-/
import LeanLab.BHP1997.Prep1122KeptWellspacedSplit52
import LeanLab.BHP1997.Burst1129BoxDecompAux3_z4m8

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- P0069 page 53 with page 50, "Cauchy Schwarz over the boxes": if a quantity is a sum over a
finite set J of terms P j plus a remainder E, then its mean square over S is at most
2 |J|^2 times the largest mean square of a P j plus twice the mean square of E. PROVED. -/
theorem box_cauchy {ι : Type*} (S : Finset ℝ) (J : Finset ι) (P : ι → ℝ → ℂ) (E : ℝ → ℂ)
    {R R₀ W : ℝ} (hW : (J.card : ℝ) ≤ W) (hR : 0 ≤ R)
    (hP : ∀ j ∈ J, ∑ t ∈ S, ‖P j t‖ ^ 2 ≤ R) (hE : ∑ t ∈ S, ‖E t‖ ^ 2 ≤ R₀) :
    ∑ t ∈ S, ‖∑ j ∈ J, P j t + E t‖ ^ 2 ≤ 2 * (W * W * R) + 2 * R₀ := by
  have hpt : ∀ t ∈ S, ‖∑ j ∈ J, P j t + E t‖ ^ 2 ≤
      2 * ((J.card : ℝ) * ∑ j ∈ J, ‖P j t‖ ^ 2) + 2 * ‖E t‖ ^ 2 := by
    intro t _
    have h1 : ‖∑ j ∈ J, P j t + E t‖ ≤ ‖∑ j ∈ J, P j t‖ + ‖E t‖ := norm_add_le _ _
    have h2 : ‖∑ j ∈ J, P j t‖ ≤ ∑ j ∈ J, ‖P j t‖ := norm_sum_le _ _
    have h3 : (∑ j ∈ J, ‖P j t‖) ^ 2 ≤ (J.card : ℝ) * ∑ j ∈ J, ‖P j t‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have h4 : ‖∑ j ∈ J, P j t‖ ^ 2 ≤ (∑ j ∈ J, ‖P j t‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h5 : ‖∑ j ∈ J, P j t + E t‖ ^ 2 ≤ (‖∑ j ∈ J, P j t‖ + ‖E t‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖∑ j ∈ J, P j t‖ - ‖E t‖)]
  have hW0 : 0 ≤ (J.card : ℝ) := Nat.cast_nonneg _
  have hsw : ∑ t ∈ S, ∑ j ∈ J, ‖P j t‖ ^ 2 ≤ (J.card : ℝ) * R := by
    rw [Finset.sum_comm]
    calc ∑ j ∈ J, ∑ t ∈ S, ‖P j t‖ ^ 2 ≤ ∑ _j ∈ J, R := Finset.sum_le_sum hP
      _ = (J.card : ℝ) * R := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsplit : ∑ t ∈ S, (2 * ((J.card : ℝ) * ∑ j ∈ J, ‖P j t‖ ^ 2) + 2 * ‖E t‖ ^ 2) =
      2 * ((J.card : ℝ) * ∑ t ∈ S, ∑ j ∈ J, ‖P j t‖ ^ 2) + 2 * ∑ t ∈ S, ‖E t‖ ^ 2 := by
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum, Finset.mul_sum]
    · rw [Finset.mul_sum]
  have hcc : (J.card : ℝ) * (J.card : ℝ) ≤ W * W := mul_le_mul hW hW hW0 (hW0.trans hW)
  have h6 : (J.card : ℝ) * ((J.card : ℝ) * R) ≤ W * W * R := by
    have := mul_le_mul_of_nonneg_right hcc hR
    linarith
  have h7 : (J.card : ℝ) * ∑ t ∈ S, ∑ j ∈ J, ‖P j t‖ ^ 2 ≤
      (J.card : ℝ) * ((J.card : ℝ) * R) := mul_le_mul_of_nonneg_left hsw hW0
  calc ∑ t ∈ S, ‖∑ j ∈ J, P j t + E t‖ ^ 2
      ≤ ∑ t ∈ S, (2 * ((J.card : ℝ) * ∑ j ∈ J, ‖P j t‖ ^ 2) + 2 * ‖E t‖ ^ 2) :=
        Finset.sum_le_sum hpt
    _ = 2 * ((J.card : ℝ) * ∑ t ∈ S, ∑ j ∈ J, ‖P j t‖ ^ 2) + 2 * ∑ t ∈ S, ‖E t‖ ^ 2 := hsplit
    _ ≤ 2 * (W * W * R) + 2 * R₀ := by linarith

/-- LEAF: P0069 page 53, "the terms of k_m for which Lemma 33 applies to some arrangement of the
variables", with the proof of Lemma 34 on page 50. The kept part of k_m is cut into boxes for
p1, p2, p3 and n4 of ratio 1 + L^(-A''). An inner box is a product LMN with (beta1, beta2) in R,
P1 or P2, coefficients with (3.1), and M and N with (3.2) by Lemma 5 for T0 <= |t| <= Y. The
boxes at the edges form the remainder E, with small mean square over S by Lemma 1, display 3.3.
There are at most L^D inner boxes. Lemma 5 and Lemma 1 enter as H5 and H1, as in
kept52_box_reduce. Details in the file header and the notes. HARD. -/
theorem kept52_box_decomp {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (H5 : ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P → P ≤ x ^ (11 / 20 + ε) →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤
          K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A'))
    (H1 : ∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ < c₂ → ∃ C : ℝ, ∀ x T F : ℝ, ∀ q : ℕ,
      2 ≤ x → 1 ≤ q → (q : ℝ) ≤ x → 2 ≤ T → T ≤ x → 1 ≤ F → F ≤ x →
      ∀ S : Finset ℝ, (∀ t ∈ S, |t| ≤ T) → (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
      ∀ a : ℕ → ℂ,
        ∑ t ∈ S, ‖Thm4.dirPoly a c₁ c₂ F (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ^ 2 ≤
          C * Real.log x * ((q : ℝ) * T + F) *
            ∑ n ∈ (Finset.range (⌊c₂ * F⌋₊ + 1)).filter
                (fun n : ℕ => c₁ * F < n ∧ (n : ℝ) < c₂ * F), ‖a n‖ ^ 2 / n) :
    ∀ A : ℝ, 0 < A → ∃ D B c₁ c₂ : ℝ, ∃ K : ℝ → ℝ, ∃ C₀ : ℝ, 0 ≤ D ∧ 0 < c₁ ∧ c₁ < c₂ ∧
      ∀ x : ℝ, C₀ ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ a b : ℝ, a ≤ b → b - a ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      ((Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ a ∧ b ≤ x ^ (11 / 20 + ε)) ∨
        (-x ^ (11 / 20 + ε) ≤ a ∧ b ≤ -Real.exp (Real.log x ^ (1 / 3 : ℝ)))) →
      ∀ S : Finset ℝ, (∀ t ∈ S, a ≤ t ∧ t ≤ b) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
      ∃ (J : Finset ℕ) (β₁ β₂ : ℕ → ℝ) (eL eM eN : ℕ → ℕ → ℂ) (E : ℝ → ℂ),
        (J.card : ℝ) ≤ Real.log x ^ D ∧
        (∀ j ∈ J, upperPairRegion ε (β₁ j) (β₂ j) ∧
          Thm4.CoeffBound (eL j) B ∧ Thm4.CoeffBound (eM j) B ∧ Thm4.CoeffBound (eN j) B ∧
          (∀ A' : ℝ, 0 < A' → ∀ t ∈ S,
            ‖Thm4.dirPoly (eM j) c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₁ j)
                (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ≤
              K A' * ((x ^ (11 / 20 + ε)) ^ β₁ j) ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) ∧
          (∀ A' : ℝ, 0 < A' → ∀ t ∈ S,
            ‖Thm4.dirPoly (eN j) c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₂ j)
                (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ≤
              K A' * ((x ^ (11 / 20 + ε)) ^ β₂ j) ^ (1 / 2 : ℝ) * Real.log x ^ (-A'))) ∧
        (∀ t ∈ S,
          (∑ m ∈ rightInterval ε x, (upperKept ε (x ^ (11 / 20 + ε)) m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
          ∑ j ∈ J, Thm4.dirPoly (eL j) c₁ c₂ ((x ^ (11 / 20 + ε)) ^ (1 - β₁ j - β₂ j))
                (1 : DirichletCharacter ℂ q) (Thm4.half t) *
              Thm4.dirPoly (eM j) c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₁ j)
                (1 : DirichletCharacter ℂ q) (Thm4.half t) *
              Thm4.dirPoly (eN j) c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₂ j)
                (1 : DirichletCharacter ℂ q) (Thm4.half t) + E t) ∧
        ∑ t ∈ S, ‖E t‖ ^ 2 ≤ C₀ * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  exact kept52_box_decomp_core_z4m8 hε hε8 H5 H1

/-- P0069 page 53 with pages 48 and 50: the exact statement of the LEAF kept52_box_reduce of
Prep1122KeptWellspacedSplit52, from the LEAF kept52_box_decomp. Lemma 33, the hypothesis H33, is
applied to every inner box with A + 2D in place of A, then box_cauchy sums the boxes and the
number of boxes, at most L^D, is absorbed: L^D L^D L^(-A - 2D) = L^(-A). PROVED from that LEAF,
so CONDITIONAL on it. -/
theorem kept52_box_reduce_of_leaves {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (H33 : ∀ B c₁ c₂ : ℝ, 0 < c₁ → c₁ < c₂ → ∀ K : ℝ → ℝ, ∀ A : ℝ, 0 < A → ∃ C : ℝ,
      ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ a b : ℝ, a ≤ b → b - a ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      ∀ S : Finset ℝ, (∀ t ∈ S, a ≤ t ∧ t ≤ b) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
      ∀ β₁ β₂ : ℝ, upperPairRegion ε β₁ β₂ →
      ∀ eL eM eN : ℕ → ℂ, Thm4.CoeffBound eL B → Thm4.CoeffBound eM B →
        Thm4.CoeffBound eN B →
        (∀ A' : ℝ, 0 < A' → ∀ t ∈ S,
          ‖Thm4.dirPoly eM c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₁) (1 : DirichletCharacter ℂ q)
              (Thm4.half t)‖ ≤
            K A' * ((x ^ (11 / 20 + ε)) ^ β₁) ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) →
        (∀ A' : ℝ, 0 < A' → ∀ t ∈ S,
          ‖Thm4.dirPoly eN c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₂) (1 : DirichletCharacter ℂ q)
              (Thm4.half t)‖ ≤
            K A' * ((x ^ (11 / 20 + ε)) ^ β₂) ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) →
        ∑ t ∈ S, ‖Thm4.dirPoly eL c₁ c₂ ((x ^ (11 / 20 + ε)) ^ (1 - β₁ - β₂))
              (1 : DirichletCharacter ℂ q) (Thm4.half t) *
            Thm4.dirPoly eM c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₁) (1 : DirichletCharacter ℂ q)
              (Thm4.half t) *
            Thm4.dirPoly eN c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₂) (1 : DirichletCharacter ℂ q)
              (Thm4.half t)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    (H5 : ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P → P ≤ x ^ (11 / 20 + ε) →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤
          K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A'))
    (H1 : ∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ < c₂ → ∃ C : ℝ, ∀ x T F : ℝ, ∀ q : ℕ,
      2 ≤ x → 1 ≤ q → (q : ℝ) ≤ x → 2 ≤ T → T ≤ x → 1 ≤ F → F ≤ x →
      ∀ S : Finset ℝ, (∀ t ∈ S, |t| ≤ T) → (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
      ∀ a : ℕ → ℂ,
        ∑ t ∈ S, ‖Thm4.dirPoly a c₁ c₂ F (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ^ 2 ≤
          C * Real.log x * ((q : ℝ) * T + F) *
            ∑ n ∈ (Finset.range (⌊c₂ * F⌋₊ + 1)).filter
                (fun n : ℕ => c₁ * F < n ∧ (n : ℝ) < c₂ * F), ‖a n‖ ^ 2 / n) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ a b : ℝ, a ≤ b → b - a ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      ((Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ a ∧ b ≤ x ^ (11 / 20 + ε)) ∨
        (-x ^ (11 / 20 + ε) ≤ a ∧ b ≤ -Real.exp (Real.log x ^ (1 / 3 : ℝ)))) →
      ∀ S : Finset ℝ, (∀ t ∈ S, a ≤ t ∧ t ≤ b) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
        ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (upperKept ε (x ^ (11 / 20 + ε)) m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨D, B, c₁, c₂, K, C₀, hD, hc₁, hc₂, hdec⟩ := kept52_box_decomp hε hε8 H5 H1 A hA
  obtain ⟨C₃, h33⟩ := H33 B c₁ c₂ hc₁ hc₂ K (A + 2 * D) (by linarith)
  refine ⟨max (max C₀ C₃) (max 3 (2 * |C₃| + 2 * |C₀|)), ?_⟩
  intro x hx q hq hqQ a b hab hlen hrange S hS hsp
  have hx0 : C₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx3 : C₃ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3' : (3 : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hCc : 2 * |C₃| + 2 * |C₀| ≤ max (max C₀ C₃) (max 3 (2 * |C₃| + 2 * |C₀|)) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hxpos : 0 < x := by linarith
  have hlg : 0 < Real.log x := Real.log_pos (by linarith)
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hxpos _
  have hG : 0 < Real.log x ^ (-A) := Real.rpow_pos_of_pos hlg _
  have hZ : 0 < Real.log x ^ (-(A + 2 * D)) := Real.rpow_pos_of_pos hlg _
  have hWW : Real.log x ^ D * Real.log x ^ D * Real.log x ^ (-(A + 2 * D)) =
      Real.log x ^ (-A) := by
    rw [← Real.rpow_add hlg, ← Real.rpow_add hlg]
    congr 1
    ring
  obtain ⟨J, β₁, β₂, eL, eM, eN, E, hcard, hbox, hid, hE⟩ :=
    hdec x hx0 q hq hqQ a b hab hlen hrange S hS hsp
  have hR : 0 ≤ |C₃| * x ^ (11 / 20 + ε) * Real.log x ^ (-(A + 2 * D)) :=
    mul_nonneg (mul_nonneg (abs_nonneg _) hY.le) hZ.le
  have h33j : ∀ j ∈ J,
      ∑ t ∈ S, ‖Thm4.dirPoly (eL j) c₁ c₂ ((x ^ (11 / 20 + ε)) ^ (1 - β₁ j - β₂ j))
              (1 : DirichletCharacter ℂ q) (Thm4.half t) *
            Thm4.dirPoly (eM j) c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₁ j)
              (1 : DirichletCharacter ℂ q) (Thm4.half t) *
            Thm4.dirPoly (eN j) c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₂ j)
              (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ^ 2 ≤
        |C₃| * x ^ (11 / 20 + ε) * Real.log x ^ (-(A + 2 * D)) := by
    intro j hj
    obtain ⟨hreg, hL, hM, hN, h32M, h32N⟩ := hbox j hj
    refine le_trans (h33 x hx3 q hq hqQ a b hab hlen S hS hsp (β₁ j) (β₂ j) hreg
      (eL j) (eM j) (eN j) hL hM hN h32M h32N) ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) hY.le) hZ.le
  have key := box_cauchy S J
    (fun j t => Thm4.dirPoly (eL j) c₁ c₂ ((x ^ (11 / 20 + ε)) ^ (1 - β₁ j - β₂ j))
              (1 : DirichletCharacter ℂ q) (Thm4.half t) *
            Thm4.dirPoly (eM j) c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₁ j)
              (1 : DirichletCharacter ℂ q) (Thm4.half t) *
            Thm4.dirPoly (eN j) c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₂ j)
              (1 : DirichletCharacter ℂ q) (Thm4.half t)) E hcard hR h33j hE
  have hrw : (∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (upperKept ε (x ^ (11 / 20 + ε)) m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) =
      ∑ t ∈ S, ‖∑ j ∈ J, Thm4.dirPoly (eL j) c₁ c₂ ((x ^ (11 / 20 + ε)) ^ (1 - β₁ j - β₂ j))
                (1 : DirichletCharacter ℂ q) (Thm4.half t) *
              Thm4.dirPoly (eM j) c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₁ j)
                (1 : DirichletCharacter ℂ q) (Thm4.half t) *
              Thm4.dirPoly (eN j) c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₂ j)
                (1 : DirichletCharacter ℂ q) (Thm4.half t) + E t‖ ^ 2 :=
    Finset.sum_congr rfl (fun t ht => by rw [hid t ht])
  rw [hrw]
  refine le_trans key ?_
  have hYG : 0 ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) := (mul_pos hY hG).le
  have e1 : 2 * (Real.log x ^ D * Real.log x ^ D *
        (|C₃| * x ^ (11 / 20 + ε) * Real.log x ^ (-(A + 2 * D)))) +
      2 * (C₀ * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) =
      (2 * |C₃| + 2 * C₀) * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
    rw [← hWW]
    ring
  rw [e1]
  have e2 : (2 * |C₃| + 2 * C₀) * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) ≤
      max (max C₀ C₃) (max 3 (2 * |C₃| + 2 * |C₀|)) *
        (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self C₀]) hYG
  calc (2 * |C₃| + 2 * C₀) * (x ^ (11 / 20 + ε) * Real.log x ^ (-A))
      ≤ max (max C₀ C₃) (max 3 (2 * |C₃| + 2 * |C₀|)) *
        (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := e2
    _ = max (max C₀ C₃) (max 3 (2 * |C₃| + 2 * |C₀|)) * x ^ (11 / 20 + ε) *
        Real.log x ^ (-A) := by ring

end LeanLab.BHP1997.DecompC165d

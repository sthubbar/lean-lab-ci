/-
P0069 Baker Harman Pintz 1997, pages 11, 50 and 53, read from papers/P0069-original.pdf.
Burst burst-20261129, unit S2-04 part 2, on the LEAF kept52_box_decomp of
Burst1129BoxReduceSplit.lean.

The paper treats t and -t together: the coefficients of the kept part of k_m are real and the
principal character is real, so the polynomial at 1/2 - it is the complex conjugate of the
polynomial at 1/2 + it. This file uses that to remove the blocks of negative height from the
LEAF. It is split into
1. kept52_box_decomp_pos, LEAF, HARD: the cutting into boxes for blocks with T0 <= a and b <= Y
   only.
2. the reflection, PROVED here: dirPoly_conj_one and kept_conj, the conjugation of a Dirichlet
   polynomial at the principal character, and the transport of the decomposition from the
   reflected set to S with conjugated coefficients.
kept52_box_decomp_of_pos has the exact statement of kept52_box_decomp.

New file, no new definition, no existing statement changed. AI wrote the Lean code.
Goldbach is open.
-/
import LeanLab.BHP1997.Burst1129BoxReduceSplit
import LeanLab.BHP1997.Burst1129BoxDecompAux3_z4m8

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- The principal character has real values. PROVED. -/
theorem conj_one_char {q : ℕ} (z : ZMod q) :
    (starRingEnd ℂ) ((1 : DirichletCharacter ℂ q) z) = (1 : DirichletCharacter ℂ q) z := by
  by_cases hu : IsUnit z
  · rw [MulChar.one_apply hu, map_one]
  · rw [MulChar.map_nonunit _ hu, map_zero]

/-- For a natural number n the power n^(conj s) is the conjugate of n^s. PROVED. -/
theorem natCast_cpow_conj (n : ℕ) (s : ℂ) :
    (n : ℂ) ^ ((starRingEnd ℂ) s) = (starRingEnd ℂ) ((n : ℂ) ^ s) := by
  have h := Complex.cpow_conj (n : ℂ) s (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm)
  rw [Complex.conj_natCast] at h
  exact h

/-- The conjugate of the point 1/2 + it is the point 1/2 - it. PROVED. -/
theorem conj_half (t : ℝ) : (starRingEnd ℂ) (Thm4.half t) = Thm4.half (-t) := by
  unfold Thm4.half
  apply Complex.ext <;> simp

/-- P0069 page 11: at the principal character the Dirichlet polynomial with conjugated
coefficients at 1/2 + it is the conjugate of the polynomial at 1/2 - it. PROVED. -/
theorem dirPoly_conj_one {q : ℕ} (e : ℕ → ℂ) (c₁ c₂ F : ℝ) (t : ℝ) :
    Thm4.dirPoly (fun n => (starRingEnd ℂ) (e n)) c₁ c₂ F (1 : DirichletCharacter ℂ q)
        (Thm4.half t) =
      (starRingEnd ℂ) (Thm4.dirPoly e c₁ c₂ F (1 : DirichletCharacter ℂ q) (Thm4.half (-t))) := by
  unfold Thm4.dirPoly
  rw [map_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [map_div₀, map_mul, conj_one_char, ← natCast_cpow_conj, conj_half, neg_neg]

/-- Display 3.1 is kept by conjugation of the coefficients. PROVED. -/
theorem coeffBound_conj {e : ℕ → ℂ} {B : ℝ} (h : Thm4.CoeffBound e B) :
    Thm4.CoeffBound (fun n => (starRingEnd ℂ) (e n)) B := by
  intro n
  have h1 : ‖(starRingEnd ℂ) (e n)‖ = ‖e n‖ := Complex.norm_conj (e n)
  show ‖(starRingEnd ℂ) (e n)‖ ≤ _
  rw [h1]
  exact h n

/-- P0069 page 53: the polynomial of the kept part of k_m at the principal character has real
coefficients, so its value at 1/2 + it is the conjugate of its value at 1/2 - it. PROVED. -/
theorem kept_conj {q : ℕ} (ε x : ℝ) (t : ℝ) :
    (∑ m ∈ rightInterval ε x, (upperKept ε (x ^ (11 / 20 + ε)) m : ℂ) *
        (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
      (starRingEnd ℂ) (∑ m ∈ rightInterval ε x, (upperKept ε (x ^ (11 / 20 + ε)) m : ℂ) *
        (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [map_div₀, map_mul, conj_one_char, Complex.conj_ofReal, ← natCast_cpow_conj]
  congr 2
  apply Complex.ext <;> simp

/-- LEAF: P0069 page 53, "the terms of k_m for which Lemma 33 applies to some arrangement of the
variables", with the proof of Lemma 34 on page 50, for blocks of positive height only,
T0 <= a and b <= Y. The kept part of k_m is cut into boxes for p1, p2, p3 and n4 of ratio
1 + L^(-A''). An inner box is a product LMN with (beta1, beta2) in R, P1 or P2, coefficients
with (3.1), and M and N with (3.2) by Lemma 5. The boxes at the edges form the remainder E,
with small mean square over S by Lemma 1, display 3.3. There are at most L^D inner boxes.
Lemma 5 and Lemma 1 enter as H5 and H1. HARD. -/
theorem kept52_box_decomp_pos {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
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
      Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ a → b ≤ x ^ (11 / 20 + ε) →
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
  intro A hA
  obtain ⟨D, B, c₁, c₂, K, C₀, hD, hc₁, hc₂, hpos⟩ :=
    kept52_box_decomp_core_z4m8 hε hε8 H5 H1 A hA
  refine ⟨D, B, c₁, c₂, K, C₀, hD, hc₁, hc₂, ?_⟩
  intro x hx q hq hqQ a b hab hlen ha hb S hS hsp
  exact hpos x hx q hq hqQ a b hab hlen (Or.inl ⟨ha, hb⟩) S hS hsp

/-- P0069 page 53: the exact statement of the LEAF kept52_box_decomp of Burst1129BoxReduceSplit,
from its form for blocks of positive height, kept52_box_decomp_pos. A block of negative height is
reflected to -S; the decomposition there is carried back by complex conjugation, with conjugated
coefficients and the remainder conj (E (-t)). PROVED from that LEAF, so CONDITIONAL on it. -/
theorem kept52_box_decomp_of_pos {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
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
  intro A hA
  obtain ⟨D, B, c₁, c₂, K, C₀, hD, hc₁, hc₂, hpos⟩ := kept52_box_decomp_pos hε hε8 H5 H1 A hA
  refine ⟨D, B, c₁, c₂, K, C₀, hD, hc₁, hc₂, ?_⟩
  intro x hx q hq hqQ a b hab hlen hrange S hS hsp
  rcases hrange with hr | hr
  · exact hpos x hx q hq hqQ a b hab hlen hr.1 hr.2 S hS hsp
  · have himg : ∀ s ∈ S.image (fun t => -t), -b ≤ s ∧ s ≤ -a := by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      exact ⟨by linarith [(hS t ht).2], by linarith [(hS t ht).1]⟩
    have hsp' : ∀ s ∈ S.image (fun t => -t), ∀ s' ∈ S.image (fun t => -t), s ≠ s' →
        1 ≤ |s - s'| := by
      intro s hs s' hs' hne
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp hs'
      have h := hsp t ht t' ht' (fun h => hne (by rw [h]))
      have e : -t - -t' = -(t - t') := by ring
      rw [e, abs_neg]
      exact h
    obtain ⟨J, β₁, β₂, eL, eM, eN, E, hcard, hbox, hid, hE⟩ :=
      hpos x hx q hq hqQ (-b) (-a) (by linarith) (by linarith) (by linarith [hr.2])
        (by linarith [hr.1]) (S.image (fun t => -t)) himg hsp'
    refine ⟨J, β₁, β₂, fun j n => (starRingEnd ℂ) (eL j n), fun j n => (starRingEnd ℂ) (eM j n),
      fun j n => (starRingEnd ℂ) (eN j n), fun t => (starRingEnd ℂ) (E (-t)), hcard, ?_, ?_, ?_⟩
    · intro j hj
      obtain ⟨hreg, hL, hM, hN, h32M, h32N⟩ := hbox j hj
      refine ⟨hreg, coeffBound_conj hL, coeffBound_conj hM, coeffBound_conj hN, ?_, ?_⟩
      · intro A' hA' t ht
        rw [dirPoly_conj_one, Complex.norm_conj]
        exact h32M A' hA' (-t) (Finset.mem_image_of_mem _ ht)
      · intro A' hA' t ht
        rw [dirPoly_conj_one, Complex.norm_conj]
        exact h32N A' hA' (-t) (Finset.mem_image_of_mem _ ht)
    · intro t ht
      have h := hid (-t) (Finset.mem_image_of_mem _ ht)
      rw [kept_conj, h, map_add, map_sum]
      congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [map_mul, map_mul, dirPoly_conj_one, dirPoly_conj_one, dirPoly_conj_one]
    · have e : ∑ t ∈ S, ‖(starRingEnd ℂ) (E (-t))‖ ^ 2 =
          ∑ s ∈ S.image (fun t => -t), ‖E s‖ ^ 2 := by
        rw [Finset.sum_image (fun x _ y _ h => neg_injective h)]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [Complex.norm_conj]
      rw [e]
      exact hE

end LeanLab.BHP1997.DecompC165d

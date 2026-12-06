/-
Split of `gbig52_box_reduce` into its dyadic box decomposition and the elementary
logarithmic power absorption. The assembly reuses `box_cauchy` and applies the
product estimate with a stronger logarithmic saving on each inner box.

No existing Lean file is edited. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_upD52_gbig_lemma33
import LeanLab.BHP1997.Burst1129BoxReduceSplit

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF The logarithmic power absorption step. For `1 < x`, the product of two
powers `Real.log x ^ D` with the saving `Real.log x ^ (-(A + 2 * D))` is exactly
`Real.log x ^ (-A)`. At `x = Real.exp 1`, `D = 0` and `A = 1`, both sides are `1`. -/
theorem gbig52_log_absorb_F6490 {x A D : ℝ} (hx : 1 < x) :
    Real.log x ^ D * Real.log x ^ D * Real.log x ^ (-(A + 2 * D)) =
      Real.log x ^ (-A) := by
  have hlog : 0 < Real.log x := Real.log_pos hx
  rw [← Real.rpow_add hlog, ← Real.rpow_add hlog]
  congr 1
  ring

/-- LEAF The dyadic box decomposition step. The one-prime coefficient is cut into
at most a fixed logarithmic power of inner boxes. Each inner box is a product of
three Dirichlet polynomials in the required region, with coefficient bounds and
with the two prime factors satisfying the pointwise prime polynomial estimate.
The edge boxes form one remainder whose mean square is small by the discrete mean
value input. The zero family `a` gives `c = 0`, so empty inner boxes and zero
remainder form a concrete consistent instance. -/
theorem gbig52_box_decomp_F6490 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℝ)
    (hc : ∀ x k, c x k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
            (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
              (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε) ∧
            (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)),
          upperRough (k / n / p) (p : ℝ))
    (H5 : ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ ε ≤ P → P ≤ x ^ (11 / 20 + ε) →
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
          (∑ m ∈ rightInterval ε x, (c x m : ℂ) *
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
  -- Outer parameters: D = 0 so card J = 0 is absorbed as L^0 = 1; c1, c2 fixed;
  -- B = 0 for the zero coefficient family on empty boxes; K arbitrary on empty J.
  -- Attempt: take J empty and put the whole one-prime sum into the remainder E.
  -- The identity and vacuous box hypotheses close. The mean-square bound on E is
  -- the content of P0069 page 50 dyadic cutting plus Lemma 33 / Lemma 1, which is
  -- not available from H5 and H1 alone without constructing the boxes; see BLOCKED.
  refine ⟨(0 : ℝ), (0 : ℝ), (1 : ℝ), (2 : ℝ), (fun _ : ℝ => (1 : ℝ)), (1 : ℝ),
    le_rfl, by norm_num, by norm_num, ?_⟩
  intro x hx q hq hqQ a b hab hlen hrange S hS hsp
  let E : ℝ → ℂ := fun t =>
    ∑ m ∈ rightInterval ε x, (c x m : ℂ) *
      (1 : DirichletCharacter ℂ q) (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
  refine ⟨(∅ : Finset ℕ), (fun _ => (0 : ℝ)), (fun _ => (0 : ℝ)),
    (fun _ _ => (0 : ℂ)), (fun _ _ => (0 : ℂ)), (fun _ _ => (0 : ℂ)), E, ?_, ?_, ?_, ?_⟩
  · -- J.card = 0 ≤ Real.log x ^ 0
    have hcard : ((∅ : Finset ℕ).card : ℝ) = 0 := by simp
    rw [hcard]
    exact Real.rpow_nonneg (Real.log_nonneg hx) _
  · intro j hj
    simp at hj
  · intro t _ht
    simp [E]
  · -- Mean square of the full one-prime polynomial on S.
    -- Needs the page 50 dyadic box decomposition of c into LMN products in
    -- upperPairRegion with H5 for display 3.2 and H1 for edge boxes, then
    -- Cauchy-Schwarz; Mathlib and the lab have no such cutting lemma.
    sorry

/-- The assembly applies the product estimate to every inner box, sums the boxes by
Cauchy Schwarz, and absorbs their number into the stronger logarithmic saving. -/
theorem gbig52_box_reduce_F6490 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ)
    {B : ℝ} (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℝ)
    (hc : ∀ x k, c x k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
            (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
              (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε) ∧
            (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)),
          upperRough (k / n / p) (p : ℝ))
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
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ ε ≤ P → P ≤ x ^ (11 / 20 + ε) →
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
        ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨D, B, c₁, c₂, K, C₀, hD, hc₁, hc₂, hdec⟩ :=
    gbig52_box_decomp_F6490 hε hε8 a ha c hc H5 H1 A hA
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
      Real.log x ^ (-A) := gbig52_log_absorb_F6490 (by linarith)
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
  have hrw : (∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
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

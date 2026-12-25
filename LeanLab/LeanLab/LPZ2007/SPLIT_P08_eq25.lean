import LeanLab.LPZ2007.Statements
import Mathlib.NumberTheory.DirichletCharacter.GaussSum

/-!
Job P08. A split of eq25_average_primitive_truncation836, which is
P0045 page 5, Lemma 4.1 in the averaged primitive form of Pintz 2018
sections 6 to 10.

The target has three clauses. Each clause has its own lemma here.
1. p08_zero_order_count. OPEN, sorry. The low zeros of primitive
   characters of conductor at most X ^ 0.41, counted with order, are
   bounded independently of X. This is the log free density estimate.
2. p08_gap_pigeonhole. PROVED here. A parameter P in the allowed range
   leaves a gap of a fixed power of X above every member of a set of
   bounded size.
3. p08_truncation_estimate. OPEN, sorry. Pintz 2018 display 8.28 for
   every P in the range, with the zero count and the gap as hypotheses.

The five definitions below were moved here unchanged from
SPLIT_Eq25_major_to_R3_836.lean, which now imports this file, so that
the open leaves can name them. Their names and bodies are the same.

AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset MeasureTheory Real

open scoped ArithmeticFunction.vonMangoldt in
/-- Pintz 2018 page 16, display 6.1. The prime sum at a rational center
in primitive character coordinates. The outer Gauss sum uses modulus q.
The inner character has its primitive conductor. -/
noncomputable def eq25PrimitivePrimeArc (q : ℕ) [NeZero q] (a X : ℕ) (Y η : ℝ) : ℂ :=
  ∑ χ : DirichletCharacter ℂ q,
    (gaussSum χ (ZMod.stdAddChar.mulShift (a : ZMod q)) / (q.totient : ℂ)) *
      ∑ m ∈ range (X+1), (if m.Prime ∧ Y < m then (Λ m : ℂ) else 0) *
        χ⁻¹.primitiveCharacter (m : ZMod χ⁻¹.conductor) * e (m * η)

/-- P0045 page 3, display 4. Reduced numerators a and positive denominators
q up to P, indexed by the pair consisting of q minus one and a. -/
noncomputable def eq25ArcIndices (P : ℝ) : Finset (ℕ × ℕ) :=
  ((range ⌊P⌋₊) ×ˢ (Icc 1 ⌊P⌋₊)).filter fun t => t.2 ≤ t.1+1 ∧ t.2.Coprime (t.1+1)

/-- P0045 page 3, display 4. The closed arc at a reduced rational center.
The first index is the denominator minus one. -/
def eq25ArcCell (X P : ℝ) (t : ℕ × ℕ) : Set ℝ :=
  Set.Icc (((t.2 : ℝ) - P/X) / (t.1+1)) (((t.2 : ℝ) + P/X) / (t.1+1))

/-- Pintz 2018 page 8, display 2.7 and page 16, display 6.4.
The finite additive mode for a pole or a zero uses the same prime cutoff. -/
noncomputable def eq25ZeroMode836 (X : ℕ) (ε : ℝ) (ρ : ℂ) (η : ℝ) : ℂ :=
  ∑ m ∈ Ico (⌊(X : ℝ) ^ (1 - ε)⌋₊ + 1) (X + 1), (m : ℂ) ^ (ρ - 1) * e (m * η)

/-- Pintz 2018 page 16, display 6.1. At a reduced center the coefficient
of a primitive mode is the lifted Gauss factor divided by the totient.
It is zero when the conductor does not divide the denominator. -/
noncomputable def eq25CellCoefficient836 (t : ℕ × ℕ) {r : ℕ}
    (χ : DirichletCharacter ℂ r) : ℂ :=
  if h : r ∣ t.1 + 1 then
    gaussSum (DirichletCharacter.changeLevel h χ)⁻¹
      (ZMod.stdAddChar.mulShift (t.2 : ZMod (t.1 + 1))) / ((t.1 + 1).totient : ℂ)
  else 0

/-- LEAF. Class HARD. OPEN. P0045 page 5, the count quoted from Jutila 1977
before Lemma 4.1. Pintz 2018 page 10, the log free density estimate.
For fixed H and T the zeros of primitive characters of conductor at most
X ^ 0.41 in the region of display 8 are a finite set whose size, and
whose total analytic order, stay bounded as X grows. The classical bound
is a constant times (P ^ 2 * T) ^ (c * H / log X), which is bounded for
P at most X ^ 0.41 and X large. Finiteness alone is
ZeroFamily373.EZero_finite, which is proved. -/
theorem p08_zero_order_count (H T : ℝ) (hH : 1 ≤ H) (hT : 1 ≤ T) :
    ∃ M X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
      ∃ S : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (S : Set (Σ r : ℕ, DirichletCharacter ℂ r × ℂ)) =
          EZero X H T ((X : ℝ) ^ (0.41 : ℝ)) ∧
        S.card ≤ M ∧ ∑ w ∈ S, analyticOrderNatAt (Lfun w.2.1) w.2.2 ≤ M := by
  sorry

/-- LEAF. Class EASY. PROVED. Pintz 2018 page 33, display 10.6.
Among N + 1 adjacent multiplicative windows below X ^ 0.41, each of
ratio X ^ κ, one contains no member of a set of at most N naturals.
Its upper end is the parameter. With κ equal to 0.005 / (N + 1) all the
windows lie above X ^ 0.405, which exceeds (X + 1) ^ 0.4 from 2 ^ 80 on. -/
theorem p08_gap_pigeonhole (N : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X → ∀ L : Finset ℕ, L.card ≤ N →
      ∃ P : ℝ, ((X : ℝ) + 1) ^ (0.4 : ℝ) ≤ P ∧ P ≤ (X : ℝ) ^ (0.41 : ℝ) ∧
        ∀ l ∈ L, (l : ℝ) ≤ P → (l : ℝ) ≤ P * (X : ℝ) ^ (-κ) := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  refine ⟨0.005 / ((N : ℝ) + 1), by positivity, 2 ^ 80, ?_⟩
  intro X hX L hL
  have hκ : (0 : ℝ) < 0.005 / ((N : ℝ) + 1) := by positivity
  generalize hκdef : (0.005 : ℝ) / ((N : ℝ) + 1) = κ at hκ ⊢
  have hx80 : (2 : ℝ) ^ (80 : ℕ) ≤ (X : ℝ) := by
    have h : ((2 ^ 80 : ℕ) : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  have hx1 : (1 : ℝ) ≤ (X : ℝ) := le_trans (one_le_pow₀ (by norm_num)) hx80
  have hx0 : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le one_pos hx1
  have h2 : (2 : ℝ) ^ (0.4 : ℝ) ≤ (X : ℝ) ^ (0.005 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hx80 (by norm_num : (0 : ℝ) ≤ 0.005)
    have e1 : ((2 : ℝ) ^ (80 : ℕ)) ^ (0.005 : ℝ) = (2 : ℝ) ^ (0.4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rwa [e1] at h
  clear hx80 hX
  let Pj : ℕ → ℝ := fun j => (X : ℝ) ^ ((0.41 : ℝ) - j * κ)
  have hstep : ∀ j : ℕ, Pj j * (X : ℝ) ^ (-κ) = Pj (j + 1) := by
    intro j
    simp only [Pj]
    rw [← Real.rpow_add hx0]
    congr 1
    push_cast
    ring
  have hanti : ∀ j j' : ℕ, j ≤ j' → Pj j' ≤ Pj j := by
    intro j j' h
    apply Real.rpow_le_rpow_of_exponent_le hx1
    have h' : (j : ℝ) ≤ j' := by exact_mod_cast h
    nlinarith
  have hex : ∃ j ∈ range (N + 1),
      ∀ l ∈ L, (l : ℝ) ≤ Pj j → (l : ℝ) ≤ Pj j * (X : ℝ) ^ (-κ) := by
    by_contra hcon
    push Not at hcon
    choose! f hf using hcon
    have hmaps : ∀ j ∈ range (N + 1), f j ∈ L := fun j hj => (hf j hj).1
    have hcard : L.card < (range (N + 1)).card := by
      rw [card_range]
      omega
    obtain ⟨j, hj, j', hj', hne, heq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
    have key : ∀ a b : ℕ, a ∈ range (N + 1) → b ∈ range (N + 1) → a < b →
        f a = f b → False := by
      intro a b ha hb hab hfab
      have h1 := (hf a ha).2.2
      have h2 := (hf b hb).2.1
      rw [hstep, hfab] at h1
      have h3 := hanti (a + 1) b hab
      linarith
    rcases lt_or_gt_of_ne hne with h | h
    · exact key j j' hj hj' h heq
    · exact key j' j hj' hj h heq.symm
  obtain ⟨j, hj, hjP⟩ := hex
  have hjκ0 : 0 ≤ (j : ℝ) * κ := by positivity
  have hjκ : (j : ℝ) * κ ≤ 0.005 := by
    have hjN : (j : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [← hκdef, mul_div_assoc', div_le_iff₀ hN]
    nlinarith
  refine ⟨Pj j, ?_, ?_, hjP⟩
  · have h401 : (X : ℝ) ^ (0.405 : ℝ) ≤ Pj j :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hA : (0 : ℝ) ≤ (X : ℝ) + 1 := by positivity
    have hB : (X : ℝ) + 1 ≤ 2 * (X : ℝ) := by linarith
    calc ((X : ℝ) + 1) ^ (0.4 : ℝ) ≤ (2 * (X : ℝ)) ^ (0.4 : ℝ) :=
          Real.rpow_le_rpow hA hB (by norm_num)
      _ = (2 : ℝ) ^ (0.4 : ℝ) * (X : ℝ) ^ (0.4 : ℝ) := Real.mul_rpow (by norm_num) hx0.le
      _ ≤ (X : ℝ) ^ (0.005 : ℝ) * (X : ℝ) ^ (0.4 : ℝ) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx0.le _)
      _ = (X : ℝ) ^ (0.405 : ℝ) := by
          rw [← Real.rpow_add hx0]
          norm_num
      _ ≤ Pj j := h401
  · exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)

open Classical in
/-- LEAF. Class HARD. OPEN. P0045 page 5, Lemma 4.1. Pintz ELAZ page 245,
Theorem 10. Pintz 2018 pages 16 to 28, displays 6.1 and 8.1 to 8.28.
The averaged truncation at every parameter in the range. The dissected
prime integral is approximated by the squared model on the same cells.
The model contains the pole and exactly the low zeros with their orders.
The count of the indexed zeros and the gap above the conductor lcms are
hypotheses here, so this statement asks no more than display 8.28 does
at a parameter for which the target asserts its bound. The constants
ε, σ, D and the threshold may depend on H, T, κ and M. -/
theorem p08_truncation_estimate :
    ∃ c B H0 T0 : ℝ, 0 < c ∧
      ∀ H T : ℝ, max 1 H0 ≤ H → max 1 T0 ≤ T → ∀ (κ : ℝ) (M : ℕ), 0 < κ →
        ∃ (ε σ D : ℝ) (X0 : ℕ), 0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < σ ∧ 0 ≤ D ∧
          ∀ X : ℕ, X0 ≤ X →
            ∀ P : ℝ, ((X : ℝ) + 1) ^ (0.4 : ℝ) ≤ P → P ≤ (X : ℝ) ^ (0.41 : ℝ) →
              ∀ (K : ℕ) (r : Fin (K + 1) → ℕ)
                (χ : (i : Fin (K + 1)) → DirichletCharacter ℂ (r i)) (ρ : Fin (K + 1) → ℂ),
                r 0 = 1 → χ 0 = 1 → ρ 0 = 1 →
                (∀ i, i ≠ 0 → (⟨r i, χ i, ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) ∈
                  EZero X H T P) →
                (∀ w ∈ EZero X H T P,
                  ((univ.erase (0 : Fin (K + 1))).filter fun i =>
                    (⟨r i, χ i, ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) = w).card =
                      analyticOrderNatAt (Lfun w.2.1) w.2.2) →
                K ≤ M →
                (∀ i j, (Nat.lcm (r i) (r j) : ℝ) ≤ P →
                  (Nat.lcm (r i) (r j) : ℝ) ≤ P * (X : ℝ) ^ (-κ)) →
                ∀ n : ℕ, Even n → (X : ℝ) / 2 ≤ n → (n : ℝ) ≤ X →
                  ‖(∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
                    (eq25PrimitivePrimeArc (t.1 + 1) t.2 X ((X : ℝ) ^ (1 - ε))
                      (α - (t.2 : ℝ) / (t.1 + 1))) ^ 2 * e (-(n * α))) -
                    ∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
                      (∑ i, Aw i * eq25CellCoefficient836 t (χ i) *
                        eq25ZeroMode836 X ε (ρ i) (α - (t.2 : ℝ) / (t.1 + 1))) ^ 2 *
                          e (-(n * α))‖ ≤
                    B * (1 + sing n) * (X * Real.exp (-c * H) + X / √T) + D * X ^ (1 - σ) := by
  sorry

end LeanLab.LPZ2007

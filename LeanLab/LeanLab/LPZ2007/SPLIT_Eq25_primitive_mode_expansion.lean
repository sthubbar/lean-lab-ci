import LeanLab.LPZ2007.Statements
import LeanLab.Zhan1991.WellKnownProof1122d
import LeanLab.Perelli1996.RamanujanInt400
import LeanLab.Perelli1996.Series320

/-!
Route split for the primitive character mode expansion on LPZ2007.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007.Task6860

open Classical
open scoped ArithmeticFunction.vonMangoldt

/-- Pintz 2018 pages 7 and 8, displays 2.1 to 2.3. -/
noncomputable def eq25CharacterTerm {r s : ℕ} (χ : DirichletCharacter ℂ r)
    (ψ : DirichletCharacter ℂ s) (n : ℕ) : ℕ → ℂ
  | 0 => 0
  | q+1 =>
    if h : r ∣ q+1 ∧ s ∣ q+1 then
      let χq := DirichletCharacter.changeLevel h.1 χ
      let ψq := DirichletCharacter.changeLevel h.2 ψ
      gaussSum χq⁻¹ ZMod.stdAddChar * gaussSum ψq⁻¹ ZMod.stdAddChar / ((q+1).totient : ℂ)^2 *
        ∑ a ∈ (range (q+1)).filter (fun a => a.Coprime (q+1)),
          χq (a : ZMod (q+1)) * ψq (a : ZMod (q+1)) * e (-((n:ℝ)*a/(q+1)))
    else 0

/-- Pintz 2018 page 8, display 2.3 and page 37, display 10.27. -/
noncomputable def eq25CutSeries {r s : ℕ} (χ : DirichletCharacter ℂ r)
    (ψ : DirichletCharacter ℂ s) (P : ℝ) (n : ℕ) : ℂ :=
  if (Nat.lcm r s : ℝ) ≤ P then ∑' q : ℕ, eq25CharacterTerm χ ψ n q else 0

/-- Pintz 2018 page 5, display 1.22. -/
noncomputable def eq25PairScale (r s c n : ℕ) : ℝ :=
  max ((r : ℝ)^2 / (Nat.gcd r s : ℝ)^2) (max ((s : ℝ)^2 / (Nat.gcd r s : ℝ)^2)
    (max ((r : ℝ) / (Nat.gcd n r : ℝ)) (max ((s : ℝ) / (Nat.gcd n s : ℝ)) c)))

/-- Pintz 2018 page 16, display 6.1. -/
noncomputable def eq25PrimitivePrimeArc (q : ℕ) [NeZero q] (a X : ℕ) (Y η : ℝ) : ℂ :=
  ∑ χ : DirichletCharacter ℂ q,
    (gaussSum χ (ZMod.stdAddChar.mulShift (a : ZMod q)) / (q.totient : ℂ)) *
      ∑ m ∈ range (X+1), (if m.Prime ∧ Y < m then (Λ m : ℂ) else 0) *
        χ⁻¹.primitiveCharacter (m : ZMod χ⁻¹.conductor) * e (m * η)

/-- P0045 page 3, display 4. -/
noncomputable def eq25ArcIndices (P : ℝ) : Finset (ℕ × ℕ) :=
  ((range ⌊P⌋₊) ×ˢ (Icc 1 ⌊P⌋₊)).filter fun t => t.2 ≤ t.1+1 ∧ t.2.Coprime (t.1+1)

/-- P0045 page 3, display 4. -/
def eq25ArcCell (X P : ℝ) (t : ℕ × ℕ) : Set ℝ :=
  Set.Icc (((t.2 : ℝ) - P/X) / (t.1+1)) (((t.2 : ℝ) + P/X) / (t.1+1))

/-- LEAF. Class MEDIUM. P0045 pages 4 and 5 and Pintz 2018 pages 5,
8, 33 to 37, displays 1.21, 1.22, 2.3 and 10.22 to 10.27.
This leaf supplies the common parameter and the sharp and logarithmic
bounds for the actual lcm restricted pair series. The remaining
primitive mode comparison is the separate approximation leaf. -/
theorem eq25_primitive_mode_coefficient_leaf :
    ∃ c B H0 T0 A Y : ℝ, 0 < c ∧ 0 ≤ A ∧
      ∀ H T : ℝ, max 1 H0 ≤ H → max 1 T0 ≤ T → ∃ ε σ D : ℝ,
          0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < σ ∧ ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
            ∃ P : ℝ, ((X : ℝ) + 1) ^ (0.4 : ℝ) ≤ P ∧ P ≤ (X : ℝ) ^ (0.41 : ℝ) ∧
              ∀ (K : ℕ) (r : Fin (K + 1) → ℕ) (χ : (i : Fin (K + 1)) → DirichletCharacter ℂ (r i))
                (ρ : (i : Fin (K + 1)) → ℂ),
                r 0 = 1 → χ 0 = 1 → ρ 0 = 1 →
                (∀ i, i ≠ 0 → (⟨r i, χ i, ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) ∈
                  EZero X H T P) →
                (∀ w ∈ EZero X H T P,
                  ((univ.erase (0 : Fin (K + 1))).filter fun i =>
                    (⟨r i, χ i, ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) = w).card =
                      analyticOrderNatAt (Lfun w.2.1) w.2.2) →
                let cond (i j : Fin (K+1)) :=
                  (DirichletCharacter.changeLevel (Nat.dvd_lcm_left (r i) (r j)) (χ i) *
                   DirichletCharacter.changeLevel (Nat.dvd_lcm_right (r i) (r j)) (χ j)).conductor
                let Sg (i j : Fin (K+1)) := eq25CutSeries (χ i) (χ j) P
                ∀ n : ℕ, Even n → (X : ℝ) / 2 ≤ n → (n : ℝ) ≤ X →
                  (∀ i j, (i,j) ≠ (0,0) → ‖Sg i j n‖ ≤ sing n) ∧
                  (∀ i j, let U := eq25PairScale (r i) (r j) (cond i j) n
                    Y ≤ U → ‖Sg i j n‖ ≤ A * sing n * Real.log U^2 / Real.sqrt U) := by
  sorry

/-- LEAF. Class MEDIUM. Pintz 2018 pages 5, 16, 33 to 37 and displays
6.1, 10.22 to 10.27. This leaf compares the dissected primitive prime
integral with the full period zero modes for the parameter and zero
indexing supplied by the coefficient leaf. -/
theorem eq25_primitive_mode_approximation_leaf
    (c B H0 T0 A Y : ℝ) (hc : 0 < c) (hA : 0 ≤ A) :
    ∀ H T : ℝ, max 1 H0 ≤ H → max 1 T0 ≤ T →
      ∀ ε σ D : ℝ, 0 < ε → ε ≤ 1 / 2 → 0 < σ →
        ∀ X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
          ∀ P : ℝ, ((X : ℝ) + 1) ^ (0.4 : ℝ) ≤ P → P ≤ (X : ℝ) ^ (0.41 : ℝ) →
            ∀ (K : ℕ) (r : Fin (K + 1) → ℕ) (χ : (i : Fin (K + 1)) → DirichletCharacter ℂ (r i))
              (ρ : (i : Fin (K + 1)) → ℂ),
              r 0 = 1 → χ 0 = 1 → ρ 0 = 1 →
              (∀ i, i ≠ 0 → (⟨r i, χ i, ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) ∈
                EZero X H T P) →
              (∀ w ∈ EZero X H T P,
                ((univ.erase (0 : Fin (K + 1))).filter fun i =>
                  (⟨r i, χ i, ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) = w).card =
                    analyticOrderNatAt (Lfun w.2.1) w.2.2) →
              let cond (i j : Fin (K+1)) :=
                (DirichletCharacter.changeLevel (Nat.dvd_lcm_left (r i) (r j)) (χ i) *
                 DirichletCharacter.changeLevel (Nat.dvd_lcm_right (r i) (r j)) (χ j)).conductor
              let Sg (i j : Fin (K+1)) := eq25CutSeries (χ i) (χ j) P
              let I := Ico (⌊(X : ℝ) ^ (1 - ε)⌋₊ + 1) (X + 1)
              let mode (i : Fin (K + 1)) (α : ℝ) :=
                ∑ m ∈ I, (m : ℂ) ^ (ρ i - 1) * e (m * α)
              ∀ n : ℕ, Even n → (X : ℝ) / 2 ≤ n → (n : ℝ) ≤ X →
                ‖(∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
                  (eq25PrimitivePrimeArc (t.1+1) t.2 X ((X : ℝ)^(1-ε))
                    (α - (t.2 : ℝ)/(t.1+1)))^2 * e (-(n*α))) -
                  ∑ i, ∑ j, Sg i j n * Aw i * Aw j *
                    (∫ α in (0 : ℝ)..1, mode i α * mode j α * e (-(n * α)))‖ ≤
                  B * (1 + sing n) * (X * Real.exp (-c * H) + X / √T) + D * X ^ (1 - σ) := by
  sorry

end LeanLab.LPZ2007.Task6860

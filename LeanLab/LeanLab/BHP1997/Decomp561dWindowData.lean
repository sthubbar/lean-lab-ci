/-
P0069 pages 5, 9 and 10. The support and window moments shared by the
Gallagher and Saffari Vaughan estimates.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Thm2Sing

namespace LeanLab.BHP1997.Decomp561d
open Classical Complex Thm2 MeasureTheory Set

/-- P0069 page 5, the support J of the short polynomial. -/
noncomputable def support561 (Y : ℝ) : Finset ℕ := Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊

/-- P0069 page 9 following 2.13, the centered character coefficient. -/
noncomputable def centered561 (Y : ℝ) (b : ℕ → ℂ) (v : ℝ)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) : ℂ :=
  b m * χ (m : ZMod q) - delta χ * v / Real.log Y

/-- P0069 page 10 display 2.16, a normalized fixed additive window moment.
The window length is T over 2, so the Gallagher frequency product is one half. -/
noncomputable def fixedWindowMoment561 (Y T : ℝ) (b : ℕ → ℂ) (v : ℝ)
    (q : ℕ) (E : Finset (DirichletCharacter ℂ q)) : ℝ :=
  ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
    ∫ y in (Y / 2)..(3 * Y),
      ‖∑ m ∈ (support561 Y).filter (fun m : ℕ => y - T / 4 ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 4),
        centered561 Y b v χ m‖ ^ 2

/-- P0069 page 10 after 2.16 and page 3 hypothesis iv, the multiplicative window. -/
noncomputable def multiplicativeWindowMoment561 (Y z : ℝ) (b : ℕ → ℂ) (v : ℝ)
    (q : ℕ) (E : Finset (DirichletCharacter ℂ q)) : ℝ :=
  ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
    ∫ y in (Y / 2)..(3 * Y),
      ‖∑ m ∈ (support561 Y).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        centered561 Y b v χ m‖ ^ 2

end LeanLab.BHP1997.Decomp561d

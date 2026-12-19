/-
P0069 Baker Harman Pintz 1997, pages 7 to 10, displays 2.11 to 2.16.
The coprime support condition and local minor arc estimate for the short sum.
The local energy proof reuses the S4 assembly with the rational arc bound,
Gallagher smoothing and the Saffari Vaughan comparison.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_saffari_vaughan561
import LeanLab.BHP1997.S4LocalEnergyFinal

namespace LeanLab.BHP1997.Theorem1CoprimeTwinS72
open Classical Complex Thm2 Section2MS

/-- P0069 pages 7 and 9, the tacit support condition on the short variable b in the
proof of Theorem 2: eventually in x, b x m vanishes for m in the interval J of page 3
unless m is coprime to every modulus q with 1 ≤ q ≤ Q, Q as on page 3. In the paper's
application, Section 5, it holds because b0 and b1 are supported on m all of whose prime
factors exceed Y to a fixed positive power, while Q is below Y to the power 1/16. -/
def CoprimeSupport (ε : ℝ) (b : ℝ → ℕ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ m ∈ Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊,
    ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x → Nat.gcd m q ≠ 1 → b x m = 0

/-- LEAF: P0069 pages 9 and 10, display 2.11 reduced to 2.12, 2.13 and 2.15, the uniform
local minor arc energy of S2, now with the coprimality support of b used tacitly on
pages 7 to 9. Corrected form of Section2MS.leaf_minor_local_energy512, which is false
without the support condition. Class HARD. -/
theorem leaf_minor_local_energy512_coprime :
    ∀ B : ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      Theorem2With ε B (fun _ b _ _ _ => CoprimeSupport ε b →
        ∀ L : ℝ, 0 < L → ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D →
          ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ ζ : ℝ,
            localMinorEnergy512 ε D x (b x) ζ ≤
              C * length512 ε x * Real.log x ^ (-L)) := by
  intro B
  obtain ⟨ε₀, hε₀, hlocal⟩ := S4LocalEnergy.s4_local_energy_from_characters_coprime B
  obtain ⟨G, hG, hGall⟩ := Decomp561d.leaf_gallagher561
  obtain ⟨V, hV, hSV⟩ := Decomp561d.leaf_saffari_vaughan561_split
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε he a b u v E
  dsimp only
  intro h1 h2 h3 h4 h5 hcop
  apply hlocal ε hε he a b u v E h1 h2 h3 h4 h5 hcop
  intro A hA
  obtain ⟨C₀, hC₀⟩ := h5 A hA
  let C : ℝ := max (max C₀ 3) (G * V * |C₀|)
  refine ⟨C, fun x hx q hq hqQ => ?_⟩
  have hxC : C₀ ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hx3 : 3 ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hY : 1 ≤ length512 ε x :=
    Real.one_le_rpow (by linarith) (by linarith)
  have hQ : 1 ≤ order512 ε x := hq.trans hqQ
  let Y := length512 ε x
  let T : ℝ := (q : ℝ) * order512 ε x
  have hY0 : 0 ≤ Y := by dsimp [Y]; linarith
  have hT : 0 < T := by
    dsimp [T]
    exact mul_pos (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hq))
      (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hQ))
  have hTY : T ≤ Y := by
    calc
      T ≤ (order512 ε x : ℝ) ^ 2 := by
        dsimp [T]
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hqQ) (Nat.cast_nonneg _)
      _ ≤ Y := Decomp561d.order_square_le_length561 ε x hY
  let M : ℝ := |C₀| * T ^ 2 * Y * Real.log x ^ (-A)
  have hlog0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hmulti (z : ℝ) (hz0 : T / (6 * Y) ≤ z) (hz1 : z ≤ 6 * T / Y) :
      Decomp561d.multiplicativeWindowMoment561 Y z (b x) v q (E A x q) ≤ M := by
    have hh := (hC₀ x hxC q hq hqQ).2 z hz0
      (by simpa [T, Y, length512, order512, mul_assoc] using hz1)
    change Decomp561d.multiplicativeWindowMoment561 Y z (b x) v q (E A x q) ≤
      C₀ * T ^ 2 * Y * Real.log x ^ (-A) at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self C₀) (sq_nonneg T)) hY0)
      (Real.rpow_nonneg hlog0.le _))
  have hfixed := hSV Y T hY hT hTY (b x) v q (E A x q) M hM hmulti
  have henergy := hGall Y T hY hT hTY (b x) v q (E A x q)
  calc
    Decomp561d.characterEnergy561 Y T (b x) v q (E A x q) ≤
        G / T ^ 2 * Decomp561d.fixedWindowMoment561 Y T (b x) v q (E A x q) := henergy
    _ ≤ G / T ^ 2 * (V * M) := mul_le_mul_of_nonneg_left hfixed (by positivity)
    _ = (G * V * |C₀|) * Y * Real.log x ^ (-A) := by
      dsimp [M]
      field_simp [ne_of_gt hT]
    _ ≤ C * Y * Real.log x ^ (-A) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hY0)
        (Real.rpow_nonneg hlog0.le _)

end LeanLab.BHP1997.Theorem1CoprimeTwinS72

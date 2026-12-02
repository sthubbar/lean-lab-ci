/-
Kumchev and Liu 2007, arXiv 0801.0130.
Liu and Zhan 1997, On a theorem of Hua, Archiv der Mathematik 69.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.QuadraticEnergy674

namespace LeanLab.KumchevLiu2007.BlockSplit628

open LeanLab.PNTPort.LargeSieve LeanLab.PNTPort.Vinogradov
open scoped BigOperators

/-- Liu and Zhan 1997 page 383 before display 12, used in P0088 page 10
Lemma 3.2. Bound the inner linear phase after two differencing steps.
The product of the two overlap weights is nonnegative and decreasing.
An interval of length J contributes at most the squared short length
times the reciprocal phase cap. -/
theorem type_two_abel_gap (m k r L J : ℕ) (y α V : ℝ) (hy : 0 ≤ y) (hJ : (J : ℝ) ≤ V) :
    let w (u : ℝ) := max 0 (y - ((m + k : ℕ) : ℝ) ^ 2 * (r : ℝ) * u) *
      max 0 (y - (m : ℝ) ^ 2 * (r : ℝ) * u)
    (‖∑ j ∈ Finset.range J, w (2 * ((L + j : ℕ) : ℝ) + r) •
      e (α * (((m + k : ℕ) : ℝ) ^ 2 - (m : ℝ) ^ 2) * (r : ℝ) *
        (2 * ((L + j : ℕ) : ℝ) + r))‖) ≤
      y ^ 2 * G V (α * ((2 * k * r * (2 * m + k) : ℕ) : ℝ)) := by
  dsimp only
  let w (u : ℝ) := max 0 (y - ((m + k : ℕ) : ℝ) ^ 2 * (r : ℝ) * u) *
    max 0 (y - (m : ℝ) ^ 2 * (r : ℝ) * u)
  let wj (j : ℕ) := w (2 * ((L + j : ℕ) : ℝ) + r)
  let θ := α * ((2 * k * r * (2 * m + k) : ℕ) : ℝ)
  let c := α * (((m + k : ℕ) : ℝ) ^ 2 - (m : ℝ) ^ 2) *
    (r : ℝ) * (2 * (L : ℝ) + r) - θ
  have hn (j : ℕ) : 0 ≤ wj j := by
    apply mul_nonneg <;> exact le_max_left _ _
  have hm : Antitone wj := by
    intro a b hab
    have hab' : ((L + a : ℕ) : ℝ) ≤ ((L + b : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_left hab L
    dsimp [wj, w]
    gcongr
  have hwy : wj 0 ≤ y ^ 2 := by
    dsimp only [wj, w]
    rw [pow_two y]
    apply mul_le_mul _ _ (le_max_left _ _) hy
    all_goals exact max_le hy (sub_le_self _ (by positivity))
  have hPhase (j : ℕ) :
      e (α * (((m + k : ℕ) : ℝ) ^ 2 - (m : ℝ) ^ 2) * (r : ℝ) *
        (2 * ((L + j : ℕ) : ℝ) + r)) =
      e c * e ((((0 + 1 : ℕ) : ℝ) * θ + (j : ℝ) * θ)) := by
    rw [← e_add]
    congr 1
    dsimp [c, θ]
    push_cast
    ring
  have hsum :
      (∑ j ∈ Finset.range J, wj j •
        e (α * (((m + k : ℕ) : ℝ) ^ 2 - (m : ℝ) ^ 2) * (r : ℝ) *
          (2 * ((L + j : ℕ) : ℝ) + r))) =
      e c * (∑ j ∈ Finset.range J, wj j • e ((((0 + 1 : ℕ) : ℝ) * θ + (j : ℝ) * θ))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [hPhase, Complex.real_smul, Complex.real_smul]; ring)
  change ‖∑ j ∈ Finset.range J, wj j • _‖ ≤ y ^ 2 * G V θ
  rw [hsum, norm_mul, norm_e, one_mul]
  calc
    _ ≤ wj 0 * G (J : ℝ) θ := Task674.norm_weighted_linear_phase_le wj J 0 θ hm hn
    _ ≤ _ := mul_le_mul hwy (G_mono hJ _) (G_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _)

end LeanLab.KumchevLiu2007.BlockSplit628

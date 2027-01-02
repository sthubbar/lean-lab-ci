/-
P0069 pages 43 to 45 and 49. The first Lemma 34 term for g.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.P04Lemma30UnitOuter
import LeanLab.BHP1997.S130Lemma30Block
import LeanLab.BHP1997.P04Lemma30Remainder

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Finset MeasureTheory DecompC165b

/-- P0069 pages 44, 45 and 49. The first Lemma 34 term satisfies display
5.1 when the outer coefficient is the indicator of one.
CONDITIONAL on Lemma 9. -/
theorem p04_lemma30_unit_outer_51 (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
                  (if n = 1 then (1 : ℝ) else 0) *
                    upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ Thm4.half t‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  let w (x : ℝ) := Real.exp (Real.log x ^ (9 / 10 : ℝ))
  let G₁ (x : ℝ) (m : ℕ) :=
    ∑ d ∈ (Thm2.primorialBelow (w x)).divisors.filter
      (fun d : ℕ => d ∣ m ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ)
  let U (_ : ℝ) (_ m : ℕ) := m.divisors.filter (· = 1)
  let G₂ (x : ℝ) (m : ℕ) :=
    ∑ n ∈ U x 0 m, (1 : ℝ) * (upperRough (m / n) (w x) - G₁ x (m / n))
  have ha : ∃ C : ℝ, ∀ (_ : ℝ) (n : ℕ),
      |(1 : ℝ)| ≤ C * (n.divisors.card : ℝ) ^ (0 : ℝ) :=
    ⟨1, by simp⟩
  obtain ⟨E, hE⟩ := l30s_G2_weighted_bound_of_band l30s_tgamma_band hε hε8
    (fun _ _ => 1) ha U (fun _ _ _ => Finset.filter_subset _ _)
  refine l34s_add (ε := ε) G₁ G₂ _ ?_ ?_ ⟨fun A x q => E 0 A x q, ?_⟩
  · refine ⟨4, fun x hx m hm => ?_⟩
    have hm0 : m ≠ 0 := by
      have h := (Finset.mem_Ioc.mp hm).1
      omega
    have hU : U x 0 m = {1} := by
      ext n
      simp only [U, Finset.mem_filter, Finset.mem_singleton]
      refine ⟨And.right, ?_⟩
      rintro rfl
      exact ⟨Nat.one_mem_divisors.mpr hm0, rfl⟩
    have hExp : 0 ≤ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε : ℝ) := by
      norm_num at hε8 ⊢
      linarith
    have hY : 1 ≤ x ^ (11 / 20 + ε) := by linarith [l34s_two_le hε hx]
    rw [Finset.sum_eq_single 1]
    · simp only [ite_true, Nat.div_one, one_mul, G₂, hU, Finset.sum_singleton]
      ring
    · intro n hn hne
      simp [hne]
    · intro h
      exact False.elim (h (Finset.mem_filter.mpr
        ⟨Nat.one_mem_divisors.mpr hm0, by simpa using Real.one_le_rpow hY hExp⟩))
  · refine ⟨fun _ _ _ => ∅, fun A hA A' hA' => ?_⟩
    obtain ⟨C, hC⟩ := p04_lemma30_unit_outer_G1 h9 hε hε8 A' hA'
    refine ⟨max C 1, fun x hx q hq hqQ => ?_⟩
    have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
    have hL : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hY : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
    simp only [Finset.card_empty, Nat.cast_zero, Finset.sdiff_empty]
    refine ⟨by positivity, (hC x ((le_max_left _ _).trans hx) q hq hqQ).trans ?_⟩
    gcongr
    exact le_max_left C 1
  · intro A hA A' hA'
    obtain ⟨C, hC⟩ := hE A hA A' hA'
    exact ⟨C, fun x hx q hq hqQ => hC x hx 0 q hq hqQ⟩

end LeanLab.BHP1997.DecompC165d

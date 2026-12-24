/-
Split of the full-interval prime triple count asymptotic in
`LeanLab.Song2020.DecompF6019`.

The ordered triple count is identified with the cubic exponential integral by
Fourier orthogonality.  The full-interval asymptotic is then assembled from the
rational major arc estimate and the minor arc supremum bound through the
circle-method decomposition in `State1562`.
-/
import LeanLab.Song2020.SPLIT_major_arc_asymptotic_F6019
import LeanLab.Zhan1991.Decomp110

namespace LeanLab.Song2020.DecompF6019

open LeanLab.Song2020 LeanLab.Song2020.State1562

noncomputable section

private lemma full_interval_ee_eC_p4n7 (x : ℝ) :
    LeanLab.CircleOrth.ee x = eC x := by
  unfold LeanLab.CircleOrth.ee eC
  rfl

private lemma full_interval_S_map_p4n7 (n : ℕ) (y : ℝ) (α : ℝ) :
    LeanLab.CircleOrth.S
        ((windowPrimes n y).map (Nat.castEmbedding : ℕ ↪ ℤ))
        (fun _ => (1 : ℂ)) α = gS n y α := by
  classical
  unfold LeanLab.CircleOrth.S gS
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [Nat.castEmbedding_apply, one_mul, full_interval_ee_eC_p4n7]
  congr 1
  push_cast
  ring

/-- LEAF: orthogonality identity step. The ordered count of prime triples in the
window whose sum is n equals the cubic exponential integral over the unit
interval, by orthogonality of the additive characters. -/
theorem full_interval_count_eq_gcube_F6019 (n : ℕ) (y : ℝ) :
    (∑ p ∈ windowPrimes n y, ∑ q ∈ windowPrimes n y, ∑ r ∈ windowPrimes n y,
      if p + q + r = n then (1 : ℂ) else 0) = gCube n y := by
  classical
  let P := windowPrimes n y
  let s : Finset ℤ := P.map (Nat.castEmbedding : ℕ ↪ ℤ)
  have horth := LeanLab.CircleOrth.ternary_orth s (fun _ => (1 : ℂ)) (n : ℤ)
  have hint : ∀ α : ℝ,
      LeanLab.CircleOrth.S s (fun _ => (1 : ℂ)) α ^ 3 *
          LeanLab.CircleOrth.ee (-(((n : ℤ) : ℝ) * α)) =
        gS n y α ^ 3 * eC (-((n : ℝ) * α)) := by
    intro α
    have hS : LeanLab.CircleOrth.S s (fun _ => (1 : ℂ)) α = gS n y α :=
      full_interval_S_map_p4n7 n y α
    rw [hS, full_interval_ee_eC_p4n7]
    congr 1
  have hInt :
      (∫ α in (0 : ℝ)..1,
        LeanLab.CircleOrth.S s (fun _ => (1 : ℂ)) α ^ 3 *
          LeanLab.CircleOrth.ee (-(((n : ℤ) : ℝ) * α))) = gCube n y := by
    unfold gCube
    simp_rw [hint]
  rw [← hInt, horth]
  have hsum :
      (∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s,
        if x + y + z = (n : ℤ) then (1 : ℂ) * 1 * 1 else 0) =
      ∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ P,
        if p + q + r = n then (1 : ℂ) else 0 := by
    simp only [s, Finset.sum_map, Nat.castEmbedding_apply]
    refine Finset.sum_congr rfl fun p hp => ?_
    refine Finset.sum_congr rfl fun q hq => ?_
    refine Finset.sum_congr rfl fun r hr => ?_
    have hiff : (p : ℤ) + (q : ℤ) + (r : ℤ) = (n : ℤ) ↔ p + q + r = n := by
      omega
    simp only [hiff, mul_one]
  simpa [P] using hsum.symm

/-- LEAF: major arc asymptotic step. On the rational major arcs with
denominator cutoff a power of log n and width a fourth-logarithm budget, the
cubic integral matches the main term up to a constant times y squared over
log to the fourth n, uniformly on the seven-eighths window range. -/
theorem full_interval_major_arc_bound_F6019 :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d ≥ d₀, ∃ A : ℝ, ∃ N₁ : ℕ,
      ∀ n : ℕ, Odd n → N₁ ≤ n → ∀ y : ℝ,
        (n : ℝ) ^ ((7 : ℝ) / 8) ≤ y → y ≤ (n : ℝ) / 3 →
        ‖(∫ α in LeanLab.Zhan1991.majorArcs110 n (y / Real.log (n : ℝ) ^ 4) d ∩
              Set.Ioc (0 : ℝ) 1,
            gS n y α ^ 3 * eC (-(n * α))) - (mainTerm n y : ℂ)‖ ≤
          A * (y ^ 2 / Real.log (n : ℝ) ^ 4) := by
  sorry

/-- LEAF: minor arc supremum step. Outside the rational major arcs, the window
exponential sum gS is at most a constant times y over log to the fourth n,
uniformly in the frequency and on the seven-eighths window range. -/
theorem full_interval_minor_arc_bound_F6019 :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d ≥ d₀, ∃ B : ℝ, 0 ≤ B ∧ ∃ N₂ : ℕ,
      ∀ n : ℕ, Odd n → N₂ ≤ n → ∀ y : ℝ,
        (n : ℝ) ^ ((7 : ℝ) / 8) ≤ y → y ≤ (n : ℝ) / 3 →
        ∀ α ∈ (LeanLab.Zhan1991.majorArcs110 n (y / Real.log (n : ℝ) ^ 4) d)ᶜ ∩
            Set.Ioc (0 : ℝ) 1,
          ‖gS n y α‖ ≤ B * (y / Real.log (n : ℝ) ^ 4) := by
  sorry

/-- Assembly of the exact target from the three leaves. -/
theorem full_interval_triple_count_asymptotic_F6019_split :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, Odd n → N₀ ≤ n → ∀ y : ℝ,
      (n : ℝ) ^ ((7 : ℝ) / 8) ≤ y → y ≤ (n : ℝ) / 3 →
      ‖(∑ p ∈ windowPrimes n y, ∑ q ∈ windowPrimes n y, ∑ r ∈ windowPrimes n y,
          if p + q + r = n then (1 : ℂ) else 0) - (mainTerm n y : ℂ)‖ ≤
        C * (y ^ 2 / Real.log n ^ 4) := by
  obtain ⟨d₁, hd₁, hmaj⟩ := full_interval_major_arc_bound_F6019
  obtain ⟨d₂, hd₂, hmin⟩ := full_interval_minor_arc_bound_F6019
  let d : ℝ := max d₁ d₂
  have hdmaj : d₁ ≤ d := le_max_left d₁ d₂
  have hdmin : d₂ ≤ d := le_max_right d₁ d₂
  obtain ⟨A, N₁, hA⟩ := hmaj d hdmaj
  obtain ⟨B, hB0, N₂, hB⟩ := hmin d hdmin
  let M : ℕ → ℝ → Set ℝ := fun n y =>
    LeanLab.Zhan1991.majorArcs110 n (y / Real.log (n : ℝ) ^ 4) d
  have hM : ∀ n y, MeasurableSet (M n y) := fun n y =>
    LeanLab.Zhan1991.majorArcs_measurable110 n (y / Real.log (n : ℝ) ^ 4) d
  obtain ⟨C, N₀, hC⟩ :=
    lemma3_of_arc_estimates648 M hM A B hB0 (max N₁ N₂)
      (fun n hn hnN y hy hy3 =>
        hA n hn ((le_max_left N₁ N₂).trans hnN) y hy hy3)
      (fun n hn hnN y hy hy3 =>
        hB n hn ((le_max_right N₁ N₂).trans hnN) y hy hy3)
  refine ⟨C, N₀, ?_⟩
  intro n hn hnN y hy hy3
  rw [full_interval_count_eq_gcube_F6019 n y]
  exact hC n hn hnN y hy hy3

end

end LeanLab.Song2020.DecompF6019

#print axioms LeanLab.Song2020.DecompF6019.full_interval_count_eq_gcube_F6019
#print axioms LeanLab.Song2020.DecompF6019.full_interval_major_arc_bound_F6019
#print axioms LeanLab.Song2020.DecompF6019.full_interval_minor_arc_bound_F6019
#print axioms LeanLab.Song2020.DecompF6019.full_interval_triple_count_asymptotic_F6019_split

/-
P0088 page 12, Case 3 of Lemma 3.4.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_upper_half_case_three_remove
import LeanLab.KumchevLiu2007.Eq33RouteD

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF. Class EASY. P0088 page 12, Case 3 of Lemma 3.4.
Use the finite comparison proof on an arbitrary fixed square window. -/
theorem upper_half_square_case_three (S : Finset ℕ)
    (N J : ℕ) (hS : ∀ n ∈ S, n ≤ N) (hJ : N + 1 < 2 ^ J)
    (l u H : ℝ) (hl : 0 ≤ l) (hlu : l ≤ u) (c : ℕ → ℂ)
    (P z D V : ℝ) (hP : 1 < P) (hz : 0 < z) (hPV : P * z ≤ V) :
    let E (w : ℕ → ℂ) := ∫ t in l..u,
      ‖∑ n ∈ S.filter (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H),
        w n * c n‖ ^ 2
    ∃ a b : ℕ → ℂ, (∀ e, ‖a e‖ ≤ 1) ∧
      (∀ e : ℕ, ¬(P ≤ (e : ℝ) ∧ (e : ℝ) < V) → a e = 0) ∧
      (∀ v : ℕ, ‖b v‖ ≤ (v.divisors.card : ℝ)) ∧
      E (fun n => ∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors,
        if (Squarefree e ∧ Squarefree f ∧
            (∀ p : ℕ, p.Prime → p ∣ e * f → (p : ℝ) < z) ∧
            (∀ p q : ℕ, p.Prime → q.Prime → p ∣ e → q ∣ f → q < p) ∧
            D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D ∧
            (e : ℝ) < V ∧ ∃ q : ℕ, q.Prime ∧ q ∣ f ∧ V ≤ (e : ℝ) * q)
        then ((ArithmeticFunction.moebius e : ℤ) : ℂ) * ((ArithmeticFunction.moebius f : ℤ) : ℂ)
        else 0) ≤ (J : ℝ) ^ 8 * E (fun n => ∑ e ∈ n.divisors, a e * b (n / e)) := by
  intro E
  let W (t : ℝ) (n : ℕ) := t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H
  let μ : Measure ℝ := volume.restrict (Set.Ioc l u)
  let G (n : ℕ) (t : ℝ) := if (n ∈ S ∧ 0 < n) ∧ W t n then c n else 0
  have hG (n : ℕ) : MemLp (G n) 2 μ := by
    by_cases hn : n ∈ S ∧ 0 < n
    · have hM : MeasurableSet {t : ℝ | W t n} :=
        (measurableSet_lt measurable_id measurable_const).inter
          (measurableSet_le measurable_const (measurable_id.add_const H))
      convert (memLp_const (μ := μ) (p := (2 : ENNReal)) (c n)).indicator hM.nullMeasurableSet using 1
      ext t
      simp [G, hn, Set.indicator_apply]
    · simp [G, hn]
  have hGzero (n : ℕ) (hn : n ∉ Finset.Icc 1 N) (t : ℝ) : G n t = 0 := by
    have hn' : ¬(n ∈ S ∧ 0 < n) := fun h => hn (Finset.mem_Icc.mpr ⟨h.2, hS n h.1⟩)
    simp [G, hn']
  obtain ⟨a, b, ha, hsupp, hb, hbound⟩ :=
    upper_half_case_three_remove μ N J hJ P z D V hP hz hPV G hG hGzero
  refine ⟨a, b, ha, hsupp, hb, ?_⟩
  have hMeasure (w : ℕ → ℂ) :
      (∫ t, ‖∑ n ∈ Finset.Icc 1 N, w n * G n t‖ ^ 2 ∂μ) = E w := by
    dsimp only [E, μ]
    rw [intervalIntegral.integral_of_le hlu]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have hSet : (Finset.Icc 1 N).filter (fun n => (n ∈ S ∧ 0 < n) ∧ W t n) =
        S.filter (W t) := by
      ext n
      simp only [Finset.mem_filter]
      constructor
      · exact fun h => ⟨h.2.1.1, h.2.2⟩
      · rintro ⟨hn, hw⟩
        have hn0 : 0 < n := by
          by_contra! h
          have hnz : n = 0 := by omega
          have ht' := hw.1
          simp [hnz] at ht'
          linarith [ht.1]
        exact ⟨Finset.mem_Icc.mpr ⟨hn0, hS n hn⟩, ⟨hn, hn0⟩, hw⟩
    rw [← hSet, Finset.sum_filter]
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (Finset.sum_congr rfl
      fun n _ => by simp [G, W, mul_ite])
  rwa [hMeasure, hMeasure] at hbound

end LeanLab.KumchevLiu2007.BlockSplit628

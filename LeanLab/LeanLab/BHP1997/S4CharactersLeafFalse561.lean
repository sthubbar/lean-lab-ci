/-
P0069 Baker Harman Pintz 1997, pages 9 and 10, displays 2.11 to 2.16.
ROUTE BURST fable-20261129 session S4. The rational arc leaf
Decomp561d.leaf_local_energy_from_characters561 carries no support hypothesis on b.
With Gallagher 2.16, proved as Decomp561d.leaf_gallagher561, and the Saffari Vaughan
comparison, proved as Decomp561d.leaf_saffari_vaughan561_split, it would give the local
minor arc energy leaf Section2MS.leaf_minor_local_energy512, which is refuted in
LocalEnergyFalse512. So the unrepaired rational arc leaf is false as stated. The repaired
form with the coprimality support of b is proved in S4LocalEnergyFinal.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.LocalEnergyFalse512
import LeanLab.BHP1997.SPLIT_leaf_saffari_vaughan561

namespace LeanLab.BHP1997.Decomp561d
open Classical Complex Thm2 MeasureTheory Set

/-- FALSE, proved: P0069 pages 9 and 10 displays 2.11 to 2.15 as stated in the lab leaf
Decomp561d.leaf_local_energy_from_characters561, with no support condition on b, fail.
The leaf together with Gallagher 2.16 and the Saffari Vaughan comparison, both proved,
implies Section2MS.leaf_minor_local_energy512, whose negation is
Section2MS.leaf_minor_local_energy512_false. The counterexample is the one of that file:
b supported on even m with a phase near 1/4. -/
theorem s4_leaf_local_energy_from_characters561_false :
    ¬ (type_of% @leaf_local_energy_from_characters561) := by
  intro hleaf
  apply Section2MS.leaf_minor_local_energy512_false
  intro B
  obtain ⟨ε₀, hε₀, hlocal⟩ := hleaf B
  obtain ⟨G, hG, hGall⟩ := leaf_gallagher561
  obtain ⟨V, hV, hSV⟩ := leaf_saffari_vaughan561_split
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε he
  unfold Section2MS.Theorem2With
  intro a b u v E
  dsimp only
  intro h1 h2 h3 h4 h5
  refine hlocal ε hε he a b u v E h1 h2 h3 h4 h5 ?_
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
    exact mul_pos (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hq)) (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hQ))
  have hTY : T ≤ Y := by
    calc
      T ≤ (order512 ε x : ℝ) ^ 2 := by
        dsimp [T]
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hqQ) (Nat.cast_nonneg _)
      _ ≤ Y := order_square_le_length561 ε x hY
  let M : ℝ := |C₀| * T ^ 2 * Y * Real.log x ^ (-A)
  have hlog0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hmulti (z : ℝ) (hz0 : T / (6 * Y) ≤ z) (hz1 : z ≤ 6 * T / Y) :
      multiplicativeWindowMoment561 Y z (b x) v q (E A x q) ≤ M := by
    have hh := (hC₀ x hxC q hq hqQ).2 z hz0 (by simpa [T, Y, length512, order512, mul_assoc] using hz1)
    change multiplicativeWindowMoment561 Y z (b x) v q (E A x q) ≤
      C₀ * T ^ 2 * Y * Real.log x ^ (-A) at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self C₀) (sq_nonneg T)) hY0)
      (Real.rpow_nonneg hlog0.le _))
  have hfixed := hSV Y T hY hT hTY (b x) v q (E A x q) M hM hmulti
  have henergy := hGall Y T hY hT hTY (b x) v q (E A x q)
  calc
    characterEnergy561 Y T (b x) v q (E A x q) ≤ G / T ^ 2 * fixedWindowMoment561 Y T (b x) v q (E A x q) := henergy
    _ ≤ G / T ^ 2 * (V * M) := mul_le_mul_of_nonneg_left hfixed (by positivity)
    _ = (G * V * |C₀|) * Y * Real.log x ^ (-A) := by
      dsimp [M]
      field_simp [ne_of_gt hT]
    _ ≤ C * Y * Real.log x ^ (-A) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hY0)
        (Real.rpow_nonneg hlog0.le _)


end LeanLab.BHP1997.Decomp561d

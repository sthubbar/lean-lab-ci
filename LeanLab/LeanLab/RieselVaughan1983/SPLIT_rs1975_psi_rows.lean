import LeanLab.RieselVaughan1983.Decomp600

/-!
Split of the leaf `rs1975_psi_rows` into five row-group estimates.
The nine bounded log bands are partitioned into five contiguous groups.
Each group estimate is the same inequality restricted to a strict sublist of
the table rows, so it is strictly weaker than the full nine-row statement.
The assembly `rs1975_psi_rows_split` has no sorry of its own and does not
use the original target theorem.
AI wrote the Lean code. Binary Goldbach is OPEN.
-/

open Real Chebyshev Set

namespace LeanLab.RieselVaughan1983.Task600

/-- LEAF: the psi error estimate on the first two bounded log bands, from 18.42 to 18.44. -/
theorem rs1975_psi_rows_bands_1_2 (b u ε x : ℝ)
    (hrow : (b, u, ε) ∈
      ([(18.42, 18.43, 0.0012015), (18.43, 18.44, 0.0011969)] : List (ℝ × ℝ × ℝ)))
    (hx : 10 ^ 8 ≤ x) (hb : b ≤ log x) (hu : log x ≤ u) :
    |ψ x - x| < ε * x := by
  sorry

/-- LEAF: the psi error estimate on the next two bounded log bands, from 18.44 to 18.5. -/
theorem rs1975_psi_rows_bands_3_4 (b u ε x : ℝ)
    (hrow : (b, u, ε) ∈
      ([(18.44, 18.45, 0.0011924), (18.45, 18.5, 0.0011878)] : List (ℝ × ℝ × ℝ)))
    (hx : 10 ^ 8 ≤ x) (hb : b ≤ log x) (hu : log x ≤ u) :
    |ψ x - x| < ε * x := by
  sorry

/-- LEAF: the psi error estimate on the next two bounded log bands, from 18.5 to 19. -/
theorem rs1975_psi_rows_bands_5_6 (b u ε x : ℝ)
    (hrow : (b, u, ε) ∈
      ([(18.5, 18.7, 0.0011653), (18.7, 19, 0.0010800)] : List (ℝ × ℝ × ℝ)))
    (hx : 10 ^ 8 ≤ x) (hb : b ≤ log x) (hu : log x ≤ u) :
    |ψ x - x| < ε * x := by
  sorry

/-- LEAF: the psi error estimate on the next two bounded log bands, from 19 to 20. -/
theorem rs1975_psi_rows_bands_7_8 (b u ε x : ℝ)
    (hrow : (b, u, ε) ∈
      ([(19, 19.5, 0.00096459), (19.5, 20, 0.00080243)] : List (ℝ × ℝ × ℝ)))
    (hx : 10 ^ 8 ≤ x) (hb : b ≤ log x) (hu : log x ≤ u) :
    |ψ x - x| < ε * x := by
  sorry

/-- LEAF: the psi error estimate on the final bounded log band, from 20 to 21. -/
theorem rs1975_psi_rows_band_9 (b u ε x : ℝ)
    (hrow : (b, u, ε) ∈
      ([(20, 21, 0.00065941)] : List (ℝ × ℝ × ℝ)))
    (hx : 10 ^ 8 ≤ x) (hb : b ≤ log x) (hu : log x ≤ u) :
    |ψ x - x| < ε * x := by
  sorry

/-- The nine-row psi error estimate assembled from the five row-group leaves. -/
theorem rs1975_psi_rows_split (b u ε x : ℝ)
    (hrow : (b, u, ε) ∈
      ([(18.42, 18.43, 0.0012015), (18.43, 18.44, 0.0011969),
        (18.44, 18.45, 0.0011924), (18.45, 18.5, 0.0011878),
        (18.5, 18.7, 0.0011653), (18.7, 19, 0.0010800),
        (19, 19.5, 0.00096459), (19.5, 20, 0.00080243),
        (20, 21, 0.00065941)] : List (ℝ × ℝ × ℝ)))
    (hx : 10 ^ 8 ≤ x) (hb : b ≤ log x) (hu : log x ≤ u) :
    |ψ x - x| < ε * x := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrow
  rcases hrow with h | h | h | h | h | h | h | h | h
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact rs1975_psi_rows_bands_1_2 18.42 18.43 0.0012015 x (by simp) hx hb hu
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact rs1975_psi_rows_bands_1_2 18.43 18.44 0.0011969 x (by simp) hx hb hu
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact rs1975_psi_rows_bands_3_4 18.44 18.45 0.0011924 x (by simp) hx hb hu
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact rs1975_psi_rows_bands_3_4 18.45 18.5 0.0011878 x (by simp) hx hb hu
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact rs1975_psi_rows_bands_5_6 18.5 18.7 0.0011653 x (by simp) hx hb hu
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact rs1975_psi_rows_bands_5_6 18.7 19 0.0010800 x (by simp) hx hb hu
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact rs1975_psi_rows_bands_7_8 19 19.5 0.00096459 x (by simp) hx hb hu
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact rs1975_psi_rows_bands_7_8 19.5 20 0.00080243 x (by simp) hx hb hu
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact rs1975_psi_rows_band_9 20 21 0.00065941 x (by simp) hx hb hu

end LeanLab.RieselVaughan1983.Task600

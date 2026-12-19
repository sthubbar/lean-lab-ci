/-
Split of `LEAF_g_piece_window_norm_sq_expansion` in
`LeanLab.BHP1997.SPLIT_LEAF_g_piece_window_off_diagonal_bound` into five leaves.

The target expands the squared norm of the moving-window sum over an arbitrary
finite index set and complex coefficient family into its diagonal square-norm
mass and the ordered unequal-index correlation terms.

The first leaf expands the squared norm of a finite sum into the full double sum
of real correlation terms. The second leaf identifies each diagonal product
term with the squared norm of the corresponding coefficient. The third leaf
splits that double sum into its diagonal part and the erased off-diagonal part.
The fourth leaf rewrites the filtered sum of real terms as a sum with an
indicator. The fifth leaf rewrites the off-diagonal filtered double sum as a
sum over the ambient finite set with the moving-window predicate built into the
indicator. The assembly below uses only these five leaves and never invokes the
target.
-/
import LeanLab.BHP1997.SPLIT_LEAF_g_piece_window_off_diagonal_bound

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF 1 of 5. Step: expand the squared norm of a finite sum of complex
coefficients into the full double sum of real product terms, by writing the
square as the real part of the product with the conjugate. -/
theorem LEAF_g_piece_window_norm_sq_double_sum
    (ι : Type*) [DecidableEq ι] (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, (f i * (starRingEnd ℂ) (f j)).re := by
  classical
  rw [Complex.sq_norm]
  have h := congrArg Complex.re (Complex.mul_conj (∑ i ∈ s, f i))
  simp only [Complex.ofReal_re] at h
  rw [← h]
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
  rw [Finset.sum_comm]

/-- LEAF 2 of 5. Step: identify the diagonal product term of a complex
coefficient with its squared norm. -/
theorem LEAF_g_piece_window_diag_term_re
    (ι : Type*) (f : ι → ℂ) (i : ι) :
    (f i * (starRingEnd ℂ) (f i)).re = ‖f i‖ ^ 2 := by
  simpa only [Complex.ofReal_re, Complex.normSq_eq_norm_sq] using
    congrArg Complex.re (Complex.mul_conj (f i))

/-- LEAF 3 of 5. Step: split the full double sum of real terms into the sum of
its diagonal terms and the sum over erased off-diagonal indices. -/
theorem LEAF_g_piece_window_double_sum_diag_split
    (ι : Type*) [DecidableEq ι] (s : Finset ι) (g : ι → ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, g i j =
      (∑ i ∈ s, g i i) + ∑ i ∈ s, ∑ j ∈ s.erase i, g i j := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_erase_add _ _ hi]
  rw [add_comm]

/-- LEAF 4 of 5. Step: rewrite the sum over a filtered finite set as a sum over
the ambient finite set with an indicator factor. -/
theorem LEAF_g_piece_window_filter_sum
    (α : Type*) (s : Finset α) (P : α → Prop) [DecidablePred P] (f : α → ℝ) :
    ∑ x ∈ s.filter P, f x = ∑ x ∈ s, if P x then f x else 0 := by
  rw [Finset.sum_filter]

/-- LEAF 5 of 5. Step: rewrite the filtered off-diagonal double sum over erased
indices as a double sum over the ambient finite set with the predicate built
into the indicator. -/
theorem LEAF_g_piece_window_filter_offdiag_sum
    (α : Type*) [DecidableEq α] (s : Finset α) (P : α → Prop) [DecidablePred P]
    (g : α → α → ℝ) :
    ∑ m ∈ s.filter P, ∑ n ∈ (s.filter P).erase m, g m n =
      ∑ m ∈ s, ∑ n ∈ s.filter (fun n => n ≠ m), if P m ∧ P n then g m n else 0 := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases hmu : P m
  · have hset : (s.filter P).erase m =
        (s.filter (fun n => n ≠ m)).filter P := by
      ext n
      simp only [Finset.mem_erase, Finset.mem_filter]
      tauto
    rw [hset, Finset.sum_filter]
    simp [hmu]
  · simp [hmu]

/-- The target statement, assembled from the five leaves with no sorry. The
pointwise expansion, the diagonal extraction, the split into diagonal and
off-diagonal sums, the filter-to-indicator rewrite for the diagonal mass and
the filter-to-indicator rewrite for the off-diagonal double sum identify the
squared norm of the filtered window sum with the diagonal square-norm sum plus
the ordered unequal-index correlation sum. No step uses the target theorem. -/
theorem LEAF_g_piece_window_norm_sq_expansion_split
    (S : Finset ℕ) (c : ℕ → ℂ) (z u : ℝ) :
    ‖∑ m ∈ S.filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z), c m‖ ^ 2 =
      (∑ m ∈ S, if u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z then ‖c m‖ ^ 2 else 0) +
      ∑ m ∈ S, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
        if (u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z) ∧
            (u ≤ (n : ℝ) ∧ (n : ℝ) ≤ u + u * z) then
          (c m * (starRingEnd ℂ) (c n)).re
        else 0 := by
  classical
  let P : ℕ → Prop := fun m => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z
  let g : ℕ → ℕ → ℝ := fun m n => (c m * (starRingEnd ℂ) (c n)).re
  have hfull := LEAF_g_piece_window_norm_sq_double_sum (s := S.filter P) (f := c)
  have hsplit := LEAF_g_piece_window_double_sum_diag_split (s := S.filter P) (g := g)
  have hdiagterm : ∑ m ∈ S.filter P, g m m = ∑ m ∈ S.filter P, ‖c m‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro m _
    exact LEAF_g_piece_window_diag_term_re ℕ c m
  have hdiag := LEAF_g_piece_window_filter_sum (s := S) (P := P) (f := fun m => ‖c m‖ ^ 2)
  have hoff := LEAF_g_piece_window_filter_offdiag_sum (s := S) (P := P) (g := g)
  calc
    ‖∑ m ∈ S.filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z), c m‖ ^ 2
        = ∑ m ∈ S.filter P, ∑ n ∈ S.filter P, g m n := hfull
    _ = (∑ m ∈ S.filter P, g m m) +
          ∑ m ∈ S.filter P, ∑ n ∈ (S.filter P).erase m, g m n := hsplit
    _ = (∑ m ∈ S.filter P, ‖c m‖ ^ 2) +
          ∑ m ∈ S.filter P, ∑ n ∈ (S.filter P).erase m, g m n := by rw [hdiagterm]
    _ = (∑ m ∈ S, if P m then ‖c m‖ ^ 2 else 0) +
          ∑ m ∈ S.filter P, ∑ n ∈ (S.filter P).erase m, g m n := by rw [hdiag]
    _ = (∑ m ∈ S, if P m then ‖c m‖ ^ 2 else 0) +
          ∑ m ∈ S, ∑ n ∈ S.filter (fun n => n ≠ m),
            if P m ∧ P n then g m n else 0 := by rw [hoff]

end LeanLab.BHP1997.DecompC165d

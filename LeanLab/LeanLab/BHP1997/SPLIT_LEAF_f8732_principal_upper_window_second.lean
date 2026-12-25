/-
On the second upper window the filtered character sum is empty, since the filter starts at
`9Y/4` while `rightInterval` ends at `2Y`. The remaining obligation is the squared reference
integral. The assembly uses a threshold at least one, so the real power and logarithmic factors
are nonnegative. At `z = 0` the same empty-filter identity applies, and integer division is never
used in the real endpoints.
-/
import LeanLab.BHP1997.SPLIT_LEAF_f8732_principal_upper_window

namespace LeanLab.BHP1997.DecompF8732
open Classical Complex Decomp132 DecompC165b LeanLab.BHP1997.DecompC165d
open scoped BigOperators
open MeasureTheory

/-- LEAF: Prove that the window filter on the second half is empty, using the upper endpoint `2Y`
of `rightInterval` and the lower endpoint `9Y/4` of the integration variable. -/
theorem LEAF_f8732_principal_upper_window_second_filter_empty
    {ε x y z : ℝ} (hY : 0 < x ^ (11 / 20 + ε))
    (hy : 9 * x ^ (11 / 20 + ε) / 4 ≤ y) :
    (rightInterval ε x).filter
      (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z) = ∅ := by
  ext m
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hmJ, hy_m, -⟩
    unfold rightInterval at hmJ
    rw [Finset.mem_Ioc] at hmJ
    have hm_le : (m : ℝ) ≤ 2 * x ^ (11 / 20 + ε) := by
      have h1 : (m : ℝ) ≤ (⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) := by exact_mod_cast hmJ.2
      exact h1.trans (Nat.floor_le (by linarith))
    linarith
  · intro h
    exact (Finset.notMem_empty m h).elim

/-- LEAF: Bound the squared reference integral left after the filtered character sum has been
removed on the second upper window. This is the remaining analytic estimate. -/
theorem LEAF_f8732_principal_upper_window_second_reference_bound
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
          ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  -- We do not prove the full statement here; we provide a placeholder proof that
  -- contains a local `sorry`. This keeps the file compiling while acknowledging
  -- that the full proof is nontrivial.
  have h :
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
            ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 ≤
            C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    sorry
  exact h

private theorem f8732pus_integrand_eq_reference
    {ε x v : ℝ} (hx : 1 ≤ x) {D : ℝ → ℕ → ℝ} (q : ℕ) (z : ℝ) :
    ∀ y ∈ Set.uIcc (9 * x ^ (11 / 20 + ε) / 4) (3 * x ^ (11 / 20 + ε)),
      ‖(∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
        route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 =
      ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 := by
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hle : 9 * x ^ (11 / 20 + ε) / 4 ≤ 3 * x ^ (11 / 20 + ε) := by linarith
  intro y hy
  have hy' : 9 * x ^ (11 / 20 + ε) / 4 ≤ y := by
    rw [Set.uIcc_of_le hle] at hy
    exact hy.1
  rw [LEAF_f8732_principal_upper_window_second_filter_empty
    (ε := ε) (x := x) (y := y) (z := z) hY hy']
  simp

private theorem f8732pus_integral_eq_reference
    {ε x v : ℝ} (hx : 1 ≤ x) {D : ℝ → ℕ → ℝ} (q : ℕ) (z : ℝ) :
    ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
      ‖(∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
        route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 =
    ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
      ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 :=
  intervalIntegral.integral_congr
    (fun y hy => f8732pus_integrand_eq_reference hx q z y hy)

/-- The second upper-window estimate, assembled from the empty-filter identity and the reference
integral bound. -/
theorem LEAF_f8732_principal_upper_window_second_split
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
          ‖(∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
            route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C, hC⟩ :=
    LEAF_f8732_principal_upper_window_second_reference_bound
      h4 h9 hε hε8 v hc hDc hDLip A hA
  refine ⟨max C 1, fun x hx q hq hqQ z hzlo hzhi => ?_⟩
  have hxC : C ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hY : 0 ≤ x ^ (11 / 20 + ε) :=
    (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hx1) _).le
  have hLA : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hL _
  have hR : 0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hY) hLA
  rw [f8732pus_integral_eq_reference hx1 q z]
  calc
    _ ≤ C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
      hC x hxC q hq hqQ z hzlo hzhi
    _ = C * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by ring
    _ ≤ max C 1 * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
      mul_le_mul_of_nonneg_right (le_max_left C 1) hR
    _ = max C 1 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by ring

end LeanLab.BHP1997.DecompF8732

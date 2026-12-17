/-
Split of the sealed mean-square estimate into its principal-character contribution and the
sum over nonprincipal characters. On the latter the delta factor is zero. The glue bounds the
full sum by one principal term plus the nonprincipal sum, whether or not the principal character
belongs to the given exceptional family.

The two leaves are open; the sum decomposition and the assembly are fully proved.
-/
import LeanLab.BHP1997.DecompF8732

namespace LeanLab.BHP1997.DecompF8732
open Classical Complex Decomp132 DecompC165b LeanLab.BHP1997.DecompC165d
open scoped BigOperators
open MeasureTheory

/-- A finite sum of nonnegative terms is at most its principal term together with the sum over
nonprincipal terms. This also covers the case where the principal term is absent. -/
private theorem f8732_sum_le_principal_add_nonprincipal {q : ℕ}
    (E : Finset (DirichletCharacter ℂ q)) (f : DirichletCharacter ℂ q → ℝ)
    (hf : ∀ χ, 0 ≤ f χ) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E, f χ ≤
      f 1 + ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E).filter
        (fun χ => χ ≠ 1), f χ := by
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E)
    (fun χ => χ = 1)]
  gcongr
  calc
    ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E).filter (fun χ => χ = 1), f χ
        ≤ ∑ χ ∈ ({1} : Finset (DirichletCharacter ℂ q)), f χ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro χ hχ
            simp only [Finset.mem_filter] at hχ
            simp [hχ.2]
          · intro χ _ _; exact hf χ
    _ = f 1 := by simp

/-- LEAF: Bound the single principal-character integral, keeping the contour main term. This is
the one remaining term after the nonprincipal characters have been removed from the full sum. -/
theorem LEAF_f8732_mean_square_sum_principal
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖(∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
            route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: Bound the sum over nonprincipal characters outside the given exceptional family. The
delta factor vanishes on every summand, so only the squared window character sums remain. -/
theorem LEAF_f8732_mean_square_sum_nonprincipal
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
            (fun χ => χ ≠ 1),
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q)‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- The sealed estimate, assembled from its principal and nonprincipal parts. -/
theorem LEAF_f8732_mean_square_sum_split
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖(∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q)) -
              Thm2.delta χ * route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 ≤
            C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C1, hC1⟩ :=
    LEAF_f8732_mean_square_sum_principal h4 h9 hε hε8 v hc hDc hDLip A hA
  obtain ⟨C2, hC2⟩ :=
    LEAF_f8732_mean_square_sum_nonprincipal h4 h9 hε hε8 v hc hDc hDLip E A hA
  refine ⟨|C1| + |C2| + 2, fun x hx q hq hqQ z hzlo hzhi => ?_⟩
  have hx1 : C1 ≤ x := by linarith [le_abs_self C1, abs_nonneg C2]
  have hx2 : C2 ≤ x := by linarith [le_abs_self C2, abs_nonneg C1]
  have hxg : 1 < x := by linarith [abs_nonneg C1, abs_nonneg C2]
  have hp := hC1 x hx1 q hq hqQ z hzlo hzhi
  have hn := hC2 x hx2 q hq hqQ z hzlo hzhi
  have hY : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
  have hL : 0 ≤ Real.log x := Real.log_nonneg hxg.le
  have hLA : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hL _
  have hR : 0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hY) hLA
  have hab : x ^ (11 / 20 + ε) / 2 ≤ 3 * x ^ (11 / 20 + ε) := by linarith
  have hint : ∀ χ : DirichletCharacter ℂ q,
      0 ≤ ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖(∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q)) -
          Thm2.delta χ * route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 :=
    fun χ => intervalIntegral.integral_nonneg hab (fun u _ => by positivity)
  have hdecomp := f8732_sum_le_principal_add_nonprincipal (E A x q) _ hint
  have hconv :
      ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
          (fun χ => χ ≠ 1),
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖(∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q)) -
            Thm2.delta χ * route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 =
      ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
          (fun χ => χ ≠ 1),
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun χ hχ => ?_
    have hne : χ ≠ 1 := (Finset.mem_filter.mp hχ).2
    simp [Thm2.delta, hne]
  rw [← hconv] at hn
  have hpC :
      (∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖(∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
          Thm2.delta (1 : DirichletCharacter ℂ q) *
            route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2) ≤
        C1 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    have hd : Thm2.delta (1 : DirichletCharacter ℂ q) = 1 := by simp [Thm2.delta]
    simpa only [hd, one_mul] using hp
  have e : ∀ c' : ℝ,
      c' * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) =
        c' * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
    fun c' => by ring
  rw [e] at hpC hn ⊢
  have hpAbs := hpC.trans (mul_le_mul_of_nonneg_right (le_abs_self C1) hR)
  have hnAbs := hn.trans (mul_le_mul_of_nonneg_right (le_abs_self C2) hR)
  calc
    _ ≤ _ := hdecomp
    _ ≤ |C1| * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) +
          |C2| * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
      add_le_add hpAbs hnAbs
    _ = (|C1| + |C2|) *
          (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by ring
    _ ≤ (|C1| + |C2| + 2) *
          (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
      mul_le_mul_of_nonneg_right (by linarith) hR

end LeanLab.BHP1997.DecompF8732

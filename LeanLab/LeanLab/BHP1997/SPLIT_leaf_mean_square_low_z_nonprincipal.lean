/-
Split of the non-principal shortest-window mean square into two adjacent z bands.
Each leaf keeps its own exceptional family and its own count. The assembly takes
the union of the families, uses nonnegativity to restrict the sum, and selects
the band containing z. The leaves are open; the glue and assembly are complete.
-/
import LeanLab.BHP1997.SPLIT_leaf_mean_square_low_z

namespace LeanLab.BHP1997.LowerShortC165
open Classical Complex Decomp132 DecompC165b DecompC165d
open scoped BigOperators
set_option maxHeartbeats 400000

/-! ### Glue, fully proved -/

/-- Dropping more characters from a filtered complement leaves fewer terms in the sum, and every
term here is nonnegative. -/
private theorem sum_compl_filter_mono {q : ℕ} {f : DirichletCharacter ℂ q → ℝ}
    {E E' : Finset (DirichletCharacter ℂ q)} (h : E' ⊆ E) (hf : ∀ χ, 0 ≤ f χ) :
    ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E).filter (fun χ => χ ≠ 1), f χ ≤
      ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E').filter
        (fun χ => χ ≠ 1), f χ := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun χ _ _ => hf χ)
  intro χ hχ
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hχ ⊢
  exact ⟨fun hh => hχ.1 (h hh), hχ.2⟩

/-- The cardinality of a union is at most the sum of the two cardinalities. -/
private theorem card_union_le_real {α : Type*} [DecidableEq α] (s t : Finset α) :
    ((s ∪ t).card : ℝ) ≤ (s.card : ℝ) + (t.card : ℝ) := by
  have h : (s ∪ t).card ≤ s.card + t.card := Finset.card_union_le _ _
  exact_mod_cast h

/-! ### Leaves -/

/-- LEAF: the lower sub-band of the shortest-window range. This step supplies
an exceptional family with its cardinality bound and the non-principal squared
mean-square estimate while z stays between the sealed lower endpoint and the
midpoint q * sieveQ ε x / (2 * x ^ (11 / 20 + ε)). -/
theorem leaf_mean_square_low_z_nonprincipal_lower_band (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ (q * sieveQ ε x : ℝ) / (2 * x ^ (11 / 20 + ε)) →
          ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
              (fun χ => χ ≠ 1),
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
                  Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: the upper sub-band of the shortest-window range. This step supplies
an exceptional family with its cardinality bound and the non-principal squared
mean-square estimate while z stays between the midpoint
q * sieveQ ε x / (2 * x ^ (11 / 20 + ε)) and the sealed upper endpoint. -/
theorem leaf_mean_square_low_z_nonprincipal_upper_band (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (2 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ (q * sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) →
          ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
              (fun χ => χ ≠ 1),
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
                  Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-! ### Assembly -/

theorem leaf_mean_square_low_z_nonprincipal_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ (q * sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) →
          ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
              (fun χ => χ ≠ 1),
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
                  Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨E1, hE1⟩ :=
    leaf_mean_square_low_z_nonprincipal_lower_band h4 h9 ω hω hz hε hε8
  obtain ⟨E2, hE2⟩ :=
    leaf_mean_square_low_z_nonprincipal_upper_band h4 h9 ω hω hz hε hε8
  refine ⟨fun A x q => E1 A x q ∪ E2 A x q, fun A hA => ?_⟩
  obtain ⟨C1, hC1⟩ := hE1 A hA
  obtain ⟨C2, hC2⟩ := hE2 A hA
  refine ⟨|C1| + |C2| + 2, fun x hx q hq hqQ => ?_⟩
  have hx1 : C1 ≤ x := by linarith [le_abs_self C1, abs_nonneg C2]
  have hx2 : C2 ≤ x := by linarith [le_abs_self C2, abs_nonneg C1]
  have hxg : 1 < x := by linarith [abs_nonneg C1, abs_nonneg C2]
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg hxg.le
  have hqh : (0 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hl2 : (0 : ℝ) ≤ Real.log x ^ (-2 * A) := Real.rpow_nonneg hL0 _
  have hx0 : 0 ≤ x := by linarith
  have hY : (0 : ℝ) ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg hx0 _
  have hq2 : (0 : ℝ) ≤ ((q : ℝ) * sieveQ ε x) ^ 2 := sq_nonneg _
  have hLA : (0 : ℝ) ≤ Real.log x ^ (-A) := Real.rpow_nonneg hL0 _
  obtain ⟨hcard1, hsum1⟩ := hC1 x hx1 q hq hqQ
  obtain ⟨hcard2, hsum2⟩ := hC2 x hx2 q hq hqQ
  refine ⟨?_, fun z hzlo hzhi => ?_⟩
  · have hR : (0 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) :=
      mul_nonneg hqh hl2
    have hfac1 : ((E1 A x q).card : ℝ) ≤
        C1 * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := by
      simpa only [mul_assoc] using hcard1
    have hfac2 : ((E2 A x q).card : ℝ) ≤
        C2 * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := by
      simpa only [mul_assoc] using hcard2
    have hKc : (C1 + C2) * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) ≤
        (|C1| + |C2| + 2) * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :=
      mul_le_mul_of_nonneg_right
        (by linarith [le_abs_self C1, le_abs_self C2, abs_nonneg C1, abs_nonneg C2]) hR
    calc (((E1 A x q ∪ E2 A x q).card : ℝ))
        ≤ ((E1 A x q).card : ℝ) + ((E2 A x q).card : ℝ) := card_union_le_real _ _
      _ ≤ C1 * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) +
            C2 * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :=
          add_le_add hfac1 hfac2
      _ = (C1 + C2) * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := by ring
      _ ≤ (|C1| + |C2| + 2) * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := hKc
      _ = (|C1| + |C2| + 2) * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by ring
  · have hint : ∀ χ : DirichletCharacter ℂ q,
        0 ≤ ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
                  Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 := fun χ =>
      intervalIntegral.integral_nonneg (by linarith) (fun u _ => by positivity)
    have hR0 : (0 : ℝ) ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
        Real.log x ^ (-A) := mul_nonneg (mul_nonneg hq2 hY) hLA
    have hKc : ∀ C0 : ℝ, C0 ≤ |C1| + |C2| + 2 →
        C0 * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) ≤
          (|C1| + |C2| + 2) * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
            Real.log x ^ (-A)) := fun C0 hC0 =>
      mul_le_mul_of_nonneg_right hC0 hR0
    by_cases hz3 : z ≤ (q * sieveQ ε x : ℝ) / (2 * x ^ (11 / 20 + ε))
    · have hmono := sum_compl_filter_mono (f := fun χ : DirichletCharacter ℂ q =>
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
                Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2)
        (E := E1 A x q ∪ E2 A x q) (E' := E1 A x q)
        Finset.subset_union_left hint
      have hb := hsum1 z hzlo hz3
      have hstep : ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E1 A x q).filter
            (fun χ => χ ≠ 1),
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
                Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2
          ≤ (|C1| + |C2| + 2) * ((q : ℝ) * sieveQ ε x) ^ 2 *
              x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
        refine hb.trans ?_
        calc C1 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)
            = C1 * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
                Real.log x ^ (-A)) := by ring
          _ ≤ (|C1| + |C2| + 2) * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
                Real.log x ^ (-A)) :=
              hKc C1 (by linarith [le_abs_self C1, abs_nonneg C2])
          _ = (|C1| + |C2| + 2) * ((q : ℝ) * sieveQ ε x) ^ 2 *
                x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by ring
      exact hmono.trans hstep
    · push_neg at hz3
      have hmono := sum_compl_filter_mono (f := fun χ : DirichletCharacter ℂ q =>
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
                Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2)
        (E := E1 A x q ∪ E2 A x q) (E' := E2 A x q)
        Finset.subset_union_right hint
      have hb := hsum2 z hz3.le hzhi
      have hstep : ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E2 A x q).filter
            (fun χ => χ ≠ 1),
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
                Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2
          ≤ (|C1| + |C2| + 2) * ((q : ℝ) * sieveQ ε x) ^ 2 *
              x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
        refine hb.trans ?_
        calc C2 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)
            = C2 * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
                Real.log x ^ (-A)) := by ring
          _ ≤ (|C1| + |C2| + 2) * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
                Real.log x ^ (-A)) :=
              hKc C2 (by linarith [le_abs_self C2, abs_nonneg C1, abs_nonneg C2])
          _ = (|C1| + |C2| + 2) * ((q : ℝ) * sieveQ ε x) ^ 2 *
                x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by ring
      exact hmono.trans hstep

end LeanLab.BHP1997.LowerShortC165

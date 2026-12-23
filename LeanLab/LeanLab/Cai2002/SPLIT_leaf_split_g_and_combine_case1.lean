/-
Split of leaf_split_g_and_combine_case1 into two leaves: the coprime removal
estimate and the dyadic block estimate.  The assembly combines the two leaves
through the triangle inequality and a dyadic split over Nat.log 2.

No definitions added. AI wrote the Lean code.
-/
import LeanLab.Cai2002.SPLIT_LEAF_split_g_and_combine
import LeanLab.Cai2002.SPLIT_leaf_wu_R2_case1_general_coprime_removal

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

/-- Wall for the character-free route, proved with no analytic input: the total
non-coprime von Mangoldt weight over the conductor block is at most a constant times
the block cardinality 4 * Q'^2 times the per-pair removal count.  That scale is
quadratic in Q', so it cannot reach K * Q' * x^theta / log x^(A+5); the gap is the
missing analytic input documented at the remaining sorry below.  AI wrote the Lean code. -/
theorem case1_coprime_removal_count_wall_t12039 (θ ε : ℝ) (hθ2 : θ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ Q' : ℝ, 1 ≤ Q' →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ)
        (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
            ∑ l ∈ Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊,
              ∑ n ∈ ((range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ)).filter
                  (fun n => ¬ n.Coprime (M f χ)),
                ArithmeticFunction.vonMangoldt n
          ≤ C * (4 * Q' ^ 2) *
            (Real.log x ^ 3 * (x ^ θ * ((⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ : ℕ) : ℝ) / x + 1)) := by
  obtain ⟨C, hC, HC⟩ := leaf_wu_R2_case1_general_removal_count
  refine ⟨C, hC, 2, fun x hx => ?_⟩
  intro Q' hQ'1 M H Z hMHZ
  have hx1 : 1 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  set LL := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ with hLL
  have hLLle : (LL : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) :=
    Nat.floor_le (Real.rpow_nonneg hxpos.le _)
  have hLLx : (LL : ℝ) ≤ x := hLLle.trans (by
    calc x ^ ((5 * θ - 3) / 2 - ε) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x := Real.rpow_one x)
  have hterm : ∀ (f : ℕ) (χ : DirichletCharacter ℂ f),
      ∑ l ∈ Icc 1 LL,
        ∑ n ∈ ((range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ)).filter
            (fun n => ¬ n.Coprime (M f χ)), ArithmeticFunction.vonMangoldt n
      ≤ C * Real.log x ^ 3 * (x ^ θ * (LL : ℝ) / x + 1) := by
    intro f χ
    obtain ⟨hM1, hMx, hH0, hHy, hZ1, hZ2⟩ := hMHZ f χ
    have hHx : H f χ ≤ x := hHy.trans (by
      calc x ^ θ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hθ2
        _ = x := Real.rpow_one x)
    have hraw := HC x hx (M f χ) LL hM1 hMx hLLx (Z f χ) (H f χ) hZ1 hZ2 hH0 hHx
    have hmono : H f χ * (LL : ℝ) / x + 1 ≤ x ^ θ * (LL : ℝ) / x + 1 := by
      have hle : H f χ * (LL : ℝ) / x ≤ x ^ θ * (LL : ℝ) / x := by gcongr
      linarith
    have hC3 : 0 ≤ C * Real.log x ^ 3 := by positivity
    exact hraw.trans (mul_le_mul_of_nonneg_left hmono hC3)
  have hcard := leaf_wu_R2_case1_general_block_card Q' hQ'1
  calc ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
            ∑ l ∈ Icc 1 LL,
              ∑ n ∈ ((range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ)).filter
                  (fun n => ¬ n.Coprime (M f χ)),
                ArithmeticFunction.vonMangoldt n
      ≤ ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
            C * Real.log x ^ 3 * (x ^ θ * (LL : ℝ) / x + 1) :=
          Finset.sum_le_sum (fun f _ => Finset.sum_le_sum (fun χ _ => hterm f χ))
    _ = (∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            (((univ : Finset (DirichletCharacter ℂ f)).filter
              (fun χ => χ.IsPrimitive)).card : ℝ)) *
          (C * Real.log x ^ 3 * (x ^ θ * (LL : ℝ) / x + 1)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun f _ => ?_)
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ C * (4 * Q' ^ 2) *
            (Real.log x ^ 3 * (x ^ θ * (LL : ℝ) / x + 1)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)

/-- LEAF: Remove the common-factor restriction from the inner exponential sum.  The
remaining unrestricted sum is kept explicitly, and the total non-coprime contribution
over the conductor block is bounded by the logarithmically small error. -/
theorem leaf_split_g_and_combine_case1_coprime_removal :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A →
      ∀ B : ℝ, 0 < B → ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) → (∀ l : ℕ, x ^ (1 / 2 + ε) < (l : ℝ) → g l = 0) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, 1 ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B →
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤
          (∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                  (fun l => l.Coprime (M f χ)),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) +
          K * Q' * x ^ θ / Real.log x ^ (A + 5) := by
  intro θ ε A hε hθ1 hθ2 hA B hB
  refine ⟨1, by norm_num, 2, fun x hx => ?_⟩
  intro x hx g hg hgs M H Z hMHZ Q' hQ'1 hQQ
  -- Per conductor and character, the restricted sum is at most the unrestricted sum
  -- plus the non-coprime von Mangoldt weight; this is the proved sibling leaf
  -- leaf_wu_R2_case1_general_removal_pointwise, which needs no analytic input.
  refine le_trans (Finset.sum_le_sum (fun f _ => Finset.sum_le_sum (fun χ _ =>
    leaf_wu_R2_case1_general_removal_pointwise g hg _
      (M f χ) χ (Z f χ) (H f χ)))) ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  refine add_le_add le_rfl ?_
  -- MISSING ANALYTIC INPUT.  What is left is the total non-coprime von Mangoldt
  -- weight over the conductor block.  The proved wall lemma above shows the
  -- character-free route only reaches a constant times 4 * Q'^2 * log x^3 *
  -- (x^(theta-1) * L + 1), which overshoots K * Q' * x^theta / log x^(A+5) by a
  -- factor of order Q' * x^epsilon times a power of log x.  Closing this step needs
  -- cancellation of Lambda(n) * chi(n) sums of PNT-in-arithmetic-progressions
  -- strength, which Mathlib does not have; see PROGRESS.md.
  sorry

/-- LEAF: Bound one dyadic block of the unrestricted exponential sum.  For a fixed
binary logarithm j, the terms with Nat.log 2 l = j satisfy the estimate with one
additional logarithm in the denominator. -/
theorem leaf_split_g_and_combine_case1_dyadic_block :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) → (∀ l : ℕ, x ^ (1 / 2 + ε) < (l : ℝ) → g l = 0) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, Real.log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B →
      ∀ j : ℕ, 2 ^ j ≤ ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ →
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                  (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          K * Q' * x ^ θ / Real.log x ^ (A + 6) := by
  sorry

/-- Assemble the coprimality error and all dyadic blocks.  There are at most a fixed
multiple of Real.log x nonempty blocks, which accounts for the one-logarithm difference
between the two leaf estimates. -/
theorem leaf_split_g_and_combine_case1_split : ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) → (∀ l : ℕ, x ^ (1 / 2 + ε) < (l : ℝ) → g l = 0) → ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ), (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B ∧ 0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) → ∀ Q' : ℝ, Real.log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B → ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)), ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤ K * Q' * x ^ θ / Real.log x ^ (A + 5) := by
  classical
  intro θ ε A hε hθ1 hθ2 hA
  obtain ⟨B, hB, r, hr, K1, hK1, x1, H1⟩ :=
    leaf_split_g_and_combine_case1_dyadic_block θ ε A hε hθ1 hθ2 hA
  obtain ⟨K2, hK2, x2, H2⟩ :=
    leaf_split_g_and_combine_case1_coprime_removal θ ε A hε hθ1 hθ2 hA B hB
  set c : ℝ := 1 + 1 / Real.log 2 with hc
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc0 : 0 < c := by positivity
  refine ⟨B, hB, r, hr, K2 + c * K1, by positivity,
    max (max x1 x2) (Real.exp 1), ?_⟩
  intro x hx g hg hgs M H Z hMHZ Q' hFQ' hQQ
  have hx1' : x1 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hx2' : x2 ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hxe : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxe
  have hL1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log ( Real.exp_pos 1) hxe
  have hLpos : 0 < Real.log x := by linarith
  have hx1 : 1 ≤ x := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hQ'1 : 1 ≤ Q' := (Real.one_le_rpow hL1 hr.le).trans hFQ'
  set LL : ℕ := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ with hLL
  set J : ℕ := Nat.log 2 LL + 1 with hJ
  set Sn : (f : ℕ) → DirichletCharacter ℂ f → ℕ → ℂ := fun f χ l =>
    (g l : ℂ) * χ (l : ZMod f) *
      ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
          Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) with hSn
  have hrem := H2 x hx2' g hg hgs M H Z hMHZ Q' hQ'1 hQQ
  have hsplit : ∀ (f : ℕ) (χ : DirichletCharacter ℂ f),
      ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ)), Sn f χ l‖ ≤
        ∑ j ∈ range J, ‖∑ l ∈ (Icc 1 LL).filter
            (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), Sn f χ l‖ := by
    intro f χ
    have hmaps : ∀ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ)),
        Nat.log 2 l ∈ range J := by
      intro l hl
      rw [Finset.mem_filter, Finset.mem_Icc] at hl
      rw [Finset.mem_range, hJ]
      have := Nat.log_mono_right (b := 2) hl.1.2
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.filter_filter]
  have hj : ∀ j ∈ range J,
      ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖∑ l ∈ (Icc 1 LL).filter
            (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), Sn f χ l‖ ≤
        K1 * Q' * x ^ θ / Real.log x ^ (A + 6) := by
    intro j _
    by_cases h2j : 2 ^ j ≤ LL
    · exact H1 x hx1' g hg hgs M H Z hMHZ Q' hFQ' hQQ j h2j
    · rw [Finset.sum_eq_zero]
      · positivity
      · intro f _
        refine Finset.sum_eq_zero (fun χ _ => ?_)
        rw [Finset.sum_eq_zero, norm_zero]
        intro l hl
        exfalso
        rw [Finset.mem_filter, Finset.mem_Icc] at hl
        have hl0 : l ≠ 0 := by omega
        have := Nat.pow_log_le_self 2 hl0
        rw [hl.2.2] at this
        exact h2j (this.trans hl.1.2)
  have hJle : (J : ℝ) ≤ c * Real.log x := by
    have hlog : (Nat.log 2 LL : ℝ) ≤ Real.log x / Real.log 2 := by
      rcases Nat.eq_zero_or_pos LL with h0 | hpos
      · rw [h0, Nat.log_zero_right]
        simp only [Nat.cast_zero]
        positivity
      · have hp : 2 ^ Nat.log 2 LL ≤ LL := Nat.pow_log_le_self 2 (by omega)
        have hLLx : (LL : ℝ) ≤ x := by
          refine (Nat.floor_le (Real.rpow_nonneg hxpos.le _)).trans ?_
          calc x ^ ((5 * θ - 3) / 2 - ε) ≤ x ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
            _ = x := Real.rpow_one x
        have h2 : ((2 : ℝ) ^ Nat.log 2 LL) ≤ x := by
          exact_mod_cast (show ((2 ^ Nat.log 2 LL : ℕ) : ℝ) ≤ x from
            (Nat.cast_le.mpr hp).trans hLLx)
        have := Real.log_le_log (by positivity) h2
        rw [Real.log_pow] at this
        rw [le_div_iff₀ hlog2]
        exact this
    rw [hJ]
    push_cast
    have : Real.log x / Real.log 2 = 1 / Real.log 2 * Real.log x := by ring
    rw [hc]
    nlinarith
  have hP : 0 < Real.log x ^ (A + 5) := Real.rpow_pos_of_pos hLpos _
  have hpow : Real.log x ^ (A + 6) = Real.log x ^ (A + 5) * Real.log x := by
    rw [show A + 6 = (A + 5) + 1 by ring, Real.rpow_add hLpos, Real.rpow_one]
  have hxθ : 0 ≤ x ^ θ := Real.rpow_nonneg hxpos.le _
  refine hrem.trans ?_
  have hmain : ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
        ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ)), Sn f χ l‖ ≤
      c * K1 * Q' * x ^ θ / Real.log x ^ (A + 5) := by
    calc _ ≤ ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ∑ j ∈ range J, ‖∑ l ∈ (Icc 1 LL).filter
            (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), Sn f χ l‖ :=
          Finset.sum_le_sum (fun f _ => Finset.sum_le_sum (fun χ _ => hsplit f χ))
      _ = ∑ j ∈ range J, ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖∑ l ∈ (Icc 1 LL).filter
            (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), Sn f χ l‖ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun f _ => ?_)
          rw [Finset.sum_comm]
      _ ≤ ∑ j ∈ range J, K1 * Q' * x ^ θ / Real.log x ^ (A + 6) := Finset.sum_le_sum hj
      _ = J * (K1 * Q' * x ^ θ / Real.log x ^ (A + 6)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ c * Real.log x * (K1 * Q' * x ^ θ / Real.log x ^ (A + 6)) :=
          mul_le_mul_of_nonneg_right hJle (by positivity)
      _ = c * K1 * Q' * x ^ θ / Real.log x ^ (A + 5) := by
          rw [hpow]
          field_simp
  have := add_le_add hmain (le_refl (K2 * Q' * x ^ θ / Real.log x ^ (A + 5)))
  calc _ ≤ c * K1 * Q' * x ^ θ / Real.log x ^ (A + 5) +
        K2 * Q' * x ^ θ / Real.log x ^ (A + 5) := this
    _ = (K2 + c * K1) * Q' * x ^ θ / Real.log x ^ (A + 5) := by ring

end LeanLab.Cai2002

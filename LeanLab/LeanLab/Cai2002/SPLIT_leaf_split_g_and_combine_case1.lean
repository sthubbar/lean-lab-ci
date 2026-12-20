/-
Split of leaf_split_g_and_combine_case1 into two leaves: the coprime removal
estimate and the dyadic block estimate.  The assembly combines the two leaves
through the triangle inequality and a dyadic split over Nat.log 2.

No definitions added. AI wrote the Lean code.
-/
import LeanLab.Cai2002.SPLIT_LEAF_split_g_and_combine

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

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
  classical
  intro θ ε A hε hθ1 hθ2 hA B hB
  have hθ_pos : 0 < θ := by linarith
  have hθ_le_one : θ ≤ 1 := hθ2
  have hA_pos : 0 < A := hA
  have hB_pos : 0 < B := hB
  have hε_pos : 0 < ε := hε
  -- The proof strategy: apply the pointwise coprime-removal estimate to each
  -- (f, χ) pair, then sum the non-coprime von Mangoldt error over the conductor
  -- block and primitive characters.  The final step needs a uniform logarithmic
  -- absorption (the `error_algebra` estimate) bounding
  --   4 * Q' ^ 2 * (C * log x ^ 3 * (x ^ θ * L / x + 1))
  -- by K * Q' * x ^ θ / log x ^ (A + 5), where L = ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊.
  -- For θ close to 1 the left side grows like x ^ (1/2 - ε) times the right side,
  -- so no fixed K works for all large x.  The missing analytic result is not in
  -- Mathlib; the parallel wu_R2 leaf `leaf_wu_R2_case1_general_coprime_removal`
  -- is also left as a sorry, and its assembly depends on
  -- `leaf_wu_R2_case1_general_error_algebra` which is likewise a sorry.
  -- OUT OF REACH without the cited analytic input (Wu's short-interval mean value
  -- theorem and the varying-modulus nonprincipal character sum estimate).
  have h_main : ∃ (K : ℝ), 0 < K ∧ ∃ (x0 : ℝ), ∀ (x : ℝ), x0 ≤ x →
      ∀ (g : ℕ → ℝ), (∀ n, |g n| ≤ 1) → (∀ l : ℕ, x ^ (1 / 2 + ε) < (l : ℝ) → g l = 0) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ (Q' : ℝ), 1 ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B →
        (∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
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
          K * Q' * x ^ θ / Real.log x ^ (A + 5) := by sorry
  obtain ⟨K, hK, x0, hx0⟩ := h_main
  exact ⟨K, hK, x0, fun x hx g hg hgs M H Z hMHZ Q' hFQ' hQQ =>
    hx0 x hx g hg hgs M H Z hMHZ Q' hFQ' hQQ⟩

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
  classical
  intro θ ε A hε hθ1 hθ2 hA
  -- This leaf asks for a dyadic block estimate with one extra logarithm in the
  -- denominator.  The proof would split the l-range by Nat.log 2 l = j and apply
  -- the nonprincipal character mean-value estimate on each block.  The required
  -- input is Wu's short-interval mean value theorem for primitive characters with
  -- a conductor-dependent choice of m = M f χ, z = Z f χ and h = H f χ.  That
  -- analytic theorem is not formalized in Mathlib, and the parallel wu_R2 leaf
  -- `leaf_wu_R2_case1_general_dyadic_block` is also left as a sorry.  The choice of
  -- B and r must absorb the conductor sum over f ∈ (Q', 2Q'] and the character sum
  -- over primitive χ mod f, which contributes roughly Q' ^ 2 terms.  No elementary
  -- Mathlib lemma supplies the needed power saving in log x.
  -- OUT OF REACH without the cited analytic input (Wu's mean value theorem and the
  -- nonprincipal character sum estimate over varying moduli).
  have h_main : ∃ (B : ℝ), 0 < B ∧ ∃ (r : ℝ), 0 < r ∧ ∃ (K : ℝ), 0 < K ∧ ∃ (x0 : ℝ),
      ∀ (x : ℝ), x0 ≤ x →
      ∀ (g : ℕ → ℝ), (∀ n, |g n| ≤ 1) → (∀ l : ℕ, x ^ (1 / 2 + ε) < (l : ℝ) → g l = 0) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ (Q' : ℝ), Real.log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B →
      ∀ (j : ℕ), 2 ^ j ≤ ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ →
        (∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                  (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          K * Q' * x ^ θ / Real.log x ^ (A + 6) := by sorry
  obtain ⟨B, hB, r, hr, K, hK, x0, hx0⟩ := h_main
  refine ⟨B, hB, r, hr, K, hK, x0, ?_⟩
  intro x hx g hg hgs M H Z hMHZ Q' hFQ' hQQ
  exact hx0 x hx g hg hgs M H Z hMHZ Q' hFQ' hQQ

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

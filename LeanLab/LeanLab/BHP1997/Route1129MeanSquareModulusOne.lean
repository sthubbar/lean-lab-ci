/-
P0069 Baker Harman Pintz 1997, page 3, display 1.9, condition iv of Theorem 2, read at the
modulus q = 1. For large x the exceptional set at q = 1 is empty, since its size is at most
`C L^(-2A) < 1`, so `Task308.ShortMeanSquare` forces a mean square bound with a saving `L^-A` for
the centred window sums of the bare coefficient over windows of length about `sieveQ`.
This is the clause that the counterexample to `upper_slack_split_mean_square_transfer` violates,
see notes/burst-20261129/BHP1997-s2-18-transfer-false.md. New file, no new definition, no sorry.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.ShortConditions308

namespace LeanLab.BHP1997.Task308
open Classical Complex DecompC165b

/-- P0069 page 3, display 1.9 at q = 1. If the short mean square condition holds for `b` with
density `v`, then for every `A > 0` and all large x with `sieveQ >= 1` the mean square over y of
the window sums of `b x m - v / log Y`, windows `y <= m <= y + y z` with `z` in the range of 1.9
for q = 1, is at most `C sieveQ^2 Y L^-A`. No exceptional character is left at q = 1. PROVED. -/
theorem short_mean_square_modulus_one {ε v : ℝ} {b : ℝ → ℕ → ℝ}
    (h : ShortMeanSquare ε v b) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → 1 ≤ sieveQ ε x →
      ∀ z : ℝ, (sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((b x m : ℂ) - v / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
          C * (sieveQ ε x : ℝ) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨E, hE⟩ := h
  obtain ⟨C, hC⟩ := hE A hA
  set M := max C 1 with hM
  set T := M ^ (1 / (2 * A)) with hT
  have hM1 : 1 ≤ M := le_max_right _ _
  have hT0 : 0 < T := Real.rpow_pos_of_pos (by linarith) _
  refine ⟨max C (Real.exp T + 1), fun x hx hQ z hz1 hz2 => ?_⟩
  have hxC : C ≤ x := le_trans (le_max_left _ _) hx
  have hxe : Real.exp T < x := by
    have := le_trans (le_max_right _ _) hx
    linarith
  have hx0 : 0 < x := lt_trans (Real.exp_pos T) hxe
  have hTL : T < Real.log x := (Real.lt_log_iff_exp_lt hx0).mpr hxe
  have hL0 : 0 < Real.log x := lt_trans hT0 hTL
  obtain ⟨hcard, hms⟩ := hC x hxC 1 le_rfl hQ
  -- the exceptional set at q = 1 is empty
  have hP : M < Real.log x ^ (2 * A) := by
    have h1 : T ^ (2 * A) = M := by
      rw [hT, ← Real.rpow_mul (by linarith)]
      have : 1 / (2 * A) * (2 * A) = 1 := by field_simp
      rw [this, Real.rpow_one]
    rw [← h1]
    exact Real.rpow_lt_rpow hT0.le hTL (by linarith)
  have hsmall : C * (1 : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) < 1 := by
    have e : (-2 * A) = -(2 * A) := by ring
    rw [Real.one_rpow, mul_one, e, Real.rpow_neg hL0.le, ← div_eq_mul_inv,
      div_lt_one (lt_of_le_of_lt (by linarith) hP)]
    exact lt_of_le_of_lt (le_max_left _ _) hP
  have hcard0 : (E A x 1).card = 0 := by
    have h1 : ((E A x 1).card : ℝ) < 1 := by
      have := hcard
      simp only [Nat.cast_one] at this
      exact lt_of_le_of_lt this hsmall
    exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast h1)
  have hEmpty : E A x 1 = ∅ := Finset.card_eq_zero.mp hcard0
  have hms' := hms z (by simpa using hz1) (by simpa using hz2)
  have hs : ∀ (S : Finset (DirichletCharacter ℂ 1)) (f : DirichletCharacter ℂ 1 → ℝ),
      (1 : DirichletCharacter ℂ 1) ∈ S → ∑ χ ∈ S, f χ = f 1 := fun S f h1 =>
    Finset.sum_eq_single_of_mem 1 h1 (fun χ _ hχ => absurd (Subsingleton.elim χ 1) hχ)
  have hgen : ∀ inst : DecidableEq (DirichletCharacter ℂ 1),
      (1 : DirichletCharacter ℂ 1) ∈
        @SDiff.sdiff _ (@Finset.instSDiff _ inst) Finset.univ (E A x 1) := fun inst => by
    rw [Finset.mem_sdiff, hEmpty]
    exact ⟨Finset.mem_univ _, Finset.notMem_empty _⟩
  rw [hs _ _ (hgen _)] at hms'
  have hd : Thm2.delta (1 : DirichletCharacter ℂ 1) = 1 := by
    unfold Thm2.delta; exact if_pos rfl
  have hchi : ∀ m : ℕ, (1 : DirichletCharacter ℂ 1) (m : ZMod 1) = 1 := fun m => by
    rw [Subsingleton.elim (m : ZMod 1) 1, map_one]
  simp only [hd, hchi, mul_one, one_mul, Nat.cast_one] at hms'
  refine le_trans hms' ?_
  have hR : 0 ≤ (sieveQ ε x : ℝ) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hx0.le _))
      (Real.rpow_nonneg hL0.le _)
  have e : ∀ c' : ℝ, c' * (sieveQ ε x : ℝ) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) =
      c' * ((sieveQ ε x : ℝ) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := fun c' => by ring
  rw [e, e]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) hR

end LeanLab.BHP1997.Task308

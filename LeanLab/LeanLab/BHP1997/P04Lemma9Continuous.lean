/-
P0069 pages 11, 22 and 45. Integrate the well-spaced estimate of Lemma 9.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.MeanValue132
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Finset MeasureTheory

/-- Auxiliary to the use of Lemma 9 on P0069 page 45. Either sign of the
nonprincipal partial-sum square integral is bounded by the modulus times the
height and a fixed logarithmic power. CONDITIONAL on Lemma 9. -/
theorem p04_lemma9_nonprincipal_integral (h9 : MeanValue132.Lemma9) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 < C ∧ ∀ {q T : ℕ} [NeZero q] {N x σ : ℝ},
      1 ≤ Real.log x → 2 ≤ x → 2 ≤ (T : ℝ) → (T : ℝ) ≤ x →
      2 ≤ N → N ≤ x → N ≤ (T : ℝ) ^ 2 → q ≤ T → |σ| = 1 →
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in (0 : ℝ)..(T : ℝ), ‖MeanValue132.partialSum N χ (σ * t)‖ ^ 2) ≤
        C * ((q : ℝ) * T) * Real.log x ^ B := by
  obtain ⟨B, C, hB, hC, hbound⟩ := h9
  refine ⟨B + 4, 1 + 3 * C, by positivity, by positivity, ?_⟩
  intro q T hq₀ N x σ hlog hx hT hTx hN hNx hNT hqT hσ
  let X := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1)
  let L := Real.log x
  let K := (q : ℝ) * T
  let f (χ : DirichletCharacter ℂ q) (t : ℝ) :=
    ‖MeanValue132.partialSum N χ (σ * t)‖ ^ 2
  have hL0 : 0 < L := zero_lt_one.trans_le hlog
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq₀.out
  have hqTx : (q : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hqT
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hX : X.card ≤ q := by
    let _ : NeZero (Monoid.exponent (ZMod q)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
    have hφ := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    rw [Nat.card_eq_fintype_card] at hφ
    exact (Finset.card_le_univ X).trans (hφ.symm ▸ Nat.totient_le q)
  have hf (χ : DirichletCharacter ℂ q) : Continuous (f χ) := by
    dsimp [f, MeanValue132.partialSum]
    apply Continuous.pow
    apply Continuous.norm
    apply continuous_finsetSum
    intro n hn
    have hn0 : (n : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.ne_zero_of_lt (Finset.mem_Icc.mp hn).1)
    rw [show (fun t : ℝ => χ (n : ZMod q) / (n : ℂ) ^ Thm4.half (σ * t)) =
        fun t : ℝ => χ (n : ZMod q) / Complex.exp (Complex.log (n : ℂ) * Thm4.half (σ * t)) by
          funext t
          rw [Complex.cpow_def_of_ne_zero hn0]]
    apply continuous_const.div
    · unfold Thm4.half
      fun_prop
    · exact fun _ => Complex.exp_ne_zero _
  let g (u : ℝ) := ∑ j ∈ Finset.range T, ∑ χ ∈ X, f χ ((j : ℝ) + u)
  have hg : Continuous g := by
    apply continuous_finsetSum
    intro j _
    apply continuous_finsetSum
    intro χ _
    exact (hf χ).comp (by fun_prop)
  have hsl (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      g u ≤ (1 + 3 * C) * K * L ^ (B + 4) := by
    let P := (Finset.range T) ×ˢ X
    let F (p : ℕ × DirichletCharacter ℂ q) := (σ * ((p.1 : ℝ) + u), p.2)
    let S := P.image F
    have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
    have hFinj : Function.Injective F := by
      intro p p' heq
      have h0 := congrArg Prod.fst heq
      have h1 := congrArg Prod.snd heq
      change σ * ((p.1 : ℝ) + u) = σ * ((p'.1 : ℝ) + u) at h0
      have hcast := add_right_cancel (mul_left_cancel₀ hσ0 h0)
      exact Prod.ext (by exact_mod_cast hcast) h1
    have hSep : Thm4.WellSpaced S := by
      intro p hp p' hp' hne hχ
      obtain ⟨⟨j, χ⟩, hj, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨⟨j', χ'⟩, hj', rfl⟩ := Finset.mem_image.mp hp'
      change χ = χ' at hχ
      subst χ'
      have hjj : j ≠ j' := fun h => hne (by cases h; rfl)
      change 1 ≤ |σ * ((j : ℝ) + u) - σ * ((j' : ℝ) + u)|
      rw [← mul_sub, add_sub_add_right_eq_sub, abs_mul, hσ, one_mul]
      rcases lt_or_gt_of_ne hjj with hjj | hjj
      · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hjj.le))]
        have hgap : (j : ℝ) + 1 ≤ (j' : ℝ) := by exact_mod_cast hjj
        linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hjj.le))]
        have hgap : (j' : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hjj
        linarith
    have hHeight : ∀ p ∈ S, |p.1| ≤ (T : ℝ) := by
      intro p hp
      obtain ⟨⟨j, χ⟩, hj, rfl⟩ := Finset.mem_image.mp hp
      have hj' := Finset.mem_range.mp (Finset.mem_product.mp hj).1
      have hgap : (j : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast hj'
      change |σ * ((j : ℝ) + u)| ≤ (T : ℝ)
      rw [abs_mul, hσ, one_mul, abs_of_nonneg (add_nonneg (Nat.cast_nonneg _) hu.1)]
      linarith [hu.2]
    have hχ : ∀ p ∈ S, p.2 ≠ 1 := by
      intro p hp
      obtain ⟨⟨j, χ⟩, hj, rfl⟩ := Finset.mem_image.mp hp
      exact (Finset.mem_filter.mp (Finset.mem_product.mp hj).2).2
    have hcard : (S.card : ℝ) ≤ K := by
      rw [Finset.card_image_of_injective _ hFinj, Finset.card_product, Finset.card_range, Nat.cast_mul]
      dsimp [K]
      exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hX) (Nat.cast_nonneg T)).trans_eq (mul_comm _ _)
    have hrem : MeanValue132.remainder x N T S ≤ 2 * K * L ^ (4 : ℕ) := by
      have hq2 : (q : ℝ) ^ 2 / (T : ℝ) ^ 2 ≤ 1 :=
        (div_le_one (by positivity)).mpr (pow_le_pow_left₀ (Nat.cast_nonneg _) hqTx 2)
      have hN2 : N ^ 2 / (T : ℝ) ^ 4 ≤ 1 := by
        apply (div_le_one (by positivity)).mpr
        simpa only [← pow_mul] using pow_le_pow_left₀ (by linarith : 0 ≤ N) hNT 2
      unfold MeanValue132.remainder
      calc
        _ = L ^ (4 : ℕ) * (S.card : ℝ) * ((q : ℝ) ^ 2 / (T : ℝ) ^ 2 + N ^ 2 / (T : ℝ) ^ 4) +
            N ^ 2 * 0 := by
          congr 1
          congr 1
          apply Finset.sum_eq_zero
          intro p hp
          split_ifs with hp₁
          · exact False.elim (hχ p hp hp₁)
          · rfl
        _ = L ^ (4 : ℕ) * (S.card : ℝ) * ((q : ℝ) ^ 2 / (T : ℝ) ^ 2 + N ^ 2 / (T : ℝ) ^ 4) := by ring
        _ ≤ (L ^ (4 : ℕ) * K) * 2 := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hcard (by positivity)
          · linarith
          · positivity
          · positivity
        _ = _ := by ring
    have hsm := hbound x N (T : ℝ) q S hx hN hNx hT hTx hq (hqTx.trans hTx) hSep hHeight
    have hB4 : L ^ B ≤ L ^ (B + 4) :=
      Real.rpow_le_rpow_of_exponent_le hlog (by linarith)
    have h4B : L ^ (4 : ℕ) ≤ L ^ (B + 4) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hlog (by norm_num; linarith)
    have h1B : 1 ≤ L ^ (B + 4) := Real.one_le_rpow hlog (by positivity)
    have hgS : g u = ∑ p ∈ S, ‖MeanValue132.partialSum N p.2 p.1‖ ^ 2 := by
      rw [Finset.sum_image hFinj.injOn, Finset.sum_product]
    rw [hgS]
    calc
      _ ≤ ∑ p ∈ S, (1 + ‖MeanValue132.partialSum N p.2 p.1‖ ^ 4) := by
        apply Finset.sum_le_sum
        intro p hp
        nlinarith [sq_nonneg (‖MeanValue132.partialSum N p.2 p.1‖ ^ 2 - 1 / 2)]
      _ = (S.card : ℝ) + ∑ p ∈ S, ‖MeanValue132.partialSum N p.2 p.1‖ ^ 4 := by
        simp [Finset.sum_add_distrib]
      _ ≤ K + C * (K * L ^ B + 2 * K * L ^ (4 : ℕ)) :=
        add_le_add hcard (hsm.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hrem) hC.le))
      _ ≤ K * L ^ (B + 4) + C * (K * L ^ (B + 4) + 2 * K * L ^ (B + 4)) := by
        apply add_le_add
        · simpa only [mul_one] using mul_le_mul_of_nonneg_left h1B hK
        · apply mul_le_mul_of_nonneg_left _ hC.le
          exact add_le_add (mul_le_mul_of_nonneg_left hB4 hK)
            (mul_le_mul_of_nonneg_left h4B (by positivity))
      _ = _ := by ring
  have hsum : (∑ χ ∈ X, ∫ t in (0 : ℝ)..(T : ℝ), f χ t) = ∫ u in (0 : ℝ)..1, g u := by
    unfold g
    rw [intervalIntegral.integral_finsetSum]
    · conv_rhs =>
        arg 2
        intro j
        rw [intervalIntegral.integral_finsetSum (f := fun χ u => f χ ((j : ℝ) + u))
          fun χ _ => ((hf χ).comp (by fun_prop)).intervalIntegrable _ _]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro χ hχ
      have hshift (j : ℕ) :
          (∫ u in (0 : ℝ)..1, f χ ((j : ℝ) + u)) =
            ∫ t in (j : ℝ)..((j + 1 : ℕ) : ℝ), f χ t := by
        simpa only [add_zero, Nat.cast_add, Nat.cast_one] using
          intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := (1 : ℝ)) (f χ) (j : ℝ)
      simp_rw [hshift]
      simpa only [Nat.cast_zero] using
        (intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ => (j : ℝ))
          (n := T) (fun _ _ => (hf χ).intervalIntegrable _ _)).symm
    · intro j hj
      apply Continuous.intervalIntegrable
      apply continuous_finsetSum
      intro χ _
      exact (hf χ).comp (by fun_prop)
  change (∑ χ ∈ X, ∫ t in (0 : ℝ)..(T : ℝ), f χ t) ≤ (1 + 3 * C) * K * L ^ (B + 4)
  rw [hsum]
  simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using
    intervalIntegral.integral_mono_on (μ := volume) (show (0 : ℝ) ≤ 1 by norm_num)
      (hg.intervalIntegrable _ _) intervalIntegrable_const hsl

end LeanLab.BHP1997.DecompC165d

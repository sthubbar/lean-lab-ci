/-
Split of the principal coefficient estimate in Decomp413b.
Perelli and Pintz 1993, page 45, displays 7 and 8.
Source https://doi.org/10.1112/jlms/s2-47.1.41.
The assembly separates finite arc completion from the singular series tail.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Languasco2004.Decomp413b

namespace LeanLab.Languasco2004.Decomp413b
open Finset Real MeasureTheory Decomp279b
noncomputable section

/-- The finite rational sum before completing the singular series. -/
def finiteSingular_F6357 (Q : ℝ) (m : ℕ) : ℂ :=
  ∑ q ∈ Icc 1 ⌊Q⌋₊, rationalWeight q ^ 2 *
    ∑ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
      phase (-(m : ℝ) * ((a : ℝ) / q))

/-- A crude uniform bound for the finite rational sum.  The Ramanujan
sum has at most `q` unit phases and every rational weight has norm at
most one. -/
private lemma finiteSingular_norm_le_F6357 (Q : ℝ) (m : ℕ) :
    ‖finiteSingular_F6357 Q m‖ ≤ (⌊Q⌋₊ : ℝ) ^ 2 := by
  unfold finiteSingular_F6357
  rw [norm_sum_le]
  apply Finset.sum_le_sum
  intro q hq
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left
  · unfold rationalWeight
    rw [norm_div, norm_pow]
    have hnum : ‖((ArithmeticFunction.moebius q : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      have h := ArithmeticFunction.abs_moebius_le_one (n := q)
      exact_mod_cast h
    have hden : (1 : ℝ) ≤ ‖((q.totient : ℕ) : ℂ)‖ := by
      rw [Complex.norm_natCast]
      have hp : 0 < q := by
        have := (Finset.mem_Icc.mp hq).1
        omega
      exact_mod_cast Nat.totient_pos.mpr hp
    have hpow : ‖((q.totient : ℕ) : ℂ)‖ ^ 2 ≥ 1 := by
      nlinarith [sq_nonneg ‖((q.totient : ℕ) : ℂ)‖]
    nlinarith
  · rw [norm_sum_le]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Decomp413bRemainderLeaves.norm_phase']
    have hcard : ((Icc 1 q).filter (fun a => Nat.Coprime a q)).card ≤ q := by
      calc ((Icc 1 q).filter (fun a => Nat.Coprime a q)).card ≤ (Icc 1 q).card :=
        Finset.card_filter_le _ _
      _ = q := by
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        rw [Nat.card_Icc hq1]
        omega
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hcard

/-- LEAF: Extend each finite geometric arc integral to one full period.
After summing the rational weights, the squared completion error has
every logarithmic saving, uniformly in the Fourier index. No infinite
singular factor or mean square over a window occurs here. -/
theorem arc_completion_pointwise_F6357 (η A : ℝ)
    (hη : 0 < η) (hη₀ : η < 1 / 12) (hA : 0 < A) :
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ m : ℕ,
      ‖principalCoefficient N (localization N η) (windowLength N η) (arcExponent η A) m -
        finiteSingular_F6357 (Real.log N ^ arcExponent η A) m *
          (unweightedCount N (localization N η) m : ℂ)‖ ^ 2 ≤
        C * localization N η ^ 2 / Real.log N ^ A := by
  unfold principalCoefficient rationalIntegral
  sorry

/-- LEAF: The even window has at most twice its real length.
This is finite interval bookkeeping and does not use evenness to gain
the sharper factor one half. -/
theorem window_card_F6357 (N η : ℝ) (hN : 1 ≤ N) (hη : 0 ≤ η) :
    ((window N η).card : ℝ) ≤ 2 * windowLength N η := by
  have hH : 1 ≤ windowLength N η := by
    unfold windowLength
    exact Real.one_le_rpow hN (by unfold lengthExponent; positivity)
  unfold window
  have hfilter :
      (((Ioc ⌊N⌋₊ ⌊N + windowLength N η⌋₊).filter Even).card : ℝ) ≤
        ((Ioc ⌊N⌋₊ ⌊N + windowLength N η⌋₊).card : ℝ) := by
    exact_mod_cast card_filter_le (Ioc ⌊N⌋₊ ⌊N + windowLength N η⌋₊) Even
  have hinterval :
      ((Ioc ⌊N⌋₊ ⌊N + windowLength N η⌋₊).card : ℝ) ≤
        windowLength N η + 1 := by
    rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith : N ≤ N + windowLength N η))]
    have hu := Nat.floor_le (by linarith : 0 ≤ N + windowLength N η)
    have hl := Nat.lt_floor_add_one N
    linarith
  linarith

/-- LEAF: Complete the geometric model integrals on the finite rational
arcs. This estimates only the arc truncation error against the finite
rational sum, without an infinite product or any prime sum remainder. -/
theorem principal_completion_F6357 (η A : ℝ)
    (hη : 0 < η) (hη₀ : η < 1 / 12) (hA : 0 < A) :
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∑ m ∈ window N η,
        ‖principalCoefficient N (localization N η) (windowLength N η) (arcExponent η A) m -
          finiteSingular_F6357 (Real.log N ^ arcExponent η A) m *
            (unweightedCount N (localization N η) m : ℂ)‖ ^ 2 ≤
        C * windowLength N η * localization N η ^ 2 / Real.log N ^ A := by
  obtain ⟨C, N₀, hpoint⟩ := arc_completion_pointwise_F6357 η A hη hη₀ hA
  refine ⟨2 * C, max 1 N₀, ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hNN₀ : N₀ ≤ N := (le_max_right _ _).trans hN
  have hR : 0 ≤ C * localization N η ^ 2 / Real.log N ^ A :=
    (sq_nonneg _).trans (hpoint N hNN₀ 0)
  calc _ ≤ ∑ _m ∈ window N η, C * localization N η ^ 2 / Real.log N ^ A :=
      sum_le_sum (fun m _ => hpoint N hNN₀ m)
    _ = ((window N η).card : ℝ) *
        (C * localization N η ^ 2 / Real.log N ^ A) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * windowLength N η) *
        (C * localization N η ^ 2 / Real.log N ^ A) :=
      mul_le_mul_of_nonneg_right (window_card_F6357 N η hN1 hη.le) hR
    _ = _ := by ring

/-- LEAF: Bound the mean square of the finite rational sum minus the
infinite singular factor on the even window. This is only an arithmetic
tail estimate, with no geometric integrals or representation counts. -/
theorem singular_tail_F6357 (η A : ℝ)
    (hη : 0 < η) (hη₀ : η < 1 / 12) (hA : 0 < A) :
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∑ m ∈ window N η,
        ‖finiteSingular_F6357 (Real.log N ^ arcExponent η A) m -
          (Decomp279a.singular m : ℂ)‖ ^ 2 ≤
        C * windowLength N η / Real.log N ^ A := by
  sorry

/-- LEAF: Inject each admissible pair into its positive second addend.
The unweighted representation count is at most the localization length. -/
theorem count_le_Y_F6357 (N Y : ℝ) (m : ℕ) (hY : 0 ≤ Y) :
    unweightedCount N Y m ≤ Y := by
  have hc : (pairs N Y m).card ≤ (Icc 1 ⌊Y⌋₊).card := by
    apply card_le_card_of_injOn (fun h => m - h)
    · intro h hh
      change m - h ∈ Icc 1 ⌊Y⌋₊
      have hp := mem_filter.mp hh
      have hm := (mem_Ioo.mp hp.1).2
      exact mem_Icc.mpr ⟨by omega,
        (Nat.le_floor_iff' (by omega)).mpr hp.2.2.2⟩
    · intro h hh k hk he
      change m - h = m - k at he
      have hh' := (mem_Ioo.mp (mem_filter.mp hh).1).2
      have hk' := (mem_Ioo.mp (mem_filter.mp hk).1).2
      omega
  have hc' : (pairs N Y m).card ≤ ⌊Y⌋₊ := by
    simpa using hc
  calc unweightedCount N Y m ≤ (⌊Y⌋₊ : ℝ) := by
        unfold unweightedCount
        exact_mod_cast hc'
    _ ≤ Y := Nat.floor_le hY

/-- LEAF: Split a complex coefficient error at a finite main term and
bound its scalar weight by Y. This is a pointwise norm inequality only. -/
theorem principal_error_split_F6357 (z w : ℂ) (s M Y : ℝ)
    (hM : 0 ≤ M) (hMY : M ≤ Y) :
    ‖z - ((s * M : ℝ) : ℂ)‖ ^ 2 ≤
      2 * (‖z - w * (M : ℂ)‖ ^ 2 + Y ^ 2 * ‖w - (s : ℂ)‖ ^ 2) := by
  have hid : z - ((s * M : ℝ) : ℂ) =
      (z - w * (M : ℂ)) + (w - (s : ℂ)) * (M : ℂ) := by
    push_cast
    ring
  have hsq : M ^ 2 ≤ Y ^ 2 := by nlinarith
  rw [hid]
  calc _ ≤ 2 * (‖z - w * (M : ℂ)‖ ^ 2 +
        ‖(w - (s : ℂ)) * (M : ℂ)‖ ^ 2) :=
      Decomp279b.norm_add_sq _ _
    _ = 2 * (‖z - w * (M : ℂ)‖ ^ 2 +
        M ^ 2 * ‖w - (s : ℂ)‖ ^ 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM]
      ring
    _ ≤ _ := by
      gcongr


/-- The assembly is conditional on the two analytic leaves above.
Its conclusion is the exact principal_bound statement. -/
theorem principal_bound_F6357 : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η A : ℝ, 0 < η → η < η₀ → 0 < A → ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∑ m ∈ window N η, ‖principalCoefficient N (localization N η) (windowLength N η) (arcExponent η A) m - ((Decomp279a.singular m * unweightedCount N (localization N η) m : ℝ) : ℂ)‖ ^ 2 ≤ C * windowLength N η * localization N η ^ 2 / Real.log N ^ A := by
  refine ⟨1 / 12, by norm_num, ?_⟩
  intro η A hη hη₀ hA
  obtain ⟨C₁, N₁, h₁⟩ := principal_completion_F6357 η A hη hη₀ hA
  obtain ⟨C₂, N₂, h₂⟩ := singular_tail_F6357 η A hη hη₀ hA
  refine ⟨2 * (C₁ + C₂), max 1 (max N₁ N₂), ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hNN₁ : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNN₂ : N₂ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hY : 0 ≤ localization N η := by
    unfold localization
    exact Real.rpow_nonneg (by linarith) _
  have hterm : ∀ m ∈ window N η,
      ‖principalCoefficient N (localization N η) (windowLength N η) (arcExponent η A) m -
        ((Decomp279a.singular m * unweightedCount N (localization N η) m : ℝ) : ℂ)‖ ^ 2 ≤
      2 * (‖principalCoefficient N (localization N η) (windowLength N η) (arcExponent η A) m -
        finiteSingular_F6357 (Real.log N ^ arcExponent η A) m *
          (unweightedCount N (localization N η) m : ℂ)‖ ^ 2 +
        localization N η ^ 2 *
          ‖finiteSingular_F6357 (Real.log N ^ arcExponent η A) m -
            (Decomp279a.singular m : ℂ)‖ ^ 2) := by
    intro m _
    exact principal_error_split_F6357 _ _ _ _ _
      (by unfold unweightedCount; positivity)
      (count_le_Y_F6357 N (localization N η) m hY)
  calc _ ≤ ∑ m ∈ window N η, 2 *
        (‖principalCoefficient N (localization N η) (windowLength N η) (arcExponent η A) m -
          finiteSingular_F6357 (Real.log N ^ arcExponent η A) m *
            (unweightedCount N (localization N η) m : ℂ)‖ ^ 2 +
          localization N η ^ 2 *
            ‖finiteSingular_F6357 (Real.log N ^ arcExponent η A) m -
              (Decomp279a.singular m : ℂ)‖ ^ 2) := sum_le_sum hterm
    _ = 2 * ((∑ m ∈ window N η,
        ‖principalCoefficient N (localization N η) (windowLength N η) (arcExponent η A) m -
          finiteSingular_F6357 (Real.log N ^ arcExponent η A) m *
            (unweightedCount N (localization N η) m : ℂ)‖ ^ 2) +
        localization N η ^ 2 * ∑ m ∈ window N η,
          ‖finiteSingular_F6357 (Real.log N ^ arcExponent η A) m -
            (Decomp279a.singular m : ℂ)‖ ^ 2) := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum]
    _ ≤ 2 * (C₁ * windowLength N η * localization N η ^ 2 / Real.log N ^ A +
        localization N η ^ 2 * (C₂ * windowLength N η / Real.log N ^ A)) := by
      gcongr
      · exact h₁ N hNN₁
      · exact h₂ N hNN₂
    _ = _ := by ring

#print axioms arc_completion_pointwise_F6357
#print axioms window_card_F6357
#print axioms principal_completion_F6357
#print axioms singular_tail_F6357
#print axioms count_le_Y_F6357
#print axioms principal_error_split_F6357
#print axioms principal_bound_F6357

end
end LeanLab.Languasco2004.Decomp413b

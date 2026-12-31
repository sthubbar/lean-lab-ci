import LeanLab.KumchevLiu2007.Recut960_SPLIT_P10_vonMangoldt_energy

/-!
Split of `leaf_ramachandra_above_density_cutoff`.

The tail of zeros above the density cutoff is separated into the zeros with
positive imaginary part and the zeros with negative imaginary part, and each
sign is separated at the conductor height into the small conductor range
where the modulus is at most the height and the large conductor range from
the height below the three halves power of the height. The assembly takes
the maximum of the four band constants and selects the sign and conductor
band containing each zero.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10.Recut960

open scoped Classical

/-- LEAF: first step of the proof, the positive ordinate tail in the small
conductor range. For a primitive character whose modulus is at most the
height, the multiplicity sum over zeros above the threshold and with
imaginary part larger than the cutoff is bounded by one constant times the
density weight. -/
theorem leaf_ramachandra_tail_positive_small_conductor_r8k4v :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → (q : ℝ) ≤ T →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z → ∀ σ : ℝ, 7 / 12 < σ → σ < 5 / 6 →
        let U := (q : ℝ) * T
        let R := U ^ ((12 / 5) * (1 - σ))
        let cutoff := 2 * (max 1 (Real.log U)) ^ (21 : ℕ) * R
        cutoff < T →
        (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => cutoff < ρ.im),
          (mult χ ρ : ℝ)) ≤ D * (Real.log U ^ (22 : ℝ) * R) := by
  obtain ⟨D, hD, hdens⟩ := Task916.leaf_ramachandra_moderate_conductor_density
  refine ⟨D, hD, ?_⟩
  intro q _ χ hχ T hT hqT Z hZ σ hσlo hσhi
  let U := (q : ℝ) * T
  let R := U ^ ((12 / 5) * (1 - σ))
  let cutoff := 2 * (max 1 (Real.log U)) ^ (21 : ℕ) * R
  change cutoff < T →
    (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => cutoff < ρ.im),
      (mult χ ρ : ℝ)) ≤ D * (Real.log U ^ (22 : ℝ) * R)
  intro hcut
  have hq2 : (q : ℝ) ≤ T ^ 2 := by
    have hT1 : (1 : ℝ) ≤ T := by linarith
    have hTT : T ≤ T * T := by
      simpa using mul_le_mul_of_nonneg_left hT1 (show (0 : ℝ) ≤ T by linarith)
    have hpow : T ^ 2 = T * T := by ring
    rw [hpow]
    exact hqT.trans hTT
  have hσ : σ ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hfull := hdens q χ hχ T hT hq2 Z hZ σ hσ
  have hsub : (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => cutoff < ρ.im) ⊆
      Z.filter (fun ρ => σ ≤ ρ.re) := Finset.filter_subset _ _
  calc
    (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => cutoff < ρ.im),
        (mult χ ρ : ℝ))
        ≤ (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
        ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := hfull

/-- LEAF: second step of the proof, the positive ordinate tail in the large
conductor range. For a primitive character whose modulus lies between the
height and the three halves power of the height, the multiplicity sum over
zeros above the threshold and with imaginary part larger than the cutoff is
bounded by one constant times the density weight. -/
theorem leaf_ramachandra_tail_positive_large_conductor_r8k4v :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → T ≤ (q : ℝ) →
      (q : ℝ) < T ^ (3 / 2 : ℝ) →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z → ∀ σ : ℝ, 7 / 12 < σ → σ < 5 / 6 →
        let U := (q : ℝ) * T
        let R := U ^ ((12 / 5) * (1 - σ))
        let cutoff := 2 * (max 1 (Real.log U)) ^ (21 : ℕ) * R
        cutoff < T →
        (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => cutoff < ρ.im),
          (mult χ ρ : ℝ)) ≤ D * (Real.log U ^ (22 : ℝ) * R) := by
  obtain ⟨D, hD, hdens⟩ := Task916.leaf_ramachandra_moderate_conductor_density
  refine ⟨D, hD, ?_⟩
  intro q _ χ hχ T hT hTq hqpow Z hZ σ hσlo hσhi
  let U := (q : ℝ) * T
  let R := U ^ ((12 / 5) * (1 - σ))
  let cutoff := 2 * (max 1 (Real.log U)) ^ (21 : ℕ) * R
  change cutoff < T →
    (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => cutoff < ρ.im),
      (mult χ ρ : ℝ)) ≤ D * (Real.log U ^ (22 : ℝ) * R)
  intro hcut
  have hq2 : (q : ℝ) ≤ T ^ 2 := by
    have hT1 : (1 : ℝ) ≤ T := by linarith
    have hpow2 : T ^ 2 = T ^ (2 : ℝ) := (Real.rpow_ofNat T 2).symm
    rw [hpow2]
    exact (le_of_lt hqpow).trans
      (Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num : (3 / 2 : ℝ) ≤ 2))
  have hσ : σ ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hfull := hdens q χ hχ T hT hq2 Z hZ σ hσ
  have hsub : (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => cutoff < ρ.im) ⊆
      Z.filter (fun ρ => σ ≤ ρ.re) := Finset.filter_subset _ _
  calc
    (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => cutoff < ρ.im),
        (mult χ ρ : ℝ))
        ≤ (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
        ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := hfull

/-- LEAF: third step of the proof, the negative ordinate tail in the small
conductor range. For a primitive character whose modulus is at most the
height, the multiplicity sum over zeros above the threshold and with
imaginary part below the negative cutoff is bounded by one constant times
the density weight. -/
theorem leaf_ramachandra_tail_negative_small_conductor_r8k4v :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → (q : ℝ) ≤ T →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z → ∀ σ : ℝ, 7 / 12 < σ → σ < 5 / 6 →
        let U := (q : ℝ) * T
        let R := U ^ ((12 / 5) * (1 - σ))
        let cutoff := 2 * (max 1 (Real.log U)) ^ (21 : ℕ) * R
        cutoff < T →
        (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => ρ.im < -cutoff),
          (mult χ ρ : ℝ)) ≤ D * (Real.log U ^ (22 : ℝ) * R) := by
  obtain ⟨D, hD, hdens⟩ := Task916.leaf_ramachandra_moderate_conductor_density
  refine ⟨D, hD, ?_⟩
  intro q _ χ hχ T hT hqT Z hZ σ hσlo hσhi
  let U := (q : ℝ) * T
  let R := U ^ ((12 / 5) * (1 - σ))
  let cutoff := 2 * (max 1 (Real.log U)) ^ (21 : ℕ) * R
  change cutoff < T →
    (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => ρ.im < -cutoff),
      (mult χ ρ : ℝ)) ≤ D * (Real.log U ^ (22 : ℝ) * R)
  intro hcut
  have hq2 : (q : ℝ) ≤ T ^ 2 := by
    have hT1 : (1 : ℝ) ≤ T := by linarith
    have hTT : T ≤ T * T := by
      simpa using mul_le_mul_of_nonneg_left hT1 (show (0 : ℝ) ≤ T by linarith)
    have hpow : T ^ 2 = T * T := by ring
    rw [hpow]
    exact hqT.trans hTT
  have hσ : σ ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hfull := hdens q χ hχ T hT hq2 Z hZ σ hσ
  have hsub : (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => ρ.im < -cutoff) ⊆
      Z.filter (fun ρ => σ ≤ ρ.re) := Finset.filter_subset _ _
  calc
    (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => ρ.im < -cutoff),
        (mult χ ρ : ℝ))
        ≤ (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
        ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := hfull

/-- LEAF: fourth step of the proof, the negative ordinate tail in the large
conductor range. For a primitive character whose modulus lies between the
height and the three halves power of the height, the multiplicity sum over
zeros above the threshold and with imaginary part below the negative cutoff
is bounded by one constant times the density weight. -/
theorem leaf_ramachandra_tail_negative_large_conductor_r8k4v :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → T ≤ (q : ℝ) →
      (q : ℝ) < T ^ (3 / 2 : ℝ) →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z → ∀ σ : ℝ, 7 / 12 < σ → σ < 5 / 6 →
        let U := (q : ℝ) * T
        let R := U ^ ((12 / 5) * (1 - σ))
        let cutoff := 2 * (max 1 (Real.log U)) ^ (21 : ℕ) * R
        cutoff < T →
        (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => ρ.im < -cutoff),
          (mult χ ρ : ℝ)) ≤ D * (Real.log U ^ (22 : ℝ) * R) := by
  obtain ⟨D, hD, hdens⟩ := Task916.leaf_ramachandra_moderate_conductor_density
  refine ⟨D, hD, ?_⟩
  intro q _ χ hχ T hT hTq hqpow Z hZ σ hσlo hσhi
  let U := (q : ℝ) * T
  let R := U ^ ((12 / 5) * (1 - σ))
  let cutoff := 2 * (max 1 (Real.log U)) ^ (21 : ℕ) * R
  change cutoff < T →
    (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => ρ.im < -cutoff),
      (mult χ ρ : ℝ)) ≤ D * (Real.log U ^ (22 : ℝ) * R)
  intro hcut
  have hq2 : (q : ℝ) ≤ T ^ 2 := by
    have hT1 : (1 : ℝ) ≤ T := by linarith
    have hpow2 : T ^ 2 = T ^ (2 : ℝ) := (Real.rpow_ofNat T 2).symm
    rw [hpow2]
    exact (le_of_lt hqpow).trans
      (Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num : (3 / 2 : ℝ) ≤ 2))
  have hσ : σ ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hfull := hdens q χ hχ T hT hq2 Z hZ σ hσ
  have hsub : (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => ρ.im < -cutoff) ⊆
      Z.filter (fun ρ => σ ≤ ρ.re) := Finset.filter_subset _ _
  calc
    (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => ρ.im < -cutoff),
        (mult χ ρ : ℝ))
        ≤ (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
        ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := hfull

/-- Splitting a sum over a finite set of complex numbers at positive cutoff:
the terms with absolute imaginary part larger than the cutoff are the
disjoint union of the terms with imaginary part above the cutoff and the
terms with imaginary part below minus the cutoff. -/
private theorem sum_filter_abs_gt_split_r8k4v (W : Finset ℂ) (c : ℝ) (hc : 0 < c)
    (f : ℂ → ℝ) :
    (∑ ρ ∈ W.filter (fun ρ => c < |ρ.im|), f ρ) =
      (∑ ρ ∈ W.filter (fun ρ => c < ρ.im), f ρ) +
      (∑ ρ ∈ W.filter (fun ρ => ρ.im < -c), f ρ) := by
  classical
  have hdisj : Disjoint (W.filter (fun ρ => c < ρ.im))
      (W.filter (fun ρ => ρ.im < -c)) := by
    rw [Finset.disjoint_left]
    intro ρ hρ₁ hρ₂
    have h₁ : c < ρ.im := (Finset.mem_filter.mp hρ₁).2
    have h₂ : ρ.im < -c := (Finset.mem_filter.mp hρ₂).2
    linarith
  have hunion : W.filter (fun ρ => c < |ρ.im|) =
      W.filter (fun ρ => c < ρ.im) ∪ W.filter (fun ρ => ρ.im < -c) := by
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hW, h⟩
      rcases lt_or_ge (0 : ℝ) ρ.im with hp | hn
      · exact Or.inl ⟨hW, by rwa [abs_of_pos hp] at h⟩
      · exact Or.inr ⟨hW, by rw [abs_of_nonpos hn] at h; linarith⟩
    · rintro (⟨hW, h⟩ | ⟨hW, h⟩)
      · exact ⟨hW, by rw [abs_of_pos (by linarith)]; exact h⟩
      · exact ⟨hW, by rw [abs_of_neg (by linarith)]; linarith⟩
  rw [hunion, Finset.sum_union hdisj]

/-- Assembly of the Ramachandra tail above the density cutoff from the four
sign and conductor bands. -/
theorem leaf_ramachandra_above_density_cutoff_split :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → (q : ℝ) < T ^ (3 / 2 : ℝ) →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z → ∀ σ : ℝ, 7 / 12 < σ → σ < 5 / 6 →
        let U := (q : ℝ) * T
        let R := U ^ ((12 / 5) * (1 - σ))
        let cutoff := 2 * (max 1 (Real.log U)) ^ (21 : ℕ) * R
        cutoff < T →
        (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => cutoff < |ρ.im|),
          (mult χ ρ : ℝ)) ≤ D * (Real.log U ^ (22 : ℝ) * R) := by
  obtain ⟨D1, hD1, h1⟩ := leaf_ramachandra_tail_positive_small_conductor_r8k4v
  obtain ⟨D2, hD2, h2⟩ := leaf_ramachandra_tail_positive_large_conductor_r8k4v
  obtain ⟨D3, hD3, h3⟩ := leaf_ramachandra_tail_negative_small_conductor_r8k4v
  obtain ⟨D4, hD4, h4⟩ := leaf_ramachandra_tail_negative_large_conductor_r8k4v
  let D := max (D1 + D3) (D2 + D4)
  have hD : 0 ≤ D := le_max_of_le_left (by linarith)
  refine ⟨D, hD, ?_⟩
  intro q _ χ hχ T hT hqpow Z hZ σ hσlo hσhi
  let U := (q : ℝ) * T
  let L := Real.log U
  let R := U ^ ((12 / 5) * (1 - σ))
  let cutoff := 2 * (max 1 L) ^ (21 : ℕ) * R
  change cutoff < T →
    (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => cutoff < |ρ.im|),
      (mult χ ρ : ℝ)) ≤ D * (L ^ (22 : ℝ) * R)
  intro hcut
  have hq : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hU : 2 ≤ U := hT.trans (le_mul_of_one_le_left (by linarith) hq)
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hU
  have hL0 : 0 ≤ L := (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)).trans hL2
  have hR : 1 ≤ R := Real.one_le_rpow (by linarith) (by linarith)
  have hp : (1 : ℝ) ≤ (max 1 L) ^ (21 : ℕ) := one_le_pow₀ (le_max_left _ _)
  have hcutpos : 0 < cutoff :=
    mul_pos (mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one hp))
      (lt_of_lt_of_le zero_lt_one hR)
  have hweight : 0 ≤ L ^ (22 : ℝ) * R :=
    mul_nonneg (Real.rpow_nonneg hL0 _) (zero_le_one.trans hR)
  have hsplit := sum_filter_abs_gt_split_r8k4v (Z.filter (fun ρ => σ ≤ ρ.re))
    cutoff hcutpos (fun ρ => (mult χ ρ : ℝ))
  by_cases hqT : (q : ℝ) ≤ T
  · have hpos := h1 q χ hχ T hT hqT Z hZ σ hσlo hσhi hcut
    have hneg := h3 q χ hχ T hT hqT Z hZ σ hσlo hσhi hcut
    calc
      (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => cutoff < |ρ.im|),
          (mult χ ρ : ℝ))
          = (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => cutoff < ρ.im),
              (mult χ ρ : ℝ)) +
            (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => ρ.im < -cutoff),
              (mult χ ρ : ℝ)) := hsplit
      _ ≤ D1 * (L ^ (22 : ℝ) * R) + D3 * (L ^ (22 : ℝ) * R) :=
          add_le_add hpos hneg
      _ = (D1 + D3) * (L ^ (22 : ℝ) * R) := by ring
      _ ≤ D * (L ^ (22 : ℝ) * R) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hweight
  · have hTq : T ≤ (q : ℝ) := le_of_lt (lt_of_not_ge hqT)
    have hpos := h2 q χ hχ T hT hTq hqpow Z hZ σ hσlo hσhi hcut
    have hneg := h4 q χ hχ T hT hTq hqpow Z hZ σ hσlo hσhi hcut
    calc
      (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => cutoff < |ρ.im|),
          (mult χ ρ : ℝ))
          = (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => cutoff < ρ.im),
              (mult χ ρ : ℝ)) +
            (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => ρ.im < -cutoff),
              (mult χ ρ : ℝ)) := hsplit
      _ ≤ D2 * (L ^ (22 : ℝ) * R) + D4 * (L ^ (22 : ℝ) * R) :=
          add_le_add hpos hneg
      _ = (D2 + D4) * (L ^ (22 : ℝ) * R) := by ring
      _ ≤ D * (L ^ (22 : ℝ) * R) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hweight

end LeanLab.KumchevLiu2007.BlockSplit628.P10.Recut960

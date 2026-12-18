import LeanLab.Cai2002.SPLIT_leaf_wu_lemma25_short

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

open Classical in
/-- LEAF: the single-character estimate on the large-conductor range. Each chosen
short interval has norm at most a constant times the square of the conductor times `y`,
with enough logarithmic saving to pay for the subsequent character and conductor sums. -/
theorem leaf_wu_lemma25_short_large_conductor_single :
    ∀ ε r A : ℝ, 0 < ε → 0 < r → 0 < A →
      ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ y z w : ℝ,
        X ^ (3 / 5 + ε) ≤ y → y ≤ X → X / 2 < z → z ≤ X → 0 ≤ w → w ≤ y →
        ∀ (f : ℕ) (χ : DirichletCharacter ℂ f), 2 ≤ f → χ.IsPrimitive →
          f ∈ Icc (⌊log X ^ (r / 2)⌋₊ + 1) ⌊log X ^ r⌋₊ →
          ‖∑ n ∈ (range (⌊z + w⌋₊ + 1)).filter (fun (n : ℕ) =>
              z < (n : ℝ) ∧ (n : ℝ) ≤ z + w),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          C * (f : ℝ) ^ 2 * y / log X ^ (A + 4 * r + 4) := by
  sorry

open Classical in
/-- LEAF: the conductor-power budget. The sum of conductor cubes over the
large-conductor interval is bounded by the logarithm power that was reserved in the
single-character estimate. -/
theorem leaf_wu_lemma25_short_large_conductor_budget :
    ∀ r X : ℝ, 0 < r → 3 ≤ X →
      ∑ f ∈ (Icc (⌊log X ^ (r / 2)⌋₊ + 1) ⌊log X ^ r⌋₊), (f : ℝ) ^ 3 ≤
        log X ^ (4 * r + 4) := by
  intro r X hr hX
  have hxpos : 0 < X := by linarith
  have hxlog1 : 1 ≤ log X := by
    have h1 : exp 1 ≤ X := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by linarith)).2 h1
  have hxlog0 : 0 < log X := by linarith
  have ht0 : 0 ≤ log X ^ r := Real.rpow_nonneg hxlog0.le r
  have hfloor2 : 1 ≤ ⌊log X ^ (r / 2)⌋₊ := by
    apply Nat.le_floor
    have h0 : 0 ≤ r / 2 := by linarith
    simpa using Real.rpow_le_rpow (show (0 : ℝ) ≤ 1 by norm_num) hxlog1 h0
  -- the interval holds at most ⌊log X ^ r⌋₊ conductors, since it starts above 1
  have hcard : (Icc (⌊log X ^ (r / 2)⌋₊ + 1) ⌊log X ^ r⌋₊).card ≤ ⌊log X ^ r⌋₊ := by
    have hsub : Icc (⌊log X ^ (r / 2)⌋₊ + 1) ⌊log X ^ r⌋₊ ⊆
        Ico (⌊log X ^ (r / 2)⌋₊ + 1) (⌊log X ^ r⌋₊ + 1) := fun f hf =>
      Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hf).1, Nat.lt_succ_of_le (Finset.mem_Icc.mp hf).2⟩
    calc (Icc (⌊log X ^ (r / 2)⌋₊ + 1) ⌊log X ^ r⌋₊).card
        ≤ (Ico (⌊log X ^ (r / 2)⌋₊ + 1) (⌊log X ^ r⌋₊ + 1)).card :=
          Finset.card_le_card hsub
      _ = ⌊log X ^ r⌋₊ + 1 - (⌊log X ^ (r / 2)⌋₊ + 1) := Finset.card_Ico _ _
      _ ≤ ⌊log X ^ r⌋₊ := by omega
  -- each cube is at most the top cube, so the sum is at most the fourth power of the top
  have hterm : ∑ f ∈ (Icc (⌊log X ^ (r / 2)⌋₊ + 1) ⌊log X ^ r⌋₊), (f : ℝ) ^ 3 ≤
      (⌊log X ^ r⌋₊ : ℝ) ^ 4 := by
    have h1 : ∑ f ∈ (Icc (⌊log X ^ (r / 2)⌋₊ + 1) ⌊log X ^ r⌋₊), (f : ℝ) ^ 3 ≤
        ∑ f ∈ (Icc (⌊log X ^ (r / 2)⌋₊ + 1) ⌊log X ^ r⌋₊), (⌊log X ^ r⌋₊ : ℝ) ^ 3 := by
      apply Finset.sum_le_sum
      intro f hf
      have hf2 : (f : ℝ) ≤ (⌊log X ^ r⌋₊ : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp hf).2
      exact pow_le_pow_left (by positivity) hf2 3
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : ((Icc (⌊log X ^ (r / 2)⌋₊ + 1) ⌊log X ^ r⌋₊).card : ℝ) ≤
        (⌊log X ^ r⌋₊ : ℝ) := by exact_mod_cast hcard
    calc ∑ f ∈ (Icc (⌊log X ^ (r / 2)⌋₊ + 1) ⌊log X ^ r⌋₊), (f : ℝ) ^ 3
        ≤ (Icc (⌊log X ^ (r / 2)⌋₊ + 1) ⌊log X ^ r⌋₊).card * (⌊log X ^ r⌋₊ : ℝ) ^ 3 := h1
      _ ≤ (⌊log X ^ r⌋₊ : ℝ) * (⌊log X ^ r⌋₊ : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (⌊log X ^ r⌋₊ : ℝ) ^ 4 := by ring
  have hb4 : (log X ^ r) ^ 4 = log X ^ (4 * r) := by
    have h1 : log X ^ (4 * r) = log X ^ (r * 4) := by rw [mul_comm 4 r]
    have h2 : log X ^ (r * 4) = (log X ^ r) ^ 4 := Real.rpow_mul hxlog0.le r 4
    rw [h1, h2]
  have hge1 : (1 : ℝ) ≤ log X ^ 4 :=
    Real.rpow_le_rpow (show (0 : ℝ) ≤ 1 by norm_num) hxlog1 (by norm_num)
  have hsplit : log X ^ (4 * r + 4) = log X ^ (4 * r) * log X ^ 4 := by
    rw [← Real.rpow_add hxlog0]
    congr 1
    ring
  calc ∑ f ∈ (Icc (⌊log X ^ (r / 2)⌋₊ + 1) ⌊log X ^ r⌋₊), (f : ℝ) ^ 3
      ≤ (⌊log X ^ r⌋₊ : ℝ) ^ 4 := hterm
    _ ≤ (log X ^ r) ^ 4 := pow_le_pow_left ht0 (Nat.floor_le ht0) 4
    _ = log X ^ (4 * r) := hb4
    _ ≤ log X ^ (4 * r) * log X ^ 4 := by
        have hstep : log X ^ (4 * r) * 1 ≤ log X ^ (4 * r) * log X ^ 4 :=
          mul_le_mul_of_nonneg_left hge1 (Real.rpow_nonneg hxlog0.le (4 * r))
        simpa using hstep
    _ = log X ^ (4 * r + 4) := hsplit.symm

open Classical in
/-- The large-conductor estimate assembled from the single-character bound and the
conductor-power budget. -/
theorem leaf_wu_lemma25_short_large_conductor_split : ∀ ε r A : ℝ, 0 < ε → 0 < r → 0 < A → ∃ K : ℝ, 0 < K ∧ ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ y : ℝ, X ^ (3 / 5 + ε) ≤ y → y ≤ X → ∀ (Y Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ), (∀ f χ, 0 ≤ Y f χ ∧ Y f χ ≤ y ∧ X / 2 < Z f χ ∧ Z f χ ≤ X) → ∑ f ∈ (Icc (⌊log X ^ (r / 2)⌋₊ + 1) ⌊log X ^ r⌋₊), ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) => Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤ K * y / log X ^ A := by
  intro ε r A hε hr hA
  obtain ⟨C, hC, X0, hX0⟩ :=
    leaf_wu_lemma25_short_large_conductor_single ε r A hε hr hA
  refine ⟨C, hC, max X0 3, ?_⟩
  intro X hX y hy0 hyX Y Z hYZ
  have hX0' : X0 ≤ X := (le_max_left _ _).trans hX
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hxpos : 0 < X := by linarith
  have hxlog1 : 1 ≤ log X := by
    have h1 : exp 1 ≤ X := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by linarith)).2 h1
  have hxlog0 : 0 < log X := by linarith
  have hlogpow : 0 < log X ^ (A + 4 * r + 4) := Real.rpow_pos_of_pos hxlog0 _
  have hypos : 0 ≤ y := (Real.rpow_nonneg hxpos.le _).trans hy0
  have ha1 : 1 ≤ ⌊log X ^ (r / 2)⌋₊ := by
    apply Nat.le_floor
    have h0 : 0 ≤ r / 2 := by linarith
    simpa using Real.rpow_le_rpow (show (0 : ℝ) ≤ 1 by norm_num) hxlog1 h0
  have hterm : ∀ (f : ℕ) (χ : DirichletCharacter ℂ f),
      f ∈ Icc (⌊log X ^ (r / 2)⌋₊ + 1) ⌊log X ^ r⌋₊ → χ.IsPrimitive →
      ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
          Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
      C * (f : ℝ) ^ 2 * y / log X ^ (A + 4 * r + 4) := by
    intro f χ hf hχ
    obtain ⟨hY0, hYy, hZ1, hZ2⟩ := hYZ f χ
    have hf2 : 2 ≤ f := by
      have hlo := (mem_Icc.mp hf).1
      omega
    exact hX0 X hX0' y (Z f χ) (Y f χ) hy0 hyX hZ1 hZ2 hY0 hYy f χ hf2 hχ hf
  have hf_bound : ∀ f ∈ Icc (⌊log X ^ (r / 2)⌋₊ + 1) ⌊log X ^ r⌋₊,
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
        ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
            Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
      C * (f : ℝ) ^ 3 * y / log X ^ (A + 4 * r + 4) := by
    intro f hf
    have hf2 : 2 ≤ f := by
      have hlo := (mem_Icc.mp hf).1
      omega
    have hf1 : 1 ≤ f := by omega
    set c : ℝ := C * (f : ℝ) ^ 2 * y / log X ^ (A + 4 * r + 4) with hc
    have hc0 : 0 ≤ c := by
      rw [hc]
      exact div_nonneg (by positivity) hlogpow.le
    have hle := Finset.sum_le_sum (s := (univ : Finset (DirichletCharacter ℂ f)).filter
        (fun χ => χ.IsPrimitive))
      (f := fun χ => ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
          Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖)
      (g := fun _ => c)
      (fun χ hχ => hterm f χ hf (Finset.mem_filter.mp hχ).2)
    rw [Finset.sum_const, nsmul_eq_mul] at hle
    have hcard := wu_prim_card_le f hf1 (fun χ => χ.IsPrimitive)
    have htot : (f.totient : ℝ) ≤ (f : ℝ) := by exact_mod_cast Nat.totient_le f
    have hcardf : (((univ : Finset (DirichletCharacter ℂ f)).filter
        (fun χ => χ.IsPrimitive)).card : ℝ) ≤ (f : ℝ) := hcard.trans htot
    have hstep := mul_le_mul_of_nonneg_right hcardf hc0
    calc ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
              Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖
        ≤ (((univ : Finset (DirichletCharacter ℂ f)).filter
            (fun χ => χ.IsPrimitive)).card : ℝ) * c := hle
      _ ≤ (f : ℝ) * c := hstep
      _ = C * (f : ℝ) ^ 3 * y / log X ^ (A + 4 * r + 4) := by rw [hc]; ring
  have hsum_f := Finset.sum_le_sum (fun f hf => hf_bound f hf)
  have hbudget := leaf_wu_lemma25_short_large_conductor_budget r X hr hX3
  calc ∑ f ∈ (Icc (⌊log X ^ (r / 2)⌋₊ + 1) ⌊log X ^ r⌋₊),
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
              Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖
      ≤ ∑ f ∈ (Icc (⌊log X ^ (r / 2)⌋₊ + 1) ⌊log X ^ r⌋₊),
          C * (f : ℝ) ^ 3 * y / log X ^ (A + 4 * r + 4) := hsum_f
    _ = C * y / log X ^ (A + 4 * r + 4) *
        ∑ f ∈ (Icc (⌊log X ^ (r / 2)⌋₊ + 1) ⌊log X ^ r⌋₊), (f : ℝ) ^ 3 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro f _
        ring
    _ ≤ C * y / log X ^ (A + 4 * r + 4) * log X ^ (4 * r + 4) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hbudget
    _ = C * y / log X ^ A := by
        have hsplit : log X ^ (A + 4 * r + 4) =
            log X ^ A * log X ^ (4 * r + 4) := by
          rw [← Real.rpow_add hxlog0]
          congr 1
          ring
        rw [hsplit]
        have hA0 : log X ^ A ≠ 0 := (Real.rpow_pos_of_pos hxlog0 A).ne'
        have hB0 : log X ^ (4 * r + 4) ≠ 0 := (Real.rpow_pos_of_pos hxlog0 _).ne'
        field_simp [hA0, hB0]

end LeanLab.Cai2002

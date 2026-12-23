import LeanLab.Cai2002.Split118WuR2Lemma25

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: the conductor-range splitting identity at the midpoint cutoff
floor (log X) ^ (r / 2). For a nonnegative function F of the conductor, the sum over
conductors from 2 to b is the sum over 2 to a plus the sum over a + 1 to b, whenever
1 <= a <= b. -/
theorem leaf_wu_lemma25_short_conductor_split
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (F : ℕ → ℝ) :
    ∑ f ∈ Icc 2 b, F f = ∑ f ∈ Icc 2 a, F f + ∑ f ∈ Icc (a + 1) b, F f := by
  have hu : Icc 2 b = Icc 2 a ∪ Icc (a + 1) b := by
    ext x
    simp only [mem_Icc, mem_union]
    omega
  have hd : Disjoint (Icc 2 a) (Icc (a + 1) b) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [mem_Icc] at hx hy
    omega
  rw [hu, Finset.sum_union hd]

open Classical in
/-- Assembly over any conductor range `Icc a b` with `2 <= a` and `b <= (log X)^r`:
a per-character bound `C f^2 y / (log X)^(A + 4 r + 4)` sums to `C y / (log X)^A`,
since there are at most `f` primitive characters modulo `f` and the cubes of the
conductors sum to at most `(log X)^(4 r + 4)`. -/
theorem wu_lemma25_short_assemble_t12030 (r A X y C : ℝ) (hr : 0 < r) (hX : 3 ≤ X)
    (hy : 0 ≤ y) (hC : 0 < C) (a b : ℕ) (ha : 2 ≤ a) (hb : (b : ℝ) ≤ log X ^ r)
    (Y Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ)
    (hsingle : ∀ f ∈ Icc a b, ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive →
      ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
          Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
      C * (f : ℝ) ^ 2 * y / log X ^ (A + 4 * r + 4)) :
    ∑ f ∈ Icc a b,
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
              Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
      C * y / log X ^ A := by
  have hxlog1 : 1 ≤ log X := by
    have h1 : exp 1 ≤ X := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by linarith)).2 h1
  have hxlog0 : 0 < log X := by linarith
  have hlogpow : 0 < log X ^ (A + 4 * r + 4) := Real.rpow_pos_of_pos hxlog0 _
  have hf_bound : ∀ f ∈ Icc a b,
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
        ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
            Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
      C * (f : ℝ) ^ 3 * y / log X ^ (A + 4 * r + 4) := by
    intro f hf
    have hf1 : 1 ≤ f := by have := (mem_Icc.mp hf).1; omega
    set c : ℝ := C * (f : ℝ) ^ 2 * y / log X ^ (A + 4 * r + 4) with hc
    have hc0 : 0 ≤ c := div_nonneg (by positivity) hlogpow.le
    have hle := Finset.sum_le_sum (s := (univ : Finset (DirichletCharacter ℂ f)).filter
        (fun χ => χ.IsPrimitive))
      (f := fun χ => ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
          Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖)
      (g := fun _ => c)
      (fun χ hχ => hsingle f hf χ (Finset.mem_filter.mp hχ).2)
    rw [Finset.sum_const, nsmul_eq_mul] at hle
    have hcard := wu_prim_card_le f hf1 (fun χ => χ.IsPrimitive)
    have htot : (f.totient : ℝ) ≤ (f : ℝ) := by exact_mod_cast Nat.totient_le f
    have hstep := mul_le_mul_of_nonneg_right (hcard.trans htot) hc0
    calc _ ≤ _ := hle
      _ ≤ (f : ℝ) * c := hstep
      _ = C * (f : ℝ) ^ 3 * y / log X ^ (A + 4 * r + 4) := by rw [hc]; ring
  have hcube : ∑ f ∈ Icc a b, (f : ℝ) ^ 3 ≤ log X ^ (4 * r + 4) := by
    have hcard : ((Icc a b).card : ℝ) ≤ (b : ℝ) := by
      rw [Nat.card_Icc]
      have hle : b + 1 - a ≤ b := by omega
      exact_mod_cast hle
    calc ∑ f ∈ Icc a b, (f : ℝ) ^ 3
        ≤ ∑ _f ∈ Icc a b, (b : ℝ) ^ 3 := by
          apply Finset.sum_le_sum
          intro f hf
          have hfB : (f : ℝ) ≤ (b : ℝ) := by exact_mod_cast (mem_Icc.mp hf).2
          exact pow_le_pow_left₀ (Nat.cast_nonneg f) hfB 3
      _ = ((Icc a b).card : ℝ) * (b : ℝ) ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (b : ℝ) * (b : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (b : ℝ) ^ 4 := by ring
      _ ≤ (log X ^ r) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg b) hb 4
      _ = log X ^ (4 * r) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hxlog0.le]
          congr 1
          push_cast
          ring
      _ ≤ log X ^ (4 * r + 4) := Real.rpow_le_rpow_of_exponent_le hxlog1 (by linarith)
  calc _ ≤ ∑ f ∈ Icc a b, C * (f : ℝ) ^ 3 * y / log X ^ (A + 4 * r + 4) :=
        Finset.sum_le_sum hf_bound
    _ = C * y / log X ^ (A + 4 * r + 4) * ∑ f ∈ Icc a b, (f : ℝ) ^ 3 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro f _
        ring
    _ ≤ C * y / log X ^ (A + 4 * r + 4) * log X ^ (4 * r + 4) :=
        mul_le_mul_of_nonneg_left hcube (by positivity)
    _ = C * y / log X ^ A := by
        have hsplit : log X ^ (A + 4 * r + 4) = log X ^ A * log X ^ (4 * r + 4) := by
          rw [← Real.rpow_add hxlog0]
          congr 1
          ring
        rw [hsplit]
        have hA0 : log X ^ A ≠ 0 := (Real.rpow_pos_of_pos hxlog0 A).ne'
        have hB0 : log X ^ (4 * r + 4) ≠ 0 := (Real.rpow_pos_of_pos hxlog0 _).ne'
        field_simp [hA0, hB0]

open Classical in
/-- LEAF: the small-conductor estimate. The total over conductors from 2 to
floor (log X) ^ (r / 2) of the norms of the short-interval von Mangoldt character sums
over the chosen window is at most K y / (log X) ^ A. -/
theorem leaf_wu_lemma25_short_small_conductor :
    ∀ ε r A : ℝ, 0 < ε → 0 < r → 0 < A →
      ∃ K : ℝ, 0 < K ∧ ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ y : ℝ, X ^ (3 / 5 + ε) ≤ y → y ≤ X →
      ∀ (Y Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 0 ≤ Y f χ ∧ Y f χ ≤ y ∧ X / 2 < Z f χ ∧ Z f χ ≤ X) →
        ∑ f ∈ (Icc 2 ⌊log X ^ (r / 2)⌋₊),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
                  Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          K * y / log X ^ A := by
  intro ε r A hε hr hA
  -- Wu 1993 Lemma 2.5 for one primitive character of conductor at most (log X)^r:
  -- needs Siegel's theorem and a zero density estimate, neither in Mathlib.
  have hsingle : ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ y z w : ℝ,
      X ^ (3 / 5 + ε) ≤ y → y ≤ X → X / 2 < z → z ≤ X → 0 ≤ w → w ≤ y →
      ∀ (f : ℕ) (χ : DirichletCharacter ℂ f), 2 ≤ f → (f : ℝ) ≤ log X ^ r →
        χ.IsPrimitive →
        ‖∑ n ∈ (range (⌊z + w⌋₊ + 1)).filter (fun (n : ℕ) =>
            z < (n : ℝ) ∧ (n : ℝ) ≤ z + w),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
        C * (f : ℝ) ^ 2 * y / log X ^ (A + 4 * r + 4) := by
    sorry
  obtain ⟨C, hC, X0, hX0⟩ := hsingle
  refine ⟨C, hC, max X0 3, ?_⟩
  intro X hX y hy0 hyX Y Z hYZ
  have hX0' : X0 ≤ X := (le_max_left _ _).trans hX
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hxlog1 : 1 ≤ log X := by
    have h1 : exp 1 ≤ X := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by linarith)).2 h1
  have hypos : 0 ≤ y := (Real.rpow_nonneg (by linarith) _).trans hy0
  have hb : ((⌊log X ^ (r / 2)⌋₊ : ℕ) : ℝ) ≤ log X ^ r :=
    (Nat.floor_le (Real.rpow_nonneg (by linarith) _)).trans
      (Real.rpow_le_rpow_of_exponent_le hxlog1 (by linarith))
  apply wu_lemma25_short_assemble_t12030 r A X y C hr hX3 hypos hC 2 _ le_rfl hb Y Z
  intro f hf χ hχ
  obtain ⟨hY0, hYy, hZ1, hZ2⟩ := hYZ f χ
  have hfb : (f : ℝ) ≤ log X ^ r :=
    (by exact_mod_cast (mem_Icc.mp hf).2 : (f : ℝ) ≤ (⌊log X ^ (r / 2)⌋₊ : ℝ)).trans hb
  exact hX0 X hX0' y (Z f χ) (Y f χ) hy0 hyX hZ1 hZ2 hY0 hYy f χ (mem_Icc.mp hf).1 hfb hχ

open Classical in
/-- LEAF: the large-conductor estimate. The total over conductors strictly above
floor (log X) ^ (r / 2) and at most floor (log X) ^ r of the norms of the
short-interval von Mangoldt character sums over the chosen window is at most
K y / (log X) ^ A. -/
theorem leaf_wu_lemma25_short_large_conductor :
    ∀ ε r A : ℝ, 0 < ε → 0 < r → 0 < A →
      ∃ K : ℝ, 0 < K ∧ ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ y : ℝ, X ^ (3 / 5 + ε) ≤ y → y ≤ X →
      ∀ (Y Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 0 ≤ Y f χ ∧ Y f χ ≤ y ∧ X / 2 < Z f χ ∧ Z f χ ≤ X) →
        ∑ f ∈ (Icc (⌊log X ^ (r / 2)⌋₊ + 1) ⌊log X ^ r⌋₊),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
                  Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          K * y / log X ^ A := by
  intro ε r A hε hr hA
  -- Wu 1993 Lemma 2.5 for one primitive character of conductor at most (log X)^r:
  -- needs Siegel's theorem and a zero density estimate, neither in Mathlib.
  have hsingle : ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ y z w : ℝ,
      X ^ (3 / 5 + ε) ≤ y → y ≤ X → X / 2 < z → z ≤ X → 0 ≤ w → w ≤ y →
      ∀ (f : ℕ) (χ : DirichletCharacter ℂ f), 2 ≤ f → (f : ℝ) ≤ log X ^ r →
        χ.IsPrimitive →
        ‖∑ n ∈ (range (⌊z + w⌋₊ + 1)).filter (fun (n : ℕ) =>
            z < (n : ℝ) ∧ (n : ℝ) ≤ z + w),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
        C * (f : ℝ) ^ 2 * y / log X ^ (A + 4 * r + 4) := by
    sorry
  obtain ⟨C, hC, X0, hX0⟩ := hsingle
  refine ⟨C, hC, max X0 3, ?_⟩
  intro X hX y hy0 hyX Y Z hYZ
  have hX0' : X0 ≤ X := (le_max_left _ _).trans hX
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hxlog1 : 1 ≤ log X := by
    have h1 : exp 1 ≤ X := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by linarith)).2 h1
  have hypos : 0 ≤ y := (Real.rpow_nonneg (by linarith) _).trans hy0
  have ha1 : 1 ≤ ⌊log X ^ (r / 2)⌋₊ := by
    apply Nat.le_floor
    have h0 : 0 ≤ r / 2 := by linarith
    simpa using Real.rpow_le_rpow (show (0 : ℝ) ≤ 1 by norm_num) hxlog1 h0
  have hb : ((⌊log X ^ r⌋₊ : ℕ) : ℝ) ≤ log X ^ r :=
    Nat.floor_le (Real.rpow_nonneg (by linarith) _)
  apply wu_lemma25_short_assemble_t12030 r A X y C hr hX3 hypos hC _ _ (by omega) hb Y Z
  intro f hf χ hχ
  obtain ⟨hY0, hYy, hZ1, hZ2⟩ := hYZ f χ
  have hfb : (f : ℝ) ≤ log X ^ r :=
    (by exact_mod_cast (mem_Icc.mp hf).2 : (f : ℝ) ≤ (⌊log X ^ r⌋₊ : ℝ)).trans hb
  have hf2 : 2 ≤ f := by have := (mem_Icc.mp hf).1; omega
  exact hX0 X hX0' y (Z f χ) (Y f χ) hy0 hyX hZ1 hZ2 hY0 hYy f χ hf2 hfb hχ

open Classical in
/-- The target estimate assembled from the three leaves: split the conductor range at
floor (log X) ^ (r / 2), apply the small-conductor and large-conductor bounds, and add
the two constants. -/
theorem leaf_wu_lemma25_short_split :
    ∀ ε r A : ℝ, 0 < ε → 0 < r → 0 < A →
      ∃ K : ℝ, 0 < K ∧ ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ y : ℝ, X ^ (3 / 5 + ε) ≤ y → y ≤ X →
      ∀ (Y Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 0 ≤ Y f χ ∧ Y f χ ≤ y ∧ X / 2 < Z f χ ∧ Z f χ ≤ X) →
        ∑ f ∈ (Icc 2 ⌊log X ^ r⌋₊),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
                  Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          K * y / log X ^ A := by
  intro ε r A hε hr hA
  obtain ⟨K1, hK1, X01, hX01⟩ :=
    leaf_wu_lemma25_short_small_conductor ε r A hε hr hA
  obtain ⟨K2, hK2, X02, hX02⟩ :=
    leaf_wu_lemma25_short_large_conductor ε r A hε hr hA
  refine ⟨K1 + K2, by linarith, max (max X01 X02) 3, ?_⟩
  intro X hX y hy0 hyX Y Z hYZ
  have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  have hX01' : X01 ≤ X :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX02' : X02 ≤ X :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hxlog : 1 ≤ log X := by
    have h1 : exp 1 ≤ X := by
      have := Real.exp_one_lt_d9
      linarith
    exact (Real.le_log_iff_exp_le (by linarith)).2 h1
  have ha1 : 1 ≤ ⌊log X ^ (r / 2)⌋₊ := by
    apply Nat.le_floor
    have h1 : 0 ≤ r / 2 := by linarith
    simpa using Real.rpow_le_rpow (show (0 : ℝ) ≤ 1 by norm_num) hxlog h1
  have hab : ⌊log X ^ (r / 2)⌋₊ ≤ ⌊log X ^ r⌋₊ := by
    apply Nat.floor_le_floor
    exact Real.rpow_le_rpow_of_exponent_le hxlog (by linarith)
  have hsmall := hX01 X hX01' y hy0 hyX Y Z hYZ
  have hlarge := hX02 X hX02' y hy0 hyX Y Z hYZ
  have hsplit := leaf_wu_lemma25_short_conductor_split
    ⌊log X ^ (r / 2)⌋₊ ⌊log X ^ r⌋₊ ha1 hab
    (fun f => ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
      ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
          Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖)
  calc
    ∑ f ∈ (Icc 2 ⌊log X ^ r⌋₊),
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
              Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖
        = ∑ f ∈ (Icc 2 ⌊log X ^ (r / 2)⌋₊),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
                  Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖
          + ∑ f ∈ (Icc (⌊log X ^ (r / 2)⌋₊ + 1) ⌊log X ^ r⌋₊),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
                  Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ := hsplit
    _ ≤ K1 * y / log X ^ A + K2 * y / log X ^ A := add_le_add hsmall hlarge
    _ = (K1 + K2) * y / log X ^ A := by ring

#print axioms leaf_wu_lemma25_short_split

end LeanLab.Cai2002

import LeanLab.Cai2002.SPLIT_leaf_wu_lemma25_short

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: single-character short-interval estimate. For a short window
`(z, u]` lying inside `[X / 2, 3 X / 2]` with `u - z <= y / 2`, the
von Mangoldt character sum for a primitive character modulo `f >= 2` is at
most `C * f^2 * y / (log X)^(A + 4 * r + 4)`. -/
theorem leaf_wu_lemma25_short_single_char_bound :
    ∀ ε r A : ℝ, 0 < ε → 0 < r → 0 < A →
      ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ y z u : ℝ,
        X ^ (3 / 5 + ε) ≤ y → y ≤ X → X / 2 < z → z ≤ 3 / 2 * X →
        0 ≤ u - z → u - z ≤ y / 2 →
        ∀ (f : ℕ) (χ : DirichletCharacter ℂ f), 2 ≤ f → χ.IsPrimitive →
          ‖∑ n ∈ (range (⌊u⌋₊ + 1)).filter (fun (n : ℕ) =>
              z < (n : ℝ) ∧ (n : ℝ) ≤ u),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          C * (f : ℝ) ^ 2 * y / log X ^ (A + 4 * r + 4) := by
  intro ε r A hε hr hA
  -- Mathlib (this snapshot, mathlib4 rev v4.35.0) and the LeanLab package contain no PNT for
  -- Dirichlet characters, no zero-free region for Dirichlet L-functions, no explicit formula
  -- and no short-interval character sum estimate. The only available scale is Chebyshev's
  -- elementary bound ∑_{n ≤ x} Λ(n) = O(x), which gives ‖∑_{z<n≤u} Λ(n)χ(n)‖ = O(X), while
  -- the goal requires O(y / log ^ (A + 4 * r + 4) X) uniformly in f with y as small as
  -- X ^ (3 / 5 + ε), i.e. o(X) for fixed f; no choice of C bridges this gap.
  -- Attempted: exact? / apply? on the goal -- no applicable lemma.
  exact?

/-- LEAF: midpoint splitting identity. For any `w >= 0`, the norm of the
filtered sum over `(z, z + w]` is at most the sum of the norms of the two
filtered sums obtained by cutting the interval at the midpoint `z + w / 2`. -/
theorem leaf_wu_lemma25_short_midpoint_split
    (F : ℕ → ℂ) (z w : ℝ) (hw : 0 ≤ w) :
    ‖∑ n ∈ (range (⌊z + w⌋₊ + 1)).filter (fun (n : ℕ) =>
          z < (n : ℝ) ∧ (n : ℝ) ≤ z + w), F n‖ ≤
      ‖∑ n ∈ (range (⌊z + w / 2⌋₊ + 1)).filter (fun (n : ℕ) =>
          z < (n : ℝ) ∧ (n : ℝ) ≤ z + w / 2), F n‖ +
      ‖∑ n ∈ (range (⌊z + w⌋₊ + 1)).filter (fun (n : ℕ) =>
          z + w / 2 < (n : ℝ) ∧ (n : ℝ) ≤ z + w), F n‖ := by
  let Sk := (range (⌊z + w⌋₊ + 1)).filter (fun (n : ℕ) =>
    z < (n : ℝ) ∧ (n : ℝ) ≤ z + w)
  let S1 := (range (⌊z + w / 2⌋₊ + 1)).filter (fun (n : ℕ) =>
    z < (n : ℝ) ∧ (n : ℝ) ≤ z + w / 2)
  let S2 := (range (⌊z + w⌋₊ + 1)).filter (fun (n : ℕ) =>
    z + w / 2 < (n : ℝ) ∧ (n : ℝ) ≤ z + w)
  change ‖∑ n ∈ Sk, F n‖ ≤ ‖∑ n ∈ S1, F n‖ + ‖∑ n ∈ S2, F n‖
  have hmid_le : z + w / 2 ≤ z + w := by linarith
  have hfl : ⌊z + w / 2⌋₊ ≤ ⌊z + w⌋₊ := Nat.floor_le_floor hmid_le
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [S1, S2, mem_filter] at h1 h2
    linarith [h1.2.2, h2.2.1]
  have hunion : Sk = S1 ∪ S2 := by
    ext n
    simp only [Sk, S1, S2, mem_filter, mem_union, mem_range]
    constructor
    · intro hn
      by_cases hle : (n : ℝ) ≤ z + w / 2
      · have hnle : n ≤ ⌊z + w / 2⌋₊ := Nat.le_floor hle
        left
        exact ⟨by omega, hn.2.1, hle⟩
      · right
        exact ⟨hn.1, lt_of_not_ge hle, hn.2.2⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨by omega, h2, by linarith⟩
      · exact ⟨h1, by linarith, h3⟩
  have e : ∑ n ∈ Sk, F n = ∑ n ∈ S1, F n + ∑ n ∈ S2, F n := by
    rw [hunion, Finset.sum_union hdisj]
  calc ‖∑ n ∈ Sk, F n‖ = ‖∑ n ∈ S1, F n + ∑ n ∈ S2, F n‖ := by rw [e]
    _ ≤ ‖∑ n ∈ S1, F n‖ + ‖∑ n ∈ S2, F n‖ := norm_add_le _ _

open Classical in
/-- LEAF: the number of primitive complex Dirichlet characters modulo a
positive integer `f` is at most `f`. -/
theorem leaf_wu_lemma25_short_primitive_card (f : ℕ) (hf : 1 ≤ f) :
    (((univ : Finset (DirichletCharacter ℂ f)).filter
        (fun χ => χ.IsPrimitive)).card : ℝ) ≤ (f : ℝ) := by
  have : NeZero f := ⟨by omega⟩
  have h1 := Finset.card_filter_le (univ : Finset (DirichletCharacter ℂ f))
    (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive)
  have h2 : (univ : Finset (DirichletCharacter ℂ f)).card = f.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ f
  rw [h2] at h1
  have hle : (((univ : Finset (DirichletCharacter ℂ f)).filter
      (fun χ => χ.IsPrimitive)).card : ℝ) ≤ (f.totient : ℝ) := by
    exact_mod_cast h1
  have htot : (f.totient : ℝ) ≤ (f : ℝ) := by exact_mod_cast Nat.totient_le f
  exact hle.trans htot

/-- LEAF: the cubic conductor sum up to the midpoint cutoff
`floor (log X)^(r / 2)` is at most `(log X)^(4 * r + 4)` for `X >= 3`. -/
theorem leaf_wu_lemma25_short_conductor_cube_sum
    (X r : ℝ) (hX : 3 ≤ X) (hr : 0 < r) :
    ∑ f ∈ (Icc 2 ⌊log X ^ (r / 2)⌋₊), (f : ℝ) ^ 3 ≤
      log X ^ (4 * r + 4) := by
  have hxpos : 0 < X := by linarith
  have hxlog1 : 1 ≤ log X := by
    have h1 : exp 1 ≤ X := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by linarith)).2 h1
  have hxlog0 : 0 < log X := by linarith
  set B := ⌊log X ^ (r / 2)⌋₊ with hBdef
  have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hcard : ((Icc 2 B).card : ℝ) ≤ (B : ℝ) := by
    rw [Nat.card_Icc]
    have : B + 1 - 2 ≤ B := by omega
    exact_mod_cast this
  have hcube : ∑ f ∈ Icc 2 B, (f : ℝ) ^ 3 ≤ (B : ℝ) ^ 4 := by
    calc ∑ f ∈ Icc 2 B, (f : ℝ) ^ 3
        ≤ ∑ _f ∈ Icc 2 B, ((B : ℝ) ^ 3) := by
          apply Finset.sum_le_sum
          intro f hf
          have hfB : (f : ℝ) ≤ (B : ℝ) := by
            exact_mod_cast (mem_Icc.mp hf).2
          exact pow_le_pow_left₀ (Nat.cast_nonneg f) hfB 3
      _ = ((Icc 2 B).card : ℝ) * (B : ℝ) ^ 3 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (B : ℝ) * (B : ℝ) ^ 3 := by
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (B : ℝ) ^ 4 := by ring
  have hB_le : (B : ℝ) ≤ log X ^ (r / 2) :=
    Nat.floor_le (Real.rpow_nonneg hxlog0.le _)
  have hB4_le : (B : ℝ) ^ 4 ≤ log X ^ (4 * r + 4) := by
    calc (B : ℝ) ^ 4
        ≤ (log X ^ (r / 2)) ^ 4 := pow_le_pow_left₀ hB0 hB_le 4
      _ = log X ^ (2 * r) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hxlog0.le]
          congr 1
          push_cast
          ring
      _ ≤ log X ^ (4 * r + 4) :=
          Real.rpow_le_rpow_of_exponent_le hxlog1 (by linarith)
  exact hcube.trans hB4_le

open Classical in
/-- Assembly of the small-conductor estimate from the four leaves: split each
window at its midpoint, sum the single-character bounds over the at most `f`
primitive characters modulo `f`, and sum `f^3` over `2 <= f <= floor (log X)^(r/2)`. -/
theorem leaf_wu_lemma25_short_small_conductor_split : ∀ ε r A : ℝ, 0 < ε → 0 < r → 0 < A → ∃ K : ℝ, 0 < K ∧ ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ y : ℝ, X ^ (3 / 5 + ε) ≤ y → y ≤ X → ∀ (Y Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ), (∀ f χ, 0 ≤ Y f χ ∧ Y f χ ≤ y ∧ X / 2 < Z f χ ∧ Z f χ ≤ X) → ∑ f ∈ (Icc 2 ⌊log X ^ (r / 2)⌋₊), ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) => Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤ K * y / log X ^ A := by
  intro ε r A hε hr hA
  obtain ⟨C, hC, X0, hX0⟩ :=
    leaf_wu_lemma25_short_single_char_bound ε r A hε hr hA
  refine ⟨2 * C, by linarith, max X0 3, ?_⟩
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
  have hterm : ∀ (f : ℕ) (χ : DirichletCharacter ℂ f), 2 ≤ f → χ.IsPrimitive →
      ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
          Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
      2 * C * (f : ℝ) ^ 2 * y / log X ^ (A + 4 * r + 4) := by
    intro f χ hf hχ
    obtain ⟨hY0, hYy, hZ1, hZ2⟩ := hYZ f χ
    have hcut := leaf_wu_lemma25_short_midpoint_split
      (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f))
      (Z f χ) (Y f χ) hY0
    have h1 := hX0 X hX0' y (Z f χ) (Z f χ + Y f χ / 2) hy0 hyX hZ1
      (by linarith) (by linarith) (by linarith) f χ hf hχ
    have h2 := hX0 X hX0' y (Z f χ + Y f χ / 2) (Z f χ + Y f χ) hy0 hyX
      (by linarith) (by linarith) (by linarith) (by linarith) f χ hf hχ
    calc ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
          Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖
        ≤ ‖∑ n ∈ (range (⌊Z f χ + Y f χ / 2⌋₊ + 1)).filter (fun (n : ℕ) =>
            Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ / 2),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ +
          ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
            Z f χ + Y f χ / 2 < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ := hcut
      _ ≤ C * (f : ℝ) ^ 2 * y / log X ^ (A + 4 * r + 4) +
          C * (f : ℝ) ^ 2 * y / log X ^ (A + 4 * r + 4) := add_le_add h1 h2
      _ = 2 * C * (f : ℝ) ^ 2 * y / log X ^ (A + 4 * r + 4) := by ring
  have hf_bound : ∀ f ∈ Icc 2 ⌊log X ^ (r / 2)⌋₊,
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
        ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
            Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
      2 * C * (f : ℝ) ^ 3 * y / log X ^ (A + 4 * r + 4) := by
    intro f hf
    have hf2 : 2 ≤ f := (mem_Icc.mp hf).1
    have hf1 : 1 ≤ f := by omega
    have hc0 : 0 ≤ 2 * C * (f : ℝ) ^ 2 * y / log X ^ (A + 4 * r + 4) := by
      apply div_nonneg
      · apply mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le) (by positivity)) hypos
      · exact hlogpow.le
    have hle := Finset.sum_le_sum (s := (univ : Finset (DirichletCharacter ℂ f)).filter
        (fun χ => χ.IsPrimitive))
      (f := fun χ => ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
          Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖)
      (g := fun _ => 2 * C * (f : ℝ) ^ 2 * y / log X ^ (A + 4 * r + 4))
      (fun χ hχ => hterm f χ hf2 (Finset.mem_filter.mp hχ).2)
    rw [Finset.sum_const, nsmul_eq_mul] at hle
    have hcard := leaf_wu_lemma25_short_primitive_card f hf1
    calc ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
              Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖
        ≤ (((univ : Finset (DirichletCharacter ℂ f)).filter
            (fun χ => χ.IsPrimitive)).card : ℝ) *
            (2 * C * (f : ℝ) ^ 2 * y / log X ^ (A + 4 * r + 4)) := hle
      _ ≤ (f : ℝ) * (2 * C * (f : ℝ) ^ 2 * y / log X ^ (A + 4 * r + 4)) :=
          mul_le_mul_of_nonneg_right hcard hc0
      _ = 2 * C * (f : ℝ) ^ 3 * y / log X ^ (A + 4 * r + 4) := by ring
  have hsum_f := Finset.sum_le_sum (fun f hf => hf_bound f hf)
  have hcube := leaf_wu_lemma25_short_conductor_cube_sum X r hX3 hr
  have hcoef0 : 0 ≤ 2 * C * y / log X ^ (A + 4 * r + 4) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le) hypos) hlogpow.le
  calc ∑ f ∈ (Icc 2 ⌊log X ^ (r / 2)⌋₊),
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
              Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖
      ≤ ∑ f ∈ (Icc 2 ⌊log X ^ (r / 2)⌋₊),
          2 * C * (f : ℝ) ^ 3 * y / log X ^ (A + 4 * r + 4) := hsum_f
    _ = 2 * C * y / log X ^ (A + 4 * r + 4) *
        ∑ f ∈ (Icc 2 ⌊log X ^ (r / 2)⌋₊), (f : ℝ) ^ 3 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro f _
        ring
    _ ≤ 2 * C * y / log X ^ (A + 4 * r + 4) * log X ^ (4 * r + 4) :=
        mul_le_mul_of_nonneg_left hcube hcoef0
    _ = (2 * C) * y / log X ^ A := by
        have hsplit : log X ^ (A + 4 * r + 4) =
            log X ^ A * log X ^ (4 * r + 4) := by
          rw [← Real.rpow_add hxlog0]
          congr 1
          ring
        rw [hsplit]
        have hA0 : log X ^ A ≠ 0 := (Real.rpow_pos_of_pos hxlog0 A).ne'
        have hB0 : log X ^ (4 * r + 4) ≠ 0 :=
          (Real.rpow_pos_of_pos hxlog0 _).ne'
        field_simp [hA0, hB0]

end LeanLab.Cai2002

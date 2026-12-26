/-
Split of the OPEN LEAF `leaf_wu_R2_small_unrestricted_short` into three strictly
smaller steps: a single-character half-interval estimate, an interval-splitting
inequality for the von Mangoldt character sum, and an elementary conductor cube-sum
budget.  The assembly combines the three leaves into the exact statement of the
target without using the target theorem.

No definitions added.  AI wrote the Lean code.
-/
import LeanLab.Cai2002.SPLIT_leaf_wu_R2_small_unrestricted

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

open Classical in
/-- LEAF: single-character half-interval estimate. For one primitive character modulo a
single conductor f at least two, an interval of length at most y / 2 whose left endpoint
lies in (X / 2, 3 X / 2] has its von Mangoldt character sum bounded by a fixed constant
times f^2 y and divided by log X to the exponent A + 4 r + 4. This is the analytic
estimate restricted to one character and half the interval length. -/
theorem leaf_wu_R2_small_unrestricted_short_single_character :
    ∀ ε r A : ℝ, 0 < ε → 0 < r → 0 < A →
      ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ y z u : ℝ,
        X ^ (3 / 5 + ε) ≤ y → y ≤ X → X / 2 < z → z ≤ 3 / 2 * X →
        0 ≤ u - z → u - z ≤ y / 2 →
        ∀ (f : ℕ) (χ : DirichletCharacter ℂ f), 2 ≤ f → χ.IsPrimitive →
          ‖∑ n ∈ (range (⌊u⌋₊ + 1)).filter (fun (n : ℕ) =>
              z < (n : ℝ) ∧ (n : ℝ) ≤ u),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          C * (f : ℝ) ^ 2 * y / log X ^ (A + 4 * r + 4) := by
  sorry

open Classical in
/-- LEAF: interval-splitting inequality. For z at most t at most u, the von Mangoldt
character sum over (z, u] is the sum of its pieces over (z, t] and (t, u], so the
triangle inequality bounds the norm of the full sum by the sum of the two piece norms. -/
theorem leaf_wu_R2_small_unrestricted_short_interval_cut
    (f : ℕ) (χ : DirichletCharacter ℂ f) (z t u : ℝ) (hzt : z ≤ t) (htu : t ≤ u) :
    ‖∑ n ∈ (range (⌊u⌋₊ + 1)).filter (fun (n : ℕ) =>
        z < (n : ℝ) ∧ (n : ℝ) ≤ u),
      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
    ‖∑ n ∈ (range (⌊t⌋₊ + 1)).filter (fun (n : ℕ) =>
        z < (n : ℝ) ∧ (n : ℝ) ≤ t),
      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ +
    ‖∑ n ∈ (range (⌊u⌋₊ + 1)).filter (fun (n : ℕ) =>
        t < (n : ℝ) ∧ (n : ℝ) ≤ u),
      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ := by
  let F : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)
  let Sfull := (range (⌊u⌋₊ + 1)).filter (fun (n : ℕ) => z < (n : ℝ) ∧ (n : ℝ) ≤ u)
  let S1 := (range (⌊t⌋₊ + 1)).filter (fun (n : ℕ) => z < (n : ℝ) ∧ (n : ℝ) ≤ t)
  let S2 := (range (⌊u⌋₊ + 1)).filter (fun (n : ℕ) => t < (n : ℝ) ∧ (n : ℝ) ≤ u)
  change ‖∑ n ∈ Sfull, F n‖ ≤ ‖∑ n ∈ S1, F n‖ + ‖∑ n ∈ S2, F n‖
  have hfl : ⌊t⌋₊ ≤ ⌊u⌋₊ := Nat.floor_le_floor htu
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [S1, S2, mem_filter] at h1 h2
    linarith [h1.2.2, h2.2.1]
  have hunion : Sfull = S1 ∪ S2 := by
    ext n
    simp only [Sfull, S1, S2, mem_filter, mem_union, mem_range]
    constructor
    · intro hn
      by_cases hle : (n : ℝ) ≤ t
      · left
        have hnle : n ≤ ⌊t⌋₊ := Nat.le_floor hle
        exact ⟨by omega, hn.2.1, hle⟩
      · right
        exact ⟨hn.1, lt_of_not_ge hle, hn.2.2⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨by omega, h2, h3.trans htu⟩
      · exact ⟨h1, hzt.trans_lt h2, h3⟩
  have hsum : ∑ n ∈ Sfull, F n = ∑ n ∈ S1, F n + ∑ n ∈ S2, F n := by
    rw [hunion, Finset.sum_union hdisj]
  calc ‖∑ n ∈ Sfull, F n‖ = ‖∑ n ∈ S1, F n + ∑ n ∈ S2, F n‖ := by rw [hsum]
    _ ≤ ‖∑ n ∈ S1, F n‖ + ‖∑ n ∈ S2, F n‖ := norm_add_le _ _

/-- LEAF: conductor cube-sum budget. The sum of f^3 over conductors from 2 to
floor (log X ^ r) is at most log X to the exponent 4 r + 1, the power forced by the
fourth power of the conductor ceiling. -/
theorem leaf_wu_R2_small_unrestricted_short_conductor_budget
    (r X : ℝ) (hr : 0 < r) (hX : 3 ≤ X) :
    ∑ f ∈ Icc 2 ⌊log X ^ r⌋₊, (f : ℝ) ^ 3 ≤ log X ^ (4 * r + 1) := by
  have hXpos : 0 < X := by linarith
  have hlog1 : 1 ≤ log X := by
    have h1 : exp 1 ≤ X := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le hXpos).2 h1
  have hlog0 : 0 < log X := by linarith
  set B := ⌊log X ^ r⌋₊ with hBdef
  have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hcard : ((Icc 2 B).card : ℝ) ≤ (B : ℝ) := by
    rw [Nat.card_Icc]
    have hle : B + 1 - 2 ≤ B := by omega
    exact_mod_cast hle
  have hcube : ∑ f ∈ Icc 2 B, (f : ℝ) ^ 3 ≤ (B : ℝ) ^ 4 := by
    calc ∑ f ∈ Icc 2 B, (f : ℝ) ^ 3
        ≤ ∑ _f ∈ Icc 2 B, ((B : ℝ) ^ 3) := by
          refine Finset.sum_le_sum (fun f hf => ?_)
          have hfB : (f : ℝ) ≤ (B : ℝ) := by
            exact_mod_cast (mem_Icc.mp hf).2
          exact pow_le_pow_left₀ (Nat.cast_nonneg f) hfB 3
      _ = ((Icc 2 B).card : ℝ) * (B : ℝ) ^ 3 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (B : ℝ) * (B : ℝ) ^ 3 := by
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (B : ℝ) ^ 4 := by ring
  have hB_le : (B : ℝ) ≤ log X ^ r :=
    Nat.floor_le (Real.rpow_nonneg hlog0.le r)
  have hB4_le : (B : ℝ) ^ 4 ≤ log X ^ (4 * r + 1) := by
    calc (B : ℝ) ^ 4
        ≤ (log X ^ r) ^ 4 := pow_le_pow_left₀ hB0 hB_le 4
      _ = log X ^ (4 * r) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0.le]
          congr 1
          push_cast
          ring
      _ ≤ log X ^ (4 * r + 1) :=
          Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
  exact hcube.trans hB4_le

open Classical in
/-- Assembly of the unrestricted short-interval estimate from the single-character
estimate, the interval-splitting inequality and the conductor cube-sum budget. -/
theorem leaf_wu_R2_small_unrestricted_short_split :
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
  obtain ⟨C, hC, X0, hX0⟩ :=
    leaf_wu_R2_small_unrestricted_short_single_character ε r A hε hr hA
  refine ⟨2 * C + 1, by positivity, max X0 3, ?_⟩
  intro X hX y hy1 hy2 Y Z hYZ
  have hX0' : X0 ≤ X := (le_max_left _ _).trans hX
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hXpos : 0 < X := by linarith
  have hlog1 : 1 ≤ log X := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlogpos : 0 < log X := by linarith
  have hypos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hXpos _) hy1
  have hchar : ∀ (f : ℕ) (χ : DirichletCharacter ℂ f), 2 ≤ f → χ.IsPrimitive →
      ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
          Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
      2 * C * (f : ℝ) ^ 2 * y / log X ^ (A + 4 * r + 4) := by
    intro f χ hf hprim
    obtain ⟨hY0, hYy, hZ1, hZ2⟩ := hYZ f χ
    have hcut := leaf_wu_R2_small_unrestricted_short_interval_cut f χ
      (Z f χ) (Z f χ + Y f χ / 2) (Z f χ + Y f χ)
      (by linarith) (by linarith)
    have h1 := hX0 X hX0' y (Z f χ) (Z f χ + Y f χ / 2)
      hy1 hy2 hZ1 (by linarith) (by linarith) (by linarith) f χ hf hprim
    have h2 := hX0 X hX0' y (Z f χ + Y f χ / 2) (Z f χ + Y f χ)
      hy1 hy2 (by linarith) (by linarith) (by linarith) (by linarith) f χ hf hprim
    calc
      ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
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
  have hf_bound : ∀ f ∈ Icc 2 ⌊log X ^ r⌋₊,
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
        ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
            Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
      2 * C * (f : ℝ) ^ 3 * y / log X ^ (A + 4 * r + 4) := by
    intro f hf
    have hf2 : 2 ≤ f := (Finset.mem_Icc.mp hf).1
    have hf1 : 1 ≤ f := by omega
    set c : ℝ := 2 * C * (f : ℝ) ^ 2 * y / log X ^ (A + 4 * r + 4) with hc
    have hc0 : 0 ≤ c := by positivity
    have hle : ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
        ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
            Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
        ∑ _χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), c :=
      Finset.sum_le_sum (fun χ hχ => hchar f χ hf2 (Finset.mem_filter.mp hχ).2)
    have hcard := wu_prim_card_le f hf1 (fun χ => χ.IsPrimitive)
    have htot : (f.totient : ℝ) ≤ (f : ℝ) := by exact_mod_cast Nat.totient_le f
    have hcardf : (((univ : Finset (DirichletCharacter ℂ f)).filter
        (fun χ => χ.IsPrimitive)).card : ℝ) ≤ (f : ℝ) := hcard.trans htot
    rw [Finset.sum_const, nsmul_eq_mul] at hle
    have hstep := mul_le_mul_of_nonneg_right hcardf hc0
    calc
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
              Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖
        ≤ (((univ : Finset (DirichletCharacter ℂ f)).filter
            (fun χ => χ.IsPrimitive)).card : ℝ) * c := hle
      _ ≤ (f : ℝ) * c := hstep
      _ = 2 * C * (f : ℝ) ^ 3 * y / log X ^ (A + 4 * r + 4) := by rw [hc]; ring
  have hbudget := leaf_wu_R2_small_unrestricted_short_conductor_budget r X hr hX3
  have hsumf := Finset.sum_le_sum (fun f hf => hf_bound f hf)
  have hfac : ∑ f ∈ Icc 2 ⌊log X ^ r⌋₊,
        (2 * C * (f : ℝ) ^ 3 * y / log X ^ (A + 4 * r + 4))
      = (2 * C * y / log X ^ (A + 4 * r + 4)) *
          ∑ f ∈ Icc 2 ⌊log X ^ r⌋₊, (f : ℝ) ^ 3 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    ring
  have hstep := mul_le_mul_of_nonneg_left hbudget
    (show 0 ≤ 2 * C * y / log X ^ (A + 4 * r + 4) by positivity)
  have hexpand : log X ^ (A + 4 * r + 4) =
      log X ^ (A + 3) * log X ^ (4 * r + 1) := by
    rw [← Real.rpow_add hlogpos]
    congr 1
    ring
  have hfinal : (2 * C * y / log X ^ (A + 4 * r + 4)) * log X ^ (4 * r + 1)
      = 2 * C * y / log X ^ (A + 3) := by
    rw [hexpand]
    have h1 : log X ^ (A + 3) ≠ 0 := (Real.rpow_pos_of_pos hlogpos _).ne'
    have h2 : log X ^ (4 * r + 1) ≠ 0 := (Real.rpow_pos_of_pos hlogpos _).ne'
    field_simp
  have hApos : 0 < log X ^ A := Real.rpow_pos_of_pos hlogpos A
  have hA3pos : 0 < log X ^ (A + 3) := Real.rpow_pos_of_pos hlogpos _
  have hlelog : log X ^ A ≤ log X ^ (A + 3) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
  have hdiv : 1 / log X ^ (A + 3) ≤ 1 / log X ^ A :=
    one_div_le_one_div_of_le hApos hlelog
  have hstep2 : 2 * C * y / log X ^ (A + 3) ≤ (2 * C + 1) * y / log X ^ A := by
    have i1 : 2 * C * y / log X ^ (A + 3) =
        (2 * C * y) * (1 / log X ^ (A + 3)) := by ring
    have i2 : (2 * C + 1) * y / log X ^ A =
        ((2 * C + 1) * y) * (1 / log X ^ A) := by ring
    rw [i1, i2]
    have hcy : 2 * C * y ≤ (2 * C + 1) * y :=
      mul_le_mul_of_nonneg_right (by linarith) hypos.le
    have h1 : (2 * C * y) * (1 / log X ^ (A + 3)) ≤
        ((2 * C + 1) * y) * (1 / log X ^ (A + 3)) :=
      mul_le_mul_of_nonneg_right hcy (by positivity)
    have h2 : ((2 * C + 1) * y) * (1 / log X ^ (A + 3)) ≤
        ((2 * C + 1) * y) * (1 / log X ^ A) :=
      mul_le_mul_of_nonneg_left hdiv (by positivity)
    exact h1.trans h2
  calc
    ∑ f ∈ (Icc 2 ⌊log X ^ r⌋₊),
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
        ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
            Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖
      ≤ ∑ f ∈ Icc 2 ⌊log X ^ r⌋₊,
          (2 * C * (f : ℝ) ^ 3 * y / log X ^ (A + 4 * r + 4)) := hsumf
    _ = (2 * C * y / log X ^ (A + 4 * r + 4)) *
          ∑ f ∈ Icc 2 ⌊log X ^ r⌋₊, (f : ℝ) ^ 3 := hfac
    _ ≤ (2 * C * y / log X ^ (A + 4 * r + 4)) * log X ^ (4 * r + 1) := hstep
    _ = 2 * C * y / log X ^ (A + 3) := hfinal
    _ ≤ (2 * C + 1) * y / log X ^ A := hstep2

end LeanLab.Cai2002

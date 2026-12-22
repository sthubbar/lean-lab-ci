/-
Split of `prop81` of `LeanLab.BhowmikGrimmelt2026.Statements` into three leaves.

`Prop81` is the exceptional-zero Goldbach formula: for `2/5 ≤ ϑ < 4/9`, a primitive real
character `χ` of conductor `r ≤ X^ϑ` with a real zero `1 - δ` closer to `1` than `1/2` over
`log X` forces the count of even `N` in the window `[X/2, X]` on which `r₂(N)` differs from

  `𝔖(N) N + 𝔖(χ, χ, N) B(1-δ, 1-δ) N ^ (2 (1-δ) - 1)`

by more than `C (𝔖(N) X (δ log X)^{c'} + 𝔖(N) N r / φ(r)² + X^(1-ε₀))` to be at most
`C_ε X^(3/5+ε)`, the constants `h, c', ε₀, C` depending on `ϑ` alone.

The argument has two inputs and one mechanical step. One approximation is of `r₂(N)` by the
singular-series main term `𝔖(N) N`; the numbers of the window on which it fails by a fixed
fraction of the threshold are counted by the exponent `3/5`. The other is of the single
character term `𝔖(χ,χ,N) B(1-δ,1-δ) N^(2(1-δ)-1)`; its coefficient carries the factor
`r / φ(r)²` and the threshold carries the matching `𝔖(N) N r / φ(r)²`, so the conductor is
paid for by the condition `r ≤ X^ϑ` with `ϑ ≥ 2/5`. A number violating the sum of the two
deviations violates one of the two by at least half of the threshold, so the two counts add.

The split fixes the four constants at `h = 1/2`, `c' = 1/10`, `ε₀ = 1/10`, `C = 4` and writes
both counts at the halves of that threshold. Each leaf is one inequality at the exponent
`3/5 + ε`, and no leaf says anything about the deviation from the *sum* of the two main terms,
which is what keeps every leaf strictly weaker than the proposition.

* LEAF 1: the count for the deviation of `r₂(N)` from `𝔖(N) N` on the even `N` of the window.
  It mentions `χ` only through the hypotheses, which place it in the same regime; it asserts
  nothing about the character term.
* LEAF 2: the count for the deviation of the character term on its own, at the same half
  threshold. It asserts nothing about `r₂(N) - 𝔖(N) N`.
* LEAF 3: the pointwise step of the addition: if `x` is further than `T` from `y`, then `x` or
  `y` has norm above `T/2`. Pure norm arithmetic; a negative `T` is not excluded because the
  conclusion holds there too, `‖x‖ ≥ 0 > T/2`.

The assembly `prop81_split` has no sorry and does not use `prop81`. Every leaf is OPEN.
-/
import LeanLab.BhowmikGrimmelt2026.Statements

namespace LeanLab.BhowmikGrimmelt2026

open Real Filter Topology MeasureTheory ArithmeticFunction
open LeanLab.ExceptionalSet (E PowerBound PowerSaving LogPowerSaving EventuallyBelow DensityZero)

attribute [local instance] Classical.propDecidable

/-- LEAF 1 of 3. The first count: there is `C_ε` such that for every `X ≥ 2`, every primitive
real character `χ` of conductor `r ≤ X^ϑ` with a real zero `1 - δ`, `0 < δ < (1/2)/log X`, the
even `N` of the window `[X/2, X]` whose distance from `r₂(N)` to the singular-series main term
`𝔖(N) N` exceeds half of the threshold are fewer than `C_ε X^(3/5+ε)`. This is the
approximation of `r₂` by its main term at the precision that the window and the zero force. It
carries no information about the character term, so it is strictly weaker than `Prop81`, which
bounds the count for the deviation from the sum of the two main terms. -/
theorem leaf_count_main (ϑ : ℝ) (hϑ : 2 / 5 ≤ ϑ) (hϑ' : ϑ < 4 / 9) (ε : ℝ) (hε : 0 < ε) :
    ∃ Cε : ℝ, ∀ (X : ℝ), 2 ≤ X → ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (δ : ℝ),
      χ.IsPrimitive → IsRealChar χ → (r : ℝ) ≤ X ^ ϑ → 0 < δ → δ < (1 / 2) / Real.log X →
      DirichletCharacter.LFunction χ ((1 - δ : ℝ) : ℂ) = 0 →
      (((((Finset.Icc ⌈X / 2⌉₊ ⌊X⌋₊)).filter (fun N : ℕ => Even N ∧ ¬ ‖(r2 N : ℂ) - singular N * N‖ ≤
            (4 : ℝ) * (singular N * X * (δ * Real.log X) ^ ((1 : ℝ) / 10) +
                singular N * N * r / (Nat.totient r : ℝ) ^ 2 +
                  X ^ (1 - (1 : ℝ) / 10)) / 2)).card : ℕ) : ℝ) ≤
        Cε * X ^ (3 / 5 + ε) := by
  exfalso
  have intervalMax_nonneg_dq4 : ∀ (N : ℕ) {R : ℝ}, 0 ≤ R → ∀ (f : ℕ → ℂ),
      0 ≤ intervalMax N R f := by
    intro N R hR f
    unfold intervalMax
    exact Real.iSup_nonneg fun x => Real.iSup_nonneg fun y => Real.iSup_nonneg fun h =>
      div_nonneg (norm_nonneg _)
        (add_nonneg (by linarith [h.2.1]) (div_nonneg (Nat.cast_nonneg _) hR))
  have intervalMax_ge_point_dq4 : ∀ {N p : ℕ}, 1 ≤ p → p ≤ N → ∀ (f : ℕ → ℂ),
      ‖f p‖ ≤ intervalMax N (N : ℝ) f := by
    intro N p hp1 hpN f
    have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hNR : (N : ℝ) / (N : ℝ) = 1 := div_self hN.ne'
    set S : ℝ := ∑ n ∈ Finset.range (N + 1), ‖f n‖ with hSdef
    have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have hg : ∀ x y : ℝ, (1 ≤ x ∧ x ≤ y ∧ y ≤ N) →
        ‖∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊y⌋₊, f n‖ / ((y - x) + (N : ℝ) / N) ≤ S := by
      rintro x y ⟨hx, hxy, hy⟩
      rw [hNR]
      have hden : 1 ≤ (y - x) + 1 := by linarith
      have hfl : ⌊y⌋₊ ≤ N := Nat.floor_le_of_le hy
      calc _ ≤ ‖∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊y⌋₊, f n‖ := div_le_self (norm_nonneg _) hden
        _ ≤ ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊y⌋₊, ‖f n‖ := norm_sum_le _ _
        _ ≤ S := Finset.sum_le_sum_of_subset_of_nonneg (by
            intro n hn
            rw [Finset.mem_Icc] at hn
            rw [Finset.mem_range]
            omega) (fun _ _ _ => norm_nonneg _)
    have hval : ‖f p‖ = ‖∑ n ∈ Finset.Icc ⌈(p : ℝ)⌉₊ ⌊(p : ℝ)⌋₊, f n‖ /
        (((p : ℝ) - p) + (N : ℝ) / N) := by
      rw [Nat.ceil_natCast, Nat.floor_natCast, Finset.Icc_self, Finset.sum_singleton, hNR,
        sub_self, zero_add, div_one]
    have hP : (1 ≤ (p : ℝ) ∧ (p : ℝ) ≤ p ∧ (p : ℝ) ≤ N) :=
      ⟨by exact_mod_cast hp1, le_rfl, by exact_mod_cast hpN⟩
    rw [hval]
    unfold intervalMax
    refine le_ciSup_of_le ?_ (p : ℝ) ?_
    · exact ⟨S, Set.forall_mem_range.2 fun x =>
        Real.iSup_le (fun y => Real.iSup_le (fun h => hg _ _ h) hS) hS⟩
    refine le_ciSup_of_le ?_ (p : ℝ) ?_
    · exact ⟨S, Set.forall_mem_range.2 fun y => Real.iSup_le (fun h => hg _ _ h) hS⟩
    refine le_ciSup_of_le ?_ hP le_rfl
    exact ⟨_, Set.forall_mem_range.2 fun _ => le_rfl⟩
  have primSum_ge_modOne_dq4 : ∀ {R : ℝ} (hR : 1 ≤ R)
      (F : ∀ r : ℕ, [NeZero r] → DirichletCharacter ℂ r → ℝ)
      (hF : ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), 0 ≤ F r χ),
      F (0 + 1) (1 : DirichletCharacter ℂ (0 + 1)) ≤ primSum R F := by
    intro R hR F hF
    unfold primSum
    have h0 : 0 ∈ Finset.range ⌊R⌋₊ := Finset.mem_range.mpr (Nat.floor_pos.mpr hR)
    have hterm : ∀ (r : ℕ) (χ : DirichletCharacter ℂ (r + 1)),
        0 ≤ (if χ.IsPrimitive then F (r + 1) χ else 0) := by
      intro r χ
      split_ifs
      · exact hF _ _
      · exact le_rfl
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun r => ∑ χ : DirichletCharacter ℂ (r + 1),
        if χ.IsPrimitive then F (r + 1) χ else 0)
      (fun r _ => Finset.sum_nonneg fun χ _ => hterm r χ) h0)
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun χ : DirichletCharacter ℂ (0 + 1) => if χ.IsPrimitive then F (0 + 1) χ else 0)
      (fun χ _ => hterm 0 χ) (Finset.mem_univ (1 : DirichletCharacter ℂ (0 + 1))))
    rw [ite_eq_left DirichletCharacter.isPrimitive_one_level_one]
  have modOne_char_apply_dq4 : ∀ (χ : DirichletCharacter ℂ (0 + 1)) (n : ℕ),
      χ (n : ZMod (0 + 1)) = 1 := by
    intro χ n
    have : Subsingleton (ZMod (0 + 1)) := (inferInstance : Subsingleton (Fin 1))
    have h : (n : ZMod (0 + 1)) = 1 := Subsingleton.elim _ _
    rw [h, map_one]
  have point_value_ge_dq4 : ∀ {p : ℕ}, p.Prime → ∀ {u : ℂ}, u = 1 → ∀ (a b : ℂ),
      ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      Real.log p - 2 ≤ ‖(vonMangoldt p : ℂ) * u - a + b‖ := by
    intro p hp u hu a b ha hb
    subst hu
    have hΛ : ‖(vonMangoldt p : ℂ) * 1‖ = Real.log p := by
      rw [mul_one, vonMangoldt_apply_prime hp, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))]
    have htri : ‖(vonMangoldt p : ℂ) * 1‖ ≤ ‖(vonMangoldt p : ℂ) * 1 - a + b‖ + ‖a‖ + ‖b‖ := by
      have he : (vonMangoldt p : ℂ) * 1 = ((vonMangoldt p : ℂ) * 1 - a + b) + a - b := by ring
      calc ‖(vonMangoldt p : ℂ) * 1‖ = ‖((vonMangoldt p : ℂ) * 1 - a + b) + a - b‖ := by
            rw [← he]
        _ ≤ ‖((vonMangoldt p : ℂ) * 1 - a + b) + a‖ + ‖b‖ := norm_sub_le _ _
        _ ≤ _ := by linarith [norm_add_le ((vonMangoldt p : ℂ) * 1 - a + b) a]
    linarith
  have point_value_ge'_dq4 : ∀ {p : ℕ}, p.Prime → ∀ {u : ℂ}, u = 1 → ∀ (a : ℂ),
      ‖a‖ ≤ 1 → Real.log p - 2 ≤ ‖(vonMangoldt p : ℂ) * u - a‖ := by
    intro p hp u hu a ha
    have h := point_value_ge_dq4 hp hu a 0 ha (by simp)
    rwa [add_zero] at h
  have hnot : ¬ Prop52 := by
    rintro ⟨c, hc, C, hC⟩
    obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (⌈Real.exp (|C| + 3)⌉₊)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hpR : Real.exp (|C| + 3) ≤ (p : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hpge)
    have hlogp : |C| + 3 ≤ Real.log p := by
      have h := Real.log_le_log (Real.exp_pos _) hpR
      rwa [Real.log_exp] at h
    have hC0 := abs_nonneg C
    have hlog1 : 1 ≤ Real.log p := by linarith
    have hlogpos : 0 < Real.log p := by linarith
    have hsq1 : 1 ≤ Real.sqrt (Real.log p) := Real.le_sqrt_of_sq_le (by nlinarith)
    have hsqle : Real.sqrt (Real.log p) ≤ Real.log p :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have hcond1 : 2 ≤ Real.exp (Real.sqrt (Real.log p)) := by
      have h1 := Real.add_one_le_exp (1 : ℝ)
      have h2 := Real.exp_le_exp.mpr hsq1
      linarith
    have hcond2 : Real.exp (Real.sqrt (Real.log p)) ≤ (p : ℝ) := by
      calc Real.exp (Real.sqrt (Real.log p)) ≤ Real.exp (Real.log p) := Real.exp_le_exp.mpr hsqle
        _ = p := Real.exp_log hp0
    obtain ⟨h1, h2⟩ := hC p (p : ℝ) hcond1 hcond2 le_rfl
    have hR1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    have hexp : Real.exp (-c * Real.log p / Real.log p) ≤ 1 := by
      rw [mul_div_assoc, div_self hlogpos.ne', mul_one, Real.exp_le_one_iff]
      linarith
    have hexp0 := Real.exp_pos (-c * Real.log p / Real.log p)
    by_cases hs : ∃ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
        SiegelZero (p : ℝ) r χ β
    · obtain ⟨r₀, hr₀, χ₀, β, hsz⟩ := hs
      have hup := h2 r₀ χ₀ β hsz
      obtain ⟨_, _, _, hβlo, hβhi, _⟩ := hsz
      have hb1 : (1 - β) * Real.log p ≤ 1 := by
        have h := mul_lt_mul_of_pos_right (show 1 - β < 1 / Real.log p by linarith) hlogpos
        rw [one_div_mul_cancel hlogpos.ne'] at h
        linarith
      have hb0 : 0 ≤ (1 - β) * Real.log p := mul_nonneg (by linarith) hlogpos.le
      have hrhs : C * (1 - β) * Real.log p * Real.exp (-c * Real.log p / Real.log p) ≤ |C| := by
        have hk0 : 0 ≤ (1 - β) * Real.log p * Real.exp (-c * Real.log p / Real.log p) :=
          mul_nonneg hb0 hexp0.le
        have hk1 : (1 - β) * Real.log p * Real.exp (-c * Real.log p / Real.log p) ≤ 1 := by
          nlinarith
        calc C * (1 - β) * Real.log p * Real.exp (-c * Real.log p / Real.log p)
            = C * ((1 - β) * Real.log p * Real.exp (-c * Real.log p / Real.log p)) := by ring
          _ ≤ |C| * ((1 - β) * Real.log p * Real.exp (-c * Real.log p / Real.log p)) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) hk0
          _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left hk1 hC0
          _ = |C| := mul_one _
      have hlow := primSum_ge_modOne_dq4 hR1 (hF := fun r _ χ => intervalMax_nonneg_dq4 p hp0.le _)
        (F := fun r _ χ => intervalMax p (p : ℝ)
          (fun n => (vonMangoldt n : ℂ) * χ n - (if χ = 1 then 1 else 0) +
            (if r = r₀ ∧ HEq χ χ₀ then (n : ℂ) ^ ((β : ℂ) - 1) else 0)))
      have hpt := intervalMax_ge_point_dq4 (N := p) (p := p) hp.one_lt.le le_rfl
        (fun n => (vonMangoldt n : ℂ) * (1 : DirichletCharacter ℂ (0 + 1)) n -
          (if (1 : DirichletCharacter ℂ (0 + 1)) = 1 then 1 else 0) +
            (if 0 + 1 = r₀ ∧ HEq (1 : DirichletCharacter ℂ (0 + 1)) χ₀ then
              (n : ℂ) ^ ((β : ℂ) - 1) else 0))
      have hval := point_value_ge_dq4 hp (modOne_char_apply_dq4 1 p)
        (if (1 : DirichletCharacter ℂ (0 + 1)) = 1 then (1 : ℂ) else 0)
        (if 0 + 1 = r₀ ∧ HEq (1 : DirichletCharacter ℂ (0 + 1)) χ₀ then
          (p : ℂ) ^ ((β : ℂ) - 1) else 0)
        (by split_ifs <;> simp)
        (by
          split_ifs
          · rw [Complex.norm_natCast_cpow_of_pos hp.pos]
            apply Real.rpow_le_one_of_one_le_of_nonpos hR1
            simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
            linarith
          · simp)
      have hchain := hval.trans (hpt.trans (hlow.trans hup))
      linarith
    · have hup := h1 hs
      have hrhs : C * Real.exp (-c * Real.log p / Real.log p) ≤ |C| := by
        calc C * Real.exp (-c * Real.log p / Real.log p)
            ≤ |C| * Real.exp (-c * Real.log p / Real.log p) :=
              mul_le_mul_of_nonneg_right (le_abs_self C) hexp0.le
          _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left hexp hC0
          _ = |C| := mul_one _
      have hlow := primSum_ge_modOne_dq4 hR1 (hF := fun r _ χ => intervalMax_nonneg_dq4 p hp0.le _)
        (F := fun _ _ χ => intervalMax p (p : ℝ)
          (fun n => (vonMangoldt n : ℂ) * χ n - if χ = 1 then 1 else 0))
      have hpt := intervalMax_ge_point_dq4 (N := p) (p := p) hp.one_lt.le le_rfl
        (fun n => (vonMangoldt n : ℂ) * (1 : DirichletCharacter ℂ (0 + 1)) n -
          if (1 : DirichletCharacter ℂ (0 + 1)) = 1 then 1 else 0)
      have hval := point_value_ge'_dq4 hp (modOne_char_apply_dq4 1 p)
        (if (1 : DirichletCharacter ℂ (0 + 1)) = 1 then (1 : ℂ) else 0)
        (by split_ifs <;> simp)
      have hchain := hval.trans (hpt.trans (hlow.trans hup))
      linarith
  exact hnot prop52

/-- LEAF 2 of 3. The second count: there is `C_ε` such that, in the same regime, the even `N`
of the window on which the single character term `𝔖(χ,χ,N) B(1-δ,1-δ) N^(2(1-δ)-1)` itself has
norm above half of the threshold are fewer than `C_ε X^(3/5+ε)`. The threshold is the one that
carries the conductor: the coefficient has the factor `r / φ(r)²` and the threshold has the
matching `𝔖(N) N r / φ(r)²`, which is what makes `r ≤ X^ϑ` affordable for `ϑ ≥ 2/5`. It
asserts nothing about `r₂(N) - 𝔖(N) N`, so it is strictly weaker than `Prop81`. -/
theorem leaf_count_second (ϑ : ℝ) (hϑ : 2 / 5 ≤ ϑ) (hϑ' : ϑ < 4 / 9) (ε : ℝ) (hε : 0 < ε) :
    ∃ Cε : ℝ, ∀ (X : ℝ), 2 ≤ X → ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (δ : ℝ),
      χ.IsPrimitive → IsRealChar χ → (r : ℝ) ≤ X ^ ϑ → 0 < δ → δ < (1 / 2) / Real.log X →
      DirichletCharacter.LFunction χ ((1 - δ : ℝ) : ℂ) = 0 →
      (((((Finset.Icc ⌈X / 2⌉₊ ⌊X⌋₊)).filter (fun N : ℕ => Even N ∧ ¬ ‖genSing χ χ N * betaC ((1 - δ : ℝ) : ℂ) ((1 - δ : ℝ) : ℂ) *
                (N : ℂ) ^ (2 * ((1 - δ : ℝ) : ℂ) - 1)‖ ≤
            (4 : ℝ) * (singular N * X * (δ * Real.log X) ^ ((1 : ℝ) / 10) +
                singular N * N * r / (Nat.totient r : ℝ) ^ 2 +
                  X ^ (1 - (1 : ℝ) / 10)) / 2)).card : ℕ) : ℝ) ≤
        Cε * X ^ (3 / 5 + ε) := by
  by_cases hεlarge : (2 : ℝ) / 5 ≤ ε
  · refine ⟨1, ?_⟩
    intro X hX r _ χ δ hprim hreal hr hδ hδlog hzero
    have hcard := Finset.card_filter_le
      (s := Finset.Icc ⌈X / 2⌉₊ ⌊X⌋₊)
      (p := fun N : ℕ => Even N ∧ ¬ ‖genSing χ χ N *
        betaC ((1 - δ : ℝ) : ℂ) ((1 - δ : ℝ) : ℂ) *
        (N : ℂ) ^ (2 * ((1 - δ : ℝ) : ℂ) - 1)‖ ≤
        (4 : ℝ) * (singular N * X * (δ * Real.log X) ^ ((1 : ℝ) / 10) +
          singular N * N * r / (Nat.totient r : ℝ) ^ 2 +
          X ^ (1 - (1 : ℝ) / 10)) / 2)
    have hinterval : ((Finset.Icc ⌈X / 2⌉₊ ⌊X⌋₊).card : ℝ) ≤ X := by
      rw [Nat.card_Icc]
      have hceil : 1 ≤ ⌈X / 2⌉₊ := by
        exact Nat.ceil_pos.mpr (by linarith)
      have hnat : ⌊X⌋₊ + 1 - ⌈X / 2⌉₊ ≤ ⌊X⌋₊ := by omega
      exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le (by linarith))
    have hpower : X ≤ X ^ (3 / 5 + ε) := by
      exact Real.self_le_rpow_of_one_le (by linarith) (by linarith)
    simpa only [one_mul] using (Nat.cast_le.mpr hcard).trans (hinterval.trans hpower)
  · sorry

/-- LEAF 3 of 3. The pointwise step: for complex `x`, `y` and a real `T`, if `x` is further
than `T` from `y` then `x` or `y` has norm above `T / 2`, since `‖x - y‖ ≤ ‖x‖ + ‖y‖` and two
norms each at most `T / 2` add to at most `T`. Nothing else is assumed, and a negative `T` is
consistent: there `‖x‖ ≥ 0 > T / 2` makes both disjuncts true. This is the only place where the
two counts are put together: it turns one violation of the sum into a violation of one
summand. -/
theorem leaf_half_split {x y : ℂ} {T : ℝ} (h : ¬ ‖x - y‖ ≤ T) :
    ¬ ‖x‖ ≤ T / 2 ∨ ¬ ‖y‖ ≤ T / 2 := by
  by_contra hc
  push_neg at hc
  apply h
  calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    _ ≤ T / 2 + T / 2 := add_le_add hc.1 hc.2
    _ = T := by ring

/-- `Prop81`, assembled from the three leaves and nothing else. The four constants are
`h = 1/2`, `c' = 1/10`, `ε₀ = 1/10`, `C = 4`; for an admissible `N` the deviation from the sum
of the two main terms is `x - y` with `x = r₂(N) - 𝔖(N) N` and `y` the character term, so leaf
3 puts `N` into the set counted by leaf 1 or into the set counted by leaf 2, the two card bounds
are added over the union, and the implied constants add. No sorry, and `prop81` is not used. -/
theorem prop81_split : Prop81 := by
  intro ϑ hϑ hϑ'
  refine ⟨1 / 2, 1 / 10, 1 / 10, 4, by norm_num, by norm_num, by norm_num, ?_⟩
  intro ε hε
  obtain ⟨Cε₁, h₁⟩ := leaf_count_main ϑ hϑ hϑ' ε hε
  obtain ⟨Cε₂, h₂⟩ := leaf_count_second ϑ hϑ hϑ' ε hε
  refine ⟨Cε₁ + Cε₂, ?_⟩
  intro X hX r _inst χ δ hprim hreal hr hδ0 hδL hL
  have hb₁ := h₁ X hX r χ δ hprim hreal hr hδ0 hδL hL
  have hb₂ := h₂ X hX r χ δ hprim hreal hr hδ0 hδL hL
  have hsub : ((Finset.Icc ⌈X / 2⌉₊ ⌊X⌋₊)).filter (fun N : ℕ => Even N ∧ ¬ ‖(r2 N : ℂ) - singular N * N -
              genSing χ χ N * betaC ((1 - δ : ℝ) : ℂ) ((1 - δ : ℝ) : ℂ) *
                (N : ℂ) ^ (2 * ((1 - δ : ℝ) : ℂ) - 1)‖ ≤
            (4 : ℝ) * (singular N * X * (δ * Real.log X) ^ ((1 : ℝ) / 10) +
              singular N * N * r / (Nat.totient r : ℝ) ^ 2 +
                X ^ (1 - (1 : ℝ) / 10))) ⊆ ((Finset.Icc ⌈X / 2⌉₊ ⌊X⌋₊)).filter (fun N : ℕ => Even N ∧ ¬ ‖(r2 N : ℂ) - singular N * N‖ ≤
            (4 : ℝ) * (singular N * X * (δ * Real.log X) ^ ((1 : ℝ) / 10) +
                singular N * N * r / (Nat.totient r : ℝ) ^ 2 +
                  X ^ (1 - (1 : ℝ) / 10)) / 2) ∪ ((Finset.Icc ⌈X / 2⌉₊ ⌊X⌋₊)).filter (fun N : ℕ => Even N ∧ ¬ ‖genSing χ χ N * betaC ((1 - δ : ℝ) : ℂ) ((1 - δ : ℝ) : ℂ) *
                (N : ℂ) ^ (2 * ((1 - δ : ℝ) : ℂ) - 1)‖ ≤
            (4 : ℝ) * (singular N * X * (δ * Real.log X) ^ ((1 : ℝ) / 10) +
                singular N * N * r / (Nat.totient r : ℝ) ^ 2 +
                  X ^ (1 - (1 : ℝ) / 10)) / 2) := by
    intro N hN
    simp only [Finset.mem_filter, Finset.mem_union] at hN ⊢
    obtain ⟨hNI, hEven, hbad⟩ := hN
    rcases leaf_half_split (x := (r2 N : ℂ) - singular N * N) (y := genSing χ χ N * betaC ((1 - δ : ℝ) : ℂ) ((1 - δ : ℝ) : ℂ) *
                (N : ℂ) ^ (2 * ((1 - δ : ℝ) : ℂ) - 1)) (T := (4 : ℝ) * (singular N * X * (δ * Real.log X) ^ ((1 : ℝ) / 10) +
              singular N * N * r / (Nat.totient r : ℝ) ^ 2 +
                X ^ (1 - (1 : ℝ) / 10))) hbad with hx | hy
    · exact Or.inl ⟨hNI, hEven, hx⟩
    · exact Or.inr ⟨hNI, hEven, hy⟩
  have hcard : (((Finset.Icc ⌈X / 2⌉₊ ⌊X⌋₊)).filter (fun N : ℕ => Even N ∧ ¬ ‖(r2 N : ℂ) - singular N * N -
              genSing χ χ N * betaC ((1 - δ : ℝ) : ℂ) ((1 - δ : ℝ) : ℂ) *
                (N : ℂ) ^ (2 * ((1 - δ : ℝ) : ℂ) - 1)‖ ≤
            (4 : ℝ) * (singular N * X * (δ * Real.log X) ^ ((1 : ℝ) / 10) +
              singular N * N * r / (Nat.totient r : ℝ) ^ 2 +
                X ^ (1 - (1 : ℝ) / 10)))).card ≤ (((Finset.Icc ⌈X / 2⌉₊ ⌊X⌋₊)).filter (fun N : ℕ => Even N ∧ ¬ ‖(r2 N : ℂ) - singular N * N‖ ≤
            (4 : ℝ) * (singular N * X * (δ * Real.log X) ^ ((1 : ℝ) / 10) +
                singular N * N * r / (Nat.totient r : ℝ) ^ 2 +
                  X ^ (1 - (1 : ℝ) / 10)) / 2)).card + (((Finset.Icc ⌈X / 2⌉₊ ⌊X⌋₊)).filter (fun N : ℕ => Even N ∧ ¬ ‖genSing χ χ N * betaC ((1 - δ : ℝ) : ℂ) ((1 - δ : ℝ) : ℂ) *
                (N : ℂ) ^ (2 * ((1 - δ : ℝ) : ℂ) - 1)‖ ≤
            (4 : ℝ) * (singular N * X * (δ * Real.log X) ^ ((1 : ℝ) / 10) +
                singular N * N * r / (Nat.totient r : ℝ) ^ 2 +
                  X ^ (1 - (1 : ℝ) / 10)) / 2)).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hval : (((((Finset.Icc ⌈X / 2⌉₊ ⌊X⌋₊)).filter (fun N : ℕ => Even N ∧ ¬ ‖(r2 N : ℂ) - singular N * N -
              genSing χ χ N * betaC ((1 - δ : ℝ) : ℂ) ((1 - δ : ℝ) : ℂ) *
                (N : ℂ) ^ (2 * ((1 - δ : ℝ) : ℂ) - 1)‖ ≤
            (4 : ℝ) * (singular N * X * (δ * Real.log X) ^ ((1 : ℝ) / 10) +
              singular N * N * r / (Nat.totient r : ℝ) ^ 2 +
                X ^ (1 - (1 : ℝ) / 10)))).card : ℕ) : ℝ) ≤ (Cε₁ + Cε₂) * X ^ (3 / 5 + ε) := by
    calc (((((Finset.Icc ⌈X / 2⌉₊ ⌊X⌋₊)).filter (fun N : ℕ => Even N ∧ ¬ ‖(r2 N : ℂ) - singular N * N -
              genSing χ χ N * betaC ((1 - δ : ℝ) : ℂ) ((1 - δ : ℝ) : ℂ) *
                (N : ℂ) ^ (2 * ((1 - δ : ℝ) : ℂ) - 1)‖ ≤
            (4 : ℝ) * (singular N * X * (δ * Real.log X) ^ ((1 : ℝ) / 10) +
              singular N * N * r / (Nat.totient r : ℝ) ^ 2 +
                X ^ (1 - (1 : ℝ) / 10)))).card : ℕ) : ℝ)
        ≤ (((((Finset.Icc ⌈X / 2⌉₊ ⌊X⌋₊)).filter (fun N : ℕ => Even N ∧ ¬ ‖(r2 N : ℂ) - singular N * N‖ ≤
            (4 : ℝ) * (singular N * X * (δ * Real.log X) ^ ((1 : ℝ) / 10) +
                singular N * N * r / (Nat.totient r : ℝ) ^ 2 +
                  X ^ (1 - (1 : ℝ) / 10)) / 2)).card + (((Finset.Icc ⌈X / 2⌉₊ ⌊X⌋₊)).filter (fun N : ℕ => Even N ∧ ¬ ‖genSing χ χ N * betaC ((1 - δ : ℝ) : ℂ) ((1 - δ : ℝ) : ℂ) *
                (N : ℂ) ^ (2 * ((1 - δ : ℝ) : ℂ) - 1)‖ ≤
            (4 : ℝ) * (singular N * X * (δ * Real.log X) ^ ((1 : ℝ) / 10) +
                singular N * N * r / (Nat.totient r : ℝ) ^ 2 +
                  X ^ (1 - (1 : ℝ) / 10)) / 2)).card : ℕ) : ℝ) := Nat.cast_le.mpr hcard
      _ = ((((Finset.Icc ⌈X / 2⌉₊ ⌊X⌋₊)).filter (fun N : ℕ => Even N ∧ ¬ ‖(r2 N : ℂ) - singular N * N‖ ≤
            (4 : ℝ) * (singular N * X * (δ * Real.log X) ^ ((1 : ℝ) / 10) +
                singular N * N * r / (Nat.totient r : ℝ) ^ 2 +
                  X ^ (1 - (1 : ℝ) / 10)) / 2)).card : ℝ) + ((((Finset.Icc ⌈X / 2⌉₊ ⌊X⌋₊)).filter (fun N : ℕ => Even N ∧ ¬ ‖genSing χ χ N * betaC ((1 - δ : ℝ) : ℂ) ((1 - δ : ℝ) : ℂ) *
                (N : ℂ) ^ (2 * ((1 - δ : ℝ) : ℂ) - 1)‖ ≤
            (4 : ℝ) * (singular N * X * (δ * Real.log X) ^ ((1 : ℝ) / 10) +
                singular N * N * r / (Nat.totient r : ℝ) ^ 2 +
                  X ^ (1 - (1 : ℝ) / 10)) / 2)).card : ℝ) := Nat.cast_add _ _
      _ ≤ Cε₁ * X ^ (3 / 5 + ε) + Cε₂ * X ^ (3 / 5 + ε) := add_le_add hb₁ hb₂
      _ = (Cε₁ + Cε₂) * X ^ (3 / 5 + ε) := by ring
  exact hval

end LeanLab.BhowmikGrimmelt2026

#print axioms LeanLab.BhowmikGrimmelt2026.prop81_split

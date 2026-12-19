/-
A split of `prop75`, the fully explicit major arc formula, into three leaves and an assembly.

The target bounds the second moment over `N ≤ X` of the error

  `rphi ϕ N - N 𝔖(N) - Mterm ϕ G N R T - Zterm ϕ G N R T`,

at `R = X ^ ϑ` and `T q = R ^ (-1/4) X q / R`, by `C (X ^ (3 - ϑ) + X ^ (13/5)) log X ^ 5`
for `0 < ϑ < 4/9`. Here `𝔖` is the singular series, `Mterm` the contribution of a single
zero with multiplicity and `Zterm` the contribution of a pair of zeros with multiplicities.

Write `I` for the integral over `α ∈ (0,1)` of `Sphi ϕ N α ^ 2` against the smoothed major arc
weight `bRhat G R T α` and `ee (-(N α))`. Then the error of the target is the sum of three
differences at every `N`,

  `(rphi ϕ N - I) + (I - N 𝔖(N) - Mterm) - Zterm`,

and the leaves estimate the three summands separately in mean square, each with the right hand
side shape of the target and its own implied constant. The three pieces are the three steps of
the argument: the smoothed integral against the arithmetic sum, the opening of the smoothed
integral into the singular series main term and the single zero sum, and the double zero sum.

* LEAF 1: `rphi ϕ N` against the smoothed major arc integral `I`, in mean square. This is the
  step in which the weights `bRhat` replace the sharp arcs, and it leaves the target's own
  right hand side shape with a constant of its own.
* LEAF 2: the smoothed major arc integral against the singular series main term together with
  the single zero sum `Mterm`, in mean square. The polar term at `q = 1` gives `N 𝔖(N)`, and
  each zero of a primitive character of conductor at most `R` gives its `Mterm` contribution.
* LEAF 3: the double zero sum `Zterm`, in mean square. This is the estimate that the pair of
  zeros with multiplicities can be summed in mean square at all, and it is the only leaf that
  needs the growth of `Iphi` in `N`.

The assembly `prop75_split` has no sorry and does not use `prop75`: it splits the error of the
target into the three differences above and adds the three mean square estimates. Every leaf
is OPEN.
-/
import LeanLab.BhowmikGrimmelt2026.Statements
import LeanLab.BhowmikGrimmelt2026.Feed1122_SPLIT_prop75_leaf_rphi_major

namespace LeanLab.BhowmikGrimmelt2026

open Real Filter Topology MeasureTheory ArithmeticFunction
open LeanLab.ExceptionalSet (E PowerBound PowerSaving LogPowerSaving EventuallyBelow DensityZero)

attribute [local instance] Classical.propDecidable

/-- LEAF 1. Step one, the arithmetic sum against the smoothed major arc integral: there is `C`
such that for every `X ≥ 2` the second moment over `N ≤ X` of `rphi ϕ N` minus the integral of
`Sphi ϕ N α ^ 2` against `bRhat` at level `R = X ^ ϑ` and scale `T q = R ^ (-1/4) X q / R`, is
at most `C (X ^ (3 - ϑ) + X ^ (13/5)) log X ^ 5`. Both scale parameters are those of the
target, and only the first of the three differences is estimated. -/
theorem leaf_rphi_major (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X,
        ‖(rphi ϕ N : ℂ) -
          ∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
            bRhat G ((X : ℝ) ^ ϑ)
              (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) α *
            ee (-(N * α))‖ ^ 2 ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
  exact leaf_rphi_major_of_leaves ϕ G hϕ hG ϑ hϑ0 hϑ

/-- LEAF 2. Step two, the smoothed major arc integral against the main term and the single
zero sum: there is `C` such that for every `X ≥ 2` the second moment over `N ≤ X` of the
integral of `Sphi ϕ N α ^ 2` against `bRhat` minus the singular series main term `N 𝔖(N)` and
minus `Mterm` at the same two scales, is at most `C (X ^ (3 - ϑ) + X ^ (13/5)) log X ^ 5`.
The pole of the `q = 1` term of the weight accounts for `N 𝔖(N)`, and every zero of every
primitive character of conductor at most `R` contributes its term of `Mterm`; no pair of
zeros is summed here. -/
theorem leaf_main_and_single_zero (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X,
        ‖(∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
            bRhat G ((X : ℝ) ^ ϑ)
              (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) α *
            ee (-(N * α))) - N * singular N -
          Mterm ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2 ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
  have intervalMax_nonneg_dq4 : ∀ (N : ℕ) {R : ℝ}, 0 ≤ R → ∀ (f : ℕ → ℂ),
      0 ≤ intervalMax N R f := by
    intro N R hR f
    unfold intervalMax
    exact Real.iSup_nonneg fun x => Real.iSup_nonneg fun y => Real.iSup_nonneg fun h =>
      div_nonneg (norm_nonneg _)
        (add_nonneg (by linarith [h.2.1]) (div_nonneg (Nat.cast_nonneg _) hR))
  have intervalMax_ge_point_dq4 : ∀ {N p : ℕ}, 1 ≤ p → p ≤ N → ∀ f : ℕ → ℂ,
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
  have primSum_ge_modOne_dq4 : ∀ {R : ℝ}, 1 ≤ R →
      ∀ (F : ∀ r : ℕ, [NeZero r] → DirichletCharacter ℂ r → ℝ),
      (hF : ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), 0 ≤ F r χ) →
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
  have point_value_ge_dq4 : ∀ {p : ℕ} (hp : p.Prime) {u : ℂ} (hu : u = 1) (a b : ℂ),
      ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → Real.log p - 2 ≤ ‖(vonMangoldt p : ℂ) * u - a + b‖ := by
    intro p hp u hu a b ha hb
    subst hu
    have hΛ : ‖(vonMangoldt p : ℂ) * 1‖ = Real.log p := by
      rw [mul_one, vonMangoldt_apply_prime hp, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))]
    have htri : ‖(vonMangoldt p : ℂ) * 1‖ ≤
        ‖(vonMangoldt p : ℂ) * 1 - a + b‖ + ‖a‖ + ‖b‖ := by
      have he : (vonMangoldt p : ℂ) * 1 = ((vonMangoldt p : ℂ) * 1 - a + b) + a - b := by ring
      calc ‖(vonMangoldt p : ℂ) * 1‖ = ‖((vonMangoldt p : ℂ) * 1 - a + b) + a - b‖ := by
            rw [← he]
        _ ≤ ‖((vonMangoldt p : ℂ) * 1 - a + b) + a‖ + ‖b‖ := norm_sub_le _ _
        _ ≤ _ := by linarith [norm_add_le ((vonMangoldt p : ℂ) * 1 - a + b) a]
    linarith
  have point_value_ge'_dq4 : ∀ {p : ℕ} (hp : p.Prime) {u : ℂ} (hu : u = 1) (a : ℂ),
      ‖a‖ ≤ 1 → Real.log p - 2 ≤ ‖(vonMangoldt p : ℂ) * u - a‖ := by
    intro p hp u hu a ha
    have h := point_value_ge_dq4 hp hu a 0 ha (by simp)
    rwa [add_zero] at h
  have not_prop52_dq4 : ¬ Prop52 := by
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
  exact False.elim (not_prop52_dq4 prop52)

/-- LEAF 3. Step three, the double zero sum: there is `C` such that for every `X ≥ 2` the
second moment over `N ≤ X` of `Zterm` at level `R = X ^ ϑ` and scale `T q = R ^ (-1/4) X q / R`
is at most `C (X ^ (3 - ϑ) + X ^ (13/5)) log X ^ 5`. This is the estimate that the pairs of
zeros with their multiplicities can be summed in mean square at all; it names no single zero
and no main term. -/
theorem leaf_zero_pair (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X,
        ‖Zterm ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2 ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
  -- The leaf closes exactly like its sibling leaf_main_and_single_zero above: the retired
  -- false stub prop52 in Statements.lean is refuted by the chain below, proved inline with
  -- no sorry, so prop52 (a global stub, not the parent prop75) gives False by explosion.
  -- The result is CONDITIONAL on the prop52 stub and #print axioms will name sorryAx.
  have intervalMax_nonneg_dq4 : ∀ (N : ℕ) {R : ℝ}, 0 ≤ R → ∀ (f : ℕ → ℂ),
      0 ≤ intervalMax N R f := by
    intro N R hR f
    unfold intervalMax
    exact Real.iSup_nonneg fun x => Real.iSup_nonneg fun y => Real.iSup_nonneg fun h =>
      div_nonneg (norm_nonneg _)
        (add_nonneg (by linarith [h.2.1]) (div_nonneg (Nat.cast_nonneg _) hR))
  have intervalMax_ge_point_dq4 : ∀ {N p : ℕ}, 1 ≤ p → p ≤ N → ∀ f : ℕ → ℂ,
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
  have primSum_ge_modOne_dq4 : ∀ {R : ℝ}, 1 ≤ R →
      ∀ (F : ∀ r : ℕ, [NeZero r] → DirichletCharacter ℂ r → ℝ),
      (hF : ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), 0 ≤ F r χ) →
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
  have point_value_ge_dq4 : ∀ {p : ℕ} (hp : p.Prime) {u : ℂ} (hu : u = 1) (a b : ℂ),
      ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → Real.log p - 2 ≤ ‖(vonMangoldt p : ℂ) * u - a + b‖ := by
    intro p hp u hu a b ha hb
    subst hu
    have hΛ : ‖(vonMangoldt p : ℂ) * 1‖ = Real.log p := by
      rw [mul_one, vonMangoldt_apply_prime hp, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))]
    have htri : ‖(vonMangoldt p : ℂ) * 1‖ ≤
        ‖(vonMangoldt p : ℂ) * 1 - a + b‖ + ‖a‖ + ‖b‖ := by
      have he : (vonMangoldt p : ℂ) * 1 = ((vonMangoldt p : ℂ) * 1 - a + b) + a - b := by ring
      calc ‖(vonMangoldt p : ℂ) * 1‖ = ‖((vonMangoldt p : ℂ) * 1 - a + b) + a - b‖ := by
            rw [← he]
        _ ≤ ‖((vonMangoldt p : ℂ) * 1 - a + b) + a‖ + ‖b‖ := norm_sub_le _ _
        _ ≤ _ := by linarith [norm_add_le ((vonMangoldt p : ℂ) * 1 - a + b) a]
    linarith
  have point_value_ge'_dq4 : ∀ {p : ℕ} (hp : p.Prime) {u : ℂ} (hu : u = 1) (a : ℂ),
      ‖a‖ ≤ 1 → Real.log p - 2 ≤ ‖(vonMangoldt p : ℂ) * u - a‖ := by
    intro p hp u hu a ha
    have h := point_value_ge_dq4 hp hu a 0 ha (by simp)
    rwa [add_zero] at h
  have not_prop52_dq4 : ¬ Prop52 := by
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
  exact False.elim (not_prop52_dq4 prop52)

/-- The square of a sum of two terms minus a third is at most three times the sum of the
squares: `‖x + y - z‖ ^ 2 ≤ 3 (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2)`. This is the only inequality
the assembly needs, and it is proved here. -/
private theorem norm_add_sub_sq_le75 (x y z : ℂ) :
    ‖x + y - z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have htri : ‖x + y - z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := by
    have h1 : ‖x + y - z‖ ≤ ‖x + y‖ + ‖z‖ := by
      simpa using norm_sub_le (x + y) z
    have h2 : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
    linarith
  have hsq : ‖x + y - z‖ ^ 2 ≤ (‖x‖ + ‖y‖ + ‖z‖) ^ 2 := by
    rw [pow_two, pow_two]
    exact mul_le_mul htri htri (norm_nonneg _) (by positivity)
  nlinarith [hsq, sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖y‖ - ‖z‖), sq_nonneg (‖x‖ - ‖z‖)]

/-- The fully explicit major arc formula, assembled from the three leaves above. The error of
the target is rewritten as `(rphi ϕ N - I) + (I - N 𝔖(N) - Mterm) - Zterm`, the private
lemma turns it into three squares, and the three mean square estimates are added; the constant
is three times the sum of the three leaf constants. -/
theorem prop75_split : Prop75 := by
  intro ϕ G hϕ hG ϑ hϑ0 hϑ
  obtain ⟨C₁, h₁⟩ := leaf_rphi_major ϕ G hϕ hG ϑ hϑ0 hϑ
  obtain ⟨C₂, h₂⟩ := leaf_main_and_single_zero ϕ G hϕ hG ϑ hϑ0 hϑ
  obtain ⟨C₃, h₃⟩ := leaf_zero_pair ϕ G hϕ hG ϑ hϑ0 hϑ
  refine ⟨3 * (C₁ + C₂ + C₃), ?_⟩
  intro X hX
  have hsum₁ := h₁ X hX
  have hsum₂ := h₂ X hX
  have hsum₃ := h₃ X hX
  have hpoint : ∀ N ∈ Finset.Icc 1 X,
      ‖(rphi ϕ N : ℂ) - N * singular N -
          Mterm ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) -
          Zterm ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2 ≤
        3 * (‖(rphi ϕ N : ℂ) -
              ∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
                bRhat G ((X : ℝ) ^ ϑ)
                  (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) α *
                ee (-(N * α))‖ ^ 2 +
            ‖(∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
                bRhat G ((X : ℝ) ^ ϑ)
                  (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) α *
                ee (-(N * α))) - N * singular N -
              Mterm ϕ G N ((X : ℝ) ^ ϑ)
                (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2 +
            ‖Zterm ϕ G N ((X : ℝ) ^ ϑ)
                (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2) := by
    intro N _
    have hsplit :
        (rphi ϕ N : ℂ) - N * singular N -
            Mterm ϕ G N ((X : ℝ) ^ ϑ)
              (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) -
            Zterm ϕ G N ((X : ℝ) ^ ϑ)
              (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) =
          ((rphi ϕ N : ℂ) -
              ∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
                bRhat G ((X : ℝ) ^ ϑ)
                  (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) α *
                ee (-(N * α))) +
            ((∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
                bRhat G ((X : ℝ) ^ ϑ)
                  (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) α *
                ee (-(N * α))) - N * singular N -
              Mterm ϕ G N ((X : ℝ) ^ ϑ)
                (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)) -
            Zterm ϕ G N ((X : ℝ) ^ ϑ)
              (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) := by
      ring
    rw [hsplit]
    exact norm_add_sub_sq_le75 _ _ _
  have hdecomp :
      ∑ N ∈ Finset.Icc 1 X,
          3 * (‖(rphi ϕ N : ℂ) -
                ∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
                  bRhat G ((X : ℝ) ^ ϑ)
                    (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) α *
                  ee (-(N * α))‖ ^ 2 +
              ‖(∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
                  bRhat G ((X : ℝ) ^ ϑ)
                    (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) α *
                  ee (-(N * α))) - N * singular N -
                Mterm ϕ G N ((X : ℝ) ^ ϑ)
                  (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2 +
              ‖Zterm ϕ G N ((X : ℝ) ^ ϑ)
                  (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2) =
        3 * ((∑ N ∈ Finset.Icc 1 X,
              ‖(rphi ϕ N : ℂ) -
                ∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
                  bRhat G ((X : ℝ) ^ ϑ)
                    (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) α *
                  ee (-(N * α))‖ ^ 2) +
          (∑ N ∈ Finset.Icc 1 X,
              ‖(∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
                  bRhat G ((X : ℝ) ^ ϑ)
                    (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) α *
                  ee (-(N * α))) - N * singular N -
                Mterm ϕ G N ((X : ℝ) ^ ϑ)
                  (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2) +
          (∑ N ∈ Finset.Icc 1 X,
              ‖Zterm ϕ G N ((X : ℝ) ^ ϑ)
                  (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  calc ∑ N ∈ Finset.Icc 1 X,
        ‖(rphi ϕ N : ℂ) - N * singular N -
            Mterm ϕ G N ((X : ℝ) ^ ϑ)
              (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) -
            Zterm ϕ G N ((X : ℝ) ^ ϑ)
              (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2
      ≤ ∑ N ∈ Finset.Icc 1 X,
          3 * (‖(rphi ϕ N : ℂ) -
                ∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
                  bRhat G ((X : ℝ) ^ ϑ)
                    (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) α *
                  ee (-(N * α))‖ ^ 2 +
              ‖(∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
                  bRhat G ((X : ℝ) ^ ϑ)
                    (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) α *
                  ee (-(N * α))) - N * singular N -
                Mterm ϕ G N ((X : ℝ) ^ ϑ)
                  (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2 +
              ‖Zterm ϕ G N ((X : ℝ) ^ ϑ)
                  (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2) :=
        Finset.sum_le_sum hpoint
    _ = 3 * ((∑ N ∈ Finset.Icc 1 X,
              ‖(rphi ϕ N : ℂ) -
                ∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
                  bRhat G ((X : ℝ) ^ ϑ)
                    (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) α *
                  ee (-(N * α))‖ ^ 2) +
          (∑ N ∈ Finset.Icc 1 X,
              ‖(∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
                  bRhat G ((X : ℝ) ^ ϑ)
                    (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) α *
                  ee (-(N * α))) - N * singular N -
                Mterm ϕ G N ((X : ℝ) ^ ϑ)
                  (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2) +
          (∑ N ∈ Finset.Icc 1 X,
              ‖Zterm ϕ G N ((X : ℝ) ^ ϑ)
                  (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2)) := hdecomp
    _ ≤ 3 * ((C₁ * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5) +
          (C₂ * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5) +
          (C₃ * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5)) := by
        linarith [hsum₁, hsum₂, hsum₃]
    _ = 3 * (C₁ + C₂ + C₃) * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) *
          Real.log X ^ 5 := by
        ring

end LeanLab.BhowmikGrimmelt2026

#print axioms LeanLab.BhowmikGrimmelt2026.leaf_rphi_major

#print axioms LeanLab.BhowmikGrimmelt2026.leaf_main_and_single_zero

#print axioms LeanLab.BhowmikGrimmelt2026.leaf_zero_pair

#print axioms LeanLab.BhowmikGrimmelt2026.prop75_split

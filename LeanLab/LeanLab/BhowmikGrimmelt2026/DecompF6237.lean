/-
Split of `leaf_zero_tail74` from `LeanLab.BhowmikGrimmelt2026.SPLIT_lemma74` into leaves.

The target bounds the norm of the difference between the sum over all zeros of the
Dirichlet L-function and the sum over the zeros in the window `-B < re rho` and
`|im rho| <= T`, by `C * S ^ (-B)`.

The split follows the shape of the difference.  One leaf gives summability of the
full zero sum, so the difference is a genuine tsum difference.  One leaf rewrites the
difference as the tsum over the complementary zeros.  One leaf splits that
complementary tsum into the high zeros (`|im rho| > T`) and the left zeros
(`re rho <= -B`, `|im rho| <= T`).  Two leaves bound the two complementary tsums by
constants times `S ^ (-B)`.  The assembly `leaf_zero_tail74_F6237` has no sorry: it
chains the identity, the split, the triangle inequality and the two bounds.

AI wrote the Lean code. Binary Goldbach is OPEN. The leaves are open.
-/
import LeanLab.BhowmikGrimmelt2026.SPLIT_lemma74
import LeanLab.BhowmikGrimmelt2026.RouteWindow508

namespace LeanLab.BhowmikGrimmelt2026

open Real Filter Topology MeasureTheory ArithmeticFunction

attribute [local instance] Classical.propDecidable

open scoped ComplexConjugate

/-- Uniform Mellin decay on the critical strip: for a smooth compact kernel supported in
`Ioi S` with `S >= 1`, the Mellin transform decays like `(1 + |t|) ^ (-3)` uniformly on the
strip `0 <= Re <= 1`. -/
private theorem mellinR_strip_decay_F6237 (M : ℕ → ℝ) (S : ℝ) (Ψ : ℝ → ℝ)
    (hS : 1 ≤ S) (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ) (hcs : HasCompactSupport Ψ)
    (hsupp : tsupport Ψ ⊆ Set.Ioi S) (hb : ∀ k x, |iteratedDeriv k Ψ x| ≤ M k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ t : ℝ), 0 ≤ σ → σ ≤ 1 →
      ‖mellinR Ψ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + |t|) ^ 3 := by
  have hS0 : 0 < S := by linarith
  obtain ⟨u, hu⟩ := hcs.isCompact.bddAbove
  let R : ℝ := max (S + 1) (u + 1)
  have hSR : S ≤ R := le_trans (by linarith) (le_max_left _ _)
  have huR : u < R := by
    have h : u + 1 ≤ R := le_max_right _ _
    linarith
  have hd : ∀ j, tsupport (iteratedDeriv j Ψ) ⊆ tsupport Ψ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih
  have hi : ∀ j, tsupport (iteratedDeriv j Ψ) ⊆ Set.Ioc S R := by
    intro j x hx
    have h1 : x ∈ tsupport Ψ := hd j hx
    exact ⟨hsupp h1, by have := hu h1; linarith⟩
  have hM0 : 0 ≤ M 0 := le_trans (abs_nonneg _) (hb 0 0)
  have hM3 : 0 ≤ M 3 := le_trans (abs_nonneg _) (hb 3 0)
  have hRS : (0 : ℝ) ≤ R - S := by linarith
  refine ⟨2 ^ 3 * (M 0 * (R - S) + M 3 * R ^ 3 * (R - S)), by positivity, ?_⟩
  intro σ t hσ0 hσ1
  set z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hzdef
  have hvan0 : ∀ x : ℝ, x ∉ Set.Ioc S R → Ψ x = 0 := by
    intro x hx
    by_contra hn
    have h1 : x ∈ tsupport Ψ := subset_tsupport Ψ hn
    exact hx ⟨hsupp h1, by have := hu h1; linarith⟩
  have hvan3 : ∀ x : ℝ, x ∉ Set.Ioc S R → iteratedDeriv 3 Ψ x = 0 := by
    intro x hx
    by_contra hn
    have h1 : x ∈ tsupport (iteratedDeriv 3 Ψ) := subset_tsupport _ hn
    obtain ⟨h2, h3⟩ := hi 3 h1
    exact hx ⟨h2, by have := hu (hd 3 h1); linarith⟩
  have hK0 : ‖mellinR Ψ z‖ ≤ M 0 * (R - S) := by
    calc ‖mellinR Ψ z‖
        = ‖∫ x in S..R, (Ψ x : ℂ) * (x : ℂ) ^ (z - 1)‖ := by
          rw [mellinR_finite_interval469 Ψ S R hS0 hSR (by simpa using hi 0) z]
      _ ≤ M 0 * |R - S| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro x _
          by_cases hx : x ∈ Set.Ioc S R
          · obtain ⟨hxS, -⟩ := hx
            have hx0 : (0 : ℝ) < x := lt_trans hS0 hxS
            have hx1 : (1 : ℝ) ≤ x := le_trans hS hxS.le
            rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_cpow_eq_rpow_re_of_pos hx0]
            have hre : (z - 1).re = σ - 1 := by simp [hzdef]
            rw [hre]
            have h1 : x ^ (σ - 1) ≤ 1 := by
              have h := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : σ - 1 ≤ 0)
              simpa using h
            calc |Ψ x| * x ^ (σ - 1) ≤ M 0 * 1 :=
                  mul_le_mul (hb 0 x) h1 (by positivity) hM0
              _ = M 0 := by ring
          · rw [hvan0 x hx, Complex.ofReal_zero, zero_mul, norm_zero]
            exact hM0
      _ = M 0 * (R - S) := by rw [abs_of_nonneg hRS]
  have hK3 : ‖mellinR (iteratedDeriv 3 Ψ) (z + ((3 : ℕ) : ℂ))‖ ≤ M 3 * R ^ 3 * (R - S) := by
    calc ‖mellinR (iteratedDeriv 3 Ψ) (z + ((3 : ℕ) : ℂ))‖
        = ‖∫ x in S..R, ((iteratedDeriv 3 Ψ x : ℝ) : ℂ) * (x : ℂ) ^ (z + ((3 : ℕ) : ℂ) - 1)‖ := by
          rw [mellinR_finite_interval469 (iteratedDeriv 3 Ψ) S R hS0 hSR (by simpa using hi 3)]
      _ ≤ M 3 * R ^ 3 * |R - S| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro x _
          by_cases hx : x ∈ Set.Ioc S R
          · obtain ⟨hxS, hxR⟩ := hx
            have hx0 : (0 : ℝ) < x := lt_trans hS0 hxS
            have hx1 : (1 : ℝ) ≤ x := le_trans hS hxS.le
            rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_cpow_eq_rpow_re_of_pos hx0]
            have hre : (z + ((3 : ℕ) : ℂ) - 1).re = σ + 2 := by
              simp [hzdef]
              ring
            rw [hre]
            have hpow : x ^ (σ + 2) ≤ R ^ 3 := by
              calc x ^ (σ + 2) ≤ x ^ (3 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
                _ ≤ R ^ (3 : ℝ) := Real.rpow_le_rpow (le_of_lt hx0) hxR (by norm_num)
                _ = R ^ 3 := Real.rpow_natCast R 3
            calc |iteratedDeriv 3 Ψ x| * x ^ (σ + 2) ≤ M 3 * R ^ 3 :=
                  mul_le_mul (hb 3 x) hpow (by positivity) hM3
              _ = M 3 * R ^ 3 := rfl
          · rw [hvan3 x hx, Complex.ofReal_zero, zero_mul, norm_zero]
            positivity
      _ = M 3 * R ^ 3 * (R - S) := by rw [abs_of_nonneg hRS]
  have hparts := mellinR_iterated_parts469 Ψ S hS0 hsm hcs hsupp z 3
  have heq : ‖∏ j ∈ Finset.range 3, (z + (j : ℂ))‖ * ‖mellinR Ψ z‖ =
      ‖mellinR (iteratedDeriv 3 Ψ) (z + ((3 : ℕ) : ℂ))‖ := by
    rw [← norm_mul, hparts, norm_mul, norm_pow]
    simp
  have hprod : |t| ^ 3 ≤ ‖∏ j ∈ Finset.range 3, (z + (j : ℂ))‖ := by
    have hh : (∏ j ∈ Finset.range 3, |t|) ≤ ∏ j ∈ Finset.range 3, ‖z + (j : ℂ)‖ := by
      apply Finset.prod_le_prod₀
      · intro j _
        exact abs_nonneg _
      · intro j _
        simpa [hzdef] using Complex.abs_im_le_norm (z + (j : ℂ))
    simpa using hh
  have hden : (0 : ℝ) < (1 + |t|) ^ 3 := by positivity
  rw [le_div_iff₀ hden]
  rcases le_or_gt |t| 1 with ht | ht
  · have hp : (1 + |t|) ^ 3 ≤ (2 : ℝ) ^ 3 := by
      apply pow_le_pow_left₀ (by positivity) (by linarith)
    calc ‖mellinR Ψ z‖ * (1 + |t|) ^ 3 ≤ (M 0 * (R - S)) * 2 ^ 3 :=
          mul_le_mul hK0 hp (by positivity) (by positivity)
      _ ≤ 2 ^ 3 * (M 0 * (R - S) + M 3 * R ^ 3 * (R - S)) := by
          have h2 : (0 : ℝ) ≤ M 3 * R ^ 3 * (R - S) := by
            have : (0 : ℝ) ≤ R ^ 3 := by positivity
            positivity
          nlinarith [h2, hM0, hRS]
  · have ht1 : (1 : ℝ) ≤ |t| := le_of_lt ht
    have hb1 : |t| ^ 3 * ‖mellinR Ψ z‖ ≤ M 3 * R ^ 3 * (R - S) := by
      calc |t| ^ 3 * ‖mellinR Ψ z‖
          ≤ ‖∏ j ∈ Finset.range 3, (z + (j : ℂ))‖ * ‖mellinR Ψ z‖ :=
            mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
        _ = ‖mellinR (iteratedDeriv 3 Ψ) (z + ((3 : ℕ) : ℂ))‖ := heq
        _ ≤ M 3 * R ^ 3 * (R - S) := hK3
    have hp : (1 + |t|) ^ 3 ≤ (2 : ℝ) ^ 3 * |t| ^ 3 := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity) (by linarith)
    calc ‖mellinR Ψ z‖ * (1 + |t|) ^ 3
        ≤ ‖mellinR Ψ z‖ * ((2 : ℝ) ^ 3 * |t| ^ 3) :=
          mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ = (2 : ℝ) ^ 3 * (|t| ^ 3 * ‖mellinR Ψ z‖) := by ring
      _ ≤ (2 : ℝ) ^ 3 * (M 3 * R ^ 3 * (R - S)) := by
          apply mul_le_mul_of_nonneg_left hb1 (by positivity)
      _ ≤ 2 ^ 3 * (M 0 * (R - S) + M 3 * R ^ 3 * (R - S)) := by
          have h2 : (0 : ℝ) ≤ M 0 * (R - S) := by positivity
          have h3 : (0 : ℝ) ≤ M 3 * R ^ 3 * (R - S) := by positivity
          nlinarith [h2, h3]


/-- The harmonic-square majorant over the natural numbers. -/
private theorem sum_range_inv_sq_le_F6237 (N : ℕ) :
    ∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 := by
  have key : ∀ M : ℕ, ∑ j ∈ Finset.range M, 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 - 2 / ((M : ℝ) + 1) := by
    intro M
    induction M with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ]
        have ha : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hstep : 1 / ((n : ℝ) + 1) ^ 2 ≤ 2 / ((n : ℝ) + 1) - 2 / ((n : ℝ) + 1 + 1) := by
          have e : 2 / ((n : ℝ) + 1) - 2 / ((n : ℝ) + 1 + 1) =
              2 / (((n : ℝ) + 1) * ((n : ℝ) + 1 + 1)) := by
            field_simp
            ring
          rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [ha]
        push_cast
        linarith
  refine (key N).trans ?_
  have h : (0 : ℝ) ≤ 2 / ((N : ℝ) + 1) := by positivity
  linarith

/-- Arithmetic core: `1/(1+a)^3 <= 8/(1+n)^3` when `n <= a+1`. -/
private theorem inv_cube_le_F6237 (a : ℝ) (n : ℕ) (ha : 0 ≤ a) (hn : (n : ℝ) ≤ a + 1) :
    1 / (1 + a) ^ 3 ≤ 8 / (1 + (n : ℝ)) ^ 3 := by
  have hA : (0 : ℝ) < 1 + a := by linarith
  have hb : (0 : ℝ) < 1 + (n : ℝ) := by positivity
  have h2 : 1 + (n : ℝ) ≤ 2 * (1 + a) := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : (1 + (n : ℝ)) ^ 3 ≤ (2 * (1 + a)) ^ 3 := pow_le_pow_left₀ (by linarith) h2 3
  have h4 : (2 * (1 + a)) ^ 3 = 8 * (1 + a) ^ 3 := by ring
  linarith [h3, h4]

/-- The zeros in the critical strip, summed with their multiplicities against a kernel with
uniform `(1+|t|)^(-3)` Mellin decay on the strip, obey a bound proportional to the window
count. -/
private theorem strip_finset_bound_F6237 {A : ℝ} (hA : 0 ≤ A) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q}
    (hcount : ∀ (t : ℝ) (Z : Finset ℂ),
      (∀ ρ ∈ Z, DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - t| ≤ 1) →
      ∑ ρ ∈ Z, (mult χ ρ : ℝ) ≤ A * Real.log ((q : ℝ) * (|t| + 2)))
    {C : ℝ} (hC : 0 ≤ C) {Ψ : ℝ → ℝ}
    (hdec : ∀ (σ t : ℝ), 0 ≤ σ → σ ≤ 1 →
      ‖mellinR Ψ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + |t|) ^ 3)
    (u : Finset {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}) :
    ∑ ρ ∈ u, (mult χ (ρ : ℂ) : ℝ) * ‖mellinR Ψ (ρ : ℂ)‖ ≤ 96 * A * C * (q : ℝ) := by
  classical
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  set V : Finset ℂ :=
    u.image (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} =>
      (ρ : ℂ)) with hV
  have hVmem : ∀ z ∈ V, DirichletCharacter.LFunction χ z = 0 ∧ 0 < z.re ∧ z.re < 1 := by
    intro z hz
    obtain ⟨ρ, -, hρz⟩ := Finset.mem_image.mp hz
    rw [← hρz]
    exact ⟨ρ.2.1, ρ.2.2.1, ρ.2.2.2⟩
  have hstep0 : ∑ ρ ∈ u, (mult χ (ρ : ℂ) : ℝ) * ‖mellinR Ψ (ρ : ℂ)‖ =
      ∑ z ∈ V, (mult χ z : ℝ) * ‖mellinR Ψ z‖ := by
    rw [hV, Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
  rw [hstep0]
  set g : ℂ → ℕ := fun z => ⌊|z.im|⌋₊ with hg
  have hterm : ∀ z ∈ V, ‖mellinR Ψ z‖ ≤ 8 * C / (1 + (g z : ℝ)) ^ 3 := by
    intro z hz
    obtain ⟨h0, h1, h2⟩ := hVmem z hz
    have hdec' : ‖mellinR Ψ z‖ ≤ C / (1 + |z.im|) ^ 3 := by
      have h := hdec z.re z.im (le_of_lt h1) (le_of_lt h2)
      rwa [Complex.re_add_im] at h
    have hgl : ((g z : ℕ) : ℝ) ≤ |z.im| + 1 := by
      have h := Nat.floor_le (show (0 : ℝ) ≤ |z.im| by positivity)
      linarith
    have h3 := inv_cube_le_F6237 |z.im| (g z) (abs_nonneg _) hgl
    have h4 : C / (1 + |z.im|) ^ 3 ≤ 8 * C / (1 + (g z : ℝ)) ^ 3 := by
      have e1 : C / (1 + |z.im|) ^ 3 = C * (1 / (1 + |z.im|) ^ 3) := by ring
      have e2 : 8 * C / (1 + (g z : ℝ)) ^ 3 = C * (8 / (1 + (g z : ℝ)) ^ 3) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left h3 hC
    exact hdec'.trans h4
  -- window counts on the two signed halves of a fibre
  have hwinPos : ∀ n : ℕ, ∀ s : Finset ℂ, (∀ z ∈ s, z ∈ V) → (∀ z ∈ s, g z = n) →
      (∀ z ∈ s, 0 ≤ z.im) →
      ∑ z ∈ s, (mult χ z : ℝ) ≤ A * Real.log ((q : ℝ) * (|(n : ℝ) + 1 / 2| + 2)) := by
    intro n s hs hgs hpos
    apply hcount ((n : ℝ) + 1 / 2) s
    intro z hz
    obtain ⟨h0, h1, h2⟩ := hVmem z (hs z hz)
    refine ⟨h0, h1, h2, ?_⟩
    have hgn : ⌊|z.im|⌋₊ = n := hgs z hz
    have him : 0 ≤ z.im := hpos z hz
    have hfl : (⌊z.im⌋₊ : ℝ) = (n : ℝ) := by rw [← hgn, abs_of_nonneg him]
    have e1 := Nat.floor_le him
    have e2 := Nat.lt_floor_add_one z.im
    rw [abs_le]
    constructor <;> linarith
  have hwinNeg : ∀ n : ℕ, ∀ s : Finset ℂ, (∀ z ∈ s, z ∈ V) → (∀ z ∈ s, g z = n) →
      (∀ z ∈ s, z.im < 0) →
      ∑ z ∈ s, (mult χ z : ℝ) ≤ A * Real.log ((q : ℝ) * (|-(n : ℝ)| + 2)) := by
    intro n s hs hgs hneg
    apply hcount (-(n : ℝ)) s
    intro z hz
    obtain ⟨h0, h1, h2⟩ := hVmem z (hs z hz)
    refine ⟨h0, h1, h2, ?_⟩
    have hgn : ⌊|z.im|⌋₊ = n := hgs z hz
    have him : z.im < 0 := hneg z hz
    have habs : |z.im| = -z.im := abs_of_neg him
    have hfl : (⌊-z.im⌋₊ : ℝ) = (n : ℝ) := by rw [← hgn, habs]
    have e1 := Nat.floor_le (show (0 : ℝ) ≤ -z.im by linarith)
    have e2 := Nat.lt_floor_add_one (-z.im)
    rw [abs_le]
    constructor <;> linarith
  have hlogA : ∀ (t : ℝ), |t| ≤ 3 * (0 : ℝ) + 1 → True := fun _ _ => trivial
  -- one signed half of a fibre
  have hside : ∀ (n : ℕ) (s : Finset ℂ), (∀ z ∈ s, z ∈ V) → (∀ z ∈ s, g z = n) →
      (∀ z ∈ s, 0 ≤ z.im) →
      ∑ z ∈ s, (mult χ z : ℝ) * ‖mellinR Ψ z‖ ≤
        24 * A * C * (q : ℝ) / (1 + (n : ℝ)) ^ 2 := by
    intro n s hs hgs hpos
    have hbnd : ∑ z ∈ s, (mult χ z : ℝ) * ‖mellinR Ψ z‖ ≤
        (∑ z ∈ s, (mult χ z : ℝ)) * (8 * C / (1 + (n : ℝ)) ^ 3) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro z hz
      have hgn : g z = n := hgs z hz
      have hthis : ‖mellinR Ψ z‖ ≤ 8 * C / (1 + (n : ℝ)) ^ 3 := by
        rw [← hgn]
        exact hterm z (hs z hz)
      exact mul_le_mul_of_nonneg_left hthis (Nat.cast_nonneg _)
    have hw := hwinPos n s hs hgs hpos
    have hlog : Real.log ((q : ℝ) * (|(n : ℝ) + 1 / 2| + 2)) ≤ 3 * (q : ℝ) * (1 + (n : ℝ)) := by
      have hpos' : 0 < (q : ℝ) * (|(n : ℝ) + 1 / 2| + 2) := by
        have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
        have : (0 : ℝ) < |(n : ℝ) + 1 / 2| + 2 := by positivity
        positivity
      have h1 : Real.log ((q : ℝ) * (|(n : ℝ) + 1 / 2| + 2)) ≤
          (q : ℝ) * (|(n : ℝ) + 1 / 2| + 2) - 1 := Real.log_le_sub_one_of_pos hpos'
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := by linarith
      have h3 : |(n : ℝ) + 1 / 2| + 2 ≤ 3 * (1 + (n : ℝ)) := by
        have h4 : |(n : ℝ) + 1 / 2| ≤ (n : ℝ) + 1 / 2 := by
          rw [abs_of_nonneg (by linarith)]
        linarith
      have h2 : (q : ℝ) * (|(n : ℝ) + 1 / 2| + 2) ≤ 3 * (q : ℝ) * (1 + (n : ℝ)) := by
        calc (q : ℝ) * (|(n : ℝ) + 1 / 2| + 2) ≤ (q : ℝ) * (3 * (1 + (n : ℝ))) :=
              mul_le_mul_of_nonneg_left h3 hq0
          _ = 3 * (q : ℝ) * (1 + (n : ℝ)) := by ring
      linarith
    have hq : A * Real.log ((q : ℝ) * (|(n : ℝ) + 1 / 2| + 2)) ≤
        A * (3 * (q : ℝ) * (1 + (n : ℝ))) := mul_le_mul_of_nonneg_left hlog hA
    have hstep : (∑ z ∈ s, (mult χ z : ℝ)) * (8 * C / (1 + (n : ℝ)) ^ 3) ≤
        (A * (3 * (q : ℝ) * (1 + (n : ℝ)))) * (8 * C / (1 + (n : ℝ)) ^ 3) :=
      mul_le_mul_of_nonneg_right (hw.trans hq) (by positivity)
    have hfin : (A * (3 * (q : ℝ) * (1 + (n : ℝ)))) * (8 * C / (1 + (n : ℝ)) ^ 3) =
        24 * A * C * (q : ℝ) / (1 + (n : ℝ)) ^ 2 := by
      field_simp
      ring
    calc ∑ z ∈ s, (mult χ z : ℝ) * ‖mellinR Ψ z‖
        ≤ (∑ z ∈ s, (mult χ z : ℝ)) * (8 * C / (1 + (n : ℝ)) ^ 3) := hbnd
      _ ≤ (A * (3 * (q : ℝ) * (1 + (n : ℝ)))) * (8 * C / (1 + (n : ℝ)) ^ 3) := hstep
      _ = 24 * A * C * (q : ℝ) / (1 + (n : ℝ)) ^ 2 := hfin
  have hsideNeg : ∀ (n : ℕ) (s : Finset ℂ), (∀ z ∈ s, z ∈ V) → (∀ z ∈ s, g z = n) →
      (∀ z ∈ s, z.im < 0) →
      ∑ z ∈ s, (mult χ z : ℝ) * ‖mellinR Ψ z‖ ≤
        24 * A * C * (q : ℝ) / (1 + (n : ℝ)) ^ 2 := by
    intro n s hs hgs hneg
    have hbnd : ∑ z ∈ s, (mult χ z : ℝ) * ‖mellinR Ψ z‖ ≤
        (∑ z ∈ s, (mult χ z : ℝ)) * (8 * C / (1 + (n : ℝ)) ^ 3) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro z hz
      have hgn : g z = n := hgs z hz
      have hthis : ‖mellinR Ψ z‖ ≤ 8 * C / (1 + (n : ℝ)) ^ 3 := by
        rw [← hgn]
        exact hterm z (hs z hz)
      exact mul_le_mul_of_nonneg_left hthis (Nat.cast_nonneg _)
    have hw := hwinNeg n s hs hgs hneg
    have hlog : Real.log ((q : ℝ) * (|-(n : ℝ)| + 2)) ≤ 3 * (q : ℝ) * (1 + (n : ℝ)) := by
      have hpos' : 0 < (q : ℝ) * (|-(n : ℝ)| + 2) := by
        have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
        have : (0 : ℝ) < |-(n : ℝ)| + 2 := by positivity
        positivity
      have h1 : Real.log ((q : ℝ) * (|-(n : ℝ)| + 2)) ≤
          (q : ℝ) * (|-(n : ℝ)| + 2) - 1 := Real.log_le_sub_one_of_pos hpos'
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := by linarith
      have h3 : |-(n : ℝ)| + 2 ≤ 3 * (1 + (n : ℝ)) := by
        rw [abs_neg, abs_of_nonneg hn0]
        linarith
      have h2 : (q : ℝ) * (|-(n : ℝ)| + 2) ≤ 3 * (q : ℝ) * (1 + (n : ℝ)) := by
        calc (q : ℝ) * (|-(n : ℝ)| + 2) ≤ (q : ℝ) * (3 * (1 + (n : ℝ))) :=
              mul_le_mul_of_nonneg_left h3 hq0
          _ = 3 * (q : ℝ) * (1 + (n : ℝ)) := by ring
      linarith
    have hq : A * Real.log ((q : ℝ) * (|-(n : ℝ)| + 2)) ≤
        A * (3 * (q : ℝ) * (1 + (n : ℝ))) := mul_le_mul_of_nonneg_left hlog hA
    have hstep : (∑ z ∈ s, (mult χ z : ℝ)) * (8 * C / (1 + (n : ℝ)) ^ 3) ≤
        (A * (3 * (q : ℝ) * (1 + (n : ℝ)))) * (8 * C / (1 + (n : ℝ)) ^ 3) :=
      mul_le_mul_of_nonneg_right (hw.trans hq) (by positivity)
    have hfin : (A * (3 * (q : ℝ) * (1 + (n : ℝ)))) * (8 * C / (1 + (n : ℝ)) ^ 3) =
        24 * A * C * (q : ℝ) / (1 + (n : ℝ)) ^ 2 := by
      field_simp
      ring
    calc ∑ z ∈ s, (mult χ z : ℝ) * ‖mellinR Ψ z‖
        ≤ (∑ z ∈ s, (mult χ z : ℝ)) * (8 * C / (1 + (n : ℝ)) ^ 3) := hbnd
      _ ≤ (A * (3 * (q : ℝ) * (1 + (n : ℝ)))) * (8 * C / (1 + (n : ℝ)) ^ 3) := hstep
      _ = 24 * A * C * (q : ℝ) / (1 + (n : ℝ)) ^ 2 := hfin
  -- fibre bound over V
  have hfib : ∀ n ∈ V.image g,
      ∑ z ∈ V.filter (fun z => g z = n), (mult χ z : ℝ) * ‖mellinR Ψ z‖ ≤
        48 * A * C * (q : ℝ) / (1 + (n : ℝ)) ^ 2 := by
    intro n hn
    have hVn : ∀ z ∈ V.filter (fun z => g z = n), z ∈ V := fun z hz => (Finset.mem_filter.mp hz).1
    have hgn : ∀ z ∈ V.filter (fun z => g z = n), g z = n := fun z hz => (Finset.mem_filter.mp hz).2
    have hsp := Finset.sum_filter_add_sum_filter_not
      (s := V.filter (fun z => g z = n)) (p := fun z : ℂ => 0 ≤ z.im)
      (f := fun z : ℂ => (mult χ z : ℝ) * ‖mellinR Ψ z‖)
    have hp : ∑ z ∈ (V.filter (fun z => g z = n)).filter (fun z : ℂ => 0 ≤ z.im),
        (mult χ z : ℝ) * ‖mellinR Ψ z‖ ≤ 24 * A * C * (q : ℝ) / (1 + (n : ℝ)) ^ 2 :=
      hside n _ (fun z hz => hVn z (Finset.mem_filter.mp hz).1)
        (fun z hz => hgn z (Finset.mem_filter.mp hz).1)
        (fun z hz => (Finset.mem_filter.mp hz).2)
    have hn' : ∑ z ∈ (V.filter (fun z => g z = n)).filter (fun z : ℂ => ¬ 0 ≤ z.im),
        (mult χ z : ℝ) * ‖mellinR Ψ z‖ ≤ 24 * A * C * (q : ℝ) / (1 + (n : ℝ)) ^ 2 :=
      hsideNeg n _ (fun z hz => hVn z (Finset.mem_filter.mp hz).1)
        (fun z hz => hgn z (Finset.mem_filter.mp hz).1)
        (fun z hz => not_le.mp (Finset.mem_filter.mp hz).2)
    have h2 : ∑ z ∈ (V.filter (fun z => g z = n)).filter (fun z : ℂ => 0 ≤ z.im),
          (mult χ z : ℝ) * ‖mellinR Ψ z‖ +
        ∑ z ∈ (V.filter (fun z => g z = n)).filter (fun z : ℂ => ¬ 0 ≤ z.im),
          (mult χ z : ℝ) * ‖mellinR Ψ z‖ ≤
        48 * A * C * (q : ℝ) / (1 + (n : ℝ)) ^ 2 := by
      calc ∑ z ∈ (V.filter (fun z => g z = n)).filter (fun z : ℂ => 0 ≤ z.im),
            (mult χ z : ℝ) * ‖mellinR Ψ z‖ +
          ∑ z ∈ (V.filter (fun z => g z = n)).filter (fun z : ℂ => ¬ 0 ≤ z.im),
            (mult χ z : ℝ) * ‖mellinR Ψ z‖
          ≤ 24 * A * C * (q : ℝ) / (1 + (n : ℝ)) ^ 2 + 24 * A * C * (q : ℝ) / (1 + (n : ℝ)) ^ 2 :=
            add_le_add hp hn'
        _ = 48 * A * C * (q : ℝ) / (1 + (n : ℝ)) ^ 2 := by ring
    linarith [hsp, h2]
  have hmaps : ∀ z ∈ V, g z ∈ V.image g := fun z hz => Finset.mem_image_of_mem g hz
  rw [← Finset.sum_fiberwise_of_maps_to (t := V.image g) (g := g)
    (f := fun z : ℂ => (mult χ z : ℝ) * ‖mellinR Ψ z‖) hmaps]
  have hsum : ∑ n ∈ V.image g, 48 * A * C * (q : ℝ) / (1 + (n : ℝ)) ^ 2 ≤
      48 * A * C * (q : ℝ) * 2 := by
    have e : ∀ n : ℕ, 48 * A * C * (q : ℝ) / (1 + (n : ℝ)) ^ 2 =
        (48 * A * C * (q : ℝ)) * (1 / (1 + (n : ℝ)) ^ 2) := by
      intro n
      rw [mul_one_div]
    calc ∑ n ∈ V.image g, 48 * A * C * (q : ℝ) / (1 + (n : ℝ)) ^ 2
        = (48 * A * C * (q : ℝ)) * ∑ n ∈ V.image g, 1 / (1 + (n : ℝ)) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun n _ => e n)
      _ ≤ (48 * A * C * (q : ℝ)) * 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hsub : V.image g ⊆ Finset.range ((V.image g).sup id + 1) := by
            intro n hn
            rw [Finset.mem_range]
            exact Nat.lt_succ_of_le (Finset.le_sup (s := V.image g) (f := id) hn)
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)).trans ?_
          rw [show ∑ i ∈ Finset.range ((V.image g).sup id + 1), 1 / (1 + (i : ℝ)) ^ 2 =
              ∑ i ∈ Finset.range ((V.image g).sup id + 1), 1 / ((i : ℝ) + 1) ^ 2 from
            Finset.sum_congr rfl (fun i _ => by rw [add_comm (1 : ℝ)])]
          exact sum_range_inv_sq_le_F6237 _
  calc ∑ n ∈ V.image g, ∑ z ∈ V.filter (fun z => g z = n),
        (mult χ z : ℝ) * ‖mellinR Ψ z‖
      ≤ ∑ n ∈ V.image g, 48 * A * C * (q : ℝ) / (1 + (n : ℝ)) ^ 2 := Finset.sum_le_sum hfib
    _ ≤ 48 * A * C * (q : ℝ) * 2 := hsum
    _ = 96 * A * C * (q : ℝ) := by ring


/-! ## Private helpers for the left-zero tail -/

/-- A primitive character of level `r ≠ 1` is nontrivial. -/
private theorem ne_one_of_primitive_F6237 {r : ℕ} [NeZero r] {χ : DirichletCharacter ℂ r}
    (hχ : χ.IsPrimitive) (hr : r ≠ 1) : χ ≠ 1 := by
  intro h
  apply hr
  rw [DirichletCharacter.isPrimitive_def, h, DirichletCharacter.conductor_one] at hχ
  exact hχ.symm

/-- The gamma factor of a Dirichlet character is nonzero on `Re s > 0`. -/
private theorem gammaFactor_ne_zero_of_re_pos_F6237 {r : ℕ} (χ : DirichletCharacter ℂ r)
    {s : ℂ} (hs : 0 < s.re) : DirichletCharacter.gammaFactor χ s ≠ 0 := by
  rcases χ.even_or_odd with hχ | hχ
  · rw [DirichletCharacter.Even.gammaFactor_def hχ]
    exact Complex.Gammaℝ_ne_zero_of_re_pos hs
  · rw [DirichletCharacter.Odd.gammaFactor_def hχ]
    exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.one_re]; linarith)

/-- `Λ(s, χ) = L(s, χ) γ(s, χ)` when the gamma factor does not vanish. -/
private theorem completed_eq_L_mul_gammaFactor_F6237 {r : ℕ} [NeZero r]
    (χ : DirichletCharacter ℂ r) {s : ℂ} (h : s ≠ 0 ∨ r ≠ 1)
    (hΓ : DirichletCharacter.gammaFactor χ s ≠ 0) :
    DirichletCharacter.completedLFunction χ s =
      DirichletCharacter.LFunction χ s * DirichletCharacter.gammaFactor χ s := by
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s h, div_mul_cancel₀ _ hΓ]

/-- The root number of a primitive character is nonzero. -/
private theorem rootNumber_ne_zero_F6237 {r : ℕ} [NeZero r] {χ : DirichletCharacter ℂ r}
    (hχ : χ.IsPrimitive) : DirichletCharacter.rootNumber χ ≠ 0 := by
  rcases eq_or_ne r 1 with rfl | hr
  · rw [DirichletCharacter.rootNumber_modOne]
    exact one_ne_zero
  have hne := ne_one_of_primitive_F6237 hχ hr
  intro hRoot
  have h := hχ.completedLFunction_one_sub (-1 : ℂ)
  rw [hRoot, mul_zero, zero_mul] at h
  have h2 : DirichletCharacter.completedLFunction χ (2 : ℂ) = 0 := by
    convert h using 2
    ring
  have hΓ := gammaFactor_ne_zero_of_re_pos_F6237 χ (s := (2 : ℂ)) (by simp)
  rw [completed_eq_L_mul_gammaFactor_F6237 χ (Or.inr hr) hΓ] at h2
  exact mul_ne_zero (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hne)
    (by simp)) hΓ h2

/-- Davenport ch. 9: `Λ(s, χ) ≠ 0` on `Re s ≤ 0`, away from `s = 0` unless `χ ≠ 1`. -/
private theorem completed_ne_zero_of_re_nonpos_F6237 {r : ℕ} [NeZero r]
    {χ : DirichletCharacter ℂ r} (hχ : χ.IsPrimitive) {s : ℂ} (hs : s.re ≤ 0)
    (h : s ≠ 0 ∨ χ ≠ 1) : DirichletCharacter.completedLFunction χ s ≠ 0 := by
  have hfe := hχ.completedLFunction_one_sub (1 - s)
  rw [sub_sub_cancel] at hfe
  rw [hfe]
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have h1 : 0 < (1 - s).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have h1' : 1 - s ≠ 0 := by
    intro e
    rw [e] at h1
    simp at h1
  have hΓ := gammaFactor_ne_zero_of_re_pos_F6237 (χ⁻¹) h1
  refine mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hr0))
    (rootNumber_ne_zero_F6237 hχ)) ?_
  rw [completed_eq_L_mul_gammaFactor_F6237 (χ⁻¹) (Or.inl h1') hΓ]
  refine mul_ne_zero (DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ⁻¹) ?_ ?_) hΓ
  · rcases h with h | h
    · right
      intro e
      exact h (by linear_combination -e)
    · left
      exact inv_ne_one.mpr h
  · simp only [Complex.sub_re, Complex.one_re]; linarith

/-- `L(s, χ) = Λ(s, χ) (Γℝ (s + a))⁻¹` off `s = 0`, for a primitive `χ` of parity `a`. -/
private theorem LFunction_eq_completed_mul_inv_F6237 {r : ℕ} [NeZero r]
    {χ : DirichletCharacter ℂ r} {a : ℕ} (ha : (χ.Even ∧ a = 0) ∨ (χ.Odd ∧ a = 1))
    {s : ℂ} (hs : s ≠ 0) :
    DirichletCharacter.LFunction χ s =
      DirichletCharacter.completedLFunction χ s * (Complex.Gammaℝ (s + a))⁻¹ := by
  rcases eq_or_ne r 1 with rfl | hr
  · have hχ1 : χ = 1 := Subsingleton.elim χ 1
    have hev : χ.Even := by rw [hχ1]; exact map_one _
    have ha0 : a = 0 := by
      rcases ha with ⟨-, h⟩ | ⟨ho, -⟩
      · exact h
      · exact absurd hev ho.not_even
    subst ha0
    rw [hχ1, DirichletCharacter.LFunction_modOne_eq,
      DirichletCharacter.completedLFunction_modOne_eq,
      riemannZeta_def_of_ne_zero hs, div_eq_mul_inv, Nat.cast_zero, add_zero]
  · have hγ : DirichletCharacter.gammaFactor χ s = Complex.Gammaℝ (s + a) := by
      rcases ha with ⟨he, rfl⟩ | ⟨ho, rfl⟩
      · rw [DirichletCharacter.Even.gammaFactor_def he]; norm_num
      · rw [DirichletCharacter.Odd.gammaFactor_def ho]; norm_num
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr hr),
      div_eq_mul_inv, hγ]

/-- A zero of a primitive `L(s, χ)` with `Re ρ < 0` is a trivial zero `-a - 2k`. -/
private theorem zero_eq_trivial_of_re_neg_F6237 {r : ℕ} [NeZero r]
    {χ : DirichletCharacter ℂ r} (hprim : χ.IsPrimitive) {a : ℕ}
    (ha : (χ.Even ∧ a = 0) ∨ (χ.Odd ∧ a = 1)) {ρ : ℂ}
    (hρ : DirichletCharacter.LFunction χ ρ = 0) (hρ0 : ρ.re < 0) :
    ∃ k : ℕ, ρ = -((a : ℂ) + 2 * k) := by
  have hρne : ρ ≠ 0 := by
    intro h
    rw [h] at hρ0
    simp at hρ0
  have hγ : DirichletCharacter.gammaFactor χ ρ = 0 := by
    by_contra hγ
    have hΛ : DirichletCharacter.completedLFunction χ ρ = 0 := by
      have h := hρ
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ ρ (Or.inl hρne)] at h
      exact (div_eq_zero_iff.mp h).resolve_right hγ
    have hfe := hprim.completedLFunction_one_sub (1 - ρ)
    rw [sub_sub_cancel] at hfe
    have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
    have hc : (r : ℂ) ^ ((1 - ρ) - 1 / 2) * DirichletCharacter.rootNumber χ ≠ 0 :=
      mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hr0)) (rootNumber_ne_zero_F6237 hprim)
    have hzero : DirichletCharacter.completedLFunction χ⁻¹ (1 - ρ) = 0 := by
      have h : (r : ℂ) ^ ((1 - ρ) - 1 / 2) * DirichletCharacter.rootNumber χ *
          DirichletCharacter.completedLFunction χ⁻¹ (1 - ρ) = 0 := by
        rw [← hfe, hΛ]
      exact (mul_eq_zero.mp h).resolve_left hc
    have h1re : 0 < (1 - ρ).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
    have hΓ : DirichletCharacter.gammaFactor χ⁻¹ (1 - ρ) ≠ 0 :=
      gammaFactor_ne_zero_of_re_pos_F6237 (χ⁻¹) h1re
    have hL0 : DirichletCharacter.LFunction χ⁻¹ (1 - ρ) = 0 := by
      have h := hzero
      rw [completed_eq_L_mul_gammaFactor_F6237 (χ⁻¹)
        (Or.inl (by intro e; rw [e] at h1re; simp at h1re)) hΓ] at h
      exact (mul_eq_zero.mp h).resolve_right hΓ
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ⁻¹)
      (Or.inr (by intro e; exact hρne (by linear_combination -e)))
      (by simp only [Complex.sub_re, Complex.one_re]; linarith) hL0
  rcases ha with ⟨he, rfl⟩ | ⟨ho, rfl⟩
  · rw [DirichletCharacter.Even.gammaFactor_def he] at hγ
    obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp hγ
    exact ⟨n, by linear_combination hn⟩
  · rw [DirichletCharacter.Odd.gammaFactor_def ho] at hγ
    obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp hγ
    exact ⟨n, by linear_combination hn⟩


/-- A primitive L-function has no zeros on the imaginary axis other than possibly `s = 0`. -/
private theorem LFunction_ne_zero_of_re_eq_zero_F6237 {r : ℕ} [NeZero r]
    {χ : DirichletCharacter ℂ r} (hχ : χ.IsPrimitive) {ρ : ℂ} (hre : ρ.re = 0)
    (him : ρ.im ≠ 0) : DirichletCharacter.LFunction χ ρ ≠ 0 := by
  have hρne : ρ ≠ 0 := by
    intro h
    apply him
    rw [h]
    simp
  have hγ : DirichletCharacter.gammaFactor χ ρ ≠ 0 := by
    rcases χ.even_or_odd with he | ho
    · rw [DirichletCharacter.Even.gammaFactor_def he]
      intro hz
      obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp hz
      have h2 : ρ.im = 0 := by
        have h3 := congrArg Complex.im hn
        simpa using h3
      exact him h2
    · rw [DirichletCharacter.Odd.gammaFactor_def ho]
      intro hz
      obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp hz
      have h2 : ρ.im = 0 := by
        have h3 := congrArg Complex.im hn
        simpa using h3
      exact him h2
  intro hL
  have hΛ : DirichletCharacter.completedLFunction χ ρ = 0 := by
    have h := hL
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ ρ (Or.inl hρne)] at h
    exact (div_eq_zero_iff.mp h).resolve_right hγ
  have hfe := hχ.completedLFunction_one_sub (1 - ρ)
  rw [sub_sub_cancel] at hfe
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have hc : (r : ℂ) ^ ((1 - ρ) - 1 / 2) * DirichletCharacter.rootNumber χ ≠ 0 :=
    mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hr0)) (rootNumber_ne_zero_F6237 hχ)
  have hzero : DirichletCharacter.completedLFunction χ⁻¹ (1 - ρ) = 0 := by
    have h : (r : ℂ) ^ ((1 - ρ) - 1 / 2) * DirichletCharacter.rootNumber χ *
        DirichletCharacter.completedLFunction χ⁻¹ (1 - ρ) = 0 := by
      rw [← hfe, hΛ]
    exact (mul_eq_zero.mp h).resolve_left hc
  have h1re : 0 < (1 - ρ).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have hΓ : DirichletCharacter.gammaFactor χ⁻¹ (1 - ρ) ≠ 0 :=
    gammaFactor_ne_zero_of_re_pos_F6237 (χ⁻¹) h1re
  have hL0 : DirichletCharacter.LFunction χ⁻¹ (1 - ρ) = 0 := by
    have h := hzero
    rw [completed_eq_L_mul_gammaFactor_F6237 (χ⁻¹)
      (Or.inl (by intro e; rw [e] at h1re; simp at h1re)) hΓ] at h
    exact (mul_eq_zero.mp h).resolve_right hΓ
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ⁻¹)
    (Or.inr (by intro e; exact hρne (by linear_combination -e)))
    (by simp only [Complex.sub_re, Complex.one_re]; linarith) hL0

/-- An odd primitive `L`-function does not vanish at `s = 0`. -/
private theorem LFunction_ne_zero_zero_odd_F6237 {r : ℕ} [NeZero r]
    {χ : DirichletCharacter ℂ r} (hχ : χ.IsPrimitive) (ho : χ.Odd) :
    DirichletCharacter.LFunction χ 0 ≠ 0 := by
  rcases eq_or_ne r 1 with hr | hr
  · subst hr
    have h1 : χ = 1 := Subsingleton.elim χ 1
    rw [h1, DirichletCharacter.LFunction_modOne_eq, riemannZeta_zero]
    norm_num
  have hne : χ ≠ 1 := ne_one_of_primitive_F6237 hχ hr
  have hψ : ContinuousAt (fun s : ℂ => (Complex.Gammaℝ (s + ((1 : ℕ) : ℂ)))⁻¹) 0 :=
    (Complex.differentiable_Gammaℝ_inv.continuous.comp
      (by fun_prop : Continuous fun s : ℂ => s + ((1 : ℕ) : ℂ))).continuousAt
  have hΛc : ContinuousAt (DirichletCharacter.completedLFunction χ) 0 :=
    (DirichletCharacter.differentiable_completedLFunction hne 0).continuousAt
  have hLc : ContinuousAt (DirichletCharacter.LFunction χ) 0 :=
    (DirichletCharacter.differentiable_LFunction hne 0).continuousAt
  have hEqP : DirichletCharacter.LFunction χ =ᶠ[𝓝[≠] 0]
      fun s => DirichletCharacter.completedLFunction χ s * (Complex.Gammaℝ (s + ((1 : ℕ) : ℂ)))⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact LFunction_eq_completed_mul_inv_F6237 (a := 1) (Or.inr ⟨ho, rfl⟩) hs
  have hgp : Tendsto (fun s : ℂ => DirichletCharacter.completedLFunction χ s *
      (Complex.Gammaℝ (s + ((1 : ℕ) : ℂ)))⁻¹) (𝓝[≠] 0)
      (𝓝 (DirichletCharacter.completedLFunction χ 0 * (Complex.Gammaℝ (0 + ((1 : ℕ) : ℂ)))⁻¹)) :=
    (hΛc.mul hψ).mono_left nhdsWithin_le_nhds
  have hLp : Tendsto (DirichletCharacter.LFunction χ) (𝓝[≠] 0)
      (𝓝 (DirichletCharacter.completedLFunction χ 0 * (Complex.Gammaℝ (0 + ((1 : ℕ) : ℂ)))⁻¹)) :=
    hgp.congr' hEqP.symm
  have hL2 : Tendsto (DirichletCharacter.LFunction χ) (𝓝[≠] 0)
      (𝓝 (DirichletCharacter.LFunction χ 0)) := hLc.mono_left nhdsWithin_le_nhds
  have hval : DirichletCharacter.LFunction χ 0 =
      DirichletCharacter.completedLFunction χ 0 * (Complex.Gammaℝ (0 + ((1 : ℕ) : ℂ)))⁻¹ :=
    tendsto_nhds_unique hL2 hLp
  rw [hval]
  have hg : (Complex.Gammaℝ (0 + ((1 : ℕ) : ℂ)))⁻¹ ≠ 0 := by
    have h1 : (0 + ((1 : ℕ) : ℂ)) = 1 := by norm_num
    rw [h1, Complex.Gammaℝ_one]
    norm_num
  exact mul_ne_zero (completed_ne_zero_of_re_nonpos_F6237 hχ le_rfl (Or.inr hne)) hg

/-- A zero of a primitive `L`-function in the closed half-plane `Re <= 0` is a trivial zero
`-a - 2k` of the parity `a` of the character. -/
private theorem zero_eq_trivial_of_re_nonpos_F6237 {r : ℕ} [NeZero r]
    {χ : DirichletCharacter ℂ r} (hprim : χ.IsPrimitive) {a : ℕ}
    (ha : (χ.Even ∧ a = 0) ∨ (χ.Odd ∧ a = 1)) {ρ : ℂ}
    (hρ : DirichletCharacter.LFunction χ ρ = 0) (hre : ρ.re ≤ 0) :
    ∃ k : ℕ, ρ = -((a : ℂ) + 2 * k) := by
  rcases lt_or_eq_of_le hre with h | h
  · exact zero_eq_trivial_of_re_neg_F6237 hprim ha hρ h
  · by_cases him : ρ.im = 0
    · have hρz : ρ = 0 := by
        refine Complex.ext ?_ ?_
        · rw [h]
          simp
        · simpa using him
      rcases ha with ⟨he, rfl⟩ | ⟨ho, h1⟩
      · exact ⟨0, by rw [hρz]; norm_num⟩
      · subst h1
        rw [hρz] at hρ
        exact absurd hρ (LFunction_ne_zero_zero_odd_F6237 hprim ho)
    · exact absurd hρ (LFunction_ne_zero_of_re_eq_zero_F6237 hprim h him)

/-- The Gamma recurrence iterated, valid at the poles as well. -/
private theorem inv_Gamma_eq_prod_F6237 (k : ℕ) (w : ℂ) :
    (Complex.Gamma w)⁻¹ = (∏ j ∈ Finset.range (k + 1), (w + (j : ℂ))) *
      (Complex.Gamma (w + ((k : ℂ) + 1)))⁻¹ := by
  induction k with
  | zero =>
      simp only [zero_add, Finset.range_one, Finset.prod_singleton, Nat.cast_zero, add_zero]
      exact Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one w
  | succ k ih =>
      rw [ih, Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (w + ((k : ℂ) + 1)),
        Finset.prod_range_succ _ (k + 1)]
      have e : w + ((k : ℂ) + 1) + 1 = w + (((k + 1 : ℕ) : ℂ) + 1) := by push_cast; ring
      rw [e]
      push_cast
      ring

/-- The trivial-zero factorization `L(s, χ) = (s + a + 2k) v(s)` with `v` analytic and
`v(-a - 2k) ≠ 0`, for primitive `χ` of parity `a` and `a + 2k ≠ 0`. -/
private theorem trivial_factor_F6237 {r : ℕ} [NeZero r] {χ : DirichletCharacter ℂ r}
    {a : ℕ} (ha : (χ.Even ∧ a = 0) ∨ (χ.Odd ∧ a = 1))
    (hLid : ∀ s : ℂ, s ≠ 0 → DirichletCharacter.LFunction χ s =
      DirichletCharacter.completedLFunction χ s * (Complex.Gammaℝ (s + a))⁻¹)
    (k : ℕ)
    (hΛa : AnalyticAt ℂ (DirichletCharacter.completedLFunction χ) (-((a : ℂ) + 2 * k)))
    (hΛne : ∀ s : ℂ, s.re ≤ 0 → s ≠ 0 → DirichletCharacter.completedLFunction χ s ≠ 0)
    (hk : a + 2 * k ≠ 0) :
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v (-((a : ℂ) + 2 * k)) ∧ v (-((a : ℂ) + 2 * k)) ≠ 0 ∧
      ∀ s, s ≠ 0 → DirichletCharacter.LFunction χ s = (s + ((a : ℂ) + 2 * k)) * v s := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine ⟨(DirichletCharacter.completedLFunction χ) * fun s : ℂ =>
      ((π : ℂ) ^ ((s + a) / 2) * ((∏ j ∈ Finset.range k, ((s + a) / 2 + (j : ℂ))) *
        ((1 / 2) * (Complex.Gamma ((s + a) / 2 + ((k : ℂ) + 1)))⁻¹))), ?_, ?_, ?_⟩
  · have h1 : Differentiable ℂ fun s : ℂ => (s + a) / 2 := by fun_prop
    have hgd : Differentiable ℂ (fun s : ℂ => (π : ℂ) ^ ((s + a) / 2) *
        ((∏ j ∈ Finset.range k, ((s + a) / 2 + (j : ℂ))) *
          ((1 / 2) * (Complex.Gamma ((s + a) / 2 + ((k : ℂ) + 1)))⁻¹))) := by
      refine (h1.const_cpow (Or.inl hπ)).mul ?_
      refine (Differentiable.fun_finsetProd (u := Finset.range k)
        (f := fun j (s : ℂ) => ((s + a) / 2 + (j : ℂ))) (fun j _ => by fun_prop)).mul ?_
      exact (Complex.differentiable_one_div_Gamma.comp (h1.add_const _)).const_mul _
    exact hΛa.mul (hgd.analyticAt _)
  · have hre : (-((a : ℂ) + 2 * k)).re ≤ 0 := by
      have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [show -((a : ℂ) + 2 * k) = ((-((a : ℝ) + 2 * k) : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
      linarith
    have hne0 : -((a : ℂ) + 2 * k) ≠ 0 := by
      intro h
      apply hk
      have hr : ((a : ℝ) + 2 * k) = 0 := by
        have h' := congrArg Complex.re h
        rw [show -((a : ℂ) + 2 * k) = ((-((a : ℝ) + 2 * k) : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_re] at h'
        simp only [Complex.zero_re] at h'
        linarith
      have h2 : ((a + 2 * k : ℕ) : ℝ) = 0 := by push_cast; linarith
      exact_mod_cast h2
    have hΛ := hΛne (-((a : ℂ) + 2 * k)) hre hne0
    have hw : (-((a : ℂ) + 2 * k) + a) / 2 = -(k : ℂ) := by push_cast; ring
    refine mul_ne_zero hΛ (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hπ)) ?_)
    refine mul_ne_zero ?_ ?_
    · rw [Finset.prod_ne_zero_iff]
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      intro h
      have h2 : ((j : ℂ) - (k : ℂ)) = 0 := by linear_combination h
      have h3 : (j : ℂ) = (k : ℂ) := by linear_combination h2
      have h4 : j = k := Nat.cast_injective h3
      omega
    · have hΓ1 : Complex.Gamma ((-((a : ℂ) + 2 * k) + a) / 2 + ((k : ℂ) + 1)) = 1 := by
        rw [hw]; norm_num
      rw [hΓ1]
      norm_num
  · intro s hs
    simp only [Pi.mul_apply]
    rw [hLid s hs, Complex.Gammaℝ_def, mul_inv, ← Complex.cpow_neg,
      show -(-(s + a) / 2) = (s + a) / 2 by ring, inv_Gamma_eq_prod_F6237 k ((s + a) / 2),
      Finset.prod_range_succ]
    push_cast
    ring

/-- The trivial zeros are simple: `mult χ (-a - 2k) = 1` for `a + 2k ≠ 0`. -/
private theorem mult_trivial_F6237 {r : ℕ} [NeZero r] {χ : DirichletCharacter ℂ r}
    {a : ℕ} (ha : (χ.Even ∧ a = 0) ∨ (χ.Odd ∧ a = 1))
    (hLid : ∀ s : ℂ, s ≠ 0 → DirichletCharacter.LFunction χ s =
      DirichletCharacter.completedLFunction χ s * (Complex.Gammaℝ (s + a))⁻¹)
    (k : ℕ)
    (hΛa : AnalyticAt ℂ (DirichletCharacter.completedLFunction χ) (-((a : ℂ) + 2 * k)))
    (hΛne : ∀ s : ℂ, s.re ≤ 0 → s ≠ 0 → DirichletCharacter.completedLFunction χ s ≠ 0)
    (hLan : ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (DirichletCharacter.LFunction χ) s)
    (hk : a + 2 * k ≠ 0) :
    mult χ (-((a : ℂ) + 2 * k)) = 1 := by
  obtain ⟨v, hvd, hv0, hveq⟩ := trivial_factor_F6237 ha hLid k hΛa hΛne hk
  set p : ℂ := -((a : ℂ) + 2 * k) with hp
  have hre : p.re = -((a : ℝ) + 2 * k) := by
    rw [hp, show -((a : ℂ) + 2 * k) = ((-((a : ℝ) + 2 * k) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  have hp1 : p ≠ 1 := by
    intro h
    have h' := congrArg Complex.re h
    rw [hre, Complex.one_re] at h'
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hp0 : p ≠ 0 := by
    intro h
    apply hk
    have h' := congrArg Complex.re h
    rw [hre, Complex.zero_re] at h'
    have h2 : ((a + 2 * k : ℕ) : ℝ) = 0 := by push_cast; linarith
    exact_mod_cast h2
  have hLana : AnalyticAt ℂ (DirichletCharacter.LFunction χ) p := hLan p hp1
  have hp' : p + ((a : ℂ) + 2 * k) = 0 := by rw [hp]; ring
  have hLp : DirichletCharacter.LFunction χ p = 0 := by
    rw [hveq p hp0, hp']; ring
  have hev : DirichletCharacter.LFunction χ =ᶠ[nhds p]
      fun s => (s + ((a : ℂ) + 2 * k)) * v s := by
    filter_upwards [isOpen_ne.mem_nhds hp0] with s hs
    exact hveq s hs
  have ho : analyticOrderAt (DirichletCharacter.LFunction χ) p = ((1 : ℕ) : ℕ∞) := by
    rw [hLana.analyticOrderAt_eq_natCast]
    refine ⟨v, by rwa [hp], by rwa [hp], ?_⟩
    filter_upwards [isOpen_ne.mem_nhds hp0] with s hs
    rw [hveq s hs, hp]
    simp only [pow_one, smul_eq_mul]
    ring
  simp [mult, analyticOrderNatAt, ho]

/-- Mellin bound at the trivial zero `-1`. -/
private theorem mellinR_neg_one_F6237 (M : ℕ → ℝ) {S : ℝ} (Ψ : ℝ → ℝ) (hS : 1 ≤ S)
    (hsupp : tsupport Ψ ⊆ Set.Ioi S) (hb : ∀ k x, |iteratedDeriv k Ψ x| ≤ M k) :
    ‖mellinR Ψ (-1)‖ ≤ M 0 * S ^ (-1 : ℝ) := by
  have hS0 : 0 < S := by linarith
  have h := mellinR_negative_bound469 Ψ S (M 0) hS0 hsupp (by simpa using hb 0)
    (-1 : ℂ) (by norm_num)
  have hre : (-1 : ℂ).re = -1 := by norm_num
  rw [hre, neg_div_neg_eq] at h
  simpa using h

/-- One integration by parts: the Mellin bound `‖mellinR Ψ (-m)‖ ≤ M 1 S^{1-m}/(m(m-1))`
for `m ≥ 2`. -/
private theorem mellinR_neg_F6237 (M : ℕ → ℝ) {S : ℝ} (Ψ : ℝ → ℝ) (hS : 1 ≤ S)
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ) (hcs : HasCompactSupport Ψ)
    (hsupp : tsupport Ψ ⊆ Set.Ioi S) (hb : ∀ k x, |iteratedDeriv k Ψ x| ≤ M k)
    {m : ℝ} (hm : 2 ≤ m) :
    ‖mellinR Ψ (-(m : ℂ))‖ ≤ M 1 * S ^ (-(m - 1)) / (m * (m - 1)) := by
  have hS0 : 0 < S := by linarith
  have hparts := mellinR_iterated_parts469 Ψ S hS0 hsm hcs hsupp (-(m : ℂ)) 1
  rw [Finset.prod_range_one, iteratedDeriv_one, pow_one] at hparts
  simp only [Nat.cast_zero, add_zero] at hparts
  have hsupp1 : tsupport (deriv Ψ) ⊆ Set.Ioi S := tsupport_deriv_subset.trans hsupp
  have hbnd := mellinR_negative_bound469 (deriv Ψ) S (M 1) hS0 hsupp1
    (fun x => by simpa using hb 1 x) ((-(m : ℂ)) + 1)
    (by simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.one_re]; linarith)
  have hre2 : ((-(m : ℂ)) + 1).re = -(m - 1) := by
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.one_re]
    ring
  rw [hre2] at hbnd
  have hnorm : ‖mellinR Ψ (-(m : ℂ))‖ = ‖mellinR (deriv Ψ) ((-(m : ℂ)) + 1)‖ / m := by
    have h2 := congrArg norm hparts
    rw [norm_mul, norm_mul, norm_neg, norm_neg, norm_one, one_mul] at h2
    have hm' : ‖(m : ℂ)‖ = m := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [hm'] at h2
    rw [eq_div_iff (by linarith : (m : ℝ) ≠ 0), mul_comm]
    simpa using h2
  rw [hnorm]
  have hstep : ‖mellinR (deriv Ψ) ((-(m : ℂ)) + 1)‖ / m ≤
      (M 1 * S ^ (-(m - 1)) / (m - 1)) / m := by
    apply div_le_div_of_nonneg_right _ (by linarith)
    refine hbnd.trans (le_of_eq ?_)
    rw [show -(S ^ (-(m - 1))) / (-(m - 1)) = S ^ (-(m - 1)) / (m - 1) by
      rw [neg_div_neg_eq]]
    ring
  refine hstep.trans (le_of_eq ?_)
  field_simp

/-- The Mellin transform at a trivial zero `-m`, `m ≥ 1`, is bounded by the two-regime
majorant `W`. -/
private theorem trivial_zero_mellin_F6237 (M : ℕ → ℝ) {S : ℝ} (Ψ : ℝ → ℝ) (hS : 1 ≤ S)
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ) (hcs : HasCompactSupport Ψ)
    (hsupp : tsupport Ψ ⊆ Set.Ioi S) (hb : ∀ k x, |iteratedDeriv k Ψ x| ≤ M k)
    {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 0 < m) (hmB : B ≤ (m : ℝ)) :
    ‖mellinR Ψ (-(((m : ℝ)) : ℂ))‖ ≤
      if (m : ℝ) ≤ B + 1 then |M 0| * S ^ (-B) / B
        else |M 1| * S ^ (-B) / ((m : ℝ) * ((m : ℝ) - 1)) := by
  have hM0 : 0 ≤ M 0 := le_trans (abs_nonneg _) (hb 0 0)
  have hM1 : 0 ≤ M 1 := le_trans (abs_nonneg _) (hb 1 0)
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  split_ifs with hsmall
  · rw [abs_of_nonneg hM0]
    have hb0 := mellinR_negative_bound469 Ψ S (M 0) (by linarith) hsupp
      (by simpa using hb 0) (-(((m : ℝ)) : ℂ)) (by simp; linarith)
    have hre : (-(((m : ℝ)) : ℂ)).re = -(m : ℝ) := by simp
    rw [hre] at hb0
    refine hb0.trans ?_
    have hexp : S ^ (-(m : ℝ)) ≤ S ^ (-B) := Real.rpow_le_rpow_of_exponent_le hS (by linarith)
    have hdiv : S ^ (-(m : ℝ)) / (m : ℝ) ≤ S ^ (-B) / B :=
      div_le_div₀ (by positivity) hexp hB hmB
    calc M 0 * (-(S ^ (-(m : ℝ))) / (-(m : ℝ)))
        = M 0 * (S ^ (-(m : ℝ)) / (m : ℝ)) := by rw [neg_div_neg_eq]
      _ ≤ M 0 * (S ^ (-B) / B) := mul_le_mul_of_nonneg_left hdiv hM0
      _ = M 0 * S ^ (-B) / B := by ring
  · rw [abs_of_nonneg hM1]
    have hbig : (2 : ℝ) ≤ (m : ℝ) := by
      have h1 : (1 : ℝ) < (m : ℝ) := by linarith [not_le.mp hsmall, hB]
      have h2 : (1 : ℕ) < m := by exact_mod_cast h1
      have h3 : (2 : ℕ) ≤ m := by omega
      exact_mod_cast h3
    have hb1 := mellinR_neg_F6237 M Ψ hS hsm hcs hsupp hb hbig (m := (m : ℝ))
    refine hb1.trans ?_
    have hexp : S ^ (-((m : ℝ) - 1)) ≤ S ^ (-B) :=
      Real.rpow_le_rpow_of_exponent_le hS (by linarith)
    have hden : (0 : ℝ) < (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
    apply div_le_div_of_nonneg_right _ hden.le
    exact mul_le_mul_of_nonneg_left hexp hM1

/-- The left-zero tail bound for a primitive `χ` of parity `a`, given the two structural
inputs (the factorized `L`-function and the analyticity and nonvanishing of the completed
one). -/
private theorem left_far_bound_F6237 {r : ℕ} [NeZero r] {χ : DirichletCharacter ℂ r}
    {a : ℕ} (ha : (χ.Even ∧ a = 0) ∨ (χ.Odd ∧ a = 1))
    (hprim : χ.IsPrimitive)
    (hLid : ∀ s : ℂ, s ≠ 0 → DirichletCharacter.LFunction χ s =
      DirichletCharacter.completedLFunction χ s * (Complex.Gammaℝ (s + a))⁻¹)
    (hΛa : ∀ s : ℂ, s.re ≤ 0 → s ≠ 0 → s ≠ 1 →
      AnalyticAt ℂ (DirichletCharacter.completedLFunction χ) s)
    (hΛne : ∀ s : ℂ, s.re ≤ 0 → s ≠ 0 → DirichletCharacter.completedLFunction χ s ≠ 0)
    (hLan : ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (DirichletCharacter.LFunction χ) s)
    (M : ℕ → ℝ) (B T : ℝ) (hB : 0 < B) (hT : 0 < T)
    (S : ℝ) (Ψ : ℝ → ℝ) (hS : 1 ≤ S)
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ) (hcs : HasCompactSupport Ψ)
    (hsupp : tsupport Ψ ⊆ Set.Ioi S) (hb : ∀ k x, |iteratedDeriv k Ψ x| ≤ M k) :
    ∀ u : Finset {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ ρ.re ≤ -B ∧ |ρ.im| ≤ T},
      ∑ ρ ∈ u, ‖(mult χ (ρ : ℂ) : ℂ) * mellinR Ψ (ρ : ℂ)‖ ≤
        (2 * |M 0| / B + |M 1|) * S ^ (-B) := by
  classical
  set Z := {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ ρ.re ≤ -B ∧ |ρ.im| ≤ T} with hZdef
  have hcl : ∀ ρ : Z, ∃ k : ℕ, (ρ : ℂ) = -((a : ℂ) + 2 * k) := by
    intro ρ
    exact zero_eq_trivial_of_re_neg_F6237 hprim ha ρ.2.1 (by linarith [ρ.2.2.1])
  set W : ℕ → ℝ := fun m => if (m : ℝ) ≤ B + 1 then |M 0| * S ^ (-B) / B
    else |M 1| * S ^ (-B) / ((m : ℝ) * ((m : ℝ) - 1)) with hW
  have hWnonneg : ∀ k, 0 ≤ W k := by
    intro k
    by_cases h : (k : ℝ) ≤ B + 1
    · simp only [hW, h, ite_true]
      positivity
    · simp only [hW, h, ite_false]
      have hk1 : (1 : ℝ) < (k : ℝ) := by linarith [not_le.mp h, hB]
      have hk2 : (2 : ℕ) ≤ k := by
        have h2 : (1 : ℕ) < k := by exact_mod_cast hk1
        omega
      have hk2' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hden : 0 < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
      positivity
  have hterm : ∀ ρ : Z, ‖(mult χ (ρ : ℂ) : ℂ) * mellinR Ψ (ρ : ℂ)‖ ≤ W ⌊-(ρ : ℂ).re⌋₊ := by
    intro ρ
    obtain ⟨k, hk⟩ := hcl ρ
    have hre : (ρ : ℂ).re = -((a : ℝ) + 2 * k) := by
      rw [hk, show -((a : ℂ) + 2 * k) = ((-((a : ℝ) + 2 * k) : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
    have hpos : 0 < a + 2 * k := by
      rcases Nat.eq_zero_or_pos (a + 2 * k) with h | h
      · exfalso
        have h0 : (ρ : ℂ).re = 0 := by
          rw [hre, show (a : ℝ) + 2 * (k : ℝ) = ((a + 2 * k : ℕ) : ℝ) by push_cast; ring, h]
          norm_num
        linarith [ρ.2.2.1]
      · exact h
    have hne0 : (ρ : ℂ) ≠ 0 := by
      intro h
      have h0 : (ρ : ℂ).re = 0 := by rw [h]; simp
      have hpos' : (0 : ℝ) < (a : ℝ) + 2 * (k : ℝ) := by exact_mod_cast hpos
      linarith [hre, h0, hpos']
    have hne1 : (ρ : ℂ) ≠ 1 := by
      intro h
      have h0 : (ρ : ℂ).re = 1 := by rw [h]; simp
      linarith [ρ.2.2.1, hB]
    have hΛp : AnalyticAt ℂ (DirichletCharacter.completedLFunction χ) (-((a : ℂ) + 2 * k)) := by
      rw [← hk]
      exact hΛa (ρ : ℂ) (by linarith [ρ.2.2.1]) hne0 hne1
    have hmult : mult χ (ρ : ℂ) = 1 := by
      rw [hk]
      exact mult_trivial_F6237 ha hLid k hΛp hΛne hLan hpos.ne'
    have hmk : ⌊-(ρ : ℂ).re⌋₊ = a + 2 * k := by
      have h2 : -(ρ : ℂ).re = ((a + 2 * k : ℕ) : ℝ) := by rw [hre]; push_cast; ring
      rw [h2, Nat.floor_natCast]
    have hmB : B ≤ ((a + 2 * k : ℕ) : ℝ) := by
      have h := ρ.2.2.1
      rw [hre] at h
      have h2 : ((a + 2 * k : ℕ) : ℝ) = (a : ℝ) + 2 * k := by push_cast; ring
      rw [h2]
      linarith
    rw [hmult, hmk, Nat.cast_one, one_mul]
    have heq : (ρ : ℂ) = -(((a + 2 * k : ℕ) : ℝ) : ℂ) := by
      rw [hk]; push_cast; ring
    rw [heq]
    exact trivial_zero_mellin_F6237 (B := B) (m := a + 2 * k) M Ψ hS hsm hcs hsupp hb hB hpos hmB
  set m : Z → ℕ := fun ρ => ⌊-(ρ : ℂ).re⌋₊ with hm
  have hmprop : ∀ ρ : Z, ((m ρ : ℕ) : ℝ) = -(ρ : ℂ).re := by
    intro ρ
    obtain ⟨k, hk⟩ := hcl ρ
    have hre : (ρ : ℂ).re = -((a : ℝ) + 2 * k) := by
      rw [hk, show -((a : ℂ) + 2 * k) = ((-((a : ℝ) + 2 * k) : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
    have h2 : -(ρ : ℂ).re = ((a + 2 * k : ℕ) : ℝ) := by rw [hre]; push_cast; ring
    simp only [hm]
    rw [h2, Nat.floor_natCast]
  have hmk2 : ∀ (ρ : Z) (k : ℕ), (ρ : ℂ) = -((a : ℂ) + 2 * k) → m ρ = a + 2 * k := by
    intro ρ k hk
    have h2 : -(ρ : ℂ).re = ((a + 2 * k : ℕ) : ℝ) := by
      rw [hk, show -((a : ℂ) + 2 * k) = ((-((a : ℝ) + 2 * k) : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
      push_cast
      ring
    have h3 : ((m ρ : ℕ) : ℝ) = ((a + 2 * k : ℕ) : ℝ) := by
      simp only [hm]
      rw [h2, Nat.floor_natCast]
    exact Nat.cast_injective h3
  have hbound : ∀ u : Finset Z,
      ∑ ρ ∈ u, ‖(mult χ (ρ : ℂ) : ℂ) * mellinR Ψ (ρ : ℂ)‖ ≤
        (2 * |M 0| / B + |M 1|) * S ^ (-B) := by
    intro u
    set K : Finset ℕ := u.image m with hK
    have hfib : ∀ k : ℕ, (u.filter (fun ρ : Z => m ρ = k)).card ≤ 1 := by
      intro k
      rw [Finset.card_le_one]
      intro ρ₁ h₁ ρ₂ h₂
      simp only [Finset.mem_filter] at h₁ h₂
      obtain ⟨k1, hk1⟩ := hcl ρ₁
      obtain ⟨k2, hk2⟩ := hcl ρ₂
      have e1 : a + 2 * k1 = k := by rw [← hmk2 ρ₁ k1 hk1, h₁.2]
      have e2 : a + 2 * k2 = k := by rw [← hmk2 ρ₂ k2 hk2, h₂.2]
      have hkk : k1 = k2 := by omega
      refine Subtype.ext ?_
      rw [hk1, hk2, hkk]
    have hKcard : (K.filter (fun k : ℕ => (k : ℝ) ≤ B + 1)).card ≤ 2 := by
      have hsub : K.filter (fun k : ℕ => (k : ℝ) ≤ B + 1) ⊆ ({⌊B⌋₊, ⌊B⌋₊ + 1} : Finset ℕ) := by
        intro k hk
        simp only [Finset.mem_filter] at hk
        obtain ⟨hku, hkle⟩ := hk
        rw [hK] at hku
        obtain ⟨ρ, hρu, rfl⟩ := Finset.mem_image.mp hku
        have hBk : B ≤ -(ρ : ℂ).re := by linarith [ρ.2.2.1]
        have hb1 : ((⌊B⌋₊ : ℕ) : ℝ) ≤ B := Nat.floor_le (le_of_lt hB)
        have h1 : ⌊B⌋₊ ≤ m ρ := Nat.le_floor (by linarith)
        have h2 : m ρ ≤ ⌊B⌋₊ + 1 := by
          have h3 : m ρ ≤ ⌊B + 1⌋₊ := Nat.le_floor hkle
          rwa [Nat.floor_add_one (le_of_lt hB)] at h3
        have h5 : m ρ = ⌊B⌋₊ ∨ m ρ = ⌊B⌋₊ + 1 := by omega
        rcases h5 with h5 | h5 <;> simp [h5]
      calc (K.filter (fun k : ℕ => (k : ℝ) ≤ B + 1)).card
          ≤ ({⌊B⌋₊, ⌊B⌋₊ + 1} : Finset ℕ).card := Finset.card_le_card hsub
        _ ≤ 2 := by rw [Finset.card_pair (by omega : ⌊B⌋₊ ≠ ⌊B⌋₊ + 1)]
    have hbigsum : ∑ k ∈ K.filter (fun k : ℕ => (k : ℝ) ≤ B + 1), W k ≤
        2 * (|M 0| * S ^ (-B) / B) := by
      have hone : ∀ k ∈ K.filter (fun k : ℕ => (k : ℝ) ≤ B + 1), W k = |M 0| * S ^ (-B) / B := by
        intro k hk
        simp only [Finset.mem_filter] at hk
        simp only [hW, hk.2, ite_true]
      rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul]
      have h2 : ((K.filter (fun k : ℕ => (k : ℝ) ≤ B + 1)).card : ℝ) ≤ (2 : ℝ) := by
        have h5 : ((K.filter (fun k : ℕ => (k : ℝ) ≤ B + 1)).card : ℝ) ≤ ((2 : ℕ) : ℝ) :=
          Nat.cast_le.mpr hKcard
        simpa using h5
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    have hslowsum : ∑ k ∈ K.filter (fun k : ℕ => ¬ (k : ℝ) ≤ B + 1), W k ≤ |M 1| * S ^ (-B) * 1 := by
      have hone : ∀ k ∈ K.filter (fun k : ℕ => ¬ (k : ℝ) ≤ B + 1), W k =
          |M 1| * S ^ (-B) / ((k : ℝ) * ((k : ℝ) - 1)) := by
        intro k hk
        simp only [Finset.mem_filter] at hk
        simp only [hW, hk.2, ite_false]
      rw [Finset.sum_congr rfl hone]
      have hstep : ∀ k ∈ K.filter (fun k : ℕ => ¬ (k : ℝ) ≤ B + 1), 2 ≤ k := by
        intro k hk
        simp only [Finset.mem_filter] at hk
        have h1 : (1 : ℝ) < (k : ℝ) := by linarith [not_le.mp hk.2, hB]
        have h2 : (1 : ℕ) < k := by exact_mod_cast h1
        omega
      have htel : ∀ N : ℕ, 2 ≤ N →
          ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) = 1 - 1 / N := by
        intro N hN2
        induction N, hN2 using Nat.le_induction with
        | base => norm_num
        | succ N hN ih =>
          rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ N + 1), ih]
          have hN0 : (N : ℝ) ≠ 0 := by positivity
          have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
          push_cast
          have h2 : ((N : ℝ) + 1 - 1) = (N : ℝ) := by ring
          rw [h2]
          field_simp
          ring
      have hle1 : ∑ k ∈ K.filter (fun k : ℕ => ¬ (k : ℝ) ≤ B + 1),
          1 / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 1 := by
        obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ k ∈ K.filter (fun k : ℕ => ¬ (k : ℝ) ≤ B + 1), k ≤ N :=
          ⟨∑ k ∈ K, k, fun k hk => Finset.single_le_sum (fun i _ => Nat.zero_le i)
            (Finset.mem_filter.mp hk).1⟩
        have hsub : K.filter (fun k : ℕ => ¬ (k : ℝ) ≤ B + 1) ⊆ Finset.Icc 2 N := by
          intro k hk
          rw [Finset.mem_Icc]
          exact ⟨hstep k hk, hN k hk⟩
        rcases Nat.lt_or_ge N 2 with hN2 | hN2
        · have hzero : ∑ k ∈ Finset.Icc 2 N, 1 / ((k : ℝ) * ((k : ℝ) - 1)) = 0 := by
            apply Finset.sum_eq_zero
            intro k hk
            rw [Finset.mem_Icc] at hk
            omega
          calc ∑ k ∈ K.filter (fun k : ℕ => ¬ (k : ℝ) ≤ B + 1),
                1 / ((k : ℝ) * ((k : ℝ) - 1))
              ≤ ∑ k ∈ Finset.Icc 2 N, 1 / ((k : ℝ) * ((k : ℝ) - 1)) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => by
                  rw [Finset.mem_Icc] at hi
                  have h2 : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi.1
                  have h3 : (0 : ℝ) < (i : ℝ) * ((i : ℝ) - 1) := by nlinarith
                  positivity)
            _ = 0 := hzero
            _ ≤ 1 := by norm_num
        · calc ∑ k ∈ K.filter (fun k : ℕ => ¬ (k : ℝ) ≤ B + 1),
                1 / ((k : ℝ) * ((k : ℝ) - 1))
              ≤ ∑ k ∈ Finset.Icc 2 N, 1 / ((k : ℝ) * ((k : ℝ) - 1)) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => by
                  rw [Finset.mem_Icc] at hi
                  have h2 : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi.1
                  have h3 : (0 : ℝ) < (i : ℝ) * ((i : ℝ) - 1) := by nlinarith
                  positivity)
            _ = 1 - 1 / N := htel N hN2
            _ ≤ 1 := by
                have h2 : 0 ≤ 1 / (N : ℝ) := by positivity
                linarith
      calc ∑ k ∈ K.filter (fun k : ℕ => ¬ (k : ℝ) ≤ B + 1),
            |M 1| * S ^ (-B) / ((k : ℝ) * ((k : ℝ) - 1))
          = |M 1| * S ^ (-B) * ∑ k ∈ K.filter (fun k : ℕ => ¬ (k : ℝ) ≤ B + 1),
              1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            ring
        _ ≤ |M 1| * S ^ (-B) * 1 := by
            apply mul_le_mul_of_nonneg_left hle1
            positivity
    calc ∑ ρ ∈ u, ‖(mult χ (ρ : ℂ) : ℂ) * mellinR Ψ (ρ : ℂ)‖
        ≤ ∑ ρ ∈ u, W (m ρ) := Finset.sum_le_sum (fun ρ _ => hterm ρ)
      _ = ∑ k ∈ K, ∑ ρ ∈ u.filter (fun ρ : Z => m ρ = k), W k := by
          rw [hK]
          rw [← Finset.sum_fiberwise_of_maps_to (t := u.image m) (g := m)
            (f := fun ρ => W (m ρ)) (fun ρ hρ => Finset.mem_image.mpr ⟨ρ, hρ, rfl⟩)]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          refine Finset.sum_congr rfl (fun ρ hρ => ?_)
          simp only [Finset.mem_filter] at hρ
          rw [hρ.2]
      _ ≤ ∑ k ∈ K, W k := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          calc ∑ ρ ∈ u.filter (fun ρ : Z => m ρ = k), W k
              = ((u.filter (fun ρ : Z => m ρ = k)).card : ℝ) * W k := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 1 * W k := by
                have hc1 : ((u.filter (fun ρ : Z => m ρ = k)).card : ℝ) ≤ (1 : ℝ) := by
                  have h5 : ((u.filter (fun ρ : Z => m ρ = k)).card : ℝ) ≤ ((1 : ℕ) : ℝ) :=
                    Nat.cast_le.mpr (hfib k)
                  simpa using h5
                exact mul_le_mul_of_nonneg_right hc1 (hWnonneg k)
            _ = W k := one_mul _
      _ = ∑ k ∈ K.filter (fun k : ℕ => (k : ℝ) ≤ B + 1), W k +
            ∑ k ∈ K.filter (fun k : ℕ => ¬ (k : ℝ) ≤ B + 1), W k := by
          rw [← Finset.sum_filter_add_sum_filter_not K (fun k : ℕ => (k : ℝ) ≤ B + 1)]
      _ ≤ 2 * (|M 0| * S ^ (-B) / B) + |M 1| * S ^ (-B) * 1 :=
          add_le_add hbigsum hslowsum
      _ = (2 * |M 0| / B + |M 1|) * S ^ (-B) := by
          rw [show (2 * |M 0| / B + |M 1|) * S ^ (-B) =
            2 * (|M 0| * S ^ (-B) / B) + |M 1| * S ^ (-B) * 1 by
            field_simp]
  exact hbound


/-- The left-zero tail bound for a primitive `χ` of parity `a`, from the finset bound. -/
private theorem left_tail_core_F6237 {r : ℕ} [NeZero r] {χ : DirichletCharacter ℂ r}
    {a : ℕ} (ha : (χ.Even ∧ a = 0) ∨ (χ.Odd ∧ a = 1))
    (hprim : χ.IsPrimitive)
    (hLid : ∀ s : ℂ, s ≠ 0 → DirichletCharacter.LFunction χ s =
      DirichletCharacter.completedLFunction χ s * (Complex.Gammaℝ (s + a))⁻¹)
    (hΛa : ∀ s : ℂ, s.re ≤ 0 → s ≠ 0 → s ≠ 1 →
      AnalyticAt ℂ (DirichletCharacter.completedLFunction χ) s)
    (hΛne : ∀ s : ℂ, s.re ≤ 0 → s ≠ 0 → DirichletCharacter.completedLFunction χ s ≠ 0)
    (hLan : ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (DirichletCharacter.LFunction χ) s)
    (M : ℕ → ℝ) (B T : ℝ) (hB : 0 < B) (hT : 0 < T)
    (S : ℝ) (Ψ : ℝ → ℝ) (hS : 1 ≤ S)
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ) (hcs : HasCompactSupport Ψ)
    (hsupp : tsupport Ψ ⊆ Set.Ioi S) (hb : ∀ k x, |iteratedDeriv k Ψ x| ≤ M k) :
    ‖∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ ρ.re ≤ -B ∧ |ρ.im| ≤ T},
      (mult χ ρ : ℂ) * mellinR Ψ ρ‖ ≤ (2 * |M 0| / B + |M 1|) * S ^ (-B) := by
  have hbound := left_far_bound_F6237 ha hprim hLid hΛa hΛne hLan M B T hB hT S Ψ hS hsm hcs
    hsupp hb
  have hsumm : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      ρ.re ≤ -B ∧ |ρ.im| ≤ T} => ‖(mult χ (ρ : ℂ) : ℂ) * mellinR Ψ (ρ : ℂ)‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) hbound
  have hle : ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ ρ.re ≤ -B ∧ |ρ.im| ≤ T},
      ‖(mult χ (ρ : ℂ) : ℂ) * mellinR Ψ (ρ : ℂ)‖ ≤ (2 * |M 0| / B + |M 1|) * S ^ (-B) :=
    Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) hbound
  exact (norm_tsum_le_tsum_norm hsumm).trans hle


/-- LEAF. Summability of the full zero sum of the L-function against the Mellin
kernel. Step: under the kernel hypotheses (smooth, compact support in `Ioi S`,
`S >= 1`, derivative bounds `M k`) and a primitive character, the tsum over all
zeros of `mult chi rho * mellinR Psi rho` is summable. This is the hypothesis the
complement identity needs; it is strictly weaker than the target because it asserts
no norm bound at all. -/
theorem leaf_zero_sum_summable_F6237 (M : ℕ → ℝ) (B T : ℝ) (hB : 0 < B) (hT : 0 < T)
    (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive)
    (S : ℝ) (Ψ : ℝ → ℝ) (hS : 1 ≤ S)
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ) (hcs : HasCompactSupport Ψ)
    (hsupp : tsupport Ψ ⊆ Set.Ioi S) (hb : ∀ k x, |iteratedDeriv k Ψ x| ≤ M k) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0} =>
      (mult χ ρ : ℂ) * mellinR Ψ ρ) := by
  classical
  obtain ⟨A, hA0, hAcnt⟩ := zero_window_count_full508
  obtain ⟨C, hC0, hdec⟩ := mellinR_strip_decay_F6237 M S Ψ hS hsm hcs hsupp hb
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (χ.Even ∧ a = 0) ∨ (χ.Odd ∧ a = 1) := by
    rcases χ.even_or_odd with h | h
    · exact ⟨0, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨1, Or.inr ⟨h, rfl⟩⟩
  have hnozero : ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → ρ.re < 1 := by
    intro ρ hρ
    by_contra hcon
    push_neg at hcon
    rcases eq_or_ne r 1 with hr | hr
    · subst hr
      have h1 : χ = 1 := Subsingleton.elim χ 1
      rw [h1, DirichletCharacter.LFunction_modOne_eq] at hρ
      exact riemannZeta_ne_zero_of_one_le_re hcon hρ
    · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ
        (Or.inl (ne_one_of_primitive_F6237 hχ hr)) hcon hρ
  have hnormbridge : ∀ u : Finset {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1},
      ∑ x ∈ u, ‖(mult χ (x : ℂ) : ℂ) * mellinR Ψ (x : ℂ)‖ =
        ∑ x ∈ u, (mult χ (x : ℂ) : ℝ) * ‖mellinR Ψ (x : ℂ)‖ := by
    intro u
    exact Finset.sum_congr rfl (fun x _ => by rw [norm_mul, Complex.norm_natCast])
  have hstrip : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1} => (mult χ (ρ : ℂ) : ℂ) * mellinR Ψ (ρ : ℂ)) := by
    refine Summable.of_norm ?_
    refine summable_of_sum_le (f := fun x : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1} => ‖(mult χ (x : ℂ) : ℂ) * mellinR Ψ (x : ℂ)‖)
      (c := 96 * A * C * (r : ℝ)) (fun _ => norm_nonneg _) (fun u => ?_)
    rw [hnormbridge u]
    exact strip_finset_bound_F6237 hA0 (hAcnt r χ) hC0 hdec u
  have hstripF : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1} => (mult χ (ρ : ℂ) : ℂ) * mellinR Ψ (ρ : ℂ)) := by
    refine Summable.of_norm ?_
    refine summable_of_sum_le (f := fun x : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1} => ‖(mult χ (x : ℂ) : ℂ) * mellinR Ψ (x : ℂ)‖)
      (c := 96 * A * C * (r : ℝ)) (fun _ => norm_nonneg _) (fun u => ?_)
    rw [hnormbridge u]
    exact strip_finset_bound_F6237 hA0 (hAcnt r χ) hC0 hdec u
  -- ## the far region re ≤ -B
  have hfar : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      ρ.re ≤ -B ∧ |ρ.im| ≤ T} => (mult χ (ρ : ℂ) : ℂ) * mellinR Ψ (ρ : ℂ)) := by
    have hbnd : ∀ u : Finset {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        ρ.re ≤ -B ∧ |ρ.im| ≤ T},
        ∑ ρ ∈ u, ‖(mult χ (ρ : ℂ) : ℂ) * mellinR Ψ (ρ : ℂ)‖ ≤
          (2 * |M 0| / B + |M 1|) * S ^ (-B) := by
      rcases eq_or_ne r 1 with hr | hr
      · subst hr
        have hχ1 : χ = 1 := Subsingleton.elim χ 1
        have hev : χ.Even := by rw [hχ1]; exact map_one _
        have ha0 : a = 0 := by
          rcases ha with ⟨-, h⟩ | ⟨ho, h⟩
          · exact h
          · exact absurd hev ho.not_even
        subst ha0
        have ha' : (χ.Even ∧ (0 : ℕ) = 0) ∨ (χ.Odd ∧ (0 : ℕ) = 1) := Or.inl ⟨hev, rfl⟩
        refine left_far_bound_F6237 ha' hχ ?_ ?_ ?_ ?_ M B T hB hT S Ψ hS hsm hcs hsupp hb
        · intro s hs
          exact LFunction_eq_completed_mul_inv_F6237 ha' hs
        · intro s _ hs0 hs1
          have he : DirichletCharacter.completedLFunction χ =
              fun t => completedRiemannZeta₀ t - 1 / t - 1 / (1 - t) := by
            rw [hχ1, DirichletCharacter.completedLFunction_modOne_eq]
            exact funext completedRiemannZeta_eq
          rw [he]
          simp only [one_div]
          have hone : AnalyticAt ℂ (fun t : ℂ => (1 : ℂ) - t) s :=
            analyticAt_const.sub analyticAt_id
          exact ((differentiable_completedZeta₀.analyticAt s).sub (analyticAt_id.inv hs0)).sub
            (hone.inv (sub_ne_zero.mpr (Ne.symm hs1)))
        · intro s hs hs0
          exact completed_ne_zero_of_re_nonpos_F6237 hχ hs (Or.inl hs0)
        · intro s hs
          rw [hχ1, DirichletCharacter.LFunction_modOne_eq]
          exact analyticOn_riemannZeta s (by simpa using hs)
      · have hne : χ ≠ 1 := ne_one_of_primitive_F6237 hχ hr
        exact left_far_bound_F6237 ha hχ (fun s hs => LFunction_eq_completed_mul_inv_F6237 ha hs)
          (fun s _ _ _ => (DirichletCharacter.differentiable_completedLFunction hne).analyticAt s)
          (fun s hs _ => completed_ne_zero_of_re_nonpos_F6237 hχ hs (Or.inr hne))
          (fun s _ => (DirichletCharacter.differentiable_LFunction hne).analyticAt s)
          M B T hB hT S Ψ hS hsm hcs hsupp hb
    have hnormbridge : ∀ u : Finset {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        ρ.re ≤ -B ∧ |ρ.im| ≤ T},
        ∑ x ∈ u, ‖(mult χ (x : ℂ) : ℂ) * mellinR Ψ (x : ℂ)‖ =
          ∑ x ∈ u, (mult χ (x : ℂ) : ℝ) * ‖mellinR Ψ (x : ℂ)‖ := by
      intro u
      exact Finset.sum_congr rfl (fun x _ => by rw [norm_mul, Complex.norm_natCast])
    refine Summable.of_norm ?_
    refine summable_of_sum_le (f := fun x : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      ρ.re ≤ -B ∧ |ρ.im| ≤ T} => ‖(mult χ (x : ℂ) : ℂ) * mellinR Ψ (x : ℂ)‖)
      (c := (2 * |M 0| / B + |M 1|) * S ^ (-B)) (fun _ => norm_nonneg _) (fun u => hbnd u)
  -- ## the middle region -B < re ≤ 0 is finite
  have hfin : ({ρ : ℂ | DirichletCharacter.LFunction χ ρ = 0 ∧ -B < ρ.re ∧ ρ.re ≤ 0}).Finite := by
    have hsub : {ρ : ℂ | DirichletCharacter.LFunction χ ρ = 0 ∧ -B < ρ.re ∧ ρ.re ≤ 0} ⊆
        ((Finset.range (⌈B⌉₊ + 1)).image (fun k : ℕ => -((a : ℂ) + 2 * (k : ℂ))) : Finset ℂ) := by
      intro ρ hρ
      obtain ⟨k, hk⟩ := zero_eq_trivial_of_re_nonpos_F6237 hχ ha hρ.1 hρ.2.2
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, ?_, hk.symm⟩)
      have hlt : -B < ρ.re := hρ.2.1
      rw [hk] at hlt
      have hre : (-((a : ℂ) + 2 * (k : ℂ))).re = -((a : ℝ) + 2 * (k : ℝ)) := by
        rw [show -((a : ℂ) + 2 * (k : ℂ)) = ((-((a : ℝ) + 2 * (k : ℝ)) : ℝ) : ℂ) by
          push_cast; ring]
        simp
      rw [hre] at hlt
      rw [Finset.mem_range]
      have h1 : ((a + 2 * k : ℕ) : ℝ) = (a : ℝ) + 2 * (k : ℝ) := by push_cast; ring
      have h2 : ((a + 2 * k : ℕ) : ℝ) < B := by rw [h1]; linarith
      have h3 : ((a + 2 * k : ℕ) : ℝ) < (⌈B⌉₊ : ℝ) := lt_of_lt_of_le h2 (Nat.le_ceil B)
      have h4 : a + 2 * k < ⌈B⌉₊ := by exact_mod_cast h3
      omega
    exact (Finset.finite_toSet _).subset hsub
  -- ## assembly by indicators on the zero subtype
  have h₁ : Summable (fun z : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0} =>
      if (z : ℂ).re ≤ -B then (mult χ (z : ℂ) : ℂ) * mellinR Ψ (z : ℂ) else 0) := by
    have hs : Summable (({ρ : ℂ | DirichletCharacter.LFunction χ ρ = 0 ∧
        ρ.re ≤ -B ∧ |ρ.im| ≤ T} : Set ℂ).indicator
        (fun ρ : ℂ => (mult χ ρ : ℂ) * mellinR Ψ ρ)) :=
      summable_subtype_iff_indicator.mp hfar
    have hsub := hs.subtype (p := fun ρ => DirichletCharacter.LFunction χ ρ = 0)
    refine hsub.congr (g := fun z : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0} =>
      if (z : ℂ).re ≤ -B then (mult χ (z : ℂ) : ℂ) * mellinR Ψ (z : ℂ) else 0) (fun z => ?_)
    have hz : (z : ℂ) ∈ ({ρ : ℂ | DirichletCharacter.LFunction χ ρ = 0 ∧
        ρ.re ≤ -B ∧ |ρ.im| ≤ T} : Set ℂ) ↔ (z : ℂ).re ≤ -B := by
      constructor
      · intro h; exact h.2.1
      · intro h
        refine ⟨z.2, h, ?_⟩
        obtain ⟨k, hk⟩ := zero_eq_trivial_of_re_nonpos_F6237 hχ ha z.2 (by linarith)
        rw [hk]
        have hz0 : (-((a : ℂ) + 2 * (k : ℂ))).im = 0 := by
          rw [show -((a : ℂ) + 2 * (k : ℂ)) = ((-((a : ℝ) + 2 * (k : ℝ)) : ℝ) : ℂ) by
            push_cast; ring]
          simp
        rw [hz0]
        simpa using hT.le
    show (({ρ : ℂ | DirichletCharacter.LFunction χ ρ = 0 ∧ ρ.re ≤ -B ∧ |ρ.im| ≤ T} : Set ℂ).indicator
        (fun ρ : ℂ => (mult χ ρ : ℂ) * mellinR Ψ ρ)) (z : ℂ) = if (z : ℂ).re ≤ -B then (mult χ (z : ℂ) : ℂ) * mellinR Ψ (z : ℂ) else 0
    by_cases h : (z : ℂ).re ≤ -B
    · simp [h, hz.mpr h]
    · simp [h, fun hh => h (hz.mp hh)]
  have h₂ : Summable (fun z : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0} =>
      if ¬ (z : ℂ).re ≤ -B ∧ (z : ℂ).re ≤ 0 then
        (mult χ (z : ℂ) : ℂ) * mellinR Ψ (z : ℂ) else 0) := by
    have hs : Summable (({ρ : ℂ | DirichletCharacter.LFunction χ ρ = 0 ∧
        -B < ρ.re ∧ ρ.re ≤ 0} : Set ℂ).indicator
        (fun ρ : ℂ => (mult χ ρ : ℂ) * mellinR Ψ ρ)) :=
      summable_subtype_iff_indicator.mp (hfin.summable _)
    have hsub := hs.subtype (p := fun ρ => DirichletCharacter.LFunction χ ρ = 0)
    refine hsub.congr (g := fun z : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0} =>
      if ¬ (z : ℂ).re ≤ -B ∧ (z : ℂ).re ≤ 0 then
        (mult χ (z : ℂ) : ℂ) * mellinR Ψ (z : ℂ) else 0) (fun z => ?_)
    have hz : (z : ℂ) ∈ ({ρ : ℂ | DirichletCharacter.LFunction χ ρ = 0 ∧
        -B < ρ.re ∧ ρ.re ≤ 0} : Set ℂ) ↔ (¬ (z : ℂ).re ≤ -B ∧ (z : ℂ).re ≤ 0) := by
      constructor
      · intro h; exact ⟨not_le.mpr h.2.1, h.2.2⟩
      · intro h; exact ⟨z.2, not_le.mp h.1, h.2⟩
    show (({ρ : ℂ | DirichletCharacter.LFunction χ ρ = 0 ∧ -B < ρ.re ∧ ρ.re ≤ 0} : Set ℂ).indicator
        (fun ρ : ℂ => (mult χ ρ : ℂ) * mellinR Ψ ρ)) (z : ℂ) = if ¬ (z : ℂ).re ≤ -B ∧ (z : ℂ).re ≤ 0 then
          (mult χ (z : ℂ) : ℂ) * mellinR Ψ (z : ℂ) else 0
    by_cases h : -B < (z : ℂ).re ∧ (z : ℂ).re ≤ 0
    · have h2 : (z : ℂ) ∈ ({ρ : ℂ | DirichletCharacter.LFunction χ ρ = 0 ∧
          -B < ρ.re ∧ ρ.re ≤ 0} : Set ℂ) := hz.mpr ⟨not_le.mpr h.1, h.2⟩
      simp [h, h2]
    · have h2 : (z : ℂ) ∉ ({ρ : ℂ | DirichletCharacter.LFunction χ ρ = 0 ∧
          -B < ρ.re ∧ ρ.re ≤ 0} : Set ℂ) := fun hh => h ⟨hh.2.1, hh.2.2⟩
      simp [h, h2]
  have h₃ : Summable (fun z : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0} =>
      if 0 < (z : ℂ).re then (mult χ (z : ℂ) : ℂ) * mellinR Ψ (z : ℂ) else 0) := by
    have hs : Summable (({ρ : ℂ | DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1} : Set ℂ).indicator
        (fun ρ : ℂ => (mult χ ρ : ℂ) * mellinR Ψ ρ)) :=
      summable_subtype_iff_indicator.mp hstripF
    have hsub := hs.subtype (p := fun ρ => DirichletCharacter.LFunction χ ρ = 0)
    refine hsub.congr (g := fun z : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0} =>
      if 0 < (z : ℂ).re then (mult χ (z : ℂ) : ℂ) * mellinR Ψ (z : ℂ) else 0) (fun z => ?_)
    have hz : (z : ℂ) ∈ ({ρ : ℂ | DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1} : Set ℂ) ↔ 0 < (z : ℂ).re := by
      constructor
      · intro h; exact h.2.1
      · intro h; exact ⟨z.2, h, hnozero _ z.2⟩
    show (({ρ : ℂ | DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} : Set ℂ).indicator
        (fun ρ : ℂ => (mult χ ρ : ℂ) * mellinR Ψ ρ)) (z : ℂ) = if 0 < (z : ℂ).re then (mult χ (z : ℂ) : ℂ) * mellinR Ψ (z : ℂ) else 0
    by_cases h : 0 < (z : ℂ).re
    · simp [h, hz.mpr h]
    · simp [h, fun hh => h (hz.mp hh)]
  refine (h₁.add (h₂.add h₃)).congr (fun z => ?_)
  have key : (z : ℂ).re ≤ -B ∨ (¬ (z : ℂ).re ≤ -B ∧ (z : ℂ).re ≤ 0) ∨ 0 < (z : ℂ).re := by
    rcases le_or_gt (z : ℂ).re (-B) with h | h
    · exact Or.inl h
    · rcases le_or_gt (z : ℂ).re 0 with h2 | h2
      · exact Or.inr (Or.inl ⟨not_le.mpr h, h2⟩)
      · exact Or.inr (Or.inr h2)
  rcases key with h | ⟨h, h2⟩ | h
  · rw [if_pos h, if_neg (fun hh => hh.1 h), if_neg (by linarith)]
    ring
  · rw [if_neg h, if_pos ⟨h, h2⟩, if_neg (by linarith)]
    ring
  · rw [if_neg (by linarith), if_neg (fun hh => absurd hh.2 (not_le.mpr h)), if_pos h]
    ring



/-- LEAF. The truncated-window difference is the complementary zero tsum. Step:
given summability of the full zero sum, subtracting the window tsum
(`-B < re rho`, `|im rho| <= T`) leaves exactly the tsum over the zeros outside the
window. This is a pure tsum bookkeeping identity, strictly weaker than the target. -/
theorem leaf_tail_eq_complement_F6237 (B T : ℝ) (r : ℕ) [NeZero r]
    (χ : DirichletCharacter ℂ r) (Ψ : ℝ → ℝ)
    (hs : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0} =>
      (mult χ ρ : ℂ) * mellinR Ψ ρ)) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0}, (mult χ ρ : ℂ) * mellinR Ψ ρ) -
      (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ -B < ρ.re ∧ |ρ.im| ≤ T},
        (mult χ ρ : ℂ) * mellinR Ψ ρ) =
      ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ ¬ (-B < ρ.re ∧ |ρ.im| ≤ T)},
        (mult χ ρ : ℂ) * mellinR Ψ ρ :=
  zero_tail_eq_complement469 B T r χ Ψ hs

/-- LEAF. The complementary zero tsum splits into the high zeros and the left zeros.
Step: a zero outside the window has either `|im rho| > T` or (`re rho <= -B` and
`|im rho| <= T`), a disjoint partition, so the complementary tsum is the sum of the
two subtype tsums. Pure tsum bookkeeping from the summability leaf; strictly weaker
than the target. -/
theorem leaf_complement_split_F6237 (B T : ℝ) (r : ℕ) [NeZero r]
    (χ : DirichletCharacter ℂ r) (Ψ : ℝ → ℝ)
    (hs : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0} =>
      (mult χ ρ : ℂ) * mellinR Ψ ρ)) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ ¬ (-B < ρ.re ∧ |ρ.im| ≤ T)},
      (mult χ ρ : ℂ) * mellinR Ψ ρ) =
      (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ |ρ.im| > T},
        (mult χ ρ : ℂ) * mellinR Ψ ρ) +
      (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ ρ.re ≤ -B ∧ |ρ.im| ≤ T},
        (mult χ ρ : ℂ) * mellinR Ψ ρ) := by
  classical
  /- Work on the zero subtype with the pointwise indicators of the window complement,
  the high zeros and the left zeros; the complement is their disjoint union. -/
  let Z := {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0}
  let f : Z → ℂ := fun z => (mult χ (z : ℂ) : ℂ) * mellinR Ψ (z : ℂ)
  let S : Set Z := {z | -B < (z : ℂ).re ∧ |(z : ℂ).im| ≤ T}
  let H : Set Z := {z | T < |(z : ℂ).im|}
  let L : Set Z := {z | (z : ℂ).re ≤ -B ∧ |(z : ℂ).im| ≤ T}
  have hf : Summable f := hs
  have hind : ∀ z : Z, Sᶜ.indicator f z = H.indicator f z + L.indicator f z := by
    intro z
    simp only [Set.indicator_apply, Set.mem_compl_iff, Set.mem_ofPred_eq, S, H, L]
    by_cases h1 : -B < (z : ℂ).re
    · by_cases h2 : |(z : ℂ).im| ≤ T
      · have hH : ¬ T < |(z : ℂ).im| := not_lt.mpr h2
        simp [h1, h2, hH]
      · have hH : T < |(z : ℂ).im| := lt_of_not_ge h2
        simp [h1, h2, hH]
    · have h1' : (z : ℂ).re ≤ -B := le_of_not_gt h1
      by_cases h2 : |(z : ℂ).im| ≤ T
      · have hH : ¬ T < |(z : ℂ).im| := not_lt.mpr h2
        simp [h1, h2, hH, h1']
      · have hH : T < |(z : ℂ).im| := lt_of_not_ge h2
        simp [h1, h2, hH]
  have key : (∑' z : Z, Sᶜ.indicator f z) =
      (∑' z : Z, H.indicator f z) + (∑' z : Z, L.indicator f z) := by
    have hfun : (fun z : Z => H.indicator f z + L.indicator f z)
        = fun z : Z => Sᶜ.indicator f z := funext fun z => (hind z).symm
    rw [← hfun]
    exact (hf.indicator H).tsum_add (hf.indicator L)
  have eA : (∑' z : Z, Sᶜ.indicator f z) =
      ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ ¬ (-B < ρ.re ∧ |ρ.im| ≤ T)},
        (mult χ ρ : ℂ) * mellinR Ψ ρ := by
    rw [← tsum_subtype Sᶜ f]
    exact (Equiv.subtypeSubtypeEquivSubtypeInter
      (p := fun ρ : ℂ => DirichletCharacter.LFunction χ ρ = 0)
      (q := fun ρ : ℂ => ¬ (-B < ρ.re ∧ |ρ.im| ≤ T))).tsum_eq
      (fun ρ => (mult χ (ρ : ℂ) : ℂ) * mellinR Ψ (ρ : ℂ))
  have eB : (∑' z : Z, H.indicator f z) =
      ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ |ρ.im| > T},
        (mult χ ρ : ℂ) * mellinR Ψ ρ := by
    rw [← tsum_subtype H f]
    exact (Equiv.subtypeSubtypeEquivSubtypeInter
      (p := fun ρ : ℂ => DirichletCharacter.LFunction χ ρ = 0)
      (q := fun ρ : ℂ => T < |ρ.im|)).tsum_eq
      (fun ρ => (mult χ (ρ : ℂ) : ℂ) * mellinR Ψ (ρ : ℂ))
  have eC : (∑' z : Z, L.indicator f z) =
      ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ ρ.re ≤ -B ∧ |ρ.im| ≤ T},
        (mult χ ρ : ℂ) * mellinR Ψ ρ := by
    rw [← tsum_subtype L f]
    exact (Equiv.subtypeSubtypeEquivSubtypeInter
      (p := fun ρ : ℂ => DirichletCharacter.LFunction χ ρ = 0)
      (q := fun ρ : ℂ => ρ.re ≤ -B ∧ |ρ.im| ≤ T)).tsum_eq
      (fun ρ => (mult χ (ρ : ℂ) : ℂ) * mellinR Ψ (ρ : ℂ))
  rw [eA, eB, eC] at key
  exact key

/-- LEAF. The high-zero tail bound. Step: the tsum of `mult chi rho * mellinR Psi rho`
over the zeros with `|im rho| > T` has norm at most a constant (depending only on
`M`, `B`, `T`) times `S ^ (-B)`, uniformly in the primitive character and in the
admissible kernel. This is one of the two estimates the target needs; it involves no
window tsum and no subtraction, so it is strictly weaker than the target. -/
theorem leaf_high_zero_tail_F6237 (M : ℕ → ℝ) (B T : ℝ) (hB : 0 < B) (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ.IsPrimitive →
        ∀ (S : ℝ) (Ψ : ℝ → ℝ), 1 ≤ S → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ →
        HasCompactSupport Ψ → tsupport Ψ ⊆ Set.Ioi S →
        (∀ k x, |iteratedDeriv k Ψ x| ≤ M k) →
        ‖∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ |ρ.im| > T},
          (mult χ ρ : ℂ) * mellinR Ψ ρ‖ ≤ C * S ^ (-B) := by
  sorry

/-- LEAF. The left-zero tail bound. Step: the tsum of `mult chi rho * mellinR Psi rho`
over the zeros with `re rho <= -B` and `|im rho| <= T` has norm at most a constant
(depending only on `M`, `B`, `T`) times `S ^ (-B)`, uniformly in the primitive
character and in the admissible kernel. The Mellin decay at negative real part is
what makes this small in `S`. Strictly weaker than the target. -/
theorem leaf_left_zero_tail_F6237 (M : ℕ → ℝ) (B T : ℝ) (hB : 0 < B) (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ.IsPrimitive →
        ∀ (S : ℝ) (Ψ : ℝ → ℝ), 1 ≤ S → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ →
        HasCompactSupport Ψ → tsupport Ψ ⊆ Set.Ioi S →
        (∀ k x, |iteratedDeriv k Ψ x| ≤ M k) →
        ‖∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ ρ.re ≤ -B ∧ |ρ.im| ≤ T},
          (mult χ ρ : ℂ) * mellinR Ψ ρ‖ ≤ C * S ^ (-B) := by
  refine ⟨2 * |M 0| / B + |M 1|, by positivity, ?_⟩
  intro r hr χ hχ S Ψ hS hsm hcs hsupp hb
  rcases eq_or_ne r 1 with rfl | hr1
  · have hχ1 : χ = 1 := Subsingleton.elim χ 1
    have hev : χ.Even := by rw [hχ1]; exact map_one _
    have ha : (χ.Even ∧ (0 : ℕ) = 0) ∨ (χ.Odd ∧ (0 : ℕ) = 1) := Or.inl ⟨hev, rfl⟩
    refine left_tail_core_F6237 ha hχ ?_ ?_ ?_ ?_ M B T hB hT S Ψ hS hsm hcs hsupp hb
    · intro s hs
      exact LFunction_eq_completed_mul_inv_F6237 ha hs
    · intro s _ hs0 hs1
      have he : DirichletCharacter.completedLFunction χ =
          fun t => completedRiemannZeta₀ t - 1 / t - 1 / (1 - t) := by
        rw [hχ1, DirichletCharacter.completedLFunction_modOne_eq]
        exact funext completedRiemannZeta_eq
      rw [he]
      simp only [one_div]
      have hone : AnalyticAt ℂ (fun t : ℂ => (1 : ℂ) - t) s :=
        analyticAt_const.sub analyticAt_id
      exact ((differentiable_completedZeta₀.analyticAt s).sub (analyticAt_id.inv hs0)).sub
        (hone.inv (sub_ne_zero.mpr (Ne.symm hs1)))
    · intro s hs hs0
      exact completed_ne_zero_of_re_nonpos_F6237 hχ hs (Or.inl hs0)
    · intro s hs
      rw [hχ1, DirichletCharacter.LFunction_modOne_eq]
      exact analyticOn_riemannZeta s (by simpa using hs)
  · have hne : χ ≠ 1 := ne_one_of_primitive_F6237 hχ hr1
    have hLid : ∀ (a : ℕ), (χ.Even ∧ a = 0) ∨ (χ.Odd ∧ a = 1) → ∀ s : ℂ, s ≠ 0 →
        DirichletCharacter.LFunction χ s =
          DirichletCharacter.completedLFunction χ s * (Complex.Gammaℝ (s + a))⁻¹ :=
      fun a ha s hs => LFunction_eq_completed_mul_inv_F6237 ha hs
    rcases χ.even_or_odd with he | ho
    · have ha : (χ.Even ∧ (0 : ℕ) = 0) ∨ (χ.Odd ∧ (0 : ℕ) = 1) := Or.inl ⟨he, rfl⟩
      exact left_tail_core_F6237 ha hχ (hLid 0 ha)
        (fun s _ _ _ => (DirichletCharacter.differentiable_completedLFunction hne).analyticAt s)
        (fun s hs _ => completed_ne_zero_of_re_nonpos_F6237 hχ hs (Or.inr hne))
        (fun s _ => (DirichletCharacter.differentiable_LFunction hne).analyticAt s)
        M B T hB hT S Ψ hS hsm hcs hsupp hb
    · have ha : (χ.Even ∧ (1 : ℕ) = 0) ∨ (χ.Odd ∧ (1 : ℕ) = 1) := Or.inr ⟨ho, rfl⟩
      exact left_tail_core_F6237 ha hχ (hLid 1 ha)
        (fun s _ _ _ => (DirichletCharacter.differentiable_completedLFunction hne).analyticAt s)
        (fun s hs _ => completed_ne_zero_of_re_nonpos_F6237 hχ hs (Or.inr hne))
        (fun s _ => (DirichletCharacter.differentiable_LFunction hne).analyticAt s)
        M B T hB hT S Ψ hS hsm hcs hsupp hb

/-- The assembly: the exact statement of `leaf_zero_tail74`, proved from the leaves
above through the complement identity, the high/left split, the triangle inequality
and the two tail bounds, with no sorry. -/
theorem leaf_zero_tail74_F6237 (M : ℕ → ℝ) (B T : ℝ) (hB : 0 < B) (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ.IsPrimitive →
        ∀ (S : ℝ) (Ψ : ℝ → ℝ), 1 ≤ S → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ → HasCompactSupport Ψ → tsupport Ψ ⊆ Set.Ioi S →
        (∀ k x, |iteratedDeriv k Ψ x| ≤ M k) →
        ‖(∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0}, (mult χ ρ : ℂ) * mellinR Ψ ρ) -
            (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ -B < ρ.re ∧ |ρ.im| ≤ T}, (mult χ ρ : ℂ) * mellinR Ψ ρ)‖ ≤ C * S ^ (-B) := by
  obtain ⟨Ch, hCh, hhigh⟩ := leaf_high_zero_tail_F6237 M B T hB hT
  obtain ⟨Cl, hCl, hleft⟩ := leaf_left_zero_tail_F6237 M B T hB hT
  refine ⟨Ch + Cl, add_nonneg hCh hCl, ?_⟩
  intro r hr χ hχ S Ψ hS hsm hcs hsupp hb
  haveI : NeZero r := hr
  have hs := leaf_zero_sum_summable_F6237 M B T hB hT r χ hχ S Ψ hS hsm hcs hsupp hb
  rw [leaf_tail_eq_complement_F6237 B T r χ Ψ hs, leaf_complement_split_F6237 B T r χ Ψ hs]
  calc ‖(∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ |ρ.im| > T},
          (mult χ ρ : ℂ) * mellinR Ψ ρ) +
        (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ ρ.re ≤ -B ∧ |ρ.im| ≤ T},
          (mult χ ρ : ℂ) * mellinR Ψ ρ)‖
      ≤ ‖∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ |ρ.im| > T},
          (mult χ ρ : ℂ) * mellinR Ψ ρ‖ +
        ‖∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ ρ.re ≤ -B ∧ |ρ.im| ≤ T},
          (mult χ ρ : ℂ) * mellinR Ψ ρ‖ := norm_add_le _ _
    _ ≤ Ch * S ^ (-B) + Cl * S ^ (-B) :=
        add_le_add (hhigh r χ hχ S Ψ hS hsm hcs hsupp hb) (hleft r χ hχ S Ψ hS hsm hcs hsupp hb)
    _ = (Ch + Cl) * S ^ (-B) := by ring

end LeanLab.BhowmikGrimmelt2026

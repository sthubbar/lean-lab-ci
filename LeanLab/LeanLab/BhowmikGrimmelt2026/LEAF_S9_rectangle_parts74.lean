/-
Two pieces of the corrected contour step `leaf_contour_rectangle74`, P0029 page 27,
display 7.12: the residue theorem on the rectangle with the right edge truncated at
height `T`, and the split of the full line `re s = 2` into the window `|t| ≤ T` and
its complement.  With the proved right line formula `arithmetic_right_line469` they give
`leaf_contour_rectangle74`.  The split is PROVED here; the residue identity stays a
LEAF.

AI wrote the Lean code.  Binary Goldbach is OPEN.
-/
import LeanLab.BhowmikGrimmelt2026.SPLIT_lemma74
import LeanLab.PNTPort.StrongPNT.ResidueCalcOnRectangles

namespace LeanLab.BhowmikGrimmelt2026

open Real Filter Topology MeasureTheory ArithmeticFunction

set_option maxHeartbeats 1000000

attribute [local instance] Classical.propDecidable

/-- The two complex corners of the rectangle `[-B, 2] x [-T, T]` in `Rectangle`'s notation. -/
private lemma corner74 (B T : ℝ) :
    ((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I = (⟨-B, -T⟩ : ℂ) ∧
      ((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I = (⟨2, T⟩ : ℂ) := by
  constructor <;> · apply Complex.ext <;> simp

/-- `RectangleIntegral'` of a function over `[-B, 2] x [-T, T]` written out as the two
vertical edges and minus the difference of the two horizontal edges.  Purely definitional
once the two horizontal pieces are interval integrable. -/
private lemma rectIntegralP_edges74 (f : ℂ → ℂ) (B T : ℝ)
    (hbot : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) - (T : ℂ) * Complex.I))
      volume (-B) 2)
    (htop : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (T : ℂ) * Complex.I))
      volume (-B) 2) :
    RectangleIntegral' f (⟨-B, -T⟩ : ℂ) ((⟨2, T⟩ : ℂ)) =
      (1 / (2 * Real.pi) : ℂ) * (∫ t in (-T)..T, f ((2 : ℝ) + (t : ℝ) * Complex.I)) -
      (1 / (2 * Real.pi) : ℂ) * (∫ t in (-T)..T, f ((-B : ℝ) + (t : ℝ) * Complex.I)) -
      (1 / (2 * Real.pi * Complex.I)) *
        (∫ σ in (-B)..(2 : ℝ), (f ((σ : ℝ) + (T : ℝ) * Complex.I) -
          f ((σ : ℝ) - (T : ℝ) * Complex.I))) := by
  have hA : (∫ x in (-B)..(2 : ℝ), f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) =
      ∫ x in (-B)..(2 : ℝ), f ((x : ℂ) - (T : ℂ) * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro x _
    simp only [Complex.ofReal_neg, neg_mul, sub_eq_add_neg]
  have hkey : (∫ σ in (-B)..(2 : ℝ), (f ((σ : ℝ) + (T : ℝ) * Complex.I) -
        f ((σ : ℝ) - (T : ℝ) * Complex.I))) =
      (∫ x in (-B)..(2 : ℝ), f ((x : ℂ) + (T : ℂ) * Complex.I)) -
        ∫ x in (-B)..(2 : ℝ), f ((x : ℂ) - (T : ℂ) * Complex.I) :=
    intervalIntegral.integral_sub htop hbot
  have hcI : (1 / (2 * Real.pi * Complex.I) : ℂ) * Complex.I = 1 / (2 * Real.pi) := by
    have h1 : ((2 : ℂ) * (Real.pi : ℂ)) ≠ 0 := by
      simp [Real.pi_ne_zero]
    have h2 : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp
  simp only [RectangleIntegral', RectangleIntegral, HIntegral, VIntegral, hA, hkey,
    smul_eq_mul]
  rw [mul_sub, mul_add, mul_sub]
  simp only [← mul_assoc, hcI]
  ring

/-! ## Infrastructure for the rectangle residue step -/

/-- Analyticity at a point, from differentiability everywhere. -/
private lemma analyticAt_of_differentiable74 {f : ℂ → ℂ} (h : Differentiable ℂ f) (s : ℂ) :
    AnalyticAt ℂ f s :=
  Complex.analyticAt_iff_eventually_differentiableAt.mpr (Filter.Eventually.of_forall h)

/-- A Dirichlet `L`-function is analytic away from `s = 1`. -/
private lemma LF_analyticOn74 (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) :
    AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) ({1}ᶜ : Set ℂ) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_compl_singleton
  intro z hz
  exact (DirichletCharacter.differentiableAt_LFunction χ z
    (Or.inl (by simpa using hz))).differentiableWithinAt

/-- The `L`-function of a trivial character, multiplied by `s - 1`, is entire and nonvanishing at
`1`; hence the `L`-function itself is meromorphic at `1`. -/
private lemma LFTriv_meromorphicAt_one74 (r : ℕ) [NeZero r] :
    MeromorphicAt (DirichletCharacter.LFunctionTrivChar r) (1 : ℂ) := by
  have hg : MeromorphicAt
      (fun z : ℂ => DirichletCharacter.LFunctionTrivChar₁ r z / (z - 1)) 1 := by
    refine MeromorphicAt.div ?_ ?_
    · exact (analyticAt_of_differentiable74
        (DirichletCharacter.differentiable_LFunctionTrivChar₁ r) 1).meromorphicAt
    · exact ((analyticAt_id.sub analyticAt_const).meromorphicAt)
  refine hg.congr ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz1 : z ≠ 1 := by simpa using hz
  have hval : DirichletCharacter.LFunctionTrivChar₁ r z =
      (z - 1) * DirichletCharacter.LFunctionTrivChar r z := by
    simp [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hz1]
  show DirichletCharacter.LFunctionTrivChar₁ r z / (z - 1) =
    DirichletCharacter.LFunctionTrivChar r z
  rw [hval, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hz1)]

/-- The Riemann zeta function is meromorphic at `1`. -/
private lemma riemannZeta_meromorphicAt_one74 : MeromorphicAt riemannZeta (1 : ℂ) := by
  have hL : DirichletCharacter.LFunctionTrivChar 1 = riemannZeta := by
    simp [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
  rw [← hL]
  exact LFTriv_meromorphicAt_one74 1

/-- Every Dirichlet `L`-function is meromorphic at every point. -/
private lemma LF_meromorphicAt74 (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (s : ℂ) :
    MeromorphicAt (DirichletCharacter.LFunction χ) s := by
  by_cases hs : s = 1
  · subst hs
    by_cases h1 : χ = 1
    · have hL : DirichletCharacter.LFunction χ = DirichletCharacter.LFunctionTrivChar r := by
        rw [h1]
      rw [hL]
      exact LFTriv_meromorphicAt_one74 r
    · exact ((analyticAt_of_differentiable74
        (DirichletCharacter.differentiable_LFunction h1) 1)).meromorphicAt
  · exact (LF_analyticOn74 r χ s (by simpa using hs)).meromorphicAt

/-- The weight `-L'/L * 𝓜(Ψ, ·)` of the rectangle step is meromorphic everywhere. -/
private lemma G_meromorphicAt74 (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (S : ℝ) (Ψ : ℝ → ℝ) (hS : 0 < S) (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ)
    (hcs : HasCompactSupport Ψ) (hsupp : tsupport Ψ ⊆ Set.Ioi S) (s : ℂ) :
    MeromorphicAt (fun z => -(logDeriv (DirichletCharacter.LFunction χ) z) * mellinR Ψ z) s := by
  have hL := LF_meromorphicAt74 r χ s
  have hm : MeromorphicAt (mellinR Ψ) s :=
    (analyticAt_of_differentiable74
      (mellinR_differentiable469 Ψ S hS hsm.continuous hcs hsupp) s).meromorphicAt
  exact (hL.deriv.div hL).neg.mul hm

/-- Away from the zeros of the `L`-function the weight is analytic. -/
private lemma G_analyticAt74 (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (S : ℝ) (Ψ : ℝ → ℝ) (hS : 0 < S) (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ)
    (hcs : HasCompactSupport Ψ) (hsupp : tsupport Ψ ⊆ Set.Ioi S) {s : ℂ}
    (hL : AnalyticAt ℂ (DirichletCharacter.LFunction χ) s)
    (hLs : DirichletCharacter.LFunction χ s ≠ 0) :
    AnalyticAt ℂ (fun z => -(logDeriv (DirichletCharacter.LFunction χ) z) * mellinR Ψ z) s := by
  have hm : AnalyticAt ℂ (mellinR Ψ) s :=
    analyticAt_of_differentiable74
      (mellinR_differentiable469 Ψ S hS hsm.continuous hcs hsupp) s
  exact (hL.deriv.div hL hLs).neg.mul hm

/-- If the weight has a finite limit of `(z - p) * G z` at `p`, then `G` has at most a simple
pole there. -/
private lemma order_ge_neg_one_of_tendsto74 {f : ℂ → ℂ} {p c : ℂ}
    (hf : MeromorphicAt f p)
    (h : Filter.Tendsto (fun s => (s - p) * f s) (𝓝[≠] p) (𝓝 c)) :
    (-1 : ℤ) ≤ meromorphicOrderAt f p := by
  have hlin : MeromorphicAt (fun s : ℂ => s - p) p := by fun_prop
  have hk : MeromorphicAt (fun s => (s - p) * f s) p := hlin.mul hf
  have h0 : 0 ≤ meromorphicOrderAt (fun s => (s - p) * f s) p :=
    (tendsto_nhds_iff_meromorphicOrderAt_nonneg hk).mp ⟨c, h⟩
  have hmul : meromorphicOrderAt (fun s => (s - p) * f s) p =
      meromorphicOrderAt (fun s : ℂ => s - p) p + meromorphicOrderAt f p :=
    meromorphicOrderAt_mul hlin hf
  rw [hmul, meromorphicOrderAt_id_sub_const] at h0
  by_cases ht : meromorphicOrderAt f p = ⊤
  · simp [ht]
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ht
  rw [← hn] at h0 ⊢
  have h1 : (0 : ℤ) ≤ 1 + n := by exact_mod_cast h0
  have h2 : ((-1 : ℤ) : WithTop ℤ) ≤ (n : WithTop ℤ) := WithTop.coe_le_coe.mpr (by omega)
  exact h2

/-- The `L`-function of the trivial character does not vanish at `1`, given that the character is
primitive (so its level is `1`). -/
private lemma LF_one_ne_zero_triv74 (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (h1 : χ = 1) :
    DirichletCharacter.LFunction χ 1 ≠ 0 := by
  have hr1 : r = 1 := by
    have h := hχ
    rw [DirichletCharacter.isPrimitive_def, h1, DirichletCharacter.conductor_one] at h
    exact h.symm
  subst hr1
  rw [h1, DirichletCharacter.LFunction_modOne_eq]
  exact riemannZeta_one_ne_zero

/-- A Dirichlet `L`-function does not vanish at `1` (its pole there, if any, is not a zero). -/
private lemma LF_one_ne_zero74 (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) :
    DirichletCharacter.LFunction χ 1 ≠ 0 := by
  by_cases h1 : χ = 1
  · exact LF_one_ne_zero_triv74 r χ hχ h1
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl h1) le_rfl

/-- Membership in the border of `[-B, 2] x [-T, T]`, in the four edge cases. -/
private lemma mem_border_cases74 {B T : ℝ} {s : ℂ}
    (hs : s ∈ RectangleBorder (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I)
      (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I)) :
    (s.re ∈ Set.uIcc (-B) 2 ∧ s.im = -T) ∨ (s.re = -B ∧ s.im ∈ Set.uIcc (-T) T) ∨
      (s.re ∈ Set.uIcc (-B) 2 ∧ s.im = T) ∨ (s.re = 2 ∧ s.im ∈ Set.uIcc (-T) T) := by
  have e1 : (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I).re = -B := by simp
  have e2 : (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I).re = 2 := by simp
  have e3 : (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I).im = -T := by simp
  have e4 : (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I).im = T := by simp
  simp only [RectangleBorder, Set.mem_union, Complex.mem_reProdIm, Set.mem_singleton_iff,
    e1, e2, e3, e4] at hs
  tauto

/-- The `L`-function of `χ` does not vanish on the border of the rectangle. -/
private lemma LF_ne_zero_border74 (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (B T : ℝ) (hB : 0 < B) (hT : 0 < T)
    (hvert : ∀ t : ℝ, |t| ≤ T →
      DirichletCharacter.LFunction χ (((-B : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0)
    (hhor : ∀ σ : ℝ, -B ≤ σ → σ ≤ 2 →
      DirichletCharacter.LFunction χ ((σ : ℂ) + (T : ℂ) * Complex.I) ≠ 0 ∧
      DirichletCharacter.LFunction χ ((σ : ℂ) - (T : ℂ) * Complex.I) ≠ 0) :
    ∀ s ∈ RectangleBorder (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I)
      (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I),
      DirichletCharacter.LFunction χ s ≠ 0 := by
  intro s hs hzero
  have hdecomp : s = (s.re : ℂ) + (s.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have hle : ∀ x : ℝ, x ∈ Set.uIcc (-B) 2 → -B ≤ x ∧ x ≤ 2 := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    exact Set.mem_Icc.mp hx
  have hleT : ∀ x : ℝ, x ∈ Set.uIcc (-T) T → |x| ≤ T := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    exact abs_le.mpr ⟨(Set.mem_Icc.mp hx).1, (Set.mem_Icc.mp hx).2⟩
  rcases mem_border_cases74 hs with ⟨hre, him⟩ | ⟨hre, him⟩ | ⟨hre, him⟩ | ⟨hre, him⟩
  · refine (hhor s.re (hle _ hre).1 (hle _ hre).2).2 ?_
    rw [hdecomp, him] at hzero
    simpa [Complex.ofReal_neg, neg_mul, sub_eq_add_neg] using hzero
  · rw [hdecomp, hre] at hzero
    exact hvert s.im (hleT _ him) hzero
  · refine (hhor s.re (hle _ hre).1 (hle _ hre).2).1 ?_
    rw [hdecomp, him] at hzero
    simpa using hzero
  · rw [hdecomp] at hzero
    have hpos : (1 : ℝ) ≤ ((s.re : ℂ) + (s.im : ℂ) * Complex.I).re := by
      rw [Complex.add_re, Complex.mul_re]
      simp [hre]
    have hne1 : ((s.re : ℂ) + (s.im : ℂ) * Complex.I) ≠ 1 := by
      intro he
      have h1 := congrArg Complex.re he
      simp [Complex.add_re, Complex.mul_re, hre] at h1
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hne1) hpos hzero

/-- The weight is meromorphic on the whole rectangle. -/
private lemma G_meromorphicOn74 (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (S : ℝ) (Ψ : ℝ → ℝ) (hS : 0 < S) (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ)
    (hcs : HasCompactSupport Ψ) (hsupp : tsupport Ψ ⊆ Set.Ioi S) (B T : ℝ) :
    MeromorphicOn (fun z => -(logDeriv (DirichletCharacter.LFunction χ) z) * mellinR Ψ z)
      (Complex.Rectangle (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I)
        (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I)) := by
  intro s _
  exact G_meromorphicAt74 r χ S Ψ hS hsm hcs hsupp s

/-- A negative order of the weight forces either a zero of the `L`-function or the pole at `1` of
the trivial character. -/
private lemma G_order_neg74 (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (S : ℝ) (Ψ : ℝ → ℝ) (hS : 0 < S) (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ)
    (hcs : HasCompactSupport Ψ) (hsupp : tsupport Ψ ⊆ Set.Ioi S) {s : ℂ}
    (hneg : meromorphicOrderAt
      (fun z => -(logDeriv (DirichletCharacter.LFunction χ) z) * mellinR Ψ z) s < 0) :
    DirichletCharacter.LFunction χ s = 0 ∨ (χ = 1 ∧ s = 1) := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hLs, hnot⟩ := hcon
  by_cases h1 : χ = 1
  · have hs1 : s ≠ 1 := fun he => hnot h1 he
    exact absurd (AnalyticAt.meromorphicOrderAt_nonneg
      (G_analyticAt74 r χ S Ψ hS hsm hcs hsupp (LF_analyticOn74 r χ s (by simpa using hs1)) hLs))
      (not_le.mpr hneg)
  · have hLa : AnalyticAt ℂ (DirichletCharacter.LFunction χ) s :=
      analyticAt_of_differentiable74 (DirichletCharacter.differentiable_LFunction h1) s
    exact absurd (AnalyticAt.meromorphicOrderAt_nonneg
      (G_analyticAt74 r χ S Ψ hS hsm hcs hsupp hLa hLs)) (not_le.mpr hneg)

/-- The zeros of a primitive `L`-function inside the rectangle are finite. -/
private lemma LF_zeros_rect_finite74 (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχp : χ.IsPrimitive) (B T : ℝ) :
    (Complex.Rectangle (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I)
        (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I) ∩
      DirichletCharacter.LFunction χ ⁻¹' {0}).Finite := by
  have hK : IsCompact (Complex.Rectangle (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I)
      (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I)) :=
    isCompact_uIcc.reProdIm isCompact_uIcc
  by_cases h1 : χ = 1
  · have hr1 : r = 1 := by
      have h := hχp
      rw [DirichletCharacter.isPrimitive_def, h1, DirichletCharacter.conductor_one] at h
      exact h.symm
    subst hr1
    rw [h1, DirichletCharacter.LFunction_modOne_eq]
    exact IsCompact.inter_riemannZetaZeros_finite hK
  · have ha : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) Set.univ :=
      fun z _ => analyticAt_of_differentiable74
        (DirichletCharacter.differentiable_LFunction h1) z
    have hn : DirichletCharacter.LFunction χ 2 ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl h1) (by norm_num)
    have hd := ha.preimage_zero_mem_codiscrete hn
    have hfin := hK.finite_sdiff_of_mem_codiscreteWithin
      (Filter.codiscreteWithin_mono (Set.subset_univ _) hd)
    simpa [Set.sdiff_eq] using hfin

/-- The set of poles of the weight inside the rectangle is finite. -/
private lemma G_poles_rect_finite74 (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχp : χ.IsPrimitive) (S : ℝ) (Ψ : ℝ → ℝ) (hS : 0 < S)
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ)
    (hcs : HasCompactSupport Ψ) (hsupp : tsupport Ψ ⊆ Set.Ioi S) (B T : ℝ) :
    (Complex.Rectangle (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I)
        (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I) ∩
      {s : ℂ | meromorphicOrderAt
        (fun z => -(logDeriv (DirichletCharacter.LFunction χ) z) * mellinR Ψ z) s < 0}).Finite := by
  have hzeros := LF_zeros_rect_finite74 r χ hχp B T
  refine Set.Finite.subset (hzeros.union (Set.finite_singleton (1 : ℂ))) ?_
  intro s hs
  rcases G_order_neg74 r χ S Ψ hS hsm hcs hsupp hs.2 with h | h
  · exact Or.inl ⟨hs.1, h⟩
  · obtain ⟨-, rfl⟩ := h
    exact Or.inr rfl

/-- The weight has at most simple poles on the rectangle. -/
private lemma G_simplePoles74 (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχp : χ.IsPrimitive) (S : ℝ) (Ψ : ℝ → ℝ) (hS : 0 < S)
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ)
    (hcs : HasCompactSupport Ψ) (hsupp : tsupport Ψ ⊆ Set.Ioi S) (B T : ℝ) :
    HasSimplePolesOn
      (fun z => -(logDeriv (DirichletCharacter.LFunction χ) z) * mellinR Ψ z)
      (Complex.Rectangle (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I)
        (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I)) := by
  intro s _
  by_cases hs1 : s = 1
  · subst hs1
    by_cases h1 : χ = 1
    · have hr1 : r = 1 := by
        have h := hχp
        rw [DirichletCharacter.isPrimitive_def, h1, DirichletCharacter.conductor_one] at h
        exact h.symm
      subst hr1
      have hG : (fun z => -(logDeriv (DirichletCharacter.LFunction χ) z) * mellinR Ψ z) =
          fun z => -(logDeriv riemannZeta z) * mellinR Ψ z := by
        rw [h1, DirichletCharacter.LFunction_modOne_eq]
      rw [hG]
      exact order_ge_neg_one_of_tendsto74
        ((riemannZeta_meromorphicAt_one74.deriv.div riemannZeta_meromorphicAt_one74).neg.mul
          ((analyticAt_of_differentiable74
            (mellinR_differentiable469 Ψ S hS hsm.continuous hcs hsupp) 1).meromorphicAt))
        (weighted_pole_residue469 Ψ S hS hsm.continuous hcs hsupp)
    · have hLa : AnalyticAt ℂ (DirichletCharacter.LFunction χ) 1 :=
        analyticAt_of_differentiable74 (DirichletCharacter.differentiable_LFunction h1) 1
      have hL1 : DirichletCharacter.LFunction χ 1 ≠ 0 :=
        DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl h1) le_rfl
      refine le_trans ?_ (AnalyticAt.meromorphicOrderAt_nonneg
        (G_analyticAt74 r χ S Ψ hS hsm hcs hsupp hLa hL1))
      exact_mod_cast (show (-1 : ℤ) ≤ 0 by norm_num)
  · by_cases hLs : DirichletCharacter.LFunction χ s = 0
    · exact order_ge_neg_one_of_tendsto74 (G_meromorphicAt74 r χ S Ψ hS hsm hcs hsupp s)
        (weighted_zero_residue469 Ψ S hS hsm.continuous hcs hsupp r χ s hs1)
    · have hLa : AnalyticAt ℂ (DirichletCharacter.LFunction χ) s :=
        LF_analyticOn74 r χ s (by simpa using hs1)
      refine le_trans ?_ (AnalyticAt.meromorphicOrderAt_nonneg
        (G_analyticAt74 r χ S Ψ hS hsm hcs hsupp hLa hLs))
      exact_mod_cast (show (-1 : ℤ) ≤ 0 by norm_num)

/-- Rewriting the corners of the rectangle in the `Rectangle` notation. -/
private lemma rectangle_eq_corners74 (B T : ℝ) :
    Complex.Rectangle (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I)
        (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I) =
      Complex.Rectangle (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I)
        (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I) := rfl

/-- `1` is not on the border of the rectangle. -/
private lemma one_not_mem_border74 (B T : ℝ) (hB : 0 < B) (hT : 0 < T) :
    (1 : ℂ) ∉ RectangleBorder (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I)
      (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I) := by
  intro h
  have h1re : ((1 : ℂ)).re = 1 := by simp
  have h1im : ((1 : ℂ)).im = 0 := by simp
  rcases mem_border_cases74 h with ⟨hre, him⟩ | ⟨hre, him⟩ | ⟨hre, him⟩ | ⟨hre, him⟩
  · rw [h1im] at him
    linarith
  · rw [h1re] at hre
    linarith
  · rw [h1im] at him
    linarith
  · rw [h1re] at hre
    norm_num at hre

/-- Membership in the rectangle, in coordinates. -/
private lemma mem_rect74 (B T : ℝ) (hB : 0 < B) (hT : 0 < T) {p : ℂ}
    (h : p ∈ Complex.Rectangle (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I)
      (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I)) :
    -B ≤ p.re ∧ p.re ≤ 2 ∧ -T ≤ p.im ∧ p.im ≤ T := by
  have e1 : (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I).re = -B := by simp
  have e2 : (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I).re = 2 := by simp
  have e3 : (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I).im = -T := by simp
  have e4 : (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I).im = T := by simp
  have hB2 : (-B : ℝ) ≤ 2 := by linarith
  have hT2 : (-T : ℝ) ≤ T := by linarith
  rw [Complex.Rectangle, e1, e2, e3, e4, Complex.mem_reProdIm, Set.uIcc_of_le hB2,
    Set.uIcc_of_le hT2, Set.mem_Icc, Set.mem_Icc] at h
  exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩

/-- Membership in the rectangle, in coordinates, in the other direction. -/
private lemma mem_rect74' (B T : ℝ) (hB : 0 < B) (hT : 0 < T) {p : ℂ}
    (h : -B ≤ p.re ∧ p.re ≤ 2 ∧ -T ≤ p.im ∧ p.im ≤ T) :
    p ∈ Complex.Rectangle (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I)
      (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I) := by
  have e1 : (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I).re = -B := by simp
  have e2 : (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I).re = 2 := by simp
  have e3 : (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I).im = -T := by simp
  have e4 : (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I).im = T := by simp
  have hB2 : (-B : ℝ) ≤ 2 := by linarith
  have hT2 : (-T : ℝ) ≤ T := by linarith
  rw [Complex.Rectangle, e1, e2, e3, e4, Complex.mem_reProdIm, Set.uIcc_of_le hB2,
    Set.uIcc_of_le hT2, Set.mem_Icc, Set.mem_Icc]
  exact ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩

/-- The residue of the weight at the pole `1` of the trivial character. -/
private lemma residue_at_one74 (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχp : χ.IsPrimitive) (h1 : χ = 1) (S : ℝ) (Ψ : ℝ → ℝ) (hS : 0 < S)
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ) (hcs : HasCompactSupport Ψ)
    (hsupp : tsupport Ψ ⊆ Set.Ioi S) :
    residue (fun z => -(logDeriv (DirichletCharacter.LFunction χ) z) * mellinR Ψ z) 1 =
      ∫ t in Set.Ioi (0 : ℝ), (Ψ t : ℂ) := by
  have hr1 : r = 1 := by
    have h := hχp
    rw [DirichletCharacter.isPrimitive_def, h1, DirichletCharacter.conductor_one] at h
    exact h.symm
  subst hr1
  have hG : (fun z => -(logDeriv (DirichletCharacter.LFunction χ) z) * mellinR Ψ z) =
      fun z => -(logDeriv riemannZeta z) * mellinR Ψ z := by
    rw [h1, DirichletCharacter.LFunction_modOne_eq]
  rw [hG]
  exact residue_eq_of_tendsto (weighted_pole_residue469 Ψ S hS hsm.continuous hcs hsupp)

/-- The residue of the weight at a zero of the `L`-function inside the rectangle. -/
private lemma residue_at_zero74 (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (S : ℝ) (Ψ : ℝ → ℝ) (hS : 0 < S) (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ)
    (hcs : HasCompactSupport Ψ) (hsupp : tsupport Ψ ⊆ Set.Ioi S) {ρ : ℂ}
    (hρ : ρ ≠ 1) :
    residue (fun z => -(logDeriv (DirichletCharacter.LFunction χ) z) * mellinR Ψ z) ρ =
      -((mult χ ρ : ℂ) * mellinR Ψ ρ) := by
  rw [residue_eq_of_tendsto
    (weighted_zero_residue469 Ψ S hS hsm.continuous hcs hsupp r χ ρ hρ)]
  ring

/-- The sum of the residues of the weight over the rectangle is the pole term minus the zero sum. -/
private lemma residue_sum74 (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχp : χ.IsPrimitive) (B T : ℝ) (hB : 0 < B) (hT : 0 < T) (S : ℝ) (Ψ : ℝ → ℝ)
    (hS : 1 ≤ S) (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ) (hcs : HasCompactSupport Ψ)
    (hsupp : tsupport Ψ ⊆ Set.Ioi S)
    (hvert : ∀ t : ℝ, |t| ≤ T →
      DirichletCharacter.LFunction χ (((-B : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0)
    (hhor : ∀ σ : ℝ, -B ≤ σ → σ ≤ 2 →
      DirichletCharacter.LFunction χ ((σ : ℂ) + (T : ℂ) * Complex.I) ≠ 0 ∧
      DirichletCharacter.LFunction χ ((σ : ℂ) - (T : ℂ) * Complex.I) ≠ 0) :
    sumResiduesIn (fun z => -(logDeriv (DirichletCharacter.LFunction χ) z) * mellinR Ψ z)
      (Complex.Rectangle (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I)
        (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I) ∩
        {s : ℂ | meromorphicOrderAt
          (fun z => -(logDeriv (DirichletCharacter.LFunction χ) z) * mellinR Ψ z) s < 0}) =
      (if χ = 1 then ∫ t in Set.Ioi (0 : ℝ), (Ψ t : ℂ) else 0) -
        (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ -B < ρ.re ∧ |ρ.im| ≤ T},
          (mult χ ρ : ℂ) * mellinR Ψ ρ) := by
  classical
  have hS0 : 0 < S := by linarith
  let G : ℂ → ℂ := fun s => -(logDeriv (DirichletCharacter.LFunction χ) s) * mellinR Ψ s
  let Rt : Set ℂ := Complex.Rectangle (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I)
    (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I)
  let Zs : Set ℂ := {ρ : ℂ | DirichletCharacter.LFunction χ ρ = 0 ∧ -B < ρ.re ∧ |ρ.im| ≤ T}
  let S2 : Set ℂ := Zs ∪ {1}
  set Sv : ℂ := (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ -B < ρ.re ∧ |ρ.im| ≤ T},
    (mult χ ρ : ℂ) * mellinR Ψ ρ) with hSv
  have hborder : ∀ s ∈ RectangleBorder (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I)
      (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I), DirichletCharacter.LFunction χ s ≠ 0 :=
    LF_ne_zero_border74 r χ B T hB hT hvert hhor
  have hzeros : (Rt ∩ DirichletCharacter.LFunction χ ⁻¹' {0}).Finite :=
    LF_zeros_rect_finite74 r χ hχp B T
  have hL1 : DirichletCharacter.LFunction χ 1 ≠ 0 := LF_one_ne_zero74 r χ hχp
  have hnotin : (1 : ℂ) ∉ Zs := fun h => hL1 h.1
  -- the zeros with real part less than one
  have hre_lt : ∀ ρ ∈ Zs, ρ.re < 1 := by
    intro ρ hρ
    by_contra hle
    push_neg at hle
    exact (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ
      (Or.inr (fun he => hL1 (by rw [he] at hρ; exact hρ.1))) hle) hρ.1
  have hZsub : Zs ⊆ Rt := by
    intro ρ hρ
    refine mem_rect74' B T hB hT ⟨le_of_lt hρ.2.1, by linarith [hre_lt ρ hρ],
      (abs_le.mp hρ.2.2).1, (abs_le.mp hρ.2.2).2⟩
  have hZfin : Zs.Finite := hzeros.subset (fun ρ hρ => ⟨hZsub hρ, hρ.1⟩)
  have hS2fin : S2.Finite := hZfin.union (Set.finite_singleton 1)
  have hS2sub : S2 ⊆ Rt := by
    intro s hs
    rcases hs with h | h
    · exact hZsub h
    · rw [Set.mem_singleton_iff] at h
      subst h
      have h1e : ((1 : ℂ)).re = 1 := by simp
      have h1i : ((1 : ℂ)).im = 0 := by simp
      refine mem_rect74' B T hB hT ?_
      rw [h1e, h1i]
      exact ⟨by linarith, by norm_num, by linarith, by linarith⟩
  have hRPsub : Rt ∩ {s : ℂ | meromorphicOrderAt G s < 0} ⊆ S2 := by
    intro s hs
    rcases G_order_neg74 r χ S Ψ hS0 hsm hcs hsupp hs.2 with h | ⟨h1, h1s⟩
    · have hm := mem_rect74 B T hB hT hs.1
      refine Or.inl ⟨h, ?_, abs_le.mpr ⟨hm.2.2.1, hm.2.2.2⟩⟩
      rcases lt_or_eq_of_le hm.1 with hlt | heq
      · exact hlt
      · exfalso
        have hbz : (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I).re = -B := by simp
        have hbz' : (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I).im = -T := by simp
        have hbw' : (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I).im = T := by simp
        have hbr : s ∈ RectangleBorder (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I)
            (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I) := by
          rw [RectangleBorder]
          refine Or.inl (Or.inl (Or.inr ?_))
          rw [Complex.mem_reProdIm]
          refine ⟨?_, ?_⟩
          · rw [Set.mem_singleton_iff, hbz]
            exact heq.symm
          · rw [hbz', hbw', Set.uIcc_of_le (by linarith : (-T : ℝ) ≤ T), Set.mem_Icc]
            exact ⟨hm.2.2.1, hm.2.2.2⟩
        exact hborder s hbr h
    · subst h1s
      exact Or.inr rfl
  have hseteq : Rt ∩ {s : ℂ | meromorphicOrderAt G s < 0} = S2 ∩ {s : ℂ | meromorphicOrderAt G s < 0} := by
    ext s
    constructor
    · intro hs; exact ⟨hRPsub hs, hs.2⟩
    · intro hs; exact ⟨hS2sub hs.1, hs.2⟩
  have hzero_out : ∀ s ∈ S2, s ∉ {s : ℂ | meromorphicOrderAt G s < 0} → residue G s = 0 := by
    intro s _ hsP
    exact residue_eq_zero_of_not_pole_of_meromorphicAt
      (G_meromorphicAt74 r χ S Ψ hS0 hsm hcs hsupp s) (not_lt.mp hsP)
  have hstep1 : sumResiduesIn G (Rt ∩ {s : ℂ | meromorphicOrderAt G s < 0}) = sumResiduesIn G S2 :=
    sumResiduesIn_inter_eq_of_set_eq hseteq hzero_out
  rw [hstep1]
  unfold sumResiduesIn
  -- the value of the residue at every point of `S2`
  let gg : ℂ → ℂ := fun s => if s = 1 then (if χ = 1 then ∫ t in Set.Ioi (0 : ℝ), (Ψ t : ℂ) else 0)
    else -((mult χ s : ℂ) * mellinR Ψ s)
  have hpt : ∀ s : ↥S2, residue G (s : ℂ) = gg (s : ℂ) := by
    intro s
    by_cases hs1 : (s : ℂ) = 1
    · rw [hs1]
      dsimp only [gg]
      rw [if_pos rfl]
      by_cases h1 : χ = 1
      · rw [if_pos h1]
        exact residue_at_one74 r χ hχp h1 S Ψ hS0 hsm hcs hsupp
      · rw [if_neg h1]
        refine residue_eq_zero_of_not_pole_of_meromorphicAt
          (G_meromorphicAt74 r χ S Ψ hS0 hsm hcs hsupp 1) ?_
        exact AnalyticAt.meromorphicOrderAt_nonneg
          (G_analyticAt74 r χ S Ψ hS0 hsm hcs hsupp
            (analyticAt_of_differentiable74 (DirichletCharacter.differentiable_LFunction h1) 1)
            (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl h1) le_rfl))
    · dsimp only [gg]
      rw [if_neg hs1]
      exact residue_at_zero74 r χ S Ψ hS0 hsm hcs hsupp hs1
  haveI hFinS2 : Fintype ↥S2 := hS2fin.fintype
  haveI hFinZ : Fintype {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ -B < ρ.re ∧ |ρ.im| ≤ T} := hZfin.fintype
  have hfirst : (∑' i : {x : ↥S2 // ((x : ℂ) ∈ Zs)}, gg ((i : ↥S2) : ℂ)) = ∑' i : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ -B < ρ.re ∧ |ρ.im| ≤ T}, gg (i : ℂ) := by
    let e1 : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ -B < ρ.re ∧ |ρ.im| ≤ T} ≃ {x : ↥S2 // ((x : ℂ) ∈ Zs)} :=
      { toFun := fun x => ⟨⟨(x : ℂ), Or.inl x.2⟩, x.2⟩
        invFun := fun y => ⟨(y.1 : ℂ), y.2⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl }
    exact (Equiv.tsum_eq e1 (fun x : {x : ↥S2 // ((x : ℂ) ∈ Zs)} => gg ((x.1 : ↥S2) : ℂ))).symm
  have hsub : Subsingleton {x : ↥S2 // ((x : ℂ) ∉ Zs)} :=
    ⟨fun a b => by
      have ha1 : ((a.1 : ↥S2) : ℂ) = 1 := by
        rcases a.1.2 with h | h
        · exact absurd h a.2
        · simpa using h
      have hb1 : ((b.1 : ↥S2) : ℂ) = 1 := by
        rcases b.1.2 with h | h
        · exact absurd h b.2
        · simpa using h
      exact Subtype.ext (Subtype.ext (by rw [ha1, hb1]))⟩
  have hsecond : (∑' i : {x : ↥S2 // ((x : ℂ) ∉ Zs)}, gg ((i : ↥S2) : ℂ)) = gg 1 := by
    let a0 : {x : ↥S2 // ((x : ℂ) ∉ Zs)} :=
      ⟨⟨1, by rw [show S2 = Zs ∪ {1} from rfl]; exact Or.inr rfl⟩, hnotin⟩
    have huniv : (Finset.univ : Finset {x : ↥S2 // ((x : ℂ) ∉ Zs)}) = {a0} := by
      ext b
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact hsub.elim b a0
    rw [tsum_fintype, huniv, Finset.sum_singleton]
  have hZsval : ∀ ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ -B < ρ.re ∧ |ρ.im| ≤ T}, gg (ρ : ℂ) = -((mult χ (ρ : ℂ) : ℂ) * mellinR Ψ (ρ : ℂ)) := by
    intro ρ
    have h1 : ((ρ : ℂ)) ≠ 1 := fun he => hnotin (he ▸ ρ.2)
    dsimp only [gg]
    rw [if_neg h1]
  have hSvval : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ -B < ρ.re ∧ |ρ.im| ≤ T},
      gg (ρ : ℂ)) = -Sv := by
    rw [tsum_congr hZsval, tsum_neg, ← hSv]
  haveI hinD : DecidablePred (fun x : ↥S2 => ((x : ℂ) ∈ Zs)) := fun x => Classical.propDecidable _
  have hsplit : (∑' s : ↥S2, gg (s : ℂ)) = (∑' s : {x : ↥S2 // ((x : ℂ) ∈ Zs)}, gg ((s : ↥S2) : ℂ)) +
      (∑' s : {x : ↥S2 // ((x : ℂ) ∉ Zs)}, gg ((s : ↥S2) : ℂ)) := by
    have h := Fintype.sum_subtype_add_sum_subtype (p := fun x : ↥S2 => ((x : ℂ) ∈ Zs))
      (fun x : ↥S2 => gg (x : ℂ))
    simp only [tsum_fintype] at h ⊢
    exact h.symm
  have hmain : (∑' s : ↥S2, residue G (s : ℂ)) =
      (if χ = 1 then ∫ t in Set.Ioi (0 : ℝ), (Ψ t : ℂ) else 0) - Sv := by
    calc (∑' s : ↥S2, residue G (s : ℂ))
        = ∑' s : ↥S2, gg (s : ℂ) := tsum_congr hpt
      _ = _ + _ := hsplit
      _ = (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ -B < ρ.re ∧ |ρ.im| ≤ T}, gg (ρ : ℂ)) + gg 1 := by rw [hfirst, hsecond]
      _ = (if χ = 1 then ∫ t in Set.Ioi (0 : ℝ), (Ψ t : ℂ) else 0) - Sv := by
          rw [hSvval]
          by_cases h1 : χ = 1
          · have hg : gg (1 : ℂ) = ∫ t in Set.Ioi (0 : ℝ), (Ψ t : ℂ) := by
              dsimp only [gg]
              rw [if_pos rfl, if_pos h1]
            rw [hg]
            simp only [if_pos h1]
            abel
          · have hg : gg (1 : ℂ) = 0 := by
              dsimp only [gg]
              rw [if_pos rfl, if_neg h1]
            rw [hg]
            simp only [if_neg h1]
            abel
  rw [hmain]
  by_cases h1 : χ = 1
  · simp only [if_pos h1]
  · simp only [if_neg h1]

/-- LEAF: P0029 page 27, display 7.12, the residue theorem on the rectangle. Class HARD.

With the same hypotheses as `leaf_contour_rectangle74`, the right edge `re s = 2`,
`|Im s| ≤ T`, divided by `2 π i`, equals the residues inside, the pole term at `s = 1`
minus the zeros with analytic multiplicity times the Mellin transform, plus the left
edge, plus `1 / (2 π i)` times the top edge minus the bottom edge, all for the function
`-L'/L(s) * mellinR Ψ s`.  This is Cauchy's residue theorem for a counterclockwise
rectangle; the residues are the proved local results `weighted_pole_residue469` and
`weighted_zero_residue469`. -/
theorem leaf_rectangle_residue74 (B T : ℝ) (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (S : ℝ) (Ψ : ℝ → ℝ) (hB : 0 < B) (hT : 0 < T)
    (hS : 1 ≤ S) (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ)
    (hcs : HasCompactSupport Ψ) (hsupp : tsupport Ψ ⊆ Set.Ioi S)
    (hχ : χ.IsPrimitive)
    (hvert : ∀ t : ℝ, |t| ≤ T →
      DirichletCharacter.LFunction χ (((-B : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0)
    (hhor : ∀ σ : ℝ, -B ≤ σ → σ ≤ 2 →
      DirichletCharacter.LFunction χ ((σ : ℂ) + (T : ℂ) * Complex.I) ≠ 0 ∧
      DirichletCharacter.LFunction χ ((σ : ℂ) - (T : ℂ) * Complex.I) ≠ 0) :
    (1 / (2 * Real.pi)) * (∫ t in (-T)..T,
        (-(logDeriv (DirichletCharacter.LFunction χ))) (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          mellinR Ψ (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
    (if χ = 1 then ∫ t in Set.Ioi (0 : ℝ), (Ψ t : ℂ) else 0) -
      (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ -B < ρ.re ∧ |ρ.im| ≤ T},
        (mult χ ρ : ℂ) * mellinR Ψ ρ) +
    ((1 / (2 * Real.pi)) * (∫ t in (-T)..T,
        (-(logDeriv (DirichletCharacter.LFunction χ))) (((-B : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          mellinR Ψ (((-B : ℝ) : ℂ) + (t : ℂ) * Complex.I)) +
      (1 / (2 * Real.pi * Complex.I)) * (∫ σ in (-B)..(2 : ℝ),
        ((-(logDeriv (DirichletCharacter.LFunction χ))) ((σ : ℂ) + (T : ℂ) * Complex.I) *
            mellinR Ψ ((σ : ℂ) + (T : ℂ) * Complex.I) -
          (-(logDeriv (DirichletCharacter.LFunction χ))) ((σ : ℂ) - (T : ℂ) * Complex.I) *
            mellinR Ψ ((σ : ℂ) - (T : ℂ) * Complex.I)))) := by
  have hS0 : 0 < S := by linarith
  have hborder : ∀ s ∈ RectangleBorder (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I)
      (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I),
      DirichletCharacter.LFunction χ s ≠ 0 :=
    LF_ne_zero_border74 r χ B T hB hT hvert hhor
  have hzle : (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I).re ≤
      (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I).re := by
    have e1 : (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I).re = -B := by simp
    have e2 : (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I).re = 2 := by simp
    rw [e1, e2]; linarith
  have hzile : (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I).im ≤
      (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I).im := by
    have e1 : (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I).im = -T := by simp
    have e2 : (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I).im = T := by simp
    rw [e1, e2]; linarith
  have hone : (1 : ℂ) ∉ RectangleBorder (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I)
      (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I) := one_not_mem_border74 B T hB hT
  have hcontG : ContinuousOn
      (fun s => -(logDeriv (DirichletCharacter.LFunction χ) s) * mellinR Ψ s)
      (RectangleBorder (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I)
        (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I)) := by
    intro s hs
    have hs1 : s ≠ 1 := fun he => hone (he ▸ hs)
    have hLa : AnalyticAt ℂ (DirichletCharacter.LFunction χ) s :=
      LF_analyticOn74 r χ s (by simpa using hs1)
    exact (G_analyticAt74 r χ S Ψ hS0 hsm hcs hsupp hLa (hborder s hs)).continuousAt.continuousWithinAt
  have hmapsb : Set.MapsTo (fun x : ℝ => (x : ℂ) - (T : ℂ) * Complex.I) (Set.uIcc (-B) 2)
      (RectangleBorder (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I)
        (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I)) := by
    intro x hx
    have e1 : (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I).re = -B := by simp
    have e2 : (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I).re = 2 := by simp
    have e3 : (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I).im = -T := by simp
    rw [RectangleBorder]
    refine Or.inl (Or.inl (Or.inl ?_))
    rw [Complex.mem_reProdIm]
    refine ⟨?_, ?_⟩
    · rw [e1, e2, Set.uIcc_of_le (by linarith : (-B : ℝ) ≤ 2), Set.mem_Icc]
      rw [Set.uIcc_of_le (by linarith : (-B : ℝ) ≤ 2)] at hx
      simpa using Set.mem_Icc.mp hx
    · rw [Set.mem_singleton_iff, e3]
      simp
  have hmapst : Set.MapsTo (fun x : ℝ => (x : ℂ) + (T : ℂ) * Complex.I) (Set.uIcc (-B) 2)
      (RectangleBorder (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I)
        (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I)) := by
    intro x hx
    have e1 : (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I).re = -B := by simp
    have e2 : (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I).re = 2 := by simp
    have e4 : (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I).im = T := by simp
    rw [RectangleBorder]
    refine Or.inl (Or.inr ?_)
    rw [Complex.mem_reProdIm]
    refine ⟨?_, ?_⟩
    · rw [e1, e2, Set.uIcc_of_le (by linarith : (-B : ℝ) ≤ 2), Set.mem_Icc]
      rw [Set.uIcc_of_le (by linarith : (-B : ℝ) ≤ 2)] at hx
      simpa using Set.mem_Icc.mp hx
    · rw [Set.mem_singleton_iff, e4]
      simp
  have hbot : IntervalIntegrable
      (fun x : ℝ => -(logDeriv (DirichletCharacter.LFunction χ) ((x : ℂ) - (T : ℂ) * Complex.I)) *
        mellinR Ψ ((x : ℂ) - (T : ℂ) * Complex.I)) volume (-B) 2 :=
    (hcontG.comp (by fun_prop) hmapsb).intervalIntegrable
  have htop : IntervalIntegrable
      (fun x : ℝ => -(logDeriv (DirichletCharacter.LFunction χ) ((x : ℂ) + (T : ℂ) * Complex.I)) *
        mellinR Ψ ((x : ℂ) + (T : ℂ) * Complex.I)) volume (-B) 2 :=
    (hcontG.comp (by fun_prop) hmapst).intervalIntegrable
  have hdisj : Disjoint (RectangleBorder (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I)
      (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I))
      {s : ℂ | meromorphicOrderAt
        (fun z => -(logDeriv (DirichletCharacter.LFunction χ) z) * mellinR Ψ z) s < 0} := by
    rw [Set.disjoint_left]
    intro s hsB hneg
    rcases G_order_neg74 r χ S Ψ hS0 hsm hcs hsupp hneg with h | ⟨-, h1s⟩
    · exact hborder s hsB h
    · exact hone (h1s ▸ hsB)
  have hres : RectangleIntegral'
      (fun s => -(logDeriv (DirichletCharacter.LFunction χ) s) * mellinR Ψ s)
      (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I) (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I) =
      (if χ = 1 then ∫ t in Set.Ioi (0 : ℝ), (Ψ t : ℂ) else 0) -
        (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ -B < ρ.re ∧ |ρ.im| ≤ T},
          (mult χ ρ : ℂ) * mellinR Ψ ρ) := by
    rw [RectangleIntegral'_eq_sumResiduesIn (f := fun s =>
      -(logDeriv (DirichletCharacter.LFunction χ) s) * mellinR Ψ s) hzle hzile
      (G_meromorphicOn74 r χ S Ψ hS0 hsm hcs hsupp B T) hdisj
      (G_poles_rect_finite74 r χ hχ S Ψ hS0 hsm hcs hsupp B T)
      (G_simplePoles74 r χ hχ S Ψ hS0 hsm hcs hsupp B T)]
    exact residue_sum74 r χ hχ B T hB hT S Ψ hS hsm hcs hsupp hvert hhor
  have hedge : RectangleIntegral'
      (fun s => -(logDeriv (DirichletCharacter.LFunction χ) s) * mellinR Ψ s)
      (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I) (((2 : ℝ) : ℂ) + (T : ℂ) * Complex.I) =
      (1 / (2 * Real.pi) : ℂ) * (∫ t in (-T)..T,
        (-(logDeriv (DirichletCharacter.LFunction χ) ((2 : ℝ) + (t : ℝ) * Complex.I))) *
          mellinR Ψ ((2 : ℝ) + (t : ℝ) * Complex.I)) -
      (1 / (2 * Real.pi) : ℂ) * (∫ t in (-T)..T,
        (-(logDeriv (DirichletCharacter.LFunction χ) ((-B : ℝ) + (t : ℝ) * Complex.I))) *
          mellinR Ψ ((-B : ℝ) + (t : ℝ) * Complex.I)) -
      (1 / (2 * Real.pi * Complex.I)) * (∫ σ in (-B)..(2 : ℝ),
        ((-(logDeriv (DirichletCharacter.LFunction χ) ((σ : ℝ) + (T : ℝ) * Complex.I))) *
            mellinR Ψ ((σ : ℝ) + (T : ℝ) * Complex.I) -
          (-(logDeriv (DirichletCharacter.LFunction χ) ((σ : ℝ) - (T : ℝ) * Complex.I))) *
            mellinR Ψ ((σ : ℝ) - (T : ℝ) * Complex.I))) := by
    rw [corner74 B T |>.1, corner74 B T |>.2]
    exact rectIntegralP_edges74 (fun s =>
      -(logDeriv (DirichletCharacter.LFunction χ) s) * mellinR Ψ s) B T hbot htop
  rw [hres] at hedge
  simp only [Pi.neg_apply] at hedge ⊢
  rw [hedge]
  ring


/-- On the line `re s = 2` the logarithmic derivative of a Dirichlet L-function is bounded
by the convergent series of `Λ(n) / n ^ 2`. Standard, used for display 7.12, P0029 page 27. -/
theorem logDeriv_right_bound74 (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) :
    ∃ K : ℝ, ∀ t : ℝ, ‖-(logDeriv (DirichletCharacter.LFunction χ)
        (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤ K := by
  have hsum : Summable (fun n => ‖LSeries.term (fun n => (vonMangoldt n : ℂ)) 2 n‖) :=
    summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := 2) (by norm_num))
  refine ⟨∑' n, ‖LSeries.term (fun n => (vonMangoldt n : ℂ)) 2 n‖, fun t => ?_⟩
  have hs : 1 < (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I).re := by simp
  rw [← logDeriv_dirichlet_series469 r χ _ hs]
  apply tsum_of_norm_bounded hsum.hasSum
  intro n
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  · rw [LSeries.term_of_ne_zero hn.ne', norm_div, norm_div, norm_mul,
      Complex.norm_natCast_cpow_of_pos hn, Complex.norm_natCast_cpow_of_pos hn]
    have hχ : ‖χ n‖ ≤ 1 := DirichletCharacter.norm_le_one χ n
    have hre : (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I).re = (2 : ℂ).re := by simp
    rw [hre]
    have hpos : 0 < (n : ℝ) ^ (2 : ℂ).re := by positivity
    gcongr
    calc ‖(vonMangoldt n : ℂ)‖ * ‖χ n‖ ≤ ‖(vonMangoldt n : ℂ)‖ * 1 :=
          mul_le_mul_of_nonneg_left hχ (norm_nonneg _)
      _ = _ := mul_one _


/-- P0029 page 27, display 7.12, the split of the line `re s = 2` at height `T`.

The function `-L'/L(2 + it) * mellinR Ψ (2 + it)` is integrable on the real line,
because `-L'/L` is bounded there by `logDeriv_right_bound74` and the Mellin transform of a
smooth compactly supported kernel is integrable on vertical lines,
`mellinR_vertical_integrable469`; so its integral over the line is the integral over
`[-T, T]` plus the integral over `|t| > T`. PROVED. -/
theorem leaf_right_line_split74 (T : ℝ) (hT : 0 < T) (r : ℕ) [NeZero r]
    (χ : DirichletCharacter ℂ r)
    (S : ℝ) (Ψ : ℝ → ℝ) (hS : 1 ≤ S) (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ)
    (hcs : HasCompactSupport Ψ) (hsupp : tsupport Ψ ⊆ Set.Ioi S) :
    (∫ t : ℝ, -(logDeriv (DirichletCharacter.LFunction χ)
        (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
        mellinR Ψ (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      (∫ t in (-T)..T,
        (-(logDeriv (DirichletCharacter.LFunction χ))) (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          mellinR Ψ (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) +
      (∫ t in {t : ℝ | T < |t|},
        (-(logDeriv (DirichletCharacter.LFunction χ))) (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          mellinR Ψ (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
  have hS0 : 0 < S := by linarith
  have hL : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) ({1}ᶜ : Set ℂ) := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_compl_singleton
    intro z hz
    exact (DirichletCharacter.differentiableAt_LFunction χ z (Or.inl (by simpa using hz))).differentiableWithinAt
  have hline : Continuous (fun t : ℝ => ((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
  have hmaps : ∀ t : ℝ, ((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I ∈ ({1}ᶜ : Set ℂ) := by
    intro t h
    have := congrArg Complex.re (Set.mem_singleton_iff.mp h)
    simp at this
  have hne : ∀ t : ℝ, DirichletCharacter.LFunction χ (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro t
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr (hmaps t)) (by simp)
  have hg : Continuous (fun t : ℝ => -(logDeriv (DirichletCharacter.LFunction χ)
      (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) := by
    have h1 : Continuous (fun t : ℝ => deriv (DirichletCharacter.LFunction χ)
        (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
      hL.deriv.continuousOn.comp_continuous hline hmaps
    have h2 : Continuous (fun t : ℝ => DirichletCharacter.LFunction χ
        (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
      hL.continuousOn.comp_continuous hline hmaps
    simp only [logDeriv_apply]
    exact (h1.div h2 hne).neg
  obtain ⟨K, hK⟩ := logDeriv_right_bound74 r χ
  have hm : Integrable (fun t : ℝ => mellinR Ψ (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
    mellinR_vertical_integrable469 Ψ S hS0 hsm hcs hsupp 2
  have hF : Integrable (fun t : ℝ => -(logDeriv (DirichletCharacter.LFunction χ)
      (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
      mellinR Ψ (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
    hm.bdd_mul hg.aestronglyMeasurable (Filter.Eventually.of_forall hK)
  have hset : ({t : ℝ | T < |t|} : Set ℝ) = (Set.Icc (-T) T)ᶜ := by
    ext t
    rw [Set.mem_compl_iff, Set.mem_Icc, ← abs_le, not_le]
    rfl
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc, hset]
  simp only [Pi.neg_apply]
  exact (integral_add_compl measurableSet_Icc hF).symm

end LeanLab.BhowmikGrimmelt2026

#print axioms LeanLab.BhowmikGrimmelt2026.logDeriv_right_bound74
#print axioms LeanLab.BhowmikGrimmelt2026.leaf_right_line_split74

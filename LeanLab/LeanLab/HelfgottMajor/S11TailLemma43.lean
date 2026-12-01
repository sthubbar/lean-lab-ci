import LeanLab.HelfgottMajor.S11TailSplit
import LeanLab.HelfgottMajor.S11TailSmallProofs
import LeanLab.HelfgottMajor.TailOneSided1129

/-!
S11 second pass on the tail unit, built on S11TailSplit, branch tail-split. Split of the MEDIUM
LEAF `S11TailSplit.lemma_4_3_small_env`, P0014 Lemma 4.3, page 38, displays 4.26 to 4.28,
for the decreasing majorant of display 3.3, both half planes, boundary term kept.

* PROVED `lower_to_upper`: the zeros of L of s and chi with ordinate below -T are, by complex
  conjugation, the zeros of L of s and chi inverse with ordinate above T, with the same
  multiplicity, ZeroCount1623.LFunction_inv_conj and ZeroCount1623.mult_inv_conj.
* LEAF `one_sided_small_env`: Lemma 4.3 on ONE half plane, against the one sided book count of
  ZeroCount1623, with the boundary term 2 f(T) E(T) kept.
* PROVED `lemma_4_3_small_env_S11`, the exact statement of `lemma_4_3_small_env`, from the leaf
  applied to chi and to chi inverse, which is primitive by Mathlib `conductor_inv`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S11TailLemma43
open Real LeanLab.HelfgottArcs ComplexConjugate
open LeanLab.HelfgottMajor.SplitGaussian123 LeanLab.HelfgottMajor.S11TailSplit

/-- Zeros of L of s and chi in the open strip with ordinate above T, one half plane of the left
side of display 4.24, P0014 page 37. -/
abbrev UpIdx {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : Type :=
  {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im}

/-- LEAF: P0014 Lemma 4.3, page 38, displays 4.26 to 4.28, on one half plane, for the decreasing
function f = `smallEnv delta` of display 3.3, with the boundary term 2 f(T) E(T) kept. MEDIUM.
Route: partial summation against N(t) = ZeroCount1623.bookCount chi t, which is within
E = bookError of M = bookMain by ZeroCount1623.book_zero_count for t at least 1. The sum over
(T, X] is f(X) N(X) - f(T) N(T) + the integral of N times -f'; bounding N above by M + E and
N(T) below by M(T) - E(T) gives at most 2 f(T) E(T) plus the integral of f (M' + E'), and
M' + E' = log(q t / 2 pi) / 2 pi + 0.15 / t is at most countDensity q t. f(X) N(X) tends to 0,
and smallEnv is decreasing for t at least 1. -/
theorem one_sided_small_env {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    Summable (fun ρ : UpIdx χ T => (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ ρ.val.im) ∧
    (∑' ρ : UpIdx χ T, (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ ρ.val.im) ≤
      (∫ t in Set.Ioi T, smallEnv δ t * TailIntegral123.countDensity q t) +
        2 * smallEnv δ T * ZeroCount1623.bookError q T := by
  classical
  have hT1 : (1 : ℝ) ≤ T := by
    have h := (le_max_right (4 * π ^ 2 * |δ|) 100).trans hT
    linarith
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hB : MainHyps123.BookZeroCount := fun _ _ χ' hχ' _ hT' =>
    ZeroCount1623.book_zero_count χ' hχ' hT'
  set U : ℝ → ℝ := fun t =>
    (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) +
      (ZeroCount1623.bookError q t + ZeroCount1623.bookError q T) with hUdef
  obtain ⟨hgint, hGT⟩ := S11TailSmallProofs.smallEnv_eq_integral δ hT1
  obtain ⟨hI1, hE1⟩ := S11TailSmallProofs.small_ibp_main q δ hT1
  obtain ⟨hI2, hE2⟩ := S11TailSmallProofs.small_ibp_error q δ hT1
  have hIBP : IntegrableOn (fun t => S11TailSmallLayer.smallEnvDeriv δ t * U t)
      (Set.Ioi T) ∧
      (∫ t in Set.Ioi T, S11TailSmallLayer.smallEnvDeriv δ t * U t) =
        (∫ t in Set.Ioi T, smallEnv δ t * Prep1121TailRepair.mainDensity q t) +
          (∫ t in Set.Ioi T, smallEnv δ t * (0.15 / t)) +
            2 * (smallEnv δ T * ZeroCount1623.bookError q T) := by
    rw [hUdef]
    have hC : IntegrableOn
        (fun t => ZeroCount1623.bookError q T * S11TailSmallLayer.smallEnvDeriv δ t)
        (Set.Ioi T) := hgint.const_mul _
    have heq : (fun t => S11TailSmallLayer.smallEnvDeriv δ t *
        ((ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) +
          (ZeroCount1623.bookError q t + ZeroCount1623.bookError q T))) =
        fun t => (S11TailSmallLayer.smallEnvDeriv δ t *
            (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) +
          S11TailSmallLayer.smallEnvDeriv δ t * ZeroCount1623.bookError q t) +
            ZeroCount1623.bookError q T * S11TailSmallLayer.smallEnvDeriv δ t := by
      funext t
      ring
    rw [heq]
    have hAB : IntegrableOn (fun t => S11TailSmallLayer.smallEnvDeriv δ t *
        (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) +
          S11TailSmallLayer.smallEnvDeriv δ t * ZeroCount1623.bookError q t)
        (Set.Ioi T) := hI1.add hI2
    refine ⟨hAB.add hC, ?_⟩
    rw [integral_add hAB hC, integral_add hI1 hI2, integral_const_mul, ← hGT, hE1, hE2]
    ring
  obtain ⟨hgU, hint⟩ := hIBP
  set c : TailIdx χ T → ℝ := fun ρ =>
    if 0 < ρ.val.im then (ZeroCount1623.mult χ ρ.val : ℝ) else 0 with hc
  have hc0 : ∀ ρ, 0 ≤ c ρ := by
    intro ρ
    simp only [hc]
    split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl
  have hUup : ∀ (S : Finset (TailIdx χ T)) (t : ℝ), T < t →
      ∑ ρ ∈ S, (if |ρ.val.im| < t then c ρ else 0) ≤ U t := by
    intro S t ht
    have h0 := TailOneSided1129.upper_count_le χ hT0 ht S
    have h1 := abs_le.mp (hB q χ hχ (hT1.trans ht.le))
    have h2 := abs_le.mp (hB q χ hχ hT1)
    simp only [hc, hUdef]
    linarith [h1.1, h1.2, h2.1, h2.2]
  obtain ⟨hsum, hle⟩ := TailOneSided1129.weighted_layer_cake χ T c hc0
    (S11TailSmallLayer.smallEnvDeriv δ) U
    (fun t ht => S11TailSmallLayer.smallEnvDeriv_nonneg δ (hT1.trans ht.le))
    hgint hUup hgU
  have hpt : ∀ ρ : TailIdx χ T, c ρ * smallEnv δ |ρ.val.im| =
      c ρ * ∫ t in Set.Ioi |ρ.val.im|, S11TailSmallLayer.smallEnvDeriv δ t := by
    intro ρ
    have h1 : (1 : ℝ) ≤ |ρ.val.im| := by linarith [ρ.property.2.2.2]
    rw [(S11TailSmallProofs.smallEnv_eq_integral δ h1).2]
  have hfun : (fun ρ : TailIdx χ T => c ρ * smallEnv δ |ρ.val.im|) =
      fun ρ : TailIdx χ T =>
        c ρ * ∫ t in Set.Ioi |ρ.val.im|, S11TailSmallLayer.smallEnvDeriv δ t := funext hpt
  let F : TailIdx χ T → ℝ := fun ρ => c ρ * smallEnv δ |ρ.val.im|
  have hsumF : Summable F := by
    unfold F
    rw [hfun]
    exact hsum
  have hboundF : (∑' ρ : TailIdx χ T, F ρ) ≤
      (∫ t in Set.Ioi T, smallEnv δ t * TailIntegral123.countDensity q t) +
        2 * smallEnv δ T * ZeroCount1623.bookError q T := by
    have hdens := S11TailSmallProofs.small_density_le q δ hT1
    unfold F
    rw [hfun, hint]
    linarith
  let e : UpIdx χ T ≃ {ρ : TailIdx χ T // 0 < ρ.val.im} :=
    { toFun := fun ρ =>
        ⟨⟨ρ.val, ρ.property.1, ρ.property.2.1, ρ.property.2.2.1, by
          rw [abs_of_pos (hT0.trans_lt ρ.property.2.2.2)]
          exact ρ.property.2.2.2⟩, hT0.trans_lt ρ.property.2.2.2⟩
      invFun := fun ρ =>
        ⟨ρ.val.val, ρ.val.property.1, ρ.val.property.2.1, ρ.val.property.2.2.1, by
          have h := ρ.val.property.2.2.2
          rwa [abs_of_pos ρ.property] at h⟩
      left_inv := by intro ρ; ext; rfl
      right_inv := by intro ρ; ext; rfl }
  have hsupp : Function.support F ⊆ {ρ : TailIdx χ T | 0 < ρ.val.im} := by
    intro ρ hρ
    simp only [Function.mem_support] at hρ
    simp only [Set.mem_setOf_eq]
    by_contra hnot
    apply hρ
    have him : ρ.val.im ≤ 0 := le_of_not_gt hnot
    simp [F, hc, him]
  have hpos : (∑' ρ : {ρ : TailIdx χ T // 0 < ρ.val.im}, F ρ.val) =
      ∑' ρ : TailIdx χ T, F ρ :=
    (tsum_subtype_eq_of_support_subset hsupp).symm
  have hsumPos : Summable (fun ρ : {ρ : TailIdx χ T // 0 < ρ.val.im} => F ρ.val) :=
    hsumF.subtype _
  have heval : ∀ ρ : UpIdx χ T, F (e ρ).val =
      (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ ρ.val.im := by
    intro ρ
    have him : 0 < ρ.val.im := hT0.trans_lt ρ.property.2.2.2
    simp [F, c, e, him, abs_of_pos him]
  have hsumUp : Summable (fun ρ : UpIdx χ T =>
      (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ ρ.val.im) :=
    (e.summable_iff.mpr hsumPos).congr heval
  refine ⟨hsumUp, ?_⟩
  calc
    (∑' ρ : UpIdx χ T, (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ ρ.val.im) =
        ∑' ρ : UpIdx χ T, F (e ρ).val := tsum_congr (fun ρ => (heval ρ).symm)
    _ = ∑' ρ : {ρ : TailIdx χ T // 0 < ρ.val.im}, F ρ.val := e.tsum_eq _
    _ = ∑' ρ : TailIdx χ T, F ρ := hpos
    _ ≤ _ := hboundF

/-- The two half planes of the tail index set, P0014 page 41. -/
def upSet {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : Set ℂ :=
  {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im}

/-- The lower half plane of the tail index set, P0014 page 41. -/
def downSet {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : Set ℂ :=
  {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ ρ.im < -T}

lemma ne_one_of_re_lt {ρ : ℂ} (h : ρ.re < 1) : ρ ≠ 1 := by
  intro h1; rw [h1] at h; simp at h

/-- PROVED. Conjugation maps the lower half plane zeros of chi onto the upper half plane zeros
of chi inverse, P0014 page 41, the reflection behind display 4.33. -/
def conjEquiv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) :
    downSet χ T ≃ upSet χ⁻¹ T where
  toFun ρ := ⟨conj ρ.val, by
    obtain ⟨h0, h1, h2, h3⟩ := ρ.property
    refine ⟨?_, by simpa using h1, by simpa using h2, by simp; linarith⟩
    rw [ZeroCount1623.LFunction_inv_conj χ (ne_one_of_re_lt h2), h0, map_zero]⟩
  invFun ρ := ⟨conj ρ.val, by
    obtain ⟨h0, h1, h2, h3⟩ := ρ.property
    have h2' : (conj ρ.val).re < 1 := by simpa using h2
    refine ⟨?_, by simpa using h1, h2', by simp; linarith⟩
    have h := ZeroCount1623.LFunction_inv_conj χ (ne_one_of_re_lt h2')
    rw [Complex.conj_conj, h0] at h
    exact (map_eq_zero _).mp h.symm⟩
  left_inv ρ := by ext1; simp
  right_inv ρ := by ext1; simp

/-- PROVED. The lower half plane sum for chi is the upper half plane sum for chi inverse, with
the same multiplicities, ZeroCount1623.mult_inv_conj, and the same absolute ordinates. -/
theorem lower_to_upper {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T : ℝ} (hT0 : 0 ≤ T)
    (f : ℝ → ℝ) (a : ℝ)
    (h : HasSum (fun ρ : UpIdx χ⁻¹ T => (ZeroCount1623.mult χ⁻¹ ρ.val : ℝ) * f ρ.val.im) a) :
    HasSum (fun ρ : downSet χ T => (ZeroCount1623.mult χ ρ.val : ℝ) * f |ρ.val.im|) a := by
  have h' : HasSum (fun ρ : upSet χ⁻¹ T => (ZeroCount1623.mult χ⁻¹ ρ.val : ℝ) * f ρ.val.im) a :=
    h
  rw [← (conjEquiv χ T).hasSum_iff] at h'
  convert h' using 1
  funext ρ
  obtain ⟨_, _, h2, h3⟩ := ρ.property
  simp only [Function.comp_apply, conjEquiv, Equiv.coe_fn_mk]
  rw [ZeroCount1623.mult_inv_conj χ (ne_one_of_re_lt h2), Complex.conj_im,
    abs_of_neg (by linarith)]

/-- PROVED from the LEAF `one_sided_small_env`, applied to chi and to chi inverse. The exact
statement of `S11TailSplit.lemma_4_3_small_env`: P0014 Lemma 4.3, page 38, both half planes. -/
theorem lemma_4_3_small_env_S11 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    Summable (fun ρ : TailIdx χ T =>
      (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ |ρ.val.im|) ∧
    (∑' ρ : TailIdx χ T, (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ |ρ.val.im|) ≤
      smallBound q δ T := by
  have hT0 : 0 ≤ T := le_trans (by norm_num) ((le_max_right _ _).trans hT)
  have hχ' : χ⁻¹.IsPrimitive := by
    simpa only [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv] using hχ
  obtain ⟨hs1, hb1⟩ := one_sided_small_env χ hχ δ T hT
  obtain ⟨hs2, hb2⟩ := one_sided_small_env χ⁻¹ hχ' δ T hT
  set F : ℂ → ℝ := fun ρ => (ZeroCount1623.mult χ ρ : ℝ) * smallEnv δ |ρ.im| with hF
  have hup : HasSum (F ∘ ((↑) : upSet χ T → ℂ))
      (∑' ρ : UpIdx χ T, (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ ρ.val.im) := by
    have h : HasSum (fun ρ : upSet χ T => (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ ρ.val.im)
        _ := hs1.hasSum
    convert h using 1
    funext ρ
    obtain ⟨_, _, _, h3⟩ := ρ.property
    simp only [Function.comp_apply, hF, abs_of_pos (show (0 : ℝ) < (ρ : ℂ).im by linarith)]
  have hdown : HasSum (F ∘ ((↑) : downSet χ T → ℂ))
      (∑' ρ : UpIdx χ⁻¹ T, (ZeroCount1623.mult χ⁻¹ ρ.val : ℝ) * smallEnv δ ρ.val.im) :=
    lower_to_upper χ hT0 (smallEnv δ) _ hs2.hasSum
  have hdisj : Disjoint (upSet χ T) (downSet χ T) := by
    rw [Set.disjoint_left]
    intro ρ h1 h2
    have := h1.2.2.2; have := h2.2.2.2; linarith
  have hU := hup.add_disjoint hdisj hdown
  let e : TailIdx χ T ≃ ↑(upSet χ T ∪ downSet χ T) :=
    Equiv.subtypeEquivRight (fun ρ => by
      simp only [Set.mem_union, upSet, downSet, Set.mem_ofPred_eq, lt_abs]
      constructor
      · rintro ⟨h0, h1, h2, h3 | h3⟩
        · exact Or.inl ⟨h0, h1, h2, h3⟩
        · exact Or.inr ⟨h0, h1, h2, by linarith⟩
      · rintro (⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩)
        · exact ⟨h0, h1, h2, Or.inl h3⟩
        · exact ⟨h0, h1, h2, Or.inr (by linarith)⟩)
  have hT' : HasSum (fun ρ : TailIdx χ T => F ρ.val)
      ((∑' ρ : UpIdx χ T, (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ ρ.val.im) +
        ∑' ρ : UpIdx χ⁻¹ T, (ZeroCount1623.mult χ⁻¹ ρ.val : ℝ) * smallEnv δ ρ.val.im) := by
    rw [← e.hasSum_iff] at hU
    exact hU
  refine ⟨hT'.summable, ?_⟩
  rw [hT'.tsum_eq]
  unfold smallBound
  linarith

example : type_of% @lemma_4_3_small_env = type_of% @lemma_4_3_small_env_S11 := rfl

#print axioms conjEquiv
#print axioms lower_to_upper
#print axioms lemma_4_3_small_env_S11

end LeanLab.HelfgottMajor.S11TailLemma43

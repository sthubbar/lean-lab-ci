/-
P0068 Zhan 1991, Theorem 2, split into cited LEAF steps. Burst 20261122.
Source: papers/Zhan1991.pdf, journal pages 261 to 269, pdf pages 3 to 11, read from page images
rendered at 110 and 220 dpi. Every LEAF below is a step of Zhan's proof, with page and display.
AI-written Lean code, Claude. Checked only by the Lean kernel. Binary Goldbach is OPEN.

Readings: `≪` is `∃ K N₀, ∀ N ≥ N₀, ‖·‖ ≤ K · bound`; `L = log N`; `χ₀` is `1` in
`DirichletCharacter ℂ q`. Constants `c₁, c₂, c₃` are chosen in the order the paper chooses them:
`c₁` large, then `c₂` large in terms of `c₁` and `B`, then `c₃` large; this is the order behind
"we may take c₂ ≥ c₁ + 1", "c₂ ≥ 2B + 1" and "if c₃ is sufficiently large", pages 263 to 269.
-/
import LeanLab.Zhan1991.Theorems235
import LeanLab.PNTPort.Vinogradov.Final
import LeanLab.PNTPort.ExplicitPsi1.Residues
import LeanLab.BHP1997.SPLIT_leaf_521_mvt
import LeanLab.BHP1997.Decomp530a
import LeanLab.BHP1997.DecompC165a

namespace LeanLab.Zhan1991
open Finset Real
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

noncomputable section

/-! ### Definitions, each cited -/

/-- The twisted sum of display (3.1), page 263: `Σ_{N-A<n≤N} Λ(n) χ(n) e(nλ)`. -/
def Schi {q : ℕ} (χ : DirichletCharacter ℂ q) (lam : ℝ) (N : ℕ) (A : ℝ) : ℂ :=
  ∑ n ∈ shortWin N A, (Λ n : ℂ) * χ n * ee (n * lam)

/-- Estimate (1.3), `S(α; N, A) ≪ A L^{-B}`, with fixed constants `c₁, c₂, K, N₀`, under the
hypotheses of Theorem 2, page 260, on the range `lo N ≤ A ≤ hi N`. -/
def Est13 (B c1 c2 K N₀ : ℝ) (lo hi : ℕ → ℝ) : Prop :=
  ∀ (N : ℕ) (A α lam : ℝ) (a : ℤ) (q : ℕ), N₀ ≤ N → lo N ≤ A → A ≤ hi N →
    Cond12 α (A ^ 2 / N * Real.log N ^ (-c1)) a q lam → Real.log N ^ c2 ≤ q →
    ‖Sexp α N A‖ ≤ K * A * Real.log N ^ (-B)

/-- The hypotheses of Theorem 2, page 260, after the reduction to `A ≤ N^{2/3}` of pages 262
and 263, with `α` replaced by its data `q, λ`: `N^{3/5} L^{c₃} ≤ A ≤ N^{2/3}`,
`L^{c₂} ≤ q ≤ τ`, `|λ| ≤ 1/(qτ)`, `τ = A² N⁻¹ L^{-c₁}`, condition (1.2). -/
def Hyp2 (c1 c2 c3 : ℝ) (N : ℕ) (A lam : ℝ) (q : ℕ) : Prop :=
  (N : ℝ) ^ (3 / 5 : ℝ) * Real.log N ^ c3 ≤ A ∧ A ≤ (N : ℝ) ^ (2 / 3 : ℝ) ∧ 1 ≤ q ∧
    Real.log N ^ c2 ≤ q ∧ (q : ℝ) ≤ A ^ 2 / N * Real.log N ^ (-c1) ∧
    |lam| ≤ 1 / (q * (A ^ 2 / N * Real.log N ^ (-c1)))

/-- `M_X(s) = Σ_{n≤X} μ(n) n^{-s}` of the Heath-Brown identity, page 263, as an arithmetic
function. -/
def muTrunc (X : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if (n : ℝ) ≤ X then (μ n : ℝ) else 0, by simp⟩

/-- The coefficients `a_j(n)` of page 263: `log n` for `j = 1`, `1` for `1 < j ≤ 10`,
`μ(n)` for `10 < j ≤ 20`. -/
def aj (j n : ℕ) : ℂ :=
  if j = 1 then (Real.log n : ℂ) else if j ≤ 10 then 1 else (μ n : ℂ)

/-- The dyadic range `I_j = (N_j, 2N_j]` of display (3.5), page 264, cut to positive integers. -/
def dyad (x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun n => x < n)

/-- `f_j(s, χ) = Σ_{n ∈ I_j} a_j(n) χ(n) n^{-s}`, display (3.6), page 264. -/
def fj {q : ℕ} (j : ℕ) (x : ℝ) (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∑ n ∈ dyad x, aj j n * χ n * (n : ℂ) ^ (-s)

/-- `F(s, χ) = Π_{j=1}^{20} f_j(s, χ)`, display (3.6), page 264; `Nv j` is `N_{j+1}`. -/
def Fprod {q : ℕ} (Nv : Fin 20 → ℝ) (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∏ j : Fin 20, fj (j.val + 1) (Nv j) χ s

/-- Condition (3.5), page 264: `N ≪ Π N_j ≪ N` and `N_j ≤ X = N^{1/10}` for `11 ≤ j ≤ 20`.
The implied constants are read as `2^{-21}` and `1`, which is what `N - A < n₁⋯n₂₀ ≤ N`,
`A ≤ N/2` and `n_j ∈ (N_j, 2N_j]` give. -/
def Cond35 (N : ℕ) (Nv : Fin 20 → ℝ) : Prop :=
  (∀ j, (1 / 2 : ℝ) ≤ Nv j) ∧ (N : ℝ) / 2 ^ 21 ≤ ∏ j, Nv j ∧ ∏ j, Nv j ≤ N ∧
    ∀ j : Fin 20, 10 ≤ j.val → Nv j ≤ (N : ℝ) ^ (1 / 10 : ℝ)

/-- `T = q^{1/2} (N A⁻¹ + |λ| N) N^{2ε}`, display (3.7), page 264. -/
def Tcut (q : ℕ) (N : ℕ) (A lam ε : ℝ) : ℝ :=
  (q : ℝ) ^ (1 / 2 : ℝ) * (N / A + |lam| * N) * (N : ℝ) ^ (2 * ε)

/-- `T₀ = 4π (|λ| N + N A⁻¹)`, page 265. -/
def T0cut (N : ℕ) (A lam : ℝ) : ℝ := 4 * π * (|lam| * N + N / A)

/-- The weight `min (A, N / min_{N-A≤u≤N} |t + 2πλu|)` of (3.8), page 265, read as `A` when the
inner minimum is `0`. -/
def wt38 (N : ℕ) (A lam t : ℝ) : ℝ :=
  let m := sInf ((fun u => |t + 2 * π * lam * u|) '' Set.Icc ((N : ℝ) - A) N)
  if m = 0 then A else min A (N / m)

/-! ### Cited lemmas of Section II, LEAF statements -/

/-- Lemma 1 of the paper, cited from Titchmarsh, page 261, first derivative test: for real `F, G`
on `(a, b)` with `G/F'` monotone, `|F'| ≥ m > 0` and `|G| ≤ M`,
`∫_a^b G(u) e(F(u)) du ≪ M/m`. Continuity of `F'` and `G` is added. -/
def Lemma1 : Prop :=
  ∃ K : ℝ, ∀ (a b m M : ℝ) (F F' G : ℝ → ℝ), a ≤ b → 0 < m →
    (∀ u ∈ Set.Icc a b, HasDerivAt F (F' u) u) → ContinuousOn F' (Set.Icc a b) →
    ContinuousOn G (Set.Icc a b) →
    (MonotoneOn (fun u => G u / F' u) (Set.Icc a b) ∨
      AntitoneOn (fun u => G u / F' u) (Set.Icc a b)) →
    (∀ u ∈ Set.Icc a b, m ≤ |F' u|) → (∀ u ∈ Set.Icc a b, |G u| ≤ M) →
    ‖∫ u in a..b, (G u : ℂ) * ee (F u)‖ ≤ K * M / m

/-- Lemma 6 of the paper, cited [9], page 262, mean value theorem with characters:
`∫_U^{U+T} Σ_χ |Σ_{n=M+1}^{M+N} a_n χ(n) n^{-s}|² dt ≪ Σ (qT + n) |a_n|² n^{-2σ}`,
`s = σ + it`, for all `T ≥ 1` and real `U`. -/
def Lemma6 : Prop :=
  ∃ K : ℝ, ∀ (q : ℕ) [NeZero q] (M Nn : ℕ) (c : ℕ → ℂ) (T U σ : ℝ), 1 ≤ T →
    ∫ t in U..(U + T), ∑ χ : DirichletCharacter ℂ q,
      ‖∑ n ∈ Finset.Icc (M + 1) (M + Nn), c n * χ n * (n : ℂ) ^ (-((σ : ℂ) + t * Complex.I))‖ ^ 2
    ≤ K * ∑ n ∈ Finset.Icc (M + 1) (M + Nn), (q * T + n) * ‖c n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)

/-- Lemma 7 of the paper, cited [1], page 262: for `1/2 ≤ σ ≤ 1 + (log qT)⁻¹`, `2 ≤ |t| ≤ T`,
any `χ mod q`, `L^{(k)}(σ+it, χ) ≪ (qT)^{(1-σ)/2 + ε}`, `k = 0, 1`. -/
def Lemma7 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (σ t T : ℝ)
    (k : ℕ), k ≤ 1 → 1 / 2 ≤ σ → σ ≤ 1 + 1 / Real.log (q * T) → 2 ≤ |t| → |t| ≤ T →
    ‖iteratedDeriv k (DirichletCharacter.LFunction χ) (σ + t * Complex.I)‖
      ≤ K * ((q : ℝ) * T) ^ ((1 - σ) / 2 + ε)

section Zhan1122_zhan_lemma1_helpers
open Set MeasureTheory intervalIntegral Complex
/-- Second mean value step: a monotone weight bounded by `C`, against `h` whose tail integrals
are bounded by `B`. -/
private theorem lemma1_smvt_bound (a b C B : ℝ) (g : ℝ → ℝ) (h : ℝ → ℂ) (hab : a ≤ b)
    (hg : MonotoneOn g (Icc a b)) (hgb : ∀ u ∈ Icc a b, |g u| ≤ C)
    (hh : IntervalIntegrable h volume a b)
    (hH : ∀ x ∈ Icc a b, ‖∫ u in x..b, h u‖ ≤ B) :
    ‖∫ u in a..b, g u • h u‖ ≤ 3 * C * B := by
  have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hbI : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hB : 0 ≤ B := le_trans (norm_nonneg _) (hH b hbI)
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hgb a haI)
  set f : ℝ → ℝ := fun u => g u + C with hf
  have hfm : MonotoneOn f (Icc a b) := fun x hx y hy hxy => by
    simp only [hf]; linarith [hg hx hy hxy]
  have hfa : 0 ≤ f a := by
    simp only [hf]; linarith [neg_abs_le (g a), hgb a haI]
  obtain ⟨ξ, hξ, hle⟩ :=
    exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_monotoneOn hab hfa hfm hh
  have hfi : IntervalIntegrable (fun x ↦ f x • h x) volume a b :=
    intervalIntegrable_iff.2 <| hh.def'.smul_of_top_right <|
      (hfm.memLp_isCompact isCompact_Icc).mono_measure <|
        Measure.restrict_mono_set volume (uIcc_of_le hab ▸ uIoc_subset_uIcc)
  have hci : IntervalIntegrable (fun x ↦ C • h x) volume a b := hh.smul C
  have heq : (∫ u in a..b, g u • h u) = (∫ u in a..b, f u • h u) - ∫ u in a..b, C • h u := by
    rw [← intervalIntegral.integral_sub hfi hci]
    congr 1; ext u; simp only [hf]; rw [add_smul]; abel
  rw [heq, intervalIntegral.integral_smul]
  have hfb : f b ≤ 2 * C := by
    simp only [hf]; linarith [le_abs_self (g b), hgb b hbI]
  have h1 : ‖∫ u in a..b, f u • h u‖ ≤ 2 * C * B :=
    hle.trans (mul_le_mul hfb (hH ξ hξ) (norm_nonneg _) (by linarith))
  have h2 : ‖C • ∫ u in a..b, h u‖ ≤ C * B := by
    rw [norm_smul, Real.norm_of_nonneg hC]
    exact mul_le_mul_of_nonneg_left (hH a haI) hC
  calc _ ≤ ‖∫ u in a..b, f u • h u‖ + ‖C • ∫ u in a..b, h u‖ := norm_sub_le _ _
    _ ≤ 2 * C * B + C * B := add_le_add h1 h2
    _ = 3 * C * B := by ring

/-- The monotone case of Lemma 1. -/
private theorem lemma1_mono (a b m M : ℝ) (F F' G : ℝ → ℝ) (hab : a ≤ b) (hm : 0 < m)
    (hF : ∀ u ∈ Set.Icc a b, HasDerivAt F (F' u) u) (hF' : ContinuousOn F' (Set.Icc a b))
    (hG : ContinuousOn G (Set.Icc a b))
    (hmono : MonotoneOn (fun u => G u / F' u) (Set.Icc a b))
    (hFm : ∀ u ∈ Set.Icc a b, m ≤ |F' u|) (hGM : ∀ u ∈ Set.Icc a b, |G u| ≤ M) :
    ‖∫ u in a..b, (G u : ℂ) * ee (F u)‖ ≤ 1 * M / m := by
  have hI : uIcc a b = Icc a b := uIcc_of_le hab
  set h : ℝ → ℂ := fun u => (F' u : ℂ) * ee (F u) with hhdef
  set E : ℝ → ℂ := fun u => ee (F u) / (2 * π * I) with hE
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hEd : ∀ u ∈ Icc a b, HasDerivAt E (h u) u := by
    intro u hu
    have h1 : HasDerivAt (fun u => ((F u : ℝ) : ℂ)) (F' u) u := (hF u hu).ofReal_comp
    have h2 := ((h1.const_mul (2 * π * I : ℂ)).cexp).div_const (2 * π * I)
    convert h2 using 1
    all_goals first
      | (simp only [hE, ee]; done)
      | (show (F' u : ℂ) * ee (F u) = _; simp only [ee]; field_simp)
  have hFc : ContinuousOn F (Icc a b) := fun u hu => (hF u hu).continuousAt.continuousWithinAt
  have hhc : ContinuousOn h (Icc a b) := by
    simp only [hhdef, ee]
    exact (continuous_ofReal.comp_continuousOn hF').mul
      ((continuous_const.mul continuous_ofReal).cexp.comp_continuousOn hFc)
  have hhi : ∀ x ∈ Icc a b, IntervalIntegrable h volume x b := by
    intro x hx
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx.2]
    exact hhc.mono (Icc_subset_Icc hx.1 le_rfl)
  have hnE : ∀ u, ‖E u‖ = 1 / (2 * π) := by
    intro u
    simp only [hE, ee, norm_div]
    rw [show (2 * π * I : ℂ) * (F u : ℂ) = ((2 * π * F u : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
    simp [abs_of_pos Real.pi_pos]
  have hH : ∀ x ∈ Icc a b, ‖∫ u in x..b, h u‖ ≤ 1 / π := by
    intro x hx
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := E)
      (fun u hu => hEd u (by rw [uIcc_of_le hx.2] at hu; exact ⟨hx.1.trans hu.1, hu.2⟩))
      (hhi x hx)]
    calc _ ≤ ‖E b‖ + ‖E x‖ := norm_sub_le _ _
      _ = 1 / π := by rw [hnE, hnE]; field_simp; ring
  have hF0 : ∀ u ∈ Icc a b, F' u ≠ 0 := fun u hu h0 => by
    have := hFm u hu; rw [h0, abs_zero] at this; linarith
  have hgb : ∀ u ∈ Icc a b, |G u / F' u| ≤ M / m := by
    intro u hu
    rw [abs_div]
    have hp : 0 < |F' u| := abs_pos.2 (hF0 u hu)
    rw [div_le_div_iff₀ hp hm]
    have hM : 0 ≤ M := (abs_nonneg _).trans (hGM u hu)
    nlinarith [hGM u hu, hFm u hu, abs_nonneg (G u)]
  have heq : (∫ u in a..b, (G u : ℂ) * ee (F u)) = ∫ u in a..b, (G u / F' u) • h u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [hI] at hu
    simp only [hhdef, Complex.real_smul]
    have := hF0 u hu
    push_cast
    rw [← mul_assoc, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 this)]
  rw [heq]
  have key := lemma1_smvt_bound a b (M / m) (1 / π) _ h hab hmono hgb
    (hhi a ⟨le_rfl, hab⟩) hH
  have hMm : 0 ≤ M / m := (abs_nonneg _).trans (hgb a ⟨le_rfl, hab⟩)
  refine key.trans ?_
  have : 3 * (M / m) * (1 / π) ≤ M / m := by
    rw [mul_one_div, div_le_iff₀ Real.pi_pos]
    nlinarith [Real.pi_gt_three]
  rw [one_mul]; linarith

/-- Lemma 1 of Zhan 1991, page 261, from Titchmarsh Lemma 4.3, with `K = 1`. -/
private theorem zhan_lemma1_proof : Lemma1 := by
  refine ⟨1, ?_⟩
  intro a b m M F F' G hab hm hF hF' hG hmon hFm hGM
  rcases hmon with hmon | hanti
  · exact lemma1_mono a b m M F F' G hab hm hF hF' hG hmon hFm hGM
  · have h := lemma1_mono a b m M F F' (fun u => -G u) hab hm hF hF' hG.neg
      (by
        have := hanti.neg
        intro x hx y hy hxy
        have := this hx hy hxy
        simp only at this
        simp only [neg_div]; exact this)
      hFm (fun u hu => by rw [abs_neg]; exact hGM u hu)
    have he : (∫ u in a..b, ((-G u : ℝ) : ℂ) * ee (F u)) = -∫ u in a..b, (G u : ℂ) * ee (F u) := by
      rw [← intervalIntegral.integral_neg]; congr 1; ext u; push_cast; ring
    rw [he, norm_neg] at h
    exact h
end Zhan1122_zhan_lemma1_helpers

/-- LEAF: Lemma 1, page 261, cited from Titchmarsh. Class MEDIUM. -/
theorem zhan_lemma1_leaf : Lemma1 := zhan_lemma1_proof

/- Conditional reduction toward Lemma 2: the asymptotic second moment L1' implies the k = 0
short-interval bound, plus the two elementary boundary/Gaussian lemmas it uses. All helpers
are private and tagged `_m4w8q`; this section closes no LEAF. -/
section Zhan1122_lemma2_reduction_m4w8q

private theorem zhan1122_L2_m4w8q (q : ℕ) (hq : 1 ≤ q) (T H : ℝ)
    (hT0 : 0 < T) (hH : 3 ≤ H) (hT : T ≤ H ^ 3) :
    (1 ≤ Real.log ((q : ℝ) * H)) ∧
    (Real.log ((q : ℝ) * T) ≤ 3 * Real.log ((q : ℝ) * H)) ∧
    (Real.log ((q : ℝ) * (T + H + 3)) ≤ 4 * Real.log ((q : ℝ) * H)) ∧
    (T + H + 3 ≤ 2 * H ^ 3) := by
  set Q : ℝ := (q : ℝ) with hQdef
  have hQ1 : (1 : ℝ) ≤ Q := by rw [hQdef]; exact_mod_cast hq
  have hQpos : 0 < Q := lt_of_lt_of_le one_pos hQ1
  have hHpos : 0 < H := by linarith
  have hQH3 : (3 : ℝ) ≤ Q * H := by nlinarith
  have hQHpos : 0 < Q * H := by positivity
  have hlogQH1 : 1 ≤ Real.log (Q * H) := by
    rw [Real.le_log_iff_exp_le hQHpos]
    have := Real.exp_one_lt_d9
    nlinarith
  have hlogQH0 : 0 ≤ Real.log (Q * H) := by linarith
  have hlogQ0 : 0 ≤ Real.log Q := Real.log_nonneg hQ1
  have hlogQH : Real.log (Q * H) = Real.log Q + Real.log H := by
    rw [Real.log_mul hQpos.ne' hHpos.ne']
  have hb : Real.log (Q * T) ≤ 3 * Real.log (Q * H) := by
    have h1 : Real.log (Q * T) ≤ Real.log (Q * H ^ 3) := by
      apply Real.log_le_log (by positivity)
      have hQnonneg : (0 : ℝ) ≤ Q := hQpos.le
      nlinarith [mul_le_mul_of_nonneg_left hT hQnonneg]
    have h2 : Real.log (Q * H ^ 3) = Real.log (Q * H) + 2 * Real.log H := by
      have hH2 : H ^ 3 = H * H ^ 2 := by ring
      rw [hH2, ← mul_assoc, Real.log_mul hQHpos.ne' (by positivity : H ^ 2 ≠ 0),
        Real.log_pow]
      push_cast
      ring
    have h2le : Real.log (Q * H ^ 3) ≤ 3 * Real.log (Q * H) := by
      rw [h2]
      nlinarith
    exact h1.trans h2le
  have hd : T + H + 3 ≤ 2 * H ^ 3 := by
    have hH3le : H + 3 ≤ H ^ 3 := by nlinarith [hH, sq_nonneg (H - 1)]
    linarith
  have hc : Real.log (Q * (T + H + 3)) ≤ 4 * Real.log (Q * H) := by
    have hpos1 : 0 < Q * (T + H + 3) := by positivity
    have h1 : Real.log (Q * (T + H + 3)) ≤ Real.log (Q * (2 * H ^ 3)) := by
      apply Real.log_le_log hpos1
      have hQnonneg : (0 : ℝ) ≤ Q := hQpos.le
      nlinarith [mul_le_mul_of_nonneg_left hd hQnonneg]
    have h2 : Real.log (Q * (2 * H ^ 3)) = Real.log 2 + Real.log Q + 3 * Real.log H := by
      have hQ2 : Q * (2 * H ^ 3) = 2 * (Q * H ^ 3) := by ring
      rw [hQ2, Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : Q * H ^ 3 ≠ 0),
        Real.log_mul hQpos.ne' (by positivity : H ^ 3 ≠ 0), Real.log_pow]
      push_cast
      ring
    have h2le : Real.log (Q * (2 * H ^ 3)) ≤ 4 * Real.log (Q * H) := by
      rw [h2]
      have hlog2le : Real.log 2 ≤ Real.log H := Real.log_le_log (by norm_num) (by linarith)
      have hlogHle : Real.log H ≤ Real.log (Q * H) := by
        rw [hlogQH]; linarith
      nlinarith [hlogQ0, hlogQH0, hlog2le, hlogHle]
    exact h1.trans h2le
  exact ⟨hlogQH1, hb, hc, hd⟩

private theorem zhan1122_L1prime_prime_sum_le_m4w8q (q : ℕ) [NeZero q] :
    ∑ p ∈ q.primeFactors, Real.log (p : ℝ) / ((p : ℝ) - 1) ≤ Real.log (q : ℝ) := by
  have hqpos : 0 < q := NeZero.pos q
  have hterm : ∀ p ∈ q.primeFactors,
      Real.log (p : ℝ) / ((p : ℝ) - 1) ≤ Real.log (p : ℝ) := by
    intro p hp
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : 2 ≤ p := hpprime.two_le
    have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    have hden : (1 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) - 1)]
    have hmul := mul_le_mul_of_nonneg_left hden hlogp
    simpa using hmul
  have hprod_pos : 0 < ∏ p ∈ q.primeFactors, (p : ℝ) := by
    apply Finset.prod_pos
    intro p hp
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    exact_mod_cast hpprime.pos
  have hprod_le : (∏ p ∈ q.primeFactors, (p : ℝ)) ≤ (q : ℝ) := by
    have hdvd : ∏ p ∈ q.primeFactors, p ∣ q := Nat.prod_primeFactors_dvd q
    have hle : ∏ p ∈ q.primeFactors, p ≤ q := Nat.le_of_dvd hqpos hdvd
    have hcast : ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) =
        ∏ p ∈ q.primeFactors, (p : ℝ) := by push_cast; rfl
    rw [← hcast]
    exact_mod_cast hle
  have hsum_log : ∑ p ∈ q.primeFactors, Real.log (p : ℝ) =
      Real.log (∏ p ∈ q.primeFactors, (p : ℝ)) := by
    rw [Real.log_prod (s := q.primeFactors) (f := fun p : ℕ => (p : ℝ)) (fun p hp => by
      have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      exact_mod_cast hpprime.ne_zero)]
  calc ∑ p ∈ q.primeFactors, Real.log (p : ℝ) / ((p : ℝ) - 1)
      ≤ ∑ p ∈ q.primeFactors, Real.log (p : ℝ) := Finset.sum_le_sum hterm
    _ = Real.log (∏ p ∈ q.primeFactors, (p : ℝ)) := hsum_log
    _ ≤ Real.log (q : ℝ) := Real.log_le_log hprod_pos hprod_le

private theorem zhan1122_L1prime_totient_le_m4w8q (q : ℕ) [NeZero q] :
    ((q.totient : ℝ) ^ 2 / (q : ℝ)) ≤ (q : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hphi0 : 0 ≤ (q.totient : ℝ) := Nat.cast_nonneg _
  have hphile : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  rw [div_le_iff₀ hqpos]
  have hsq : (q.totient : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 :=
    pow_le_pow_left₀ hphi0 hphile 2
  nlinarith [hsq]

private theorem zhan1122_L1prime_prime_sum_nonneg_m4w8q (q : ℕ) [NeZero q] :
    0 ≤ ∑ p ∈ q.primeFactors, Real.log (p : ℝ) / ((p : ℝ) - 1) := by
  apply Finset.sum_nonneg
  intro p hp
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpprime.two_le
  have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
  apply div_nonneg hlogp
  linarith

set_option maxHeartbeats 1000000 in
private theorem zhan1122_L1prime_implies_L1_m4w8q :
    (∃ C_E T_E : ℝ, 0 < C_E ∧ 27 ≤ T_E ∧
      ∀ (q : ℕ) [NeZero q] (T : ℝ), T_E ≤ T →
        |(∑ χ : DirichletCharacter ℂ q, ∫ t in (0 : ℝ)..T,
            ‖DirichletCharacter.LFunction χ (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2) -
          ((q.totient : ℝ) ^ 2 / (q : ℝ)) * T *
            (Real.log ((q : ℝ) * T / (2 * Real.pi)) + 2 * Real.eulerMascheroniConstant - 1 +
              2 * ∑ p ∈ q.primeFactors, Real.log (p : ℝ) / ((p : ℝ) - 1))| ≤
            C_E * (q : ℝ) * T ^ (1 / 3 : ℝ)) →
    ∃ K T₀ : ℝ, 0 < K ∧ 27 ≤ T₀ ∧
      ∀ (q : ℕ) [NeZero q] (T H : ℝ), T₀ ≤ T → T ^ (1 / 3 : ℝ) ≤ H →
        ∑ χ : DirichletCharacter ℂ q,
          ∫ t in T..(T + H), ‖DirichletCharacter.LFunction χ (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2
        ≤ K * (q : ℝ) * H * Real.log ((q : ℝ) * H) := by
  rintro ⟨C_E, T_E, hCE, hTE, hasym⟩
  refine ⟨max (8 + 3 * C_E) 1, max T_E 27, ?_, le_max_right _ _, ?_⟩
  · exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  intro q _ T H hT0 hH
  have hT27 : 27 ≤ T := le_trans (le_max_right T_E 27) hT0
  have hTE_le : T_E ≤ T := le_trans (le_max_left T_E 27) hT0
  have hTpos : 0 < T := by linarith
  have hq1n : 1 ≤ q := by have := NeZero.pos q; omega
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1n
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hTpow3 : (3 : ℝ) ≤ T ^ (1 / 3 : ℝ) := by
    calc (3 : ℝ) = (27 : ℝ) ^ (1 / 3 : ℝ) := by
          rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num,
            show (3 : ℝ) ^ (3 : ℕ) = (3 : ℝ) ^ ((3 : ℕ) : ℝ) from
              (Real.rpow_natCast (3 : ℝ) 3).symm,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
          norm_num
      _ ≤ T ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have hH3 : 3 ≤ H := le_trans hTpow3 hH
  have hqTH30 : (30 : ℝ) ≤ (q : ℝ) * (T + H) := by
    have hsum : (30 : ℝ) ≤ T + H := by linarith
    have h1 := mul_le_mul hq1 hsum (by norm_num) hqpos.le
    simpa using h1
  have hT_le_H3 : T ≤ H ^ 3 := by
    have h1 : (T ^ (1 / 3 : ℝ)) ^ (3 : ℕ) ≤ H ^ 3 :=
      pow_le_pow_left₀ (Real.rpow_nonneg hTpos.le _) hH 3
    have h2 : (T ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = T := by
      rw [show (T ^ (1 / 3 : ℝ)) ^ (3 : ℕ) =
          (T ^ (1 / 3 : ℝ)) ^ ((3 : ℕ) : ℝ) from (Real.rpow_natCast _ 3).symm,
        ← Real.rpow_mul hTpos.le]
      norm_num
    rwa [h2] at h1
  obtain ⟨hlog1, _hlogT, hlogTH3, _hTH3⟩ :=
    zhan1122_L2_m4w8q q hq1n T H hTpos hH3 hT_le_H3
  let g : DirichletCharacter ℂ q → ℝ → ℝ := fun χ t =>
    ‖DirichletCharacter.LFunction χ (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2
  let F : ℝ → ℝ := fun X => ∑ χ : DirichletCharacter ℂ q, ∫ t in (0 : ℝ)..X, g χ t
  let A : ℝ := (q.totient : ℝ) ^ 2 / (q : ℝ)
  let f : ℝ → ℝ := fun X =>
    Real.log ((q : ℝ) * X / (2 * Real.pi)) + 2 * Real.eulerMascheroniConstant - 1 +
      2 * ∑ p ∈ q.primeFactors, Real.log (p : ℝ) / ((p : ℝ) - 1)
  let M : ℝ → ℝ := fun X => A * X * f X
  have hcont : ∀ χ : DirichletCharacter ℂ q, Continuous (fun t : ℝ => g χ t) := by
    intro χ
    have hcL : Continuous (fun t : ℝ => DirichletCharacter.LFunction χ (1 / 2 + (t : ℂ) * Complex.I)) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      have hs : (1 / 2 : ℂ) + (t : ℂ) * Complex.I ≠ 1 := by
        intro h
        have := congrArg Complex.re h
        simp at this
      have hd : DifferentiableAt ℂ (DirichletCharacter.LFunction χ)
          ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) :=
        DirichletCharacter.differentiableAt_LFunction χ _ (Or.inl hs)
      have hline : Continuous (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
        fun_prop
      exact ContinuousAt.comp' (x := t)
        (g := DirichletCharacter.LFunction χ)
        (f := fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)
        hd.continuousAt hline.continuousAt
    have hp : Continuous (fun t : ℝ =>
        ‖DirichletCharacter.LFunction χ (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2) := by
      simpa only [Pi.pow_def] using hcL.norm.pow 2
    simpa [g] using hp
  have hsplit : F (T + H) - F T =
      ∑ χ : DirichletCharacter ℂ q, ∫ t in T..(T + H), g χ t := by
    dsimp [F]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro χ _
    have hc := hcont χ
    have hi1 : IntervalIntegrable (g χ) MeasureTheory.volume 0 T :=
      hc.intervalIntegrable 0 T
    have hi2 : IntervalIntegrable (g χ) MeasureTheory.volume T (T + H) :=
      hc.intervalIntegrable T (T + H)
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    linarith
  have hF1 : |F (T + H) - M (T + H)| ≤ C_E * (q : ℝ) * (T + H) ^ (1 / 3 : ℝ) := by
    have h := hasym q (T + H) (by linarith : T_E ≤ T + H)
    dsimp only [F, M, A, f, g] at h ⊢
    exact h
  have hF0 : |F T - M T| ≤ C_E * (q : ℝ) * T ^ (1 / 3 : ℝ) := by
    have h := hasym q T hTE_le
    dsimp only [F, M, A, f, g] at h ⊢
    exact h
  have hf1_nonneg : 0 ≤ f (T + H) := by
    dsimp [f]
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hlog_nonneg : 0 ≤ Real.log ((q : ℝ) * (T + H) / (2 * Real.pi)) := by
      apply Real.log_nonneg
      rw [one_le_div (by positivity : 0 < 2 * Real.pi)]
      nlinarith [hpi4, hqTH30]
    have hgam : 0 ≤ 2 * Real.eulerMascheroniConstant - 1 := by
      have := Real.one_half_lt_eulerMascheroniConstant
      linarith
    have hps := zhan1122_L1prime_prime_sum_nonneg_m4w8q q
    nlinarith
  have hf1_le : f (T + H) ≤ 7 * Real.log ((q : ℝ) * H) := by
    dsimp [f]
    have hlog_bound : Real.log ((q : ℝ) * (T + H) / (2 * Real.pi)) ≤
        4 * Real.log ((q : ℝ) * H) := by
      have hdiv : (q : ℝ) * (T + H) / (2 * Real.pi) ≤ (q : ℝ) * (T + H) := by
        apply div_le_self (mul_nonneg hqpos.le (by linarith : 0 ≤ T + H))
        nlinarith [Real.pi_gt_three]
      have h1 : Real.log ((q : ℝ) * (T + H) / (2 * Real.pi)) ≤
          Real.log ((q : ℝ) * (T + H)) :=
        Real.log_le_log (div_pos (mul_pos hqpos (by linarith : 0 < T + H)) (by positivity)) hdiv
      have h2 : Real.log ((q : ℝ) * (T + H)) ≤ Real.log ((q : ℝ) * (T + H + 3)) := by
        apply Real.log_le_log (mul_pos hqpos (by linarith : 0 < T + H))
        have hqnn : 0 ≤ (q : ℝ) := hqpos.le
        nlinarith
      exact h1.trans (h2.trans hlogTH3)
    have hgam : 2 * Real.eulerMascheroniConstant - 1 ≤ Real.log ((q : ℝ) * H) := by
      have hlt := Real.eulerMascheroniConstant_lt_two_thirds
      linarith
    have hqle : Real.log (q : ℝ) ≤ Real.log ((q : ℝ) * H) := by
      apply Real.log_le_log hqpos
      have hH1 : (1 : ℝ) ≤ H := by linarith
      have hm := mul_le_mul_of_nonneg_left hH1 hqpos.le
      simpa using hm
    have hps := zhan1122_L1prime_prime_sum_le_m4w8q q
    have hps2 : 2 * ∑ p ∈ q.primeFactors, Real.log (p : ℝ) / ((p : ℝ) - 1) ≤
        2 * Real.log ((q : ℝ) * H) := by linarith
    linarith
  have hf_diff : f (T + H) - f T = Real.log ((T + H) / T) := by
    dsimp [f]
    have hposT : 0 < (q : ℝ) * T / (2 * Real.pi) :=
      div_pos (mul_pos hqpos hTpos) (by positivity)
    have hposTH : 0 < (q : ℝ) * (T + H) / (2 * Real.pi) :=
      div_pos (mul_pos hqpos (by linarith : 0 < T + H)) (by positivity)
    have hmul : Real.log ((q : ℝ) * (T + H) / (2 * Real.pi)) =
        Real.log ((q : ℝ) * T / (2 * Real.pi)) + Real.log ((T + H) / T) := by
      have heq : ((q : ℝ) * T / (2 * Real.pi)) * ((T + H) / T) =
          (q : ℝ) * (T + H) / (2 * Real.pi) := by
        field_simp <;> ring
      rw [← heq, Real.log_mul hposT.ne' (by positivity : (T + H) / T ≠ 0)]
    have hcancel : (2 * ∑ p ∈ q.primeFactors, Real.log (p : ℝ) / ((p : ℝ) - 1)) -
        (2 * ∑ p ∈ q.primeFactors, Real.log (p : ℝ) / ((p : ℝ) - 1)) = 0 := by ring
    linarith
  have hf_diff_le : f (T + H) - f T ≤ H / T := by
    rw [hf_diff]
    have heq : (T + H) / T = 1 + H / T := by field_simp <;> ring
    rw [heq]
    have h := Real.log_le_sub_one_of_pos
      (add_pos one_pos (div_pos (by linarith : 0 < H) hTpos))
    linarith
  have hmul_diff : T * (f (T + H) - f T) ≤ H := by
    have h := mul_le_mul_of_nonneg_left hf_diff_le hTpos.le
    have hcalc : T * (H / T) = H := by field_simp
    linarith
  have hA0 : 0 ≤ A := by dsimp [A]; exact div_nonneg (sq_nonneg _) hqpos.le
  have hAle : A ≤ (q : ℝ) := zhan1122_L1prime_totient_le_m4w8q q
  have hmain_le : M (T + H) - M T ≤ 8 * (q : ℝ) * H * Real.log ((q : ℝ) * H) := by
    dsimp [M]
    have hcalc : A * (T + H) * f (T + H) - A * T * f T =
        A * (T * (f (T + H) - f T) + H * f (T + H)) := by ring
    rw [hcalc]
    have hinner_le : T * (f (T + H) - f T) + H * f (T + H) ≤
        H * (1 + 7 * Real.log ((q : ℝ) * H)) := by
      have h1 := hmul_diff
      have h2 := mul_le_mul_of_nonneg_left hf1_le (by linarith : (0 : ℝ) ≤ H)
      linarith
    have hdiff_nonneg : 0 ≤ f (T + H) - f T := by
      rw [hf_diff]
      apply Real.log_nonneg
      rw [one_le_div hTpos]
      linarith
    have hinner_nonneg : 0 ≤ T * (f (T + H) - f T) + H * f (T + H) := by
      have h1 := mul_nonneg hTpos.le hdiff_nonneg
      have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ H) hf1_nonneg
      linarith
    have h1 : A * (T * (f (T + H) - f T) + H * f (T + H)) ≤
        (q : ℝ) * (T * (f (T + H) - f T) + H * f (T + H)) :=
      mul_le_mul_of_nonneg_right hAle hinner_nonneg
    have h2 : (q : ℝ) * (T * (f (T + H) - f T) + H * f (T + H)) ≤
        (q : ℝ) * (H * (1 + 7 * Real.log ((q : ℝ) * H))) :=
      mul_le_mul_of_nonneg_left hinner_le hqpos.le
    have h3 : (q : ℝ) * (H * (1 + 7 * Real.log ((q : ℝ) * H))) ≤
        8 * (q : ℝ) * H * Real.log ((q : ℝ) * H) := by
      have hlog := hlog1
      have h1log : 1 + 7 * Real.log ((q : ℝ) * H) ≤ 8 * Real.log ((q : ℝ) * H) := by
        linarith
      have hHnn : 0 ≤ (q : ℝ) * H := mul_nonneg hqpos.le (by linarith : 0 ≤ H)
      have hmul := mul_le_mul_of_nonneg_left h1log hHnn
      calc (q : ℝ) * (H * (1 + 7 * Real.log ((q : ℝ) * H)))
          = ((q : ℝ) * H) * (1 + 7 * Real.log ((q : ℝ) * H)) := by ring
        _ ≤ ((q : ℝ) * H) * (8 * Real.log ((q : ℝ) * H)) := hmul
        _ = 8 * (q : ℝ) * H * Real.log ((q : ℝ) * H) := by ring
    exact h1.trans (h2.trans h3)
  have hpowTH : (T + H) ^ (1 / 3 : ℝ) ≤ 2 * H := by
    have hHleH3 : H ≤ H ^ 3 := by
      calc H = H * 1 := by ring
        _ ≤ H * H ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith : (1 : ℝ) ≤ H)) (by linarith : (0 : ℝ) ≤ H)
        _ = H ^ 3 := by ring
    have hle : T + H ≤ (2 * H) ^ 3 := by
      have hcubeN : (2 * H) ^ 3 = 8 * H ^ 3 := by ring
      rw [hcubeN]
      nlinarith [hT_le_H3, hHleH3]
    have hp := Real.rpow_le_rpow (by linarith : 0 ≤ T + H) hle (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have heq : ((2 * H) ^ 3 : ℝ) ^ (1 / 3 : ℝ) = 2 * H := by
      rw [show ((2 * H) ^ 3 : ℝ) = (2 * H) ^ ((3 : ℕ) : ℝ) from
          (Real.rpow_natCast (2 * H) 3).symm,
        ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 2 * H)]
      norm_num
    rwa [heq] at hp
  have hF1b := (abs_le.mp hF1).2
  have hF0a := (abs_le.mp hF0).1
  have hneg : -(F T - M T) ≤ C_E * (q : ℝ) * T ^ (1 / 3 : ℝ) := by
    linarith only [hF0a]
  have hsum_le := add_le_add hF1b hneg
  have hcomb : F (T + H) - F T ≤
      M (T + H) - M T + C_E * (q : ℝ) * ((T + H) ^ (1 / 3 : ℝ) + T ^ (1 / 3 : ℝ)) := by
    calc F (T + H) - F T
        = (F (T + H) - M (T + H)) + (-(F T - M T)) + (M (T + H) - M T) := by ring
      _ ≤ (C_E * (q : ℝ) * (T + H) ^ (1 / 3 : ℝ) +
            C_E * (q : ℝ) * T ^ (1 / 3 : ℝ)) + (M (T + H) - M T) := by
          linarith only [hsum_le]
      _ = M (T + H) - M T + C_E * (q : ℝ) * ((T + H) ^ (1 / 3 : ℝ) + T ^ (1 / 3 : ℝ)) := by
          ring
  have herr_le : C_E * (q : ℝ) * ((T + H) ^ (1 / 3 : ℝ) + T ^ (1 / 3 : ℝ)) ≤
      3 * C_E * (q : ℝ) * H := by
    have hsum : (T + H) ^ (1 / 3 : ℝ) + T ^ (1 / 3 : ℝ) ≤ 3 * H := by linarith
    have hCq : 0 ≤ C_E * (q : ℝ) := mul_nonneg hCE.le hqpos.le
    have := mul_le_mul_of_nonneg_left hsum hCq
    linarith
  have hLge : 1 ≤ Real.log ((q : ℝ) * H) := hlog1
  have hqHL_nonneg : 0 ≤ (q : ℝ) * H := mul_nonneg hqpos.le (by linarith : 0 ≤ H)
  have hKle : 8 + 3 * C_E ≤ max (8 + 3 * C_E) 1 := le_max_left _ _
  have hfinal : F (T + H) - F T ≤
      max (8 + 3 * C_E) 1 * (q : ℝ) * H * Real.log ((q : ℝ) * H) := by
    have h8 : M (T + H) - M T ≤ 8 * (q : ℝ) * H * Real.log ((q : ℝ) * H) := hmain_le
    have hE : C_E * (q : ℝ) * ((T + H) ^ (1 / 3 : ℝ) + T ^ (1 / 3 : ℝ)) ≤
        3 * C_E * (q : ℝ) * H * Real.log ((q : ℝ) * H) := by
      have h1 := herr_le
      have h2 : 3 * C_E * (q : ℝ) * H ≤
          3 * C_E * (q : ℝ) * H * Real.log ((q : ℝ) * H) := by
        have := mul_le_mul_of_nonneg_left hLge (mul_nonneg (mul_nonneg hCE.le hqpos.le) (by linarith : 0 ≤ H))
        linarith
      linarith
    have hsum := add_le_add h8 hE
    have hKmul : (8 * (q : ℝ) * H * Real.log ((q : ℝ) * H) +
        3 * C_E * (q : ℝ) * H * Real.log ((q : ℝ) * H)) ≤
        max (8 + 3 * C_E) 1 * (q : ℝ) * H * Real.log ((q : ℝ) * H) := by
      have hLnn : 0 ≤ (q : ℝ) * H * Real.log ((q : ℝ) * H) := mul_nonneg hqHL_nonneg (by linarith)
      have := mul_le_mul_of_nonneg_right hKle hLnn
      nlinarith
    exact (le_trans hcomb (add_le_add hmain_le hE)).trans hKmul
  rw [← hsplit]
  exact hfinal


private theorem zhan1122_L11_m4w8q {H : ℝ} (hH : 0 < H) (Tc : ℝ) :
    ∫ t : ℝ, Real.exp (-2 * (t - Tc) ^ 2 / H ^ 2) = H * Real.sqrt (Real.pi / 2) := by
  have hshift : ∀ t : ℝ, -2 * (t - Tc) ^ 2 / H ^ 2 = -(2 / H ^ 2) * (t - Tc) ^ 2 := by
    intro t; field_simp
  simp_rw [hshift]
  rw [MeasureTheory.integral_sub_right_eq_self (fun u : ℝ => Real.exp (-(2 / H ^ 2) * u ^ 2)) Tc]
  rw [integral_gaussian (2 / H ^ 2)]
  have heq : Real.pi / (2 / H ^ 2) = H ^ 2 * (Real.pi / 2) := by field_simp
  rw [heq]
  rw [Real.sqrt_mul (sq_nonneg H) (Real.pi / 2), Real.sqrt_sq hH.le]

end Zhan1122_lemma2_reduction_m4w8q

/-- LEAF: Lemma 2, page 261 display (2.1), cited from Zhan [4]; the `k = 1` case is derived as in
[1] Lemma 11. Class HARD. The Prop is `Lemma2` of Theorems235.lean. -/
theorem zhan_lemma2_leaf : Lemma2 := by
  sorry

/-- LEAF: Lemma 3, page 261 display (2.2), cited from Jutila [3]; the `k = 1` case as for
Lemma 2. Class HARD. The Prop is `Lemma3` of Theorems235.lean. -/
theorem zhan_lemma3_leaf : Lemma3 := by
  sorry

private lemma log_sub_log_ge_div_w8n4z {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) / b ≤ Real.log b - Real.log a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h := Real.one_sub_inv_le_log_of_pos (x := b / a) (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h
  have hinv : (b / a)⁻¹ = a / b := inv_div b a
  rw [hinv] at h
  have he : 1 - a / b = (b - a) / b := by
    rw [sub_div, div_self hb.ne']
  linarith

private lemma log_spacing_residue_w8n4z {q : ℕ} (hq : 0 < q) {r : ZMod q} {n m : ℕ}
    (hn0 : 0 < n) (hm0 : 0 < m) (hnr : (n : ZMod q) = r) (hmr : (m : ZMod q) = r)
    (hnm : m ≠ n) :
    min (1 / 2 : ℝ) ((q : ℝ) / (2 * (n : ℝ))) ≤ |Real.log n - Real.log m| := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hmod : n ≡ m [MOD q] :=
    (ZMod.natCast_eq_natCast_iff n m q).mp (hnr.trans hmr.symm)
  rcases lt_or_gt_of_ne hnm with hlt | hgt
  · -- m < n
    have hlog : Real.log m ≤ Real.log n := Real.log_le_log hmR (by exact_mod_cast hlt.le)
    rw [abs_of_nonneg (by linarith : 0 ≤ Real.log n - Real.log m)]
    have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlt.le
    have hstep := log_sub_log_ge_div_w8n4z (a := (m : ℝ)) (b := (n : ℝ)) hmR hmnR
    have hdvd : q ∣ n - m := hmod.symm.dvd'
    have hqle : q ≤ n - m := Nat.le_of_dvd (by omega) hdvd
    have hqleR : (q : ℝ) ≤ (n : ℝ) - m := by
      have h1 : (q : ℝ) ≤ ((n - m : ℕ) : ℝ) := by exact_mod_cast hqle
      rwa [Nat.cast_sub hlt.le] at h1
    have hqdiv : (q : ℝ) / (2 * (n : ℝ)) ≤ ((n : ℝ) - m) / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hnR]
      have hmul1 : (q : ℝ) * n ≤ ((n : ℝ) - m) * n := mul_le_mul_of_nonneg_right hqleR hnR.le
      have hmul2 : ((n : ℝ) - m) * n ≤ ((n : ℝ) - m) * (2 * n) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ (n : ℝ) - m)
        linarith
      linarith
    calc min (1 / 2 : ℝ) ((q : ℝ) / (2 * (n : ℝ)))
        ≤ (q : ℝ) / (2 * (n : ℝ)) := min_le_right _ _
      _ ≤ ((n : ℝ) - m) / (n : ℝ) := hqdiv
      _ ≤ Real.log n - Real.log m := hstep
  · -- n < m
    have hlog : Real.log n ≤ Real.log m := Real.log_le_log hnR (by exact_mod_cast hgt.le)
    rw [abs_of_nonpos (by linarith : Real.log n - Real.log m ≤ 0), neg_sub]
    have hnmR : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgt.le
    have hstep := log_sub_log_ge_div_w8n4z (a := (n : ℝ)) (b := (m : ℝ)) hnR hnmR
    by_cases h2n : m ≤ 2 * n
    · have hdvd : q ∣ m - n := hmod.dvd'
      have hqle : q ≤ m - n := Nat.le_of_dvd (by omega) hdvd
      have hqleR : (q : ℝ) ≤ (m : ℝ) - n := by
        have h1 : (q : ℝ) ≤ ((m - n : ℕ) : ℝ) := by exact_mod_cast hqle
        rwa [Nat.cast_sub hgt.le] at h1
      have hmin : min (1 / 2 : ℝ) ((q : ℝ) / (2 * (n : ℝ))) ≤ (q : ℝ) / (2 * (n : ℝ)) :=
        min_le_right _ _
      have hqdiv : (q : ℝ) / (2 * (n : ℝ)) ≤ ((m : ℝ) - n) / (m : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hmR]
        have hmul1 : (q : ℝ) * m ≤ ((m : ℝ) - n) * m := mul_le_mul_of_nonneg_right hqleR hmR.le
        have hmul2 : ((m : ℝ) - n) * m ≤ ((m : ℝ) - n) * (2 * n) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ (m : ℝ) - n)
          exact_mod_cast h2n
        linarith
      exact hmin.trans (hqdiv.trans hstep)
    · push Not at h2n
      have h2nR : (2 * (n : ℝ)) ≤ (m : ℝ) := by exact_mod_cast h2n.le
      have hlog2 : Real.log 2 ≤ Real.log m - Real.log n := by
        have h2pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
        have hml := Real.log_le_log h2pos h2nR
        rw [Real.log_mul (by norm_num) hnR.ne'] at hml
        linarith
      have hminle : min (1 / 2 : ℝ) ((q : ℝ) / (2 * (n : ℝ))) ≤ (1 / 2 : ℝ) := min_le_left _ _
      have half_le : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h := Real.log_two_gt_d9
        norm_num at h ⊢
        linarith
      exact hminle.trans (half_le.trans hlog2)

section Zhan1122_lemma6_w8n4z_helpers
open Complex MeasureTheory intervalIntegral

private theorem mvt_sym_residue_w8n4z (q : ℕ) (hq : 0 < q) (r : ZMod q)
    (S : Finset ℕ) (b : ℕ → ℂ) (T : ℝ) (hT : 1 ≤ T)
    (hS : ∀ n ∈ S, 0 < n ∧ (n : ZMod q) = r) :
    ∫ t in (-T)..T, ‖∑ n ∈ S, b n * (n : ℂ) ^ (-((t : ℂ) * Complex.I))‖ ^ 2 ≤
      (2 + 6 * Real.pi) * ∑ n ∈ S, (T + (n : ℝ) / q) * ‖b n‖ ^ 2 := by
  set δ : ℕ → ℝ := fun n => min (1 / 2 : ℝ) ((q : ℝ) / (2 * (n : ℝ))) with hδdef
  have hS1 : ∀ n ∈ S, 1 ≤ n := fun n hn => (hS n hn).1
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hδeq : ∀ n : ℕ, δ n = min (1 / 2 : ℝ) ((q : ℝ) / (2 * (n : ℝ))) := by
    intro n; rw [hδdef]
  have hδpos : ∀ n ∈ S, 0 < δ n := by
    intro n hn
    rw [hδeq n]
    refine lt_min (by norm_num) ?_
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (hS n hn).1
    positivity
  have hgap : ∀ n ∈ S, ∀ m ∈ S, n ≠ m → δ n ≤ |Real.log n - Real.log m| := by
    intro n hn m hm hnm
    exact log_spacing_residue_w8n4z hq (hS n hn).1 (hS m hm).1 (hS n hn).2 (hS m hm).2 hnm.symm
  have hexp := LeanLab.BHP1997.SPLITLeaf521MVT.mvt_integral_expansion S b T hS1
  set I0 : ℝ := ∫ t in (-T)..T, ‖∑ n ∈ S, b n * (n : ℂ) ^ (-((t : ℂ) * I))‖ ^ 2 with hI0
  set Hx : ℂ := ∑ n ∈ S, ∑ m ∈ S.erase n,
        (b n * cexp (I * T * Real.log n)) *
          (starRingEnd ℂ) (b m * cexp (I * T * Real.log m)) /
            ((Real.log n - Real.log m : ℝ) : ℂ) with hHx
  set Hy : ℂ := ∑ n ∈ S, ∑ m ∈ S.erase n,
        (b n * cexp (-(I * T * Real.log n))) *
          (starRingEnd ℂ) (b m * cexp (-(I * T * Real.log m))) /
            ((Real.log n - Real.log m : ℝ) : ℂ) with hHy
  set A : ℝ := ∑ n ∈ S, ‖b n‖ ^ 2 with hA
  have hkey : (I0 : ℂ) = ((2 * T * A : ℝ) : ℂ) + (Hx - Hy) / I := by
    rw [hI0, hexp, hA]; push_cast; ring
  have hre : I0 = 2 * T * A + ((Hx - Hy) / I).re := by
    have := congrArg Complex.re hkey
    simpa using this
  have hW : ((Hx - Hy) / I).re ≤ ‖Hx‖ + ‖Hy‖ := by
    calc ((Hx - Hy) / I).re ≤ ‖(Hx - Hy) / I‖ := Complex.re_le_norm _
      _ = ‖Hx - Hy‖ := by rw [norm_div, Complex.norm_I, div_one]
      _ ≤ ‖Hx‖ + ‖Hy‖ := norm_sub_le _ _
  have hnx : ∀ n : ℕ, ‖b n * cexp (I * T * Real.log n)‖ = ‖b n‖ := by
    intro n
    rw [norm_mul, Complex.norm_exp]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    simp
  have hny : ∀ n : ℕ, ‖b n * cexp (-(I * T * Real.log n))‖ = ‖b n‖ := by
    intro n
    rw [norm_mul, Complex.norm_exp]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.neg_re]
    simp
  have hX := LeanLab.BHP1997.SPLITLeaf521MVT.mv_hilbert_inequality S (fun n => Real.log n) δ
    (fun n => b n * cexp (I * T * Real.log n)) hδpos hgap
  have hY := LeanLab.BHP1997.SPLITLeaf521MVT.mv_hilbert_inequality S (fun n => Real.log n) δ
    (fun n => b n * cexp (-(I * T * Real.log n))) hδpos hgap
  simp only [hnx] at hX
  simp only [hny] at hY
  have hδclose : ∀ n ∈ S, (1 : ℝ) / δ n ≤ 2 * (T + (n : ℝ) / q) := by
    intro n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (hS n hn).1
    rw [hδeq n]
    rcases le_total (1 / 2 : ℝ) ((q : ℝ) / (2 * (n : ℝ))) with hcase | hcase
    · rw [min_eq_left hcase]
      have : (0 : ℝ) ≤ (n : ℝ) / q := by positivity
      norm_num
      linarith
    · rw [min_eq_right hcase]
      have hpos : (0 : ℝ) < (q : ℝ) / (2 * (n : ℝ)) := by positivity
      rw [one_div, inv_div]
      have e : (2 * (n : ℝ)) / q = 2 * ((n : ℝ) / q) := by ring
      rw [e]
      have : 0 ≤ 2 * T := by linarith
      nlinarith
  have hδb : ∑ n ∈ S, ‖b n‖ ^ 2 / δ n ≤
      2 * ∑ n ∈ S, (T + (n : ℝ) / q) * ‖b n‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    have hc := hδclose n hn
    have hsq : 0 ≤ ‖b n‖ ^ 2 := by positivity
    calc ‖b n‖ ^ 2 / δ n = (1 / δ n) * ‖b n‖ ^ 2 := by
          rw [div_eq_mul_inv, div_eq_mul_inv, one_mul, mul_comm]
      _ ≤ (2 * (T + (n : ℝ) / q)) * ‖b n‖ ^ 2 := by gcongr
      _ = 2 * ((T + (n : ℝ) / q) * ‖b n‖ ^ 2) := by ring
  have hfin : 2 * T * A + 3 * Real.pi * (2 * ∑ n ∈ S, (T + (n : ℝ) / q) * ‖b n‖ ^ 2)
      ≤ (2 + 6 * Real.pi) * ∑ n ∈ S, (T + (n : ℝ) / q) * ‖b n‖ ^ 2 := by
    set W1 := ∑ n ∈ S, T * ‖b n‖ ^ 2 with hW1
    set W2 := ∑ n ∈ S, (T + (n : ℝ) / q) * ‖b n‖ ^ 2 with hW2
    have hTa : 2 * T * A = 2 * W1 := by
      rw [hW1]
      simp only [hA, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      ring
    have hle : W1 ≤ W2 := by
      rw [hW1, hW2]
      apply Finset.sum_le_sum
      intro n _
      have hnn : (0 : ℝ) ≤ (n : ℝ) / q := by
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        positivity
      have hsq : 0 ≤ ‖b n‖ ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_right (by linarith) hsq
    rw [hTa]
    calc 2 * W1 + 3 * Real.pi * (2 * W2) = 2 * W1 + 6 * Real.pi * W2 := by ring
      _ ≤ 2 * W2 + 6 * Real.pi * W2 := by linarith
      _ = (2 + 6 * Real.pi) * W2 := by ring
  calc I0 = 2 * T * A + ((Hx - Hy) / I).re := hre
    _ ≤ 2 * T * A + (‖Hx‖ + ‖Hy‖) := by linarith [hW]
    _ ≤ 2 * T * A + 3 * Real.pi * ∑ n ∈ S, ‖b n‖ ^ 2 / δ n := by
        have h1 : ‖Hx‖ ≤ 3 * Real.pi / 2 * ∑ n ∈ S, ‖b n‖ ^ 2 / δ n := hX
        have h2 : ‖Hy‖ ≤ 3 * Real.pi / 2 * ∑ n ∈ S, ‖b n‖ ^ 2 / δ n := hY
        linarith
    _ ≤ 2 * T * A + 3 * Real.pi * (2 * ∑ n ∈ S, (T + (n : ℝ) / q) * ‖b n‖ ^ 2) := by
        have hpi : 0 ≤ 3 * Real.pi := by positivity
        have hm := mul_le_mul_of_nonneg_left hδb hpi
        linarith [hm]
    _ ≤ (2 + 6 * Real.pi) * ∑ n ∈ S, (T + (n : ℝ) / q) * ‖b n‖ ^ 2 := hfin

private theorem mv_one_class_witness_w8n4z :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ), 0 < q → ∀ (r : ZMod q) (S : Finset ℕ) (b : ℕ → ℂ)
      (T U : ℝ), 1 ≤ T → (∀ n ∈ S, 0 < n ∧ (n : ZMod q) = r) →
      ∫ t in U..(U + T), ‖∑ n ∈ S, b n * (n : ℂ) ^ (-((t : ℂ) * Complex.I))‖ ^ 2 ≤
        C * ∑ n ∈ S, (T + (n : ℝ) / q) * ‖b n‖ ^ 2 := by
  refine ⟨2 + 6 * Real.pi, by positivity, ?_⟩
  intro q hq r S b T U hT hS
  set b' : ℕ → ℂ := fun n => b n * (n : ℂ) ^ (-((U : ℂ) * Complex.I)) with hb'
  have hpt : ∀ s : ℝ,
      (fun t : ℝ => ‖∑ n ∈ S, b n * (n : ℂ) ^ (-((t : ℂ) * Complex.I))‖ ^ 2) (U + s) =
        ‖∑ n ∈ S, b' n * (n : ℂ) ^ (-((s : ℂ) * Complex.I))‖ ^ 2 := by
    intro s
    have hsum : (∑ n ∈ S, b n * (n : ℂ) ^ (-((((U + s : ℝ) : ℂ)) * Complex.I))) =
        ∑ n ∈ S, b' n * (n : ℂ) ^ (-((s : ℂ) * Complex.I)) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hn0 : (n : ℂ) ≠ 0 := by
        have hpos : 0 < n := (hS n hn).1
        exact_mod_cast (show n ≠ 0 by omega)
      have harg : -((((U + s : ℝ) : ℂ)) * Complex.I) =
          -((U : ℂ) * Complex.I) + -((s : ℂ) * Complex.I) := by
        push_cast; ring
      dsimp only [b']
      rw [harg, Complex.cpow_add _ _ hn0]
      ring
    change ‖∑ n ∈ S, b n * (n : ℂ) ^ (-((((U + s : ℝ) : ℂ)) * Complex.I))‖ ^ 2 =
      ‖∑ n ∈ S, b' n * (n : ℂ) ^ (-((s : ℂ) * Complex.I))‖ ^ 2
    rw [hsum]
  have hshift : ∫ t in U..(U + T),
        ‖∑ n ∈ S, b n * (n : ℂ) ^ (-((t : ℂ) * Complex.I))‖ ^ 2 =
      ∫ s in (0 : ℝ)..T,
        ‖∑ n ∈ S, b' n * (n : ℂ) ^ (-((s : ℂ) * Complex.I))‖ ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_add_left (f := fun t : ℝ =>
      ‖∑ n ∈ S, b n * (n : ℂ) ^ (-((t : ℂ) * Complex.I))‖ ^ 2) (a := 0) (b := T) U
    simp only [add_zero] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr (fun s _ => hpt s)
  have hcont : Continuous (fun s : ℝ =>
      ‖∑ n ∈ S, b' n * (n : ℂ) ^ (-((s : ℂ) * Complex.I))‖ ^ 2) := by
    apply Continuous.pow
    apply Continuous.norm
    apply continuous_finsetSum
    intro n hn
    have hn0 : (n : ℂ) ≠ 0 := by
      have hpos : 0 < n := (hS n hn).1
      exact_mod_cast (show n ≠ 0 by omega)
    exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hn0))
  have hmono : ∫ s in (0 : ℝ)..T,
        ‖∑ n ∈ S, b' n * (n : ℂ) ^ (-((s : ℂ) * Complex.I))‖ ^ 2 ≤
      ∫ s in (-T)..T,
        ‖∑ n ∈ S, b' n * (n : ℂ) ^ (-((s : ℂ) * Complex.I))‖ ^ 2 := by
    exact intervalIntegral.integral_mono_interval (c := -T) (d := T) (a := 0) (b := T)
      (by linarith) (by linarith) le_rfl
      (Filter.Eventually.of_forall (fun x => by positivity))
      (hcont.intervalIntegrable (-T) T)
  have hb'_norm : ∀ n ∈ S, ‖b' n‖ = ‖b n‖ := by
    intro n hn
    dsimp only [b']
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (hS n hn).1]
    have hre : (-((U : ℂ) * Complex.I)).re = 0 := by
      simp [Complex.mul_re]
    rw [hre, Real.rpow_zero, mul_one]
  have hsym := mvt_sym_residue_w8n4z q hq r S b' T hT hS
  have hsum_eq : ∑ n ∈ S, (T + (n : ℝ) / q) * ‖b' n‖ ^ 2 =
      ∑ n ∈ S, (T + (n : ℝ) / q) * ‖b n‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [hb'_norm n hn]
  calc ∫ t in U..(U + T), ‖∑ n ∈ S, b n * (n : ℂ) ^ (-((t : ℂ) * Complex.I))‖ ^ 2
      = ∫ s in (0 : ℝ)..T, ‖∑ n ∈ S, b' n * (n : ℂ) ^ (-((s : ℂ) * Complex.I))‖ ^ 2 := hshift
    _ ≤ ∫ s in (-T)..T, ‖∑ n ∈ S, b' n * (n : ℂ) ^ (-((s : ℂ) * Complex.I))‖ ^ 2 := hmono
    _ ≤ (2 + 6 * Real.pi) * ∑ n ∈ S, (T + (n : ℝ) / q) * ‖b' n‖ ^ 2 := hsym
    _ = (2 + 6 * Real.pi) * ∑ n ∈ S, (T + (n : ℝ) / q) * ‖b n‖ ^ 2 := by rw [hsum_eq]


private theorem char_inv_mul_sum_w8n4z (q : ℕ) [NeZero q] (r s : ZMod q) :
    ∑ χ : DirichletCharacter ℂ q, χ⁻¹ s * χ r =
      if s = r ∧ IsUnit s then (q.totient : ℂ) else 0 := by
  by_cases hs : IsUnit s
  · obtain ⟨u, rfl⟩ := hs
    have h1 : ∀ χ : DirichletCharacter ℂ q, χ⁻¹ (u : ZMod q) * χ r = χ (((u⁻¹ : (ZMod q)ˣ) :
        ZMod q) * r) := by
      intro χ
      rw [MulChar.inv_apply, Ring.inverse_unit, map_mul]
    simp only [h1, DirichletCharacter.sum_characters_eq, Units.inv_mul_eq_one]
    simp
  · have h0 : ∀ χ : DirichletCharacter ℂ q, χ⁻¹ s = 0 := fun χ => MulChar.map_nonunit _ hs
    simp [h0, hs]

private theorem char_orth_sq_w8n4z (q : ℕ) [NeZero q] (B : ZMod q → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ r, χ r * B r‖ ^ 2 =
      (q.totient : ℝ) * ∑ r ∈ univ.filter IsUnit, ‖B r‖ ^ 2 := by
  apply Complex.ofReal_injective
  have key : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
    intro z; rw [Complex.mul_conj']; push_cast; ring
  have hc : ∀ (χ : DirichletCharacter ℂ q) (s : ZMod q), (starRingEnd ℂ) (χ s) = χ⁻¹ s :=
    fun χ s => MulChar.star_apply' χ s
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_natCast]
  simp only [key, map_sum, map_mul, hc, Finset.sum_mul_sum]
  have e1 : ∀ χ : DirichletCharacter ℂ q, ∑ r, ∑ s, χ r * B r * (χ⁻¹ s * (starRingEnd ℂ) (B s)) =
      ∑ r, ∑ s, B r * (starRingEnd ℂ) (B s) * (χ⁻¹ s * χ r) := by
    intro χ; refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_; ring
  simp only [e1]
  rw [Finset.sum_comm]
  simp only [fun r => Finset.sum_comm (s := (univ : Finset (DirichletCharacter ℂ q)))
    (t := (univ : Finset (ZMod q))) (f := fun χ s => B r * (starRingEnd ℂ) (B s) * (χ⁻¹ s * χ r)),
    ← Finset.mul_sum, char_inv_mul_sum_w8n4z]
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single r]
  · by_cases hr : IsUnit r <;> simp [hr]; ring
  · intro s _ hsr; simp [hsr]
  · simp

private theorem fiber_char_sum_w8n4z (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (I : Finset ℕ) (f : ℕ → ℂ) :
    ∑ n ∈ I, f n * χ n = ∑ r, χ r * ∑ n ∈ I.filter (fun n : ℕ => (n : ZMod q) = r), f n := by
  rw [← Finset.sum_fiberwise I (fun n : ℕ => (n : ZMod q))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [(Finset.mem_filter.1 hn).2]; ring

private theorem lemma6_of_mv_w8n4z
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ), 0 < q → ∀ (r : ZMod q) (S : Finset ℕ) (b : ℕ → ℂ)
      (T U : ℝ), 1 ≤ T → (∀ n ∈ S, 0 < n ∧ (n : ZMod q) = r) →
      ∫ t in U..(U + T), ‖∑ n ∈ S, b n * (n : ℂ) ^ (-((t : ℂ) * Complex.I))‖ ^ 2 ≤
        C * ∑ n ∈ S, (T + (n : ℝ) / q) * ‖b n‖ ^ 2) : Lemma6 := by
  obtain ⟨C, hC0, hC⟩ := h
  refine ⟨C, fun q _ M Nn c T U σ hT => ?_⟩
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  set I := Finset.Icc (M + 1) (M + Nn) with hI
  have hpos : ∀ n ∈ I, 0 < n := fun n hn => by
    rw [hI, Finset.mem_Icc] at hn; omega
  set b : ℕ → ℂ := fun n => c n * (n : ℂ) ^ (-(σ : ℂ)) with hb
  set G : ZMod q → ℝ → ℝ := fun r t =>
    ‖∑ n ∈ I.filter (fun n : ℕ => (n : ZMod q) = r), b n * (n : ℂ) ^ (-((t : ℂ) * Complex.I))‖ ^ 2
    with hG
  have hpt : ∀ t : ℝ, ∑ χ : DirichletCharacter ℂ q,
      ‖∑ n ∈ I, c n * χ n * (n : ℂ) ^ (-((σ : ℂ) + t * Complex.I))‖ ^ 2 =
      (q.totient : ℝ) * ∑ r ∈ univ.filter IsUnit, G r t := by
    intro t
    have e : ∀ χ : DirichletCharacter ℂ q,
        ∑ n ∈ I, c n * χ n * (n : ℂ) ^ (-((σ : ℂ) + t * Complex.I)) =
        ∑ n ∈ I, (b n * (n : ℂ) ^ (-((t : ℂ) * Complex.I))) * χ n := by
      intro χ
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (hpos n hn).ne'
      rw [show -((σ : ℂ) + t * Complex.I) = -(σ : ℂ) + -((t : ℂ) * Complex.I) by ring,
        Complex.cpow_add _ _ hn0, hb]
      ring
    simp only [e, fiber_char_sum_w8n4z]
    exact char_orth_sq_w8n4z q _
  have hcont : ∀ r, Continuous (G r) := by
    intro r
    refine Continuous.pow (Continuous.norm (continuous_finsetSum _ fun n hn => ?_)) 2
    have hn0 : (n : ℂ) ≠ 0 := by
      exact_mod_cast (hpos n (Finset.mem_filter.1 hn).1).ne'
    exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hn0))
  rw [intervalIntegral.integral_congr (g := fun t => (q.totient : ℝ) *
      ∑ r ∈ univ.filter IsUnit, G r t) (fun t _ => hpt t)]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun r _ => (hcont r).intervalIntegrable _ _)]
  have hbn : ∀ n ∈ I, ‖b n‖ ^ 2 = ‖c n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) := by
    intro n hn
    rw [hb]
    simp only
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (hpos n hn), mul_pow]
    congr 1
    simp only [Complex.neg_re, Complex.ofReal_re]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    ring_nf
  set F : ℕ → ℝ := fun n => (T + n / q) * ‖b n‖ ^ 2 with hF
  have hF0 : ∀ n, 0 ≤ F n := fun n => by
    rw [hF]; have : (0 : ℝ) ≤ n / q := by positivity
    have : 0 ≤ T := by linarith
    positivity
  have step1 : ∑ r ∈ univ.filter IsUnit, ∫ t in U..(U + T), G r t ≤
      ∑ r ∈ univ.filter IsUnit, C * ∑ n ∈ I.filter (fun n : ℕ => (n : ZMod q) = r), F n := by
    refine Finset.sum_le_sum fun r _ => ?_
    exact hC q hq r _ b T U hT fun n hn =>
      ⟨hpos n (Finset.mem_filter.1 hn).1, (Finset.mem_filter.1 hn).2⟩
  have step2 : ∑ r ∈ univ.filter IsUnit, C * ∑ n ∈ I.filter (fun n : ℕ => (n : ZMod q) = r), F n ≤
      C * ∑ n ∈ I, F n := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    rw [← Finset.sum_fiberwise I (fun n : ℕ => (n : ZMod q)) F]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun r _ _ => Finset.sum_nonneg fun n _ => hF0 n
  have htot : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have htot0 : (0 : ℝ) ≤ q.totient := by positivity
  have step3 : (q.totient : ℝ) * (C * ∑ n ∈ I, F n) ≤
      C * ∑ n ∈ I, (q * T + n) * ‖c n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) := by
    rw [mul_left_comm, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn => ?_) hC0
    rw [hF]
    simp only
    rw [hbn n hn]
    have hX : 0 ≤ ‖c n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) := by positivity
    have hk : (q.totient : ℝ) * (T + n / q) ≤ q * T + n := by
      have hT0 : 0 ≤ T := by linarith
      have h1 : (q.totient : ℝ) * T ≤ q * T := mul_le_mul_of_nonneg_right htot hT0
      have h2 : (q.totient : ℝ) * (n / q) ≤ n := by
        rw [mul_div_assoc', div_le_iff₀ hqR]
        exact mul_le_mul_of_nonneg_left htot (Nat.cast_nonneg n) |>.trans_eq' (by ring)
      nlinarith
    calc (q.totient : ℝ) * ((T + n / q) * (‖c n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)))
        = ((q.totient : ℝ) * (T + n / q)) * (‖c n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)) := by ring
      _ ≤ (q * T + n) * (‖c n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)) := mul_le_mul_of_nonneg_right hk hX
      _ = (q * T + n) * ‖c n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) := by ring
  calc (q.totient : ℝ) * ∑ r ∈ univ.filter IsUnit, ∫ t in U..(U + T), G r t
      ≤ (q.totient : ℝ) * (C * ∑ n ∈ I, F n) :=
        mul_le_mul_of_nonneg_left (step1.trans step2) htot0
    _ ≤ _ := step3

private theorem zhan_lemma6_proof_w8n4z : Lemma6 :=
  lemma6_of_mv_w8n4z mv_one_class_witness_w8n4z

end Zhan1122_lemma6_w8n4z_helpers


/-- LEAF: Lemma 6, page 262, cited [9], mean value theorem for Dirichlet polynomials with
characters. Class MEDIUM. -/
theorem zhan_lemma6_leaf : Lemma6 := zhan_lemma6_proof_w8n4z

section Zhan1122_lemma7_w8n4z_helpers
open Complex MeasureTheory intervalIntegral
open LeanLab.BHP1997.Decomp530a

private theorem weighted_interp_uniform_w8n4z {δ : ℝ} (hδ : 0 < δ)
    (hδhalf : δ < 1 / 2) :
    ∀ (Q A : ℝ), 1 ≤ Q → 0 < A →
      ∀ f : ℂ → ℂ, Differentiable ℂ f →
      (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ s : ℂ,
        -δ ≤ s.re → s.re ≤ 1 + δ → ‖f s‖ ≤ C * Real.exp (|s.im| ^ c)) →
      (∀ t : ℝ, ‖f (((-δ : ℝ) : ℂ) + t * I)‖ ≤
        A * (Q * (|t| + 2)) ^ (1 / 2 + δ)) →
      (∀ t : ℝ, ‖f (((1 + δ : ℝ) : ℂ) + t * I)‖ ≤ A) →
      ∀ σ t : ℝ, -δ ≤ σ → σ ≤ 1 + δ →
        ‖f ((σ : ℂ) + t * I)‖ ≤
          (3 * Real.exp 4) * A * (Q * (|t| + 1)) ^ ((1 + δ - σ) / 2) := by
  intro Q A hQ hA f hf hg hleft hright σ t hσ0 hσ1
  obtain ⟨C, c, hC, hc, hg⟩ := hg
  let K : ℝ := 3 * Real.exp 4
  let P : ℝ := Q * (|t| + 1)
  let a : ℝ := 1 / 2 + δ
  let g : ℂ → ℂ := fun z => f (z + t * I) * Complex.exp ((z - σ) ^ 2)
  have hK : 0 < K := by dsimp [K]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have ha1 : a ≤ 1 := by dsimp [a]; linarith
  have h4 (z : ℂ) (hz : -δ ≤ z.re ∧ z.re ≤ 1 + δ) : (z.re - σ) ^ 2 ≤ 4 := by
    have hp := mul_nonneg (by linarith : 0 ≤ 2 - (z.re - σ))
      (by linarith : 0 ≤ 2 + (z.re - σ))
    nlinarith
  have hdamp (z : ℂ) (hz : -δ ≤ z.re ∧ z.re ≤ 1 + δ) :
      (|z.im| + 2) * Real.exp ((z.re - σ) ^ 2 - z.im ^ 2) ≤ K := by
    calc
      _ ≤ (|z.im| + 2) * Real.exp (4 - z.im ^ 2) := by
        gcongr
        exact h4 z hz
      _ = Real.exp 4 * ((|z.im| + 2) * Real.exp (-(z.im ^ 2))) := by
        rw [sub_eq_add_neg, Real.exp_add]
        ring
      _ ≤ Real.exp 4 * 3 := mul_le_mul_of_nonneg_left (gaussian_linear_decay z.im) (Real.exp_pos _).le
      _ = K := by dsimp [K]; ring
  have hgl (z : ℂ) (hz : z.re = -δ) : ‖g z‖ ≤ K * A * P ^ a := by
    have he : z + t * I = (((-δ : ℝ) : ℂ) + ((z.im + t : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp [hz]
    have hl := hleft (z.im + t)
    have hheight : |z.im + t| + 2 ≤ (|t| + 1) * (|z.im| + 2) := by
      have hh := abs_add_le z.im t
      nlinarith [abs_nonneg z.im, abs_nonneg t]
    have hp : (Q * (|z.im + t| + 2)) ^ a ≤ P ^ a * (|z.im| + 2) := by
      calc
        _ ≤ (P * (|z.im| + 2)) ^ a := by
          apply Real.rpow_le_rpow (by positivity) _ ha
          dsimp [P]
          nlinarith
        _ = P ^ a * (|z.im| + 2) ^ a := Real.mul_rpow hP.le (by positivity)
        _ ≤ P ^ a * (|z.im| + 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le (by linarith [abs_nonneg z.im]) ha1)
            (Real.rpow_nonneg hP.le _)
    have hn : ‖f (z + t * I)‖ ≤ (A * P ^ a) * (|z.im| + 2) := by
      rw [he]
      calc
        _ ≤ A * (P ^ a * (|z.im| + 2)) := hl.trans (mul_le_mul_of_nonneg_left hp hA.le)
        _ = _ := by ring
    change ‖f (z + t * I) * Complex.exp ((z - σ) ^ 2)‖ ≤ _
    rw [localized_norm]
    calc
      _ ≤ ((A * P ^ a) * (|z.im| + 2)) * Real.exp ((z.re - σ) ^ 2 - z.im ^ 2) :=
        mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le
      _ = (A * P ^ a) * ((|z.im| + 2) * Real.exp ((z.re - σ) ^ 2 - z.im ^ 2)) := by ring
      _ ≤ (A * P ^ a) * K := mul_le_mul_of_nonneg_left
        (hdamp z (by constructor <;> rw [hz] <;> linarith)) (by positivity)
      _ = _ := by ring
  have hgr (z : ℂ) (hz : z.re = 1 + δ) : ‖g z‖ ≤ K * A := by
    have he : z + t * I = (((1 + δ : ℝ) : ℂ) + ((z.im + t : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp [hz]
    have hr : ‖f (z + t * I)‖ ≤ A := by rw [he]; exact hright (z.im + t)
    have hr4 := h4 z (by constructor <;> rw [hz] <;> linarith)
    change ‖f (z + t * I) * Complex.exp ((z - σ) ^ 2)‖ ≤ _
    rw [localized_norm]
    calc
      _ ≤ A * Real.exp 4 := mul_le_mul hr (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg z.im]))
        (Real.exp_pos _).le hA.le
      _ ≤ K * A := by dsimp [K]; nlinarith [Real.exp_pos 4]
  have hgd : Differentiable ℂ g := by
    dsimp [g]
    exact (hf.comp (by fun_prop)).mul (by fun_prop)
  have hgg (z : ℂ) (hzl : -δ ≤ z.re) (hzu : z.re ≤ 1 + δ) :
      ‖g z‖ ≤ (C * Real.exp 4) * Real.exp (|z.im + t| ^ c) := by
    have hh := hg (z + t * I) (by simpa using hzl) (by simpa using hzu)
    simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero] at hh
    change ‖f (z + t * I) * Complex.exp ((z - σ) ^ 2)‖ ≤ _
    rw [localized_norm]
    calc
      _ ≤ (C * Real.exp (|z.im + t| ^ c)) * Real.exp 4 :=
        mul_le_mul hh (Real.exp_le_exp.mpr (by nlinarith [h4 z ⟨hzl, hzu⟩, sq_nonneg z.im]))
          (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  have hi := finite_order_three_lines (l := -δ) (u := 1 + δ) (a := K * A * P ^ a)
    (b := K * A) (C := C * Real.exp 4) (c := c) (t₀ := t)
    (by linarith) (by positivity) (by positivity) (by positivity) hc g hgd hgg hgl hgr
    (z := (σ : ℂ)) (by simpa using hσ0) (by simpa using hσ1)
  simp only [g, sub_self, zero_pow (by norm_num : 2 ≠ 0), Complex.exp_zero, mul_one,
    ofReal_re, sub_neg_eq_add] at hi
  let w : ℝ := (σ + δ) / (1 + 2 * δ)
  have hden : 1 + δ + δ = 1 + 2 * δ := by ring
  rw [hden] at hi
  change ‖f ((σ : ℂ) + t * I)‖ ≤ (K * A * P ^ a) ^ (1 - w) * (K * A) ^ w at hi
  have hex : a * (1 - w) = (1 + δ - σ) / 2 := by
    dsimp [a, w]
    field_simp [show 1 + 2 * δ ≠ 0 by linarith]
    ring
  have hKA : 0 < K * A := mul_pos hK hA
  have halg : (K * A * P ^ a) ^ (1 - w) * (K * A) ^ w =
      K * A * P ^ ((1 + δ - σ) / 2) := by
    rw [Real.mul_rpow hKA.le (Real.rpow_nonneg hP.le a), ← Real.rpow_mul hP.le, hex]
    calc
      _ = ((K * A) ^ (1 - w) * (K * A) ^ w) * P ^ ((1 + δ - σ) / 2) := by ring
      _ = _ := by rw [← Real.rpow_add hKA, sub_add_cancel, Real.rpow_one]
  exact hi.trans_eq halg


private lemma exp3_lt_27_w8n4z : Real.exp 3 < 27 := by
  have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  have he : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
  rw [he]
  nlinarith

private lemma log_two_ge_half_w8n4z : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_two_gt_d9
  norm_num at h ⊢
  linarith

private theorem regpart_strip_bound_w8n4z {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ < 1 / 2)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∀ s : ℂ, -δ ≤ s.re → s.re ≤ 1 + δ →
      ‖regularPart χ s‖ ≤
        (3 * Real.exp 4) * (5 + 4 / δ) *
          ((q : ℝ) * (|s.im| + 1)) ^ ((1 + δ - s.re) / 2) := by
  intro s hsl hsu
  have hq1 : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hγ : ∀ (d : ℕ) [NeZero d] (ψ : DirichletCharacter ℂ d) (u : ℂ), u.re = -δ →
      ‖ψ⁻¹.gammaFactor (1 - u) / ψ.gammaFactor u‖ ≤
        1 * (|u.im| + 2) ^ (1 / 2 + δ) := by
    intro d _ ψ u hu
    simpa only [one_mul] using
      gamma_quotient_normalization hδ hδhalf leaf_rademacher_gamma_ratio ψ u hu
  have hleft : ∀ t : ℝ, ‖regularPart χ (((-δ : ℝ) : ℂ) + t * I)‖ ≤
      (5 + 4 / δ) * ((q : ℝ) * (|t| + 2)) ^ (1 / 2 + δ) := by
    intro t
    let u : ℂ := ((-δ : ℝ) : ℂ) + t * I
    have hure : u.re = -δ := by simp [u]
    have huim : u.im = t := by simp [u]
    have hu1 : u ≠ 1 := by
      intro h
      have hh := congrArg Complex.re h
      rw [hure] at hh
      simp at hh
      linarith
    have hL := all_character_left_bound hδ (by norm_num : (0 : ℝ) ≤ 1) hγ χ t
    have hreg := (pole_norm_bounds χ hu1).1
    have hd : (1 : ℝ) ≤ ‖u - 1‖ := by
      have hh := Complex.abs_re_le_norm (u - 1)
      have hre : (u - 1).re = -δ - 1 := by simp [u]
      rw [hre, abs_of_nonpos (by linarith : -δ - 1 ≤ 0)] at hh
      linarith
    have hp : 1 / ‖u - 1‖ ≤ 1 := by
      simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hd
    have hbase : (1 : ℝ) ≤ ((q : ℝ) * (|t| + 2)) ^ (1 / 2 + δ) := by
      apply Real.one_le_rpow
      · have : (0 : ℝ) ≤ |t| := abs_nonneg t
        nlinarith
      · linarith
    have hB : 4 * (1 + 1 / δ) + 1 = 5 + 4 / δ := by ring
    have hLeq : ‖χ.LFunction u‖ ≤
        (4 * (1 + 1 / δ)) * ((q : ℝ) * (|t| + 2)) ^ (1 / 2 + δ) := by
      change ‖χ.LFunction (((-δ : ℝ) : ℂ) + t * I)‖ ≤ _
      simpa only [mul_one] using hL
    calc ‖regularPart χ u‖ ≤ ‖χ.LFunction u‖ + 1 / ‖u - 1‖ := by
          simpa only [u] using hreg
      _ ≤ (4 * (1 + 1 / δ)) * ((q : ℝ) * (|t| + 2)) ^ (1 / 2 + δ) + 1 := by linarith
      _ ≤ (4 * (1 + 1 / δ) + 1) * ((q : ℝ) * (|t| + 2)) ^ (1 / 2 + δ) := by
          nlinarith [hbase, hLeq]
      _ = (5 + 4 / δ) * ((q : ℝ) * (|t| + 2)) ^ (1 / 2 + δ) := by rw [hB]
  have hright : ∀ t : ℝ, ‖regularPart χ (((1 + δ : ℝ) : ℂ) + t * I)‖ ≤ 5 + 4 / δ := by
    intro t
    have h0 := regularPart_right_bound hδ χ t
    have hpos : (0 : ℝ) < 1 / δ := one_div_pos.mpr hδ
    have hrew : (2 : ℝ) / δ = 2 * (1 / δ) := by ring
    have hrew2 : (4 : ℝ) / δ = 4 * (1 / δ) := by ring
    rw [hrew] at h0
    rw [hrew2]
    linarith
  obtain ⟨C, c, hC, hc, hg⟩ := leaf_regularPart_finite_order_growth hδ hδhalf χ
  have hmain := weighted_interp_uniform_w8n4z hδ hδhalf q (5 + 4 / δ) hq1 (by positivity)
    (regularPart χ) (regularPart_entire χ) ⟨C, c, hC, hc, hg⟩ hleft hright s.re s.im hsl hsu
  rw [Complex.re_add_im] at hmain
  exact hmain

private theorem LFunction_strip_bound_w8n4z {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ < 1 / 2)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∀ s : ℂ, -δ ≤ s.re → s.re ≤ 1 + δ → 1 ≤ |s.im| →
      ‖χ.LFunction s‖ ≤
        ((3 * Real.exp 4) * (5 + 4 / δ) + 1) *
          ((q : ℝ) * (|s.im| + 2)) ^ ((1 + δ - s.re) / 2) := by
  intro s hsl hsu him
  have hq1 : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at him
    norm_num at him
  have hE : 0 ≤ (1 + δ - s.re) / 2 := by linarith
  have hbase : (1 : ℝ) ≤ (q : ℝ) * (|s.im| + 2) := by
    have hmul : (1 : ℝ) * 2 ≤ (q : ℝ) * (|s.im| + 2) :=
      mul_le_mul hq1 (by linarith [abs_nonneg s.im]) (by norm_num) (Nat.cast_nonneg q)
    linarith
  have hpow1 : (1 : ℝ) ≤ ((q : ℝ) * (|s.im| + 2)) ^ ((1 + δ - s.re) / 2) :=
    Real.one_le_rpow hbase hE
  have hreg := regpart_strip_bound_w8n4z hδ hδhalf χ s hsl hsu
  have hbasele : (q : ℝ) * (|s.im| + 1) ≤ (q : ℝ) * (|s.im| + 2) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
    linarith [abs_nonneg s.im]
  have hreg2 : ‖regularPart χ s‖ ≤
      (3 * Real.exp 4) * (5 + 4 / δ) * ((q : ℝ) * (|s.im| + 2)) ^ ((1 + δ - s.re) / 2) := by
    refine hreg.trans ?_
    apply mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.rpow_le_rpow (by positivity) hbasele hE
  have hL := (pole_norm_bounds χ hs1).2
  have hd : (1 : ℝ) ≤ ‖s - 1‖ := by
    have hh := Complex.abs_im_le_norm (s - 1)
    simp only [sub_im, one_im, sub_zero] at hh
    linarith
  have hp : 1 / ‖s - 1‖ ≤ 1 := by
    simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hd
  calc ‖χ.LFunction s‖ ≤ ‖regularPart χ s‖ + 1 / ‖s - 1‖ := hL
    _ ≤ (3 * Real.exp 4) * (5 + 4 / δ) *
          ((q : ℝ) * (|s.im| + 2)) ^ ((1 + δ - s.re) / 2) + 1 := by linarith
    _ ≤ ((3 * Real.exp 4) * (5 + 4 / δ) + 1) *
          ((q : ℝ) * (|s.im| + 2)) ^ ((1 + δ - s.re) / 2) := by
        nlinarith [hpow1, hreg2]

private lemma target_rpow_ge_inv27_w8n4z {q : ℕ} [NeZero q] {T ε σ : ℝ}
    (hε : 0 < ε) (hT : 2 ≤ T) (hσ1 : 1 / 2 ≤ σ)
    (hσ2 : σ ≤ 1 + 1 / Real.log ((q : ℝ) * T)) (hLle : Real.log ((q : ℝ) * T) ≤ 3) :
    (1 / 27 : ℝ) ≤ ((q : ℝ) * T) ^ ((1 - σ) / 2 + ε) := by
  have hq1 : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqT2 : (2 : ℝ) ≤ (q : ℝ) * T := by
    have hmul : (1 : ℝ) * 2 ≤ (q : ℝ) * T := mul_le_mul hq1 hT (by norm_num) (Nat.cast_nonneg q)
    linarith
  have hqT1 : (1 : ℝ) ≤ (q : ℝ) * T := by linarith
  have hqTpos : (0 : ℝ) < (q : ℝ) * T := by linarith
  set L : ℝ := Real.log ((q : ℝ) * T) with hL
  have hLpos : 0 < L := Real.log_pos (by linarith)
  have hLge : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hqT2
  have hLhalf : (1 / 2 : ℝ) ≤ L := (log_two_ge_half_w8n4z).trans hLge
  have hinv : 1 / L ≤ 2 := by
    rw [div_le_iff₀ hLpos]
    linarith
  have hσ3 : σ ≤ 3 := by
    have h2 : 1 / Real.log ((q : ℝ) * T) ≤ 2 := by simpa [hL] using hinv
    linarith
  have hexp : (-1 : ℝ) ≤ (1 - σ) / 2 + ε := by nlinarith
  have hmono := Real.rpow_le_rpow_of_exponent_le hqT1 hexp
  have hqT27 : (q : ℝ) * T < 27 := by
    have hle : (q : ℝ) * T ≤ Real.exp 3 := by
      rw [← Real.exp_log hqTpos]
      exact Real.exp_le_exp.mpr hLle
    exact lt_of_le_of_lt hle exp3_lt_27_w8n4z
  have hinvge : (1 / 27 : ℝ) ≤ ((q : ℝ) * T)⁻¹ := by
    have h3 : (q : ℝ) * T ≤ 27 := le_of_lt hqT27
    simpa only [one_div] using one_div_le_one_div_of_le hqTpos h3
  calc (1 / 27 : ℝ) ≤ ((q : ℝ) * T)⁻¹ := hinvge
    _ = ((q : ℝ) * T) ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
    _ ≤ ((q : ℝ) * T) ^ ((1 - σ) / 2 + ε) := hmono

private lemma LFunction_diffContOnCl_ball_w8n4z {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} {r : ℝ}
    (hsub : Metric.closedBall s r ⊆ {z : ℂ | 1 < |z.im|}) :
    DiffContOnCl ℂ (DirichletCharacter.LFunction χ) (Metric.ball s r) := by
  have hdiff : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) {z : ℂ | 1 < |z.im|} := by
    intro z hz
    have hz1 : z ≠ 1 := by
      intro h
      rw [h] at hz
      norm_num at hz
    exact (DirichletCharacter.differentiableAt_LFunction χ z (Or.inl hz1)).differentiableWithinAt
  exact hdiff.diffContOnCl_ball hsub

private lemma ball_im_ge_one_w8n4z {s z : ℂ} {r : ℝ}
    (hz : z ∈ Metric.closedBall s r) (hr : r ≤ 1 / 2) (him : 2 ≤ |s.im|) :
    1 < |z.im| := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have hle : |z.im - s.im| ≤ r := by
    have h := Complex.abs_im_le_norm (z - s)
    simpa only [sub_im] using h.trans hz
  have htri := abs_add_le (s.im - z.im) z.im
  rw [show (s.im - z.im) + z.im = s.im by ring] at htri
  rw [abs_sub_comm] at htri
  linarith

private lemma sphere_re_bound_w8n4z {s z : ℂ} {r : ℝ}
    (hz : z ∈ Metric.sphere s r) : |z.re - s.re| ≤ r := by
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  have h := Complex.abs_re_le_norm (z - s)
  simpa only [sub_re] using h.trans_eq hz

private theorem small_k0_w8n4z (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (σ t T : ℝ),
      Real.log ((q : ℝ) * T) ≤ 3 → 1 / 2 ≤ σ →
      σ ≤ 1 + 1 / Real.log ((q : ℝ) * T) → 2 ≤ |t| → |t| ≤ T →
      ‖χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        K * ((q : ℝ) * T) ^ ((1 - σ) / 2 + ε) := by
  let Csmall : ℝ := 45 * Real.exp 4 + 1
  have hC0 : 0 < Csmall := by dsimp [Csmall]; positivity
  have hC1 : (1 : ℝ) ≤ Csmall := by dsimp [Csmall]; have := Real.exp_pos 4; nlinarith
  refine ⟨100000 * Csmall, ?_⟩
  intro q _ χ σ t T hLle hσ1 hσ2 ht2 htT
  have hq1 : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hT2 : 2 ≤ T := le_trans ht2 htT
  have hqT2 : (2 : ℝ) ≤ (q : ℝ) * T := by
    have hmul : (1 : ℝ) * 2 ≤ (q : ℝ) * T := mul_le_mul hq1 hT2 (by norm_num) (Nat.cast_nonneg q)
    linarith
  have hqT1 : (1 : ℝ) ≤ (q : ℝ) * T := by linarith
  have hqTpos : (0 : ℝ) < (q : ℝ) * T := by linarith
  have hqT27 : (q : ℝ) * T < 27 := by
    have hle : (q : ℝ) * T ≤ Real.exp 3 := by
      rw [← Real.exp_log hqTpos]
      exact Real.exp_le_exp.mpr hLle
    exact lt_of_le_of_lt hle exp3_lt_27_w8n4z
  set z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hz
  have hzre : z.re = σ := by simp [z]
  have hzim : z.im = t := by simp [z]
  have hcoef : (3 * Real.exp 4) * (5 + 4 / ((2 : ℝ) / 5)) + 1 = Csmall := by
    dsimp [Csmall]; norm_num; ring
  by_cases hsc : σ ≤ 7 / 5
  · have hstrip := LFunction_strip_bound_w8n4z (δ := (2 : ℝ) / 5) (by norm_num) (by norm_num)
      χ z (by rw [hzre]; linarith) (by rw [hzre]; linarith) (by rw [hzim]; linarith)
    have hbase_le : (q : ℝ) * (|z.im| + 2) ≤ 2 * ((q : ℝ) * T) := by
      have h1 : |t| + 2 ≤ 2 * T := by linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg q)
      have he : (q : ℝ) * (2 * T) = 2 * ((q : ℝ) * T) := by ring
      rw [hzim]; rw [he] at hmul; exact hmul
    have hbase_inv : (1 : ℝ) ≤ (q : ℝ) * (|z.im| + 2) := by
      have hmul : (1 : ℝ) * 2 ≤ (q : ℝ) * (|z.im| + 2) :=
        mul_le_mul hq1 (by linarith [abs_nonneg z.im]) (by norm_num) (Nat.cast_nonneg q)
      linarith
    have hE0_nonneg : 0 ≤ (1 + (2 : ℝ) / 5 - z.re) / 2 := by rw [hzre]; linarith
    have hE0_le_one : (1 + (2 : ℝ) / 5 - z.re) / 2 ≤ 1 := by rw [hzre]; linarith
    have hbasepow_le := Real.rpow_le_rpow (by positivity) hbase_le hE0_nonneg
    have hE0_eq : (1 + (2 : ℝ) / 5 - z.re) / 2 = ((1 - σ) / 2 + ε) + (1 / 5 - ε) := by
      rw [hzre]; ring
    have h2pow_le : (2 : ℝ) ^ ((1 + (2 : ℝ) / 5 - z.re) / 2) ≤ 2 := by
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hE0_le_one
      rwa [Real.rpow_one] at h
    have hfrac_le : ((q : ℝ) * T) ^ (1 / 5 - ε) ≤ 27 := by
      have hexp_le : (1 / 5 - ε) ≤ 1 := by linarith
      have h := Real.rpow_le_rpow_of_exponent_le hqT1 hexp_le
      rw [Real.rpow_one] at h
      exact h.trans (le_of_lt hqT27)
    have hqpow_eq : ((q : ℝ) * T) ^ ((1 + (2 : ℝ) / 5 - z.re) / 2) =
        ((q : ℝ) * T) ^ ((1 - σ) / 2 + ε) * ((q : ℝ) * T) ^ (1 / 5 - ε) := by
      rw [hE0_eq, Real.rpow_add hqTpos]
    have hstep : ((q : ℝ) * (|z.im| + 2)) ^ ((1 + (2 : ℝ) / 5 - z.re) / 2) ≤
        2 * (((q : ℝ) * T) ^ ((1 - σ) / 2 + ε) * 27) := by
      have htpow : 0 ≤ ((q : ℝ) * T) ^ ((1 - σ) / 2 + ε) := by positivity
      have hfrac0 : 0 ≤ ((q : ℝ) * T) ^ (1 / 5 - ε) := by positivity
      have h2mul : (2 : ℝ) ^ ((1 + (2 : ℝ) / 5 - z.re) / 2) *
          (((q : ℝ) * T) ^ ((1 - σ) / 2 + ε) * ((q : ℝ) * T) ^ (1 / 5 - ε)) ≤
          2 * (((q : ℝ) * T) ^ ((1 - σ) / 2 + ε) * ((q : ℝ) * T) ^ (1 / 5 - ε)) := by
        exact mul_le_mul_of_nonneg_right h2pow_le (mul_nonneg htpow hfrac0)
      calc ((q : ℝ) * (|z.im| + 2)) ^ ((1 + (2 : ℝ) / 5 - z.re) / 2)
          ≤ (2 * ((q : ℝ) * T)) ^ ((1 + (2 : ℝ) / 5 - z.re) / 2) := hbasepow_le
        _ = (2 : ℝ) ^ ((1 + (2 : ℝ) / 5 - z.re) / 2) *
              ((q : ℝ) * T) ^ ((1 + (2 : ℝ) / 5 - z.re) / 2) :=
              Real.mul_rpow (by norm_num) (le_of_lt hqTpos)
        _ = (2 : ℝ) ^ ((1 + (2 : ℝ) / 5 - z.re) / 2) *
              (((q : ℝ) * T) ^ ((1 - σ) / 2 + ε) * ((q : ℝ) * T) ^ (1 / 5 - ε)) := by
              rw [hqpow_eq]
        _ ≤ 2 * (((q : ℝ) * T) ^ ((1 - σ) / 2 + ε) * ((q : ℝ) * T) ^ (1 / 5 - ε)) := h2mul
        _ ≤ 2 * (((q : ℝ) * T) ^ ((1 - σ) / 2 + ε) * 27) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              exact mul_le_mul_of_nonneg_left hfrac_le htpow
    have htarget0 : 0 ≤ ((q : ℝ) * T) ^ ((1 - σ) / 2 + ε) := by positivity
    calc ‖χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        = ‖χ.LFunction z‖ := by rw [hz]
      _ ≤ ((3 * Real.exp 4) * (5 + 4 / ((2 : ℝ) / 5)) + 1) *
            ((q : ℝ) * (|z.im| + 2)) ^ ((1 + (2 : ℝ) / 5 - z.re) / 2) := hstrip
      _ ≤ Csmall * (2 * (((q : ℝ) * T) ^ ((1 - σ) / 2 + ε) * 27)) := by
            rw [hcoef]
            exact mul_le_mul_of_nonneg_left hstep (le_of_lt hC0)
      _ ≤ 100000 * Csmall * ((q : ℝ) * T) ^ ((1 - σ) / 2 + ε) := by
            nlinarith [hC0, htarget0]
  · push Not at hsc
    have hdir := LeanLab.BHP1997.Repair499Euler.LFunction_norm_le χ (s := z)
      (by rw [hzre]; linarith)
    have hdir' : ‖χ.LFunction z‖ ≤ 7 / 2 := by
      have hpos : 0 < σ - 1 := by linarith
      have hle : 1 / (σ - 1) ≤ 5 / 2 := by
        rw [div_le_iff₀ hpos]
        nlinarith
      have h := hdir
      rw [hzre] at h
      linarith
    have htarget := target_rpow_ge_inv27_w8n4z (q := q) (T := T) (ε := ε) (σ := σ)
      hε hT2 hσ1 hσ2 hLle
    have hmul : (100000 * Csmall) * (1 / 27) ≤
        (100000 * Csmall) * ((q : ℝ) * T) ^ ((1 - σ) / 2 + ε) :=
      mul_le_mul_of_nonneg_left htarget (by positivity)
    have hKbig : (7 / 2 : ℝ) ≤ (100000 * Csmall) * (1 / 27) := by nlinarith [hC1]
    calc ‖χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)‖ = ‖χ.LFunction z‖ := by rw [hz]
      _ ≤ 100000 * Csmall * ((q : ℝ) * T) ^ ((1 - σ) / 2 + ε) := by linarith

private theorem small_k1_w8n4z (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (σ t T : ℝ),
      Real.log ((q : ℝ) * T) ≤ 3 → 1 / 2 ≤ σ →
      σ ≤ 1 + 1 / Real.log ((q : ℝ) * T) → 2 ≤ |t| → |t| ≤ T →
      ‖iteratedDeriv 1 (DirichletCharacter.LFunction χ) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        K * ((q : ℝ) * T) ^ ((1 - σ) / 2 + ε) := by
  let Csmall : ℝ := 45 * Real.exp 4 + 1
  have hC0 : 0 < Csmall := by dsimp [Csmall]; positivity
  have hC1 : (1 : ℝ) ≤ Csmall := by dsimp [Csmall]; have := Real.exp_pos 4; nlinarith
  refine ⟨100000 * Csmall, ?_⟩
  intro q _ χ σ t T hLle hσ1 hσ2 ht2 htT
  have hq1 : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hT2 : 2 ≤ T := le_trans ht2 htT
  have hqT2 : (2 : ℝ) ≤ (q : ℝ) * T := by
    have hmul : (1 : ℝ) * 2 ≤ (q : ℝ) * T := mul_le_mul hq1 hT2 (by norm_num) (Nat.cast_nonneg q)
    linarith
  have hqT1 : (1 : ℝ) ≤ (q : ℝ) * T := by linarith
  have hqTpos : (0 : ℝ) < (q : ℝ) * T := by linarith
  have hqT27 : (q : ℝ) * T < 27 := by
    have hle : (q : ℝ) * T ≤ Real.exp 3 := by
      rw [← Real.exp_log hqTpos]
      exact Real.exp_le_exp.mpr hLle
    exact lt_of_le_of_lt hle exp3_lt_27_w8n4z
  set z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hz
  have hzre : z.re = σ := by simp [z]
  have hzim : z.im = t := by simp [z]
  have hcoef : (3 * Real.exp 4) * (5 + 4 / ((2 : ℝ) / 5)) + 1 = Csmall := by
    dsimp [Csmall]; norm_num; ring
  have htarget := target_rpow_ge_inv27_w8n4z (q := q) (T := T) (ε := ε) (σ := σ)
    hε hT2 hσ1 hσ2 hLle
  have htarget0 : 0 ≤ ((q : ℝ) * T) ^ ((1 - σ) / 2 + ε) := by positivity
  have heriv : iteratedDeriv 1 (DirichletCharacter.LFunction χ) z =
      deriv (DirichletCharacter.LFunction χ) z := by rw [iteratedDeriv_one]
  change ‖iteratedDeriv 1 (DirichletCharacter.LFunction χ) z‖ ≤
    100000 * Csmall * ((q : ℝ) * T) ^ ((1 - σ) / 2 + ε)
  rw [heriv]
  have hsub : Metric.closedBall z (1 / 100) ⊆ {u : ℂ | 1 < |u.im|} := by
    intro u hu
    exact ball_im_ge_one_w8n4z hu (by norm_num) (by rw [hzim]; exact ht2)
  have hdc : DiffContOnCl ℂ (DirichletCharacter.LFunction χ) (Metric.ball z (1 / 100)) :=
    LFunction_diffContOnCl_ball_w8n4z χ hsub
  by_cases hσbig : (13 / 10 : ℝ) ≤ σ
  · have hcircle : ∀ u ∈ Metric.sphere z (1 / 100),
        ‖DirichletCharacter.LFunction χ u‖ ≤ 5 := by
      intro u hu
      have hreb := sphere_re_bound_w8n4z hu
      rw [hzre] at hreb
      have hreb' := abs_le.mp hreb
      have hure : (1 : ℝ) < u.re := by linarith [hreb'.1, hσbig]
      have hdir := LeanLab.BHP1997.Repair499Euler.LFunction_norm_le χ (s := u) hure
      have hq : (1 / 4 : ℝ) ≤ u.re - 1 := by linarith [hreb'.1, hσbig]
      have hdiv : 1 / (u.re - 1) ≤ 4 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      linarith
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (c := z) (R := 1 / 100) (C := 5) (f := DirichletCharacter.LFunction χ)
      (by norm_num) hdc hcircle
    have h500 : ‖deriv (DirichletCharacter.LFunction χ) z‖ ≤ 500 := by
      have := hcauchy
      norm_num at this ⊢
      exact this
    have hmul : (100000 * Csmall) * (1 / 27) ≤
        (100000 * Csmall) * ((q : ℝ) * T) ^ ((1 - σ) / 2 + ε) :=
      mul_le_mul_of_nonneg_left htarget (by positivity)
    have hKbig : (500 : ℝ) ≤ (100000 * Csmall) * (1 / 27) := by nlinarith [hC1]
    linarith
  · push Not at hσbig
    have hcircle : ∀ u ∈ Metric.sphere z (1 / 100),
        ‖DirichletCharacter.LFunction χ u‖ ≤
          3 * Csmall * ((q : ℝ) * T) ^ ((1 - σ) / 2 + 41 / 200) := by
      intro u hu
      have hreb := sphere_re_bound_w8n4z hu
      rw [hzre] at hreb
      have hreb' := abs_le.mp hreb
      have him1 : 1 ≤ |u.im| := by
        have h := ball_im_ge_one_w8n4z (Metric.sphere_subset_closedBall hu) (by norm_num)
          (by rw [hzim]; exact ht2)
        linarith
      have hstrip := LFunction_strip_bound_w8n4z (δ := (2 : ℝ) / 5) (by norm_num) (by norm_num)
        χ u (by linarith [hreb'.1, hσbig]) (by linarith [hreb'.2, hσbig]) him1
      have hEu_nonneg : 0 ≤ (1 + (2 : ℝ) / 5 - u.re) / 2 := by
        have : u.re ≤ 1 + (2 : ℝ) / 5 := by linarith [hreb'.2, hσbig]
        linarith
      have hEu_le : (1 + (2 : ℝ) / 5 - u.re) / 2 ≤
          (1 - σ) / 2 + 41 / 200 := by
        have h1 : σ - 1 / 100 ≤ u.re := by linarith [hreb'.1]
        linarith
      have hEbound_nonneg : 0 ≤ (1 - σ) / 2 + 41 / 200 := by linarith
      have hbase_le : (q : ℝ) * (|u.im| + 2) ≤ 3 * ((q : ℝ) * T) := by
        have himle : |u.im| ≤ T + 1 / 100 := by
          have h1 : |u.im - t| ≤ 1 / 100 := by
            have h := Complex.abs_im_le_norm (u - z)
            simp only [sub_im, hzim] at h
            have h2 : ‖u - z‖ = 1 / 100 := by
              rw [← dist_eq_norm]; exact Metric.mem_sphere.mp hu
            linarith
          have htri := abs_add_le (u.im - t) t
          rw [show (u.im - t) + t = u.im by ring] at htri
          linarith
        have hlin : |u.im| + 2 ≤ 3 * T := by linarith
        have hmul := mul_le_mul_of_nonneg_left hlin (Nat.cast_nonneg q)
        have he : (q : ℝ) * (3 * T) = 3 * ((q : ℝ) * T) := by ring
        rw [he] at hmul
        exact hmul
      have hbase_inv : (1 : ℝ) ≤ (q : ℝ) * (|u.im| + 2) := by
        have hmul : (1 : ℝ) * 2 ≤ (q : ℝ) * (|u.im| + 2) :=
          mul_le_mul hq1 (by linarith [abs_nonneg u.im]) (by norm_num) (Nat.cast_nonneg q)
        linarith
      have hpow_le := Real.rpow_le_rpow (by positivity) hbase_le hEu_nonneg
      have hpow_mono : (3 * ((q : ℝ) * T)) ^ ((1 + (2 : ℝ) / 5 - u.re) / 2) ≤
          (3 * ((q : ℝ) * T)) ^ ((1 - σ) / 2 + 41 / 200) :=
        Real.rpow_le_rpow_of_exponent_le (by nlinarith [hqT1]) hEu_le
      have h3pow : (3 * ((q : ℝ) * T)) ^ ((1 - σ) / 2 + 41 / 200) =
          (3 : ℝ) ^ ((1 - σ) / 2 + 41 / 200) *
            ((q : ℝ) * T) ^ ((1 - σ) / 2 + 41 / 200) :=
        Real.mul_rpow (by norm_num) (by positivity)
      have h3le : (3 : ℝ) ^ ((1 - σ) / 2 + 41 / 200) ≤ 3 := by
        have hle1 : (1 - σ) / 2 + 41 / 200 ≤ 1 := by linarith
        have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hle1
        rwa [Real.rpow_one] at h
      have hpow_nonneg : 0 ≤ ((q : ℝ) * T) ^ ((1 - σ) / 2 + 41 / 200) := by positivity
      calc ‖DirichletCharacter.LFunction χ u‖
          ≤ ((3 * Real.exp 4) * (5 + 4 / ((2 : ℝ) / 5)) + 1) *
              ((q : ℝ) * (|u.im| + 2)) ^ ((1 + (2 : ℝ) / 5 - u.re) / 2) := hstrip
        _ = Csmall * ((q : ℝ) * (|u.im| + 2)) ^ ((1 + (2 : ℝ) / 5 - u.re) / 2) := by rw [hcoef]
        _ ≤ Csmall * (3 * ((q : ℝ) * T)) ^ ((1 - σ) / 2 + 41 / 200) := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hC0)
              exact hpow_le.trans hpow_mono
        _ = Csmall * ((3 : ℝ) ^ ((1 - σ) / 2 + 41 / 200) *
              ((q : ℝ) * T) ^ ((1 - σ) / 2 + 41 / 200)) := by rw [h3pow]
        _ ≤ Csmall * (3 * ((q : ℝ) * T) ^ ((1 - σ) / 2 + 41 / 200)) := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hC0)
              nlinarith [h3le, hpow_nonneg]
        _ = 3 * Csmall * ((q : ℝ) * T) ^ ((1 - σ) / 2 + 41 / 200) := by ring
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (c := z) (R := 1 / 100)
      (C := 3 * Csmall * ((q : ℝ) * T) ^ ((1 - σ) / 2 + 41 / 200))
      (f := DirichletCharacter.LFunction χ) (by norm_num) hdc hcircle
    have hderiv_le : ‖deriv (DirichletCharacter.LFunction χ) z‖ ≤
        100 * (3 * Csmall * ((q : ℝ) * T) ^ ((1 - σ) / 2 + 41 / 200)) := by
      have hc := hcauchy
      have hdiv : (3 * Csmall * ((q : ℝ) * T) ^ ((1 - σ) / 2 + 41 / 200)) / (1 / 100) =
          100 * (3 * Csmall * ((q : ℝ) * T) ^ ((1 - σ) / 2 + 41 / 200)) := by ring
      rw [hdiv] at hc
      exact hc
    have hsplit : ((q : ℝ) * T) ^ ((1 - σ) / 2 + 41 / 200) =
        ((q : ℝ) * T) ^ ((1 - σ) / 2 + ε) * ((q : ℝ) * T) ^ (41 / 200 - ε) := by
      rw [← Real.rpow_add hqTpos]; congr 1; ring
    have hfrac_le : ((q : ℝ) * T) ^ (41 / 200 - ε) ≤ 27 := by
      have hexp_le : (41 / 200 - ε) ≤ 1 := by linarith
      have h := Real.rpow_le_rpow_of_exponent_le hqT1 hexp_le
      rw [Real.rpow_one] at h
      exact h.trans (le_of_lt hqT27)
    have hstep : 100 * (3 * Csmall * ((q : ℝ) * T) ^ ((1 - σ) / 2 + 41 / 200)) ≤
        (100000 * Csmall) * ((q : ℝ) * T) ^ ((1 - σ) / 2 + ε) := by
      rw [hsplit]
      have h1 : 0 ≤ ((q : ℝ) * T) ^ ((1 - σ) / 2 + ε) := by positivity
      have hf0 : 0 ≤ ((q : ℝ) * T) ^ (41 / 200 - ε) := by positivity
      have hm := mul_le_mul_of_nonneg_left hfrac_le h1
      calc 100 * (3 * Csmall * (((q : ℝ) * T) ^ ((1 - σ) / 2 + ε) *
              ((q : ℝ) * T) ^ (41 / 200 - ε)))
          = 300 * Csmall * (((q : ℝ) * T) ^ ((1 - σ) / 2 + ε) *
              ((q : ℝ) * T) ^ (41 / 200 - ε)) := by ring
        _ ≤ 300 * Csmall * (((q : ℝ) * T) ^ ((1 - σ) / 2 + ε) * 27) := by
              apply mul_le_mul_of_nonneg_left hm
              positivity
        _ = 8100 * Csmall * ((q : ℝ) * T) ^ ((1 - σ) / 2 + ε) := by ring
        _ ≤ 100000 * Csmall * ((q : ℝ) * T) ^ ((1 - σ) / 2 + ε) := by
              have hs : 0 ≤ Csmall * ((q : ℝ) * T) ^ ((1 - σ) / 2 + ε) :=
                mul_nonneg (le_of_lt hC0) h1
              nlinarith
    exact hderiv_le.trans (by linarith [hstep])



private lemma rpow_div_log_eq_exp_w8n4z {x L c : ℝ} (hx : 0 < x)
    (hL : L = Real.log x) (hLne : L ≠ 0) :
    x ^ (c / L) = Real.exp c := by
  rw [Real.rpow_def_of_pos hx, ← hL]
  congr 1
  field_simp [hLne]

private theorem large_k0_w8n4z (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (σ t T : ℝ),
      (3 : ℝ) < Real.log ((q : ℝ) * T) → 1 / 2 ≤ σ →
      σ ≤ 1 + 1 / Real.log ((q : ℝ) * T) → 2 ≤ |t| → |t| ≤ T →
      ‖χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        K * ((q : ℝ) * T) ^ ((1 - σ) / 2 + ε) := by
  let Kreg : ℝ := 3 * Real.exp 4
  have hKreg0 : 0 < Kreg := by dsimp [Kreg]; positivity
  let Ccoef : ℝ := 13 * Kreg + 1
  have hCcoef0 : 0 < Ccoef := by dsimp [Ccoef]; positivity
  refine ⟨(Ccoef / 3) * 2 * Real.exp (3 / 4) * (1 / ε), ?_⟩
  intro q _ χ σ t T hLgt hσ1 hσ2 ht2 htT
  have hq1 : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hT2 : 2 ≤ T := le_trans ht2 htT
  have hqT2 : (2 : ℝ) ≤ (q : ℝ) * T := by
    have hmul : (1 : ℝ) * 2 ≤ (q : ℝ) * T := mul_le_mul hq1 hT2 (by norm_num) (Nat.cast_nonneg q)
    linarith
  have hqTpos : (0 : ℝ) < (q : ℝ) * T := by linarith
  set L : ℝ := Real.log ((q : ℝ) * T) with hL
  have hLpos : 0 < L := by rw [hL]; linarith
  set δ : ℝ := 3 / (2 * L) with hδ
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have hδhalf : δ < 1 / 2 := by
    rw [hδ, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * L)]
    linarith
  have hσ2' : σ ≤ 1 + 1 / L := by simpa [hL] using hσ2
  have hσδ : σ ≤ 1 + δ := by
    rw [hδ]
    have hle : 1 / L ≤ 3 / (2 * L) := by
      rw [div_le_div_iff₀ hLpos (by positivity)]
      nlinarith [hLpos]
    linarith
  set z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hz
  have hzre : z.re = σ := by simp [z]
  have hzim : z.im = t := by simp [z]
  have hstrip := LFunction_strip_bound_w8n4z hδpos hδhalf χ z
    (by rw [hzre]; linarith)
    (by rw [hzre]; exact hσδ)
    (by rw [hzim]; linarith)
  have hE_nonneg : 0 ≤ (1 + δ - z.re) / 2 := by rw [hzre]; linarith
  have hE_le : (1 + δ - z.re) / 2 ≤ 1 / 2 := by
    rw [hzre]; nlinarith [hσ1, hδhalf]
  have hbase_le : (q : ℝ) * (|z.im| + 2) ≤ 2 * ((q : ℝ) * T) := by
    have h1 : |t| + 2 ≤ 2 * T := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg q)
    have he : (q : ℝ) * (2 * T) = 2 * ((q : ℝ) * T) := by ring
    rw [hzim]; rw [he] at hmul; exact hmul
  have hE_eq : (1 + δ - z.re) / 2 = (1 - σ) / 2 + 3 / (4 * L) := by
    rw [hzre, hδ]
    field_simp [ne_of_gt hLpos]
    ring
  have hrpow34 : ((q : ℝ) * T) ^ (3 / (4 * L)) = Real.exp (3 / 4) := by
    have h := rpow_div_log_eq_exp_w8n4z hqTpos hL (ne_of_gt hLpos) (c := (3 : ℝ) / 4)
    convert h using 2
    ring
  have h2pow_le : (2 : ℝ) ^ ((1 + δ - z.re) / 2) ≤ 2 := by
    have h1 : (1 + δ - z.re) / 2 ≤ 1 := by linarith
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1
    rwa [Real.rpow_one] at h
  have hqpow_eq : ((q : ℝ) * T) ^ ((1 + δ - z.re) / 2) =
      ((q : ℝ) * T) ^ ((1 - σ) / 2) * Real.exp (3 / 4) := by
    rw [hE_eq, Real.rpow_add hqTpos, hrpow34]
  have hstep : ((q : ℝ) * (|z.im| + 2)) ^ ((1 + δ - z.re) / 2) ≤
      2 * (((q : ℝ) * T) ^ ((1 - σ) / 2) * Real.exp (3 / 4)) := by
    have hbasepow := Real.rpow_le_rpow (by positivity) hbase_le hE_nonneg
    calc ((q : ℝ) * (|z.im| + 2)) ^ ((1 + δ - z.re) / 2)
        ≤ (2 * ((q : ℝ) * T)) ^ ((1 + δ - z.re) / 2) := hbasepow
      _ = (2 : ℝ) ^ ((1 + δ - z.re) / 2) *
            ((q : ℝ) * T) ^ ((1 + δ - z.re) / 2) :=
            Real.mul_rpow (by norm_num) (le_of_lt hqTpos)
      _ = (2 : ℝ) ^ ((1 + δ - z.re) / 2) *
            (((q : ℝ) * T) ^ ((1 - σ) / 2) * Real.exp (3 / 4)) := by rw [hqpow_eq]
      _ ≤ 2 * (((q : ℝ) * T) ^ ((1 - σ) / 2) * Real.exp (3 / 4)) := by
            apply mul_le_mul_of_nonneg_right h2pow_le
            have h1 : 0 ≤ ((q : ℝ) * T) ^ ((1 - σ) / 2) := by positivity
            exact mul_nonneg h1 (le_of_lt (Real.exp_pos _))
  have hKregdef : (3 * Real.exp 4) = Kreg := rfl
  have h4δ : 4 / δ = 8 * L / 3 := by
    rw [hδ]; field_simp [ne_of_gt hLpos]; ring
  have hCδ_le : Kreg * (5 + 4 / δ) + 1 ≤ (Ccoef / 3) * L := by
    have h1 : Kreg * (5 + 4 / δ) + 1 = Kreg * (5 + 8 * L / 3) + 1 := by rw [h4δ]
    have hfac : 0 ≤ (5 * Kreg + 1) / 3 * (L - 3) := by
      have hL3 : 0 ≤ L - 3 := by linarith
      positivity
    have heq : (Ccoef / 3) * L - (Kreg * (5 + 8 * L / 3) + 1) =
        (5 * Kreg + 1) / 3 * (L - 3) := by
      dsimp [Ccoef]; ring
    linarith
  have hlog_le := Real.log_le_rpow_div (le_of_lt hqTpos) hε
  rw [← hL] at hlog_le
  have hpow_nonneg : 0 ≤ ((q : ℝ) * T) ^ ((1 - σ) / 2) := by positivity
  calc ‖χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      = ‖χ.LFunction z‖ := by rw [hz]
    _ ≤ ((3 * Real.exp 4) * (5 + 4 / δ) + 1) *
          ((q : ℝ) * (|z.im| + 2)) ^ ((1 + δ - z.re) / 2) := hstrip
    _ ≤ (Kreg * (5 + 4 / δ) + 1) *
          (2 * (((q : ℝ) * T) ^ ((1 - σ) / 2) * Real.exp (3 / 4))) := by
          rw [hKregdef]
          exact mul_le_mul_of_nonneg_left hstep (by positivity)
    _ ≤ ((Ccoef / 3) * L) *
          (2 * (((q : ℝ) * T) ^ ((1 - σ) / 2) * Real.exp (3 / 4))) := by
          apply mul_le_mul_of_nonneg_right hCδ_le
          positivity
    _ ≤ ((Ccoef / 3) * (((q : ℝ) * T) ^ ε / ε)) *
          (2 * (((q : ℝ) * T) ^ ((1 - σ) / 2) * Real.exp (3 / 4))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left hlog_le
          positivity
    _ = ((Ccoef / 3) * 2 * Real.exp (3 / 4) * (1 / ε)) *
          (((q : ℝ) * T) ^ ((1 - σ) / 2 + ε)) := by
          rw [Real.rpow_add hqTpos]
          ring

private theorem large_k1_w8n4z (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (σ t T : ℝ),
      (3 : ℝ) < Real.log ((q : ℝ) * T) → 1 / 2 ≤ σ →
      σ ≤ 1 + 1 / Real.log ((q : ℝ) * T) → 2 ≤ |t| → |t| ≤ T →
      ‖iteratedDeriv 1 (DirichletCharacter.LFunction χ) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        K * ((q : ℝ) * T) ^ ((1 - σ) / 2 + ε) := by
  let Kreg : ℝ := 3 * Real.exp 4
  have hKreg0 : 0 < Kreg := by dsimp [Kreg]; positivity
  let Ccoef : ℝ := 13 * Kreg + 1
  have hCcoef0 : 0 < Ccoef := by dsimp [Ccoef]; positivity
  refine ⟨16 * Ccoef * Real.exp (7 / 8) * (1 / ε ^ 2), ?_⟩
  intro q _ χ σ t T hLgt hσ1 hσ2 ht2 htT
  have hq1 : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hT2 : 2 ≤ T := le_trans ht2 htT
  have hqT2 : (2 : ℝ) ≤ (q : ℝ) * T := by
    have hmul : (1 : ℝ) * 2 ≤ (q : ℝ) * T := mul_le_mul hq1 hT2 (by norm_num) (Nat.cast_nonneg q)
    linarith
  have hqTpos : (0 : ℝ) < (q : ℝ) * T := by linarith
  have hqT1 : (1 : ℝ) ≤ (q : ℝ) * T := by linarith
  set L : ℝ := Real.log ((q : ℝ) * T) with hL
  have hLpos : 0 < L := by rw [hL]; linarith
  set δ : ℝ := 3 / (2 * L) with hδ
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have hδhalf : δ < 1 / 2 := by
    rw [hδ, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * L)]
    linarith
  set r : ℝ := 1 / (4 * L) with hr
  have hrpos : 0 < r := by rw [hr]; positivity
  have hrle_half : r ≤ 1 / 2 := by
    rw [hr, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * L)]
    linarith
  have hrle12 : r ≤ 1 / 12 := by
    rw [hr, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * L)]
    linarith
  have hσ2' : σ ≤ 1 + 1 / L := by simpa [hL] using hσ2
  set z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hz
  have hzre : z.re = σ := by simp [z]
  have hzim : z.im = t := by simp [z]
  have hsub : Metric.closedBall z r ⊆ {u : ℂ | 1 < |u.im|} := by
    intro u hu
    exact ball_im_ge_one_w8n4z hu hrle_half (by rw [hzim]; exact ht2)
  have hdc : DiffContOnCl ℂ (DirichletCharacter.LFunction χ) (Metric.ball z r) :=
    LFunction_diffContOnCl_ball_w8n4z χ hsub
  have hcircle : ∀ u ∈ Metric.sphere z r,
      ‖DirichletCharacter.LFunction χ u‖ ≤
        ((3 * Real.exp 4) * (5 + 4 / δ) + 1) * 3 * Real.exp (7 / 8) *
          ((q : ℝ) * T) ^ ((1 - σ) / 2) := by
    intro u hu
    have hreb := sphere_re_bound_w8n4z hu
    rw [hzre, hr] at hreb
    have hreb' := abs_le.mp hreb
    have him1 : 1 ≤ |u.im| := by
      have h := ball_im_ge_one_w8n4z (Metric.sphere_subset_closedBall hu) hrle_half
        (by rw [hzim]; exact ht2)
      linarith
    have hsl : -δ ≤ u.re := by
      rw [hδ]
      have hδlt : 3 / (2 * L) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * L)]
        linarith
      have : 1 / (4 * L) ≤ 1 / 12 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith [hreb'.1, hσ1, this, hδlt]
    have hsu : u.re ≤ 1 + δ := by
      rw [hδ]
      have hr' : u.re ≤ σ + 1 / (4 * L) := by linarith [hreb'.2]
      have hstep : σ + 1 / (4 * L) ≤ 1 + 1 / L + 1 / (4 * L) := by linarith
      have hfin : 1 + 1 / L + 1 / (4 * L) ≤ 1 + 3 / (2 * L) := by
        have hL0 : 0 < L := hLpos
        field_simp [ne_of_gt hL0]
        nlinarith
      linarith
    have hstrip := LFunction_strip_bound_w8n4z hδpos hδhalf χ u hsl hsu him1
    have hEu_nonneg : 0 ≤ (1 + δ - u.re) / 2 := by linarith
    have hEu_le : (1 + δ - u.re) / 2 ≤ (1 - σ) / 2 + 7 / (8 * L) := by
      have hr' : u.re ≥ σ - 1 / (4 * L) := by linarith [hreb'.1]
      rw [hδ]
      have e1 : (1 + 3 / (2 * L) - u.re) / 2 ≤
          (1 + 3 / (2 * L) - (σ - 1 / (4 * L))) / 2 := by linarith
      have e2 : (1 + 3 / (2 * L) - (σ - 1 / (4 * L))) / 2 =
          (1 - σ) / 2 + 7 / (8 * L) := by
        field_simp [ne_of_gt hLpos]
        ring
      linarith
    have hEbound_nonneg : 0 ≤ (1 - σ) / 2 + 7 / (8 * L) := by
      have h1 : (1 - σ) / 2 ≥ -(1 / L) / 2 := by linarith
      have hposinv : 0 < 1 / L := by positivity
      have h2 : 7 / (8 * L) = (7 / 8) * (1 / L) := by ring
      linarith
    have hbase_le : (q : ℝ) * (|u.im| + 2) ≤ 3 * ((q : ℝ) * T) := by
      have h1 : |u.im - t| ≤ 1 / (4 * L) := by
        have h := Complex.abs_im_le_norm (u - z)
        simp only [sub_im, hzim] at h
        have h2 : ‖u - z‖ = r := by
          rw [← dist_eq_norm]; exact Metric.mem_sphere.mp hu
        rw [h2, hr] at h
        exact h
      have himle : |u.im| ≤ T + 1 / (4 * L) := by
        have htri := abs_add_le (u.im - t) t
        rw [show (u.im - t) + t = u.im by ring] at htri
        have htabs : |t| ≤ T := htT
        linarith
      have hlin : |u.im| + 2 ≤ 3 * T := by
        have : 1 / (4 * L) ≤ 1 / 12 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith
      have hmul := mul_le_mul_of_nonneg_left hlin (Nat.cast_nonneg q)
      have he : (q : ℝ) * (3 * T) = 3 * ((q : ℝ) * T) := by ring
      rw [he] at hmul; exact hmul
    have hbase_inv : (1 : ℝ) ≤ (q : ℝ) * (|u.im| + 2) := by
      have hmul : (1 : ℝ) * 2 ≤ (q : ℝ) * (|u.im| + 2) :=
        mul_le_mul hq1 (by linarith [abs_nonneg u.im]) (by norm_num) (Nat.cast_nonneg q)
      linarith
    have hpow_le := Real.rpow_le_rpow (by positivity) hbase_le hEu_nonneg
    have hpow_mono : (3 * ((q : ℝ) * T)) ^ ((1 + δ - u.re) / 2) ≤
        (3 * ((q : ℝ) * T)) ^ ((1 - σ) / 2 + 7 / (8 * L)) :=
      Real.rpow_le_rpow_of_exponent_le (by nlinarith [hqT1]) hEu_le
    have h3pow : (3 * ((q : ℝ) * T)) ^ ((1 - σ) / 2 + 7 / (8 * L)) =
        (3 : ℝ) ^ ((1 - σ) / 2 + 7 / (8 * L)) *
          ((q : ℝ) * T) ^ ((1 - σ) / 2 + 7 / (8 * L)) :=
      Real.mul_rpow (by norm_num) (by positivity)
    have h3le : (3 : ℝ) ^ ((1 - σ) / 2 + 7 / (8 * L)) ≤ 3 := by
      have hle1 : (1 - σ) / 2 + 7 / (8 * L) ≤ 1 := by
        have h2 : 7 / (8 * L) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * L)]
          linarith
        linarith [hσ1, h2]
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hle1
      rwa [Real.rpow_one] at h
    have hpow_split : ((q : ℝ) * T) ^ ((1 - σ) / 2 + 7 / (8 * L)) =
        ((q : ℝ) * T) ^ ((1 - σ) / 2) * Real.exp (7 / 8) := by
      rw [Real.rpow_add hqTpos]
      have h7 : ((q : ℝ) * T) ^ (7 / (8 * L)) = Real.exp (7 / 8) := by
        have h := rpow_div_log_eq_exp_w8n4z hqTpos hL (ne_of_gt hLpos) (c := (7 : ℝ) / 8)
        convert h using 2 <;> ring
      rw [h7]
    have hpow_nonneg : 0 ≤ ((q : ℝ) * T) ^ ((1 - σ) / 2) := by positivity
    have hstep_mono : (3 * ((q : ℝ) * T)) ^ ((1 - σ) / 2 + 7 / (8 * L)) ≤
        3 * ((q : ℝ) * T) ^ ((1 - σ) / 2 + 7 / (8 * L)) := by
      rw [h3pow]
      have hn : 0 ≤ ((q : ℝ) * T) ^ ((1 - σ) / 2 + 7 / (8 * L)) := by positivity
      exact mul_le_mul_of_nonneg_right h3le hn
    calc ‖DirichletCharacter.LFunction χ u‖
        ≤ ((3 * Real.exp 4) * (5 + 4 / δ) + 1) *
            ((q : ℝ) * (|u.im| + 2)) ^ ((1 + δ - u.re) / 2) := hstrip
      _ ≤ ((3 * Real.exp 4) * (5 + 4 / δ) + 1) *
            (3 * ((q : ℝ) * T) ^ ((1 - σ) / 2 + 7 / (8 * L))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact hpow_le.trans (hpow_mono.trans hstep_mono)
      _ = ((3 * Real.exp 4) * (5 + 4 / δ) + 1) * 3 *
            Real.exp (7 / 8) * ((q : ℝ) * T) ^ ((1 - σ) / 2) := by
            rw [hpow_split]; ring
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (c := z) (R := r)
    (C := ((3 * Real.exp 4) * (5 + 4 / δ) + 1) * 3 * Real.exp (7 / 8) *
      ((q : ℝ) * T) ^ ((1 - σ) / 2))
    (f := DirichletCharacter.LFunction χ) hrpos hdc hcircle
  have heriv : iteratedDeriv 1 (DirichletCharacter.LFunction χ) z =
      deriv (DirichletCharacter.LFunction χ) z := by rw [iteratedDeriv_one]
  change ‖iteratedDeriv 1 (DirichletCharacter.LFunction χ) z‖ ≤
    16 * Ccoef * Real.exp (7 / 8) * (1 / ε ^ 2) *
      ((q : ℝ) * T) ^ ((1 - σ) / 2 + ε)
  rw [heriv]
  have hdiv : (((3 * Real.exp 4) * (5 + 4 / δ) + 1) * 3 * Real.exp (7 / 8) *
        ((q : ℝ) * T) ^ ((1 - σ) / 2)) / r =
      4 * L * (((3 * Real.exp 4) * (5 + 4 / δ) + 1) * 3 * Real.exp (7 / 8) *
        ((q : ℝ) * T) ^ ((1 - σ) / 2)) := by
    rw [hr]
    field_simp [ne_of_gt hLpos]
  rw [hdiv] at hcauchy
  have hKregdef : (3 * Real.exp 4) = Kreg := rfl
  have h4δ : 4 / δ = 8 * L / 3 := by
    rw [hδ]; field_simp [ne_of_gt hLpos]; ring
  have hCδ_le : Kreg * (5 + 4 / δ) + 1 ≤ (Ccoef / 3) * L := by
    have h1 : Kreg * (5 + 4 / δ) + 1 = Kreg * (5 + 8 * L / 3) + 1 := by rw [h4δ]
    have hfac : 0 ≤ (5 * Kreg + 1) / 3 * (L - 3) := by
      have hL3 : 0 ≤ L - 3 := by linarith
      positivity
    have heq : (Ccoef / 3) * L - (Kreg * (5 + 8 * L / 3) + 1) =
        (5 * Kreg + 1) / 3 * (L - 3) := by
      dsimp [Ccoef]; ring
    linarith
  have hlog_le := Real.log_le_rpow_div (le_of_lt hqTpos) (by positivity : (0 : ℝ) < ε / 2)
  rw [← hL] at hlog_le
  have hL2le : L ^ 2 ≤ ((q : ℝ) * T) ^ ε * (4 / ε ^ 2) := by
    have hLnonneg : 0 ≤ L := le_of_lt hLpos
    have hsq : L ^ 2 ≤ (((q : ℝ) * T) ^ (ε / 2) / (ε / 2)) ^ 2 := by
      exact pow_le_pow_left₀ hLnonneg hlog_le 2
    have hpoweq : (((q : ℝ) * T) ^ (ε / 2)) ^ 2 = ((q : ℝ) * T) ^ ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hqTpos)]
      congr 1; ring
    have hrhs : (((q : ℝ) * T) ^ (ε / 2) / (ε / 2)) ^ 2 =
        ((q : ℝ) * T) ^ ε * (4 / ε ^ 2) := by
      rw [div_pow, hpoweq]
      field_simp [ne_of_gt hε]
      ring
    linarith
  have hpow_nonneg : 0 ≤ ((q : ℝ) * T) ^ ((1 - σ) / 2) := by positivity
  have htarget_nonneg : 0 ≤ ((q : ℝ) * T) ^ ((1 - σ) / 2 + ε) := by positivity
  calc ‖deriv (DirichletCharacter.LFunction χ) z‖
      ≤ 4 * L * (((3 * Real.exp 4) * (5 + 4 / δ) + 1) * 3 * Real.exp (7 / 8) *
          ((q : ℝ) * T) ^ ((1 - σ) / 2)) := hcauchy
    _ ≤ 4 * L * ((Ccoef / 3) * L * 3 * Real.exp (7 / 8) *
          ((q : ℝ) * T) ^ ((1 - σ) / 2)) := by
          rw [hKregdef]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hfactor : ((Kreg * (5 + 4 / δ) + 1) * 3 * Real.exp (7 / 8)) ≤
              ((Ccoef / 3) * L * 3 * Real.exp (7 / 8)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_right hCδ_le
            norm_num
          exact mul_le_mul_of_nonneg_right hfactor (by positivity)
    _ = 4 * Ccoef * Real.exp (7 / 8) * (L ^ 2 * ((q : ℝ) * T) ^ ((1 - σ) / 2)) := by ring
    _ ≤ 4 * Ccoef * Real.exp (7 / 8) *
          ((((q : ℝ) * T) ^ ε * (4 / ε ^ 2)) * ((q : ℝ) * T) ^ ((1 - σ) / 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hL2le hpow_nonneg
    _ = 16 * Ccoef * Real.exp (7 / 8) * (1 / ε ^ 2) *
          ((q : ℝ) * T) ^ ((1 - σ) / 2 + ε) := by
          rw [Real.rpow_add hqTpos]
          ring

private theorem zhan_lemma7_proof_w8n4z : Lemma7 := by
  intro ε hε
  obtain ⟨K0, hK0⟩ := small_k0_w8n4z ε hε
  obtain ⟨K1, hK1⟩ := small_k1_w8n4z ε hε
  obtain ⟨L0, hL0⟩ := large_k0_w8n4z ε hε
  obtain ⟨L1, hL1⟩ := large_k1_w8n4z ε hε
  refine ⟨max (max K0 K1) (max L0 L1), ?_⟩
  intro q _ χ σ t T k hk hσ1 hσ2 ht2 htT
  have hq1 : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hT2 : 2 ≤ T := le_trans ht2 htT
  have hqT1 : (1 : ℝ) ≤ (q : ℝ) * T := by
    have hmul : (1 : ℝ) * 2 ≤ (q : ℝ) * T := mul_le_mul hq1 hT2 (by norm_num) (Nat.cast_nonneg q)
    linarith
  have hpow_nonneg : 0 ≤ ((q : ℝ) * T) ^ ((1 - σ) / 2 + ε) := by positivity
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with rfl | rfl
  · rw [iteratedDeriv_zero]
    rcases le_or_gt (Real.log ((q : ℝ) * T)) 3 with hLle | hLgt
    · have h := hK0 q χ σ t T hLle hσ1 hσ2 ht2 htT
      have hKle : K0 ≤ max (max K0 K1) (max L0 L1) :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      exact h.trans (mul_le_mul_of_nonneg_right hKle hpow_nonneg)
    · have h := hL0 q χ σ t T hLgt hσ1 hσ2 ht2 htT
      have hKle : L0 ≤ max (max K0 K1) (max L0 L1) :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      exact h.trans (mul_le_mul_of_nonneg_right hKle hpow_nonneg)
  · rcases le_or_gt (Real.log ((q : ℝ) * T)) 3 with hLle | hLgt
    · have h := hK1 q χ σ t T hLle hσ1 hσ2 ht2 htT
      have hKle : K1 ≤ max (max K0 K1) (max L0 L1) :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      exact h.trans (mul_le_mul_of_nonneg_right hKle hpow_nonneg)
    · have h := hL1 q χ σ t T hLgt hσ1 hσ2 ht2 htT
      have hKle : L1 ≤ max (max K0 K1) (max L0 L1) :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      exact h.trans (mul_le_mul_of_nonneg_right hKle hpow_nonneg)


end Zhan1122_lemma7_w8n4z_helpers

/-- LEAF: Lemma 7, page 262, cited [1], hybrid convexity bound for `L^{(k)}`. Class HARD. -/
theorem zhan_lemma7_leaf : Lemma7 := zhan_lemma7_proof_w8n4z

/-! ### Top level steps of the Proof of Theorem 2, pages 262 to 269 -/

/-- Estimate (1.3) on the small range `N^{3/5} L^{c₃} ≤ A ≤ N^{2/3}`, the case the proof treats
after the reduction of pages 262 and 263. -/
def SmallRange : Prop :=
  ∀ B : ℝ, 0 < B → ∃ c1m : ℝ, ∀ c1 ≥ c1m, ∃ c2m : ℝ, ∀ c2 ≥ c2m, ∃ c3 : ℝ, 0 < c3 ∧
    ∃ K N₀ : ℝ, Est13 B c1 c2 K N₀ (fun N => (N : ℝ) ^ (3 / 5 : ℝ) * Real.log N ^ c3)
      (fun N => (N : ℝ) ^ (2 / 3 : ℝ))

/-- Estimate (1.3) on the large range `N L⁻¹ ≤ A ≤ N`, page 263. -/
def LargeRange : Prop :=
  ∀ B : ℝ, 0 < B → ∃ c1m : ℝ, ∀ c1 ≥ c1m, ∃ c2m : ℝ, ∀ c2 ≥ c2m,
    ∃ K N₀ : ℝ, Est13 B c1 c2 K N₀ (fun N => (N : ℝ) / Real.log N) (fun N => (N : ℝ))

/-- The reduction of pages 262 and 263 as an implication with the same `B, c₁, c₂, c₃`:
(1.3) on `N^{3/5} L^{c₃} ≤ A ≤ N^{2/3}` gives (1.3) on `N^{2/3} ≤ A ≤ N L⁻¹`. -/
def MiddleReduction : Prop :=
  ∀ B c1 c2 c3 K N₀ : ℝ, 0 < B → 0 < c1 → 0 < c2 → 0 < c3 →
    Est13 B c1 c2 K N₀ (fun N => (N : ℝ) ^ (3 / 5 : ℝ) * Real.log N ^ c3)
      (fun N => (N : ℝ) ^ (2 / 3 : ℝ)) →
    ∃ K' N₀' : ℝ, Est13 B c1 c2 K' N₀' (fun N => (N : ℝ) ^ (2 / 3 : ℝ))
      (fun N => (N : ℝ) / Real.log N)

/-- LEAF: page 262 last display and page 263 first line, the reduction from
`N^{2/3} ≤ A ≤ N L⁻¹` to `A ≤ N^{2/3}`: cut `(N-A, N]` into `J` blocks of length
`A₁ ∈ [N^{2/3}/2, N^{2/3}]` and apply (1.3) to each block, `≪ J · A₁ L^{-B} ≪ A L^{-B}`.
Class HARD. QUESTION: the paper applies (1.3) to each block with the same `α`, but (1.2) with
`τ₁ = A₁² N⁻¹ L^{-c₁}` need not hold, since `q ≤ τ = A² N⁻¹ L^{-c₁}` may exceed `τ₁`; for
`α = 1/q` with `q` near `N L^{-c₁-2}` each block sum is of size about `A₁`, so the blockwise
bound fails though the total may still be small. The implication is stated, not the blockwise
step. -/
theorem middle_reduction_leaf : MiddleReduction := by
  sorry

section Zhan1122_large_range_helpers
open Filter Asymptotics
/-- The two phase functions agree, `e(x) = exp(2πix)`. -/
private theorem ee_eq_vin (x : ℝ) : ee x = LeanLab.PNTPort.LargeSieve.e x := by
  unfold ee LeanLab.PNTPort.LargeSieve.e
  congr 1; push_cast; ring

/-- `|e(x)| = 1`. -/
private theorem ee_norm_v (x : ℝ) : ‖ee x‖ = 1 := by
  simp [ee, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

/-- Page 260, `S(α; N, A) = S(α; N) - S(α; ⌊N - A⌋)` with PNTPort's full sum. PROVED. -/
private theorem sexp_eq_diff (N : ℕ) (A α : ℝ) (hA0 : 0 ≤ A) (hAN : A ≤ N) :
    Sexp α N A = LeanLab.PNTPort.Vinogradov.S N α -
      LeanLab.PNTPort.Vinogradov.S ⌊(N : ℝ) - A⌋₊ α := by
  unfold Sexp LeanLab.PNTPort.Vinogradov.S shortWin
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun n : ℕ => (N : ℝ) - A < n)]
  have hset : (Finset.Icc 1 N).filter (fun n : ℕ => ¬ ((N : ℝ) - A < n)) =
      Finset.Icc 1 ⌊(N : ℝ) - A⌋₊ := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, not_lt]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, Nat.le_floor h2⟩
    · rintro ⟨h1, h2⟩
      have h3 : (n : ℝ) ≤ N - A := (Nat.le_floor_iff (by linarith)).mp h2
      refine ⟨⟨h1, ?_⟩, h3⟩
      have : (n : ℝ) ≤ N := by linarith
      exact_mod_cast this
  rw [hset]
  simp only [ee_eq_vin]
  ring

/-- The Chebyshev bound for PNTPort's full sum. PROVED. -/
private theorem S_trivial (M : ℕ) (α : ℝ) :
    ‖LeanLab.PNTPort.Vinogradov.S M α‖ ≤ (Real.log 4 + 4) * M := by
  have hb : ‖LeanLab.PNTPort.Vinogradov.S M α‖ ≤ Chebyshev.psi M := by
    unfold LeanLab.PNTPort.Vinogradov.S
    calc _ ≤ ∑ n ∈ Finset.Icc 1 M, ‖(Λ n : ℂ) * LeanLab.PNTPort.LargeSieve.e (n * α)‖ :=
          norm_sum_le _ _
      _ = ∑ n ∈ Finset.Icc 1 M, Λ n := by
          apply Finset.sum_congr rfl
          intro n _
          rw [norm_mul, ← ee_eq_vin, ee_norm_v, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      _ ≤ ∑ n ∈ Finset.Ioc 0 M, Λ n := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro n hn
            have hh := Finset.mem_Icc.mp hn
            exact Finset.mem_Ioc.mpr ⟨by omega, hh.2⟩
          · intro n _ _
            exact ArithmeticFunction.vonMangoldt_nonneg
      _ = _ := by simp [Chebyshev.psi]
  exact hb.trans (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _))

/-- Vinogradov's bound at any `M ≤ N`, with the trivial bound when `M < q`. PROVED. -/
private theorem S_bound_M (N M q : ℕ) (a : ℤ) (α : ℝ) (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) (hMN : M ≤ N) :
    ‖LeanLab.PNTPort.Vinogradov.S M α‖ ≤
      300 * ((N : ℝ) / Real.sqrt q + (N : ℝ) ^ ((4 : ℝ) / 5) + Real.sqrt (N * q)) *
        (1 + Real.log N) ^ 4 + (Real.log 4 + 4) * q := by
  have hMN' : (M : ℝ) ≤ N := by exact_mod_cast hMN
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hl4 : 0 ≤ Real.log 4 + 4 := by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4); linarith
  by_cases hqM : q ≤ M
  · have hv := LeanLab.PNTPort.Vinogradov.vinogradov_minor hq hcop hα hqM
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast le_trans hq hqM
    have h1 : (M : ℝ) / Real.sqrt q ≤ N / Real.sqrt q :=
      div_le_div_of_nonneg_right hMN' (Real.sqrt_nonneg _)
    have h2 : (M : ℝ) ^ ((4 : ℝ) / 5) ≤ (N : ℝ) ^ ((4 : ℝ) / 5) :=
      Real.rpow_le_rpow (by linarith) hMN' (by norm_num)
    have h3 : Real.sqrt (M * q) ≤ Real.sqrt (N * q) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hMN' hq0.le)
    have h4 : (1 + Real.log M) ^ 4 ≤ (1 + Real.log N) ^ 4 := by
      have := Real.log_le_log (by linarith) hMN'
      have := Real.log_nonneg hM1
      gcongr
    have h5 : 0 ≤ (M : ℝ) / Real.sqrt q + (M : ℝ) ^ ((4 : ℝ) / 5) + Real.sqrt (M * q) := by
      have := Real.sqrt_nonneg ((M : ℝ) * q)
      have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ M) ((4 : ℝ) / 5)
      have := div_nonneg (by linarith : (0 : ℝ) ≤ M) (Real.sqrt_nonneg (q : ℝ))
      linarith
    have h6 : 0 ≤ (1 + Real.log M) ^ 4 := by have := Real.log_nonneg hM1; positivity
    calc ‖LeanLab.PNTPort.Vinogradov.S M α‖
        ≤ 300 * ((M : ℝ) / Real.sqrt q + (M : ℝ) ^ ((4 : ℝ) / 5) + Real.sqrt (M * q)) *
          (1 + Real.log M) ^ 4 := hv
      _ ≤ 300 * ((N : ℝ) / Real.sqrt q + (N : ℝ) ^ ((4 : ℝ) / 5) + Real.sqrt (N * q)) *
          (1 + Real.log N) ^ 4 := by
          apply mul_le_mul _ h4 h6 (by linarith)
          linarith
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hl4 hq0.le)
  · push Not at hqM
    have hMq : (M : ℝ) ≤ q := by exact_mod_cast hqM.le
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hfirst : 0 ≤ 300 * ((N : ℝ) / Real.sqrt q + (N : ℝ) ^ ((4 : ℝ) / 5) +
        Real.sqrt (N * q)) * (1 + Real.log N) ^ 4 := by
      have := Real.sqrt_nonneg ((N : ℝ) * q)
      have := Real.rpow_nonneg hN0 ((4 : ℝ) / 5)
      have := div_nonneg hN0 (Real.sqrt_nonneg (q : ℝ))
      have h0 : 0 ≤ (1 + Real.log N) ^ 4 := by
        rcases Nat.eq_zero_or_pos N with h | h
        · simp [h]
        · have : (1 : ℝ) ≤ N := by exact_mod_cast h
          have := Real.log_nonneg this; positivity
      positivity
    calc ‖LeanLab.PNTPort.Vinogradov.S M α‖ ≤ (Real.log 4 + 4) * M := S_trivial M α
      _ ≤ (Real.log 4 + 4) * q := mul_le_mul_of_nonneg_left hMq hl4
      _ ≤ _ := le_add_of_nonneg_left hfirst

set_option maxHeartbeats 1600000 in
/-- Page 263, (1.3) on `N L⁻¹ ≤ A ≤ N` from Vinogradov: with `c₁, c₂ ≥ 2B + 12`,
`‖S(α; N, A)‖ ≤ 2 · 300 (N q^{-1/2} + N^{4/5} + (Nq)^{1/2}) (1 + L)^4 + 2 (log 4 + 4) q ≪ N L^{-B-1}
≤ A L^{-B}`, using `L^{c₂} ≤ q ≤ τ ≤ N L^{-c₁}`. PROVED. -/
private theorem largeRange_of_vinogradov : LargeRange := by
  intro B hB
  refine ⟨2 * B + 12, fun c1 hc1 => ⟨2 * B + 12, fun c2 hc2 => ?_⟩⟩
  have hasy := (isLittleO_log_rpow_rpow_atTop (B + 5) (by norm_num : (0 : ℝ) < 1 / 5)).bound
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp (hasy.and (eventually_ge_atTop (Real.exp 1)))
  refine ⟨2 * (300 * 16 * 3 + 8), X0, ?_⟩
  intro N A α lam a q hN hlo hhi hcond hq
  obtain ⟨hb, he⟩ := hX0 N hN
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (Real.exp_pos 1) he
  have hL1 : 1 ≤ Real.log N := by simpa using Real.log_le_log (Real.exp_pos 1) he
  set L := Real.log N with hLdef
  have hLpos : 0 < L := by linarith
  have hP15 : 0 < (N : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hN0 _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hLpos.le _),
    abs_of_nonneg hP15.le, one_mul] at hb
  have hLp : ∀ u v : ℝ, u ≤ v → L ^ u ≤ L ^ v := fun u v h =>
    Real.rpow_le_rpow_of_exponent_le hL1 h
  have hA0 : 0 < A := lt_of_lt_of_le (div_pos hN0 hLpos) hlo
  have hNA : (N : ℝ) ≤ A * L := by rwa [div_le_iff₀ hLpos] at hlo
  obtain ⟨hαe, hgcd, hlam, hq1, hqτ⟩ := hcond
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hLc1 : 0 < L ^ (-c1) := Real.rpow_pos_of_pos hLpos _
  have hLc1le : L ^ (-c1) ≤ 1 := by
    have := hLp (-c1) 0 (by linarith); simpa using this
  set τ := A ^ 2 / N * L ^ (-c1) with hτ
  have hτN : τ ≤ N * L ^ (-c1) := by
    rw [hτ]
    apply mul_le_mul_of_nonneg_right _ hLc1.le
    rw [div_le_iff₀ hN0]; nlinarith
  have hqN : q ≤ N := by
    have : (q : ℝ) ≤ N := by nlinarith
    exact_mod_cast this
  have hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2 := by
    rw [hαe, add_sub_cancel_left]
    refine hlam.trans ?_
    apply one_div_le_one_div_of_le (by positivity)
    rw [sq]; exact mul_le_mul_of_nonneg_left hqτ hq0.le
  have hcop : IsCoprime a (q : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
  have hdiff := sexp_eq_diff N A α hA0.le hhi
  have hbN := S_bound_M N N q a α hq1 hcop hα le_rfl
  have hbM := S_bound_M N ⌊(N : ℝ) - A⌋₊ q a α hq1 hcop hα (by
    apply Nat.floor_le_of_le; linarith)
  -- the pieces
  set P := (N : ℝ) * L ^ (-B - 1) with hP
  have hpow : ∀ u : ℝ, (N : ℝ) * L ^ (4 : ℝ) * L ^ u = N * L ^ (u + 4) := by
    intro u; rw [mul_assoc, ← Real.rpow_add hLpos]; ring_nf
  have hs1 : (N : ℝ) / Real.sqrt q ≤ N * L ^ (-(c2 / 2)) := by
    have hsq : L ^ (c2 / 2) ≤ Real.sqrt q := by
      rw [show L ^ (c2 / 2) = Real.sqrt (L ^ c2) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLpos.le]; ring_nf]
      exact Real.sqrt_le_sqrt hq
    rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hN0.le (Real.rpow_pos_of_pos hLpos _) hsq
  have hs2 : Real.sqrt (N * q) ≤ N * L ^ (-(c1 / 2)) := by
    have h1 : (N : ℝ) * q ≤ (N * L ^ (-(c1 / 2))) ^ 2 := by
      have hsq2 : (L ^ (-(c1 / 2))) ^ 2 = L ^ (-c1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
      have e : (N * L ^ (-(c1 / 2))) ^ 2 = N * (N * L ^ (-c1)) := by
        rw [mul_pow, hsq2]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (hqτ.trans hτN) hN0.le
    rw [Real.sqrt_le_left (by positivity)]
    exact h1
  have hs3 : (N : ℝ) ^ ((4 : ℝ) / 5) ≤ N * L ^ (-(B + 5)) := by
    have e : (N : ℝ) = N ^ ((4 : ℝ) / 5) * N ^ (1 / 5 : ℝ) := by
      rw [← Real.rpow_add hN0]; norm_num
    rw [Real.rpow_neg hLpos.le]
    have hLB : 0 < L ^ (B + 5) := Real.rpow_pos_of_pos hLpos _
    rw [← div_eq_mul_inv, le_div_iff₀ hLB]
    calc (N : ℝ) ^ ((4 : ℝ) / 5) * L ^ (B + 5) ≤ N ^ ((4 : ℝ) / 5) * N ^ (1 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hN0.le _)
      _ = N := e.symm
  have hs4 : (q : ℝ) ≤ N * L ^ (-c1) := hqτ.trans hτN
  have hlogs : (1 + L) ^ 4 ≤ 16 * L ^ (4 : ℝ) := by
    rw [show L ^ (4 : ℝ) = L ^ (4 : ℕ) by norm_cast]
    have : 1 + L ≤ 2 * L := by linarith
    calc (1 + L) ^ 4 ≤ (2 * L) ^ 4 := by gcongr
      _ = 16 * L ^ 4 := by ring
  have hL4 : 0 ≤ L ^ (4 : ℝ) := Real.rpow_nonneg hLpos.le _
  have hbig : 300 * ((N : ℝ) / Real.sqrt q + (N : ℝ) ^ ((4 : ℝ) / 5) + Real.sqrt (N * q)) *
      (1 + L) ^ 4 + (Real.log 4 + 4) * q ≤ (300 * 16 * 3 + 8) * P := by
    have hsum0 : 0 ≤ (N : ℝ) / Real.sqrt q + (N : ℝ) ^ ((4 : ℝ) / 5) + Real.sqrt (N * q) := by
      have := Real.sqrt_nonneg ((N : ℝ) * q)
      have := Real.rpow_nonneg hN0.le ((4 : ℝ) / 5)
      have := div_nonneg hN0.le (Real.sqrt_nonneg (q : ℝ))
      linarith
    have hl4 : Real.log 4 + 4 ≤ 8 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
    have t1 : (N : ℝ) * L ^ (-(c2 / 2)) * L ^ (4 : ℝ) ≤ P := by
      rw [mul_assoc, ← Real.rpow_add hLpos, hP]
      exact mul_le_mul_of_nonneg_left (hLp _ _ (by linarith)) hN0.le
    have t2 : (N : ℝ) * L ^ (-(B + 5)) * L ^ (4 : ℝ) ≤ P := by
      rw [mul_assoc, ← Real.rpow_add hLpos, hP]
      exact mul_le_mul_of_nonneg_left (hLp _ _ (by linarith)) hN0.le
    have t3 : (N : ℝ) * L ^ (-(c1 / 2)) * L ^ (4 : ℝ) ≤ P := by
      rw [mul_assoc, ← Real.rpow_add hLpos, hP]
      exact mul_le_mul_of_nonneg_left (hLp _ _ (by linarith)) hN0.le
    have t4 : (N : ℝ) * L ^ (-c1) ≤ P := by
      rw [hP]; exact mul_le_mul_of_nonneg_left (hLp _ _ (by linarith)) hN0.le
    have hA1 : 300 * ((N : ℝ) / Real.sqrt q + (N : ℝ) ^ ((4 : ℝ) / 5) + Real.sqrt (N * q)) *
        (1 + L) ^ 4 ≤ 300 * ((N : ℝ) / Real.sqrt q + (N : ℝ) ^ ((4 : ℝ) / 5) +
          Real.sqrt (N * q)) * (16 * L ^ (4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogs (by linarith)
    have hA2 : ((N : ℝ) / Real.sqrt q + (N : ℝ) ^ ((4 : ℝ) / 5) + Real.sqrt (N * q)) *
        L ^ (4 : ℝ) ≤ 3 * P := by
      have := mul_le_mul_of_nonneg_right (add_le_add (add_le_add hs1 hs3) hs2) hL4
      nlinarith
    have hA3 : (Real.log 4 + 4) * q ≤ 8 * P := by
      have hq0' : (0 : ℝ) ≤ q := hq0.le
      calc (Real.log 4 + 4) * q ≤ 8 * q := mul_le_mul_of_nonneg_right hl4 hq0'
        _ ≤ 8 * P := by linarith
    nlinarith
  have hPA : P ≤ A * L ^ (-B) := by
    rw [hP, show (-B - 1 : ℝ) = -B + (-1) by ring, Real.rpow_add hLpos, Real.rpow_neg_one]
    have hLB0 : 0 < L ^ (-B) := Real.rpow_pos_of_pos hLpos _
    calc (N : ℝ) * (L ^ (-B) * L⁻¹) = N / L * L ^ (-B) := by ring
      _ ≤ A * L ^ (-B) := mul_le_mul_of_nonneg_right hlo hLB0.le
  rw [hdiff]
  calc ‖LeanLab.PNTPort.Vinogradov.S N α - LeanLab.PNTPort.Vinogradov.S ⌊(N : ℝ) - A⌋₊ α‖
      ≤ ‖LeanLab.PNTPort.Vinogradov.S N α‖ +
        ‖LeanLab.PNTPort.Vinogradov.S ⌊(N : ℝ) - A⌋₊ α‖ := norm_sub_le _ _
    _ ≤ 2 * ((300 * 16 * 3 + 8) * P) := by linarith
    _ ≤ 2 * (300 * 16 * 3 + 8) * (A * L ^ (-B)) := by nlinarith
    _ = _ := by ring
end Zhan1122_large_range_helpers

/-- LEAF: page 263 lines 1 and 2, "As for `N L⁻¹ ≤ A ≤ N`, (1.3) follows immediately from
Vinogradov's classical result". Class MEDIUM. Needs `c₁` large, since `q ≤ τ ≤ N L^{-c₁}` enters
Vinogradov's bound through `(Nq)^{1/2}`. -/
theorem large_range_leaf : LargeRange := largeRange_of_vinogradov

/-- The bound of display (3.1), page 263, after the reduction:
`Σ_{χ≠χ₀} |Σ_{N-A<n≤N} Λ(n) χ(n) e(nλ)| ≪ q^{1/2} A L^{-B-1}`. -/
def Eq31 : Prop :=
  ∀ B : ℝ, 0 < B → ∃ c1m : ℝ, ∀ c1 ≥ c1m, ∃ c2m : ℝ, ∀ c2 ≥ c2m, ∃ c3 : ℝ, 0 < c3 ∧
    ∃ K N₀ : ℝ, ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) [NeZero q], N₀ ≤ N → Hyp2 c1 c2 c3 N A lam q →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖Schi χ lam N A‖
        ≤ K * (q : ℝ) ^ (1 / 2 : ℝ) * A * Real.log N ^ (-B - 1)

/-- The "well-known approach" display on page 263, before (3.1): with `α = a/q + λ`,
`(a, q) = 1`, `S(α; N, A) ≪ L q^{-1/2} Σ_{χ≠χ₀} |Σ Λ(n) χ(n) e(nλ)| + L² + L A q^{-1/2}`.
The side conditions `1 ≤ A ≤ N` and `q ≤ N` are added; they hold under Theorem 2. -/
def WellKnown : Prop :=
  ∃ K N₀ : ℝ, ∀ (N : ℕ) (A α lam : ℝ) (a : ℤ) (q : ℕ) [NeZero q], N₀ ≤ N → 1 ≤ A →
    A ≤ N → α = a / q + lam → Int.gcd a q = 1 → (q : ℝ) ≤ N →
    ‖Sexp α N A‖ ≤ K * (Real.log N * (q : ℝ) ^ (-(1 / 2) : ℝ) *
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖Schi χ lam N A‖)
      + Real.log N ^ (2 : ℝ) + Real.log N * A * (q : ℝ) ^ (-(1 / 2) : ℝ))

section Zhan1122_wellKnown_helpers
/-- Gauss sum bound `|τ(χ)| ≤ √q` for every Dirichlet character mod `q`, Davenport ch. 9,
by Parseval over the twists `τ(χ, e(a·/q))`. PROVED, port of `gaussSum_norm_le` of U-1529. -/
private theorem gaussSum_norm_le_wk {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖gaussSum χ ZMod.stdAddChar‖ ≤ √q := by
  classical
  let e136 : AddChar (ZMod q) ℂ := ZMod.stdAddChar
  let G : ZMod q → ℂ := fun a => gaussSum χ (e136.mulShift a)
  have hortho (t : ZMod q) : ∑ a : ZMod q, e136 (t * a) = if t = 0 then (q : ℂ) else 0 := by
    by_cases ht : t = 0
    · simp [ht, e136]
    · rw [ite_eq_right ht]
      exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q ht)
  have hstar (x : ZMod q) : star (e136 x) = e136 (-x) := by
    simpa [e136, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv] using
      (Complex.inv_eq_conj (Circle.norm_coe (ZMod.toCircle x))).symm
  have henergy : (∑ a : ZMod q, G a * star (G a)) =
      q * ∑ x : ZMod q, χ x * star (χ x) := by
    simp only [G, gaussSum, star_sum, star_mul, AddChar.mulShift_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    have hterm (a y : ZMod q) :
        χ x * e136 (a * x) * (star (e136 (a * y)) * star (χ y)) =
          (χ x * star (χ y)) * e136 ((x - y) * a) := by
      rw [hstar]
      calc
        _ = (χ x * star (χ y)) * (e136 (a * x) * e136 (-(a * y))) := by ring
        _ = _ := by rw [← AddChar.map_add_eq_mul]; congr 2 <;> ring
    simp_rw [hterm]
    simp_rw [← Finset.mul_sum, hortho]
    simp [sub_eq_zero, mul_ite]
    ring
  have hchars : (∑ x : ZMod q, χ x * star (χ x)) = (q.totient : ℂ) := by
    have ht (x : ZMod q) : χ x * star (χ x) = (1 : DirichletCharacter ℂ q) x := by
      by_cases hx : IsUnit x
      · change χ x * (starRingEnd ℂ) (χ x) = _
        rw [Complex.mul_conj', ← hx.unit_spec, χ.unit_norm_eq_one]
        simp [MulChar.one_apply hx]
      · simp [MulChar.map_nonunit _ hx]
    simp_rw [ht]
    rw [MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
  rw [hchars] at henergy
  change (∑ a : ZMod q, G a * (starRingEnd ℂ) (G a)) = _ at henergy
  simp_rw [Complex.mul_conj'] at henergy
  have hreal : (∑ a : ZMod q, ‖G a‖ ^ 2) = (q : ℝ) * q.totient := by
    exact_mod_cast henergy
  have hunit (u : (ZMod q)ˣ) : ‖G u‖ = ‖gaussSum χ e136‖ := by
    dsimp [G]
    rw [gaussSum_mulShift_eq, norm_mul, DirichletCharacter.unit_norm_eq_one, one_mul]
  have htriv : (∑ a : ZMod q, ((1 : DirichletCharacter ℂ q) a).re) = (q.totient : ℝ) := by
    have h := MulChar.sum_one_eq_card_units (R := ZMod q) (R' := ℂ)
    rw [ZMod.card_units_eq_totient] at h
    have hh := congrArg (fun z : ℂ => Complex.reCLM z) h
    rw [map_sum] at hh
    simpa using hh
  have hlow : (q.totient : ℝ) * ‖gaussSum χ e136‖ ^ 2 ≤ ∑ a : ZMod q, ‖G a‖ ^ 2 := by
    calc
      _ = ∑ a : ZMod q, ((1 : DirichletCharacter ℂ q) a).re * ‖gaussSum χ e136‖ ^ 2 := by
        rw [← Finset.sum_mul, htriv]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro a _
        by_cases ha : IsUnit a
        · rw [← ha.unit_spec, MulChar.one_apply (Units.isUnit ha.unit), Complex.one_re, one_mul,
            hunit]
        · rw [MulChar.map_nonunit _ ha, Complex.zero_re, zero_mul]
          positivity
  have hpos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
  change ‖gaussSum χ e136‖ ^ 2 ≤ (q : ℝ)
  rw [hreal] at hlow
  nlinarith

/-- Port of U-1529 `stdAddChar_eq_sum_gauss`: for a unit `m` mod `q`,
`e(m/q) = (1/φ(q)) Σ_χ χ(m⁻¹) τ(χ)`, Davenport ch. 9 (1), p. 65. PROVED. -/
private theorem stdAddChar_eq_sum_gauss_wk {q : ℕ} [NeZero q] {m : ZMod q} (hm : IsUnit m) :
    ZMod.stdAddChar m = (1 / (q.totient : ℂ)) *
      ∑ χ : DirichletCharacter ℂ q, χ m⁻¹ * gaussSum χ ZMod.stdAddChar := by
  unfold gaussSum
  have h_inner : ∀ χ : DirichletCharacter ℂ q,
      χ m⁻¹ * ∑ a : ZMod q, χ a * ZMod.stdAddChar a =
      ∑ a : ZMod q, χ m⁻¹ * (χ a * ZMod.stdAddChar a) := by
    intro χ
    rw [Finset.mul_sum]
  simp_rw [h_inner]
  rw [Finset.sum_comm]
  have h_sum : ∀ a : ZMod q,
      ∑ χ : DirichletCharacter ℂ q, χ m⁻¹ * (χ a * ZMod.stdAddChar a) =
      (∑ χ : DirichletCharacter ℂ q, χ m⁻¹ * χ a) * ZMod.stdAddChar a := by
    intro a
    have : (fun χ : DirichletCharacter ℂ q => χ m⁻¹ * (χ a * ZMod.stdAddChar a)) = (fun χ : DirichletCharacter ℂ q => (χ m⁻¹ * χ a) * ZMod.stdAddChar a) := by
      ext χ
      rw [mul_assoc]
    rw [this, Finset.sum_mul]
  simp_rw [h_sum]
  have h_char_sum : ∀ a : ZMod q, ∑ χ : DirichletCharacter ℂ q, χ m⁻¹ * χ a = if m = a then (q.totient : ℂ) else 0 := by
    intro a
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hm]
  simp_rw [h_char_sum]
  have h_eval : ∑ a : ZMod q, (if m = a then (q.totient : ℂ) else 0) * ZMod.stdAddChar a = (q.totient : ℂ) * ZMod.stdAddChar m := by
    rw [Finset.sum_eq_single m]
    · split_ifs with h_if
      · rfl
      · contradiction
    · intro b _ hb
      split_ifs with h_if
      · exact False.elim (hb h_if.symm)
      · rw [zero_mul]
    · intro h
      exfalso
      exact h (Finset.mem_univ m)
  rw [h_eval, ← mul_assoc]
  have h_div : (1 / (q.totient : ℂ)) * (q.totient : ℂ) = 1 := by
    rw [one_div, inv_mul_cancel₀]
    have h_totient_pos : 0 < q.totient := Nat.totient_pos.mpr (NeZero.pos q)
    exact_mod_cast ne_of_gt h_totient_pos
  rw [h_div, one_mul]

/-- Evaluating a character at an inverse unit is evaluating the inverse character. PROVED. -/
private lemma character_inv_unit_wk {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {m : ZMod q} (hm : IsUnit m) : χ m⁻¹ = χ⁻¹ m := by
  rw [MulChar.inv_apply, ← hm.unit_spec, Ring.inverse_unit, ZMod.inv_coe_unit]

/-- Pointwise character expansion, page 263: for a unit `m` and any `n`,
`[(n, q) = 1] e(mn/q) = (1/φ(q)) Σ_χ χ̄(m) τ(χ) χ̄(n)`. PROVED. -/
private lemma unit_expansion_wk {q : ℕ} [NeZero q] {m : ZMod q} (hm : IsUnit m) (n : ℕ) :
    (if IsUnit (n : ZMod q) then ZMod.stdAddChar (m * (n : ZMod q)) else 0) =
      (1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q,
        χ⁻¹ m * gaussSum χ ZMod.stdAddChar * χ⁻¹ (n : ZMod q) := by
  by_cases hn : IsUnit (n : ZMod q)
  · rw [if_pos hn, stdAddChar_eq_sum_gauss_wk (hm.mul hn)]
    simp_rw [character_inv_unit_wk _ (hm.mul hn), map_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro χ _
    ring
  · rw [if_neg hn]
    simp [MulChar.map_nonunit _ hn]

private lemma ee_add_wk (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma norm_ee_wk (x : ℝ) : ‖ee x‖ = 1 := by
  unfold ee; rw [Complex.norm_exp]; simp

private lemma stdAddChar_int_mul_wk {q : ℕ} [NeZero q] (a : ℤ) (n : ℕ) :
    ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q)) = ee ((a : ℝ) * n / q) := by
  have h := ZMod.stdAddChar_coe (N := q) (a * (n : ℤ))
  simp only [Int.cast_mul, Int.cast_natCast] at h
  rw [h]
  unfold ee
  congr 1
  push_cast
  ring

/-- Ramanujan's sum at a reduced residue: `Σ_{b < q, (b,q)=1} e(ab/q) = μ(q)` for
`(a,q) = 1`; it turns the reduced residues into the main term `μ(q)/φ(q) T(η)` of `R`,
p. 357 and p. 361. Unit U-1519. -/
private theorem ramanujan_coprime_wk {q a : ℕ} (hq : 1 ≤ q) (ha : Nat.Coprime a q) :
    ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q), ee ((a : ℝ) * b / q) =
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
  classical
  let c : ℕ → ℂ := fun n => ∑ b ∈ (Finset.range n).filter (fun b => Nat.Coprime b n), ee ((a : ℝ)*b/n)
  have hfiber : ∀ n : ℕ, 0 < n → ∀ d ∈ n.divisors,
      (∑ b ∈ (Finset.range n).filter (fun b => Nat.gcd n b = d), ee ((a : ℝ)*b/n)) = c (n/d) := by
    intro n hn d hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hn
    obtain ⟨r, rfl⟩ := Nat.dvd_of_mem_divisors hd
    rw [Nat.mul_div_cancel_left r hd0]
    dsimp [c]
    symm
    apply Finset.sum_bij (fun b _ => d*b)
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_range] at hb ⊢
      refine ⟨by nlinarith [hb.1], ?_⟩
      rw [Nat.gcd_mul_left, show Nat.gcd r b=1 from hb.2.symm, mul_one]
    · intro b hb b' hb' he
      exact Nat.eq_of_mul_eq_mul_left hd0 he
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_range] at hb
      have hdb : d ∣ b := hb.2 ▸ Nat.gcd_dvd_right (d*r) b
      obtain ⟨u, rfl⟩ := hdb
      refine ⟨u, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · exact (Nat.mul_lt_mul_left hd0).mp hb.1
      · rw [Nat.gcd_mul_left] at hb
        have hg : Nat.gcd r u = 1 := by nlinarith [hb.2]
        exact (show Nat.Coprime r u from hg).symm
    · intro b hb
      have hr0 : r ≠ 0 := by intro hr; subst r; simp at hn
      push_cast
      field_simp
  have hgroup : ∀ n : ℕ, 0 < n → (∑ d ∈ n.divisors, c d) =
      ∑ b ∈ Finset.range n, ee ((a : ℝ)*b/n) := by
    intro n hn
    rw [← Nat.sum_div_divisors n c]
    calc (∑ d ∈ n.divisors, c (n/d)) = ∑ d ∈ n.divisors,
        ∑ b ∈ (Finset.range n).filter (fun b => Nat.gcd n b = d), ee ((a : ℝ)*b/n) := by
          apply Finset.sum_congr rfl
          intro d hd; exact (hfiber n hn d hd).symm
      _ = _ := Finset.sum_fiberwise_of_maps_to
        (fun b hb => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n b, by omega⟩) _
  have htotal : ∀ n : ℕ, 0 < n → n ∣ q →
      (∑ b ∈ Finset.range n, ee ((a : ℝ)*b/n)) = if n=1 then 1 else 0 := by
    intro n hn hnq
    by_cases hn1 : n=1
    · subst n; simp [ee]
    · rw [ite_eq_right hn1]
      have hac : Nat.Coprime a n := ha.of_dvd_right hnq
      have hp : IsPrimitiveRoot (ee ((a : ℝ)/n)) n := by
        convert Complex.isPrimitiveRoot_exp_of_coprime a n (by omega) hac using 1
        unfold ee; push_cast; congr 1
      have hepow : ∀ b : ℕ, ee ((a : ℝ)*b/n) = ee ((a : ℝ)/n)^b := by
        intro b
        induction b with
        | zero => simp [ee]
        | succ b ih => rw [pow_succ, ← ih, ← ee_add_wk]; congr 1; push_cast; ring
      simp_rw [hepow]
      exact hp.geom_sum_eq_zero (by omega)
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on
    (f := c) (g := fun n => if n=1 then (1 : ℂ) else 0) {n | n ∣ q}
    (fun m n hmn hn => hmn.trans hn)).mp
      (fun n hn hnq => (hgroup n hn).trans (htotal n hn hnq)) q (by omega) (dvd_refl q)
  rw [Nat.sum_divisorsAntidiagonal (fun d r => ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (if r=1 then 1 else 0))] at hinv
  have hs : (∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
      (if q/d=1 then 1 else 0)) = ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
    rw [Finset.sum_eq_single q]
    · rw [Nat.div_self (by omega), ite_eq_left rfl, mul_one]
    · intro d hd hdq
      have hd' := Nat.dvd_of_mem_divisors hd
      have hneq : q/d ≠ 1 := by
        intro h
        have := Nat.div_mul_cancel hd'
        rw [h, one_mul] at this
        exact hdq this
      rw [ite_eq_right hneq, mul_zero]
    · intro h; exact False.elim (h (Nat.mem_divisors_self q (by omega)))
  rw [hs] at hinv
  exact hinv.symm

private theorem gaussSum_one_wk {q : ℕ} [NeZero q] :
    gaussSum (1 : DirichletCharacter ℂ q) ZMod.stdAddChar = (ArithmeticFunction.moebius q : ℂ) := by
  classical
  have hsum : gaussSum (1 : DirichletCharacter ℂ q) ZMod.stdAddChar =
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ee ((1 : ℝ) * a / q) := by
    unfold gaussSum
    rw [Finset.sum_filter]
    apply Finset.sum_bij (fun a _ => a.val)
    · intro a _
      exact Finset.mem_range.mpr a.val_lt
    · intro a _ b _ h
      exact ZMod.val_injective q h
    · intro b hb
      refine ⟨(b : ZMod q), Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hb)]
    · intro a _
      have hcop : IsUnit a ↔ Nat.Coprime a.val q := by
        rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      by_cases ha : IsUnit a
      · rw [MulChar.one_apply ha, one_mul, if_pos (hcop.mp ha)]
        have he := ZMod.stdAddChar_coe (N := q) (a.val : ℤ)
        simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at he
        rw [he]
        unfold ee
        congr 1
        push_cast
        ring
      · rw [MulChar.map_nonunit _ ha, zero_mul, if_neg (fun h => ha (hcop.mpr h))]
  rw [hsum]
  simpa only [Nat.cast_one] using ramanujan_coprime_wk (q := q) (a := 1) (NeZero.pos q) (Nat.coprime_one_left q)

/- parity helper -/
private lemma odd_of_mul_odd_wk {p m : ℕ} (h : Odd (p * m)) : Odd m := by
  rw [Nat.odd_iff] at h ⊢
  by_contra hc
  have h0 : m % 2 = 0 := by omega
  rw [Nat.mul_mod, h0, mul_zero, Nat.zero_mod] at h
  omega

/- C': p <= (p-1)^2 for p >= 3 -/
private lemma prime_le_pred_sq_wk {p : ℕ} (hp : 3 ≤ p) : p ≤ (p - 1) ^ 2 := by
  obtain ⟨t, rfl⟩ : ∃ t, p = t + 3 := ⟨p - 3, by omega⟩
  have h : t + 3 - 1 = t + 2 := by omega
  rw [h, pow_two]
  nlinarith

/- D: n <= 4 * totient n ^ 2, over the reals -/
private lemma totient_key_wk (n : ℕ) :
    (n:ℝ) ≤ 4 * (n.totient:ℝ) ^ 2 ∧ (Odd n → (n:ℝ) ≤ 2 * (n.totient:ℝ) ^ 2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp
    · rcases Nat.eq_or_lt_of_le hpos with h1 | h2
      · subst h1; norm_num
      · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
        obtain ⟨m, rfl⟩ := hpdvd
        have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp.two_le
        have hp0 : (0:ℝ) ≤ (p:ℝ) := by linarith
        have hm : 0 < m := by
          rcases Nat.eq_zero_or_pos m with h | h
          · subst h; simp at h2
          · exact h
        have hlt : m < p * m := by
          have h2p := hp.two_le
          have hm1 : 0 < m := hm
          nlinarith
        obtain ⟨ihm, ihm2⟩ := ih m hlt
        have hpp : (p:ℝ) ≤ (p:ℝ)^2 := by nlinarith
        have h1p : ((p - 1 : ℕ) : ℝ) = (p:ℝ) - 1 := by
          rw [Nat.cast_sub hp.one_le]; norm_num
        constructor
        · by_cases hpm : p ∣ m
          · rw [Nat.totient_mul_of_prime_of_dvd hp hpm]; push_cast
            calc (p:ℝ) * (m:ℝ) ≤ (p:ℝ) * (4 * (m.totient:ℝ)^2) :=
                  mul_le_mul_of_nonneg_left ihm hp0
              _ = 4 * (p:ℝ) * (m.totient:ℝ)^2 := by ring
              _ ≤ 4 * (p:ℝ)^2 * (m.totient:ℝ)^2 := by
                  nlinarith [hpp, sq_nonneg (m.totient:ℝ)]
              _ = 4 * ((p:ℝ) * (m.totient:ℝ))^2 := by ring
          · rw [Nat.totient_mul_of_prime_of_not_dvd hp hpm]
            push_cast [h1p]
            rcases eq_or_lt_of_le hp.two_le with hp_eq | hp_gt
            · subst hp_eq
              norm_num
              have hmo : Odd m := by
                rw [← Nat.not_even_iff_odd, even_iff_two_dvd]; exact hpm
              have hs2 := ihm2 hmo
              calc (2:ℝ) * (m:ℝ) ≤ 2 * (2 * (m.totient:ℝ)^2) :=
                    mul_le_mul_of_nonneg_left hs2 (by norm_num)
                _ = 4 * (m.totient:ℝ)^2 := by ring
            · have hp3 : (3:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp_gt
              have hsq : (p:ℝ) ≤ ((p:ℝ) - 1)^2 := by nlinarith
              calc (p:ℝ) * (m:ℝ) ≤ (p:ℝ) * (4 * (m.totient:ℝ)^2) :=
                    mul_le_mul_of_nonneg_left ihm hp0
                _ = 4 * (p:ℝ) * (m.totient:ℝ)^2 := by ring
                _ ≤ ((p:ℝ) - 1)^2 * (4 * (m.totient:ℝ)^2) := by
                    nlinarith [hsq, sq_nonneg (m.totient:ℝ)]
                _ = 4 * (((p:ℝ) - 1) * (m.totient:ℝ))^2 := by ring
        · intro hodd
          have hmo : Odd m := odd_of_mul_odd_wk hodd
          have hs2 := ihm2 hmo
          by_cases hp_eq : p = 2
          · subst hp_eq
            exact absurd hodd (by
              rw [Nat.odd_iff, Nat.mul_mod]; simp)
          · have hp3 : (3:ℝ) ≤ (p:ℝ) := by
              have : 3 ≤ p := by have := hp.two_le; omega
              exact_mod_cast this
            by_cases hpm : p ∣ m
            · rw [Nat.totient_mul_of_prime_of_dvd hp hpm]; push_cast
              calc (p:ℝ) * (m:ℝ) ≤ (p:ℝ) * (2 * (m.totient:ℝ)^2) :=
                    mul_le_mul_of_nonneg_left hs2 hp0
                _ = 2 * (p:ℝ) * (m.totient:ℝ)^2 := by ring
                _ ≤ 2 * (p:ℝ)^2 * (m.totient:ℝ)^2 := by
                    nlinarith [hpp, sq_nonneg (m.totient:ℝ)]
                _ = 2 * ((p:ℝ) * (m.totient:ℝ))^2 := by ring
            · rw [Nat.totient_mul_of_prime_of_not_dvd hp hpm]
              push_cast [h1p]
              have hsq : (p:ℝ) ≤ ((p:ℝ) - 1)^2 := by nlinarith
              calc (p:ℝ) * (m:ℝ) ≤ (p:ℝ) * (2 * (m.totient:ℝ)^2) :=
                    mul_le_mul_of_nonneg_left hs2 hp0
                _ = 2 * (p:ℝ) * (m.totient:ℝ)^2 := by ring
                _ ≤ ((p:ℝ) - 1)^2 * (2 * (m.totient:ℝ)^2) := by
                    nlinarith [hsq, sq_nonneg (m.totient:ℝ)]
                _ = 2 * (((p:ℝ) - 1) * (m.totient:ℝ))^2 := by ring

private lemma totient_sq_ge_wk (n : ℕ) : (n:ℝ) ≤ 4 * (n.totient:ℝ) ^ 2 := (totient_key_wk n).1

/-- The product bound: `∏ p ≤ (|s| + 1) ∏ (p - 1)`, i.e. `∏ p/(p - 1) ≤ |s| + 1`. Induction on the maximum element:
removing `a` leaves `|s| - 1` elements, all `≥ 2` and `< a`, so `a ≥ |s| + 1`, and `a ≥ |s| + 1` is
exactly what `a·|s| ≤ (|s| + 1)(a - 1)` needs. -/
private theorem prod_le_card_succ_mul_prod_pred_wk {s : Finset ℕ} (h2 : ∀ p ∈ s, 2 ≤ p) :
    ∏ p ∈ s, p ≤ (s.card + 1) * ∏ p ∈ s, (p - 1) := by
  revert h2
  refine Finset.induction_on_max s ?_ ?_
  · intro _
    simp
  · intro a s ha ih h2
    have h2a : 2 ≤ a := h2 a (Finset.mem_insert_self a s)
    have h2s : ∀ p ∈ s, 2 ≤ p := fun p hp => h2 p (Finset.mem_insert_of_mem hp)
    have han : a ∉ s := fun h => absurd (ha a h) (lt_irrefl a)
    have hP := ih h2s
    have hsub : s ⊆ Finset.Icc 2 (a - 1) := by
      intro x hx
      rw [Finset.mem_Icc]
      exact ⟨h2s x hx, by have := ha x hx; omega⟩
    have hcard : s.card ≤ a - 2 := by
      have := Finset.card_le_card hsub
      rw [Nat.card_Icc] at this
      omega
    have ham : s.card + 2 ≤ a := by omega
    obtain ⟨t, ht⟩ : ∃ t, a = s.card + 2 + t := ⟨a - (s.card + 2), by omega⟩
    have ha1 : a - 1 = s.card + 1 + t := by omega
    rw [Finset.prod_insert han, Finset.prod_insert han, Finset.card_insert_of_notMem han, ha1, ht]
    calc (s.card + 2 + t) * ∏ p ∈ s, p
        ≤ (s.card + 2 + t) * ((s.card + 1) * ∏ p ∈ s, (p - 1)) :=
          Nat.mul_le_mul_left _ hP
      _ = ((s.card + 2 + t) * (s.card + 1)) * ∏ p ∈ s, (p - 1) := by ring
      _ ≤ ((s.card + 1 + 1) * (s.card + 1 + t)) * ∏ p ∈ s, (p - 1) := by
          refine Nat.mul_le_mul_right _ ?_
          nlinarith
      _ = (s.card + 1 + 1) * ((s.card + 1 + t) * ∏ p ∈ s, (p - 1)) := by ring

/-- `n ≤ φ(n) * (number of distinct prime divisors of n + 1)`. -/
private theorem totient_mul_card_succ_ge_wk (n : ℕ) :
    n ≤ Nat.totient n * (n.primeFactors.card + 1) := by
  have hid := Nat.totient_mul_prod_primeFactors n
  have hP : ∏ p ∈ n.primeFactors, p ≤
      (n.primeFactors.card + 1) * ∏ p ∈ n.primeFactors, (p - 1) :=
    prod_le_card_succ_mul_prod_pred_wk fun p hp =>
      (Nat.prime_of_mem_primeFactors hp).two_le
  have hQ : 0 < ∏ p ∈ n.primeFactors, (p - 1) := by
    refine Finset.prod_pos fun p hp => ?_
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have hmain : n * ∏ p ∈ n.primeFactors, (p - 1) ≤
      (Nat.totient n * (n.primeFactors.card + 1)) * ∏ p ∈ n.primeFactors, (p - 1) := by
    calc n * ∏ p ∈ n.primeFactors, (p - 1)
        = Nat.totient n * ∏ p ∈ n.primeFactors, p := hid.symm
      _ ≤ Nat.totient n * ((n.primeFactors.card + 1) *
            ∏ p ∈ n.primeFactors, (p - 1)) := Nat.mul_le_mul_left _ hP
      _ = (Nat.totient n * (n.primeFactors.card + 1)) *
            ∏ p ∈ n.primeFactors, (p - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmain hQ

private theorem totient_ge_div_card_succ_wk (n : ℕ) :
    (n : ℝ) / ((n.primeFactors.card : ℝ) + 1) ≤ (Nat.totient n : ℝ) := by
  have h := totient_mul_card_succ_ge_wk n
  have hc : (0 : ℝ) < (n.primeFactors.card : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hc]
  have h' : (n : ℝ) ≤ (Nat.totient n : ℝ) * ((n.primeFactors.card : ℝ) + 1) := by
    exact_mod_cast h
  linarith

private theorem two_pow_card_primeFactors_le_wk {n : ℕ} (hn : 1 ≤ n) :
    2 ^ n.primeFactors.card ≤ n := by
  have key : ∀ s : Finset ℕ, (∀ p ∈ s, 2 ≤ p) → 2 ^ s.card ≤ ∏ p ∈ s, p := by
    intro s
    induction s using Finset.induction with
    | empty => intro _; simp
    | insert a s ha ih =>
        intro hs
        have h2a : 2 ≤ a := hs a (Finset.mem_insert_self a s)
        have h2s : ∀ p ∈ s, 2 ≤ p := fun p hp => hs p (Finset.mem_insert_of_mem hp)
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
        calc 2 ^ s.card * 2 ≤ (∏ p ∈ s, p) * a := Nat.mul_le_mul (ih h2s) h2a
          _ = a * ∏ p ∈ s, p := by ring
  have h1 : 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p :=
    key _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hpos : 0 < n := by omega
  exact h1.trans (Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd n))

private theorem card_primeFactors_le_log_div_wk {n : ℕ} (hn : 1 ≤ n) :
    (n.primeFactors.card : ℝ) ≤ Real.log n / Real.log 2 := by
  have h2 := two_pow_card_primeFactors_le_wk hn
  have h2' : (2 : ℝ) ^ n.primeFactors.card ≤ (n : ℝ) := by exact_mod_cast h2
  have hbase : (0 : ℝ) < (2 : ℝ) ^ n.primeFactors.card := by positivity
  have hlog := Real.log_le_log hbase h2'
  rw [Real.log_pow] at hlog
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog2]
  linarith

/-- **`φ(n) ≫ n / log n`**: `log 2 · n / (1 + log n) ≤ φ(n)` for `n ≥ 1`, the shape the coefficient
bound `‖c'‖ ≪ q^{-3/2} (1 + log q)^2` needs. -/
private theorem totient_ge_log_two_mul_div_wk {n : ℕ} (hn : 1 ≤ n) :
    Real.log 2 * (n : ℝ) / (1 + Real.log n) ≤ (Nat.totient n : ℝ) := by
  have hφ := totient_ge_div_card_succ_wk n
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2lt : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    linarith
  have hlog1 : (0 : ℝ) ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hk := card_primeFactors_le_log_div_wk hn
  -- `k + 1 ≤ (1 + log n) / log 2`
  have hk2 : (n.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [le_div_iff₀ hlog2] at hk
    linarith
  have hk1 : ((n.primeFactors.card : ℝ) + 1) * Real.log 2 ≤ 1 + Real.log n := by
    nlinarith [hk2, hlog2lt]
  have hone : (0 : ℝ) < (n.primeFactors.card : ℝ) + 1 := by positivity
  -- `log 2 · n / (1 + log n) ≤ n / (k + 1)`
  have hstep : Real.log 2 * (n : ℝ) / (1 + Real.log n) ≤
      (n : ℝ) / ((n.primeFactors.card : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < 1 + Real.log n) hone]
    nlinarith [hk1, hnpos, hlog2]
  exact hstep.trans hφ
/-- Page 263, the principal character term: `|τ(χ₀)| = |c_q(1)| = |μ(q)| ≤ 1`, Hardy-Wright
Theorem 271, Davenport ch. 26 p. 147. PROVED. -/
private theorem gaussSum_one_norm_le_wk {q : ℕ} [NeZero q] :
    ‖gaussSum (1 : DirichletCharacter ℂ q) ZMod.stdAddChar‖ ≤ 1 := by
  rw [gaussSum_one_wk, Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

/-- Page 263, `φ(q) ≫ q^{1/2}`: `√q ≤ 2 φ(q)`, from `q ≤ 4 φ(q)²`. PROVED. -/
private theorem sqrt_le_two_totient_wk (q : ℕ) (_hq : 1 ≤ q) :
    Real.sqrt q ≤ 2 * (q.totient : ℝ) := by
  calc Real.sqrt q ≤ Real.sqrt ((2 * (q.totient : ℝ)) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [totient_sq_ge_wk q])
    _ = 2 * (q.totient : ℝ) := Real.sqrt_sq (by positivity)

/-- Page 263, `φ(q) ≫ q L⁻¹`: from `φ(q)/q ≥ 1/(ω(q)+1)` and `ω(q) ≤ log q / log 2`. PROVED. -/
private theorem le_log_mul_totient_wk (q : ℕ) (hq : 1 ≤ q) :
    (q : ℝ) ≤ 2 * (Real.log q + 1) * (q.totient : ℝ) := by
  have h := totient_ge_log_two_mul_div_wk hq
  have hl : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  rw [div_le_iff₀ (by linarith)] at h
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  nlinarith [mul_le_mul_of_nonneg_right hlog2.le hq0]

/-- Page 263: the mass of one prime `p` on `n ≤ N`, `p ∣ n`, is `Σ Λ(n) ≤ log N`, since only
the powers `p^k ≤ N` count, each with `Λ = log p`. PROVED. -/
private lemma prime_mass_le_wk (N p : ℕ) (hp : p.Prime) (hN : 1 ≤ N) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n), Λ n ≤ Real.log N := by
  classical
  set S := (Finset.Icc 1 N).filter (fun n => p ∣ n)
  set K := Nat.log p N
  have hsub : S.filter (fun n => Λ n ≠ 0) ⊆ (Finset.Icc 1 K).image (fun k => p ^ k) := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨⟨hn1, hnN⟩, hpn⟩, hΛ⟩ := hn
    rw [ArithmeticFunction.vonMangoldt_ne_zero_iff, isPrimePow_nat_iff] at hΛ
    obtain ⟨r, k, hr, hk, rfl⟩ := hΛ
    have hpr : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hpn)
    subst hpr
    simp only [Finset.mem_image, Finset.mem_Icc]
    exact ⟨k, ⟨hk, Nat.le_log_of_pow_le hp.one_lt hnN⟩, rfl⟩
  have hval : ∀ n ∈ S.filter (fun n => Λ n ≠ 0), Λ n = Real.log p := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨⟨hn1, hnN⟩, hpn⟩, hΛ⟩ := hn
    rw [ArithmeticFunction.vonMangoldt_ne_zero_iff, isPrimePow_nat_iff] at hΛ
    obtain ⟨r, k, hr, hk, rfl⟩ := hΛ
    have hpr : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hpn)
    subst hpr
    rw [ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  have hcard : (S.filter (fun n => Λ n ≠ 0)).card ≤ K := by
    calc _ ≤ ((Finset.Icc 1 K).image (fun k => p ^ k)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 K).card := Finset.card_image_le
      _ = K := by simp
  have hlogp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have hp0 := hp.pos
  calc ∑ n ∈ S, Λ n = ∑ n ∈ S.filter (fun n => Λ n ≠ 0), Λ n :=
        (Finset.sum_filter_ne_zero _).symm
    _ = (S.filter (fun n => Λ n ≠ 0)).card * Real.log p := by
        rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
    _ ≤ K * Real.log p := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlogp
    _ = Real.log ((p ^ K : ℕ) : ℝ) := by push_cast; rw [Real.log_pow]
    _ ≤ Real.log N := by
        apply Real.log_le_log (by positivity)
        exact_mod_cast Nat.pow_log_le_self p (by omega)

/-- Page 263, "drop `(n, q) > 1` at cost `O(L²)`": the `n ≤ N` with `Λ(n) ≠ 0` and
`(n, q) > 1` are powers of the at most `log q / log 2` primes `p ∣ q`, each `p` giving mass
`≤ log N`. PROVED. -/
private theorem noncoprime_mass_wk (N q : ℕ) (hN : 2 ≤ N) (hq : 1 ≤ q) (hqN : q ≤ N) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n q), Λ n ≤
      2 * Real.log N ^ 2 := by
  classical
  have hnn : ∀ (n p : ℕ), 0 ≤ (if p ∣ n then Λ n else 0) := by
    intro n p; split_ifs
    · exact ArithmeticFunction.vonMangoldt_nonneg
    · exact le_refl _
  have hpt : ∀ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n q),
      Λ n ≤ ∑ p ∈ q.primeFactors, (if p ∣ n then Λ n else 0) := by
    intro n hn
    simp only [Finset.mem_filter] at hn
    obtain ⟨p, hp, hpn, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn.2
    have hpmem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpq, by omega⟩
    calc Λ n = (if p ∣ n then Λ n else 0) := by rw [if_pos hpn]
      _ ≤ _ := Finset.single_le_sum (f := fun p => if p ∣ n then Λ n else 0)
          (fun i _ => hnn n i) hpmem
  calc _ ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n q),
        ∑ p ∈ q.primeFactors, (if p ∣ n then Λ n else 0) := Finset.sum_le_sum hpt
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ q.primeFactors, (if p ∣ n then Λ n else 0) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro i _ _
        exact Finset.sum_nonneg (fun p _ => hnn i p)
    _ = ∑ p ∈ q.primeFactors, ∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n), Λ n := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.sum_filter]
    _ ≤ ∑ p ∈ q.primeFactors, Real.log N := by
        apply Finset.sum_le_sum
        intro p hp
        exact prime_mass_le_wk N p (Nat.prime_of_mem_primeFactors hp) (by omega)
    _ = q.primeFactors.card * Real.log N := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * Real.log N ^ 2 := by
        have hc := card_primeFactors_le_log_div_wk hq
        have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
        have hlq : Real.log q ≤ Real.log N :=
          Real.log_le_log (by exact_mod_cast hq) (by exact_mod_cast hqN)
        have hL0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
        have hc0 : (0 : ℝ) ≤ q.primeFactors.card := Nat.cast_nonneg _
        have hc2 : (q.primeFactors.card : ℝ) ≤ 2 * Real.log N := by
          rw [le_div_iff₀ (by linarith)] at hc
          nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hc2 hL0]

private lemma card_shortWin_wk (N : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ((shortWin N A).card : ℝ) ≤ A + 1 := by
  have hsub : shortWin N A ⊆ Finset.Icc (N - ⌊A⌋₊) N := by
    intro n hn
    simp only [shortWin, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    refine ⟨?_, hn.1.2⟩
    have h1 := Nat.lt_floor_add_one A
    have h2 : (N : ℝ) < n + (⌊A⌋₊ + 1) := by linarith [hn.2]
    have h3 : N < n + (⌊A⌋₊ + 1) := by exact_mod_cast h2
    omega
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hc2 : (shortWin N A).card ≤ ⌊A⌋₊ + 1 := by omega
  have : ((shortWin N A).card : ℝ) ≤ ⌊A⌋₊ + 1 := by exact_mod_cast hc2
  linarith [Nat.floor_le hA]

private lemma norm_Schi_le_wk {q : ℕ} (χ : DirichletCharacter ℂ q) (lam : ℝ) (N : ℕ) (A : ℝ)
    (hA : 0 ≤ A) : ‖Schi χ lam N A‖ ≤ (A + 1) * Real.log N := by
  unfold Schi
  calc ‖∑ n ∈ shortWin N A, (Λ n : ℂ) * χ n * ee (n * lam)‖
      ≤ ∑ n ∈ shortWin N A, ‖(Λ n : ℂ) * χ n * ee (n * lam)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ shortWin N A, Real.log N := by
        apply Finset.sum_le_sum
        intro n hn
        simp only [shortWin, Finset.mem_filter, Finset.mem_Icc] at hn
        rw [norm_mul, norm_mul, norm_ee_wk, mul_one, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        calc Λ n * ‖χ n‖ ≤ Λ n * 1 :=
              mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one _ _)
                ArithmeticFunction.vonMangoldt_nonneg
          _ ≤ Real.log n := by rw [mul_one]; exact ArithmeticFunction.vonMangoldt_le_log
          _ ≤ Real.log N := by
              apply Real.log_le_log (by exact_mod_cast hn.1.1) (by exact_mod_cast hn.1.2)
    _ = (shortWin N A).card * Real.log N := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (A + 1) * Real.log N := by
        apply mul_le_mul_of_nonneg_right (card_shortWin_wk N A hA)
        exact Real.log_natCast_nonneg N

/-- The character sum after expansion, split at `χ₀`, with `|τ(χ)| ≤ √q`. PROVED. -/
private lemma char_part_bound_wk {q : ℕ} [NeZero q] (m : ZMod q) (S : DirichletCharacter ℂ q → ℂ) :
    ‖(1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q,
        χ⁻¹ m * gaussSum χ ZMod.stdAddChar * S χ⁻¹‖ ≤
      (1 / (q.totient : ℝ)) * (‖S 1‖ +
        Real.sqrt q * ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ‖S χ‖) := by
  classical
  have hnorm : ‖(1 / (q.totient : ℂ))‖ = 1 / (q.totient : ℝ) := by
    simp [norm_div, Complex.norm_natCast]
  rw [norm_mul, hnorm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let g : DirichletCharacter ℂ q → ℝ := fun χ => ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ * ‖S χ‖
  calc ‖∑ χ : DirichletCharacter ℂ q, χ⁻¹ m * gaussSum χ ZMod.stdAddChar * S χ⁻¹‖
      ≤ ∑ χ : DirichletCharacter ℂ q, ‖χ⁻¹ m * gaussSum χ ZMod.stdAddChar * S χ⁻¹‖ :=
        norm_sum_le _ _
    _ ≤ ∑ χ : DirichletCharacter ℂ q, g χ⁻¹ := by
        apply Finset.sum_le_sum
        intro χ _
        simp only [g, inv_inv]
        rw [norm_mul, norm_mul]
        have := DirichletCharacter.norm_le_one χ⁻¹ m
        have h0 : 0 ≤ ‖gaussSum χ ZMod.stdAddChar‖ * ‖S χ⁻¹‖ := by positivity
        nlinarith [norm_nonneg (gaussSum χ ZMod.stdAddChar), norm_nonneg (S χ⁻¹)]
    _ = ∑ χ : DirichletCharacter ℂ q, g χ :=
        Fintype.sum_equiv (Equiv.inv _) (fun χ => g χ⁻¹) g (fun _ => rfl)
    _ = g 1 + ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), g χ := by
        rw [Finset.filter_ne', Finset.add_sum_erase _ _ (Finset.mem_univ _)]
    _ ≤ ‖S 1‖ + ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          Real.sqrt q * ‖S χ‖ := by
        apply add_le_add
        · simp only [g, inv_one]
          have := gaussSum_one_norm_le_wk (q := q)
          nlinarith [norm_nonneg (S 1)]
        · apply Finset.sum_le_sum
          intro χ _
          exact mul_le_mul_of_nonneg_right (gaussSum_norm_le_wk χ⁻¹) (norm_nonneg _)
    _ = _ := by rw [Finset.mul_sum]

private theorem wellKnown_proof : WellKnown := by
  classical
  refine ⟨8, 3, ?_⟩
  intro N A α lam a q _ hN hA1 hAN hα hgcd hqN
  set L := Real.log N with hL
  have hN3 : (3 : ℝ) ≤ N := hN
  have hN2 : 2 ≤ N := by exact_mod_cast (by linarith : (2 : ℝ) ≤ N)
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hq1n : 1 ≤ q := NeZero.one_le
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1n
  have hqpos : (0 : ℝ) < q := by linarith
  set m : ZMod q := (a : ZMod q) with hmdef
  have hm : IsUnit m := by
    have h := Int.gcd_eq_gcd_ab a q
    rw [hgcd] at h
    refine isUnit_iff_exists_inv.mpr ⟨((Int.gcdA a q : ℤ) : ZMod q), ?_⟩
    have h2 := congrArg (fun z : ℤ => (z : ZMod q)) h
    simp only [Nat.cast_one, Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, zero_mul, add_zero] at h2
    exact h2.symm
  -- split each term
  set W := shortWin N A
  have hterm : ∀ n : ℕ, (Λ n : ℂ) * ee (n * α) =
      (Λ n : ℂ) * ee (n * lam) * (if IsUnit (n : ZMod q) then
        ZMod.stdAddChar (m * (n : ZMod q)) else 0) +
      (Λ n : ℂ) * ee (n * lam) * (if IsUnit (n : ZMod q) then 0 else
        ZMod.stdAddChar (m * (n : ZMod q))) := by
    intro n
    have he : ee (n * α) = ee ((a : ℝ) * n / q) * ee (n * lam) := by
      rw [← ee_add_wk, hα]; congr 1; ring
    rw [he, ← stdAddChar_int_mul_wk]
    split_ifs <;> ring
  have hsplit : Sexp α N A =
      (1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q,
        χ⁻¹ m * gaussSum χ ZMod.stdAddChar * Schi χ⁻¹ lam N A +
      ∑ n ∈ W, (Λ n : ℂ) * ee (n * lam) * (if IsUnit (n : ZMod q) then 0 else
        ZMod.stdAddChar (m * (n : ZMod q))) := by
    unfold Sexp
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    congr 1
    simp_rw [unit_expansion_wk hm]
    unfold Schi
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro χ _
    ring
  -- bound the non-coprime part
  have hT2 : ‖∑ n ∈ W, (Λ n : ℂ) * ee (n * lam) * (if IsUnit (n : ZMod q) then 0 else
        ZMod.stdAddChar (m * (n : ZMod q)))‖ ≤ 2 * L ^ 2 := by
    calc _ ≤ ∑ n ∈ W, ‖(Λ n : ℂ) * ee (n * lam) * (if IsUnit (n : ZMod q) then 0 else
          ZMod.stdAddChar (m * (n : ZMod q)))‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ W, (if Nat.Coprime n q then 0 else Λ n) := by
          apply Finset.sum_le_sum
          intro n _
          have hu := ZMod.isUnit_iff_coprime n q
          by_cases h : Nat.Coprime n q
          · rw [if_pos h, if_pos (hu.mpr h)]; simp
          · rw [if_neg h, if_neg (fun h' => h (hu.mp h'))]
            rw [norm_mul, norm_mul, norm_ee_wk, mul_one, Complex.norm_real,
              Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            simp [AddChar.norm_apply]
      _ ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n q), Λ n := by
          rw [Finset.sum_filter]
          simp_rw [ite_not]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro n hn
            simp only [W, shortWin, Finset.mem_filter] at hn
            exact hn.1
          · intro n _ _
            split_ifs
            · exact le_refl _
            · exact ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ 2 * L ^ 2 := noncoprime_mass_wk N q hN2 hq1n (by exact_mod_cast hqN)
  have hchar := char_part_bound_wk m (fun χ => Schi χ lam N A)
  have hP := norm_Schi_le_wk (1 : DirichletCharacter ℂ q) lam N A (by linarith)
  set T := ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
    ‖Schi χ lam N A‖ with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hphi : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  set s := Real.sqrt q with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hqpos
  have hss : s * s = q := Real.mul_self_sqrt hqpos.le
  have h1 : s ≤ 2 * q.totient := sqrt_le_two_totient_wk q hq1n
  have h2 : (q : ℝ) ≤ 2 * (Real.log q + 1) * q.totient := le_log_mul_totient_wk q hq1n
  have hlogq : Real.log q ≤ L := Real.log_le_log hqpos hqN
  have h2' : s * s ≤ 4 * L * q.totient := by rw [hss]; nlinarith
  have hrp : (q : ℝ) ^ (-(1 / 2) : ℝ) = 1 / s := by
    rw [Real.rpow_neg hqpos.le, ← Real.sqrt_eq_rpow, one_div]
  have hL2 : L ^ (2 : ℝ) = L ^ 2 := Real.rpow_two L
  have hu1 : 1 / (q.totient : ℝ) ≤ 2 / s := by
    rw [div_le_div_iff₀ hphi hs0]; linarith
  have hu2 : 1 / (q.totient : ℝ) * s ≤ 4 * L / s := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hphi hs0]; linarith
  have hL0 : 0 ≤ L := by linarith
  have ht0 : 0 ≤ 1 / s := by positivity
  rw [hrp, hL2, hsplit]
  calc _ ≤ ‖(1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q,
        χ⁻¹ m * gaussSum χ ZMod.stdAddChar * Schi χ⁻¹ lam N A‖ +
      ‖∑ n ∈ W, (Λ n : ℂ) * ee (n * lam) * (if IsUnit (n : ZMod q) then 0 else
        ZMod.stdAddChar (m * (n : ZMod q)))‖ := norm_add_le _ _
    _ ≤ (1 / (q.totient : ℝ)) * (‖Schi 1 lam N A‖ + s * T) + 2 * L ^ 2 :=
        add_le_add hchar hT2
    _ = 1 / (q.totient : ℝ) * ‖Schi 1 lam N A‖ + (1 / (q.totient : ℝ) * s) * T + 2 * L ^ 2 := by
        ring
    _ ≤ 2 / s * ((A + 1) * L) + 4 * L / s * T + 2 * L ^ 2 := by
        gcongr
    _ = 2 * (1 / s) * ((A + 1) * L) + 4 * L * (1 / s) * T + 2 * L ^ 2 := by ring
    _ ≤ 8 * (L * (1 / s) * T + L ^ 2 + L * A * (1 / s)) := by
        nlinarith [mul_nonneg (mul_nonneg hL0 ht0) hT0,
          mul_nonneg (mul_nonneg hL0 ht0) (by linarith : (0 : ℝ) ≤ A - 1), sq_nonneg L]
end Zhan1122_wellKnown_helpers

/-- LEAF: page 263, the display chain from `S(α; N, A)` to `≪ L q^{-1/2} Σ_{χ≠χ₀} |…| + L² +
L A q^{-1/2}`: drop `(n, q) > 1` at cost `O(L²)`, expand `e(an/q)` in characters, Gauss sums.
Class MEDIUM. -/
theorem wellKnown_leaf : WellKnown := wellKnown_proof

/-- PROVED, page 263, "Hence, if we take `c₂ ≥ 2B + 1`, it is sufficient to show (3.1)": the
small range estimate follows from the well-known display and (3.1), using `L^{c₂} ≤ q`,
`A ≥ L^{c₃}` and `q ≤ τ ≤ N`. QUESTION: with `c₂ = 2B + 1` the term `L A q^{-1/2}` is only
`≪ A L^{1/2-B}`; the proof takes `c₂ ≥ 2B + 2`, harmless since `c₂` is free. -/
theorem smallRange_of_wellKnown_eq31 (hW : WellKnown) (h31 : Eq31) : SmallRange := by
  intro B hB
  obtain ⟨c1m, h31⟩ := h31 B hB
  refine ⟨max c1m 0, fun c1 hc1 => ?_⟩
  obtain ⟨c2m, h31'⟩ := h31 c1 (le_trans (le_max_left _ _) hc1)
  have hc10 : 0 ≤ c1 := le_trans (le_max_right _ _) hc1
  refine ⟨max c2m (2 * B + 2), fun c2 hc2 => ?_⟩
  obtain ⟨c3, hc3, K, N₀, e⟩ := h31' c2 (le_trans (le_max_left _ _) hc2)
  have hc2B : 2 * B + 2 ≤ c2 := le_trans (le_max_right _ _) hc2
  obtain ⟨KW, NW, eW⟩ := hW
  refine ⟨max c3 (B + 2), lt_of_lt_of_le hc3 (le_max_left _ _), max KW 0 * (max K 0 + 2),
    max (max N₀ NW) 3, ?_⟩
  intro N A α lam a q hN hlo hhi hcond hq
  beta_reduce at hlo hhi
  obtain ⟨hα, hgcd, hlam, hq1, hqτ⟩ := hcond
  have : NeZero q := ⟨by omega⟩
  have hN3 : (3 : ℝ) ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : N₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNW : NW ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  set L := Real.log (N : ℝ) with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  have hLpos : 0 < L := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hNp1 : 1 ≤ (N : ℝ) ^ (3 / 5 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hlo' : (N : ℝ) ^ (3 / 5 : ℝ) * L ^ c3 ≤ A :=
    le_trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)) (by positivity)) hlo
  have hAL : L ^ (B + 2) ≤ A :=
    le_trans (le_trans (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right c3 _))
      (le_mul_of_one_le_left (by positivity) hNp1)) hlo
  have hA1 : 1 ≤ A := le_trans (Real.one_le_rpow hL1 (by linarith)) hAL
  have hAN : A ≤ N := by
    refine le_trans hhi ?_
    calc (N : ℝ) ^ (2 / 3 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = N := Real.rpow_one _
  have hqN : (q : ℝ) ≤ N := by
    refine le_trans hqτ ?_
    have h1 : L ^ (-c1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
    have h2 : A ^ 2 / N ≤ N := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    calc A ^ 2 / N * L ^ (-c1) ≤ A ^ 2 / N * 1 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ N := by linarith
  have hW' := eW N A α lam a q hNW hA1 hAN hα hgcd hqN
  have h31v := e N A lam q hN0 ⟨hlo', hhi, hq1, hq, hqτ, hlam⟩
  set Sc := ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
    ‖Schi χ lam N A‖ with hSdef
  have hS0 : 0 ≤ Sc := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hLB : 0 ≤ L ^ (-B) := Real.rpow_nonneg hLpos.le _
  have hX : 0 ≤ A * L ^ (-B) := mul_nonneg (by linarith) hLB
  -- identities
  have eL : L * L ^ (-B - 1) = L ^ (-B) := by
    have := Real.rpow_add hLpos 1 (-B - 1)
    rw [Real.rpow_one] at this; rw [← this]; congr 1; ring
  have eL2 : L ^ (2 : ℝ) = L ^ (B + 2) * L ^ (-B) := by
    rw [← Real.rpow_add hLpos]; congr 1; ring
  have hqh : 0 < (q : ℝ) ^ (1 / 2 : ℝ) := by positivity
  have eq : (q : ℝ) ^ (-(1 / 2) : ℝ) = ((q : ℝ) ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg hq0.le _
  have hqL : L ^ (B + 1) ≤ (q : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : L ^ (2 * B + 2) ≤ q :=
      le_trans (Real.rpow_le_rpow_of_exponent_le hL1 hc2B) hq
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rw [← Real.rpow_mul hLpos.le] at h2
    have : (2 * B + 2) * (1 / 2) = B + 1 := by ring
    rwa [this] at h2
  have hqinv : (q : ℝ) ^ (-(1 / 2) : ℝ) ≤ L ^ (-B - 1) := by
    rw [eq, show -B - 1 = -(B + 1) by ring, Real.rpow_neg hLpos.le]
    exact inv_anti₀ (by positivity) hqL
  have T1 : L * (q : ℝ) ^ (-(1 / 2) : ℝ) * Sc ≤ max K 0 * (A * L ^ (-B)) := by
    have hs : Sc ≤ max K 0 * (q : ℝ) ^ (1 / 2 : ℝ) * A * L ^ (-B - 1) := by
      refine le_trans h31v ?_
      have : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) * A * L ^ (-B - 1) := by positivity
      have := mul_le_mul_of_nonneg_right (le_max_left K 0) this
      simpa [mul_assoc] using this
    have h0 : 0 ≤ L * (q : ℝ) ^ (-(1 / 2) : ℝ) := by positivity
    calc L * (q : ℝ) ^ (-(1 / 2) : ℝ) * Sc
        ≤ L * (q : ℝ) ^ (-(1 / 2) : ℝ) * (max K 0 * (q : ℝ) ^ (1 / 2 : ℝ) * A * L ^ (-B - 1)) :=
          mul_le_mul_of_nonneg_left hs h0
      _ = max K 0 * (A * (L * L ^ (-B - 1))) *
            ((q : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (q : ℝ) ^ (1 / 2 : ℝ) := by rw [eq]; ring
      _ = max K 0 * (A * L ^ (-B)) := by
          rw [eL, mul_assoc _ _ ((q : ℝ) ^ (1 / 2 : ℝ)), inv_mul_cancel₀ hqh.ne', mul_one]
  have T2 : L ^ (2 : ℝ) ≤ A * L ^ (-B) := by
    rw [eL2]; exact mul_le_mul_of_nonneg_right hAL hLB
  have T3 : L * A * (q : ℝ) ^ (-(1 / 2) : ℝ) ≤ A * L ^ (-B) := by
    calc L * A * (q : ℝ) ^ (-(1 / 2) : ℝ) ≤ L * A * L ^ (-B - 1) :=
          mul_le_mul_of_nonneg_left hqinv (by positivity)
      _ = A * (L * L ^ (-B - 1)) := by ring
      _ = A * L ^ (-B) := by rw [eL]
  have hY0 : 0 ≤ L * (q : ℝ) ^ (-(1 / 2) : ℝ) * Sc + L ^ (2 : ℝ) +
      L * A * (q : ℝ) ^ (-(1 / 2) : ℝ) := by positivity
  have hY : L * (q : ℝ) ^ (-(1 / 2) : ℝ) * Sc + L ^ (2 : ℝ) +
      L * A * (q : ℝ) ^ (-(1 / 2) : ℝ) ≤ (max K 0 + 2) * (A * L ^ (-B)) := by
    nlinarith
  calc ‖Sexp α N A‖ ≤ KW * (L * (q : ℝ) ^ (-(1 / 2) : ℝ) * Sc + L ^ (2 : ℝ) +
        L * A * (q : ℝ) ^ (-(1 / 2) : ℝ)) := hW'
    _ ≤ max KW 0 * (L * (q : ℝ) ^ (-(1 / 2) : ℝ) * Sc + L ^ (2 : ℝ) +
        L * A * (q : ℝ) ^ (-(1 / 2) : ℝ)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hY0
    _ ≤ max KW 0 * ((max K 0 + 2) * (A * L ^ (-B))) :=
        mul_le_mul_of_nonneg_left hY (le_max_right _ _)
    _ = max KW 0 * (max K 0 + 2) * A * L ^ (-B) := by ring

/-- PROVED helper for the support argument of Heath-Brown's identity, page 263: if `f` vanishes
on `n ≤ a` and `g` on `n ≤ b`, then `f * g` vanishes on `n ≤ ab`. -/
theorem af_mul_vanish (f g : ArithmeticFunction ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ n : ℕ, (n : ℝ) ≤ a → f n = 0) (hg : ∀ n : ℕ, (n : ℝ) ≤ b → g n = 0) :
    ∀ n : ℕ, (n : ℝ) ≤ a * b → (f * g) n = 0 := by
  intro n hn
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Nat.mem_divisorsAntidiagonal] at hx
  by_cases h : (x.1 : ℝ) ≤ a
  · simp [hf _ h]
  by_cases h' : (x.2 : ℝ) ≤ b
  · simp [hg _ h']
  exfalso
  push Not at h h'
  have e : (n : ℝ) = x.1 * x.2 := by exact_mod_cast hx.1.symm
  have := mul_lt_mul'' h h' ha hb
  linarith

/-- Evaluation at `n` as an additive map, a helper for reading the identity of page 263
coefficientwise. -/
def evalHom (n : ℕ) : ArithmeticFunction ℝ →+ ℝ :=
  { toFun := fun f => f n, map_zero' := rfl, map_add' := fun _ _ => rfl }

/-- PROVED, page 263, Heath-Brown's identity
`-ζ'/ζ = Σ_{j=1}^k C(k,j) (-1)^{j-1} ζ' ζ^{j-1} M^j - (ζ'/ζ)(1 - ζM)^k`, `M = M_X`, read
coefficientwise for `n ≤ X^k`, where the last term has no coefficient:
`Λ(n) = Σ_{j=1}^k (-1)^{j-1} C(k,j) (log * ζ^{j-1} * M_X^j)(n)`. The paper takes `k = 10`,
`X = N^{1/10}`, so `X ≥ 1`; the hypothesis `1 ≤ X` is needed, since for `X = -5`, `k = 2`
the truncation `M_X` is `0` and the identity would force `Λ(n) = 0` for `n ≤ 25`. -/
theorem heathBrown_identity (k : ℕ) (X : ℝ) (hX : 1 ≤ X) (n : ℕ) (hn : 1 ≤ n)
    (hnX : (n : ℝ) ≤ X ^ k) :
    (Λ n : ℝ) = ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) * (k.choose j : ℝ) *
      ((ArithmeticFunction.log * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (j - 1) *
        muTrunc X ^ j) n) := by
  set Z : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ) with hZ
  set M := muTrunc X with hM
  set E : ArithmeticFunction ℝ := 1 - Z * M with hE
  -- E vanishes up to X
  have hE0 : ∀ m : ℕ, (m : ℝ) ≤ X → E m = 0 := by
    intro m hm
    have h1 : (Z * M) m = (Z * (μ : ArithmeticFunction ℝ)) m := by
      rw [hZ, ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.coe_zeta_mul_apply]
      apply Finset.sum_congr rfl
      intro i hi
      have hile : i ≤ m := Nat.divisor_le hi
      have : (i : ℝ) ≤ X := le_trans (by exact_mod_cast hile) hm
      simp [hM, muTrunc, this]
    rw [hE, sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply, h1, hZ,
      ArithmeticFunction.coe_zeta_mul_coe_moebius]; ring
  have hEk : ∀ j : ℕ, 1 ≤ j → ∀ m : ℕ, (m : ℝ) ≤ X ^ j → (E ^ j) m = 0 := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0; simpa using hE0
      · rw [pow_succ]
        exact af_mul_vanish _ _ _ _ (by positivity) (by linarith) (ih hpos) hE0
  rcases Nat.eq_zero_or_pos k with hk0 | hk
  · subst hk0
    have : n = 1 := by
      have : (n : ℝ) ≤ 1 := by simpa using hnX
      have : n ≤ 1 := by exact_mod_cast this
      omega
    subst this; simp
  have hΛ1 : ∀ m : ℕ, (m : ℝ) ≤ 1 → (Λ m : ℝ) = 0 := by
    intro m hm
    have : m ≤ 1 := by exact_mod_cast hm
    interval_cases m <;> simp
  have hvan : ((Λ : ArithmeticFunction ℝ) * E ^ k) n = 0 :=
    af_mul_vanish _ _ 1 (X ^ k) zero_le_one (by positivity) hΛ1 (hEk k hk) n (by simpa using hnX)
  have hIcc : Finset.Icc 1 k = Finset.Ico (0 + 1) (k + 1) := by ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hpow : 1 - E ^ k = ∑ j ∈ Finset.Icc 1 k,
      (((-1 : ℤ) ^ (j - 1) * (k.choose j : ℤ) : ℤ) : ArithmeticFunction ℝ) * (Z * M) ^ j := by
    have hE' : E = -(Z * M) + 1 := by rw [hE]; ring
    rw [hE', add_pow, Finset.sum_range_succ', hIcc, ← Finset.sum_Ico_add', ← Finset.range_eq_Ico]
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero]
    rw [sub_add_cancel_right, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [neg_pow]
    push_cast
    ring
  have hring : (Λ : ArithmeticFunction ℝ) * (1 - E ^ k) = ∑ j ∈ Finset.Icc 1 k,
      (((-1 : ℤ) ^ (j - 1) * (k.choose j : ℤ) : ℤ) : ArithmeticFunction ℝ) *
        (ArithmeticFunction.log * Z ^ (j - 1) * M ^ j) := by
    rw [hpow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by simp at hj; omega⟩
    rw [← ArithmeticFunction.vonMangoldt_mul_zeta, Nat.add_sub_cancel]
    ring
  have hsplit : (Λ n : ℝ) = ((Λ : ArithmeticFunction ℝ) * (1 - E ^ k)) n +
      ((Λ : ArithmeticFunction ℝ) * E ^ k) n := by
    rw [← ArithmeticFunction.add_apply, ← mul_add, sub_add_cancel, mul_one]
  rw [hsplit, hvan, add_zero, hring]
  change evalHom n (∑ j ∈ Finset.Icc 1 k, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
  push_cast
  rfl

/-- Display (3.8), page 265, with the factor `A` restored on the right:
`Σ_{χ≠χ₀} ∫_{-T}^{T} min(A, N / min_u |t + 2πλu|) |F(1/2+it, χ)| dt ≪ (qN)^{1/2} A L^{-B-c₀}`,
for every decomposition satisfying (3.5) and `T` from (3.7). -/
def Eq38 : Prop :=
  ∀ B : ℝ, 0 < B → ∀ c0 : ℝ, 0 < c0 → ∀ ε : ℝ, 0 < ε → ∃ c1m : ℝ, ∀ c1 ≥ c1m, ∃ c2m : ℝ,
    ∀ c2 ≥ c2m, ∃ c3 : ℝ, 0 < c3 ∧ ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ), N₀ ≤ N →
      Hyp2 c1 c2 c3 N A lam q → Cond35 N Nv →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in Set.Icc (-Tcut q N A lam ε) (Tcut q N A lam ε),
          wt38 N A lam t * ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖
        ≤ K * ((q : ℝ) * N) ^ (1 / 2 : ℝ) * A * Real.log N ^ (-B - c0)

section Zhan1122_port_eq31
set_option maxHeartbeats 4000000

private theorem not_usedPos_iff (j : ℕ) (k : Fin 20) :
    ¬ ((k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ j - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + j))
      ↔ ((k).val ≠ 0 ∧ (1 ≤ (k).val → j - 1 < (k).val) ∧ (10 ≤ (k).val → 9 + j < (k).val)) := by
  constructor
  · intro h
    refine ⟨fun h0 => h (Or.inl h0), fun h1 => ?_, fun h10 => ?_⟩
    · by_contra hle
      exact h (Or.inr (Or.inl ⟨h1, not_lt.mp hle⟩))
    · by_contra hle
      exact h (Or.inr (Or.inr ⟨h10, not_lt.mp hle⟩))
  · rintro ⟨h0, h1, h2⟩ (h | ⟨a, b⟩ | ⟨a, b⟩)
    · exact h0 h
    · exact absurd (h1 a) (not_lt.mpr b)
    · exact absurd (h2 a) (not_lt.mpr b)


open Finset Real
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

noncomputable section


private theorem rect_shift_leaf_ls {q : ℕ} (Nv : Fin 20 → ℝ) (χ : DirichletCharacter ℂ q) (N : ℕ)
    (A a b T u M : ℝ) (ha : 0 < a) (hab : a ≤ b) (_hT : 0 < T) (hu : 0 < u)
    (hNA : 0 < (N : ℝ) - A)
    (hM : ∀ σ : ℝ, a ≤ σ → σ ≤ b → ‖(  Fprod (Nv) (χ) (((σ : ℂ) + T * Complex.I)) * (((((u : ℝ)) : ℂ) ^ (((σ : ℂ) + T * Complex.I)) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((σ : ℂ) + T * Complex.I))) / (((σ : ℂ) + T * Complex.I))))‖ ≤ M ∧
      ‖(  Fprod (Nv) (χ) (((σ : ℂ) - T * Complex.I)) * (((((u : ℝ)) : ℂ) ^ (((σ : ℂ) - T * Complex.I)) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((σ : ℂ) - T * Complex.I))) / (((σ : ℂ) - T * Complex.I))))‖ ≤ M) :
    ‖(  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) ((((b : ℝ)) : ℂ) + t * Complex.I) *
    (((((u : ℝ)) : ℂ) ^ ((((b : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ ((((b : ℝ)) : ℂ) + t * Complex.I))
      / ((((b : ℝ)) : ℂ) + t * Complex.I))) - (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) ((((a : ℝ)) : ℂ) + t * Complex.I) *
    (((((u : ℝ)) : ℂ) ^ ((((a : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ ((((a : ℝ)) : ℂ) + t * Complex.I))
      / ((((a : ℝ)) : ℂ) + t * Complex.I)))‖ ≤ (b - a) * M / π := by
  set G := (fun (s : ℂ) =>   Fprod (Nv) (χ) s * ((((u) : ℂ) ^ s - ((((N) : ℝ) - (A) : ℝ) : ℂ) ^ s) / s)) with hG
  have hdiff : DifferentiableOn ℂ G (Set.uIcc a b ×ℂ Set.uIcc (-T) T) := by
    intro s hs
    have hre : a ≤ s.re := by
      have := (Complex.mem_reProdIm.mp hs).1
      rw [Set.uIcc_of_le hab] at this
      exact this.1
    have hs0 : s ≠ 0 := by
      intro h; rw [h] at hre; simp at hre; linarith
    apply DifferentiableAt.differentiableWithinAt
    unfold G  Fprod fj
    apply DifferentiableAt.mul
    · apply DifferentiableAt.fun_finsetProd
      intro j _
      apply DifferentiableAt.fun_sum
      intro n hn
      have hn1 : (n : ℂ) ≠ 0 := by
        have : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
        exact_mod_cast (by omega : n ≠ 0)
      exact (differentiableAt_id.neg.const_cpow (Or.inl hn1)).const_mul _
    · apply DifferentiableAt.div _ differentiableAt_id hs0
      apply DifferentiableAt.sub
      · exact differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast hu.ne'))
      · exact differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast hNA.ne'))
  have hC := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
    ((a : ℂ) - T * Complex.I) ((b : ℂ) + T * Complex.I) (by simpa using hdiff)
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_re, Complex.sub_im, Complex.mul_im,
    Complex.add_im] at hC
  simp only [mul_zero, sub_zero, mul_one, zero_mul, add_zero, zero_sub, zero_add] at hC
  set Hlo := ∫ x : ℝ in a..b, G (x + (-T : ℝ) * Complex.I) with hHlo
  set Hhi := ∫ x : ℝ in a..b, G (x + T * Complex.I) with hHhi
  have hV : ∀ σ : ℝ, (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) ((((σ : ℝ)) : ℂ) + t * Complex.I) *
    (((((u : ℝ)) : ℂ) ^ ((((σ : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ ((((σ : ℝ)) : ℂ) + t * Complex.I))
      / ((((σ : ℝ)) : ℂ) + t * Complex.I))) =
      (1 / (2 * π) : ℂ) * ∫ t in (-T)..T, G ((σ : ℂ) + t * Complex.I) := fun σ => rfl
  have key : (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) ((((b : ℝ)) : ℂ) + t * Complex.I) *
    (((((u : ℝ)) : ℂ) ^ ((((b : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ ((((b : ℝ)) : ℂ) + t * Complex.I))
      / ((((b : ℝ)) : ℂ) + t * Complex.I))) - (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) ((((a : ℝ)) : ℂ) + t * Complex.I) *
    (((((u : ℝ)) : ℂ) ^ ((((a : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ ((((a : ℝ)) : ℂ) + t * Complex.I))
      / ((((a : ℝ)) : ℂ) + t * Complex.I))) =
      (1 / (2 * π) : ℂ) * (Complex.I * (Hlo - Hhi)) := by
    rw [hV, hV, ← mul_sub]
    congr 1
    have hC' : Hlo - Hhi + Complex.I * ((∫ y : ℝ in (-T)..T, G (b + y * Complex.I)) -
        ∫ y : ℝ in (-T)..T, G (a + y * Complex.I)) = 0 := by
      rw [smul_eq_mul, smul_eq_mul] at hC; linear_combination hC
    have : (∫ y : ℝ in (-T)..T, G (b + y * Complex.I)) -
        ∫ y : ℝ in (-T)..T, G (a + y * Complex.I) =
        Complex.I * (Hlo - Hhi) := by
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (-Complex.I) * hC' + ((∫ y : ℝ in (-T)..T, G (b + y * Complex.I)) -
        ∫ y : ℝ in (-T)..T, G (a + y * Complex.I)) * hI
    exact this
  have hlo : ‖Hlo‖ ≤ M * |b - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le hab] at hx
    have e : (x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I = (x : ℂ) - T * Complex.I := by
      push_cast; ring
    rw [e]; exact (hM x hx.1.le hx.2).2
  have hhi : ‖Hhi‖ ≤ M * |b - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le hab] at hx
    exact (hM x hx.1.le hx.2).1
  rw [key, norm_mul, norm_mul, Complex.norm_I, one_mul]
  have hpi : ‖(1 / (2 * π) : ℂ)‖ = 1 / (2 * π) := by
    rw [show (1 / (2 * π) : ℂ) = ((1 / (2 * π) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hpi]
  rw [abs_of_nonneg (by linarith : 0 ≤ b - a)] at hlo hhi
  have := norm_sub_le Hlo Hhi
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) Real.pi_pos]
  nlinarith [Real.pi_pos]


private theorem factor_bound_leaf_ls : ∀ (N : ℕ) (Nv : Fin 20 → ℝ) (σ : ℝ) (j : Fin 20),
    2 ≤ N → Cond35 N Nv → 1 / 2 ≤ σ → σ ≤ 2 →
    ∑ n ∈ dyad (Nv j), ‖aj (j.val + 1) n‖ * (n : ℝ) ^ (-σ)
      ≤ 3 * (1 + Real.log (2 ^ 22 * N)) * Nv j ^ (1 - σ) := by
  intro N Nv σ j hN hC hσ1 hσ2
  obtain ⟨h1, h2, h3, -⟩ := hC
  set x := Nv j with hx
  have hNpos : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hxpos : 0 < x := by linarith [h1 j]
  -- `x ≤ 2^19 N`
  have hxN : x ≤ 2 ^ 19 * N := by
    have hsplit := Finset.mul_prod_erase Finset.univ Nv (Finset.mem_univ j)
    have hrest : (1 / 2 : ℝ) ^ 19 ≤ ∏ i ∈ Finset.univ.erase j, Nv i := by
      have := Finset.prod_le_prod₀ (s := Finset.univ.erase j) (f := fun _ => (1 / 2 : ℝ))
        (g := Nv) (fun _ _ => by norm_num) (fun i _ => h1 i)
      simpa [Finset.prod_const, Finset.card_erase_of_mem] using this
    have : x * (1 / 2 : ℝ) ^ 19 ≤ N := by
      calc x * (1 / 2 : ℝ) ^ 19 ≤ x * ∏ i ∈ Finset.univ.erase j, Nv i :=
            mul_le_mul_of_nonneg_left hrest hxpos.le
        _ = ∏ i, Nv i := hsplit
        _ ≤ N := h3
    have e : x = x * (1 / 2 : ℝ) ^ 19 * 2 ^ 19 := by ring
    rw [e]; nlinarith
  set Lg := 1 + Real.log (2 ^ 22 * N) with hLg
  have hlog0 : 0 ≤ Real.log (2 ^ 22 * N) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by norm_num)
      (by have : (2 : ℝ) ≤ N := by exact_mod_cast hN
          linarith))
  have hterm : ∀ n ∈ dyad x, ‖aj (j.val + 1) n‖ * (n : ℝ) ^ (-σ) ≤ Lg * x ^ (-σ) := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hxn : x < n := hn'.2
    have hn2 : (n : ℝ) ≤ 2 * x := by
      have := (Finset.mem_Icc.mp hn'.1).2
      have h2x : (⌊2 * x⌋₊ : ℝ) ≤ 2 * x := Nat.floor_le (by linarith)
      have : (n : ℝ) ≤ ⌊2 * x⌋₊ := by exact_mod_cast this
      linarith
    have hn1 : (1 : ℝ) ≤ n := by
      have := (Finset.mem_Icc.mp hn'.1).1
      exact_mod_cast this
    have ha : ‖aj (j.val + 1) n‖ ≤ Lg := by
      unfold aj
      split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hn1)]
        have : Real.log n ≤ Real.log (2 ^ 22 * N) :=
          Real.log_le_log (by linarith) (by nlinarith)
        linarith
      · simp; linarith
      · have : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        linarith
    have hp : (n : ℝ) ^ (-σ) ≤ x ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos hxpos hxn.le (by linarith)
    exact mul_le_mul ha hp (by positivity) (by linarith)
  have hcard : ((dyad x).card : ℝ) ≤ 3 * x := by
    have hsub : dyad x ⊆ Finset.Icc (⌊x⌋₊ + 1) ⌊2 * x⌋₊ := by
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      refine Finset.mem_Icc.mpr ⟨?_, (Finset.mem_Icc.mp hn'.1).2⟩
      have : ⌊x⌋₊ < n := (Nat.floor_lt hxpos.le).mpr hn'.2
      omega
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hc
    have hf1 : (⌊2 * x⌋₊ : ℝ) ≤ 2 * x := Nat.floor_le (by linarith)
    have hf2 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have : ((dyad x).card : ℝ) ≤ (⌊2 * x⌋₊ : ℝ) - ⌊x⌋₊ := by
      have hfl : ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.floor_le_floor (by linarith)
      have : (dyad x).card + ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := by omega
      have : ((dyad x).card : ℝ) + ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := by exact_mod_cast this
      linarith
    linarith [h1 j]
  calc ∑ n ∈ dyad x, ‖aj (j.val + 1) n‖ * (n : ℝ) ^ (-σ)
      ≤ ∑ n ∈ dyad x, Lg * x ^ (-σ) := Finset.sum_le_sum hterm
    _ = (dyad x).card * (Lg * x ^ (-σ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * x) * (Lg * x ^ (-σ)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 3 * Lg * (x * x ^ (-σ)) := by ring
    _ = 3 * Lg * x ^ (1 - σ) := by
        congr 1
        rw [show (1 - σ) = 1 + -σ by ring, Real.rpow_add hxpos, Real.rpow_one]


private theorem logpow_leaf_ls : ∀ ε : ℝ, 0 < ε → ∃ K N₀ : ℝ, 0 < K ∧ ∀ N : ℕ, N₀ ≤ N →
    (3 * (1 + Real.log (2 ^ 22 * N))) ^ 20 ≤ K * (N : ℝ) ^ ε := by
  intro ε hε
  set δ := ε / 20 with hδ
  have hδpos : 0 < δ := by positivity
  set C := 1 + (2 ^ 22 : ℝ) ^ δ / δ with hC
  refine ⟨(3 * C) ^ 20, 1, by positivity, ?_⟩
  intro N hN
  have hN1 : (1 : ℝ) ≤ N := hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hNd : 1 ≤ (N : ℝ) ^ δ := Real.one_le_rpow hN1 hδpos.le
  have hlog0 : 0 ≤ Real.log (2 ^ 22 * N) := Real.log_nonneg (by nlinarith)
  have hl := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ 2 ^ 22 * N) hδpos
  rw [Real.mul_rpow (by positivity) hNpos.le] at hl
  have hB : 3 * (1 + Real.log (2 ^ 22 * N)) ≤ 3 * C * (N : ℝ) ^ δ := by
    have : (2 ^ 22 : ℝ) ^ δ * (N : ℝ) ^ δ / δ = (2 ^ 22 : ℝ) ^ δ / δ * (N : ℝ) ^ δ := by ring
    rw [this] at hl
    have hq : 0 ≤ (2 ^ 22 : ℝ) ^ δ / δ := by positivity
    rw [hC]; nlinarith
  calc (3 * (1 + Real.log (2 ^ 22 * N))) ^ 20 ≤ (3 * C * (N : ℝ) ^ δ) ^ 20 :=
        pow_le_pow_left₀ (by positivity) hB 20
    _ = (3 * C) ^ 20 * ((N : ℝ) ^ δ) ^ (20 : ℕ) := by ring
    _ = (3 * C) ^ 20 * (N : ℝ) ^ ε := by
        rw [← Real.rpow_mul_natCast hNpos.le]
        congr 2; rw [hδ]; push_cast; ring


private theorem prodpow_le_ls (N : ℕ) (Nv : Fin 20 → ℝ) (σ : ℝ) (hN : 2 ≤ N) (hC : Cond35 N Nv)
    (hσ : σ ≤ 2) :
    (∏ j, Nv j) ^ (1 - σ) ≤ 2 ^ 21 * (N : ℝ) ^ (1 - σ) := by
  obtain ⟨h1, h2, h3, -⟩ := hC
  have hNpos : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hlo : 0 < (N : ℝ) / 2 ^ 21 := by positivity
  have hP : 0 < ∏ j, Nv j := lt_of_lt_of_le hlo h2
  have hNp : 0 ≤ (N : ℝ) ^ (1 - σ) := by positivity
  rcases le_or_gt σ 1 with h | h
  · have := Real.rpow_le_rpow hP.le h3 (by linarith : 0 ≤ 1 - σ)
    nlinarith
  · calc (∏ j, Nv j) ^ (1 - σ) ≤ ((N : ℝ) / 2 ^ 21) ^ (1 - σ) :=
          Real.rpow_le_rpow_of_nonpos hlo h2 (by linarith)
      _ = (N : ℝ) ^ (1 - σ) * ((2 : ℝ) ^ 21) ^ (σ - 1) := by
          rw [Real.div_rpow hNpos.le (by positivity), div_eq_mul_inv,
            ← Real.rpow_neg (by positivity)]
          ring_nf
      _ ≤ (N : ℝ) ^ (1 - σ) * ((2 : ℝ) ^ 21) ^ (1 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ hNp
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 ^ 21 * (N : ℝ) ^ (1 - σ) := by rw [Real.rpow_one]; ring


private theorem absprod_bound_leaf_ls : ∀ ε : ℝ, 0 < ε → ∃ K N₀ : ℝ, 0 < K ∧
    ∀ (N : ℕ) (Nv : Fin 20 → ℝ) (σ : ℝ),
      N₀ ≤ N → Cond35 N Nv → 1 / 2 ≤ σ → σ ≤ 1 + 1 / Real.log N →
      ∏ j : Fin 20, ∑ n ∈ dyad (Nv j), ‖aj (j.val + 1) n‖ * (n : ℝ) ^ (-σ)
        ≤ K * (N : ℝ) ^ (1 - σ + ε) := by
  intro ε hε
  obtain ⟨K1, N1, hK1, hL⟩ := logpow_leaf_ls ε hε
  refine ⟨2 ^ 21 * K1, max N1 8, by positivity, ?_⟩
  intro N Nv σ hN0 hC hσ1 hσ2
  have hN8 : (8 : ℝ) ≤ N := le_trans (le_max_right _ _) hN0
  have hN2 : 2 ≤ N := by exact_mod_cast (by linarith : (2 : ℝ) ≤ N)
  have hNpos : (0 : ℝ) < N := by linarith
  have hlog : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hNpos]
    linarith [Real.exp_one_lt_d9]
  have hσ2' : σ ≤ 2 := by
    have : 1 / Real.log N ≤ 1 := by rw [div_le_one (by linarith)]; exact hlog
    linarith
  set B := 3 * (1 + Real.log (2 ^ 22 * N)) with hB
  have hBpos : 0 ≤ B := by
    have : 0 ≤ Real.log (2 ^ 22 * N) := Real.log_nonneg (by nlinarith)
    positivity
  have hNvpos : ∀ j, 0 < Nv j := fun j => by linarith [hC.1 j]
  calc ∏ j : Fin 20, ∑ n ∈ dyad (Nv j), ‖aj (j.val + 1) n‖ * (n : ℝ) ^ (-σ)
      ≤ ∏ j : Fin 20, (B * Nv j ^ (1 - σ)) :=
        Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun n hn => by positivity)
          (fun j _ => factor_bound_leaf_ls N Nv σ j hN2 hC hσ1 hσ2')
    _ = B ^ 20 * (∏ j, Nv j) ^ (1 - σ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Real.finsetProd_rpow _ _ (fun j _ => (hNvpos j).le)]
    _ ≤ (K1 * (N : ℝ) ^ ε) * (2 ^ 21 * (N : ℝ) ^ (1 - σ)) := by
        apply mul_le_mul (hL N (le_trans (le_max_left _ _) hN0))
          (prodpow_le_ls N Nv σ hN2 hC hσ2')
          (Real.rpow_nonneg (Finset.prod_nonneg fun j _ => (hNvpos j).le) _) (by positivity)
    _ = 2 ^ 21 * K1 * ((N : ℝ) ^ (1 - σ) * (N : ℝ) ^ ε) := by ring
    _ = 2 ^ 21 * K1 * (N : ℝ) ^ (1 - σ + ε) := by rw [← Real.rpow_add hNpos]


private theorem fprod_le_absprod_ls {q : ℕ} (Nv : Fin 20 → ℝ) (χ : DirichletCharacter ℂ q) (σ t : ℝ) :
    ‖Fprod Nv χ ((σ : ℂ) + t * Complex.I)‖ ≤
      ∏ j : Fin 20, ∑ n ∈ dyad (Nv j), ‖aj (j.val + 1) n‖ * (n : ℝ) ^ (-σ) := by
  unfold Fprod fj
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) (fun j _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  have hn1 : (0 : ℝ) < n := by
    have : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    exact_mod_cast this
  rw [norm_mul, norm_mul]
  have hc : (n : ℂ) = ((n : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, Complex.norm_cpow_eq_rpow_re_of_pos hn1]
  simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
  have hχ : ‖χ n‖ ≤ 1 := DirichletCharacter.norm_le_one χ n
  have h0 : 0 ≤ ‖aj (j.val + 1) n‖ * (n : ℝ) ^ (-σ) := by positivity
  nlinarith [norm_nonneg (aj (j.val + 1) n), Real.rpow_nonneg hn1.le (-σ)]


private theorem fprod_bound_leaf_ls : ∀ ε : ℝ, 0 < ε → ∃ K N₀ : ℝ, 0 < K ∧
    ∀ (N : ℕ) (q : ℕ) (χ : DirichletCharacter ℂ q) (Nv : Fin 20 → ℝ) (σ t : ℝ),
      N₀ ≤ N → Cond35 N Nv → 1 / 2 ≤ σ → σ ≤ 1 + 1 / Real.log N →
      ‖Fprod Nv χ ((σ : ℂ) + t * Complex.I)‖ ≤ K * (N : ℝ) ^ (1 - σ + ε) := by
  intro ε hε
  obtain ⟨K, N₀, hK, h⟩ := absprod_bound_leaf_ls ε hε
  exact ⟨K, N₀, hK, fun N q χ Nv σ t h1 h2 h3 h4 =>
    (fprod_le_absprod_ls Nv χ σ t).trans (h N Nv σ h1 h2 h3 h4)⟩


private theorem gint_bound_ls {q : ℕ} (Nv : Fin 20 → ℝ) (χ : DirichletCharacter ℂ q) (N : ℕ)
    (A u σ T K ε : ℝ) (s : ℂ) (hs : s.re = σ) (hT : 0 < T) (hsT : T ≤ |s.im|)
    (hσ : 0 ≤ σ) (hA : 0 ≤ A) (hNA : 0 < (N : ℝ) - A) (hu0 : (N : ℝ) - A ≤ u) (huN : u ≤ N)
    (hF : ‖Fprod Nv χ s‖ ≤ K * (N : ℝ) ^ (1 - σ + ε)) :
    ‖(  Fprod (Nv) (χ) (s) * (((((u : ℝ)) : ℂ) ^ (s) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (s)) / (s)))‖ ≤ 2 * K * (N : ℝ) ^ (1 + ε) / T := by
  have hN : (0 : ℝ) < N := by linarith
  have hu : 0 < u := by linarith
  have hK : 0 ≤ K * (N : ℝ) ^ (1 - σ + ε) := le_trans (norm_nonneg _) hF
  have hs0 : 0 < ‖s‖ := lt_of_lt_of_le hT (hsT.trans (Complex.abs_im_le_norm s))
  have hdiff : ‖(u : ℂ) ^ s - (((N : ℝ) - A : ℝ) : ℂ) ^ s‖ ≤ 2 * (N : ℝ) ^ σ := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_cpow_eq_rpow_re_of_pos hNA, hs]
    have h1 : u ^ σ ≤ (N : ℝ) ^ σ := Real.rpow_le_rpow hu.le huN hσ
    have h2 : ((N : ℝ) - A) ^ σ ≤ (N : ℝ) ^ σ := Real.rpow_le_rpow hNA.le (by linarith) hσ
    linarith
  rw [norm_mul, norm_div]
  have hpow : (N : ℝ) ^ (1 - σ + ε) * (N : ℝ) ^ σ = (N : ℝ) ^ (1 + ε) := by
    rw [← Real.rpow_add hN]; ring_nf
  calc ‖Fprod Nv χ s‖ * (‖(u : ℂ) ^ s - (((N : ℝ) - A : ℝ) : ℂ) ^ s‖ / ‖s‖)
      ≤ (K * (N : ℝ) ^ (1 - σ + ε)) * (2 * (N : ℝ) ^ σ / T) := by
        apply mul_le_mul hF _ (by positivity) hK
        calc ‖(u : ℂ) ^ s - (((N : ℝ) - A : ℝ) : ℂ) ^ s‖ / ‖s‖
            ≤ 2 * (N : ℝ) ^ σ / ‖s‖ := div_le_div_of_nonneg_right hdiff hs0.le
          _ ≤ 2 * (N : ℝ) ^ σ / T :=
            div_le_div_of_nonneg_left (by positivity) hT
              (hsT.trans (Complex.abs_im_le_norm s))
    _ = 2 * K * ((N : ℝ) ^ (1 - σ + ε) * (N : ℝ) ^ σ) / T := by ring
    _ = 2 * K * (N : ℝ) ^ (1 + ε) / T := by rw [hpow]


private theorem lineShift_proof_ls : (  ∀ ε : ℝ, 0 < ε → ∃ K N₀ : ℝ, 0 < K ∧ ∀ (N : ℕ) (A T u : ℝ) (q : ℕ)
    (χ : DirichletCharacter ℂ q) (Nv : Fin 20 → ℝ), N₀ ≤ N → 0 ≤ A →
    A ≤ (N : ℝ) ^ (2 / 3 : ℝ) → Cond35 N Nv → 2 ≤ T → T ≤ N → (N : ℝ) - A ≤ u → u ≤ N →
    ‖(  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1 + 1 / Real.log N) : ℝ)) : ℂ) + t * Complex.I) *
    (((((u : ℝ)) : ℂ) ^ (((((1 + 1 / Real.log N) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 + 1 / Real.log N) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 + 1 / Real.log N) : ℝ)) : ℂ) + t * Complex.I))) - (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((u : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I)))‖
      ≤ K * (N : ℝ) ^ (1 + ε) / T) := by
  intro ε hε
  obtain ⟨K1, N1, hK1, hF⟩ := fprod_bound_leaf_ls ε hε
  refine ⟨2 * K1, max N1 8, by positivity, ?_⟩
  intro N A T u q χ Nv hN0 hA0 hA hC hT2 hTN hu0 huN
  have hN8 : (8 : ℝ) ≤ N := le_trans (le_max_right _ _) hN0
  have hN1 : N1 ≤ N := le_trans (le_max_left _ _) hN0
  have hNpos : (0 : ℝ) < N := by linarith
  have hlt : (N : ℝ) ^ (2 / 3 : ℝ) < N := Real.rpow_lt_self_of_one_lt (by linarith) (by norm_num)
  have hNA : 0 < (N : ℝ) - A := by linarith
  have hT : 0 < T := by linarith
  have hlog : 2 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hNpos]
    have : Real.exp 2 < 8 := by
      have := Real.exp_one_lt_d9
      calc Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        _ < 2.7182818286 * 2.7182818286 := by
          apply mul_lt_mul'' this this (Real.exp_pos 1).le (Real.exp_pos 1).le
        _ < 8 := by norm_num
    linarith
  have hlogpos : 0 < Real.log N := by linarith
  have hc1 : 1 / Real.log N ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hlogpos (by norm_num)]; linarith
  have hcpos : 0 < 1 / Real.log N := by positivity
  set c := 1 + 1 / Real.log N with hc
  have hM : ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ c →
      ‖(  Fprod (Nv) (χ) (((σ : ℂ) + T * Complex.I)) * (((((u : ℝ)) : ℂ) ^ (((σ : ℂ) + T * Complex.I)) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((σ : ℂ) + T * Complex.I))) / (((σ : ℂ) + T * Complex.I))))‖ ≤ 2 * K1 * (N : ℝ) ^ (1 + ε) / T ∧
      ‖(  Fprod (Nv) (χ) (((σ : ℂ) - T * Complex.I)) * (((((u : ℝ)) : ℂ) ^ (((σ : ℂ) - T * Complex.I)) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((σ : ℂ) - T * Complex.I))) / (((σ : ℂ) - T * Complex.I))))‖ ≤ 2 * K1 * (N : ℝ) ^ (1 + ε) / T := by
    intro σ h1 h2
    constructor
    · refine gint_bound_ls Nv χ N A u σ T K1 ε _ (by simp) hT (by simp [abs_of_pos hT])
        (by linarith) hA0 hNA hu0 huN (hF N q χ Nv σ T hN1 hC h1 h2)
    · have e : (σ : ℂ) - T * Complex.I = (σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [e]
      refine gint_bound_ls Nv χ N A u σ T K1 ε _ (by simp) hT (by simp [abs_of_pos hT])
        (by linarith) hA0 hNA hu0 huN (hF N q χ Nv σ (-T) hN1 hC h1 h2)
  have hR := rect_shift_leaf_ls Nv χ N A (1 / 2) c T u (2 * K1 * (N : ℝ) ^ (1 + ε) / T)
    (by norm_num) (by linarith) hT (by linarith) hNA hM
  have hMnn : 0 ≤ 2 * K1 * (N : ℝ) ^ (1 + ε) / T := by positivity
  calc _ ≤ (c - 1 / 2) * (2 * K1 * (N : ℝ) ^ (1 + ε) / T) / π := hR
    _ ≤ (c - 1 / 2) * (2 * K1 * (N : ℝ) ^ (1 + ε) / T) := by
        apply div_le_self (mul_nonneg (by linarith) hMnn)
        linarith [Real.pi_gt_three]
    _ ≤ 1 * (2 * K1 * (N : ℝ) ^ (1 + ε) / T) := by
        apply mul_le_mul_of_nonneg_right _ hMnn; linarith
    _ = 2 * K1 * (N : ℝ) ^ (1 + ε) / T := one_mul _

end




open Finset Real
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

noncomputable section


private lemma ee_hasDerivAt_ps (lam : ℝ) (u : ℝ) :
    HasDerivAt (fun v : ℝ => ee (lam * v)) (2 * π * Complex.I * lam * ee (lam * u)) u := by
  have h1 : HasDerivAt (fun v : ℝ => ((lam * v : ℝ) : ℂ)) (lam : ℂ) u := by
    simpa using ((hasDerivAt_id u).const_mul lam).ofReal_comp
  have h2 := h1.const_mul (2 * π * Complex.I)
  have h3 := h2.cexp
  have hval : Complex.exp (2 * π * Complex.I * ((lam * u : ℝ) : ℂ)) *
      (2 * π * Complex.I * ↑lam) = 2 * π * Complex.I * lam * ee (lam * u) := by
    rw [ee]; ring
  rw [hval] at h3
  exact h3

private lemma continuous_ee_ps (lam : ℝ) : Continuous (fun u : ℝ => ee (lam * u)) := by
  unfold ee
  fun_prop

private lemma sum_Icc_zero_ps {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) (A : ℝ) (m : ℕ)
    (hm : (0 : ℝ) ≤ (N : ℝ) - A) :
    (∑ k ∈ Finset.Icc 0 m, (if (N : ℝ) - A < (k : ℝ) then (Λ k : ℂ) * χ k else 0))
      = ∑ k ∈ (Finset.Icc 1 m).filter (fun k : ℕ => (N : ℝ) - A < k), (Λ k : ℂ) * χ k := by
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨-, hk⟩, hP⟩
    have hk1 : 1 ≤ k := by
      have : (0 : ℝ) < (k : ℝ) := lt_of_le_of_lt hm hP
      exact_mod_cast this
    exact ⟨⟨hk1, hk⟩, hP⟩
  · rintro ⟨⟨h1, hk⟩, hP⟩
    exact ⟨⟨by omega, hk⟩, hP⟩

private lemma shortWin_eq_Ioc_ps (N : ℕ) (A : ℝ) :
    Finset.Ioc ⌊(N : ℝ) - A⌋₊ N = shortWin N A := by
  ext n
  simp only [shortWin, Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (⌊(N : ℝ) - A⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt h1
    refine ⟨⟨by omega, h2⟩, lt_of_lt_of_le (Nat.lt_floor_add_one ((N : ℝ) - A)) h1'⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨?_, h2⟩
    exact (Nat.floor_lt' (by omega : n ≠ 0)).mpr h3


private theorem abelSum_leaf_ps : (  ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ A → A ≤ N →
    IntervalIntegrable (fun u => (  ∑ n ∈ (Finset.Icc 1 ⌊((u : ℝ))⌋₊).filter (fun n : ℕ => ((N) : ℝ) - ((A : ℝ)) < n), (Λ n : ℂ) * (χ) n) * (2 * π * Complex.I * lam * ee (lam * u)))
      MeasureTheory.volume ((N : ℝ) - A) N ∧
    Schi χ lam N A = (  ∑ n ∈ (Finset.Icc 1 ⌊((N : ℝ))⌋₊).filter (fun n : ℕ => ((N) : ℝ) - ((A : ℝ)) < n), (Λ n : ℂ) * (χ) n) * ee (lam * N)
      - ∫ u in ((N : ℝ) - A)..N, (  ∑ n ∈ (Finset.Icc 1 ⌊((u : ℝ))⌋₊).filter (fun n : ℕ => ((N) : ℝ) - ((A : ℝ)) < n), (Λ n : ℂ) * (χ) n) * (2 * π * Complex.I * lam * ee (lam * u))) := by
  intro N A lam q χ hA1 hAN
  classical
  have ha : (0 : ℝ) ≤ (N : ℝ) - A := by
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith
  set c : ℕ → ℂ := fun n => if (N : ℝ) - A < n then (Λ n : ℂ) * χ n else 0 with hc
  set f : ℝ → ℂ := fun u => ee (lam * u) with hf
  have hf_diff : ∀ t ∈ Set.Icc ((N : ℝ) - A) (N : ℝ), DifferentiableAt ℝ f t := by
    intro t _
    have : DifferentiableAt ℝ (fun v : ℝ => ee (lam * v)) t :=
      (ee_hasDerivAt_ps lam t).differentiableAt
    simpa only [hf] using this
  have hderiv_eq : deriv f = fun u : ℝ => 2 * π * Complex.I * lam * ee (lam * u) := by
    funext u
    have : deriv (fun v : ℝ => ee (lam * v)) u = 2 * π * Complex.I * lam * ee (lam * u) :=
      (ee_hasDerivAt_ps lam u).deriv
    simpa only [hf] using this
  have hf_int : MeasureTheory.IntegrableOn (deriv f) (Set.Icc ((N : ℝ) - A) (N : ℝ)) := by
    rw [hderiv_eq]
    exact ((continuous_ee_ps lam).const_mul (2 * π * Complex.I * lam)).continuousOn.integrableOn_Icc
  have hab_le : (N : ℝ) - A ≤ (N : ℝ) := by linarith
  have habel := sum_mul_eq_sub_sub_integral_mul c ha hab_le hf_diff hf_int
  -- the sum over `Ioc ⌊N-A⌋₊ N` is `Schi`
  have hLHS : (∑ k ∈ Finset.Ioc ⌊(N : ℝ) - A⌋₊ ⌊(N : ℝ)⌋₊, f k * c k) = Schi χ lam N A := by
    rw [Nat.floor_natCast, shortWin_eq_Ioc_ps N A]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' : (N : ℝ) - A < (n : ℝ) := (Finset.mem_filter.mp hn).2
    have hfn : f n = ee (lam * (n : ℝ)) := by simp only [hf]
    rw [hfn, show lam * (n : ℝ) = (n : ℝ) * lam by ring]
    simp only [hc, if_pos hn']
    ring
  -- the two partial sums
  have hsumN : (∑ k ∈ Finset.Icc 0 ⌊(N : ℝ)⌋₊, c k) = (  ∑ n ∈ (Finset.Icc 1 ⌊((N : ℝ))⌋₊).filter (fun n : ℕ => ((N) : ℝ) - ((A : ℝ)) < n), (Λ n : ℂ) * (χ) n) := by
    simp only [hc, Nat.floor_natCast]
    exact sum_Icc_zero_ps χ N A N ha
  have hsumA : (∑ k ∈ Finset.Icc 0 ⌊(N : ℝ) - A⌋₊, c k) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk2 : (k : ℝ) ≤ (N : ℝ) - A := by
      have h1 : (k : ℝ) ≤ (⌊(N : ℝ) - A⌋₊ : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp hk).2
      have h2 := Nat.floor_le ha
      linarith
    simp only [hc]
    rw [if_neg (by linarith)]
  -- the integral
  have hPsum_eq : ∀ t ∈ Set.Icc ((N : ℝ) - A) (N : ℝ),
      (  ∑ n ∈ (Finset.Icc 1 ⌊((t : ℝ))⌋₊).filter (fun n : ℕ => ((N) : ℝ) - ((A : ℝ)) < n), (Λ n : ℂ) * (χ) n) = ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k := by
    intro t _
    rw [← sum_Icc_zero_ps χ N A ⌊t⌋₊ ha]
  have hInt : (∫ t in Set.Ioc ((N : ℝ) - A) (N : ℝ),
        deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k)
      = ∫ u in ((N : ℝ) - A)..(N : ℝ),
          (  ∑ n ∈ (Finset.Icc 1 ⌊((u : ℝ))⌋₊).filter (fun n : ℕ => ((N) : ℝ) - ((A : ℝ)) < n), (Λ n : ℂ) * (χ) n) * (2 * π * Complex.I * lam * ee (lam * u)) := by
    rw [intervalIntegral.integral_of_le hab_le]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have hd : deriv f t = 2 * π * Complex.I * lam * ee (lam * t) := by
      rw [hderiv_eq]
    rw [hd, hPsum_eq t ⟨ht.1.le, ht.2⟩]
    ring
  constructor
  · -- interval integrability
    have hint : MeasureTheory.IntegrableOn (fun t => deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k)
        (Set.Icc ((N : ℝ) - A) (N : ℝ)) :=
      integrableOn_mul_sum_Icc c ha hf_int
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab_le]
    refine hint.congr_fun (fun t ht => ?_) measurableSet_Icc
    have hd : deriv f t = 2 * π * Complex.I * lam * ee (lam * t) := by rw [hderiv_eq]
    show deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k
      = (  ∑ n ∈ (Finset.Icc 1 ⌊((t : ℝ))⌋₊).filter (fun n : ℕ => ((N) : ℝ) - ((A : ℝ)) < n), (Λ n : ℂ) * (χ) n) * (2 * π * Complex.I * lam * ee (lam * t))
    rw [hd, hPsum_eq t ht]
    ring
  · -- the identity
    rw [← hLHS, habel, hsumN, hsumA, hInt]
    simp only [mul_zero, sub_zero, hf]
    ring



private lemma Fprod_continuous_ps {q : ℕ} (Nv : Fin 20 → ℝ) (χ : DirichletCharacter ℂ q) :
    Continuous (fun t : ℝ => Fprod Nv χ (((1 / 2 : ℝ) : ℂ) + t * Complex.I)) := by
  unfold Fprod fj
  refine continuous_finsetProd _ fun j _ => ?_
  refine continuous_finsetSum _ fun n hn => ?_
  have hn1 : 1 ≤ n := by
    simp only [dyad, Finset.mem_filter, Finset.mem_Icc] at hn
    exact hn.1.1
  have hn0 : (n : ℂ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by omega)
  exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hn0))

private lemma continuous_cpow_affine_ps (x : ℝ) (hx : x ≠ 0) :
    Continuous (fun t : ℝ => (x : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + t * Complex.I)) :=
  Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hx))

private lemma continuous_cpow_affine_sub_ps (x : ℝ) (hx : x ≠ 0) :
    Continuous (fun t : ℝ => (x : ℂ) ^ ((((1 / 2 : ℝ) : ℂ) + t * Complex.I) - 1)) :=
  Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hx))

private lemma cpow_half_ne_zero_ps (t : ℝ) : (((1 / 2 : ℝ) : ℂ) + t * Complex.I) ≠ 0 := by
  intro h
  have hre : ((((1 / 2 : ℝ) : ℂ) + t * Complex.I)).re = 1 / 2 := by simp
  rw [h] at hre
  norm_num at hre


private lemma cpow_quot_hasDerivAt_ps (c t x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ =>
        (((y : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + t * Complex.I)
          - ((c : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + t * Complex.I)))
        / (((1 / 2 : ℝ) : ℂ) + t * Complex.I)))
      ((x : ℂ) ^ ((((1 / 2 : ℝ) : ℂ) + t * Complex.I) - 1)) x := by
  have hsne := cpow_half_ne_zero_ps t
  have h1 := ((hasDerivAt_ofReal_cpow_const hx hsne).sub_const
    ((c : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + t * Complex.I))).div_const
      (((1 / 2 : ℝ) : ℂ) + t * Complex.I)
  convert h1 using 1
  field_simp


private lemma vline_ps_hasDerivAt {q : ℕ} (Nv : Fin 20 → ℝ) (χ : DirichletCharacter ℂ q)
    (N : ℕ) (A T : ℝ) (hN : 2 ≤ N) (hA1 : 1 ≤ A) (hA2 : A ≤ (N : ℝ) ^ (2 / 3 : ℝ))
    {u : ℝ} (hu : ((N : ℝ) - A) / 2 < u) :
    HasDerivAt (fun v : ℝ => (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((v : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))))
      ((1 / (2 * π) : ℂ) * ∫ t in (-T)..T,
        Fprod Nv χ (((1 / 2 : ℝ) : ℂ) + t * Complex.I) *
          ((u : ℂ) ^ ((((1 / 2 : ℝ) : ℂ) + t * Complex.I) - 1))) u := by
  classical
  have hN1 : (1 : ℝ) < (N : ℝ) := by
    exact_mod_cast (show (1 : ℕ) < N by omega)
  have hA_le : A ≤ (N : ℝ) := by
    refine le_trans hA2 ?_
    calc (N : ℝ) ^ (2 / 3 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_of_lt hN1) (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have hlt : A < (N : ℝ) := by
    refine lt_of_le_of_lt hA2 ?_
    have h1 : (N : ℝ) ^ (2 / 3 : ℝ) < (N : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hN1 (by norm_num)
    rwa [Real.rpow_one] at h1
  have hcpos : 0 < (N : ℝ) - A := by linarith
  set c : ℝ := (N : ℝ) - A with hcdef
  set Ft : ℝ → ℂ := fun t => Fprod Nv χ (((1 / 2 : ℝ) : ℂ) + t * Complex.I) with hFt
  set F : ℝ → ℝ → ℂ := fun x t => Ft t *
    (((x : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + t * Complex.I)
        - ((c : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + t * Complex.I)))
      / (((1 / 2 : ℝ) : ℂ) + t * Complex.I)) with hF
  set F' : ℝ → ℝ → ℂ := fun x t =>
    Ft t * ((x : ℂ) ^ ((((1 / 2 : ℝ) : ℂ) + t * Complex.I) - 1)) with hF'
  have hFt_cont : Continuous Ft := Fprod_continuous_ps Nv χ
  have hxpos_of : ∀ x ∈ Set.Ioi (c / 2), (0 : ℝ) < x := fun x hx => lt_trans (by linarith) hx
  have hcont_int : ∀ x ∈ Set.Ioi (c / 2), Continuous (fun t : ℝ => F x t) := by
    intro x hx
    have hx0 : x ≠ 0 := (hxpos_of x hx).ne'
    have hc0 : c ≠ 0 := hcpos.ne'
    rw [hF]
    exact hFt_cont.mul (((continuous_cpow_affine_ps x hx0).sub
      (continuous_cpow_affine_ps c hc0)).div (by fun_prop) (fun t => cpow_half_ne_zero_ps t))
  have hcont_int' : ∀ x ∈ Set.Ioi (c / 2), Continuous (fun t : ℝ => F' x t) := by
    intro x hx
    have hx0 : x ≠ 0 := (hxpos_of x hx).ne'
    rw [hF']
    exact hFt_cont.mul (continuous_cpow_affine_sub_ps x hx0)
  have hupos : (c / 2 : ℝ) < u := by rw [hcdef]; exact hu
  have hupos_mem : u ∈ Set.Ioi (c / 2) := hupos
  have hs_mem : Set.Ioi (c / 2) ∈ nhds u := isOpen_Ioi.mem_nhds hupos
  have hF_meas : ∀ᶠ x in nhds u,
      MeasureTheory.AEStronglyMeasurable (F x) (MeasureTheory.volume.restrict (Set.uIoc (-T) T)) := by
    filter_upwards [hs_mem] with x hx
    exact (hcont_int x hx).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F u) MeasureTheory.volume (-T) T :=
    (hcont_int u hupos_mem).intervalIntegrable (-T) T
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' u)
      (MeasureTheory.volume.restrict (Set.uIoc (-T) T)) :=
    (hcont_int' u hupos_mem).aestronglyMeasurable
  have hbound : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), t ∈ Set.uIoc (-T) T →
      ∀ x ∈ Set.Ioi (c / 2), ‖F' x t‖ ≤ ‖Ft t‖ * (c / 2) ^ (-(1 / 2) : ℝ) := by
    refine Filter.Eventually.of_forall fun t _ x hx => ?_
    have hxpos : (0 : ℝ) < x := hxpos_of x hx
    have hnorm : ‖(x : ℂ) ^ ((((1 / 2 : ℝ) : ℂ) + t * Complex.I) - 1)‖
        = x ^ (-(1 / 2) : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
      norm_num
    rw [hF', norm_mul, hnorm]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by linarith) (le_of_lt hx) (by norm_num))
      (norm_nonneg _)
  have hbound_int : IntervalIntegrable (fun t : ℝ => ‖Ft t‖ * (c / 2) ^ (-(1 / 2) : ℝ))
      MeasureTheory.volume (-T) T :=
    (hFt_cont.norm.mul_const _).intervalIntegrable (-T) T
  have hdiff : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), t ∈ Set.uIoc (-T) T →
      ∀ x ∈ Set.Ioi (c / 2), HasDerivAt (fun x => F x t) (F' x t) x := by
    refine Filter.Eventually.of_forall fun t _ x hx => ?_
    have hxpos : (0 : ℝ) < x := hxpos_of x hx
    rw [hF, hF']
    exact (cpow_quot_hasDerivAt_ps c t x hxpos.ne').const_mul (Ft t)
  obtain ⟨-, hderiv⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (x₀ := u) (s := Set.Ioi (c / 2)) (a := -T) (b := T)
    (bound := fun t => ‖Ft t‖ * (c / 2) ^ (-(1 / 2) : ℝ))
    hs_mem hF_meas hF_int hF'_meas hbound hbound_int hdiff
  have hshape : (fun v : ℝ => (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((v : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))))
      = fun v : ℝ => (1 / (2 * π) : ℂ) * ∫ t in (-T)..T, F v t := by
    funext v
    simp only [hF, hFt, hcdef]
  rw [hshape]
  have hfin := hderiv.const_mul (1 / (2 * π) : ℂ)
  have hF'_apply : ∀ t : ℝ, F' u t = Fprod Nv χ (((1 / 2 : ℝ) : ℂ) + t * Complex.I) *
      ((u : ℂ) ^ ((((1 / 2 : ℝ) : ℂ) + t * Complex.I) - 1)) := by
    intro t; simp only [hF', hFt]
  simp only [hF'_apply] at hfin
  exact hfin


private lemma vline_ps_self {q : ℕ} (Nv : Fin 20 → ℝ) (χ : DirichletCharacter ℂ q)
    (N : ℕ) (A T : ℝ) :
    (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((((N : ℝ) - A) : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))) = 0 := by
  simp only [sub_self, zero_div, mul_zero, intervalIntegral.integral_zero, mul_zero]


private lemma u'_continuousOn {q : ℕ} (Nv : Fin 20 → ℝ) (χ : DirichletCharacter ℂ q)
    (N : ℕ) (A T : ℝ) (hcpos : 0 < (N : ℝ) - A) :
    ContinuousOn (fun u : ℝ => ∫ t in (-T)..T,
      Fprod Nv χ (((1 / 2 : ℝ) : ℂ) + t * Complex.I) *
        ((u : ℂ) ^ ((((1 / 2 : ℝ) : ℂ) + t * Complex.I) - 1))) (Set.Ioi (((N : ℝ) - A) / 2)) := by
  classical
  set c : ℝ := ((N : ℝ) - A) / 2 with hcdef
  have hcpos' : 0 < c := by rw [hcdef]; linarith
  set Ft : ℝ → ℂ := fun t => Fprod Nv χ (((1 / 2 : ℝ) : ℂ) + t * Complex.I) with hFt
  have hFt_cont : Continuous Ft := Fprod_continuous_ps Nv χ
  have hbound : ∀ x : ↥(Set.Ioi c), ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      t ∈ Set.uIoc (-T) T →
      ‖Ft t * (((x : ℝ) : ℂ) ^ ((((1 / 2 : ℝ) : ℂ) + t * Complex.I) - 1))‖
        ≤ ‖Ft t‖ * c ^ (-(1 / 2) : ℝ) := by
    intro x
    refine Filter.Eventually.of_forall fun t _ => ?_
    have hxpos : (c : ℝ) < (x : ℝ) := x.2
    have hnorm : ‖(((x : ℝ)) : ℂ) ^ ((((1 / 2 : ℝ) : ℂ) + t * Complex.I) - 1)‖
        = (x : ℝ) ^ (-(1 / 2) : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans hcpos' hxpos)]
      norm_num
    rw [norm_mul, hnorm]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hcpos' (le_of_lt hxpos) (by norm_num)) (norm_nonneg _)
  have hmain : Continuous (fun x : ↥(Set.Ioi c) => ∫ t in (-T)..T,
      Ft t * (((x : ℝ) : ℂ) ^ ((((1 / 2 : ℝ) : ℂ) + t * Complex.I) - 1))) := by
    refine intervalIntegral.continuous_of_dominated_interval
      (a := -T) (b := T)
      (F := fun (x : ↥(Set.Ioi c)) (t : ℝ) =>
        Ft t * (((x : ℝ) : ℂ) ^ ((((1 / 2 : ℝ) : ℂ) + t * Complex.I) - 1)))
      (bound := fun t : ℝ => ‖Ft t‖ * c ^ (-(1 / 2) : ℝ)) ?_ hbound ?_ ?_
    · intro x
      have hx0 : (x : ℝ) ≠ 0 := (ne_of_gt (lt_trans hcpos' x.2))
      exact (hFt_cont.mul (continuous_cpow_affine_sub_ps (x : ℝ) hx0)).aestronglyMeasurable
    · exact ((hFt_cont.norm.mul_const _).continuousOn.mono (Set.subset_univ _)).intervalIntegrable
    · refine Filter.Eventually.of_forall fun t _ => ?_
      exact continuous_const.mul (Continuous.cpow (by fun_prop) continuous_const
        (fun x => Complex.ofReal_mem_slitPlane.2 (lt_trans hcpos' x.2)))
  exact continuousOn_iff_continuous_domRestrict.mpr hmain


private theorem byParts_leaf_ps : (  ∃ N₀ : ℝ, ∀ (N : ℕ) (A lam T : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q)
    (Nv : Fin 20 → ℝ), N₀ ≤ N → 1 ≤ A → A ≤ (N : ℝ) ^ (2 / 3 : ℝ) → 1 ≤ T →
    IntervalIntegrable (fun u => (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((u : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))) *
        (2 * π * Complex.I * lam * ee (lam * u))) MeasureTheory.volume ((N : ℝ) - A) N ∧
    (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((N : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))) * ee (lam * N)
      - ∫ u in ((N : ℝ) - A)..N, (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((u : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))) *
          (2 * π * Complex.I * lam * ee (lam * u))
      = ∫ u in ((N : ℝ) - A)..N,
          deriv (fun v => (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((v : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I)))) u * ee (lam * u)) := by
  refine ⟨2, ?_⟩
  intro N A lam T q χ Nv hN hA1 hA2 hT
  classical
  have hNat : (2 : ℕ) ≤ N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) < (N : ℝ) := by linarith
  have hlt : A < (N : ℝ) := by
    refine lt_of_le_of_lt hA2 ?_
    have h1 : (N : ℝ) ^ (2 / 3 : ℝ) < (N : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hN1 (by norm_num)
    rwa [Real.rpow_one] at h1
  have hcpos : (0 : ℝ) < (N : ℝ) - A := by linarith
  set c : ℝ := (N : ℝ) - A with hcdef
  set W : ℝ → ℂ := fun u => (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((u : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))) with hW
  set u' : ℝ → ℂ := fun u => (1 / (2 * π) : ℂ) * ∫ t in (-T)..T,
    Fprod Nv χ (((1 / 2 : ℝ) : ℂ) + t * Complex.I) *
      ((u : ℂ) ^ ((((1 / 2 : ℝ) : ℂ) + t * Complex.I) - 1)) with hu'
  set v' : ℝ → ℂ := fun u => 2 * π * Complex.I * lam * ee (lam * u) with hv'
  have hcN : c ≤ (N : ℝ) := by rw [hcdef]; linarith
  have hmono : Set.uIcc c N ⊆ Set.Ioi (c / 2) := by
    intro x hx
    rw [Set.uIcc_of_le hcN] at hx
    exact lt_of_lt_of_le (by linarith) hx.1
  have hW_diff : DifferentiableOn ℝ W (Set.Ioi (c / 2)) := by
    intro u hu
    rw [hW]
    exact (vline_ps_hasDerivAt Nv χ N A T hNat hA1 hA2 (show c / 2 < u from hu)
      ).differentiableAt.differentiableWithinAt
  have hderiv : ∀ u ∈ Set.uIcc c N, HasDerivWithinAt W (u' u) (Set.uIcc c N) u := by
    intro u hu
    rw [Set.uIcc_of_le hcN] at hu ⊢
    rw [hW, hu']
    exact (vline_ps_hasDerivAt Nv χ N A T hNat hA1 hA2 (by linarith [hu.1])).hasDerivWithinAt
  have hvderiv : ∀ u ∈ Set.uIcc c N,
      HasDerivWithinAt (fun v : ℝ => ee (lam * v)) (v' u) (Set.uIcc c N) u := by
    intro u _
    rw [hv']
    exact (ee_hasDerivAt_ps lam u).hasDerivWithinAt
  have hu'int : IntervalIntegrable u' MeasureTheory.volume c N := by
    rw [hu']
    exact ((u'_continuousOn Nv χ N A T hcpos).mono hmono).const_mul (1 / (2 * π) : ℂ)
      |>.intervalIntegrable
  have hv'int : IntervalIntegrable v' MeasureTheory.volume c N := by
    rw [hv']
    exact ((continuous_const.mul (continuous_ee_ps lam)).continuousOn.mono
      (Set.subset_univ _)).intervalIntegrable
  have hW_int : IntervalIntegrable (fun u => W u * v' u) MeasureTheory.volume c N := by
    have hcont : ContinuousOn (fun u => W u * v' u) (Set.uIcc c N) := by
      refine (hW_diff.continuousOn.mono hmono).mul ?_
      rw [hv']
      exact (continuous_const.mul (continuous_ee_ps lam)).continuousOn
    exact hcont.intervalIntegrable
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivWithinAt
    (a := c) (b := (N : ℝ)) (u := W) (v := fun v : ℝ => ee (lam * v))
    (u' := u') (v' := v') hderiv hvderiv hu'int hv'int
  have hsplit := intervalIntegral.integral_add
    (hu'int.mul_continuousOn (continuous_ee_ps lam).continuousOn) hW_int
  have hWc : W c = 0 := by
    rw [hW]
    exact vline_ps_self Nv χ N A T
  rw [hWc, zero_mul, sub_zero] at hibp
  have hcongr : (∫ x in c..N, deriv W x * ee (lam * x))
      = ∫ x in c..N, u' x * ee (lam * x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    have hx' : x ∈ Set.Icc c N := by
      have h1 : x ∈ Set.uIcc c (N : ℝ) := hx
      rw [Set.uIcc_of_le hcN] at h1
      exact h1
    have hd : HasDerivAt W (u' x) x := by
      rw [hW, hu']
      exact vline_ps_hasDerivAt Nv χ N A T hNat hA1 hA2 (by linarith [hx'.1])
    rw [hd.deriv]
  have hWN : W N = (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((N : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))) := by rw [hW]
  have hWv : (∫ u in c..N, W u * v' u)
      = ∫ u in c..N, (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((u : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))) *
          (2 * π * Complex.I * lam * ee (lam * u)) := by
    rw [hW, hv']
  have hdW : (∫ u in c..N, deriv W u * ee (lam * u))
      = ∫ u in c..N, deriv (fun v : ℝ => (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((v : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I)))) u * ee (lam * u) := by
    rw [hW]
  rw [hsplit] at hibp
  have hkey : (∫ x in c..N, u' x * ee (lam * x))
      = (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((N : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))) * ee (lam * N)
        - ∫ u in c..N, (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((u : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))) *
            (2 * π * Complex.I * lam * ee (lam * u)) := by
    rw [← hWN, ← hWv]
    linear_combination hibp
  constructor
  · show IntervalIntegrable (fun u => W u * v' u) MeasureTheory.volume c N
    exact hW_int
  · show (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((N : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))) * ee (lam * N)
        - ∫ u in c..N, (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((u : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))) *
            (2 * π * Complex.I * lam * ee (lam * u))
        = ∫ u in c..N, deriv (fun v : ℝ => (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((v : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I)))) u * ee (lam * u)
    rw [← hdW, hcongr]
    exact hkey.symm

private theorem norm_ee_ps (x : ℝ) : ‖ee x‖ = 1 := by
  simp [ee, Complex.norm_exp]

private theorem combine_ps {κ : Type} (ι : Finset κ) (a b lam E : ℝ) (hab : a ≤ b) (P : ℝ → ℂ) (V : κ → ℝ → ℂ)
    (c : κ → ℂ) (D : κ → ℂ) (S : ℂ)
    (hS : S = P b * ee (lam * b) - ∫ u in a..b, P u * (2 * π * Complex.I * lam * ee (lam * u)))
    (hPi : IntervalIntegrable (fun u => P u * (2 * π * Complex.I * lam * ee (lam * u))) MeasureTheory.volume a b)
    (hV : ∀ i ∈ ι, IntervalIntegrable (fun u => V i u * (2 * π * Complex.I * lam * ee (lam * u))) MeasureTheory.volume a b ∧
      V i b * ee (lam * b) - ∫ u in a..b, V i u * (2 * π * Complex.I * lam * ee (lam * u)) = D i)
    (hE : ∀ u, a ≤ u → u ≤ b → ‖P u - ∑ i ∈ ι, c i * V i u‖ ≤ E) :
    ‖S - ∑ i ∈ ι, c i * D i‖ ≤ (1 + 2 * π * |lam| * (b - a)) * E := by
  set w : ℝ → ℂ := fun u => 2 * π * Complex.I * lam * ee (lam * u) with hw
  have hsum : ∑ i ∈ ι, c i * D i = (∑ i ∈ ι, c i * V i b) * ee (lam * b)
      - ∫ u in a..b, (∑ i ∈ ι, c i * V i u) * w u := by
    have hint : ∀ i ∈ ι, IntervalIntegrable (fun u => c i * (V i u * w u)) MeasureTheory.volume a b :=
      fun i hi => (hV i hi).1.const_mul (c i)
    have : (fun u => (∑ i ∈ ι, c i * V i u) * w u) = fun u => ∑ i ∈ ι, c i * (V i u * w u) := by
      funext u; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, intervalIntegral.integral_finsetSum hint, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [intervalIntegral.integral_const_mul, ← (hV i hi).2]; ring
  have hEn : 0 ≤ E := le_trans (norm_nonneg _) (hE b hab le_rfl)
  have hVi : IntervalIntegrable (fun u => (∑ i ∈ ι, c i * V i u) * w u) MeasureTheory.volume a b := by
    have : (fun u => (∑ i ∈ ι, c i * V i u) * w u) = fun u => ∑ i ∈ ι, c i * (V i u * w u) := by
      funext u; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    have h := IntervalIntegrable.sum ι fun i hi => (hV i hi).1.const_mul (c i)
    convert h using 1
    funext u; simp [Finset.sum_apply, hw]
  have hdiff : S - ∑ i ∈ ι, c i * D i = (P b - ∑ i ∈ ι, c i * V i b) * ee (lam * b)
      - ∫ u in a..b, (P u - ∑ i ∈ ι, c i * V i u) * w u := by
    rw [hS, hsum]
    have : (fun u => (P u - ∑ i ∈ ι, c i * V i u) * w u) = fun u => P u * w u - (∑ i ∈ ι, c i * V i u) * w u := by
      funext u; ring
    rw [this, intervalIntegral.integral_sub hPi hVi]; ring
  have hint : ‖∫ u in a..b, (P u - ∑ i ∈ ι, c i * V i u) * w u‖ ≤ E * (2 * π * |lam|) * |b - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
    rw [Set.uIoc_of_le hab] at hu
    rw [norm_mul, hw]
    simp only
    rw [norm_mul, norm_ee_ps, mul_one]
    have : ‖(2 * π * Complex.I * lam : ℂ)‖ = 2 * π * |lam| := by
      simp [Complex.norm_real, abs_of_pos Real.pi_pos]
    rw [this]
    exact mul_le_mul_of_nonneg_right (hE u hu.1.le hu.2) (by positivity)
  rw [hdiff]
  calc _ ≤ ‖(P b - ∑ i ∈ ι, c i * V i b) * ee (lam * b)‖ + ‖∫ u in a..b, (P u - ∑ i ∈ ι, c i * V i u) * w u‖ :=
        norm_sub_le _ _
    _ ≤ E + E * (2 * π * |lam|) * |b - a| := by
        rw [norm_mul, norm_ee_ps, mul_one]; exact add_le_add (hE b hab le_rfl) hint
    _ = (1 + 2 * π * |lam| * (b - a)) * E := by rw [abs_of_nonneg (show (0:ℝ) ≤ b - a by linarith)]; ring


private theorem abelApprox_of_parts_ps (hS : (  ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ A → A ≤ N →
    IntervalIntegrable (fun u => (  ∑ n ∈ (Finset.Icc 1 ⌊((u : ℝ))⌋₊).filter (fun n : ℕ => ((N) : ℝ) - ((A : ℝ)) < n), (Λ n : ℂ) * (χ) n) * (2 * π * Complex.I * lam * ee (lam * u)))
      MeasureTheory.volume ((N : ℝ) - A) N ∧
    Schi χ lam N A = (  ∑ n ∈ (Finset.Icc 1 ⌊((N : ℝ))⌋₊).filter (fun n : ℕ => ((N) : ℝ) - ((A : ℝ)) < n), (Λ n : ℂ) * (χ) n) * ee (lam * N)
      - ∫ u in ((N : ℝ) - A)..N, (  ∑ n ∈ (Finset.Icc 1 ⌊((u : ℝ))⌋₊).filter (fun n : ℕ => ((N) : ℝ) - ((A : ℝ)) < n), (Λ n : ℂ) * (χ) n) * (2 * π * Complex.I * lam * ee (lam * u)))) (hBP : (  ∃ N₀ : ℝ, ∀ (N : ℕ) (A lam T : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q)
    (Nv : Fin 20 → ℝ), N₀ ≤ N → 1 ≤ A → A ≤ (N : ℝ) ^ (2 / 3 : ℝ) → 1 ≤ T →
    IntervalIntegrable (fun u => (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((u : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))) *
        (2 * π * Complex.I * lam * ee (lam * u))) MeasureTheory.volume ((N : ℝ) - A) N ∧
    (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((N : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))) * ee (lam * N)
      - ∫ u in ((N : ℝ) - A)..N, (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((u : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))) *
          (2 * π * Complex.I * lam * ee (lam * u))
      = ∫ u in ((N : ℝ) - A)..N,
          deriv (fun v => (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((v : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I)))) u * ee (lam * u))) : (  ∃ N₀ : ℝ, ∀ (N : ℕ) (A lam T : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q)
    (κ : Type) (ι : Finset κ) (Nf : κ → Fin 20 → ℝ) (c : κ → ℂ) (E : ℝ),
    N₀ ≤ N → 1 ≤ A → A ≤ (N : ℝ) ^ (2 / 3 : ℝ) → 1 ≤ T →
    (∀ u : ℝ, (N : ℝ) - A ≤ u → u ≤ N →
      ‖(  ∑ n ∈ (Finset.Icc 1 ⌊((u : ℝ))⌋₊).filter (fun n : ℕ => ((N) : ℝ) - ((A : ℝ)) < n), (Λ n : ℂ) * (χ) n) - ∑ i ∈ ι, c i * (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod ((Nf i)) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((u : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I)))‖ ≤ E) →
    ‖Schi χ lam N A - ∑ i ∈ ι, c i * ∫ u in ((N : ℝ) - A)..N,
        deriv (fun v => (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod ((Nf i)) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((v : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I)))) u * ee (lam * u)‖
      ≤ (1 + 2 * π * |lam| * A) * E) := by
  obtain ⟨N₁, hBP⟩ := hBP
  refine ⟨max N₁ 1, ?_⟩
  intro N A lam T q χ κ ι Nf c E hN hA1 hA2 hT hE
  have hN1 : (1 : ℝ) ≤ N := le_trans (le_max_right _ _) hN
  have hAN : A ≤ N := by
    refine le_trans hA2 ?_
    have := Real.rpow_le_rpow_of_exponent_le hN1 (show (2 / 3 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  obtain ⟨hPi, hSeq⟩ := hS N A lam q χ hA1 hAN
  have h := combine_ps ι ((N : ℝ) - A) N lam E (by linarith) ((fun (u : ℝ) =>   ∑ n ∈ (Finset.Icc 1 ⌊u⌋₊).filter (fun n : ℕ => ((N) : ℝ) - (A) < n), (Λ n : ℂ) * (χ) n))
    (fun i => (fun (u : ℝ) =>   (1 / (2 * π) : ℂ) * ∫ t in (-(T))..(T), Fprod ((Nf i)) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((u : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - (A) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I)))) c
    (fun i => ∫ u in ((N : ℝ) - A)..N,
      deriv (fun v => (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod ((Nf i)) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((v : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I)))) u * ee (lam * u))
    (Schi χ lam N A) hSeq hPi
    (fun i _ => hBP N A lam T q χ (Nf i) (le_trans (le_max_left _ _) hN) hA1 hA2 hT) hE
  rwa [show (N : ℝ) - ((N : ℝ) - A) = A by ring] at h




private lemma ee_add_ps (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring


private lemma rpow_neg_half_le_ps {N : ℕ} {u : ℝ} (hN : 0 < N) (hu : (N : ℝ) / 2 ≤ u) :
    u ^ (-(1/2) : ℝ) ≤ 4 * (N : ℝ) ^ (-(1/2) : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hhalf : (0 : ℝ) < (N : ℝ) / 2 := by linarith
  have h1 : u ^ (-(1/2) : ℝ) ≤ ((N : ℝ) / 2) ^ (-(1/2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hhalf hu (by norm_num)
  have h2 : ((N : ℝ) / 2) ^ (-(1/2) : ℝ)
      = (N : ℝ) ^ (-(1/2) : ℝ) * ((1/2 : ℝ) ^ (-(1/2) : ℝ)) := by
    rw [show (N : ℝ) / 2 = (N : ℝ) * (1/2) by ring, Real.mul_rpow (le_of_lt hNpos) (by norm_num)]
  have h3 : ((1/2 : ℝ) ^ (-(1/2) : ℝ)) ≤ 2 := by
    have := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1/2:ℝ) ≤ 1)
      (show (-(1:ℝ)) ≤ (-(1/2):ℝ) by norm_num)
    rw [Real.rpow_neg_one] at this
    norm_num at this ⊢
    simpa using this
  have hNpow : (0:ℝ) ≤ (N : ℝ) ^ (-(1/2) : ℝ) := Real.rpow_nonneg (le_of_lt hNpos) _
  calc u ^ (-(1/2) : ℝ) ≤ ((N : ℝ) / 2) ^ (-(1/2) : ℝ) := h1
    _ = (N : ℝ) ^ (-(1/2) : ℝ) * ((1/2 : ℝ) ^ (-(1/2) : ℝ)) := h2
    _ ≤ (N : ℝ) ^ (-(1/2) : ℝ) * 2 := by nlinarith
    _ ≤ 4 * (N : ℝ) ^ (-(1/2) : ℝ) := by nlinarith


section mono

variable {t lam : ℝ}


private lemma sqrt_div_hasDerivAt_ps (t lam x : ℝ) (hx : 0 < x) (hden : t + 2*π*lam*x ≠ 0) :
    HasDerivAt (fun u : ℝ => Real.sqrt u / (t + 2*π*lam*u))
      ((t - 2*π*lam*x) / (2*Real.sqrt x * (t + 2*π*lam*x)^2)) x := by
  have h1 := Real.hasDerivAt_sqrt hx.ne'
  have h2 : HasDerivAt (fun u : ℝ => t + 2*π*lam*u) (2*π*lam) x := by
    simpa using ((hasDerivAt_id x).const_mul (2*π*lam)).const_add t
  have h3 := h1.div h2 hden
  convert h3 using 1
  field_simp
  rw [Real.sq_sqrt hx.le]
  ring


private lemma phi_eq_ps (t lam u : ℝ) (hu : 0 < u) :
    u ^ (-(1/2) : ℝ) / (t / (2*π*u) + lam) = 2*π * (Real.sqrt u / (t + 2*π*lam*u)) := by
  have hu0 : u ≠ 0 := hu.ne'
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hden : t / (2*π*u) + lam = (t + 2*π*lam*u) / (2*π*u) := by
    field_simp
  have hp : u ^ (-(1/2) : ℝ) * u = Real.sqrt u := by
    have h1 : u ^ (-(1/2) : ℝ) * u ^ (1:ℝ) = Real.sqrt u := by
      rw [← Real.rpow_add hu, Real.sqrt_eq_rpow]
      norm_num
    simpa using h1
  have hnum : u ^ (-(1/2) : ℝ) * (2*π*u) = 2*π * Real.sqrt u := by
    rw [← hp]; ring
  rw [hden, div_div_eq_mul_div, hnum]
  ring


private lemma sqrt_div_monotoneOn_ps (a b t lam : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hden : ∀ u ∈ Set.Icc a b, t + 2*π*lam*u ≠ 0)
    (hs : ∀ u ∈ Set.Icc a b, 0 ≤ t - 2*π*lam*u) :
    MonotoneOn (fun u : ℝ => Real.sqrt u / (t + 2*π*lam*u)) (Set.Icc a b) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (f' := fun x => (t - 2*π*lam*x) / (2*Real.sqrt x * (t + 2*π*lam*x)^2)) ?_ ?_ ?_
  · exact Real.continuous_sqrt.continuousOn.div
      ((continuous_const.add (continuous_const.mul continuous_id')).continuousOn)
      (fun u hu => hden u hu)
  · intro x hx
    have hxa : a < x := by
      rw [interior_Icc] at hx
      exact hx.1
    have hx0 : 0 < x := lt_trans ha hxa
    exact (sqrt_div_hasDerivAt_ps t lam x hx0 (hden x (interior_subset hx))).hasDerivWithinAt
  · intro x hx
    have hx' := interior_subset hx
    have hxa : a < x := by rw [interior_Icc] at hx; exact hx.1
    have hx0 : 0 < x := lt_trans ha hxa
    have hnum : 0 ≤ t - 2*π*lam*x := hs x hx'
    have hsq : 0 < 2*Real.sqrt x * (t + 2*π*lam*x)^2 := by
      have : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
      have : 0 < (t + 2*π*lam*x)^2 := by
        have := hden x hx'; positivity
      positivity
    exact div_nonneg hnum hsq.le


private lemma sqrt_div_antitoneOn_ps (a b t lam : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hden : ∀ u ∈ Set.Icc a b, t + 2*π*lam*u ≠ 0)
    (hs : ∀ u ∈ Set.Icc a b, t - 2*π*lam*u ≤ 0) :
    AntitoneOn (fun u : ℝ => Real.sqrt u / (t + 2*π*lam*u)) (Set.Icc a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
  · exact Real.continuous_sqrt.continuousOn.div
      ((continuous_const.add (continuous_const.mul continuous_id')).continuousOn)
      (fun u hu => hden u hu)
  · intro x hx
    have hx' := interior_subset hx
    have hxa : a < x := by rw [interior_Icc] at hx; exact hx.1
    have hx0 : 0 < x := lt_trans ha hxa
    exact (sqrt_div_hasDerivAt_ps t lam x hx0 (hden x hx')).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' := interior_subset hx
    have hxa : a < x := by rw [interior_Icc] at hx; exact hx.1
    have hx0 : 0 < x := lt_trans ha hxa
    have hnum : t - 2*π*lam*x ≤ 0 := hs x hx'
    have hsq : 0 < 2*Real.sqrt x * (t + 2*π*lam*x)^2 := by
      have h1 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
      have h2 : 0 < (t + 2*π*lam*x)^2 := by
        have := hden x hx'; positivity
      positivity
    rw [(sqrt_div_hasDerivAt_ps t lam x hx0 (hden x hx')).deriv]
    exact div_nonpos_of_nonpos_of_nonneg hnum hsq.le

end mono


section piece

private lemma convex_comb_between_ps (a b X Y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    min X Y ≤ a*X + b*Y ∧ a*X + b*Y ≤ max X Y := by
  constructor
  · have hA : a * min X Y ≤ a * X := mul_le_mul_of_nonneg_left (min_le_left X Y) ha
    have hB : b * min X Y ≤ b * Y := mul_le_mul_of_nonneg_left (min_le_right X Y) hb
    have hsum : a * min X Y + b * min X Y ≤ a*X + b*Y := add_le_add hA hB
    have he : a * min X Y + b * min X Y = min X Y := by rw [← add_mul, hab, one_mul]
    linarith [hsum, he]
  · have hA : a * X ≤ a * max X Y := mul_le_mul_of_nonneg_left (le_max_left X Y) ha
    have hB : b * Y ≤ b * max X Y := mul_le_mul_of_nonneg_left (le_max_right X Y) hb
    have hsum : a*X + b*Y ≤ a * max X Y + b * max X Y := add_le_add hA hB
    have he : a * max X Y + b * max X Y = max X Y := by rw [← add_mul, hab, one_mul]
    linarith [hsum, he]


private lemma affine_between_ps (al be p q u : ℝ) (hpq : p ≤ q) (hu : p ≤ u) (hu' : u ≤ q) :
    min (al*p + be) (al*q + be) ≤ al*u + be ∧ al*u + be ≤ max (al*p + be) (al*q + be) := by
  rcases lt_or_eq_of_le hpq with hlt | heq
  · have hqp : (0:ℝ) < q - p := by linarith
    have hrepr : al*u + be = ((q-u)/(q-p)) * (al*p + be) + ((u-p)/(q-p)) * (al*q + be) := by
      field_simp
      ring
    have h1 : (0:ℝ) ≤ (q-u)/(q-p) := div_nonneg (by linarith) hqp.le
    have h2 : (0:ℝ) ≤ (u-p)/(q-p) := div_nonneg (by linarith) hqp.le
    have hs1 : (q-u)/(q-p) + (u-p)/(q-p) = 1 := by field_simp; ring
    have h := convex_comb_between_ps ((q-u)/(q-p)) ((u-p)/(q-p)) (al*p + be) (al*q + be) h1 h2 hs1
    rw [hrepr]
    exact h
  · subst heq
    have hup : u = p := le_antisymm hu' hu
    subst hup
    simp

end piece


section lem1app


private lemma lemma1_piece_ps (K1 : ℝ)
    (hK1 : ∀ (a b m M : ℝ) (F F' G : ℝ → ℝ), a ≤ b → 0 < m →
      (∀ u ∈ Set.Icc a b, HasDerivAt F (F' u) u) → ContinuousOn F' (Set.Icc a b) →
      ContinuousOn G (Set.Icc a b) →
      (MonotoneOn (fun u => G u / F' u) (Set.Icc a b) ∨
        AntitoneOn (fun u => G u / F' u) (Set.Icc a b)) →
      (∀ u ∈ Set.Icc a b, m ≤ |F' u|) → (∀ u ∈ Set.Icc a b, |G u| ≤ M) →
      ‖∫ u in a..b, (G u : ℂ) * ee (F u)‖ ≤ K1 * M / m)
    (a b t lam m M : ℝ) (hab : a ≤ b) (ha : 0 < a) (hm : 0 < m) (hM : 0 ≤ M)
    (hden : ∀ u ∈ Set.Icc a b, t + 2*π*lam*u ≠ 0)
    (hsgn : (∀ u ∈ Set.Icc a b, 0 ≤ t - 2*π*lam*u) ∨ (∀ u ∈ Set.Icc a b, t - 2*π*lam*u ≤ 0))
    (hmle : ∀ u ∈ Set.Icc a b, m ≤ |t/(2*π*u) + lam|)
    (hGM : ∀ u ∈ Set.Icc a b, |u ^ (-(1/2) : ℝ)| ≤ M) :
    ‖∫ u in a..b, ((u ^ (-(1/2) : ℝ) : ℝ) : ℂ) * ee (t * Real.log u / (2*π) + lam*u)‖ ≤
      K1 * M / m := by
  have ha' : ∀ u ∈ Set.Icc a b, 0 < u := fun u hu => lt_of_lt_of_le ha hu.1
  -- the derivative of `F`
  have hF : ∀ u ∈ Set.Icc a b,
      HasDerivAt (fun v : ℝ => t * Real.log v / (2*π) + lam*v) (t/(2*π*u) + lam) u := by
    intro u hu
    have hu0 : u ≠ 0 := (ha' u hu).ne'
    have h1 : HasDerivAt (fun v : ℝ => t * Real.log v / (2*π)) (t * u⁻¹ / (2*π)) u :=
      (Real.hasDerivAt_log hu0).const_mul t |>.div_const (2*π)
    have h2 : HasDerivAt (fun v : ℝ => lam*v) lam u := by
      simpa using (hasDerivAt_id u).const_mul lam
    have h3 := h1.add h2
    convert h3 using 1
    field_simp
  have hF'c : ContinuousOn (fun u : ℝ => t/(2*π*u) + lam) (Set.Icc a b) := by
    have hne : ∀ u ∈ Set.Icc a b, 2*π*u ≠ 0 := by
      intro u hu
      have := ha' u hu
      positivity
    exact ContinuousOn.add (ContinuousOn.div continuousOn_const (by fun_prop) hne)
      continuousOn_const
  have hGc : ContinuousOn (fun u : ℝ => u ^ (-(1/2) : ℝ)) (Set.Icc a b) := by
    have h0 : ∀ u ∈ Set.Icc a b, u ≠ 0 := fun u hu => (ha' u hu).ne'
    exact ContinuousOn.rpow_const continuousOn_id (fun u hu => Or.inl (h0 u hu))
  have hphi : MonotoneOn (fun u : ℝ => u ^ (-(1/2) : ℝ) / (t/(2*π*u) + lam)) (Set.Icc a b) ∨
      AntitoneOn (fun u : ℝ => u ^ (-(1/2) : ℝ) / (t/(2*π*u) + lam)) (Set.Icc a b) := by
    rcases hsgn with hs | hs
    · left
      have hg := sqrt_div_monotoneOn_ps a b t lam ha hab hden hs
      intro x hx y hy hxy
      show x ^ (-(1/2) : ℝ) / (t/(2*π*x) + lam) ≤ y ^ (-(1/2) : ℝ) / (t/(2*π*y) + lam)
      rw [phi_eq_ps t lam x (ha' x hx), phi_eq_ps t lam y (ha' y hy)]
      exact mul_le_mul_of_nonneg_left (hg hx hy hxy) (by positivity)
    · right
      have hg := sqrt_div_antitoneOn_ps a b t lam ha hab hden hs
      intro x hx y hy hxy
      show y ^ (-(1/2) : ℝ) / (t/(2*π*y) + lam) ≤ x ^ (-(1/2) : ℝ) / (t/(2*π*x) + lam)
      rw [phi_eq_ps t lam x (ha' x hx), phi_eq_ps t lam y (ha' y hy)]
      exact mul_le_mul_of_nonneg_left (hg hx hy hxy) (by positivity)
  exact hK1 a b m M _ _ _ hab hm hF hF'c hGc hphi hmle hGM

end lem1app


private lemma cpow_phase_ps (u t : ℝ) (hu : 0 < u) :
    (u : ℂ) ^ (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I - 1)
      = ((u ^ (-(1/2) : ℝ) : ℝ) : ℂ) * ee (t * Real.log u / (2 * π)) := by
  have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  rw [Complex.cpow_def_of_ne_zero hu0]
  have hlog : Complex.log (u : ℂ) = ((Real.log u : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log hu.le]
  rw [hlog]
  have hexp : (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I - 1)
      = ((-(1/2) : ℝ) : ℂ) + (t : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, mul_add, Complex.exp_add]
  have h1 : Complex.exp (((Real.log u : ℝ) : ℂ) * ((-(1/2) : ℝ) : ℂ))
      = ((u ^ (-(1/2) : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Real.rpow_def_of_pos hu]
  rw [h1]
  congr 1
  unfold ee
  have : ((Real.log u : ℝ) : ℂ) * ((t : ℂ) * Complex.I)
      = 2 * π * Complex.I * (t * Real.log u / (2 * π) : ℝ) := by
    push_cast
    field_simp
  rw [this]

private lemma norm_ee_aux_ps (x : ℝ) : ‖ee x‖ = 1 := by
  simp [ee, Complex.norm_exp]




private lemma rpow_two_thirds_le_half_ps {N : ℕ} (hN : 8 ≤ N) :
    (N : ℝ) ^ (2/3 : ℝ) ≤ (N : ℝ) / 2 := by
  have hNr : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0:ℝ) < (N:ℝ) := by linarith
  have h3 : (2:ℝ) ≤ (N:ℝ) ^ (1/3 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 8) hNr (by norm_num : (0:ℝ) ≤ 1/3)
    have h8 : (8:ℝ) ^ (1/3 : ℝ) = 2 := by
      have h8' : (8:ℝ) = 2^3 := by norm_num
      rw [h8', ← Real.rpow_natCast (2:ℝ) 3, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    rwa [h8] at h
  have hinv : (N:ℝ) ^ (-(1/3) : ℝ) ≤ 1/2 := by
    have h := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 2) h3 (by norm_num : (-(1:ℝ)) ≤ 0)
    rw [Real.rpow_neg_one] at h
    norm_num at h 
    calc (N:ℝ) ^ (-(1/3) : ℝ) = ((N:ℝ) ^ (1/3 : ℝ))⁻¹ := by
          rw [show (-(1/3) : ℝ) = (1/3) * (-(1:ℝ)) by norm_num, Real.rpow_mul (le_of_lt hNpos),
            Real.rpow_neg_one]
      _ ≤ 1/2 := h
  have hsplit : (N:ℝ) ^ (2/3 : ℝ) = (N:ℝ) * (N:ℝ) ^ (-(1/3) : ℝ) := by
    rw [show (2/3 : ℝ) = 1 + (-(1/3)) by norm_num, Real.rpow_add hNpos, Real.rpow_one]
  rw [hsplit]
  nlinarith [hinv, hNpos]




section inner

open MeasureTheory intervalIntegral

set_option maxHeartbeats 4000000

private lemma pos_of_mul_neg_of_neg_aux_ps {a b : ℝ} (ha : a < 0) (h : a*b < 0) : 0 < b := by
  by_contra hb
  push_neg at hb
  have := mul_nonneg_of_nonpos_of_nonpos (le_of_lt ha) hb
  linarith

private lemma neg_of_mul_pos_of_neg_aux_ps {a b : ℝ} (ha : a < 0) (h : 0 < a*b) : b < 0 := by
  by_contra hb
  push_neg at hb
  have := mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha) hb
  linarith

private lemma pos_of_mul_pos_aux_ps {a b : ℝ} (ha : 0 < a) (h : 0 < a*b) : 0 < b := by
  by_contra hb
  push_neg at hb
  have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ha) hb
  linarith

private lemma neg_of_mul_neg_aux_ps {a b : ℝ} (ha : 0 < a) (h : a*b < 0) : b < 0 := by
  by_contra hb
  push_neg at hb
  have := mul_nonneg (le_of_lt ha) hb
  linarith

private lemma const_upgrade_ps {x y M m1 : ℝ} (hxy : x ≤ y) (hM : 0 ≤ M) (hm : 0 < m1) :
    x * M / m1 ≤ y * M / m1 := by
  have h : 0 ≤ M / m1 := div_nonneg hM (le_of_lt hm)
  calc x * M / m1 = x * (M / m1) := by ring
    _ ≤ y * (M / m1) := mul_le_mul_of_nonneg_right hxy h
    _ = y * M / m1 := by ring


private lemma inner_u_bound_ps (h1 : Lemma1) (N : ℕ) (A lam t : ℝ)
    (hN : 64 ≤ N) (hA1 : 1 ≤ A) (hA2 : A ≤ (N : ℝ) ^ (2/3 : ℝ)) :
    ‖∫ u in ((N : ℝ) - A)..(N : ℝ),
        (u : ℂ) ^ (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I - 1) * ee (lam * u)‖
      ≤ max 4 (16 * π * max h1.choose 0) * (N : ℝ) ^ (-(1/2) : ℝ) * wt38 N A lam t := by
  set K1 : ℝ := max h1.choose 0 with hK1def
  have hK1nn : (0 : ℝ) ≤ K1 := le_max_right _ _
  have hK1 := h1.choose_spec
  have hNr : (64 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hAhalf : A ≤ (N : ℝ) / 2 := le_trans hA2 (rpow_two_thirds_le_half_ps (by omega))
  have hcpos : (0 : ℝ) < (N : ℝ) - A := by linarith
  have hchalf : (N : ℝ) / 2 ≤ (N : ℝ) - A := by linarith
  have hcN : (N : ℝ) - A ≤ (N : ℝ) := by linarith
  have hNpow : (0 : ℝ) ≤ (N : ℝ) ^ (-(1/2) : ℝ) := Real.rpow_nonneg (le_of_lt hNpos) _
  set M : ℝ := 4 * (N : ℝ) ^ (-(1/2) : ℝ) with hMdef
  have hMnn : (0 : ℝ) ≤ M := by rw [hMdef]; nlinarith [hNpow]
  -- the trivial bound
  have htriv :
      ‖∫ u in ((N : ℝ) - A)..(N : ℝ),
        (u : ℂ) ^ (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I - 1) * ee (lam * u)‖ ≤ M * A := by
    have hb : ∀ x ∈ Set.uIoc ((N : ℝ) - A) (N : ℝ),
        ‖(x : ℂ) ^ (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I - 1) * ee (lam * x)‖ ≤ M := by
      intro x hx
      rw [Set.uIoc_of_le hcN, Set.mem_Ioc] at hx
      have hx0 : 0 < x := lt_of_lt_of_le hcpos (le_of_lt hx.1)
      have hn1 : ‖(x : ℂ) ^ (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I - 1)‖
          = x ^ (-(1/2) : ℝ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
        norm_num
      rw [norm_mul, hn1, norm_ee_aux_ps, mul_one, hMdef]
      exact rpow_neg_half_le_ps (N := N) (u := x) (by omega) (le_trans hchalf (le_of_lt hx.1))
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (N : ℝ) - ((N : ℝ) - A))] at h
    calc _ ≤ M * ((N : ℝ) - ((N : ℝ) - A)) := h
      _ = M * A := by ring
  set m : ℝ := sInf ((fun u : ℝ => |t + 2 * π * lam * u|) '' Set.Icc ((N : ℝ) - A) (N : ℝ))
    with hmdef
  have hwtshape : wt38 N A lam t = if m = 0 then A else min A ((N : ℝ) / m) := by
    simp only [wt38]
    rw [← hmdef]
  have hmnn : (0 : ℝ) ≤ m := by
    rw [hmdef]
    exact Real.sInf_nonneg (by rintro _ ⟨u, hu, rfl⟩; exact abs_nonneg _)
  have hbdd : BddBelow ((fun u : ℝ => |t + 2 * π * lam * u|) ''
      Set.Icc ((N : ℝ) - A) (N : ℝ)) :=
    ⟨0, by rintro _ ⟨u, hu, rfl⟩; exact abs_nonneg _⟩
  have hmle_den : ∀ u ∈ Set.Icc ((N : ℝ) - A) (N : ℝ), m ≤ |t + 2 * π * lam * u| := by
    intro u hu
    rw [hmdef]
    exact csInf_le hbdd ⟨u, hu, rfl⟩
  by_cases hm0 : m = 0
  · -- the degenerate case: the weight is `A` and the trivial bound suffices
    rw [hwtshape, hm0, if_pos rfl]
    have h4 : (4 : ℝ) ≤ max 4 (16 * π * K1) := le_max_left _ _
    have hA0 : (0 : ℝ) ≤ A := by linarith
    refine htriv.trans ?_
    rw [hMdef]
    have hstep : 4 * (N : ℝ) ^ (-(1/2) : ℝ) ≤ max 4 (16 * π * K1) * (N : ℝ) ^ (-(1/2) : ℝ) :=
      mul_le_mul_of_nonneg_right h4 hNpow
    calc 4 * (N : ℝ) ^ (-(1/2) : ℝ) * A
        = (4 * (N : ℝ) ^ (-(1/2) : ℝ)) * A := by ring
      _ ≤ (max 4 (16 * π * K1) * (N : ℝ) ^ (-(1/2) : ℝ)) * A :=
          mul_le_mul_of_nonneg_right hstep hA0
  · have hmpos : (0 : ℝ) < m := by
      rcases lt_or_eq_of_le hmnn with h | h
      · exact h
      · exact absurd h.symm hm0
    have hden : ∀ u ∈ Set.Icc ((N : ℝ) - A) (N : ℝ), t + 2 * π * lam * u ≠ 0 := by
      intro u hu hz
      have h1 := hmle_den u hu
      rw [hz, abs_zero] at h1
      linarith
    -- rewrite the integral in the real form
    set ψ : ℝ → ℂ := fun u => ((u ^ (-(1/2) : ℝ) : ℝ) : ℂ) *
      ee (t * Real.log u / (2 * π) + lam * u) with hψdef
    have hconv : ∫ u in ((N : ℝ) - A)..(N : ℝ),
          (u : ℂ) ^ (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I - 1) * ee (lam * u)
        = ∫ u in ((N : ℝ) - A)..(N : ℝ), ψ u := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hcN, Set.mem_Icc] at hx
      have hx0 : 0 < x := lt_of_lt_of_le hcpos hx.1
      simp only [hψdef, cpow_phase_ps x t hx0, mul_assoc, ← ee_add_ps]
    have hψcont : ContinuousOn ψ (Set.Icc ((N : ℝ) - A) (N : ℝ)) := by
      have h1 : ContinuousOn (fun u : ℝ => ((u ^ (-(1/2) : ℝ) : ℝ) : ℂ))
          (Set.Icc ((N : ℝ) - A) (N : ℝ)) := by
        exact Complex.continuous_ofReal.comp_continuousOn
          (ContinuousOn.rpow_const continuousOn_id
            (fun u hu => Or.inl (ne_of_gt (lt_of_lt_of_le hcpos hu.1))))
      have h2 : ContinuousOn (fun u : ℝ => ee (t * Real.log u / (2 * π) + lam * u))
          (Set.Icc ((N : ℝ) - A) (N : ℝ)) := by
        have hlog : ContinuousOn (fun u : ℝ => Real.log u) (Set.Icc ((N : ℝ) - A) (N : ℝ)) :=
          Real.continuousOn_log.mono
            (fun u hu => ne_of_gt (lt_of_lt_of_le hcpos hu.1))
        have hph : ContinuousOn (fun u : ℝ => t * Real.log u / (2 * π) + lam * u)
            (Set.Icc ((N : ℝ) - A) (N : ℝ)) :=
          ((hlog.const_mul t).div_const (2 * π)).add (continuousOn_id.const_mul lam)
        exact (by unfold ee; fun_prop : Continuous fun x : ℝ => ee x).comp_continuousOn hph
      rw [hψdef]
      exact h1.mul h2
    -- the oscillation bound
    have hosc : ‖∫ u in ((N : ℝ) - A)..(N : ℝ), ψ u‖
        ≤ 16 * π * K1 * (N : ℝ) ^ (-(1/2) : ℝ) * ((N : ℝ) / m) := by
      set m1 : ℝ := m / (2 * π * (N : ℝ)) with hm1def
      have hm1pos : (0 : ℝ) < m1 := by rw [hm1def]; positivity
      have hmle : ∀ u ∈ Set.Icc ((N : ℝ) - A) (N : ℝ), m1 ≤ |t / (2 * π * u) + lam| := by
        intro u hu
        have hu0 : 0 < u := lt_of_lt_of_le hcpos hu.1
        have h1 := hmle_den u hu
        have hden2 : (0 : ℝ) < 2 * π * u := by positivity
        have hle2pi : 2 * π * u ≤ 2 * π * (N : ℝ) :=
          mul_le_mul_of_nonneg_left hu.2 (by positivity)
        have hform : t / (2 * π * u) + lam = (t + 2 * π * lam * u) / (2 * π * u) := by
          field_simp
        rw [hform, abs_div, abs_of_pos hden2, hm1def]
        have hA1 : m / (2 * π * (N : ℝ)) ≤ |t + 2 * π * lam * u| / (2 * π * (N : ℝ)) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
        have hA2 : |t + 2 * π * lam * u| / (2 * π * (N : ℝ))
            ≤ |t + 2 * π * lam * u| / (2 * π * u) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          have hinv : (2 * π * (N : ℝ))⁻¹ ≤ (2 * π * u)⁻¹ :=
            (inv_le_inv₀ (by positivity : (0:ℝ) < 2 * π * (N : ℝ)) hden2).mpr hle2pi
          exact mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
        linarith
      have hGM : ∀ u ∈ Set.Icc ((N : ℝ) - A) (N : ℝ), |u ^ (-(1/2) : ℝ)| ≤ M := by
        intro u hu
        have hu0 : 0 < u := lt_of_lt_of_le hcpos hu.1
        rw [abs_of_nonneg (Real.rpow_nonneg (le_of_lt hu0) _), hMdef]
        exact rpow_neg_half_le_ps (N := N) (u := u) (by omega) (le_trans hchalf hu.1)
      have hconst : K1 * M / m1 = 8 * π * K1 * (N : ℝ) ^ (-(1/2) : ℝ) * ((N : ℝ) / m) := by
        rw [hMdef, hm1def]
        field_simp
        ring
      by_cases hsingle : (∀ u ∈ Set.Icc ((N : ℝ) - A) (N : ℝ), 0 ≤ t - 2 * π * lam * u) ∨
          (∀ u ∈ Set.Icc ((N : ℝ) - A) (N : ℝ), t - 2 * π * lam * u ≤ 0)
      · have hp0 := lemma1_piece_ps h1.choose hK1 ((N : ℝ) - A) (N : ℝ) t lam m1 M hcN hcpos
          hm1pos hMnn hden hsingle hmle hGM
        have hp : ‖∫ u in ((N : ℝ) - A)..(N : ℝ), ψ u‖ ≤ K1 * M / m1 :=
          hp0.trans (const_upgrade_ps (le_max_left _ _) hMnn hm1pos)
        calc ‖∫ u in ((N : ℝ) - A)..(N : ℝ), ψ u‖ ≤ K1 * M / m1 := hp
          _ = 8 * π * K1 * (N : ℝ) ^ (-(1/2) : ℝ) * ((N : ℝ) / m) := hconst
          _ ≤ 16 * π * K1 * (N : ℝ) ^ (-(1/2) : ℝ) * ((N : ℝ) / m) := by
              have h2 : (0 : ℝ) ≤ 2 * π * K1 * (N : ℝ) ^ (-(1/2) : ℝ) * ((N : ℝ) / m) := by
                have h3 : (0 : ℝ) ≤ (N : ℝ) / m := div_nonneg (by positivity) (le_of_lt hmpos)
                positivity
              linarith
      · obtain ⟨⟨u1, hu1, h1neg⟩, ⟨u2, hu2, h2pos⟩⟩ : (∃ u ∈ Set.Icc ((N : ℝ) - A) (N : ℝ),
            t - 2 * π * lam * u < 0) ∧ (∃ u ∈ Set.Icc ((N : ℝ) - A) (N : ℝ),
            0 < t - 2 * π * lam * u) := by
          constructor
          · by_contra h
            push_neg at h
            exact hsingle (Or.inl h)
          · by_contra h
            push_neg at h
            exact hsingle (Or.inr h)
        have hlamne : lam ≠ 0 := by
          intro h
          rw [h] at h1neg h2pos
          simp at h1neg h2pos
          linarith
        set s : ℝ := t / (2 * π * lam) with hsdef
        have h2ne : (2 : ℝ) * π * lam ≠ 0 :=
          mul_ne_zero (by positivity) hlamne
        have hsroot : t - 2 * π * lam * s = 0 := by
          rw [hsdef, mul_div_cancel₀ t h2ne]
          ring
        -- `s` lies in `[N - A, N]`
        have hcs : (N : ℝ) - A ≤ s := by
          rcases lt_or_gt_of_ne hlamne with hneg | hpos
          · have h2pil : 2 * π * lam < 0 := by nlinarith [Real.pi_pos]
            have hprod : 2 * π * lam * (s - u1) < 0 := by nlinarith [h1neg, hsroot]
            have : 0 < s - u1 := pos_of_mul_neg_of_neg_aux_ps h2pil hprod
            linarith [hu1.1]
          · have h2pil : 0 < 2 * π * lam := by nlinarith [Real.pi_pos]
            have hprod : 0 < 2 * π * lam * (s - u2) := by nlinarith [h2pos, hsroot]
            have : 0 < s - u2 := pos_of_mul_pos_aux_ps h2pil hprod
            linarith [hu2.1]
        have hsN : s ≤ (N : ℝ) := by
          rcases lt_or_gt_of_ne hlamne with hneg | hpos
          · have h2pil : 2 * π * lam < 0 := by nlinarith [Real.pi_pos]
            have hprod : 2 * π * lam * (s - u2) > 0 := by nlinarith [h2pos, hsroot]
            have : s - u2 < 0 := neg_of_mul_pos_of_neg_aux_ps h2pil hprod
            linarith [hu2.2]
          · have h2pil : 0 < 2 * π * lam := by nlinarith [Real.pi_pos]
            have hprod : 2 * π * lam * (s - u1) < 0 := by nlinarith [h1neg, hsroot]
            have : s - u1 < 0 := neg_of_mul_neg_aux_ps h2pil hprod
            linarith [hu1.2]
        have hsgt : 0 < s := lt_of_lt_of_le hcpos hcs
        -- sign of `t - 2πλu` on each piece
        have hsval : (-(2 * π * lam)) * s + t = 0 := by linarith [hsroot]
        have hsig1 : (∀ u ∈ Set.Icc ((N : ℝ) - A) s, 0 ≤ t - 2 * π * lam * u) ∨
            (∀ u ∈ Set.Icc ((N : ℝ) - A) s, t - 2 * π * lam * u ≤ 0) := by
          rcases le_total 0 (t - 2 * π * lam * ((N : ℝ) - A)) with hc0 | hc0
          · left
            intro u hu
            have hb := (affine_between_ps (-(2 * π * lam)) t ((N : ℝ) - A) s u hcs hu.1 hu.2).1
            have hc0' : 0 ≤ (-(2 * π * lam)) * ((N : ℝ) - A) + t := by linarith
            rw [hsval, min_eq_right hc0'] at hb
            linarith
          · right
            intro u hu
            have hb := (affine_between_ps (-(2 * π * lam)) t ((N : ℝ) - A) s u hcs hu.1 hu.2).2
            have hc0' : (-(2 * π * lam)) * ((N : ℝ) - A) + t ≤ 0 := by linarith
            rw [hsval, max_eq_right hc0'] at hb
            linarith
        have hsig2 : (∀ u ∈ Set.Icc s (N : ℝ), 0 ≤ t - 2 * π * lam * u) ∨
            (∀ u ∈ Set.Icc s (N : ℝ), t - 2 * π * lam * u ≤ 0) := by
          rcases le_total 0 (t - 2 * π * lam * (N : ℝ)) with hN0 | hN0
          · left
            intro u hu
            have hb := (affine_between_ps (-(2 * π * lam)) t s (N : ℝ) u hsN hu.1 hu.2).1
            have hN0' : 0 ≤ (-(2 * π * lam)) * (N : ℝ) + t := by linarith
            rw [hsval, min_eq_left hN0'] at hb
            linarith
          · right
            intro u hu
            have hb := (affine_between_ps (-(2 * π * lam)) t s (N : ℝ) u hsN hu.1 hu.2).2
            have hN0' : (-(2 * π * lam)) * (N : ℝ) + t ≤ 0 := by linarith
            rw [hsval, max_eq_left hN0'] at hb
            linarith
        have hsub1 : Set.Icc ((N : ℝ) - A) s ⊆ Set.Icc ((N : ℝ) - A) (N : ℝ) :=
          Set.Icc_subset_Icc le_rfl hsN
        have hsub2 : Set.Icc s (N : ℝ) ⊆ Set.Icc ((N : ℝ) - A) (N : ℝ) :=
          Set.Icc_subset_Icc hcs le_rfl
        have hp1' := lemma1_piece_ps h1.choose hK1 ((N : ℝ) - A) s t lam m1 M hcs hcpos hm1pos
          hMnn (fun u hu => hden u (hsub1 hu)) hsig1
          (fun u hu => hmle u (hsub1 hu)) (fun u hu => hGM u (hsub1 hu))
        have hp2' := lemma1_piece_ps h1.choose hK1 s (N : ℝ) t lam m1 M hsN hsgt hm1pos hMnn
          (fun u hu => hden u (hsub2 hu)) hsig2
          (fun u hu => hmle u (hsub2 hu)) (fun u hu => hGM u (hsub2 hu))
        have hup1 : ‖∫ u in ((N : ℝ) - A)..s, ψ u‖ ≤ K1 * M / m1 :=
          hp1'.trans (const_upgrade_ps (le_max_left _ _) hMnn hm1pos)
        have hup2 : ‖∫ u in s..(N : ℝ), ψ u‖ ≤ K1 * M / m1 :=
          hp2'.trans (const_upgrade_ps (le_max_left _ _) hMnn hm1pos)
        have hI1 : IntervalIntegrable ψ volume ((N : ℝ) - A) s := by
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le hcs]
          exact hψcont.mono (Set.Icc_subset_Icc le_rfl hsN)
        have hI2 : IntervalIntegrable ψ volume s (N : ℝ) := by
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le hsN]
          exact hψcont.mono (Set.Icc_subset_Icc hcs le_rfl)
        have hsplit : ∫ u in ((N : ℝ) - A)..(N : ℝ), ψ u
            = (∫ u in ((N : ℝ) - A)..s, ψ u) + (∫ u in s..(N : ℝ), ψ u) :=
          (intervalIntegral.integral_add_adjacent_intervals hI1 hI2).symm
        rw [hsplit]
        calc ‖(∫ u in ((N : ℝ) - A)..s, ψ u) + (∫ u in s..(N : ℝ), ψ u)‖
            ≤ ‖∫ u in ((N : ℝ) - A)..s, ψ u‖ + ‖∫ u in s..(N : ℝ), ψ u‖ := norm_add_le _ _
          _ ≤ K1 * M / m1 + K1 * M / m1 := add_le_add hup1 hup2
          _ = 16 * π * K1 * (N : ℝ) ^ (-(1/2) : ℝ) * ((N : ℝ) / m) := by
              rw [hconst]; ring
    -- finish
    have htriv' : ‖∫ u in ((N : ℝ) - A)..(N : ℝ), ψ u‖ ≤ M * A := by
      rw [← hconv]; exact htriv
    rw [hwtshape, if_neg hm0, hconv]
    by_cases hfin : A ≤ (N : ℝ) / m
    · rw [min_eq_left hfin]
      have h4 : (4 : ℝ) ≤ max 4 (16 * π * K1) := le_max_left _ _
      have hA0 : (0 : ℝ) ≤ A := by linarith
      refine htriv'.trans ?_
      rw [hMdef]
      have hstep : 4 * (N : ℝ) ^ (-(1/2) : ℝ) ≤ max 4 (16 * π * K1) * (N : ℝ) ^ (-(1/2) : ℝ) :=
        mul_le_mul_of_nonneg_right h4 hNpow
      calc 4 * (N : ℝ) ^ (-(1/2) : ℝ) * A
          = (4 * (N : ℝ) ^ (-(1/2) : ℝ)) * A := by ring
        _ ≤ (max 4 (16 * π * K1) * (N : ℝ) ^ (-(1/2) : ℝ)) * A :=
            mul_le_mul_of_nonneg_right hstep hA0
    · rw [min_eq_right (le_of_lt (not_le.mp hfin))]
      refine hosc.trans ?_
      have h8 : (16 * π * K1) ≤ max 4 (16 * π * K1) := le_max_right _ _
      have hnm : (0 : ℝ) ≤ (N : ℝ) / m := div_nonneg (by positivity) (le_of_lt hmpos)
      have hstep : 16 * π * K1 * (N : ℝ) ^ (-(1/2) : ℝ)
          ≤ max 4 (16 * π * K1) * (N : ℝ) ^ (-(1/2) : ℝ) :=
        mul_le_mul_of_nonneg_right h8 hNpow
      calc 16 * π * K1 * (N : ℝ) ^ (-(1/2) : ℝ) * ((N : ℝ) / m)
          = (16 * π * K1 * (N : ℝ) ^ (-(1/2) : ℝ)) * ((N : ℝ) / m) := by ring
        _ ≤ (max 4 (16 * π * K1) * (N : ℝ) ^ (-(1/2) : ℝ)) * ((N : ℝ) / m) :=
            mul_le_mul_of_nonneg_right hstep hnm


private theorem inner_u_bound_export_ps (h1 : Lemma1) (N : ℕ) (A lam t : ℝ)
    (hN : 64 ≤ N) (hA1 : 1 ≤ A) (hA2 : A ≤ (N : ℝ) ^ (2/3 : ℝ)) :
    ‖∫ u in ((N : ℝ) - A)..(N : ℝ),
        (u : ℂ) ^ (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I - 1) * ee (lam * u)‖
      ≤ max 4 (16 * π * max h1.choose 0) * (N : ℝ) ^ (-(1/2) : ℝ) * wt38 N A lam t :=
  inner_u_bound_ps h1 N A lam t hN hA1 hA2

end inner



section wtfacts

private lemma wt38_nonneg_ps (N : ℕ) (A lam t : ℝ) (hA : 0 ≤ A) : 0 ≤ wt38 N A lam t := by
  unfold wt38
  simp only
  have hm : 0 ≤ sInf ((fun u => |t + 2 * π * lam * u|) '' Set.Icc ((N : ℝ) - A) ↑N) :=
    Real.sInf_nonneg (by rintro _ ⟨u, _, rfl⟩; exact abs_nonneg _)
  split_ifs
  · exact hA
  · exact le_min hA (div_nonneg (Nat.cast_nonneg _) hm)

private lemma wt38_le_A_ps (N : ℕ) (A lam t : ℝ) : wt38 N A lam t ≤ A := by
  unfold wt38
  simp only
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _ 


private lemma aff_sign_ps (c Nd t lam : ℝ) (hcN : c ≤ Nd)
    (hP : (0 ≤ t + 2 * π * lam * c ∧ 0 ≤ t + 2 * π * lam * Nd) ∨
          (t + 2 * π * lam * c ≤ 0 ∧ t + 2 * π * lam * Nd ≤ 0)) :
    ∀ u ∈ Set.Icc c Nd, min |t + 2 * π * lam * c| |t + 2 * π * lam * Nd|
      ≤ |t + 2 * π * lam * u| := by
  intro u hu
  obtain ⟨hb1, hb2⟩ := affine_between_ps (2 * π * lam) t c Nd u hcN hu.1 hu.2
  have e1 : 2 * π * lam * c + t = t + 2 * π * lam * c := by ring
  have e2 : 2 * π * lam * Nd + t = t + 2 * π * lam * Nd := by ring
  have e3 : 2 * π * lam * u + t = t + 2 * π * lam * u := by ring
  rw [e1, e2, e3] at hb1 hb2
  rcases hP with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hu0 : 0 ≤ t + 2 * π * lam * u := le_trans (le_min h1 h2) hb1
    rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg hu0]
    exact hb1
  · have hu0 : t + 2 * π * lam * u ≤ 0 := le_trans hb2 (max_le h1 h2)
    rw [abs_of_nonpos h1, abs_of_nonpos h2, abs_of_nonpos hu0]
    have hmin : min (-(t + 2 * π * lam * c)) (-(t + 2 * π * lam * Nd))
        = -(max (t + 2 * π * lam * c) (t + 2 * π * lam * Nd)) := by
      rcases le_total (t + 2 * π * lam * c) (t + 2 * π * lam * Nd) with h | h
      · rw [max_eq_right h, min_eq_right (by linarith)]
      · rw [max_eq_left h, min_eq_left (by linarith)]
    rw [hmin]
    linarith


private lemma sInf_abs_affine_ps (c Nd lam t : ℝ) (hcN : c ≤ Nd) :
    sInf ((fun u => |t + 2 * π * lam * u|) '' Set.Icc c Nd)
      = if ((0 ≤ t + 2 * π * lam * c ∧ 0 ≤ t + 2 * π * lam * Nd) ∨
            (t + 2 * π * lam * c ≤ 0 ∧ t + 2 * π * lam * Nd ≤ 0))
        then min |t + 2 * π * lam * c| |t + 2 * π * lam * Nd| else 0 := by
  have hbdd : BddBelow ((fun u => |t + 2 * π * lam * u|) '' Set.Icc c Nd) :=
    ⟨0, by rintro _ ⟨u, _, rfl⟩; exact abs_nonneg _⟩
  have hne : ((fun u => |t + 2 * π * lam * u|) '' Set.Icc c Nd).Nonempty :=
    ⟨_, ⟨c, ⟨le_rfl, hcN⟩, rfl⟩⟩
  have hmem : ∀ u ∈ Set.Icc c Nd,
      sInf ((fun u => |t + 2 * π * lam * u|) '' Set.Icc c Nd) ≤ |t + 2 * π * lam * u| :=
    fun u hu => csInf_le hbdd ⟨u, hu, rfl⟩
  by_cases hP : (0 ≤ t + 2 * π * lam * c ∧ 0 ≤ t + 2 * π * lam * Nd) ∨
      (t + 2 * π * lam * c ≤ 0 ∧ t + 2 * π * lam * Nd ≤ 0)
  · rw [if_pos hP]
    refine le_antisymm (le_min (hmem c ⟨le_rfl, hcN⟩) (hmem Nd ⟨hcN, le_rfl⟩)) ?_
    exact le_csInf hne (by rintro _ ⟨u, hu, rfl⟩; exact aff_sign_ps c Nd t lam hcN hP u hu)
  · rw [if_neg hP]
    have hzero : ∃ u ∈ Set.Icc c Nd, t + 2 * π * lam * u = 0 := by
      have h1 : ¬ (0 ≤ t + 2 * π * lam * c ∧ 0 ≤ t + 2 * π * lam * Nd) := fun h => hP (Or.inl h)
      have h2 : ¬ (t + 2 * π * lam * c ≤ 0 ∧ t + 2 * π * lam * Nd ≤ 0) := fun h => hP (Or.inr h)
      push_neg at h1 h2
      have hcases : (t + 2 * π * lam * c ≤ 0 ∧ 0 ≤ t + 2 * π * lam * Nd) ∨
          (0 ≤ t + 2 * π * lam * c ∧ t + 2 * π * lam * Nd ≤ 0) := by
        rcases le_total 0 (t + 2 * π * lam * c) with hc | hc
        · exact Or.inr ⟨hc, le_of_lt (h1 hc)⟩
        · exact Or.inl ⟨hc, le_of_lt (h2 hc)⟩
      have hcont : ContinuousOn (fun u : ℝ => t + 2 * π * lam * u) (Set.Icc c Nd) := by fun_prop
      rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hsub := intermediate_value_Icc hcN (f := fun u : ℝ => t + 2 * π * lam * u) hcont
        have hmem0 : (0 : ℝ) ∈ Set.Icc ((fun u : ℝ => t + 2 * π * lam * u) c)
            ((fun u : ℝ => t + 2 * π * lam * u) Nd) := ⟨ha, hb⟩
        obtain ⟨u, hu, hfu⟩ := hsub hmem0
        exact ⟨u, hu, hfu⟩
      · have hsub := intermediate_value_Icc' hcN (f := fun u : ℝ => t + 2 * π * lam * u) hcont
        have hmem0 : (0 : ℝ) ∈ Set.Icc ((fun u : ℝ => t + 2 * π * lam * u) Nd)
            ((fun u : ℝ => t + 2 * π * lam * u) c) := ⟨hb, ha⟩
        obtain ⟨u, hu, hfu⟩ := hsub hmem0
        exact ⟨u, hu, hfu⟩
    refine le_antisymm ?_ (Real.sInf_nonneg (by rintro _ ⟨u, _, rfl⟩; exact abs_nonneg _))
    obtain ⟨u, hu, hfu⟩ := hzero
    have := hmem u hu
    rw [hfu, abs_zero] at this
    exact this


private lemma wt38_formula_ps (N : ℕ) (A lam t : ℝ) (hA : 0 ≤ A) :
    wt38 N A lam t
      = if ((0 ≤ t + 2 * π * lam * ((N : ℝ) - A) ∧ 0 ≤ t + 2 * π * lam * (N : ℝ)) ∨
            (t + 2 * π * lam * ((N : ℝ) - A) ≤ 0 ∧ t + 2 * π * lam * (N : ℝ) ≤ 0))
        then (if t + 2 * π * lam * ((N : ℝ) - A) = 0 ∨ t + 2 * π * lam * (N : ℝ) = 0 then A
          else min A ((N : ℝ) / min |t + 2 * π * lam * ((N : ℝ) - A)|
            |t + 2 * π * lam * (N : ℝ)|))
        else A := by
  have hcN : (N : ℝ) - A ≤ (N : ℝ) := by linarith
  unfold wt38
  simp only
  have hs : sInf ((fun u => |t + 2 * π * lam * u|) '' Set.Icc ((N : ℝ) - A) ↑N)
      = if ((0 ≤ t + 2 * π * lam * ((N : ℝ) - A) ∧ 0 ≤ t + 2 * π * lam * (N : ℝ)) ∨
            (t + 2 * π * lam * ((N : ℝ) - A) ≤ 0 ∧ t + 2 * π * lam * (N : ℝ) ≤ 0))
        then min |t + 2 * π * lam * ((N : ℝ) - A)| |t + 2 * π * lam * (N : ℝ)| else 0 :=
    sInf_abs_affine_ps ((N : ℝ) - A) (N : ℝ) lam t hcN
  by_cases hP : (0 ≤ t + 2 * π * lam * ((N : ℝ) - A) ∧ 0 ≤ t + 2 * π * lam * (N : ℝ)) ∨
      (t + 2 * π * lam * ((N : ℝ) - A) ≤ 0 ∧ t + 2 * π * lam * (N : ℝ) ≤ 0)
  · rw [hs, if_pos hP, if_pos hP]
    by_cases hz : min |t + 2 * π * lam * ((N : ℝ) - A)| |t + 2 * π * lam * (N : ℝ)| = 0
    · have hzc : t + 2 * π * lam * ((N : ℝ) - A) = 0 ∨ t + 2 * π * lam * (N : ℝ) = 0 := by
        rcases le_total |t + 2 * π * lam * ((N : ℝ) - A)| |t + 2 * π * lam * (N : ℝ)| with h | h
        · rw [min_eq_left h, abs_eq_zero] at hz
          exact Or.inl hz
        · rw [min_eq_right h, abs_eq_zero] at hz
          exact Or.inr hz
      rw [if_pos hz, if_pos hzc]
    · rw [if_neg hz, if_neg (by
        rintro (h | h)
        · exact hz (by rw [h, abs_zero, min_eq_left (abs_nonneg _)])
        · exact hz (by rw [h, abs_zero, min_eq_right (abs_nonneg _)]))]
  · rw [hs, if_neg hP, if_neg hP]
    simp


private lemma wt38_measurable_ps (N : ℕ) (A lam : ℝ) (hA : 0 ≤ A) :
    Measurable fun t : ℝ => wt38 N A lam t := by
  have hform : (fun t : ℝ => wt38 N A lam t) = fun t : ℝ =>
      if ((0 ≤ t + 2 * π * lam * ((N : ℝ) - A) ∧ 0 ≤ t + 2 * π * lam * (N : ℝ)) ∨
            (t + 2 * π * lam * ((N : ℝ) - A) ≤ 0 ∧ t + 2 * π * lam * (N : ℝ) ≤ 0))
        then (if t + 2 * π * lam * ((N : ℝ) - A) = 0 ∨ t + 2 * π * lam * (N : ℝ) = 0 then A
          else min A ((N : ℝ) / min |t + 2 * π * lam * ((N : ℝ) - A)|
            |t + 2 * π * lam * (N : ℝ)|))
        else A := funext (wt38_formula_ps N A lam · hA)
  rw [hform]
  have h1 : Measurable fun t : ℝ => t + 2 * π * lam * ((N : ℝ) - A) := by fun_prop
  have h2 : Measurable fun t : ℝ => t + 2 * π * lam * (N : ℝ) := by fun_prop
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_le measurable_const h1 |>.inter (measurableSet_le measurable_const h2)) |>
      MeasurableSet.union <| measurableSet_le h1 measurable_const |>.inter
        (measurableSet_le h2 measurable_const)
  · refine Measurable.ite ?_ measurable_const ?_
    · exact (measurableSet_eq_fun h1 measurable_const).union
        (measurableSet_eq_fun h2 measurable_const)
    · fun_prop

end wtfacts

open MeasureTheory intervalIntegral




private theorem innerBound_leaf_ps (h1 : Lemma1) : (  ∃ K N₀ : ℝ, 0 < K ∧ ∀ (N : ℕ) (A lam T : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q)
    (Nv : Fin 20 → ℝ), N₀ ≤ N → 1 ≤ A → A ≤ (N : ℝ) ^ (2 / 3 : ℝ) → 1 ≤ T →
    ‖∫ u in ((N : ℝ) - A)..N, deriv (fun v => (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((v : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I)))) u * ee (lam * u)‖
      ≤ K * (N : ℝ) ^ (-(1 / 2) : ℝ) *
        ∫ t in Set.Icc (-T) T, wt38 N A lam t * ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖

 ) := by
  refine ⟨max 4 (16 * π * max h1.choose 0), 64, by positivity, ?_⟩
  intro N A lam T q χ Nv hN hA1 hA2 hT
  classical
  have hNat : (2 : ℕ) ≤ N := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast h2
  have h8 : 8 ≤ N := by
    have h8' : (8 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast h8'
  have h64 : 64 ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hAhalf : A ≤ (N : ℝ) / 2 := le_trans hA2 (rpow_two_thirds_le_half_ps h8)
  have hcpos : (0 : ℝ) < (N : ℝ) - A := by linarith
  have hcN : (N : ℝ) - A ≤ (N : ℝ) := by linarith
  have hA0 : (0 : ℝ) ≤ A := by linarith
  have hFF : ∀ t : ℝ, (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) = (1 / 2 + (t : ℂ) * Complex.I) := by
    intro t
    push_cast
    ring
  set K2 : ℝ := max 4 (16 * π * max h1.choose 0) with hK2def
  have hK2nn : (0 : ℝ) ≤ K2 :=
    le_trans (by norm_num : (0:ℝ) ≤ 4) (le_max_left 4 (16 * π * max h1.choose 0))
  -- the derivative of `` in `u`
  have hderiv : ∀ u ∈ Set.Icc ((N : ℝ) - A) (N : ℝ),
      deriv (fun v : ℝ => (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1/2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((v : ℝ)) : ℂ) ^ (((((1/2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1/2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1/2) : ℝ)) : ℂ) + t * Complex.I)))) u
        = (1/(2*π) : ℂ) * ∫ t in (-T)..T,
            Fprod Nv χ (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
              ((u : ℂ) ^ ((((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)) := by
    intro u hu
    have hu2 : ((N : ℝ) - A)/2 < u := by linarith [hu.1]
    exact (vline_ps_hasDerivAt Nv χ N A T hNat hA1 hA2 hu2).deriv
  -- step A: differentiate and move `ee` inside the `t`-integral
  have stepA : ∫ u in ((N : ℝ) - A)..(N : ℝ),
        deriv (fun v : ℝ => (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1/2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((v : ℝ)) : ℂ) ^ (((((1/2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1/2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1/2) : ℝ)) : ℂ) + t * Complex.I)))) u * ee (lam * u)
      = (1/(2*π) : ℂ) * ∫ u in ((N : ℝ) - A)..(N : ℝ), ∫ t in (-T)..T,
          Fprod Nv χ (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            ((u : ℂ) ^ ((((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)) * ee (lam * u) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hcN, Set.mem_Icc] at hu
    rw [hderiv u hu, intervalIntegral.integral_mul_const]
    ring
  -- continuity of the two-variable integrand on the compact box
  have hcont : ContinuousOn (Function.uncurry fun u t : ℝ =>
      Fprod Nv χ (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        ((u : ℂ) ^ ((((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)) * ee (lam * u))
      (Set.Icc ((N : ℝ) - A) (N : ℝ) ×ˢ Set.Icc (-T) T) := by
    have hF : Continuous fun p : ℝ × ℝ =>
        Fprod Nv χ (((1/2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) :=
      (Fprod_continuous_ps Nv χ).comp (by fun_prop)
    have hcp : ContinuousOn (fun p : ℝ × ℝ =>
        (p.1 : ℂ) ^ ((((1/2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) - 1))
        (Set.Icc ((N : ℝ) - A) (N : ℝ) ×ˢ Set.Icc (-T) T) := by
      refine ContinuousOn.cpow (by fun_prop) (by fun_prop) ?_
      rintro ⟨u, t⟩ ⟨hu, ht⟩
      exact Complex.ofReal_mem_slitPlane.mpr (lt_of_lt_of_le hcpos hu.1)
    have hee : Continuous fun p : ℝ × ℝ => ee (lam * p.1) :=
      (continuous_ee_ps lam).comp (by fun_prop)
    exact ((hF.continuousOn.mul hcp).mul hee.continuousOn).congr (by intro p hp; rfl)
  -- Fubini
  have stepB : ∫ u in ((N : ℝ) - A)..(N : ℝ), ∫ t in (-T)..T,
        Fprod Nv χ (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          ((u : ℂ) ^ ((((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)) * ee (lam * u)
      = ∫ t in (-T)..T, ∫ u in ((N : ℝ) - A)..(N : ℝ),
          Fprod Nv χ (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            ((u : ℂ) ^ ((((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)) * ee (lam * u) := by
    refine MeasureTheory.intervalIntegral_intervalIntegral_swap ?_
    have hbox : MeasureTheory.IntegrableOn (Function.uncurry fun u t : ℝ =>
        Fprod Nv χ (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          ((u : ℂ) ^ ((((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)) * ee (lam * u))
        (Set.Icc ((N : ℝ) - A) (N : ℝ) ×ˢ Set.Icc (-T) T) :=
      hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    refine hbox.mono_set ?_
    refine Set.prod_mono ?_ ?_
    · rw [Set.uIoc_of_le hcN]; exact Set.Ioc_subset_Icc_self
    · rw [Set.uIoc_of_le (by linarith : (-T:ℝ) ≤ T)]; exact Set.Ioc_subset_Icc_self
  -- factor out the `t`-independent constant
  have stepC : ∀ t : ℝ, ∫ u in ((N : ℝ) - A)..(N : ℝ),
        Fprod Nv χ (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          ((u : ℂ) ^ ((((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)) * ee (lam * u)
      = Fprod Nv χ (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        ∫ u in ((N : ℝ) - A)..(N : ℝ),
          (u : ℂ) ^ ((((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1) * ee (lam * u) := by
    intro t
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    ring
  -- the pointwise bound from Lemma 1
  have hpointwise : ∀ t : ℝ,
      ‖∫ u in ((N : ℝ) - A)..(N : ℝ),
        (u : ℂ) ^ ((((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1) * ee (lam * u)‖
      ≤ K2 * (N : ℝ) ^ (-(1/2) : ℝ) * wt38 N A lam t := by
    intro t
    have hp := inner_u_bound_ps ⟨h1.choose, h1.choose_spec⟩ N A lam t h64 hA1 hA2
    rw [hK2def]
    exact hp
  have hpoint : ∀ t : ℝ, ‖∫ u in ((N : ℝ) - A)..(N : ℝ),
        Fprod Nv χ (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          ((u : ℂ) ^ ((((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)) * ee (lam * u)‖
      ≤ ‖Fprod Nv χ (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
        (K2 * (N : ℝ) ^ (-(1/2) : ℝ) * wt38 N A lam t) := by
    intro t
    rw [stepC t, norm_mul]
    exact mul_le_mul_of_nonneg_left (hpointwise t) (norm_nonneg _)
  -- integrability of the majorant
  have hFcont : Continuous fun t : ℝ => Fprod Nv χ (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    simpa using Fprod_continuous_ps Nv χ
  have hwt_meas : Measurable fun t : ℝ => wt38 N A lam t := wt38_measurable_ps N A lam hA0
  have hg_int : MeasureTheory.IntegrableOn (fun t : ℝ =>
      ‖Fprod Nv χ (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
        (K2 * (N : ℝ) ^ (-(1/2) : ℝ) * A)) (Set.Icc (-T) T) := by
    have hc : Continuous fun t : ℝ =>
        ‖Fprod Nv χ (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
          (K2 * (N : ℝ) ^ (-(1/2) : ℝ) * A) := hFcont.norm.mul continuous_const
    exact hc.continuousOn.integrableOn_compact isCompact_Icc
  have hh_int : MeasureTheory.IntegrableOn (fun t : ℝ =>
      ‖Fprod Nv χ (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
        (K2 * (N : ℝ) ^ (-(1/2) : ℝ) * wt38 N A lam t)) (Set.Ioc (-T) T) := by
    refine MeasureTheory.Integrable.mono' (hg_int.mono_set Set.Ioc_subset_Icc_self) ?_ ?_
    · exact (hFcont.norm.measurable.mul (hwt_meas.const_mul
        (K2 * (N : ℝ) ^ (-(1/2) : ℝ)))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun t => ?_
      have hwt0 : (0 : ℝ) ≤ wt38 N A lam t := wt38_nonneg_ps N A lam t hA0
      have hwtA : wt38 N A lam t ≤ A := wt38_le_A_ps N A lam t
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine mul_le_mul_of_nonneg_left hwtA ?_
      exact mul_nonneg hK2nn (Real.rpow_nonneg (le_of_lt hNpos) _)
  -- integrate the pointwise bound
  have hG_bound : ∫ t in (-T)..T, ‖∫ u in ((N : ℝ) - A)..(N : ℝ),
        Fprod Nv χ (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          ((u : ℂ) ^ ((((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)) * ee (lam * u)‖
      ≤ ∫ t in (-T)..T, ‖Fprod Nv χ (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
          (K2 * (N : ℝ) ^ (-(1/2) : ℝ) * wt38 N A lam t) := by
    rw [intervalIntegral.integral_of_le (by linarith : (-T:ℝ) ≤ T),
      intervalIntegral.integral_of_le (by linarith : (-T:ℝ) ≤ T)]
    exact MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => norm_nonneg _)
      hh_int (Filter.Eventually.of_forall fun t => hpoint t)
  -- the constant bookkeeping for the `t`-integral
  have hfr : (∫ t in (-T)..T, ‖Fprod Nv χ (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
        (K2 * (N : ℝ) ^ (-(1/2) : ℝ) * wt38 N A lam t))
      = K2 * (N : ℝ) ^ (-(1/2) : ℝ) * ∫ t in (-T)..T,
          wt38 N A lam t * ‖Fprod Nv χ (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  have hJ : (0 : ℝ) ≤ ∫ t in Set.Icc (-T) T,
      wt38 N A lam t * ‖Fprod Nv χ (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
    MeasureTheory.setIntegral_nonneg measurableSet_Icc (fun t _ => by
      have := wt38_nonneg_ps N A lam t hA0
      positivity)
  calc ‖∫ u in ((N : ℝ) - A)..(N : ℝ),
        deriv (fun v : ℝ => (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1/2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((v : ℝ)) : ℂ) ^ (((((1/2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1/2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1/2) : ℝ)) : ℂ) + t * Complex.I)))) u * ee (lam * u)‖
      = ‖(1/(2*π) : ℂ) * ∫ t in (-T)..T, ∫ u in ((N : ℝ) - A)..(N : ℝ),
          Fprod Nv χ (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            ((u : ℂ) ^ ((((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)) * ee (lam * u)‖ := by
        rw [stepA, stepB]
    _ = (1/(2*π)) * ‖∫ t in (-T)..T, ∫ u in ((N : ℝ) - A)..(N : ℝ),
          Fprod Nv χ (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            ((u : ℂ) ^ ((((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)) * ee (lam * u)‖ := by
        rw [norm_mul]
        have hc : ‖(1/(2*(π:ℂ)))‖ = 1/(2*π) := by
          rw [show (1/(2*(π:ℂ))) = ((1/(2*π) : ℝ) : ℂ) by push_cast; ring]
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rw [hc]
    _ ≤ (1/(2*π)) * ∫ t in (-T)..T, ‖∫ u in ((N : ℝ) - A)..(N : ℝ),
          Fprod Nv χ (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            ((u : ℂ) ^ ((((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)) * ee (lam * u)‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact intervalIntegral.norm_integral_le_integral_norm (by linarith : (-T:ℝ) ≤ T)
    _ ≤ (1/(2*π)) * ∫ t in (-T)..T, ‖Fprod Nv χ (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
          (K2 * (N : ℝ) ^ (-(1/2) : ℝ) * wt38 N A lam t) :=
        mul_le_mul_of_nonneg_left hG_bound (by positivity)
    _ ≤ K2 * (N : ℝ) ^ (-(1/2) : ℝ) * ∫ t in Set.Icc (-T) T,
          wt38 N A lam t * ‖Fprod Nv χ (1 / 2 + (t : ℂ) * Complex.I)‖ := by
        have hstep : (1/(2*π)) * (∫ t in (-T)..T,
              ‖Fprod Nv χ (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
                (K2 * (N : ℝ) ^ (-(1/2) : ℝ) * wt38 N A lam t))
            ≤ K2 * (N : ℝ) ^ (-(1/2) : ℝ) * ∫ t in Set.Icc (-T) T,
              wt38 N A lam t * ‖Fprod Nv χ (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
          rw [hfr, intervalIntegral.integral_of_le (by linarith : (-T:ℝ) ≤ T),
            ← MeasureTheory.integral_Icc_eq_integral_Ioc]
          have hX : (0 : ℝ) ≤ K2 * (N : ℝ) ^ (-(1/2) : ℝ) * ∫ t in Set.Icc (-T) T,
              wt38 N A lam t * ‖Fprod Nv χ (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
            mul_nonneg (mul_nonneg hK2nn (Real.rpow_nonneg (le_of_lt hNpos) _)) hJ
          have ha1 : (1/(2*π) : ℝ) ≤ 1 := by
            rw [div_le_one (by positivity)]
            nlinarith [Real.pi_gt_three]
          calc (1/(2*π) : ℝ) * (K2 * (N : ℝ) ^ (-(1/2) : ℝ) * ∫ t in Set.Icc (-T) T,
                wt38 N A lam t * ‖Fprod Nv χ (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
              ≤ 1 * (K2 * (N : ℝ) ^ (-(1/2) : ℝ) * ∫ t in Set.Icc (-T) T,
                wt38 N A lam t * ‖Fprod Nv χ (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) :=
                mul_le_mul_of_nonneg_right ha1 hX
            _ = K2 * (N : ℝ) ^ (-(1/2) : ℝ) * ∫ t in Set.Icc (-T) T,
                wt38 N A lam t * ‖Fprod Nv χ (((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
                ring
        simp only [← hFF]
        exact hstep


private theorem partialSum_of_approx_ps (hA : (  ∃ N₀ : ℝ, ∀ (N : ℕ) (A lam T : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q)
    (κ : Type) (ι : Finset κ) (Nf : κ → Fin 20 → ℝ) (c : κ → ℂ) (E : ℝ),
    N₀ ≤ N → 1 ≤ A → A ≤ (N : ℝ) ^ (2 / 3 : ℝ) → 1 ≤ T →
    (∀ u : ℝ, (N : ℝ) - A ≤ u → u ≤ N →
      ‖(  ∑ n ∈ (Finset.Icc 1 ⌊((u : ℝ))⌋₊).filter (fun n : ℕ => ((N) : ℝ) - ((A : ℝ)) < n), (Λ n : ℂ) * (χ) n) - ∑ i ∈ ι, c i * (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod ((Nf i)) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((u : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I)))‖ ≤ E) →
    ‖Schi χ lam N A - ∑ i ∈ ι, c i * ∫ u in ((N : ℝ) - A)..N,
        deriv (fun v => (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod ((Nf i)) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((v : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I)))) u * ee (lam * u)‖
      ≤ (1 + 2 * π * |lam| * A) * E)) (hB : Lemma1 → (  ∃ K N₀ : ℝ, 0 < K ∧ ∀ (N : ℕ) (A lam T : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q)
    (Nv : Fin 20 → ℝ), N₀ ≤ N → 1 ≤ A → A ≤ (N : ℝ) ^ (2 / 3 : ℝ) → 1 ≤ T →
    ‖∫ u in ((N : ℝ) - A)..N, deriv (fun v => (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((v : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I)))) u * ee (lam * u)‖
      ≤ K * (N : ℝ) ^ (-(1 / 2) : ℝ) *
        ∫ t in Set.Icc (-T) T, wt38 N A lam t * ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖

 ))
    (h1 : Lemma1) : (  ∃ K N₀ : ℝ, 0 < K ∧ ∀ (N : ℕ) (A lam T : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q)
    (κ : Type) (ι : Finset κ) (Nf : κ → Fin 20 → ℝ) (c : κ → ℂ) (E : ℝ),
    N₀ ≤ N → 1 ≤ A → A ≤ (N : ℝ) ^ (2 / 3 : ℝ) → 1 ≤ T →
    (∀ u : ℝ, (N : ℝ) - A ≤ u → u ≤ N →
      ‖(  ∑ n ∈ (Finset.Icc 1 ⌊((u : ℝ))⌋₊).filter (fun n : ℕ => ((N) : ℝ) - ((A : ℝ)) < n), (Λ n : ℂ) * (χ) n) - ∑ i ∈ ι, c i * (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod ((Nf i)) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((u : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I)))‖ ≤ E) →
    ‖Schi χ lam N A‖ ≤ K * (N : ℝ) ^ (-(1 / 2) : ℝ) * (∑ i ∈ ι, ‖c i‖ *
        ∫ t in Set.Icc (-T) T, wt38 N A lam t * ‖Fprod (Nf i) χ (1 / 2 + t * Complex.I)‖)
      + (1 + 2 * π * |lam| * A) * E) := by
  obtain ⟨N₁, hA⟩ := hA
  obtain ⟨K, N₂, hK, hB⟩ := hB h1
  refine ⟨K, max N₁ N₂, hK, ?_⟩
  intro N A lam T q χ κ ι Nf c E hN hA1 hA2 hT hE
  have hab := hA N A lam T q χ κ ι Nf c E (le_trans (le_max_left _ _) hN) hA1 hA2 hT hE
  have hin := fun i => hB N A lam T q χ (Nf i) (le_trans (le_max_right _ _) hN) hA1 hA2 hT
  set I := fun i => ∫ u in ((N : ℝ) - A)..N,
    deriv (fun v => (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod ((Nf i)) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((v : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I)))) u * ee (lam * u) with hI
  set J := fun i => ∫ t in Set.Icc (-T) T, wt38 N A lam t * ‖Fprod (Nf i) χ (1 / 2 + t * Complex.I)‖
    with hJ
  have hS : ‖∑ i ∈ ι, c i * I i‖ ≤ ∑ i ∈ ι, ‖c i‖ * (K * (N : ℝ) ^ (-(1 / 2) : ℝ) * J i) := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hin i) (norm_nonneg _)
  have htri : ‖Schi χ lam N A‖ ≤ ‖∑ i ∈ ι, c i * I i‖ + (1 + 2 * π * |lam| * A) * E := by
    have := norm_le_insert' (Schi χ lam N A) (∑ i ∈ ι, c i * I i)
    have := norm_sub_rev (Schi χ lam N A) (∑ i ∈ ι, c i * I i)
    have h3 := norm_sub_norm_le (Schi χ lam N A) (∑ i ∈ ι, c i * I i)
    linarith
  calc ‖Schi χ lam N A‖ ≤ ‖∑ i ∈ ι, c i * I i‖ + (1 + 2 * π * |lam| * A) * E := htri
    _ ≤ ∑ i ∈ ι, ‖c i‖ * (K * (N : ℝ) ^ (-(1 / 2) : ℝ) * J i)
          + (1 + 2 * π * |lam| * A) * E := by linarith
    _ = K * (N : ℝ) ^ (-(1 / 2) : ℝ) * (∑ i ∈ ι, ‖c i‖ * J i)
          + (1 + 2 * π * |lam| * A) * E := by
        rw [Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring


private theorem partialSum_of_parts_ps (hS : (  ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ A → A ≤ N →
    IntervalIntegrable (fun u => (  ∑ n ∈ (Finset.Icc 1 ⌊((u : ℝ))⌋₊).filter (fun n : ℕ => ((N) : ℝ) - ((A : ℝ)) < n), (Λ n : ℂ) * (χ) n) * (2 * π * Complex.I * lam * ee (lam * u)))
      MeasureTheory.volume ((N : ℝ) - A) N ∧
    Schi χ lam N A = (  ∑ n ∈ (Finset.Icc 1 ⌊((N : ℝ))⌋₊).filter (fun n : ℕ => ((N) : ℝ) - ((A : ℝ)) < n), (Λ n : ℂ) * (χ) n) * ee (lam * N)
      - ∫ u in ((N : ℝ) - A)..N, (  ∑ n ∈ (Finset.Icc 1 ⌊((u : ℝ))⌋₊).filter (fun n : ℕ => ((N) : ℝ) - ((A : ℝ)) < n), (Λ n : ℂ) * (χ) n) * (2 * π * Complex.I * lam * ee (lam * u)))) (hBP : (  ∃ N₀ : ℝ, ∀ (N : ℕ) (A lam T : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q)
    (Nv : Fin 20 → ℝ), N₀ ≤ N → 1 ≤ A → A ≤ (N : ℝ) ^ (2 / 3 : ℝ) → 1 ≤ T →
    IntervalIntegrable (fun u => (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((u : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))) *
        (2 * π * Complex.I * lam * ee (lam * u))) MeasureTheory.volume ((N : ℝ) - A) N ∧
    (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((N : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))) * ee (lam * N)
      - ∫ u in ((N : ℝ) - A)..N, (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((u : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))) *
          (2 * π * Complex.I * lam * ee (lam * u))
      = ∫ u in ((N : ℝ) - A)..N,
          deriv (fun v => (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((v : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I)))) u * ee (lam * u)))
    (hB : Lemma1 → (  ∃ K N₀ : ℝ, 0 < K ∧ ∀ (N : ℕ) (A lam T : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q)
    (Nv : Fin 20 → ℝ), N₀ ≤ N → 1 ≤ A → A ≤ (N : ℝ) ^ (2 / 3 : ℝ) → 1 ≤ T →
    ‖∫ u in ((N : ℝ) - A)..N, deriv (fun v => (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((v : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I)))) u * ee (lam * u)‖
      ≤ K * (N : ℝ) ^ (-(1 / 2) : ℝ) *
        ∫ t in Set.Icc (-T) T, wt38 N A lam t * ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖

 )) (h1 : Lemma1) : (  ∃ K N₀ : ℝ, 0 < K ∧ ∀ (N : ℕ) (A lam T : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q)
    (κ : Type) (ι : Finset κ) (Nf : κ → Fin 20 → ℝ) (c : κ → ℂ) (E : ℝ),
    N₀ ≤ N → 1 ≤ A → A ≤ (N : ℝ) ^ (2 / 3 : ℝ) → 1 ≤ T →
    (∀ u : ℝ, (N : ℝ) - A ≤ u → u ≤ N →
      ‖(  ∑ n ∈ (Finset.Icc 1 ⌊((u : ℝ))⌋₊).filter (fun n : ℕ => ((N) : ℝ) - ((A : ℝ)) < n), (Λ n : ℂ) * (χ) n) - ∑ i ∈ ι, c i * (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod ((Nf i)) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((u : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I)))‖ ≤ E) →
    ‖Schi χ lam N A‖ ≤ K * (N : ℝ) ^ (-(1 / 2) : ℝ) * (∑ i ∈ ι, ‖c i‖ *
        ∫ t in Set.Icc (-T) T, wt38 N A lam t * ‖Fprod (Nf i) χ (1 / 2 + t * Complex.I)‖)
      + (1 + 2 * π * |lam| * A) * E) :=
  partialSum_of_approx_ps (abelApprox_of_parts_ps hS hBP) hB h1


private theorem partialSum_lemma1_ps (h1 : Lemma1) : (  ∃ K N₀ : ℝ, 0 < K ∧ ∀ (N : ℕ) (A lam T : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q)
    (κ : Type) (ι : Finset κ) (Nf : κ → Fin 20 → ℝ) (c : κ → ℂ) (E : ℝ),
    N₀ ≤ N → 1 ≤ A → A ≤ (N : ℝ) ^ (2 / 3 : ℝ) → 1 ≤ T →
    (∀ u : ℝ, (N : ℝ) - A ≤ u → u ≤ N →
      ‖(  ∑ n ∈ (Finset.Icc 1 ⌊((u : ℝ))⌋₊).filter (fun n : ℕ => ((N) : ℝ) - ((A : ℝ)) < n), (Λ n : ℂ) * (χ) n) - ∑ i ∈ ι, c i * (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod ((Nf i)) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((u : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I)))‖ ≤ E) →
    ‖Schi χ lam N A‖ ≤ K * (N : ℝ) ^ (-(1 / 2) : ℝ) * (∑ i ∈ ι, ‖c i‖ *
        ∫ t in Set.Icc (-T) T, wt38 N A lam t * ‖Fprod (Nf i) χ (1 / 2 + t * Complex.I)‖)
      + (1 + 2 * π * |lam| * A) * E) :=
  partialSum_of_parts_ps abelSum_leaf_ps byParts_leaf_ps innerBound_leaf_ps h1

#print axioms partialSum_of_parts_ps

end




open Finset Real
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

noncomputable section




private lemma dyad_mem (x : ℝ) (n : ℕ) :
    n ∈ dyad x ↔ x < (n : ℝ) ∧ 1 ≤ n ∧ (n : ℝ) ≤ 2 * x := by
  unfold dyad
  rw [Finset.mem_filter, Finset.mem_Icc]
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp
  · rw [show (n ≤ ⌊2 * x⌋₊) ↔ (n : ℝ) ≤ 2 * x from Nat.le_floor_iff' (by omega)]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h3, h1, h2⟩
    · rintro ⟨h3, h1, h2⟩
      exact ⟨⟨h1, h2⟩, h3⟩

private lemma dyad_half : dyad (1 / 2) = {1} := by
  ext n
  rw [dyad_mem, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h4 : (n : ℝ) < 2 := by linarith
    have h5 : n < 2 := by exact_mod_cast h4
    omega
  · rintro rfl
    norm_num

private lemma grid_dy_not_used {N j : ℕ} {k : Fin 20} (h : ¬ (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (j) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (j)))) :
    (  haveI := Classical.dec ((  ((k)).val = 0 ∨ (1 ≤ ((k)).val ∧ ((k)).val ≤ ((j)) - 1) ∨ (10 ≤ ((k)).val ∧ ((k)).val ≤ 9 + ((j)))))
  haveI := Classical.decEq ℝ
  if (  ((k)).val = 0 ∨ (1 ≤ ((k)).val ∧ ((k)).val ≤ ((j)) - 1) ∨ (10 ≤ ((k)).val ∧ ((k)).val ≤ 9 + ((j)))) then
    (if 10 ≤ (k).val then
      (Finset.range (Nat.log 2 (N) + 2)).image
        (fun m : ℕ => ((N) : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1))
    else (Finset.range (Nat.log 2 (N) + 2)).image (fun m : ℕ => (2 : ℝ) ^ m / 2))
  else {1 / 2}) = {1 / 2} := by
  rw [if_neg h]

private lemma grid_dy_used_mu {N j : ℕ} {k : Fin 20} (h : (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (j) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (j)))) (h10 : 10 ≤ k.val) :
    (  haveI := Classical.dec ((  ((k)).val = 0 ∨ (1 ≤ ((k)).val ∧ ((k)).val ≤ ((j)) - 1) ∨ (10 ≤ ((k)).val ∧ ((k)).val ≤ 9 + ((j)))))
  haveI := Classical.decEq ℝ
  if (  ((k)).val = 0 ∨ (1 ≤ ((k)).val ∧ ((k)).val ≤ ((j)) - 1) ∨ (10 ≤ ((k)).val ∧ ((k)).val ≤ 9 + ((j)))) then
    (if 10 ≤ (k).val then
      (Finset.range (Nat.log 2 (N) + 2)).image
        (fun m : ℕ => ((N) : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1))
    else (Finset.range (Nat.log 2 (N) + 2)).image (fun m : ℕ => (2 : ℝ) ^ m / 2))
  else {1 / 2}) = (Finset.range (Nat.log 2 N + 2)).image
      (fun m : ℕ => (N : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1)) := by
  rw [if_pos h, if_pos h10]

private lemma grid_dy_used_log {N j : ℕ} {k : Fin 20} (h : (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (j) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (j)))) (h10 : ¬ 10 ≤ k.val) :
    (  haveI := Classical.dec ((  ((k)).val = 0 ∨ (1 ≤ ((k)).val ∧ ((k)).val ≤ ((j)) - 1) ∨ (10 ≤ ((k)).val ∧ ((k)).val ≤ 9 + ((j)))))
  haveI := Classical.decEq ℝ
  if (  ((k)).val = 0 ∨ (1 ≤ ((k)).val ∧ ((k)).val ≤ ((j)) - 1) ∨ (10 ≤ ((k)).val ∧ ((k)).val ≤ 9 + ((j)))) then
    (if 10 ≤ (k).val then
      (Finset.range (Nat.log 2 (N) + 2)).image
        (fun m : ℕ => ((N) : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1))
    else (Finset.range (Nat.log 2 (N) + 2)).image (fun m : ℕ => (2 : ℝ) ^ m / 2))
  else {1 / 2}) = (Finset.range (Nat.log 2 N + 2)).image (fun m : ℕ => (2 : ℝ) ^ m / 2) := by
  rw [if_pos h, if_neg h10]




open Finset Real


private lemma log_grid_exists {N x : ℕ} (hx : 1 ≤ x) (hxN : x ≤ N) :
    ∃ m ∈ Finset.range (Nat.log 2 N + 2), (2 : ℝ) ^ m / 2 < (x : ℝ) ∧ (x : ℝ) ≤ (2 : ℝ) ^ m := by
  have hxpos : (0 : ℝ) < x := by exact_mod_cast hx
  have hxne : x ≠ 0 := by omega
  have hLx : ((2 : ℝ) ^ Nat.log 2 x) ≤ (x : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hxne
  have hLx' : x < 2 ^ (Nat.log 2 x).succ := Nat.lt_pow_succ_log_self (by norm_num) x
  have hcast : (x : ℝ) < (2 : ℝ) ^ Nat.log 2 x * 2 := by
    have h1 : (x : ℝ) < (2 : ℝ) ^ (Nat.log 2 x).succ := by exact_mod_cast hLx'
    have h2 : ((2 : ℝ) ^ (Nat.log 2 x).succ) = (2 : ℝ) ^ Nat.log 2 x * 2 := by rw [pow_succ]
    rw [h2] at h1
    exact h1
  have hmN : Nat.log 2 x ≤ Nat.log 2 N := Nat.log_mono_right (b := 2) hxN
  by_cases h : (2 : ℝ) ^ Nat.log 2 x = (x : ℝ)
  · refine ⟨Nat.log 2 x, ?_, ?_, ?_⟩
    · simp only [Finset.mem_range]; omega
    · rw [h]; linarith
    · rw [h]
  · refine ⟨Nat.log 2 x + 1, ?_, ?_, ?_⟩
    · simp only [Finset.mem_range]; omega
    · have hlt : (2 : ℝ) ^ Nat.log 2 x < (x : ℝ) := lt_of_le_of_ne hLx h
      have : ((2 : ℝ) ^ (Nat.log 2 x + 1)) / 2 = (2 : ℝ) ^ Nat.log 2 x := by
        rw [pow_succ]; ring
      rw [this]; exact hlt
    · have h2 : ((2 : ℝ) ^ (Nat.log 2 x + 1)) = (2 : ℝ) ^ Nat.log 2 x * 2 := by rw [pow_succ]
      rw [h2]; linarith


private lemma pow2_le {a b : ℕ} (hab : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  pow_le_pow_right₀ (by norm_num) hab

private lemma log_grid_unique {x : ℕ} {m m' : ℕ}
    (h1 : (2 : ℝ) ^ m / 2 < (x : ℝ)) (h2 : (x : ℝ) ≤ (2 : ℝ) ^ m)
    (h3 : (2 : ℝ) ^ m' / 2 < (x : ℝ)) (h4 : (x : ℝ) ≤ (2 : ℝ) ^ m') : m = m' := by
  rcases lt_trichotomy m m' with hlt | heq | hgt
  · exfalso
    have hle : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m' - 1) := pow2_le (by omega)
    have hsplit : (2 : ℝ) ^ m' / 2 = (2 : ℝ) ^ (m' - 1) := by
      conv_lhs => rw [show m' = (m' - 1) + 1 by omega]
      rw [pow_succ]; ring
    rw [hsplit] at h3
    linarith
  · exact heq
  · exfalso
    have hle : (2 : ℝ) ^ m' ≤ (2 : ℝ) ^ (m - 1) := pow2_le (by omega)
    have hsplit : (2 : ℝ) ^ m / 2 = (2 : ℝ) ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      rw [pow_succ]; ring
    rw [hsplit] at h1
    linarith





private lemma mu_grid_exists {N x : ℕ} (hN : 1 ≤ N) (hx : 1 ≤ x)
    (hxX : (x : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)) :
    ∃ m ∈ Finset.range (Nat.log 2 N + 2),
      (N : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1) < (x : ℝ) ∧
        (x : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) / 2 ^ m := by
  set X : ℝ := (N : ℝ) ^ (1 / 10 : ℝ) with hXdef
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNrpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hXpos : 0 < X := Real.rpow_pos_of_pos hNrpos _
  have hX1 : 1 ≤ X := Real.one_le_rpow hN1 (by norm_num)
  have hXN : X ≤ (N : ℝ) := by
    calc X ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  set K : ℕ := ⌊X / (x : ℝ)⌋₊ with hKdef
  have hXx_nonneg : (0 : ℝ) ≤ X / (x : ℝ) := by positivity
  have hKle : (K : ℝ) ≤ X / (x : ℝ) := Nat.floor_le hXx_nonneg
  have hKlt : X / (x : ℝ) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have hK1 : 1 ≤ K := by
    rw [Nat.one_le_floor_iff, le_div_iff₀ hxpos]
    linarith
  have hK0 : K ≠ 0 := by omega
  have hKx : (K : ℝ) ≤ X := le_trans hKle (div_le_self hXpos.le (by exact_mod_cast hx))
  have hKN : K ≤ N := by
    have h2 : (K : ℝ) ≤ (N : ℝ) := le_trans hKx hXN
    exact_mod_cast h2
  have hlogKN : Nat.log 2 K ≤ Nat.log 2 N := Nat.log_mono_right hKN
  refine ⟨Nat.log 2 K, ?_, ?_, ?_⟩
  · simp only [Finset.mem_range]; omega
  · have hpow : (K : ℝ) < (2 : ℝ) ^ (Nat.log 2 K + 1) := by
      have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) K
      exact_mod_cast h
    have hstep : (K : ℝ) + 1 ≤ (2 : ℝ) ^ (Nat.log 2 K + 1) := by
      have hK1' : K + 1 ≤ 2 ^ (Nat.log 2 K + 1) := by
        have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) K
        omega
      exact_mod_cast hK1'
    have hlt : X / (x : ℝ) < (2 : ℝ) ^ (Nat.log 2 K + 1) := lt_of_lt_of_le hKlt hstep
    have hmul : X < (2 : ℝ) ^ (Nat.log 2 K + 1) * (x : ℝ) := (div_lt_iff₀ hxpos).mp hlt
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  · have hpow : (2 : ℝ) ^ Nat.log 2 K ≤ (K : ℝ) := by
      have h := Nat.pow_log_le_self 2 hK0
      exact_mod_cast h
    have hle : (2 : ℝ) ^ Nat.log 2 K ≤ X / (x : ℝ) := le_trans hpow hKle
    have hmul : (2 : ℝ) ^ Nat.log 2 K * (x : ℝ) ≤ X := (le_div_iff₀ hxpos).mp hle
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)


private lemma pow2_exp_unique {Y : ℝ} {a b : ℕ}
    (h1 : (2 : ℝ) ^ a ≤ Y) (h2 : Y < (2 : ℝ) ^ (a + 1))
    (h3 : (2 : ℝ) ^ b ≤ Y) (h4 : Y < (2 : ℝ) ^ (b + 1)) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exfalso
    have hle : (2 : ℝ) ^ (a + 1) ≤ (2 : ℝ) ^ b := pow2_le (by omega)
    linarith
  · exact h
  · exfalso
    have hle : (2 : ℝ) ^ (b + 1) ≤ (2 : ℝ) ^ a := pow2_le (by omega)
    linarith


private lemma mu_grid_unique {X : ℝ} {x : ℕ} (hx : 0 < (x : ℝ)) {m m' : ℕ}
    (h1 : X / 2 ^ (m + 1) < (x : ℝ)) (h2 : (x : ℝ) ≤ X / 2 ^ m)
    (h3 : X / 2 ^ (m' + 1) < (x : ℝ)) (h4 : (x : ℝ) ≤ X / 2 ^ m') : m = m' := by
  have step : ∀ a : ℕ, X / 2 ^ (a + 1) < (x : ℝ) → (x : ℝ) ≤ X / 2 ^ a →
      (2 : ℝ) ^ a ≤ X / x ∧ X / x < (2 : ℝ) ^ (a + 1) := by
    intro a hA hB
    have hpa : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
    have hpb : (0 : ℝ) < (2 : ℝ) ^ (a + 1) := by positivity
    constructor
    · have hmul : (x : ℝ) * (2 : ℝ) ^ a ≤ X := by
        have := (le_div_iff₀ hpa).mp hB
        linarith
      have h2a : (2 : ℝ) ^ a * (x : ℝ) ≤ X := by linarith
      exact (le_div_iff₀ hx).mpr h2a
    · have hmul : X < (x : ℝ) * (2 : ℝ) ^ (a + 1) := by
        have := (div_lt_iff₀ hpb).mp hA
        linarith
      have h2a : X < (2 : ℝ) ^ (a + 1) * (x : ℝ) := by linarith
      exact (div_lt_iff₀ hx).mpr h2a
  exact pow2_exp_unique (step m h1 h2).1 (step m h1 h2).2 (step m' h3 h4).1 (step m' h3 h4).2




private lemma grid_not_used_val {N j : ℕ} {k : Fin 20} {Nv : ℝ}
    (h : Nv ∈ (  haveI := Classical.dec ((  ((k)).val = 0 ∨ (1 ≤ ((k)).val ∧ ((k)).val ≤ ((j)) - 1) ∨ (10 ≤ ((k)).val ∧ ((k)).val ≤ 9 + ((j)))))
  haveI := Classical.decEq ℝ
  if (  ((k)).val = 0 ∨ (1 ≤ ((k)).val ∧ ((k)).val ≤ ((j)) - 1) ∨ (10 ≤ ((k)).val ∧ ((k)).val ≤ 9 + ((j)))) then
    (if 10 ≤ (k).val then
      (Finset.range (Nat.log 2 (N) + 2)).image
        (fun m : ℕ => ((N) : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1))
    else (Finset.range (Nat.log 2 (N) + 2)).image (fun m : ℕ => (2 : ℝ) ^ m / 2))
  else {1 / 2})) (hu : ¬ (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (j) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (j)))) : Nv = 1 / 2 := by
  rw [grid_dy_not_used hu] at h
  simpa using h

private lemma grid_used_mu_val {N j : ℕ} {k : Fin 20} {Nv : ℝ}
    (h : Nv ∈ (  haveI := Classical.dec ((  ((k)).val = 0 ∨ (1 ≤ ((k)).val ∧ ((k)).val ≤ ((j)) - 1) ∨ (10 ≤ ((k)).val ∧ ((k)).val ≤ 9 + ((j)))))
  haveI := Classical.decEq ℝ
  if (  ((k)).val = 0 ∨ (1 ≤ ((k)).val ∧ ((k)).val ≤ ((j)) - 1) ∨ (10 ≤ ((k)).val ∧ ((k)).val ≤ 9 + ((j)))) then
    (if 10 ≤ (k).val then
      (Finset.range (Nat.log 2 (N) + 2)).image
        (fun m : ℕ => ((N) : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1))
    else (Finset.range (Nat.log 2 (N) + 2)).image (fun m : ℕ => (2 : ℝ) ^ m / 2))
  else {1 / 2})) (huse : (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (j) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (j)))) (h10 : 10 ≤ k.val) :
    ∃ m ∈ Finset.range (Nat.log 2 N + 2), Nv = (N : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1) := by
  rw [grid_dy_used_mu huse h10] at h
  obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h
  exact ⟨a, ha, hae.symm⟩

private lemma grid_used_log_val {N j : ℕ} {k : Fin 20} {Nv : ℝ}
    (h : Nv ∈ (  haveI := Classical.dec ((  ((k)).val = 0 ∨ (1 ≤ ((k)).val ∧ ((k)).val ≤ ((j)) - 1) ∨ (10 ≤ ((k)).val ∧ ((k)).val ≤ 9 + ((j)))))
  haveI := Classical.decEq ℝ
  if (  ((k)).val = 0 ∨ (1 ≤ ((k)).val ∧ ((k)).val ≤ ((j)) - 1) ∨ (10 ≤ ((k)).val ∧ ((k)).val ≤ 9 + ((j)))) then
    (if 10 ≤ (k).val then
      (Finset.range (Nat.log 2 (N) + 2)).image
        (fun m : ℕ => ((N) : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1))
    else (Finset.range (Nat.log 2 (N) + 2)).image (fun m : ℕ => (2 : ℝ) ^ m / 2))
  else {1 / 2})) (huse : (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (j) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (j)))) (h10 : ¬ 10 ≤ k.val) :
    ∃ m ∈ Finset.range (Nat.log 2 N + 2), Nv = (2 : ℝ) ^ m / 2 := by
  rw [grid_dy_used_log huse h10] at h
  obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h
  exact ⟨a, ha, hae.symm⟩


private lemma rpow_two_thirds_le_half {N : ℕ} (hN : 8 ≤ N) :
    (N : ℝ) ^ (2 / 3 : ℝ) ≤ (N : ℝ) / 2 := by
  have hNr : (0 : ℝ) < (N : ℝ) := by
    have : (0 : ℕ) < N := by omega
    exact_mod_cast this
  have h8 : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hcube : ((N : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = (N : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNr.le]
    norm_num
  have h2 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
    have h : (2 : ℝ) ^ (3 : ℕ) ≤ ((N : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) := by
      rw [hcube]
      norm_num
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h
  have hsplit : (N : ℝ) = (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add hNr]
    norm_num
  have hpos : (0 : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hNr.le _
  nlinarith

private lemma two_mul_mu_val (X : ℝ) (m : ℕ) :
    2 * (X / 2 ^ (m + 1)) = X / 2 ^ m := by
  have h : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m * 2 := by rw [pow_succ]
  rw [h]
  field_simp

private lemma two_mul_log_val (m : ℕ) : 2 * ((2 : ℝ) ^ m / 2) = (2 : ℝ) ^ m := by ring

private lemma one_le_two_pow (m : ℕ) : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)

private lemma div_mu_split (X : ℝ) (m : ℕ) :
    X / 2 ^ (m + 1) = X / 2 ^ m / 2 := by
  have h : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m * 2 := by rw [pow_succ]
  rw [h]
  field_simp


private lemma coord_exists {N j : ℕ} (hN1 : 1 ≤ N) (k : Fin 20) {x : ℕ} (hx1 : 1 ≤ x)
    (hxN : x ≤ N) (hxX : 10 ≤ k.val → (x : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ))
    (hxun : ¬ (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (j) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (j))) → x = 1) :
    ∃ Nv : ℝ, Nv ∈ (  haveI := Classical.dec ((  ((k)).val = 0 ∨ (1 ≤ ((k)).val ∧ ((k)).val ≤ ((j)) - 1) ∨ (10 ≤ ((k)).val ∧ ((k)).val ≤ 9 + ((j)))))
  haveI := Classical.decEq ℝ
  if (  ((k)).val = 0 ∨ (1 ≤ ((k)).val ∧ ((k)).val ≤ ((j)) - 1) ∨ (10 ≤ ((k)).val ∧ ((k)).val ≤ 9 + ((j)))) then
    (if 10 ≤ (k).val then
      (Finset.range (Nat.log 2 (N) + 2)).image
        (fun m : ℕ => ((N) : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1))
    else (Finset.range (Nat.log 2 (N) + 2)).image (fun m : ℕ => (2 : ℝ) ^ m / 2))
  else {1 / 2}) ∧ x ∈ dyad Nv ∧ (1 / 2 : ℝ) ≤ Nv ∧
      (10 ≤ k.val → Nv ≤ (N : ℝ) ^ (1 / 10 : ℝ) ∧
        2 * Nv ≤ (N : ℝ) ^ (1 / 10 : ℝ)) := by
  have hN1' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hX1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := Real.one_le_rpow hN1' (by norm_num)
  have hXpos : (0 : ℝ) < (N : ℝ) ^ (1 / 10 : ℝ) := by linarith
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
  by_cases huse : (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (j) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (j)))
  · by_cases h10 : 10 ≤ k.val
    · obtain ⟨m, hm, hm1, hm2⟩ := mu_grid_exists hN1 hx1 (hxX h10)
      refine ⟨(N : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1), ?_, ?_, ?_, fun _ => ⟨?_, ?_⟩⟩
      · rw [grid_dy_used_mu huse h10]
        exact Finset.mem_image.mpr ⟨m, hm, rfl⟩
      · rw [dyad_mem]
        exact ⟨hm1, hx1, by rw [two_mul_mu_val]; exact hm2⟩
      · rw [div_mu_split]
        have hx2 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) / 2 ^ m := le_trans (by exact_mod_cast hx1) hm2
        linarith
      · rw [div_mu_split]
        have hx2 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) / 2 ^ m := le_trans (by exact_mod_cast hx1) hm2
        have hle : (N : ℝ) ^ (1 / 10 : ℝ) / 2 ^ m ≤ (N : ℝ) ^ (1 / 10 : ℝ) :=
          div_le_self hXpos.le (one_le_two_pow m)
        linarith
      · rw [two_mul_mu_val]
        exact div_le_self hXpos.le (one_le_two_pow m)
    · obtain ⟨m, hm, hm1, hm2⟩ := log_grid_exists hx1 hxN
      refine ⟨(2 : ℝ) ^ m / 2, ?_, ?_, ?_, fun h => absurd h h10⟩
      · rw [grid_dy_used_log huse h10]
        exact Finset.mem_image.mpr ⟨m, hm, rfl⟩
      · rw [dyad_mem]
        exact ⟨hm1, hx1, by rw [two_mul_log_val]; exact hm2⟩
      · linarith [one_le_two_pow m]
  · have hx1' : x = 1 := hxun huse
    refine ⟨1 / 2, ?_, ?_, le_rfl, fun _ => ⟨by linarith, by linarith⟩⟩
    · rw [grid_dy_not_used huse]; simp
    · rw [hx1', dyad_half]; simp







private lemma fiber_sum {ι : Type*} (S : Finset ℕ) (T : Finset ι) (g : ι → ℕ)
    (B : ι → ℂ) (ch : ℕ → ℂ) :
    (∑ n ∈ S, ∑ i ∈ T.filter (fun i => g i = n), B i * ch n)
      = ∑ i ∈ T, (if g i ∈ S then B i * ch (g i) else 0) := by
  classical
  rw [Finset.sum_congr rfl (fun n _ =>
    Finset.sum_filter (s := T) (p := fun i => g i = n) (f := fun i => B i * ch n))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hmem : g i ∈ S
  · rw [if_pos hmem]
    have h1 : (if g i = g i then B i * ch (g i) else 0) = B i * ch (g i) := by rw [if_pos rfl]
    rw [← h1]
    refine Finset.sum_eq_single_of_mem (s := S)
      (f := fun b => if g i = b then B i * ch b else 0) (g i) hmem ?_
    intro b _ hne
    rw [if_neg]
    exact fun h => hne h.symm
  · rw [if_neg hmem]
    refine Finset.sum_eq_zero ?_
    intro b hb
    rw [if_neg]
    intro h
    rw [← h] at hb
    exact absurd hb hmem

private lemma sum_piFinset_succ_const {β : Type*} [AddCommMonoid β] (d M : ℕ)
    (h : (Fin (d + 1) → ℕ) → β) :
    (∑ g ∈ Fintype.piFinset (fun _ : Fin (d + 1) => Finset.Icc 1 M), h g)
      = ∑ a ∈ Finset.Icc 1 M,
          ∑ g' ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 M), h (Fin.cons a g') := by
  rw [← Finset.sum_product (s := Finset.Icc 1 M)
    (t := Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 M))
    (f := fun p : ℕ × (Fin d → ℕ) => h (Fin.cons p.1 p.2))]
  refine Finset.sum_bij (fun g _ => (g 0, Fin.tail g)) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_product]
    exact ⟨(Fintype.mem_piFinset.mp hg) 0,
      Fintype.mem_piFinset.mpr (fun i => (Fintype.mem_piFinset.mp hg) i.succ)⟩
  · intro g1 _ g2 _ heq
    simp only [Prod.mk.injEq] at heq
    rw [← Fin.cons_self_tail g1, ← Fin.cons_self_tail g2, heq.1, heq.2]
  · intro p hp
    obtain ⟨a, g'⟩ := p
    simp only [Finset.mem_product] at hp
    refine ⟨Fin.cons a g', ?_, rfl⟩
    refine Fintype.mem_piFinset.mpr (fun i => ?_)
    induction i using Fin.cases with
    | zero => simpa using hp.1
    | succ j => simpa using Fintype.mem_piFinset.mp hp.2 j
  · intro g _
    exact (congrArg h (Fin.cons_self_tail g)).symm

private lemma prod_apply_tuple_aux (d M : ℕ) (F : Fin d → ArithmeticFunction ℝ) :
    ∀ n ∈ Finset.Icc 1 M,
      (∏ i, F i) n
        = ∑ g ∈ (Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 M)).filter
            (fun g => ∏ i, g i = n), ∏ i, F i (g i) := by
  induction d with
  | zero =>
    intro n hn
    have h1 : (∏ i : Fin 0, F i) = (1 : ArithmeticFunction ℝ) := by simp
    rw [h1, ArithmeticFunction.one_apply,
      Fintype.piFinset_of_isEmpty (s := fun _ : Fin 0 => Finset.Icc 1 M), Finset.sum_filter]
    by_cases hc : n = 1 <;> simp [hc, eq_comm]
  | succ d ih =>
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnM : n ≤ M := (Finset.mem_Icc.mp hn).2
    rw [Fin.prod_univ_succ, ArithmeticFunction.mul_apply, Finset.sum_filter,
      sum_piFinset_succ_const d M
        (fun g => if (∏ i : Fin (d + 1), g i) = n then ∏ i : Fin (d + 1), F i (g i) else 0)]
    have hcons : ∀ (a : ℕ) (g' : Fin d → ℕ),
        (∏ i : Fin (d + 1), (Fin.cons a g' : Fin (d + 1) → ℕ) i) = a * ∏ i, g' i := by
      intro a g'
      rw [Fin.prod_univ_succ (f := fun i : Fin (d + 1) => (Fin.cons a g' : Fin (d + 1) → ℕ) i)]
      simp
    have hconsF : ∀ (a : ℕ) (g' : Fin d → ℕ),
        (∏ i : Fin (d + 1), F i ((Fin.cons a g' : Fin (d + 1) → ℕ) i))
          = F 0 a * ∏ i : Fin d, F i.succ (g' i) := by
      intro a g'
      rw [Fin.prod_univ_succ (f := fun i : Fin (d + 1) =>
        F i ((Fin.cons a g' : Fin (d + 1) → ℕ) i))]
      simp
    simp only [hcons, hconsF]
    have hIH : ∀ x ∈ n.divisorsAntidiagonal,
        ((∏ i : Fin d, F i.succ) : ArithmeticFunction ℝ) x.2
          = ∑ g' ∈ (Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 M)).filter
              (fun g' => ∏ i, g' i = x.2), ∏ i : Fin d, F i.succ (g' i) := by
      intro x hx
      obtain ⟨hxa, -⟩ := Nat.mem_divisorsAntidiagonal.mp hx
      have hx2 : 1 ≤ x.2 := by
        rcases Nat.eq_zero_or_pos x.2 with h | h
        · rw [h, Nat.mul_zero] at hxa; omega
        · exact h
      have hx2M : x.2 ≤ M := by
        have hx1 : 1 ≤ x.1 := by
          rcases Nat.eq_zero_or_pos x.1 with h | h
          · rw [h, Nat.zero_mul] at hxa; omega
          · exact h
        have : x.2 ≤ x.1 * x.2 := Nat.le_mul_of_pos_left _ hx1
        omega
      exact ih (fun i => F i.succ) x.2 (Finset.mem_Icc.mpr ⟨hx2, hx2M⟩)
    set P := Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 M) with hP
    have hLHS : (∑ x ∈ n.divisorsAntidiagonal, F 0 x.1 * (∏ i : Fin d, F i.succ) x.2)
        = ∑ p ∈ (n.divisorsAntidiagonal ×ˢ P).filter (fun p => ∏ i, p.2 i = p.1.2),
            F 0 p.1.1 * ∏ i : Fin d, F i.succ (p.2 i) := by
      rw [Finset.sum_filter]
      rw [Finset.sum_product (s := n.divisorsAntidiagonal) (t := P)
        (f := fun p : (ℕ × ℕ) × (Fin d → ℕ) =>
          if ∏ i, p.2 i = p.1.2 then F 0 p.1.1 * ∏ i : Fin d, F i.succ (p.2 i) else 0)]
      refine Finset.sum_congr rfl ?_
      intro x hx
      rw [hIH x hx, Finset.mul_sum, Finset.sum_filter]
    have hRHS : (∑ a ∈ Finset.Icc 1 M,
          ∑ g' ∈ P, if a * ∏ i, g' i = n then F 0 a * ∏ i : Fin d, F i.succ (g' i) else 0)
        = ∑ q ∈ (Finset.Icc 1 M ×ˢ P).filter (fun q => q.1 * ∏ i, q.2 i = n),
            F 0 q.1 * ∏ i : Fin d, F i.succ (q.2 i) := by
      rw [Finset.sum_filter]
      rw [← Finset.sum_product (s := Finset.Icc 1 M) (t := P)
        (f := fun q : ℕ × (Fin d → ℕ) =>
          if q.1 * ∏ i, q.2 i = n then F 0 q.1 * ∏ i : Fin d, F i.succ (q.2 i) else 0)]
    rw [hLHS, hRHS]
    refine Finset.sum_bij (fun p _ => (p.1.1, p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨hpp, hpf⟩ := hp
      rw [Finset.mem_product] at hpp
      obtain ⟨hpd, hpg⟩ := hpp
      obtain ⟨hp1, -⟩ := Nat.mem_divisorsAntidiagonal.mp hpd
      have hnpos : 0 < n := by omega
      have hdvd : p.1.1 ∣ n := ⟨p.1.2, hp1.symm⟩
      have hpos : 0 < p.1.1 := Nat.pos_of_dvd_of_pos hdvd hnpos
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
          ⟨Nat.succ_le_of_lt hpos, (Nat.le_of_dvd hnpos hdvd).trans hnM⟩, hpg⟩, ?_⟩
      rw [hpf]; exact hp1
    · intro p1 h1p p2 h2p heq
      obtain ⟨⟨a1, b1⟩, g1⟩ := p1
      obtain ⟨⟨a2, b2⟩, g2⟩ := p2
      simp only [Finset.mem_filter, Finset.mem_product, Prod.mk.injEq] at h1p h2p heq
      obtain ⟨-, hf1⟩ := h1p
      obtain ⟨-, hf2⟩ := h2p
      obtain ⟨h1, h2⟩ := heq
      rw [h2] at hf1
      have hb : b1 = b2 := by rw [← hf1, hf2]
      rw [h1, hb, h2]
    · intro q hq
      rw [Finset.mem_filter] at hq
      obtain ⟨hqp, hqf⟩ := hq
      rw [Finset.mem_product] at hqp
      obtain ⟨hqa, hqg⟩ := hqp
      refine ⟨((q.1, ∏ i, q.2 i), q.2), ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, hqg⟩, rfl⟩
      exact Nat.mem_divisorsAntidiagonal.mpr ⟨hqf, by omega⟩
    · intro p _
      rfl

private lemma prod_range_twenty (j : ℕ) (hj1 : 1 ≤ j) (hj10 : j ≤ 10) {X : ℝ}
    (g : ℕ → ArithmeticFunction ℝ)
    (h0 : g 0 = ArithmeticFunction.log)
    (h1 : ∀ m, 1 ≤ m → m ≤ j - 1 → g m = ArithmeticFunction.zeta)
    (h2 : ∀ m, j ≤ m → m ≤ 9 → g m = 1)
    (h3 : ∀ m, 10 ≤ m → m ≤ 9 + j → g m = muTrunc X)
    (h4 : ∀ m, 10 + j ≤ m → g m = 1) :
    ∏ m ∈ Finset.range 20, g m
      = ArithmeticFunction.log * ArithmeticFunction.zeta ^ (j - 1) * muTrunc X ^ j := by
  set U : Finset ℕ := ({0} : Finset ℕ) ∪ (Finset.Icc 1 (j - 1) ∪ Finset.Icc 10 (9 + j)) with hU
  have hsub : U ⊆ Finset.range 20 := by
    intro m hm
    rw [hU] at hm
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc, Finset.mem_range] at hm ⊢
    rcases hm with rfl | hm | hm
    · omega
    · omega
    · omega
  have hoff : ∀ m ∈ Finset.range 20, m ∉ U → g m = 1 := by
    intro m hm20 hmU
    rw [hU] at hmU
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc] at hmU
    push_neg at hmU
    obtain ⟨hm0, hm1, hm2⟩ := hmU
    rcases Nat.lt_or_ge m j with hj | hj
    · exact absurd (hm1 (by omega)) (by omega)
    rcases Nat.lt_or_ge m 10 with h10 | h10
    · exact h2 m hj (by omega)
    · exact h4 m (by omega)
  rw [← Finset.prod_subset hsub hoff]
  have hd1 : Disjoint ({0} : Finset ℕ) (Finset.Icc 1 (j - 1) ∪ Finset.Icc 10 (9 + j)) := by
    rw [Finset.disjoint_union_right]
    constructor
    · rw [Finset.disjoint_singleton_left, Finset.mem_Icc]; omega
    · rw [Finset.disjoint_singleton_left, Finset.mem_Icc]; omega
  have hd2 : Disjoint (Finset.Icc 1 (j - 1)) (Finset.Icc 10 (9 + j)) := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    simp only [Finset.mem_Icc] at h1 h2
    omega
  rw [hU, Finset.prod_union hd1, Finset.prod_union hd2, Finset.prod_singleton, h0]
  have hA : ∏ m ∈ Finset.Icc 1 (j - 1), g m = ArithmeticFunction.zeta ^ (j - 1) := by
    rw [Finset.prod_congr rfl (fun m hm => by
      simp only [Finset.mem_Icc] at hm
      exact h1 m hm.1 hm.2), Finset.prod_const, Nat.card_Icc]
    congr 1 <;> omega
  have hB : ∏ m ∈ Finset.Icc 10 (9 + j), g m = muTrunc X ^ j := by
    rw [Finset.prod_congr rfl (fun m hm => by
      simp only [Finset.mem_Icc] at hm
      exact h3 m hm.1 hm.2), Finset.prod_const, Nat.card_Icc]
    congr 1 <;> omega
  rw [hA, hB, mul_assoc]

set_option maxHeartbeats 4000000 in
private theorem hb_tuple_leaf (N : ℕ) (A : ℝ) (j : ℕ) (hj : j ∈ Finset.Icc 1 10) (hN : 2 ≤ N)
    (q : ℕ) (χ : DirichletCharacter ℂ q) (u : ℝ) (hu : u ≤ N) :
    (  ∑ n ∈ (Finset.Icc 1 ⌊((u : ℝ))⌋₊).filter (fun n : ℕ => ((N) : ℝ) - ((A : ℝ)) < n),
    (((ArithmeticFunction.log * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ ((j) - 1) *
      muTrunc (((N) : ℝ) ^ (1 / 10 : ℝ)) ^ (j)) n : ℝ) : ℂ) * (χ) n) = (  haveI := Classical.decPred (fun n : Fin 20 → ℕ => ((N) : ℝ) - ((A : ℝ)) < ∏ k, (n k : ℝ) ∧
    ∏ k, (n k : ℝ) ≤ ((u : ℝ)) ∧ (∀ k, ¬ (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ ((j)) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + ((j)))) → n k = 1) ∧
    (∀ k : Fin 20, 10 ≤ k.val → (n k : ℝ) ≤ ((N) : ℝ) ^ (1 / 10 : ℝ)))
  ∑ n ∈ (Fintype.piFinset fun _ : Fin 20 => Finset.Icc 1 (N)).filter
      (fun n => ((N) : ℝ) - ((A : ℝ)) < ∏ k, (n k : ℝ) ∧ ∏ k, (n k : ℝ) ≤ ((u : ℝ)) ∧
        (∀ k, ¬ (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ ((j)) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + ((j)))) → n k = 1) ∧
        (∀ k : Fin 20, 10 ≤ k.val → (n k : ℝ) ≤ ((N) : ℝ) ^ (1 / 10 : ℝ))),
    ∏ k : Fin 20, aj (k.val + 1) (n k) * (χ) (n k)) := by
  classical
  obtain ⟨hj1, hj10⟩ := Finset.mem_Icc.mp hj
  set X : ℝ := (N : ℝ) ^ (1 / 10 : ℝ) with hX
  set ch : ℕ → ℂ := (fun n => χ n) with hch
  set g : ℕ → ArithmeticFunction ℝ := (fun m =>
    if m = 0 then ArithmeticFunction.log
    else if m ≤ j - 1 then ArithmeticFunction.zeta
    else if 10 ≤ m ∧ m ≤ 9 + j then muTrunc X else 1) with hg
  set F : Fin 20 → ArithmeticFunction ℝ := (fun k => g k.val) with hF
  set P : Finset (Fin 20 → ℕ) := Fintype.piFinset (fun _ : Fin 20 => Finset.Icc 1 N) with hP
  set S : Finset ℕ := (Finset.Icc 1 ⌊u⌋₊).filter (fun n : ℕ => (N : ℝ) - A < n) with hS
  set Bf : (Fin 20 → ℕ) → ℂ := (fun gg => ∏ k : Fin 20, ((F k (gg k) : ℝ) : ℂ)) with hBf
  set Wf : (Fin 20 → ℕ) → ℂ := (fun gg => ∏ k : Fin 20, aj (k.val + 1) (gg k) * ch (gg k)) with hWf
  set cd : (Fin 20 → ℕ) → Prop := (fun gg =>
    (N : ℝ) - A < ∏ k, (gg k : ℝ) ∧ ∏ k, (gg k : ℝ) ≤ u ∧
    (∀ k, ¬ (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (j) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (j))) → gg k = 1) ∧
    (∀ k : Fin 20, 10 ≤ k.val → (gg k : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ))) with hcd
  have hFk : ∀ k : Fin 20, F k = g k.val := fun k => by rw [hF]
  have hg0 : g 0 = ArithmeticFunction.log := by rw [hg]; simp
  have hg1 : ∀ m, 1 ≤ m → m ≤ j - 1 → g m = ArithmeticFunction.zeta := by
    intro m h1 h2
    rw [hg]
    have h0 : ¬ (m = 0) := by omega
    simp [h0, h2]
  have hg2 : ∀ m, j ≤ m → m ≤ 9 → g m = 1 := by
    intro m h1 h2
    rw [hg]
    have h0 : ¬ (m = 0) := by omega
    have h3 : ¬ (m ≤ j - 1) := by omega
    have h4 : ¬ (10 ≤ m ∧ m ≤ 9 + j) := by omega
    simp [h0, h3, h4]
  have hg3 : ∀ m, 10 ≤ m → m ≤ 9 + j → g m = muTrunc X := by
    intro m h1 h2
    rw [hg]
    have h0 : ¬ (m = 0) := by omega
    have h3 : ¬ (m ≤ j - 1) := by omega
    simp [h0, h3, h1, h2]
  have hg4 : ∀ m, 10 + j ≤ m → g m = 1 := by
    intro m h1
    rw [hg]
    have h0 : ¬ (m = 0) := by omega
    have h3 : ¬ (m ≤ j - 1) := by omega
    have h4 : ¬ (10 ≤ m ∧ m ≤ 9 + j) := by omega
    simp [h0, h3, h4]
  have hprod : ∏ k : Fin 20, F k
      = ArithmeticFunction.log * ArithmeticFunction.zeta ^ (j - 1) * muTrunc X ^ j := by
    have h1 : ∏ k : Fin 20, F k = ∏ m ∈ Finset.range 20, g m := by
      rw [hF]
      simpa using Fin.prod_univ_eq_prod_range (fun m => g m) 20
    rw [h1]
    exact prod_range_twenty j hj1 hj10 (X := X) g hg0 hg1 hg2 hg3 hg4
  have hcoef : ∀ n ∈ Finset.Icc 1 N,
      (((ArithmeticFunction.log * ArithmeticFunction.zeta ^ (j - 1) * muTrunc X ^ j) n : ℝ) : ℂ)
        = ∑ gg ∈ P.filter (fun gg => ∏ k, gg k = n), Bf gg := by
    intro n hn
    have h := prod_apply_tuple_aux 20 N F n hn
    rw [hprod] at h
    rw [h, hP, Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun gg _ => ?_)
    exact Complex.ofReal_prod Finset.univ (fun k => F k (gg k))
  have hfl : ⌊u⌋₊ ≤ N := by
    by_cases h0 : 0 ≤ u
    · have h1 : ((⌊u⌋₊ : ℕ) : ℝ) ≤ u := Nat.floor_le h0
      have h2 : u ≤ (N : ℝ) := hu
      have h3 : ((⌊u⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) := le_trans h1 h2
      exact_mod_cast h3
    · push_neg at h0
      rw [Nat.floor_eq_zero.mpr (by linarith)]
      exact Nat.zero_le N
  have hnN : ∀ n ∈ S, n ∈ Finset.Icc 1 N := by
    intro n hn
    rw [hS] at hn
    obtain ⟨hnI, -⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnu⟩ := Finset.mem_Icc.mp hnI
    exact Finset.mem_Icc.mpr ⟨hn1, le_trans hnu hfl⟩
  have hstep1 : (  ∑ n ∈ (Finset.Icc 1 ⌊((u : ℝ))⌋₊).filter (fun n : ℕ => ((N) : ℝ) - ((A : ℝ)) < n),
    (((ArithmeticFunction.log * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ ((j) - 1) *
      muTrunc (((N) : ℝ) ^ (1 / 10 : ℝ)) ^ (j)) n : ℝ) : ℂ) * (χ) n)
      = ∑ n ∈ S, (∑ gg ∈ P.filter (fun gg => ∏ k, gg k = n), Bf gg) * ch n := by
    rw [hS, ← hX]
    simp only [hch]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [hcoef n (hnN n hn)]
  have hstep23 : (∑ n ∈ S, (∑ gg ∈ P.filter (fun gg => ∏ k, gg k = n), Bf gg) * ch n)
      = ∑ gg ∈ P, (if ∏ k, gg k ∈ S then Bf gg * ch (∏ k, gg k) else 0) := by
    simp only [Finset.sum_mul]
    exact fiber_sum S P (fun gg => ∏ k, gg k) Bf ch
  have hX1 : 1 ≤ X := by
    rw [hX]
    exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
  have hunused : ∀ k : Fin 20, ¬ (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (j) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (j))) → F k = 1 := by
    intro k hk
    rw [hFk k]
    have hne0 : k.val ≠ 0 := by
      intro h; exact hk (by exact Or.inl h)
    have hn1 : ¬ (1 ≤ k.val ∧ k.val ≤ j - 1) := by
      intro h; exact hk (by exact Or.inr (Or.inl h))
    have hn2 : ¬ (10 ≤ k.val ∧ k.val ≤ 9 + j) := by
      intro h; exact hk (by exact Or.inr (Or.inr h))
    rcases Nat.lt_or_ge k.val 10 with h10 | h10
    · exact hg2 k.val (by omega) (by omega)
    · exact hg4 k.val (by omega)
  have hmul_ch : ∀ m n : ℕ, ch (m * n) = ch m * ch n := by
    intro m n
    rw [hch]
    dsimp only
    rw [Nat.cast_mul, map_mul]
  have hchi_prod : ∀ (t : Finset (Fin 20)) (gg : Fin 20 → ℕ),
      ch (∏ k ∈ t, gg k) = ∏ k ∈ t, ch (gg k) := by
    intro t
    induction t using Finset.induction with
    | empty =>
      intro gg
      rw [hch]
      dsimp only
      simp
    | insert a s ha ih =>
      intro gg
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih gg]
      exact hmul_ch (gg a) (∏ k ∈ s, gg k)
  have hpt : ∀ gg ∈ P,
      (if ∏ k, gg k ∈ S then Bf gg * ch (∏ k, gg k) else 0)
        = (if cd gg then Wf gg else 0) := by
    intro gg hmem
    have hmem' := Fintype.mem_piFinset.mp hmem
    have hge1 : ∀ k : Fin 20, 1 ≤ gg k := fun k => (Finset.mem_Icc.mp (hmem' k)).1
    have hcast : ((∏ k : Fin 20, gg k : ℕ) : ℝ) = ∏ k : Fin 20, (gg k : ℝ) := by
      push_cast
      ring
    have hge1' : 1 ≤ ∏ k : Fin 20, gg k := Finset.one_le_prod (fun k _ => hge1 k)
    have hcastn : ((∏ k : Fin 20, gg k : ℕ) : ℝ) = ∏ k : Fin 20, (gg k : ℝ) := hcast
    have hcd' : cd gg ↔ ((N : ℝ) - A < ∏ k, (gg k : ℝ) ∧ ∏ k, (gg k : ℝ) ≤ u ∧
              (∀ k, ¬ (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (j) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (j))) → gg k = 1) ∧
              (∀ k : Fin 20, 10 ≤ k.val → (gg k : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ))) :=
      Iff.rfl
    by_cases hc : cd gg
    · obtain ⟨hc1, hc2, hc3, hc4⟩ := hcd'.mp hc
      have hS1 : ∏ k, gg k ∈ S := by
        rw [hS, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hge1', Nat.le_floor (by rw [hcast]; exact hc2)⟩, by rw [hcast]; exact hc1⟩
      rw [if_pos hS1, if_pos hc]
      have hk0 : ∀ k : Fin 20, k.val = 0 → ((F k (gg k) : ℝ) : ℂ) = aj (k.val + 1) (gg k) := by
        intro k h0
        have h01 : k.val + 1 = 1 := by omega
        have hgk : gg k ≠ 0 := by have := hge1 k; omega
        rw [hFk, hg, h01, h0]
        simp [aj, ArithmeticFunction.log_apply]
      have hkz : ∀ k : Fin 20, 1 ≤ k.val → k.val ≤ j - 1 →
          ((F k (gg k) : ℝ) : ℂ) = aj (k.val + 1) (gg k) := by
        intro k h1 h2
        have hne0 : k.val ≠ 0 := by omega
        have hm1 : k.val + 1 ≠ 1 := by omega
        have hm2 : k.val + 1 ≤ 10 := by omega
        have hgk : gg k ≠ 0 := by have := hge1 k; omega
        rw [hFk, hg]
        have haj1 : aj (k.val + 1) (gg k) = 1 := by
          simp only [aj]
          rw [if_neg hm1, if_pos hm2]
        simp only [hne0, if_false, h2, if_true]
        rw [haj1]
        simp [ArithmeticFunction.zeta_apply, hgk]
      have hkm : ∀ k : Fin 20, 10 ≤ k.val → k.val ≤ 9 + j →
          ((F k (gg k) : ℝ) : ℂ) = aj (k.val + 1) (gg k) := by
        intro k h1 h2
        have hne0 : k.val ≠ 0 := by omega
        have hnm : ¬ (k.val ≤ j - 1) := by intro h; omega
        have hm1 : k.val + 1 ≠ 1 := by omega
        have hm2 : ¬ (k.val + 1 ≤ 10) := by omega
        have hXk : (gg k : ℝ) ≤ X := by
          have := hc4 k h1
          rw [hX]
          exact this
        rw [hFk, hg]
        have hmv : muTrunc X (gg k) = ((μ (gg k) : ℤ) : ℝ) := by
          simp [muTrunc, hXk]
        have hc12 : 10 ≤ k.val ∧ k.val ≤ 9 + j := ⟨h1, h2⟩
        simp only [hne0, if_false, hnm, hc12, true_and, and_true, if_true, hmv]
        simp only [aj]
        rw [if_neg hm1, if_neg hm2]
        rw [Complex.ofReal_intCast]
      have hku : ∀ k : Fin 20, ¬ (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (j) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (j))) →
          ((F k (gg k) : ℝ) : ℂ) = aj (k.val + 1) (gg k) := by
        intro k hk
        have hk1 : gg k = 1 := hc3 k hk
        rw [hunused k hk, ArithmeticFunction.one_apply, if_pos hk1]
        have hne0 : k.val ≠ 0 := by
          intro h; exact hk (by exact Or.inl h)
        have hne1 : ¬ (1 ≤ k.val ∧ k.val ≤ j - 1) := by
          intro h; exact hk (by exact Or.inr (Or.inl h))
        have hne2 : ¬ (10 ≤ k.val ∧ k.val ≤ 9 + j) := by
          intro h; exact hk (by exact Or.inr (Or.inr h))
        have hm1 : k.val + 1 ≠ 1 := by omega
        by_cases hb : k.val + 1 ≤ 10
        · have haj1 : aj (k.val + 1) (gg k) = 1 := by
            simp only [aj]
            rw [if_neg hm1, if_pos hb]
          rw [haj1]
          norm_num
        · have hajm : aj (k.val + 1) (gg k) = ((μ (gg k) : ℤ) : ℂ) := by
            simp only [aj]
            rw [if_neg hm1, if_neg hb]
          rw [hajm, hk1]
          norm_num
      have hfac : ∀ k : Fin 20, ((F k (gg k) : ℝ) : ℂ) = aj (k.val + 1) (gg k) := by
        intro k
        by_cases hup : (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (j) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (j)))
        · skip
          rcases hup with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hk0 k h0
          · exact hkz k h1 h2
          · exact hkm k h1 h2
        · exact hku k hup
      have hBval : Bf gg = ∏ k : Fin 20, aj (k.val + 1) (gg k) := by
        rw [hBf]
        exact Finset.prod_congr rfl (fun k _ => hfac k)
      have hchval : ch (∏ k : Fin 20, gg k) = ∏ k : Fin 20, ch (gg k) := hchi_prod Finset.univ gg
      rw [hBval, hchval, ← Finset.prod_mul_distrib, hWf]
    · rw [if_neg hc]
      by_cases hS1 : ∏ k, gg k ∈ S
      · rw [if_pos hS1]
        rw [hS] at hS1
        obtain ⟨hS1I, hS1b⟩ := Finset.mem_filter.mp hS1
        obtain ⟨-, hS1f⟩ := Finset.mem_Icc.mp hS1I
        have hA : (N : ℝ) - A < ∏ k, (gg k : ℝ) := by rw [← hcast]; exact hS1b
        have hB : ∏ k, (gg k : ℝ) ≤ u := by
          by_cases h0 : 0 ≤ u
          · rw [← hcast]
            exact le_trans (by exact_mod_cast hS1f) (Nat.floor_le h0)
          · push_neg at h0
            have hz : ⌊u⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
            rw [hz] at hS1f
            omega
        have hCD : ¬ (∀ k, ¬ (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (j) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (j))) → gg k = 1) ∨
            ¬ (∀ k : Fin 20, 10 ≤ k.val → (gg k : ℝ) ≤ X) := by
          by_contra hcon
          push_neg at hcon
          have h1' : ∀ k : Fin 20, ¬ (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (j) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (j))) → gg k = 1 :=
            fun k hk => hcon.1 k ((not_usedPos_iff j k).mp hk)
          exact hc (hcd'.mpr ⟨hA, hB, h1', hcon.2⟩)
        have hzero : Bf gg = 0 := by
          rw [hBf]
          rcases hCD with hC | hD
          · push_neg at hC
            obtain ⟨k, hk, hne⟩ := hC
            refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
            rw [hunused k ((not_usedPos_iff j k).mpr hk), ArithmeticFunction.one_apply, if_neg hne]
            norm_num
          · push_neg at hD
            obtain ⟨k, hk10, hkX⟩ := hD
            refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
            by_cases hup : (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (j) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (j)))
            · skip
              rcases hup with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exfalso; omega
              · exfalso; omega
              · have hFm : F k = muTrunc X := by
                  rw [hFk]; exact hg3 k.val h1 h2
                have hx0 : ¬ ((gg k : ℝ) ≤ X) := by linarith
                rw [hFm]
                have hmv0 : muTrunc X (gg k) = 0 := by
                  simp [muTrunc, hx0]
                rw [hmv0]
                norm_num
            · rw [hunused k hup, ArithmeticFunction.one_apply]
              have hne1 : gg k ≠ 1 := by
                intro h
                rw [h] at hkX
                push_cast at hkX
                linarith
              rw [if_neg hne1]
              norm_num
        rw [hzero, zero_mul]
      · rw [if_neg hS1]
  have hT2 : (  haveI := Classical.decPred (fun n : Fin 20 → ℕ => ((N) : ℝ) - ((A : ℝ)) < ∏ k, (n k : ℝ) ∧
    ∏ k, (n k : ℝ) ≤ ((u : ℝ)) ∧ (∀ k, ¬ (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ ((j)) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + ((j)))) → n k = 1) ∧
    (∀ k : Fin 20, 10 ≤ k.val → (n k : ℝ) ≤ ((N) : ℝ) ^ (1 / 10 : ℝ)))
  ∑ n ∈ (Fintype.piFinset fun _ : Fin 20 => Finset.Icc 1 (N)).filter
      (fun n => ((N) : ℝ) - ((A : ℝ)) < ∏ k, (n k : ℝ) ∧ ∏ k, (n k : ℝ) ≤ ((u : ℝ)) ∧
        (∀ k, ¬ (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ ((j)) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + ((j)))) → n k = 1) ∧
        (∀ k : Fin 20, 10 ≤ k.val → (n k : ℝ) ≤ ((N) : ℝ) ^ (1 / 10 : ℝ))),
    ∏ k : Fin 20, aj (k.val + 1) (n k) * (χ) (n k)) = ∑ gg ∈ P, (if cd gg then Wf gg else 0) := by
    rw [Finset.sum_filter, hP]
    refine Finset.sum_congr rfl (fun gg _ => ?_)
    by_cases h : cd gg
    · rw [if_pos h,
        if_pos (show ((N : ℝ) - A < ∏ k, (gg k : ℝ) ∧ ∏ k, (gg k : ℝ) ≤ u ∧
          (∀ k, ¬ (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (j) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (j))) → gg k = 1) ∧
          (∀ k : Fin 20, 10 ≤ k.val → (gg k : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ))) from h)]
    · rw [if_neg h,
        if_neg (show ¬ ((N : ℝ) - A < ∏ k, (gg k : ℝ) ∧ ∏ k, (gg k : ℝ) ≤ u ∧
          (∀ k, ¬ (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (j) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (j))) → gg k = 1) ∧
          (∀ k : Fin 20, 10 ≤ k.val → (gg k : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ))) from h)]
  rw [hstep1, hstep23]
  exact Eq.trans (Finset.sum_congr rfl hpt) hT2.symm


private theorem tuple_dyadic_leaf : ∃ N₀ : ℝ, ∀ (N : ℕ) (A : ℝ), N₀ ≤ N → 0 ≤ A →
    A ≤ (N : ℝ) ^ (2 / 3 : ℝ) → ∀ j ∈ Finset.Icc 1 10,
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (u : ℝ), (N : ℝ) - A ≤ u → u ≤ N →
      (  haveI := Classical.decPred (fun n : Fin 20 → ℕ => ((N) : ℝ) - ((A : ℝ)) < ∏ k, (n k : ℝ) ∧
    ∏ k, (n k : ℝ) ≤ ((u : ℝ)) ∧ (∀ k, ¬ (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ ((j)) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + ((j)))) → n k = 1) ∧
    (∀ k : Fin 20, 10 ≤ k.val → (n k : ℝ) ≤ ((N) : ℝ) ^ (1 / 10 : ℝ)))
  ∑ n ∈ (Fintype.piFinset fun _ : Fin 20 => Finset.Icc 1 (N)).filter
      (fun n => ((N) : ℝ) - ((A : ℝ)) < ∏ k, (n k : ℝ) ∧ ∏ k, (n k : ℝ) ≤ ((u : ℝ)) ∧
        (∀ k, ¬ (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ ((j)) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + ((j)))) → n k = 1) ∧
        (∀ k : Fin 20, 10 ≤ k.val → (n k : ℝ) ≤ ((N) : ℝ) ^ (1 / 10 : ℝ))),
    ∏ k : Fin 20, aj (k.val + 1) (n k) * (χ) (n k)) = ∑ Nv ∈ (  haveI := Classical.decPred (fun Nv => Cond35 (N) Nv)
  haveI := Classical.decEq ℝ
  (Fintype.piFinset ((fun (k : Fin 20) =>   haveI := Classical.dec ((  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))))
  haveI := Classical.decEq ℝ
  if (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))) then
    (if 10 ≤ k.val then
      (Finset.range (Nat.log 2 ((N)) + 2)).image
        (fun m : ℕ => (((N)) : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1))
    else (Finset.range (Nat.log 2 ((N)) + 2)).image (fun m : ℕ => (2 : ℝ) ^ m / 2))
  else {1 / 2}))).filter (fun Nv => Cond35 (N) Nv)), (  ∑ n ∈ (Fintype.piFinset fun j : Fin 20 => dyad ((Nv) j)).filter
      (fun n => ((N) : ℝ) - ((A : ℝ)) < ∏ j, (n j : ℝ) ∧ ∏ j, (n j : ℝ) ≤ ((u : ℝ))),
    ∏ j : Fin 20, aj (j.val + 1) (n j) * (χ) (n j)) := by
  classical
  refine ⟨64, ?_⟩
  intro N A hN hA0 hA23 j hj q χ u hu1 hu2
  have hNr : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hN1n : 1 ≤ N := by exact_mod_cast hN1
  have hX1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hXpos : (0 : ℝ) < (N : ℝ) ^ (1 / 10 : ℝ) := by linarith
  have hN8r : (8 : ℝ) ≤ (N : ℝ) := by linarith
  have hN8 : 8 ≤ N := by exact_mod_cast hN8r
  have hA2 : A ≤ (N : ℝ) / 2 := le_trans hA23 (rpow_two_thirds_le_half hN8)
  have hNA : (N : ℝ) / 2 ≤ (N : ℝ) - A := by linarith
  set S : Finset (Fin 20 → ℕ) :=
    (Fintype.piFinset (fun _ : Fin 20 => Finset.Icc 1 N)).filter (fun x : Fin 20 → ℕ =>
      (N : ℝ) - A < ∏ k, (x k : ℝ) ∧ ∏ k, (x k : ℝ) ≤ u ∧
      (∀ k, ¬ (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (j) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (j))) → x k = 1) ∧
      (∀ k : Fin 20, 10 ≤ k.val → (x k : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ))) with hSdef
  set Bs : (Fin 20 → ℝ) → Finset (Fin 20 → ℕ) := fun Nv =>
    (Fintype.piFinset (fun k : Fin 20 => dyad (Nv k))).filter (fun x : Fin 20 → ℕ =>
      (N : ℝ) - A < ∏ k, (x k : ℝ) ∧ ∏ k, (x k : ℝ) ≤ u) with hBdef
  have hTsum : (  haveI := Classical.decPred (fun n : Fin 20 → ℕ => ((N) : ℝ) - ((A : ℝ)) < ∏ k, (n k : ℝ) ∧
    ∏ k, (n k : ℝ) ≤ ((u : ℝ)) ∧ (∀ k, ¬ (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ ((j)) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + ((j)))) → n k = 1) ∧
    (∀ k : Fin 20, 10 ≤ k.val → (n k : ℝ) ≤ ((N) : ℝ) ^ (1 / 10 : ℝ)))
  ∑ n ∈ (Fintype.piFinset fun _ : Fin 20 => Finset.Icc 1 (N)).filter
      (fun n => ((N) : ℝ) - ((A : ℝ)) < ∏ k, (n k : ℝ) ∧ ∏ k, (n k : ℝ) ≤ ((u : ℝ)) ∧
        (∀ k, ¬ (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ ((j)) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + ((j)))) → n k = 1) ∧
        (∀ k : Fin 20, 10 ≤ k.val → (n k : ℝ) ≤ ((N) : ℝ) ^ (1 / 10 : ℝ))),
    ∏ k : Fin 20, aj (k.val + 1) (n k) * (χ) (n k)) =
      ∑ x ∈ S, ∏ k : Fin 20, aj (k.val + 1) (x k) * χ (x k) := by
    refine Finset.sum_congr ?_ (fun x _ => rfl)
    apply Finset.ext
    intro y
    simp only [hSdef, Finset.mem_filter]
  have hDsum : ∀ Nv : Fin 20 → ℝ, (  ∑ n ∈ (Fintype.piFinset fun j : Fin 20 => dyad ((Nv) j)).filter
      (fun n => ((N) : ℝ) - ((A : ℝ)) < ∏ j, (n j : ℝ) ∧ ∏ j, (n j : ℝ) ≤ ((u : ℝ))),
    ∏ j : Fin 20, aj (j.val + 1) (n j) * (χ) (n j)) =
      ∑ x ∈ Bs Nv, ∏ k : Fin 20, aj (k.val + 1) (x k) * χ (x k) := by
    intro Nv
    refine Finset.sum_congr ?_ (fun x _ => rfl)
    apply Finset.ext
    intro y
    simp only [hBdef, Finset.mem_filter]
  have keyI : ∀ Nv ∈ (  haveI := Classical.decPred (fun Nv => Cond35 (N) Nv)
  haveI := Classical.decEq ℝ
  (Fintype.piFinset ((fun (k : Fin 20) =>   haveI := Classical.dec ((  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))))
  haveI := Classical.decEq ℝ
  if (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))) then
    (if 10 ≤ k.val then
      (Finset.range (Nat.log 2 ((N)) + 2)).image
        (fun m : ℕ => (((N)) : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1))
    else (Finset.range (Nat.log 2 ((N)) + 2)).image (fun m : ℕ => (2 : ℝ) ^ m / 2))
  else {1 / 2}))).filter (fun Nv => Cond35 (N) Nv)), ∀ x ∈ Bs Nv, x ∈ S := by
    intro Nv hNvbox x hxB
    rw [] at hNvbox
    obtain ⟨hNvgrid, hCond⟩ := Finset.mem_filter.mp hNvbox
    rw [hBdef] at hxB
    obtain ⟨hxdy, hxQ⟩ := Finset.mem_filter.mp hxB
    obtain ⟨hxQ1, hxQ2⟩ := hxQ
    have hxdy' : ∀ k : Fin 20, x k ∈ dyad (Nv k) := fun k => Fintype.mem_piFinset.mp hxdy k
    have hNvg' : ∀ k : Fin 20, Nv k ∈ (  haveI := Classical.dec ((  ((k)).val = 0 ∨ (1 ≤ ((k)).val ∧ ((k)).val ≤ ((j)) - 1) ∨ (10 ≤ ((k)).val ∧ ((k)).val ≤ 9 + ((j)))))
  haveI := Classical.decEq ℝ
  if (  ((k)).val = 0 ∨ (1 ≤ ((k)).val ∧ ((k)).val ≤ ((j)) - 1) ∨ (10 ≤ ((k)).val ∧ ((k)).val ≤ 9 + ((j)))) then
    (if 10 ≤ (k).val then
      (Finset.range (Nat.log 2 (N) + 2)).image
        (fun m : ℕ => ((N) : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1))
    else (Finset.range (Nat.log 2 (N) + 2)).image (fun m : ℕ => (2 : ℝ) ^ m / 2))
  else {1 / 2}) := fun k => Fintype.mem_piFinset.mp hNvgrid k
    have hx1 : ∀ k, 1 ≤ x k := fun k => ((dyad_mem _ _).mp (hxdy' k)).2.1
    have hxN : ∀ k, x k ≤ N := by
      intro k
      have hge : ∀ i : Fin 20, (1 : ℝ) ≤ (x i : ℝ) := fun i => by exact_mod_cast hx1 i
      have hmem : k ∈ (Finset.univ : Finset (Fin 20)) := Finset.mem_univ k
      have hsplit : (∏ i, (x i : ℝ)) = (x k : ℝ) * ∏ i ∈ Finset.univ.erase k, (x i : ℝ) :=
        (Finset.mul_prod_erase _ _ hmem).symm
      have hone : (1 : ℝ) ≤ ∏ i ∈ Finset.univ.erase k, (x i : ℝ) :=
        Finset.one_le_prod₀ (fun i _ => hge i)
      have hxk0 : (0 : ℝ) ≤ (x k : ℝ) := by positivity
      have hle : (x k : ℝ) ≤ ∏ i, (x i : ℝ) := by rw [hsplit]; nlinarith
      have hle2 : (x k : ℝ) ≤ (N : ℝ) := le_trans hle (le_trans hxQ2 hu2)
      exact_mod_cast hle2
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun k => ?_), ?_⟩
    · exact Finset.mem_Icc.mpr ⟨hx1 k, hxN k⟩
    · refine ⟨hxQ1, hxQ2, fun k hk => ?_, fun k hk10 => ?_⟩
      · have hval : Nv k = 1 / 2 := grid_not_used_val (hNvg' k) hk
        have hmem := hxdy' k
        rw [hval, dyad_half] at hmem
        simpa using hmem
      · by_cases huse : (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (j) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (j)))
        · obtain ⟨m, -, hmg⟩ := grid_used_mu_val (hNvg' k) huse hk10
          have hle2 : (x k : ℝ) ≤ 2 * Nv k := ((dyad_mem _ _).mp (hxdy' k)).2.2
          rw [hmg, two_mul_mu_val] at hle2
          exact le_trans hle2 (div_le_self hXpos.le (one_le_two_pow m))
        · have hval : Nv k = 1 / 2 := grid_not_used_val (hNvg' k) huse
          have hmem := hxdy' k
          rw [hval, dyad_half] at hmem
          have hxeq : x k = 1 := by simpa using hmem
          rw [hxeq]
          simpa using hX1
  have keyII : ∀ x ∈ S, ∃ Nv : Fin 20 → ℝ, Nv ∈ (  haveI := Classical.decPred (fun Nv => Cond35 (N) Nv)
  haveI := Classical.decEq ℝ
  (Fintype.piFinset ((fun (k : Fin 20) =>   haveI := Classical.dec ((  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))))
  haveI := Classical.decEq ℝ
  if (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))) then
    (if 10 ≤ k.val then
      (Finset.range (Nat.log 2 ((N)) + 2)).image
        (fun m : ℕ => (((N)) : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1))
    else (Finset.range (Nat.log 2 ((N)) + 2)).image (fun m : ℕ => (2 : ℝ) ^ m / 2))
  else {1 / 2}))).filter (fun Nv => Cond35 (N) Nv)) ∧ x ∈ Bs Nv ∧
      ∀ Nv' : Fin 20 → ℝ, Nv' ∈ (  haveI := Classical.decPred (fun Nv => Cond35 (N) Nv)
  haveI := Classical.decEq ℝ
  (Fintype.piFinset ((fun (k : Fin 20) =>   haveI := Classical.dec ((  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))))
  haveI := Classical.decEq ℝ
  if (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))) then
    (if 10 ≤ k.val then
      (Finset.range (Nat.log 2 ((N)) + 2)).image
        (fun m : ℕ => (((N)) : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1))
    else (Finset.range (Nat.log 2 ((N)) + 2)).image (fun m : ℕ => (2 : ℝ) ^ m / 2))
  else {1 / 2}))).filter (fun Nv => Cond35 (N) Nv)) → x ∈ Bs Nv' → Nv' = Nv := by
    intro x hxS
    rw [hSdef] at hxS
    obtain ⟨hxI, hxP⟩ := Finset.mem_filter.mp hxS
    obtain ⟨hxQ1, hxQ2, hxUn, hxMu⟩ := hxP
    have hxAll : ∀ i : Fin 20, 1 ≤ x i ∧ x i ≤ N := by
      have h := hxI
      simp only [Fintype.mem_piFinset, Finset.mem_Icc] at h
      exact h
    have hx1 : ∀ k, 1 ≤ x k := fun k => (hxAll k).1
    have hxN : ∀ k, x k ≤ N := fun k => (hxAll k).2
    have hcoord : ∀ k : Fin 20, ∃ Nv : ℝ, Nv ∈ (  haveI := Classical.dec ((  ((k)).val = 0 ∨ (1 ≤ ((k)).val ∧ ((k)).val ≤ ((j)) - 1) ∨ (10 ≤ ((k)).val ∧ ((k)).val ≤ 9 + ((j)))))
  haveI := Classical.decEq ℝ
  if (  ((k)).val = 0 ∨ (1 ≤ ((k)).val ∧ ((k)).val ≤ ((j)) - 1) ∨ (10 ≤ ((k)).val ∧ ((k)).val ≤ 9 + ((j)))) then
    (if 10 ≤ (k).val then
      (Finset.range (Nat.log 2 (N) + 2)).image
        (fun m : ℕ => ((N) : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1))
    else (Finset.range (Nat.log 2 (N) + 2)).image (fun m : ℕ => (2 : ℝ) ^ m / 2))
  else {1 / 2}) ∧ x k ∈ dyad Nv ∧
        (1 / 2 : ℝ) ≤ Nv ∧ (10 ≤ k.val → Nv ≤ (N : ℝ) ^ (1 / 10 : ℝ) ∧
          2 * Nv ≤ (N : ℝ) ^ (1 / 10 : ℝ)) :=
      fun k => coord_exists hN1n k (hx1 k) (hxN k) (hxMu k) (fun h => hxUn k h)
    let Nv : Fin 20 → ℝ := fun k => Classical.choose (hcoord k)
    have hNv : ∀ k : Fin 20, Nv k ∈ (  haveI := Classical.dec ((  ((k)).val = 0 ∨ (1 ≤ ((k)).val ∧ ((k)).val ≤ ((j)) - 1) ∨ (10 ≤ ((k)).val ∧ ((k)).val ≤ 9 + ((j)))))
  haveI := Classical.decEq ℝ
  if (  ((k)).val = 0 ∨ (1 ≤ ((k)).val ∧ ((k)).val ≤ ((j)) - 1) ∨ (10 ≤ ((k)).val ∧ ((k)).val ≤ 9 + ((j)))) then
    (if 10 ≤ (k).val then
      (Finset.range (Nat.log 2 (N) + 2)).image
        (fun m : ℕ => ((N) : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1))
    else (Finset.range (Nat.log 2 (N) + 2)).image (fun m : ℕ => (2 : ℝ) ^ m / 2))
  else {1 / 2}) ∧ x k ∈ dyad (Nv k) ∧
        (1 / 2 : ℝ) ≤ Nv k ∧ (10 ≤ k.val → Nv k ≤ (N : ℝ) ^ (1 / 10 : ℝ) ∧
          2 * Nv k ≤ (N : ℝ) ^ (1 / 10 : ℝ)) :=
      fun k => Classical.choose_spec (hcoord k)
    have hxNv : ∀ k, Nv k < (x k : ℝ) := fun k => ((dyad_mem _ _).mp (hNv k).2.1).1
    have hxle : ∀ k, (x k : ℝ) ≤ 2 * Nv k := fun k => ((dyad_mem _ _).mp (hNv k).2.1).2.2
    have h35a : ∀ i : Fin 20, (1 / 2 : ℝ) ≤ Nv i := fun i => (hNv i).2.2.1
    have h35c : (∏ i, Nv i) ≤ (N : ℝ) := by
      have hle : (∏ i, Nv i) ≤ ∏ i, (x i : ℝ) :=
        Finset.prod_le_prod₀ (fun i _ => le_trans (by norm_num : (0:ℝ) ≤ 1/2) (h35a i))
          (fun i _ => (hxNv i).le)
      exact le_trans hle (le_trans hxQ2 hu2)
    have h35b : (N : ℝ) / 2 ^ 21 ≤ ∏ i, Nv i := by
      have hge : ∀ i : Fin 20, (x i : ℝ) / 2 ≤ Nv i := fun i => by linarith [hxle i]
      have h1 : (∏ i, (x i : ℝ) / 2) ≤ ∏ i, Nv i :=
        Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => hge i)
      have h2 : (∏ i, (x i : ℝ) / 2) = (∏ i, (x i : ℝ)) / 2 ^ 20 := by
        rw [Finset.prod_div_distrib]
        simp [Finset.prod_const, Fintype.card_fin]
      have hxhalf : (N : ℝ) / 2 ≤ ∏ i, (x i : ℝ) := le_trans hNA hxQ1.le
      calc (N : ℝ) / 2 ^ 21 = ((N : ℝ) / 2) / 2 ^ 20 := by
            rw [div_div, show (2 : ℝ) ^ 21 = 2 * 2 ^ 20 by norm_num [pow_succ]]
        _ ≤ (∏ i, (x i : ℝ)) / 2 ^ 20 := div_le_div_of_nonneg_right hxhalf (by positivity)
        _ = ∏ i, (x i : ℝ) / 2 := h2.symm
        _ ≤ ∏ i, Nv i := h1
    have hCond35 : Cond35 N Nv :=
      ⟨h35a, h35b, h35c, fun i hi => ((hNv i).2.2.2 hi).1⟩
    have hNvbox : Nv ∈ (  haveI := Classical.decPred (fun Nv => Cond35 (N) Nv)
  haveI := Classical.decEq ℝ
  (Fintype.piFinset ((fun (k : Fin 20) =>   haveI := Classical.dec ((  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))))
  haveI := Classical.decEq ℝ
  if (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))) then
    (if 10 ≤ k.val then
      (Finset.range (Nat.log 2 ((N)) + 2)).image
        (fun m : ℕ => (((N)) : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1))
    else (Finset.range (Nat.log 2 ((N)) + 2)).image (fun m : ℕ => (2 : ℝ) ^ m / 2))
  else {1 / 2}))).filter (fun Nv => Cond35 (N) Nv)) := by
      rw []
      exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun k => (hNv k).1), hCond35⟩
    have hxBs : x ∈ Bs Nv := by
      rw [hBdef]
      exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun k => (hNv k).2.1), hxQ1, hxQ2⟩
    refine ⟨Nv, hNvbox, hxBs, fun Nv' hNv'box hxB' => ?_⟩
    funext k
    rw [hBdef] at hxB'
    obtain ⟨hxdy', -⟩ := Finset.mem_filter.mp hxB'
    have hdy' : x k ∈ dyad (Nv' k) := Fintype.mem_piFinset.mp hxdy' k
    rw [] at hNv'box
    obtain ⟨hNv'grid, -⟩ := Finset.mem_filter.mp hNv'box
    have hg' : Nv' k ∈ (  haveI := Classical.dec ((  ((k)).val = 0 ∨ (1 ≤ ((k)).val ∧ ((k)).val ≤ ((j)) - 1) ∨ (10 ≤ ((k)).val ∧ ((k)).val ≤ 9 + ((j)))))
  haveI := Classical.decEq ℝ
  if (  ((k)).val = 0 ∨ (1 ≤ ((k)).val ∧ ((k)).val ≤ ((j)) - 1) ∨ (10 ≤ ((k)).val ∧ ((k)).val ≤ 9 + ((j)))) then
    (if 10 ≤ (k).val then
      (Finset.range (Nat.log 2 (N) + 2)).image
        (fun m : ℕ => ((N) : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1))
    else (Finset.range (Nat.log 2 (N) + 2)).image (fun m : ℕ => (2 : ℝ) ^ m / 2))
  else {1 / 2}) := Fintype.mem_piFinset.mp hNv'grid k
    by_cases huse : (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (j) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (j)))
    · by_cases h10 : 10 ≤ k.val
      · obtain ⟨m, -, hm⟩ := grid_used_mu_val (hNv k).1 huse h10
        obtain ⟨m', -, hm'⟩ := grid_used_mu_val hg' huse h10
        have e1 := ((dyad_mem _ _).mp (hNv k).2.1)
        have e2 := ((dyad_mem _ _).mp hdy')
        have e1l : ((N : ℝ) ^ (1 / 10 : ℝ)) / 2 ^ (m + 1) < (x k : ℝ) := hm ▸ e1.1
        have e1u : (x k : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) / 2 ^ m := by
          rw [← two_mul_mu_val]; exact hm ▸ e1.2.2
        have e2l : ((N : ℝ) ^ (1 / 10 : ℝ)) / 2 ^ (m' + 1) < (x k : ℝ) := hm' ▸ e2.1
        have e2u : (x k : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) / 2 ^ m' := by
          rw [← two_mul_mu_val]; exact hm' ▸ e2.2.2
        have heq : m = m' := mu_grid_unique (x := x k) (by exact_mod_cast hx1 k) e1l e1u e2l e2u
        rw [hm, hm', heq]
      · obtain ⟨m, -, hm⟩ := grid_used_log_val (hNv k).1 huse h10
        obtain ⟨m', -, hm'⟩ := grid_used_log_val hg' huse h10
        have e1 := ((dyad_mem _ _).mp (hNv k).2.1)
        have e2 := ((dyad_mem _ _).mp hdy')
        have e1l : (2 : ℝ) ^ m / 2 < (x k : ℝ) := hm ▸ e1.1
        have e1u : (x k : ℝ) ≤ (2 : ℝ) ^ m := by
          rw [← two_mul_log_val]; exact hm ▸ e1.2.2
        have e2l : (2 : ℝ) ^ m' / 2 < (x k : ℝ) := hm' ▸ e2.1
        have e2u : (x k : ℝ) ≤ (2 : ℝ) ^ m' := by
          rw [← two_mul_log_val]; exact hm' ▸ e2.2.2
        have heq : m = m' := log_grid_unique e1l e1u e2l e2u
        rw [hm, hm', heq]
    · rw [grid_not_used_val (hNv k).1 huse, grid_not_used_val hg' huse]
  have hstep : (∑ Nv ∈ (  haveI := Classical.decPred (fun Nv => Cond35 (N) Nv)
  haveI := Classical.decEq ℝ
  (Fintype.piFinset ((fun (k : Fin 20) =>   haveI := Classical.dec ((  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))))
  haveI := Classical.decEq ℝ
  if (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))) then
    (if 10 ≤ k.val then
      (Finset.range (Nat.log 2 ((N)) + 2)).image
        (fun m : ℕ => (((N)) : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1))
    else (Finset.range (Nat.log 2 ((N)) + 2)).image (fun m : ℕ => (2 : ℝ) ^ m / 2))
  else {1 / 2}))).filter (fun Nv => Cond35 (N) Nv)), ∑ x ∈ Bs Nv,
      ∏ k : Fin 20, aj (k.val + 1) (x k) * χ (x k)) =
      ∑ x ∈ S, ∏ k : Fin 20, aj (k.val + 1) (x k) * χ (x k) := by
    have e1 : ∀ Nv ∈ (  haveI := Classical.decPred (fun Nv => Cond35 (N) Nv)
  haveI := Classical.decEq ℝ
  (Fintype.piFinset ((fun (k : Fin 20) =>   haveI := Classical.dec ((  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))))
  haveI := Classical.decEq ℝ
  if (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))) then
    (if 10 ≤ k.val then
      (Finset.range (Nat.log 2 ((N)) + 2)).image
        (fun m : ℕ => (((N)) : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1))
    else (Finset.range (Nat.log 2 ((N)) + 2)).image (fun m : ℕ => (2 : ℝ) ^ m / 2))
  else {1 / 2}))).filter (fun Nv => Cond35 (N) Nv)), (∑ x ∈ Bs Nv, ∏ k : Fin 20, aj (k.val + 1) (x k) * χ (x k))
        = ∑ x ∈ S, (if x ∈ Bs Nv then ∏ k : Fin 20, aj (k.val + 1) (x k) * χ (x k) else 0) := by
      intro Nv hNv
      have hsub : Bs Nv ⊆ S := fun x hx => keyI Nv hNv x hx
      have hsum := Finset.sum_subset (s₁ := Bs Nv) (s₂ := S)
        (f := fun x => if x ∈ Bs Nv then ∏ k : Fin 20, aj (k.val + 1) (x k) * χ (x k) else 0)
        hsub (fun x _ hxnot => by rw [if_neg hxnot])
      rw [← hsum]
      exact Finset.sum_congr rfl (fun x hx => by rw [if_pos hx])
    calc (∑ Nv ∈ (  haveI := Classical.decPred (fun Nv => Cond35 (N) Nv)
  haveI := Classical.decEq ℝ
  (Fintype.piFinset ((fun (k : Fin 20) =>   haveI := Classical.dec ((  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))))
  haveI := Classical.decEq ℝ
  if (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))) then
    (if 10 ≤ k.val then
      (Finset.range (Nat.log 2 ((N)) + 2)).image
        (fun m : ℕ => (((N)) : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1))
    else (Finset.range (Nat.log 2 ((N)) + 2)).image (fun m : ℕ => (2 : ℝ) ^ m / 2))
  else {1 / 2}))).filter (fun Nv => Cond35 (N) Nv)), ∑ x ∈ Bs Nv,
          ∏ k : Fin 20, aj (k.val + 1) (x k) * χ (x k))
        = ∑ Nv ∈ (  haveI := Classical.decPred (fun Nv => Cond35 (N) Nv)
  haveI := Classical.decEq ℝ
  (Fintype.piFinset ((fun (k : Fin 20) =>   haveI := Classical.dec ((  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))))
  haveI := Classical.decEq ℝ
  if (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))) then
    (if 10 ≤ k.val then
      (Finset.range (Nat.log 2 ((N)) + 2)).image
        (fun m : ℕ => (((N)) : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1))
    else (Finset.range (Nat.log 2 ((N)) + 2)).image (fun m : ℕ => (2 : ℝ) ^ m / 2))
  else {1 / 2}))).filter (fun Nv => Cond35 (N) Nv)), ∑ x ∈ S,
            (if x ∈ Bs Nv then ∏ k : Fin 20, aj (k.val + 1) (x k) * χ (x k) else 0) :=
          Finset.sum_congr rfl e1
      _ = ∑ x ∈ S, ∑ Nv ∈ (  haveI := Classical.decPred (fun Nv => Cond35 (N) Nv)
  haveI := Classical.decEq ℝ
  (Fintype.piFinset ((fun (k : Fin 20) =>   haveI := Classical.dec ((  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))))
  haveI := Classical.decEq ℝ
  if (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))) then
    (if 10 ≤ k.val then
      (Finset.range (Nat.log 2 ((N)) + 2)).image
        (fun m : ℕ => (((N)) : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1))
    else (Finset.range (Nat.log 2 ((N)) + 2)).image (fun m : ℕ => (2 : ℝ) ^ m / 2))
  else {1 / 2}))).filter (fun Nv => Cond35 (N) Nv)),
            (if x ∈ Bs Nv then ∏ k : Fin 20, aj (k.val + 1) (x k) * χ (x k) else 0) :=
          Finset.sum_comm
      _ = ∑ x ∈ S, ∏ k : Fin 20, aj (k.val + 1) (x k) * χ (x k) := by
          refine Finset.sum_congr rfl (fun x hxS => ?_)
          obtain ⟨Nv0, hNv0, hxBs0, huniq⟩ := keyII x hxS
          have hsingle := Finset.sum_eq_single (s := (  haveI := Classical.decPred (fun Nv => Cond35 (N) Nv)
  haveI := Classical.decEq ℝ
  (Fintype.piFinset ((fun (k : Fin 20) =>   haveI := Classical.dec ((  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))))
  haveI := Classical.decEq ℝ
  if (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))) then
    (if 10 ≤ k.val then
      (Finset.range (Nat.log 2 ((N)) + 2)).image
        (fun m : ℕ => (((N)) : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1))
    else (Finset.range (Nat.log 2 ((N)) + 2)).image (fun m : ℕ => (2 : ℝ) ^ m / 2))
  else {1 / 2}))).filter (fun Nv => Cond35 (N) Nv)))
            (f := fun Nv => if x ∈ Bs Nv then
              ∏ k : Fin 20, aj (k.val + 1) (x k) * χ (x k) else 0)
            Nv0 (fun b hb hne => by
              rw [if_neg]
              intro hxb
              exact hne (huniq b hb hxb)) (fun hnot => absurd hNv0 hnot)
          rw [hsingle, if_pos hxBs0]
  rw [hTsum]
  rw [show (∑ Nv ∈ (  haveI := Classical.decPred (fun Nv => Cond35 (N) Nv)
  haveI := Classical.decEq ℝ
  (Fintype.piFinset ((fun (k : Fin 20) =>   haveI := Classical.dec ((  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))))
  haveI := Classical.decEq ℝ
  if (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))) then
    (if 10 ≤ k.val then
      (Finset.range (Nat.log 2 ((N)) + 2)).image
        (fun m : ℕ => (((N)) : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1))
    else (Finset.range (Nat.log 2 ((N)) + 2)).image (fun m : ℕ => (2 : ℝ) ^ m / 2))
  else {1 / 2}))).filter (fun Nv => Cond35 (N) Nv)), (  ∑ n ∈ (Fintype.piFinset fun j : Fin 20 => dyad ((Nv) j)).filter
      (fun n => ((N) : ℝ) - ((A : ℝ)) < ∏ j, (n j : ℝ) ∧ ∏ j, (n j : ℝ) ≤ ((u : ℝ))),
    ∏ j : Fin 20, aj (j.val + 1) (n j) * (χ) (n j))) =
      ∑ Nv ∈ (  haveI := Classical.decPred (fun Nv => Cond35 (N) Nv)
  haveI := Classical.decEq ℝ
  (Fintype.piFinset ((fun (k : Fin 20) =>   haveI := Classical.dec ((  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))))
  haveI := Classical.decEq ℝ
  if (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))) then
    (if 10 ≤ k.val then
      (Finset.range (Nat.log 2 ((N)) + 2)).image
        (fun m : ℕ => (((N)) : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1))
    else (Finset.range (Nat.log 2 ((N)) + 2)).image (fun m : ℕ => (2 : ℝ) ^ m / 2))
  else {1 / 2}))).filter (fun Nv => Cond35 (N) Nv)), ∑ x ∈ Bs Nv, ∏ k : Fin 20, aj (k.val + 1) (x k) * χ (x k) from
    Finset.sum_congr rfl (fun Nv _ => hDsum Nv)]
  exact hstep.symm





private theorem grid_card_dy (N j : ℕ) (k : Fin 20) : ((  haveI := Classical.dec ((  ((k)).val = 0 ∨ (1 ≤ ((k)).val ∧ ((k)).val ≤ ((j)) - 1) ∨ (10 ≤ ((k)).val ∧ ((k)).val ≤ 9 + ((j)))))
  haveI := Classical.decEq ℝ
  if (  ((k)).val = 0 ∨ (1 ≤ ((k)).val ∧ ((k)).val ≤ ((j)) - 1) ∨ (10 ≤ ((k)).val ∧ ((k)).val ≤ 9 + ((j)))) then
    (if 10 ≤ (k).val then
      (Finset.range (Nat.log 2 (N) + 2)).image
        (fun m : ℕ => ((N) : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1))
    else (Finset.range (Nat.log 2 (N) + 2)).image (fun m : ℕ => (2 : ℝ) ^ m / 2))
  else {1 / 2})).card ≤ Nat.log 2 N + 2 := by
  classical
  split_ifs
  · exact (Finset.card_image_le).trans (by simp)
  · exact (Finset.card_image_le).trans (by simp)
  · simp

private theorem natlog_le_dy (N : ℕ) (hN : 3 ≤ N) : ((Nat.log 2 N + 2 : ℕ) : ℝ) ≤ 4 * Real.log N := by
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (1 : ℝ) ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have h2 : ((Nat.log 2 N : ℕ) : ℝ) * Real.log 2 ≤ Real.log N := by
    rw [← Real.log_pow]
    · apply Real.log_le_log (by positivity)
      have := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
      exact_mod_cast this
  have h3 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have h4 : ((Nat.log 2 N : ℕ) : ℝ) ≤ 2 * Real.log N := by
    have h0 : (0 : ℝ) ≤ (Nat.log 2 N : ℕ) := by positivity
    nlinarith
  push_cast
  linarith


private theorem boxes_card_leaf : ∃ K N₀ : ℝ, ∀ (N : ℕ), N₀ ≤ N → ∀ j ∈ Finset.Icc 1 10,
    (((  haveI := Classical.decPred (fun Nv => Cond35 (N) Nv)
  haveI := Classical.decEq ℝ
  (Fintype.piFinset ((fun (k : Fin 20) =>   haveI := Classical.dec ((  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))))
  haveI := Classical.decEq ℝ
  if (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))) then
    (if 10 ≤ k.val then
      (Finset.range (Nat.log 2 ((N)) + 2)).image
        (fun m : ℕ => (((N)) : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1))
    else (Finset.range (Nat.log 2 ((N)) + 2)).image (fun m : ℕ => (2 : ℝ) ^ m / 2))
  else {1 / 2}))).filter (fun Nv => Cond35 (N) Nv))).card : ℝ) ≤ K * Real.log N ^ (20 : ℝ) := by
  classical
  refine ⟨4 ^ 20, 3, ?_⟩
  intro N hN j _
  have hN3 : 3 ≤ N := by exact_mod_cast hN
  have hc : ((  haveI := Classical.decPred (fun Nv => Cond35 (N) Nv)
  haveI := Classical.decEq ℝ
  (Fintype.piFinset ((fun (k : Fin 20) =>   haveI := Classical.dec ((  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))))
  haveI := Classical.decEq ℝ
  if (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))) then
    (if 10 ≤ k.val then
      (Finset.range (Nat.log 2 ((N)) + 2)).image
        (fun m : ℕ => (((N)) : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1))
    else (Finset.range (Nat.log 2 ((N)) + 2)).image (fun m : ℕ => (2 : ℝ) ^ m / 2))
  else {1 / 2}))).filter (fun Nv => Cond35 (N) Nv))).card ≤ (Nat.log 2 N + 2) ^ 20 := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Fintype.card_piFinset]
    calc ∏ k : Fin 20, ((  haveI := Classical.dec ((  ((k)).val = 0 ∨ (1 ≤ ((k)).val ∧ ((k)).val ≤ ((j)) - 1) ∨ (10 ≤ ((k)).val ∧ ((k)).val ≤ 9 + ((j)))))
  haveI := Classical.decEq ℝ
  if (  ((k)).val = 0 ∨ (1 ≤ ((k)).val ∧ ((k)).val ≤ ((j)) - 1) ∨ (10 ≤ ((k)).val ∧ ((k)).val ≤ 9 + ((j)))) then
    (if 10 ≤ (k).val then
      (Finset.range (Nat.log 2 (N) + 2)).image
        (fun m : ℕ => ((N) : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1))
    else (Finset.range (Nat.log 2 (N) + 2)).image (fun m : ℕ => (2 : ℝ) ^ m / 2))
  else {1 / 2})).card ≤ ∏ _k : Fin 20, (Nat.log 2 N + 2) :=
          Finset.prod_le_prod' (fun k _ => grid_card_dy N j k)
      _ = (Nat.log 2 N + 2) ^ 20 := by simp
  have hcR : (((  haveI := Classical.decPred (fun Nv => Cond35 (N) Nv)
  haveI := Classical.decEq ℝ
  (Fintype.piFinset ((fun (k : Fin 20) =>   haveI := Classical.dec ((  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))))
  haveI := Classical.decEq ℝ
  if (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))) then
    (if 10 ≤ k.val then
      (Finset.range (Nat.log 2 ((N)) + 2)).image
        (fun m : ℕ => (((N)) : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1))
    else (Finset.range (Nat.log 2 ((N)) + 2)).image (fun m : ℕ => (2 : ℝ) ^ m / 2))
  else {1 / 2}))).filter (fun Nv => Cond35 (N) Nv))).card : ℝ) ≤ ((Nat.log 2 N + 2 : ℕ) : ℝ) ^ 20 := by
    exact_mod_cast hc
  have hl := natlog_le_dy N hN3
  have hpos : (0 : ℝ) ≤ ((Nat.log 2 N + 2 : ℕ) : ℝ) := by positivity
  rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc (((  haveI := Classical.decPred (fun Nv => Cond35 (N) Nv)
  haveI := Classical.decEq ℝ
  (Fintype.piFinset ((fun (k : Fin 20) =>   haveI := Classical.dec ((  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))))
  haveI := Classical.decEq ℝ
  if (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))) then
    (if 10 ≤ k.val then
      (Finset.range (Nat.log 2 ((N)) + 2)).image
        (fun m : ℕ => (((N)) : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1))
    else (Finset.range (Nat.log 2 ((N)) + 2)).image (fun m : ℕ => (2 : ℝ) ^ m / 2))
  else {1 / 2}))).filter (fun Nv => Cond35 (N) Nv))).card : ℝ) ≤ ((Nat.log 2 N + 2 : ℕ) : ℝ) ^ 20 := hcR
    _ ≤ (4 * Real.log N) ^ 20 := pow_le_pow_left₀ hpos hl 20
    _ = 4 ^ 20 * Real.log N ^ 20 := by ring




private theorem boxes_cond35_dy (N j : ℕ) : ∀ Nv ∈ (  haveI := Classical.decPred (fun Nv => Cond35 (N) Nv)
  haveI := Classical.decEq ℝ
  (Fintype.piFinset ((fun (k : Fin 20) =>   haveI := Classical.dec ((  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))))
  haveI := Classical.decEq ℝ
  if (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))) then
    (if 10 ≤ k.val then
      (Finset.range (Nat.log 2 ((N)) + 2)).image
        (fun m : ℕ => (((N)) : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1))
    else (Finset.range (Nat.log 2 ((N)) + 2)).image (fun m : ℕ => (2 : ℝ) ^ m / 2))
  else {1 / 2}))).filter (fun Nv => Cond35 (N) Nv)), Cond35 N Nv := by
  classical
  intro Nv h
  skip
  exact (Finset.mem_filter.mp h).2


private theorem dyadicSplit_split_dy : (  ∃ K N₀ : ℝ, ∀ (N : ℕ) (A : ℝ), N₀ ≤ N → 0 ≤ A → A ≤ (N : ℝ) ^ (2 / 3 : ℝ) →
    ∀ j ∈ Finset.Icc 1 10, ∃ ι : Finset (Fin 20 → ℝ),
      (ι.card : ℝ) ≤ K * Real.log N ^ (20 : ℝ) ∧ (∀ Nv ∈ ι, Cond35 N Nv) ∧
      ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (u : ℝ), (N : ℝ) - A ≤ u → u ≤ N →
        (  ∑ n ∈ (Finset.Icc 1 ⌊((u : ℝ))⌋₊).filter (fun n : ℕ => ((N) : ℝ) - ((A : ℝ)) < n),
    (((ArithmeticFunction.log * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ ((j) - 1) *
      muTrunc (((N) : ℝ) ^ (1 / 10 : ℝ)) ^ (j)) n : ℝ) : ℂ) * (χ) n) = ∑ Nv ∈ ι, (  ∑ n ∈ (Fintype.piFinset fun j : Fin 20 => dyad ((Nv) j)).filter
      (fun n => ((N) : ℝ) - ((A : ℝ)) < ∏ j, (n j : ℝ) ∧ ∏ j, (n j : ℝ) ≤ ((u : ℝ))),
    ∏ j : Fin 20, aj (j.val + 1) (n j) * (χ) (n j))) := by
  obtain ⟨N₁, h1⟩ := tuple_dyadic_leaf
  obtain ⟨K, N₂, h2⟩ := boxes_card_leaf
  refine ⟨K, max (max N₁ N₂) 2, ?_⟩
  intro N A hN hA hA' j hj
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : (2 : ℝ) ≤ N := le_trans (le_max_right _ _) hN
  have hN3' : 2 ≤ N := by exact_mod_cast hN3
  refine ⟨(  haveI := Classical.decPred (fun Nv => Cond35 (N) Nv)
  haveI := Classical.decEq ℝ
  (Fintype.piFinset ((fun (k : Fin 20) =>   haveI := Classical.dec ((  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))))
  haveI := Classical.decEq ℝ
  if (  (k).val = 0 ∨ (1 ≤ (k).val ∧ (k).val ≤ (((j))) - 1) ∨ (10 ≤ (k).val ∧ (k).val ≤ 9 + (((j))))) then
    (if 10 ≤ k.val then
      (Finset.range (Nat.log 2 ((N)) + 2)).image
        (fun m : ℕ => (((N)) : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1))
    else (Finset.range (Nat.log 2 ((N)) + 2)).image (fun m : ℕ => (2 : ℝ) ^ m / 2))
  else {1 / 2}))).filter (fun Nv => Cond35 (N) Nv)), h2 N hN2 j hj, boxes_cond35_dy N j, ?_⟩
  intro q χ u hu1 hu2
  rw [hb_tuple_leaf N A j hj hN3' q χ u hu2]
  exact h1 N A hN1 hA hA' j hj q χ u hu1 hu2

end




open Finset Real
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

noncomputable section


private theorem Pn_pos_pt {Nv : Fin 20 → ℝ} {n : Fin 20 → ℕ}
    (hn : n ∈ Fintype.piFinset (fun j : Fin 20 => dyad (Nv j))) : 0 < ( ∏ j, ((n) j : ℝ)) := by
  apply Finset.prod_pos
  intro j _
  have h := Fintype.mem_piFinset.mp hn j
  unfold dyad at h
  have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1
  exact_mod_cast h1

private theorem prod_cpow_pt {ι : Type*} (t : Finset ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (r : ℂ) :
    ∏ i ∈ t, (x i : ℂ) ^ r = (((∏ i ∈ t, x i : ℝ)) : ℂ) ^ r := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (hx a) (Finset.prod_nonneg fun i _ => hx i)]

private theorem jint_integrable_pt (c T y : ℝ) (hc : 0 < c) (hy : 0 < y) :
    IntervalIntegrable (fun t : ℝ => (y : ℂ) ^ ((c : ℂ) + t * Complex.I) /
      ((c : ℂ) + t * Complex.I)) MeasureTheory.volume (-T) T := by
  apply Continuous.intervalIntegrable
  have hcont : Continuous (fun t : ℝ => (c : ℂ) + t * Complex.I) := by fun_prop
  apply Continuous.div (Continuous.const_cpow hcont (Or.inl (by exact_mod_cast hy.ne'))) hcont
  intro t h
  have := congrArg Complex.re h
  simp at this
  linarith


private theorem vline_expand_pt : ∀ (N : ℕ) (A T u : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q)
    (Nv : Fin 20 → ℝ), 0 < (N : ℝ) - A → (N : ℝ) - A ≤ u → 0 < T →
    (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1 + 1 / Real.log N) : ℝ)) : ℂ) + t * Complex.I) *
    (((((u : ℝ)) : ℂ) ^ (((((1 + 1 / Real.log N) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 + 1 / Real.log N) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 + 1 / Real.log N) : ℝ)) : ℂ) + t * Complex.I))) =
      ∑ n ∈ Fintype.piFinset (fun j : Fin 20 => dyad (Nv j)),
        (  ∏ j : Fin 20, aj (j.val + 1) ((n) j) * (χ) ((n) j)) * ((  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), ((((u / ( ∏ j, ((n) j : ℝ))) : ℝ)) : ℂ) ^ (((((1 + 1 / Real.log N) : ℝ)) : ℂ) + t * Complex.I) / (((((1 + 1 / Real.log N) : ℝ)) : ℂ) + t * Complex.I)) -
          (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), ((((((N : ℝ) - A) / ( ∏ j, ((n) j : ℝ))) : ℝ)) : ℂ) ^ (((((1 + 1 / Real.log N) : ℝ)) : ℂ) + t * Complex.I) / (((((1 + 1 / Real.log N) : ℝ)) : ℂ) + t * Complex.I))) := by
  intro N A T u q χ Nv hNA hu hT
  set c : ℝ := 1 + 1 / Real.log N with hcdef
  have hc : 0 < c := by
    have : 0 ≤ 1 / Real.log N := by
      apply div_nonneg zero_le_one; exact Real.log_natCast_nonneg N
    linarith
  have hu0 : 0 < u := lt_of_lt_of_le hNA hu
  have hF : ∀ s : ℂ, Fprod Nv χ s = ∑ n ∈ Fintype.piFinset (fun j : Fin 20 => dyad (Nv j)),
      (  ∏ j : Fin 20, aj (j.val + 1) ((n) j) * (χ) ((n) j)) * ((( ∏ j, ((n) j : ℝ)) : ℝ) : ℂ) ^ (-s) := by
    intro s
    unfold Fprod fj
    rw [Finset.prod_univ_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [← prod_cpow_pt Finset.univ (fun j => (n j : ℝ)) (fun j => Nat.cast_nonneg _)]
    simp
  have hterm : ∀ (n : Fin 20 → ℕ), 0 < ( ∏ j, ((n) j : ℝ)) → ∀ t : ℝ,
      (  ∏ j : Fin 20, aj (j.val + 1) ((n) j) * (χ) ((n) j)) * ((( ∏ j, ((n) j : ℝ)) : ℝ) : ℂ) ^ (-((c : ℂ) + t * Complex.I)) *
        (((u : ℂ) ^ ((c : ℂ) + t * Complex.I) -
          (((N : ℝ) - A : ℝ) : ℂ) ^ ((c : ℂ) + t * Complex.I)) / ((c : ℂ) + t * Complex.I))
      = (  ∏ j : Fin 20, aj (j.val + 1) ((n) j) * (χ) ((n) j)) * (((u / ( ∏ j, ((n) j : ℝ)) : ℝ) : ℂ) ^ ((c : ℂ) + t * Complex.I) /
            ((c : ℂ) + t * Complex.I) -
          (((((N : ℝ) - A) / ( ∏ j, ((n) j : ℝ)) : ℝ)) : ℂ) ^ ((c : ℂ) + t * Complex.I) /
            ((c : ℂ) + t * Complex.I)) := by
    intro n hP t
    rw [Complex.ofReal_div, Complex.ofReal_div,
      Complex.div_cpow_ofReal_nonneg hu0.le hP.le,
      Complex.div_cpow_ofReal_nonneg hNA.le hP.le, Complex.cpow_neg]
    ring
  simp_rw [hF, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hP := Pn_pos_pt hn
    rw [intervalIntegral.integral_congr (fun t _ => hterm n hP t), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (jint_integrable_pt c T _ hc (div_pos hu0 hP))
        (jint_integrable_pt c T _ hc (div_pos hNA hP))]
    ring
  · intro n hn
    have hP := Pn_pos_pt hn
    convert ((jint_integrable_pt c T _ hc (div_pos hu0 hP)).sub
      (jint_integrable_pt c T _ hc (div_pos hNA hP))).const_mul ((  ∏ j : Fin 20, aj (j.val + 1) ((n) j) * (χ) ((n) j))) using 1
    funext t
    exact hterm n hP t


section PerronKernelHelpers

open Complex Filter Topology Set MeasureTheory

private theorem jint_bound_two (y : ℝ) (hy : 0 < y) (hy1 : y ≠ 1) (T : ℝ) (hT : 0 < T) :
    ‖(  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((y : ℝ)) : ℂ) ^ ((((2 : ℝ)) : ℂ) + t * Complex.I) / ((((2 : ℝ)) : ℂ) + t * Complex.I)) - (if 1 < y then 1 else 0)‖ ≤ y ^ 2 / (Real.pi * T * |Real.log y|) := by
  let F : ℂ → ℂ := fun s => (y : ℂ) ^ s / s
  let H : ℝ → ℝ → ℝ → ℂ := fun a b v => ∫ σ in a..b, F ((σ : ℂ) + v * I)
  let V : ℝ → ℂ := fun a => ∫ t in (-T)..T, F ((a : ℂ) + t * I)
  have hF : ∀ s : ℂ, s ≠ 0 → AnalyticAt ℂ F s := by
    intro s hs
    exact (LeanLab.PNTPort.ExplicitPsi1.analyticAt_xpow hy s).div analyticAt_id hs
  have hn : ∀ σ v : ℝ, |v| = T → ‖F ((σ : ℂ) + v * I)‖ ≤ y ^ σ / T := by
    intro σ v hv
    dsimp [F]
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy]
    have hd : T ≤ ‖(σ : ℂ) + v * I‖ := by
      have hh := Complex.abs_im_le_norm ((σ : ℂ) + v * I)
      simpa [hv] using hh
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero, add_zero]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le _) hT hd
  have hnear : (F - fun s : ℂ => 1 / (s - 0)) =O[𝓝[≠] (0 : ℂ)] (1 : ℂ → ℂ) := by
    have hd := (hasDerivAt_id (0 : ℂ)).const_cpow (Or.inl (ofReal_ne_zero.mpr hy.ne'))
    have hh := hd.tendsto_slope_zero
    simp only [id_eq, zero_add, cpow_zero, mul_one, one_mul, smul_eq_mul] at hh
    have he : (F - fun s : ℂ => 1 / (s - 0)) =ᶠ[𝓝[≠] (0 : ℂ)]
        fun s => s⁻¹ * ((y : ℂ) ^ s - 1) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      dsimp [F]
      field_simp
      ring
    exact (hh.congr' he.symm).isBigO_one ℂ
  have hrectL : ∀ a : ℝ, a < 0 → RectangleIntegral' F ⟨a, -T⟩ ⟨2, T⟩ = 1 := by
    intro a ha
    apply ResidueTheoremOnRectangleWithSimplePole' (p := 0) (A := 1)
    · simp; linarith
    · simp; linarith
    · rw [rectangle_mem_nhds_iff]
      simp only [mem_reProdIm, zero_re, zero_im, uIoo_of_le (by linarith : a ≤ 2),
        uIoo_of_le (by linarith : -T ≤ T), Set.mem_Ioo]
      exact ⟨⟨ha, by norm_num⟩, by linarith, hT⟩
    · intro s hs
      exact (hF s hs.2).differentiableAt.differentiableWithinAt
    · exact hnear
  have hrectR : ∀ b : ℝ, 2 ≤ b → RectangleIntegral' F ⟨2, -T⟩ ⟨b, T⟩ = 0 := by
    intro b hb
    have hf : HolomorphicOn F (Rectangle (⟨2, -T⟩ : ℂ) ⟨b, T⟩) := by
      intro s hs
      apply (hF s ?_).differentiableAt.differentiableWithinAt
      intro hz
      simp only [Rectangle, mem_reProdIm, uIcc_of_le (by linarith : (2 : ℝ) ≤ b)] at hs
      have hh := hs.1.1
      rw [hz] at hh
      norm_num at hh
    simp only [RectangleIntegral', hf.vanishesOnRectangle (by rfl), smul_zero]
  have hhl : ∀ a : ℝ, a ≤ 2 → 1 < y → ∀ v : ℝ, |v| = T →
      ‖H a 2 v‖ ≤ y ^ 2 / (T * Real.log y) := by
    intro a ha hyy v hv
    have hdom : IntegrableOn (fun σ : ℝ => y ^ σ / T) (Iic 2) := by
      have hh := (integrableOn_exp_mul_Iic (Real.log_pos hyy) 2).div_const T
      simpa [IntegrableOn, Real.rpow_def_of_pos hy, mul_comm] using hh
    have hsub : Ioc a (2 : ℝ) ⊆ Iic 2 := fun _ h => h.2
    have hh := norm_integral_le_of_norm_le (hdom.mono_set hsub) (by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with σ hσ
      exact hn σ v hv)
    have hh' := setIntegral_mono_set hdom (Filter.Eventually.of_forall (fun σ => by dsimp; positivity))
      (Filter.Eventually.of_forall hsub)
    have he : (∫ σ in Iic (2 : ℝ), y ^ σ / T) = y ^ 2 / (T * Real.log y) := by
      simp_rw [Real.rpow_def_of_pos hy]
      simp_rw [div_eq_mul_inv]
      rw [integral_mul_const]
      have he : (fun σ : ℝ => Real.exp (Real.log y * σ)) = (fun σ : ℝ => Real.exp (σ * Real.log y)) := by funext σ; rw [mul_comm]
      rw [integral_exp_mul_Iic (Real.log_pos hyy)]
      rw [← Real.rpow_def_of_pos hy, Real.rpow_two]
      ring
    have hh0 : ‖H a 2 v‖ ≤ ∫ σ in Ioc a 2, y ^ σ / T := by simpa [H, intervalIntegral.integral_of_le ha] using hh
    exact hh0.trans (hh'.trans_eq he)
  have hhr : ∀ b : ℝ, 2 ≤ b → y < 1 → ∀ v : ℝ, |v| = T →
      ‖H 2 b v‖ ≤ y ^ 2 / (T * -Real.log y) := by
    intro b hb hyy v hv
    have hl : Real.log y < 0 := Real.log_neg hy hyy
    have hdom : IntegrableOn (fun σ : ℝ => y ^ σ / T) (Ioi 2) := by
      have hh := (integrableOn_exp_mul_Ioi hl 2).div_const T
      simpa [IntegrableOn, Real.rpow_def_of_pos hy, mul_comm] using hh
    have hsub : Ioc (2 : ℝ) b ⊆ Ioi 2 := fun _ h => h.1
    have hh := norm_integral_le_of_norm_le (hdom.mono_set hsub) (by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with σ hσ
      exact hn σ v hv)
    have hh' := setIntegral_mono_set hdom (Filter.Eventually.of_forall (fun σ => by dsimp; positivity))
      (Filter.Eventually.of_forall hsub)
    have he : (∫ σ in Ioi (2 : ℝ), y ^ σ / T) = y ^ 2 / (T * -Real.log y) := by
      simp_rw [Real.rpow_def_of_pos hy]
      simp_rw [div_eq_mul_inv]
      rw [integral_mul_const]
      have he : (fun σ : ℝ => Real.exp (Real.log y * σ)) = (fun σ : ℝ => Real.exp (σ * Real.log y)) := by funext σ; rw [mul_comm]
      rw [integral_exp_mul_Ioi hl]
      rw [← Real.rpow_def_of_pos hy, Real.rpow_two]
      ring
    have hh0 : ‖H 2 b v‖ ≤ ∫ σ in Ioc 2 b, y ^ σ / T := by simpa [H, intervalIntegral.integral_of_le hb] using hh
    exact hh0.trans (hh'.trans_eq he)
  have hV : ∀ a : ℝ, 1 ≤ |a| → ‖V a‖ ≤ 2 * T * y ^ a := by
    intro a ha
    have hh : ∀ t ∈ Set.uIoc (-T) T, ‖F ((a : ℂ) + t * I)‖ ≤ y ^ a := by
      intro t _
      have hd : 1 ≤ ‖(a : ℂ) + t * I‖ := by
        have h := Complex.abs_re_le_norm ((a : ℂ) + t * I)
        have hre : ((a : ℂ) + t * I).re = a := by simp
        rw [hre] at h
        exact ha.trans h
      dsimp [F]
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy]
      simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero, add_zero]
      exact div_le_self (Real.rpow_nonneg hy.le _) hd
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hh
    have he : |T - -T| = 2 * T := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by linarith)]
    rw [he] at h
    exact h.trans_eq (by ring)
  let c : ℂ := (2 * (Real.pi : ℂ) * I)⁻¹
  have hcI : c * I = ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
    have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    dsimp [c]
    push_cast
    field_simp
  have hcn : ‖c‖ = 1 / (2 * Real.pi) := by
    simp [c, Real.norm_eq_abs, abs_of_pos Real.pi_pos, one_div]
  have hpK : (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((y : ℝ)) : ℂ) ^ ((((2 : ℝ)) : ℂ) + t * Complex.I) / ((((2 : ℝ)) : ℂ) + t * Complex.I)) = c * I * V 2 := by
    have hX : (∫ t in (-T)..T, (y : ℂ) ^ (((2 : ℝ) : ℂ) + t * I) /
        (((2 : ℝ) : ℂ) + t * I)) = V 2 := by
      simp only [V]
      apply intervalIntegral.integral_congr
      intro t _
      simp only [F]
    rw [hcI, hX, one_div]
    push_cast
    try ring
  let D : ℝ := y ^ 2 / (T * |Real.log y|)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  rcases lt_or_gt_of_ne hy1 with hyy | hyy
  · simp only [not_lt.mpr hyy.le, ↓reduceIte, sub_zero]
    have hl : Real.log y < 0 := Real.log_neg hy hyy
    have hhs : ∀ b : ℝ, 2 ≤ b → ∀ v : ℝ, |v| = T → ‖H 2 b v‖ ≤ D := by
      intro b hb v hv
      simpa [D, abs_of_neg hl] using hhr b hb hyy v hv
    have hbound : ∀ n : ℕ, ‖(  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((y : ℝ)) : ℂ) ^ ((((2 : ℝ)) : ℂ) + t * Complex.I) / ((((2 : ℝ)) : ℂ) + t * Complex.I))‖ ≤ (2 * T * y ^ ((n : ℝ) + 3) + 2 * D) / (2 * Real.pi) := by
      intro n
      let b : ℝ := n + 3
      have hb : 2 ≤ b := by dsimp [b]; have := Nat.cast_nonneg (α := ℝ) n; linarith
      have hId := hrectR b hb
      have hId : c * (H 2 b (-T) - H 2 b T + I * V b - I * V 2) = 0 := by
        simpa only [RectangleIntegral', RectangleIntegral, HIntegral, VIntegral,
          smul_eq_mul, one_div, c, H, V] using hId
      have he : (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((y : ℝ)) : ℂ) ^ ((((2 : ℝ)) : ℂ) + t * Complex.I) / ((((2 : ℝ)) : ℂ) + t * Complex.I)) = c * (H 2 b (-T) - H 2 b T + I * V b) := by
        rw [hpK]
        linear_combination -hId
      have hnorm : ‖H 2 b (-T) - H 2 b T + I * V b‖ ≤ ‖H 2 b (-T)‖ + ‖H 2 b T‖ + ‖V b‖ := by
        exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (by simp))
      have hv := hV b (by rw [abs_of_nonneg (by linarith)]; linarith)
      have hh1 := hhs b hb (-T) (by rw [abs_neg, abs_of_pos hT])
      have hh2 := hhs b hb T (abs_of_pos hT)
      rw [he, norm_mul, hcn]
      calc
        _ ≤ (1 / (2 * Real.pi)) * (D + D + 2 * T * y ^ b) := by gcongr; linarith
        _ = _ := by dsimp [b]; ring
    have hp : Tendsto (fun n : ℕ => y ^ ((n : ℝ) + 3)) atTop (𝓝 0) := by
      have he : ∀ n : ℕ, y ^ ((n : ℝ) + 3) = y ^ n * y ^ (3 : ℕ) := by
        intro n
        rw [Real.rpow_add hy, Real.rpow_natCast]
        norm_cast
      simp_rw [he]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hy.le hyy).mul_const (y ^ 3)
    have hh := ((hp.const_mul (2 * T)).add_const (2 * D)).div_const (2 * Real.pi)
    have hfinal : (0 + 2 * D) / (2 * Real.pi) = y ^ 2 / (Real.pi * T * |Real.log y|) := by
      dsimp [D]
      field_simp
      ring
    simp only [mul_zero] at hh
    rw [hfinal] at hh
    exact ge_of_tendsto' hh hbound
  · simp only [hyy, ↓reduceIte]
    have hl : 0 < Real.log y := Real.log_pos hyy
    have hhs : ∀ a : ℝ, a ≤ 2 → ∀ v : ℝ, |v| = T → ‖H a 2 v‖ ≤ D := by
      intro a ha v hv
      simpa [D, abs_of_pos hl] using hhl a ha hyy v hv
    have hbound : ∀ n : ℕ, ‖(  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((y : ℝ)) : ℂ) ^ ((((2 : ℝ)) : ℂ) + t * Complex.I) / ((((2 : ℝ)) : ℂ) + t * Complex.I)) - 1‖ ≤ (2 * T * y ^ (-((n : ℝ) + 1)) + 2 * D) / (2 * Real.pi) := by
      intro n
      let a : ℝ := -((n : ℝ) + 1)
      have ha : a < 0 := by dsimp [a]; have := Nat.cast_nonneg (α := ℝ) n; linarith
      have hId := hrectL a ha
      have hId : c * (H a 2 (-T) - H a 2 T + I * V 2 - I * V a) = 1 := by
        simpa only [RectangleIntegral', RectangleIntegral, HIntegral, VIntegral,
          smul_eq_mul, one_div, c, H, V] using hId
      have he : (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((y : ℝ)) : ℂ) ^ ((((2 : ℝ)) : ℂ) + t * Complex.I) / ((((2 : ℝ)) : ℂ) + t * Complex.I)) - 1 = c * (I * V a - H a 2 (-T) + H a 2 T) := by
        rw [hpK]
        linear_combination hId
      have hnorm : ‖I * V a - H a 2 (-T) + H a 2 T‖ ≤ ‖V a‖ + ‖H a 2 (-T)‖ + ‖H a 2 T‖ := by
        exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (by simp)) le_rfl)
      have hv := hV a (by rw [abs_of_neg ha]; dsimp [a]; have := Nat.cast_nonneg (α := ℝ) n; linarith)
      have hh1 := hhs a (by linarith) (-T) (by rw [abs_neg, abs_of_pos hT])
      have hh2 := hhs a (by linarith) T (abs_of_pos hT)
      rw [he, norm_mul, hcn]
      calc
        _ ≤ (1 / (2 * Real.pi)) * (2 * T * y ^ a + D + D) := by gcongr; linarith
        _ = _ := by dsimp [a]; ring
    have hp : Tendsto (fun n : ℕ => y ^ (-((n : ℝ) + 1))) atTop (𝓝 0) := by
      have he : ∀ n : ℕ, y ^ (-((n : ℝ) + 1)) = (y⁻¹) ^ n * y⁻¹ := by
        intro n
        rw [Real.rpow_neg hy.le, Real.rpow_add hy, Real.rpow_natCast, Real.rpow_one,
          mul_inv, inv_pow]
      simp_rw [he]
      have hiy : y⁻¹ < 1 := (inv_lt_one₀ hy).mpr hyy
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hy.le) hiy).mul_const y⁻¹
    have hh := ((hp.const_mul (2 * T)).add_const (2 * D)).div_const (2 * Real.pi)
    have hfinal : (0 + 2 * D) / (2 * Real.pi) = y ^ 2 / (Real.pi * T * |Real.log y|) := by
      dsimp [D]
      field_simp
      ring
    simp only [mul_zero] at hh
    rw [hfinal] at hh
    exact ge_of_tendsto' hh hbound




private theorem jint_rescale {y c T : ℝ} (hy : 0 < y) (hc : 0 < c) :
    (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((y : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I)) = (  (1 / (2 * π) : ℂ) * ∫ t in (-(((T / (c / 2)) : ℝ)))..(((T / (c / 2)) : ℝ)), ((((y ^ (c / 2)) : ℝ)) : ℂ) ^ ((((2 : ℝ)) : ℂ) + t * Complex.I) / ((((2 : ℝ)) : ℂ) + t * Complex.I)) := by
  let a : ℝ := c / 2
  let z : ℝ := y ^ a
  have ha : 0 < a := by dsimp [a]; positivity
  have hz : 0 < z := Real.rpow_pos_of_pos hy a
  have hpower (u : ℝ) :
      (y : ℂ) ^ ((c : ℂ) + ((a * u : ℝ) : ℂ) * I) =
        (z : ℂ) ^ ((2 : ℂ) + u * I) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hz.ne')]
    rw [← Complex.ofReal_log hy.le, ← Complex.ofReal_log hz.le]
    dsimp [z]
    rw [Real.log_rpow hy]
    push_cast
    congr 1
    dsimp [a]
    push_cast
    ring
  have hden (u : ℝ) : (c : ℂ) + ((a * u : ℝ) : ℂ) * I =
      (a : ℂ) * ((2 : ℂ) + u * I) := by
    dsimp [a]
    push_cast
    ring
  have hterm (u : ℝ) : (a : ℂ) *
      ((y : ℂ) ^ ((c : ℂ) + ((a * u : ℝ) : ℂ) * I) /
        ((c : ℂ) + ((a * u : ℝ) : ℂ) * I)) =
      (z : ℂ) ^ ((2 : ℂ) + u * I) / ((2 : ℂ) + u * I) := by
    rw [hpower, hden, ← mul_div_assoc]
    exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr ha.ne')
  let f : ℝ → ℂ := fun t => (y : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I)
  have hs := intervalIntegral.smul_integral_comp_mul_left (a := -T / a) (b := T / a) f a
  have hl : a * (-T / a) = -T := by field_simp
  have hr : a * (T / a) = T := by field_simp
  rw [hl, hr] at hs
  have heq : (∫ u : ℝ in (-T / a)..(T / a),
      (z : ℂ) ^ ((2 : ℂ) + u * I) / ((2 : ℂ) + u * I)) =
      ∫ t : ℝ in (-T)..T, f t := by
    calc
      _ = ∫ u : ℝ in (-T / a)..(T / a), (a : ℂ) * f (a * u) := by
        apply intervalIntegral.integral_congr
        intro u _
        exact (hterm u).symm
      _ = (a : ℂ) * ∫ u : ℝ in (-T / a)..(T / a), f (a * u) := by
        rw [intervalIntegral.integral_const_mul]
      _ = _ := by rw [← Complex.real_smul]; exact hs
  change (1 / (2 * Real.pi) : ℂ) * (∫ t in (-T)..T, f t) =
    (1 / (2 * Real.pi) : ℂ) * ∫ u : ℝ in (-(T / a))..(T / a),
      (z : ℂ) ^ ((2 : ℂ) + u * I) / ((2 : ℂ) + u * I)
  rw [← neg_div, heq]

private theorem jint_remainder_bound {y c T : ℝ} (hy : 0 < y) (hy1 : y ≠ 1) (hc : 0 < c)
    (hT : 0 < T) :
    ‖(  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((y : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I)) - (if 1 < y then 1 else 0)‖ ≤
      y ^ c / (Real.pi * T * |Real.log y|) := by
  have hscale : (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((y : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I)) = (  (1 / (2 * π) : ℂ) * ∫ t in (-(((T / (c / 2)) : ℝ)))..(((T / (c / 2)) : ℝ)), ((((y ^ (c / 2)) : ℝ)) : ℂ) ^ ((((2 : ℝ)) : ℂ) + t * Complex.I) / ((((2 : ℝ)) : ℂ) + t * Complex.I)) := jint_rescale hy hc
  let a : ℝ := c / 2
  let z : ℝ := y ^ a
  have ha : 0 < a := by dsimp [a]; positivity
  have hz : 0 < z := Real.rpow_pos_of_pos hy a
  have hlog : Real.log z = a * Real.log y := Real.log_rpow hy a
  have hbranch : (1 < z) ↔ (1 < y) := by
    rw [Real.one_lt_rpow_iff_of_pos hy]
    simp [ha, ha.not_gt]
  have hz1 : z ≠ 1 := by
    intro h
    have hh := congrArg Real.log h
    rw [hlog, Real.log_one] at hh
    exact (mul_ne_zero ha.ne' (Real.log_ne_zero_of_pos_of_ne_one hy hy1)) hh
  have h := jint_bound_two z hz hz1 (T / a) (div_pos hT ha)
  rw [hscale]
  have hpow : z ^ 2 = y ^ c := by
    dsimp [z]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    congr 1
    dsimp [a]
    ring
  simp only [hbranch, hpow, hlog, abs_mul, abs_of_pos ha] at h
  have hden : Real.pi * (T / a) * (a * |Real.log y|) = Real.pi * T * |Real.log y| := by
    field_simp
  rw [hden] at h
  exact h


private theorem jint_at_one {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    ‖(  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((1 : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I)) - 1 / 2‖ ≤ c / T := by
  have hn : ∀ t : ℝ, (c : ℂ) + t * I ≠ 0 := by
    intro t h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hcont : Continuous (fun t : ℝ => (1 : ℂ) / ((c : ℂ) + t * I)) := by
    exact continuous_const.div (by fun_prop) hn
  have hint : IntervalIntegrable (fun t : ℝ => (1 : ℂ) / ((c : ℂ) + t * I))
      MeasureTheory.volume (-T) T := hcont.intervalIntegrable (-T) T
  have hre : (∫ t : ℝ in (-T)..T, (1 : ℂ) / ((c : ℂ) + t * I)).re =
      2 * Real.arctan (T / c) := by
    calc
      _ = ∫ t : ℝ in (-T)..T, ((1 : ℂ) / ((c : ℂ) + t * I)).re :=
        (Complex.reCLM.intervalIntegral_comp_comm hint).symm
      _ = ∫ t : ℝ in (-T)..T, c / (c ^ 2 + t ^ 2) := by
        congr 1
        funext t
        simp [Complex.div_re, Complex.normSq_apply, pow_two]
      _ = _ := by rw [integral_div_sq_add_sq, neg_div, Real.arctan_neg]; ring
  have him : (∫ t : ℝ in (-T)..T, (1 : ℂ) / ((c : ℂ) + t * I)).im = 0 := by
    calc
      _ = ∫ t : ℝ in (-T)..T, ((1 : ℂ) / ((c : ℂ) + t * I)).im :=
        (Complex.imCLM.intervalIntegral_comp_comm hint).symm
      _ = ∫ t : ℝ in (-T)..T, -(t / (c ^ 2 + t ^ 2)) := by
        congr 1
        funext t
        simp [Complex.div_im, Complex.normSq_apply, pow_two, neg_div]
      _ = _ := by
        rw [intervalIntegral.integral_neg, integral_id_div_sq_add_sq hc.ne']
        simp
  have hval : (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((1 : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I)) = ((Real.arctan (T / c) / Real.pi : ℝ) : ℂ) := by
    simp only [Complex.ofReal_one, Complex.one_cpow]
    have hfac : (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
    rw [hfac]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        zero_mul, sub_zero, hre]
      ring
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        zero_mul, add_zero, him]
  have hdiff : (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((1 : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I)) - 1 / 2 = ((Real.arctan (T / c) / Real.pi - 1 / 2 : ℝ) : ℂ) := by
    rw [hval]
    push_cast
    rfl
  rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
  have hupper : Real.arctan (T / c) / Real.pi ≤ 1 / 2 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.arctan_lt_pi_div_two (T / c)]
  rw [abs_of_nonpos (by linarith)]
  have hinv : Real.arctan (c / T) = Real.pi / 2 - Real.arctan (T / c) := by
    simpa only [inv_div] using Real.arctan_inv_of_pos (div_pos hT hc)
  have heq : -(Real.arctan (T / c) / Real.pi - 1 / 2) = Real.arctan (c / T) / Real.pi := by
    rw [hinv]
    field_simp
    ring
  rw [heq]
  exact (div_le_div_of_nonneg_right (Real.arctan_le_self (by positivity))
    Real.pi_pos.le).trans (div_le_self (by positivity) (by linarith [Real.pi_gt_three]))


private theorem jint_gt_one_large {y c T : ℝ} (hy : 1 < y) (hc : 0 < c) (hT : 0 < T)
    (hlarge : 1 ≤ T * Real.log y) :
    ‖(  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((y : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I)) - 1‖ ≤ y ^ c * min 1 (1 / (T * Real.log y)) := by
  have hy0 : 0 < y := by linarith
  have hlog : 0 < Real.log y := Real.log_pos hy
  have hd : 0 < T * Real.log y := mul_pos hT hlog
  have h := jint_remainder_bound (c := c) (T := T) hy0 (ne_of_gt hy) hc hT
  simp only [hy, ite_true, abs_of_pos hlog] at h
  refine h.trans ?_
  rw [min_eq_right ((div_le_one hd).mpr hlarge)]
  calc
    y ^ c / (Real.pi * T * Real.log y) = (y ^ c / (T * Real.log y)) / Real.pi := by ring
    _ ≤ y ^ c / (T * Real.log y) := div_le_self (by positivity) (by linarith [Real.pi_gt_three])
    _ = _ := by ring

private theorem jint_lt_one_large {y c T : ℝ} (hy0 : 0 < y) (hy : y < 1) (hc : 0 < c)
    (hT : 0 < T) (hlarge : 1 ≤ T * |Real.log y|) :
    ‖(  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((y : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I))‖ ≤ y ^ c * min 1 (1 / (T * |Real.log y|)) := by
  have hlog : 0 < |Real.log y| := abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hy0 (ne_of_lt hy))
  have hd : 0 < T * |Real.log y| := mul_pos hT hlog
  have h := jint_remainder_bound (c := c) (T := T) hy0 (ne_of_lt hy) hc hT
  simp only [not_lt_of_ge hy.le, ite_false, sub_zero] at h
  refine h.trans ?_
  rw [min_eq_right ((div_le_one hd).mpr hlarge)]
  calc
    y ^ c / (Real.pi * T * |Real.log y|) = (y ^ c / (T * |Real.log y|)) / Real.pi := by ring
    _ ≤ y ^ c / (T * |Real.log y|) := div_le_self (by positivity) (by linarith [Real.pi_gt_three])
    _ = _ := by ring

private theorem jint_norm_small {y c T : ℝ} (hy : 0 < y) (hc : 0 < c) (hT : 0 < T)
    (hsmall : T * |Real.log y| ≤ 1) : ‖(  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((y : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I))‖ ≤ y ^ c := by
  let f : ℝ → ℂ := fun t => (y : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I)
  let A : ℝ → ℝ := fun t => (c * Real.cos (t * Real.log y) + t * Real.sin (t * Real.log y)) / (c ^ 2 + t ^ 2)
  let B : ℝ → ℝ := fun t => (c * Real.sin (t * Real.log y) - t * Real.cos (t * Real.log y)) / (c ^ 2 + t ^ 2)
  have hyp : 0 < y ^ c := Real.rpow_pos_of_pos hy c
  have hden (t : ℝ) : 0 < c ^ 2 + t ^ 2 := by nlinarith [sq_nonneg t]
  have hpow (t : ℝ) : (y : ℂ) ^ ((c : ℂ) + t * I) =
      ((y ^ c : ℝ) : ℂ) * ((Real.cos (t * Real.log y) : ℂ) + (Real.sin (t * Real.log y) : ℂ) * I) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'), ← Complex.ofReal_log hy.le]
    have he : ((Real.log y : ℝ) : ℂ) * ((c : ℂ) + t * I) =
        ((Real.log y * c : ℝ) : ℂ) + ((t * Real.log y : ℝ) : ℂ) * I := by push_cast; ring
    rw [he, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.rpow_def_of_pos hy]
  have hre (t : ℝ) : (f t).re = y ^ c * A t := by
    dsimp [f, A]
    rw [hpow]
    simp only [Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.normSq_apply, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add,
      sub_zero, zero_sub, pow_two]
    ring
  have him (t : ℝ) : (f t).im = y ^ c * B t := by
    dsimp [f, B]
    rw [hpow]
    simp only [Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.normSq_apply, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add,
      sub_zero, zero_sub, pow_two]
    ring
  have hodd (t : ℝ) : (f (-t)).im = -(f t).im := by
    rw [him, him]
    dsimp [B]
    simp only [neg_mul, Real.sin_neg, Real.cos_neg, neg_sq]
    ring
  have hi0 : (∫ t : ℝ in (-T)..T, (f t).im) = 0 := by
    have h := intervalIntegral.integral_comp_neg (a := -T) (b := T) (fun t => (f t).im)
    simp only [hodd, neg_neg, intervalIntegral.integral_neg] at h
    linarith
  have hn (t : ℝ) : (c : ℂ) + t * I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hcont : Continuous f := by
    dsimp [f]
    apply Continuous.div ?_ (by fun_prop) hn
    simp_rw [hpow]
    fun_prop
  have hint : IntervalIntegrable f MeasureTheory.volume (-T) T :=
    hcont.intervalIntegrable (-T) T
  have hJI : (∫ t in (-T)..T, f t).im = 0 := by
    calc
      _ = ∫ t : ℝ in (-T)..T, (f t).im := (Complex.imCLM.intervalIntegral_comp_comm hint).symm
      _ = 0 := hi0
  have hpoint (t : ℝ) : |(f t).re| ≤ y ^ c * (c / (c ^ 2 + t ^ 2) + |Real.log y|) := by
    rw [hre, abs_mul, abs_of_pos hyp]
    apply mul_le_mul_of_nonneg_left _ hyp.le
    dsimp [A]
    rw [abs_div, abs_of_pos (hden t), div_le_iff₀ (hden t)]
    have hcos : |c * Real.cos (t * Real.log y)| ≤ c := by
      rw [abs_mul, abs_of_pos hc]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hc.le).trans_eq (mul_one c)
    have hsin : |t * Real.sin (t * Real.log y)| ≤ t ^ 2 * |Real.log y| := by
      rw [abs_mul]
      have h := mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := t * Real.log y)) (abs_nonneg t)
      rw [abs_mul] at h
      nlinarith [sq_abs t]
    have htri := abs_add_le (c * Real.cos (t * Real.log y)) (t * Real.sin (t * Real.log y))
    have hcancel : c / (c ^ 2 + t ^ 2) * (c ^ 2 + t ^ 2) = c := div_mul_cancel₀ _ (hden t).ne'
    nlinarith [mul_nonneg (sq_nonneg c) (abs_nonneg (Real.log y))]
  have hquot : Continuous (fun t : ℝ => c / (c ^ 2 + t ^ 2)) :=
    continuous_const.div (by fun_prop) (fun t => (hden t).ne')
  have hg : Continuous (fun t : ℝ => y ^ c * (c / (c ^ 2 + t ^ 2) + |Real.log y|)) :=
    continuous_const.mul (hquot.add continuous_const)
  have hbound : |∫ t in (-T)..T, (f t).re| ≤
      ∫ t in (-T)..T, y ^ c * (c / (c ^ 2 + t ^ 2) + |Real.log y|) := by
    calc
      _ ≤ ∫ t in (-T)..T, |(f t).re| := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (f := fun t => (f t).re) (by linarith : -T ≤ T)
      _ ≤ _ := intervalIntegral.integral_mono_on (by linarith)
        ((Complex.continuous_re.comp hcont).abs.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
        (fun t _ => hpoint t)
  have heval : (∫ t in (-T)..T, y ^ c * (c / (c ^ 2 + t ^ 2) + |Real.log y|)) =
      y ^ c * (2 * Real.arctan (T / c) + 2 * T * |Real.log y|) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hquot.intervalIntegrable _ _) intervalIntegrable_const,
      integral_div_sq_add_sq]
    simp only [neg_div, Real.arctan_neg, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [heval] at hbound
  have hR : |∫ t in (-T)..T, (f t).re| ≤ y ^ c * (Real.pi + 2) := by
    refine hbound.trans (mul_le_mul_of_nonneg_left ?_ hyp.le)
    linarith [Real.arctan_lt_pi_div_two (T / c)]
  have hJ : (∫ t in (-T)..T, f t) = ((∫ t in (-T)..T, (f t).re : ℝ) : ℂ) := by
    apply Complex.ext
    · exact (Complex.reCLM.intervalIntegral_comp_comm hint).symm
    · simpa only [Complex.ofReal_im] using hJI
  have hfac : (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
  change ‖(1 / (2 * Real.pi) : ℂ) * ∫ t in (-T)..T, f t‖ ≤ _
  rw [hJ, hfac, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (show 0 < (1 / (2 * Real.pi) : ℝ) by positivity)]
  rw [one_div, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  exact hR.trans (mul_le_mul_of_nonneg_left (by linarith [Real.pi_gt_three]) hyp.le)

private theorem jint_gt_one_small {y c T : ℝ} (hy : 1 < y) (hc : 0 < c) (hT : 0 < T)
    (hsmall : T * Real.log y ≤ 1) : ‖(  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((y : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I)) - 1‖ ≤ y ^ c := by
  have hy0 : 0 < y := by linarith
  let f : ℝ → ℂ := fun t => (y : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I)
  let A : ℝ → ℝ := fun t => (c * Real.cos (t * Real.log y) + t * Real.sin (t * Real.log y)) / (c ^ 2 + t ^ 2)
  let B : ℝ → ℝ := fun t => (c * Real.sin (t * Real.log y) - t * Real.cos (t * Real.log y)) / (c ^ 2 + t ^ 2)
  have hyp : 0 < y ^ c := Real.rpow_pos_of_pos hy0 c
  have hden (t : ℝ) : 0 < c ^ 2 + t ^ 2 := by nlinarith [sq_nonneg t]
  have hpow (t : ℝ) : (y : ℂ) ^ ((c : ℂ) + t * I) =
      ((y ^ c : ℝ) : ℂ) * ((Real.cos (t * Real.log y) : ℂ) + (Real.sin (t * Real.log y) : ℂ) * I) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy0.ne'), ← Complex.ofReal_log hy0.le]
    have he : ((Real.log y : ℝ) : ℂ) * ((c : ℂ) + t * I) =
        ((Real.log y * c : ℝ) : ℂ) + ((t * Real.log y : ℝ) : ℂ) * I := by push_cast; ring
    rw [he, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.rpow_def_of_pos hy0]
  have hre (t : ℝ) : (f t).re = y ^ c * A t := by
    dsimp [f, A]
    rw [hpow]
    simp only [Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.normSq_apply, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add,
      sub_zero, zero_sub, pow_two]
    ring
  have him (t : ℝ) : (f t).im = y ^ c * B t := by
    dsimp [f, B]
    rw [hpow]
    simp only [Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.normSq_apply, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add,
      sub_zero, zero_sub, pow_two]
    ring
  have hodd (t : ℝ) : (f (-t)).im = -(f t).im := by
    rw [him, him]
    dsimp [B]
    simp only [neg_mul, Real.sin_neg, Real.cos_neg, neg_sq]
    ring
  have hi0 : (∫ t : ℝ in (-T)..T, (f t).im) = 0 := by
    have h := intervalIntegral.integral_comp_neg (a := -T) (b := T) (fun t => (f t).im)
    simp only [hodd, neg_neg, intervalIntegral.integral_neg] at h
    linarith
  have hn (t : ℝ) : (c : ℂ) + t * I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hcont : Continuous f := by
    dsimp [f]
    apply Continuous.div ?_ (by fun_prop) hn
    simp_rw [hpow]
    fun_prop
  have hint : IntervalIntegrable f MeasureTheory.volume (-T) T :=
    hcont.intervalIntegrable (-T) T
  have hJI : (∫ t in (-T)..T, f t).im = 0 := by
    calc
      _ = ∫ t : ℝ in (-T)..T, (f t).im := (Complex.imCLM.intervalIntegral_comp_comm hint).symm
      _ = 0 := hi0
  have hlog : 0 < Real.log y := Real.log_pos hy
  have hnonneg : 0 ≤ ∫ t in (-T)..T, (f t).re := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro t ht
    have hat : |t| ≤ T := abs_le.mpr ht
    have hphase : |t * Real.log y| ≤ 1 := by
      rw [abs_mul, abs_of_pos hlog]
      exact (mul_le_mul_of_nonneg_right hat hlog.le).trans hsmall
    have hcos : 0 ≤ Real.cos (t * Real.log y) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp hphase).1, Real.pi_gt_three],
        by linarith [(abs_le.mp hphase).2, Real.pi_gt_three]⟩
    have hsin : 0 ≤ t * Real.sin (t * Real.log y) := by
      rcases le_or_gt 0 t with ht0 | ht0
      · exact mul_nonneg ht0 (Real.sin_nonneg_of_nonneg_of_le_pi
          (mul_nonneg ht0 hlog.le) (by linarith [(abs_le.mp hphase).2, Real.pi_gt_three]))
      · exact mul_nonneg_of_nonpos_of_nonpos ht0.le
          (Real.sin_nonpos_of_nonpos_of_neg_pi_le
            (mul_nonpos_of_nonpos_of_nonneg ht0.le hlog.le)
            (by linarith [(abs_le.mp hphase).1, Real.pi_gt_three]))
    rw [hre]
    apply mul_nonneg hyp.le
    dsimp [A]
    exact div_nonneg (add_nonneg (mul_nonneg hc.le hcos) hsin) (hden t).le
  have hJ : (∫ t in (-T)..T, f t) = ((∫ t in (-T)..T, (f t).re : ℝ) : ℂ) := by
    apply Complex.ext
    · exact (Complex.reCLM.intervalIntegral_comp_comm hint).symm
    · simpa only [Complex.ofReal_im] using hJI
  have hfac : (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
  have hval : (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((y : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I)) = (((1 / (2 * Real.pi)) * ∫ t in (-T)..T, (f t).re : ℝ) : ℂ) := by
    change (1 / (2 * Real.pi) : ℂ) * (∫ t in (-T)..T, f t) = _
    rw [hJ, hfac, Complex.ofReal_mul]
  let R : ℝ := (1 / (2 * Real.pi)) * ∫ t in (-T)..T, (f t).re
  have hR0 : 0 ≤ R := mul_nonneg (by positivity) hnonneg
  have hnorm := jint_norm_small hy0 hc hT (by simpa only [abs_of_pos hlog] using hsmall)
  have hR : R ≤ y ^ c := by
    rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR0] at hnorm
    exact hnorm
  have hy1 : 1 ≤ y ^ c := Real.one_le_rpow hy.le hc.le
  have hdiff : (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((y : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I)) - 1 = ((R - 1 : ℝ) : ℂ) := by
    rw [hval]
    dsimp [R]
    push_cast
    rfl
  rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

private theorem jint_gt_one {y c T : ℝ} (hy : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    ‖(  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((y : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I)) - 1‖ ≤ y ^ c * min 1 (1 / (T * Real.log y)) := by
  by_cases hlarge : 1 ≤ T * Real.log y
  · exact jint_gt_one_large hy hc hT hlarge
  · have hs : T * Real.log y ≤ 1 := (lt_of_not_ge hlarge).le
    have hd : 0 < T * Real.log y := mul_pos hT (Real.log_pos hy)
    rw [min_eq_left ((one_le_div hd).mpr hs), mul_one]
    exact jint_gt_one_small hy hc hT hs

private theorem jint_lt_one {y c T : ℝ} (hy0 : 0 < y) (hy : y < 1) (hc : 0 < c) (hT : 0 < T) :
    ‖(  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((y : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I))‖ ≤ y ^ c * min 1 (1 / (T * |Real.log y|)) := by
  by_cases hlarge : 1 ≤ T * |Real.log y|
  · exact jint_lt_one_large hy0 hy hc hT hlarge
  · have hs : T * |Real.log y| ≤ 1 := (lt_of_not_ge hlarge).le
    have hd : 0 < T * |Real.log y| := mul_pos hT
      (abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hy0 (ne_of_lt hy)))
    rw [min_eq_left ((one_le_div hd).mpr hs), mul_one]
    exact jint_norm_small hy0 hc hT hs


private theorem perron_single_leaf_pt : ∀ c T y : ℝ, 0 < c → 0 < T → 0 < y →
    ‖( if 1 ≤ ((y : ℝ)) then 1 else 0) - (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((y : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I))‖ ≤ (  if ((y : ℝ)) = 1 then 1 / 2 + ((c : ℝ)) / ((T : ℝ)) else 2 * ((y : ℝ)) ^ ((c : ℝ)) * min 1 (1 / (((T : ℝ)) * |Real.log ((y : ℝ))|))) := by
  intro c T y hc hT hy
  rw [norm_sub_rev]
  rcases lt_trichotomy y 1 with hy1 | hy1 | hy1
  · have hHs : ( if 1 ≤ ((y : ℝ)) then (1:ℂ) else 0) = 0 := by
      rw [if_neg (not_le.mpr hy1)]
    have hB : (  if ((y : ℝ)) = 1 then 1 / 2 + ((c : ℝ)) / ((T : ℝ)) else 2 * ((y : ℝ)) ^ ((c : ℝ)) * min 1 (1 / (((T : ℝ)) * |Real.log ((y : ℝ))|))) = 2 * y ^ c * min 1 (1 / (T * |Real.log y|)) := by
      rw [if_neg (ne_of_lt hy1)]
    rw [hHs, hB, sub_zero]
    refine (jint_lt_one hy hy1 hc hT).trans ?_
    have hmin : 0 ≤ min 1 (1 / (T * |Real.log y|)) :=
      le_min zero_le_one (by positivity)
    have hyc : 0 ≤ y ^ c := Real.rpow_nonneg hy.le c
    have h0 : 0 ≤ y ^ c * min 1 (1 / (T * |Real.log y|)) := mul_nonneg hyc hmin
    nlinarith [h0]
  · subst hy1
    have hHs : ( if 1 ≤ ((1 : ℝ)) then (1:ℂ) else 0) = 1 := by
      rw [if_pos le_rfl]
    have hB : (  if ((1 : ℝ)) = 1 then 1 / 2 + ((c : ℝ)) / ((T : ℝ)) else 2 * ((1 : ℝ)) ^ ((c : ℝ)) * min 1 (1 / (((T : ℝ)) * |Real.log ((1 : ℝ))|))) = 1 / 2 + c / T := by
      rw [if_pos rfl]
    rw [hHs, hB]
    have h1 := jint_at_one hc hT
    have he : (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((1 : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I)) - 1 = ((  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((1 : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I)) - 1 / 2) + ((1 / 2 : ℂ) - 1) := by ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    have h2 : ‖((1 / 2 : ℂ) - 1)‖ = 1 / 2 := by
      rw [show (1 / 2 : ℂ) - 1 = -((1 / 2 : ℝ) : ℂ) by push_cast; ring, norm_neg,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [h2]
    linarith
  · have hHs : ( if 1 ≤ ((y : ℝ)) then (1:ℂ) else 0) = 1 := by
      rw [if_pos hy1.le]
    have hlog : 0 < Real.log y := Real.log_pos hy1
    have hB : (  if ((y : ℝ)) = 1 then 1 / 2 + ((c : ℝ)) / ((T : ℝ)) else 2 * ((y : ℝ)) ^ ((c : ℝ)) * min 1 (1 / (((T : ℝ)) * |Real.log ((y : ℝ))|))) = 2 * y ^ c * min 1 (1 / (T * Real.log y)) := by
      rw [if_neg (ne_of_gt hy1), abs_of_pos hlog]
    rw [hHs, hB]
    refine (jint_gt_one hy1 hc hT).trans ?_
    have hmin : 0 ≤ min 1 (1 / (T * Real.log y)) :=
      le_min zero_le_one (by positivity)
    have hyc : 0 ≤ y ^ c := Real.rpow_nonneg hy.le c
    have h0 : 0 ≤ y ^ c * min 1 (1 / (T * Real.log y)) := mul_nonneg hyc hmin
    nlinarith [h0]


end PerronKernelHelpers



section PerronSumHelpers

private lemma dyad_one_le_pt {x : ℝ} {n : ℕ} (h : n ∈ dyad x) : 1 ≤ n := by
  unfold dyad at h
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1

private lemma dyad_mem_pt {x : ℝ} {n : ℕ} (h : n ∈ dyad x) : x < n ∧ (n : ℝ) ≤ 2 * x := by
  unfold dyad at h
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
  obtain ⟨h3, h4⟩ := Finset.mem_Icc.mp h1
  have hx0 : 0 ≤ x := by
    by_contra hx
    push_neg at hx
    have h20 : ⌊2 * x⌋₊ = 0 := Nat.floor_of_nonpos (by linarith)
    rw [h20] at h4
    omega
  refine ⟨by exact_mod_cast h2, ?_⟩
  have h5 : (n : ℝ) ≤ (⌊2 * x⌋₊ : ℝ) := by exact_mod_cast h4
  have h6 : (⌊2 * x⌋₊ : ℝ) ≤ 2 * x := Nat.floor_le (by linarith)
  linarith

private lemma prod_erase_ge_pt {Nv : Fin 20 → ℝ} (j : Fin 20)
    (h : ∀ i, (1 / 2 : ℝ) ≤ Nv i) :
    (1 / 2 : ℝ) ^ 19 ≤ ∏ i ∈ Finset.univ.erase j, Nv i := by
  calc (1 / 2 : ℝ) ^ 19 = ∏ i ∈ Finset.univ.erase j, (1 / 2 : ℝ) := by
        rw [Finset.prod_const]
        congr 1
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ i ∈ Finset.univ.erase j, Nv i :=
        Finset.prod_le_prod₀ (fun i _ => by norm_num) (fun i _ => h i)

private lemma Nv_le_pt {N : ℕ} {Nv : Fin 20 → ℝ} (hC : Cond35 N Nv) (j : Fin 20) :
    Nv j ≤ 2 ^ 19 * (N : ℝ) := by
  have hprod_le : ∏ i, Nv i ≤ (N : ℝ) := hC.2.2.1
  have hsplit : (1 / 2 : ℝ) ^ 19 * Nv j ≤ ∏ i, Nv i := by
    rw [← Finset.prod_erase_mul Finset.univ Nv (Finset.mem_univ j)]
    exact mul_le_mul_of_nonneg_right (prod_erase_ge_pt j hC.1)
      (le_trans (by norm_num : (0:ℝ) ≤ 1/2) (hC.1 j))
  have h2 : (0:ℝ) < (2:ℝ) ^ 19 := by norm_num
  have h3 : (2:ℝ) ^ 19 * (1 / 2 : ℝ) ^ 19 = 1 := by norm_num
  nlinarith [hsplit, hprod_le, h2, h3]

private lemma Pn_le_pt {N : ℕ} {Nv : Fin 20 → ℝ} (hC : Cond35 N Nv) {n : Fin 20 → ℕ}
    (hn : n ∈ Fintype.piFinset (fun j : Fin 20 => dyad (Nv j))) :
    ( ∏ j, ((n) j : ℝ)) ≤ 2 ^ 20 * (N : ℝ) := by
  have hfac : ∀ j : Fin 20, (n j : ℝ) ≤ 2 * Nv j :=
    fun j => (dyad_mem_pt (Fintype.mem_piFinset.mp hn j)).2
  calc ∏ j, (n j : ℝ) ≤ ∏ j : Fin 20, (2 * Nv j) :=
        Finset.prod_le_prod₀ (fun j _ => by positivity) (fun j _ => hfac j)
    _ = 2 ^ 20 * ∏ j, Nv j := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ 2 ^ 20 * (N : ℝ) := by
        have h := hC.2.2.1
        have h2 : (0:ℝ) < (2:ℝ) ^ 20 := by norm_num
        nlinarith [h, h2]

private lemma Pn_one_le_pt {Nv : Fin 20 → ℝ} {n : Fin 20 → ℕ}
    (hn : n ∈ Fintype.piFinset (fun j : Fin 20 => dyad (Nv j))) : 1 ≤ ( ∏ j, ((n) j : ℝ)) := by
  rw [show (1:ℝ) = ∏ _j : Fin 20, (1:ℝ) from by simp]
  exact Finset.prod_le_prod₀ (fun j _ => by positivity) (fun j _ => by
    have h := dyad_one_le_pt (Fintype.mem_piFinset.mp hn j)
    exact_mod_cast h)


private lemma coef_norm_le_pt {q : ℕ} (χ : DirichletCharacter ℂ q) {N : ℕ} {Nv : Fin 20 → ℝ}
    (hC : Cond35 N Nv) (hN : 2 ≤ N) {n : Fin 20 → ℕ}
    (hn : n ∈ Fintype.piFinset (fun j : Fin 20 => dyad (Nv j))) :
    ‖(  ∏ j : Fin 20, aj (j.val + 1) ((n) j) * (χ) ((n) j))‖ ≤ (21 * Real.log (2 * N)) ^ 20 := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNR : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hlog : 0 < Real.log (2 * (N:ℝ)) := Real.log_pos (by linarith)
  have hlog1 : 1 ≤ 21 * Real.log (2 * (N:ℝ)) := by
    have h4 : Real.log 4 ≤ Real.log (2 * (N:ℝ)) := by
      apply Real.log_le_log (by norm_num)
      nlinarith
    have h42 : (1:ℝ) < Real.log 4 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      nlinarith [Real.log_two_gt_d9]
    nlinarith
  have hfac : ∀ j : Fin 20, ‖aj (j.val + 1) (n j) * χ (n j)‖ ≤ 21 * Real.log (2 * N) := by
    intro j
    have hmem : n j ∈ dyad (Nv j) := Fintype.mem_piFinset.mp hn j
    have h1 : 1 ≤ n j := dyad_one_le_pt hmem
    have h2 : (n j : ℝ) ≤ 2 * Nv j := (dyad_mem_pt hmem).2
    have h3 : Nv j ≤ 2 ^ 19 * (N:ℝ) := Nv_le_pt hC j
    have hn2 : (n j : ℝ) ≤ 2 ^ 20 * (N:ℝ) := by
      have : (2:ℝ) * (2^19 * (N:ℝ)) = 2^20 * (N:ℝ) := by ring
      nlinarith [h2, h3]
    have hlog2 : Real.log (n j) ≤ 20 * Real.log 2 + Real.log (N:ℝ) := by
      have := Real.log_le_log (by exact_mod_cast h1 : (0:ℝ) < n j) hn2
      rwa [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
    have hlt : 20 * Real.log 2 + Real.log (N:ℝ) ≤ 21 * Real.log (2 * (N:ℝ)) := by
      rw [Real.log_mul (by norm_num) (by positivity)]
      nlinarith [Real.log_pos (by norm_num : (1:ℝ) < 2), Real.log_pos (by linarith : (1:ℝ) < (N:ℝ))]
    have hb : ‖aj (j.val + 1) (n j)‖ ≤ max (Real.log (n j)) 1 := by
      unfold aj
      by_cases h1' : j.val + 1 = 1
      · rw [if_pos h1', Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.log_nonneg (by exact_mod_cast h1))]
        exact le_max_left _ _
      · rw [if_neg h1']
        by_cases h2' : j.val + 1 ≤ 10
        · rw [if_pos h2']; simp only [norm_one]; exact le_max_right _ _
        · rw [if_neg h2']
          have hmob : ‖((μ (n j) : ℤ) : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_intCast]
            have h := ArithmeticFunction.abs_moebius_le_one (n := n j)
            exact_mod_cast h
          exact hmob.trans (le_max_right _ _)
    have hmax : max (Real.log (n j)) 1 ≤ 21 * Real.log (2 * (N:ℝ)) :=
      max_le (le_trans hlog2 hlt) hlog1
    rw [norm_mul]
    have hχ : ‖χ (n j)‖ ≤ 1 := DirichletCharacter.norm_le_one (χ := χ) _
    calc ‖aj (j.val + 1) (n j)‖ * ‖χ (n j)‖ ≤ (21 * Real.log (2 * N)) * 1 :=
          mul_le_mul (hb.trans hmax) hχ (norm_nonneg _) (by linarith)
      _ = 21 * Real.log (2 * N) := by ring
  rw [show (∏ j : Fin 20, (aj (j.val + 1) (n j) * χ (n j)))
      = ∏ j ∈ (Finset.univ : Finset (Fin 20)), (aj (j.val + 1) (n j) * χ (n j)) from rfl,
    norm_prod]
  calc ∏ j : Fin 20, ‖aj (j.val + 1) (n j) * χ (n j)‖
      ≤ ∏ _j : Fin 20, (21 * Real.log (2 * N)) :=
        Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) (fun j _ => hfac j)
    _ = (21 * Real.log (2 * N)) ^ 20 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end PerronSumHelpers

section PerronSumHelpers2


private lemma abs_log_ge_pt {y : ℝ} (hy : 0 < y) : |y - 1| / (1 + y) ≤ |Real.log y| := by
  have h1 : 0 < 1 + y := by linarith
  rcases le_or_gt 1 y with h | h
  · have hlog : 0 ≤ Real.log y := Real.log_nonneg h
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ y - 1), abs_of_nonneg hlog]
    have hb : 1 - y⁻¹ ≤ Real.log y := Real.one_sub_inv_le_log_of_pos hy
    have hdiv : 1 - y⁻¹ = (y - 1) / y := by field_simp
    rw [hdiv] at hb
    have hmono : (y - 1) / (1 + y) ≤ (y - 1) / y :=
      div_le_div_of_nonneg_left (by linarith) hy (by linarith)
    linarith
  · have hlog : Real.log y ≤ 0 := Real.log_nonpos hy.le h.le
    have h1y : y - 1 = -(1 - y) := by ring
    rw [h1y, abs_neg, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - y), abs_of_nonpos hlog]
    have hb : 1 - (y⁻¹)⁻¹ ≤ Real.log y⁻¹ :=
      Real.one_sub_inv_le_log_of_pos (by positivity : (0:ℝ) < y⁻¹)
    rw [inv_inv, Real.log_inv] at hb
    have hle : (1 - y) / (1 + y) ≤ 1 - y := by
      rw [div_le_iff₀ h1]; nlinarith
    linarith


private lemma rpow_c_le_pt {N : ℕ} (hN : 2 ≤ N) {y : ℝ} (hy : 0 < y) (hyN : y ≤ N) :
    y ^ (1 + 1 / Real.log N) ≤ 3 * (1 + y) := by
  have hNR : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hL : 0 < Real.log (N:ℝ) := Real.log_pos (by linarith)
  rcases le_or_gt y 1 with hy1 | hy1
  · have hle1 : y ^ (1 + 1 / Real.log N) ≤ 1 :=
      Real.rpow_le_one hy.le hy1 (by positivity)
    linarith
  · have hsplit : y ^ (1 + 1 / Real.log N) = y * y ^ (1 / Real.log N) := by
      rw [Real.rpow_add hy, Real.rpow_one]
    rw [hsplit]
    have hb : y ^ (1 / Real.log N) ≤ 3 := by
      rw [Real.rpow_def_of_pos hy]
      have hlogle : Real.log y ≤ Real.log (N:ℝ) := Real.log_le_log hy hyN
      have hexp : Real.log y * (1 / Real.log N) ≤ 1 := by
        rw [mul_one_div, div_le_one hL]; exact hlogle
      calc Real.exp (Real.log y * (1 / Real.log N)) ≤ Real.exp 1 := Real.exp_le_exp.mpr hexp
        _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
    nlinarith [hb, hy1.le]


private lemma min_one_div_le_pt {K h : ℝ} (hK : 0 < K) (hh : 0 ≤ h) :
    min 1 (K / h) ≤ 2 * K / (K + h) := by
  have hden : 0 < K + h := by linarith
  rcases eq_or_lt_of_le hh with h0 | hpos
  · rw [← h0, div_zero, min_eq_right (by norm_num : (0:ℝ) ≤ 1)]
    positivity
  · rcases le_or_gt h K with hle | hlt
    · have hge : 1 ≤ K / h := by rw [le_div_iff₀ hpos]; linarith
      rw [min_eq_left hge, le_div_iff₀ hden]; linarith
    · have hlt1 : K / h < 1 := by rw [div_lt_one hpos]; exact hlt
      rw [min_eq_right hlt1.le, le_div_iff₀ hden, div_mul_eq_mul_div, div_le_iff₀ hpos]
      nlinarith


private lemma min_log_bound_pt {y T : ℝ} (hy : 0 < y) (hT : 0 < T) :
    min 1 (1 / (T * |Real.log y|)) ≤ 2 * (1 + y) / (1 + y + T * |y - 1|) := by
  have hge : |y - 1| / (1 + y) ≤ |Real.log y| := abs_log_ge_pt hy
  have hstep : 1 / (T * |Real.log y|) ≤ ((1 + y) / T) / |y - 1| := by
    rcases eq_or_lt_of_le (abs_nonneg (y - 1) : (0:ℝ) ≤ |y - 1|) with h0 | hpos
    · have hy1 : y = 1 := by
        have hz : |y - 1| = 0 := by rw [← h0]
        exact sub_eq_zero.mp (abs_eq_zero.mp hz)
      subst hy1
      rw [Real.log_one, abs_zero, mul_zero, one_div, inv_zero, sub_self, abs_zero, div_zero]
    · have h1 : 0 < T * (|y - 1| / (1 + y)) := by positivity
      have h2 : T * (|y - 1| / (1 + y)) ≤ T * |Real.log y| :=
        mul_le_mul_of_nonneg_left hge hT.le
      have h4 := one_div_le_one_div_of_le h1 h2
      have h5 : 1 / (T * (|y - 1| / (1 + y))) = ((1 + y) / T) / |y - 1| := by
        field_simp
      rwa [h5] at h4
  have hmin := min_one_div_le_pt (K := (1 + y) / T) (h := |y - 1|)
    (by positivity) (abs_nonneg _)
  refine le_trans (min_le_min_left _ hstep) ?_
  have hEq : 2 * ((1 + y) / T) / ((1 + y) / T + |y - 1|) = 2 * (1 + y) / (1 + y + T * |y - 1|) := by
    field_simp
  rw [hEq] at hmin
  exact hmin

end PerronSumHelpers2

section PerronSumHelpers3


private lemma Bterm_v_bound_pt {N : ℕ} (hN : 2 ≤ N) {T v : ℝ} (hT : 2 ≤ T)
    (hv : 0 < v) (hvN : v ≤ N) {m : ℕ} (hm : 1 ≤ m) :
    (  if (((v / m) : ℝ)) = 1 then 1 / 2 + (((1 + 1 / Real.log N) : ℝ)) / ((T : ℝ)) else 2 * (((v / m) : ℝ)) ^ (((1 + 1 / Real.log N) : ℝ)) * min 1 (1 / (((T : ℝ)) * |Real.log (((v / m) : ℝ))|))) ≤
      12 * ((m:ℝ) + v) ^ 2 / ((m:ℝ) * ((m:ℝ) + v + T * |v - (m:ℝ)|)) := by
  have hNR : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hL : 0 < Real.log (N:ℝ) := Real.log_pos (by linarith)
  have hm0 : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have hT0 : 0 < T := by linarith
  have hy : 0 < v / m := by positivity
  have hyN : v / m ≤ N := by
    rw [div_le_iff₀ hm0]
    have h1 : (N:ℝ) * 1 ≤ (N:ℝ) * (m:ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (by positivity)
    nlinarith
  have hc3 : 1 + 1 / Real.log N ≤ 3 := by
    have h2 : (1:ℝ) / Real.log N ≤ 2 := by
      rw [div_le_iff₀ hL]
      have hle : Real.log 2 ≤ Real.log (N:ℝ) := Real.log_le_log (by norm_num) hNR
      linarith [Real.log_two_gt_d9, hle]
    linarith
  have hc0 : (0:ℝ) < 1 + 1 / Real.log N := by
    have : (0:ℝ) ≤ 1 / Real.log N := by positivity
    linarith
  have habs : |v/m - 1| = |v - (m:ℝ)| / (m:ℝ) := by
    have h1 : v/(m:ℝ) - 1 = (v - m)/(m:ℝ) := by field_simp
    rw [h1, abs_div, abs_of_nonneg (le_of_lt hm0)]
  have hkey : 2 * (3 * (1 + v/m)) * (2 * (1 + v/m) / (1 + v/m + T * |v/m - 1|))
      = 12 * ((m:ℝ) + v) ^ 2 / ((m:ℝ) * ((m:ℝ) + v + T * |v - (m:ℝ)|)) := by
    rw [habs]
    field_simp
    ring
  rw []
  by_cases hy1 : v/m = 1
  · rw [if_pos hy1]
    have hvmeq : v = (m:ℝ) := by
      rw [div_eq_iff (ne_of_gt hm0)] at hy1
      linarith
    have hR : 12 * ((m:ℝ) + v) ^ 2 / ((m:ℝ) * ((m:ℝ) + v + T * |v - (m:ℝ)|)) = 24 := by
      rw [hvmeq, sub_self, abs_zero, mul_zero, add_zero]
      field_simp
      ring
    rw [hR]
    have h2 : (1 + 1 / Real.log N) / T ≤ 3/2 := by
      rw [div_le_iff₀ hT0]; linarith
    linarith
  · rw [if_neg hy1]
    have h1 : (v/m) ^ (1 + 1 / Real.log N) ≤ 3 * (1 + v/m) := rpow_c_le_pt hN hy hyN
    have h2 : min 1 (1 / (T * |Real.log (v/m)|)) ≤ 2 * (1 + v/m) / (1 + v/m + T * |v/m - 1|) :=
      min_log_bound_pt hy hT0
    have hB : (0:ℝ) ≤ min 1 (1 / (T * |Real.log (v/m)|)) :=
      le_min zero_le_one (by positivity)
    have hD : (0:ℝ) ≤ 2 * (1 + v/m) / (1 + v/m + T * |v/m - 1|) := by positivity
    have hA : (0:ℝ) ≤ 2 * (3 * (1 + v/m)) := by positivity
    calc 2 * (v/m) ^ (1 + 1 / Real.log N) * min 1 (1 / (T * |Real.log (v/m)|))
        ≤ (2 * (3 * (1 + v/m))) * (2 * (1 + v/m) / (1 + v/m + T * |v/m - 1|)) :=
          mul_le_mul (by nlinarith [h1]) h2 hB hA
      _ = 12 * ((m:ℝ) + v) ^ 2 / ((m:ℝ) * ((m:ℝ) + v + T * |v - (m:ℝ)|)) := hkey

end PerronSumHelpers3

section PerronSumHelpers4


private lemma sum_inv_Icc_le_pt (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (1:ℝ)/k ≤ 1 + Real.log M := by
  induction M with
  | zero => simp
  | succ n ih =>
    have hcast0 : ((n+1 : ℕ) : ℝ) = (n:ℝ) + 1 := by push_cast; ring
    have htop : ∑ k ∈ Finset.Icc 1 (n+1), (1:ℝ)/k
        = ∑ k ∈ Finset.Icc 1 n, (1:ℝ)/k + 1/((n:ℝ)+1) := by
      rw [← hcast0]
      exact Finset.sum_Icc_succ_top (a := 1) (b := n) (by omega) (fun k => (1:ℝ)/k)
    rw [htop]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; norm_num
    · have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast h
      have hlog : (1:ℝ)/((n:ℝ)+1) ≤ Real.log ((n:ℝ)+1) - Real.log (n:ℝ) := by
        have hb := Real.one_sub_inv_le_log_of_pos
          (show (0:ℝ) < ((n:ℝ)+1)/(n:ℝ) by positivity)
        rw [inv_div, Real.log_div (by positivity) (ne_of_gt hn)] at hb
        have he : 1 - (n:ℝ)/((n:ℝ)+1) = 1/((n:ℝ)+1) := by field_simp; ring
        rwa [he] at hb
      rw [hcast0]
      linarith


private lemma sum_sub_inv_pt {V : ℕ} (hV : 1 ≤ V) :
    ∑ m ∈ Finset.Icc 1 (V-1), (1:ℝ)/((V:ℝ) - m) ≤ 1 + Real.log V := by
  have hterm : ∀ m ∈ Finset.Icc 1 (V-1), (1:ℝ)/((V:ℝ) - m) = (1:ℝ)/(((V - m : ℕ)) : ℝ) := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    rw [Nat.cast_sub (by omega : m ≤ V)]
  have hstep : ∑ m ∈ Finset.Icc 1 (V-1), (1:ℝ)/((V:ℝ) - m)
      ≤ ∑ k ∈ Finset.Icc 1 (V-1), (1:ℝ)/k := by
    rw [Finset.sum_congr rfl hterm]
    have hinj : Set.InjOn (fun m : ℕ => V - m) ↑(Finset.Icc 1 (V-1)) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      simp only [] at hab
      have ha' : a ≤ V := by omega
      have hb' : b ≤ V := by omega
      have h1 : V - a + a = V - b + a := by rw [hab]
      have h2 : V - b + b = V := Nat.sub_add_cancel hb'
      have h3 : V - b + a = V := by rw [← h1]; exact Nat.sub_add_cancel ha'
      have h4 : V - b + a = V - b + b := by rw [h3, h2]
      exact Nat.add_left_cancel h4
    have himg : Finset.image (fun m : ℕ => V - m) (Finset.Icc 1 (V-1)) = Finset.Icc 1 (V-1) := by
      ext k
      simp only [Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨m, ⟨h1, h2⟩, rfl⟩; omega
      · intro hk
        exact ⟨V - k, ⟨by omega, by omega⟩, by omega⟩
    have hsi := Finset.sum_image (s := Finset.Icc 1 (V-1))
      (g := fun m : ℕ => V - m) (f := fun k : ℕ => (1:ℝ)/k) hinj
    rw [himg] at hsi
    rw [← hsi]
  refine hstep.trans ?_
  rcases eq_or_lt_of_le hV with h | h
  · subst h; simp
  · have h2 : 2 ≤ V := h
    have h0 : (0:ℝ) < ((V-1:ℕ):ℝ) := by
      have : 0 < V - 1 := by omega
      exact_mod_cast this
    have hcast : ((V-1:ℕ):ℝ) ≤ (V:ℝ) := by
      have : V - 1 ≤ V := by omega
      exact_mod_cast this
    have := sum_inv_Icc_le_pt (V-1)
    linarith [Real.log_le_log h0 hcast]


private lemma sum_sub_inv_high_pt (V M : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc (V+1) M, (1:ℝ)/((m:ℝ) - V) ≤ 1 + Real.log M := by
  have hterm : ∀ m ∈ Finset.Icc (V+1) M, (1:ℝ)/((m:ℝ) - V) = (1:ℝ)/(((m - V : ℕ)) : ℝ) := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    rw [Nat.cast_sub (by omega : V ≤ m)]
  have hstep : ∑ m ∈ Finset.Icc (V+1) M, (1:ℝ)/((m:ℝ) - V)
      ≤ ∑ k ∈ Finset.Icc 1 M, (1:ℝ)/k := by
    rw [Finset.sum_congr rfl hterm]
    have hinj : Set.InjOn (fun m : ℕ => m - V) ↑(Finset.Icc (V+1) M) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      simp only [] at hab
      have ha' : V ≤ a := by omega
      have hb' : V ≤ b := by omega
      have h1 : a - V + V = b - V + V := by rw [hab]
      have h2 : a - V + V = a := Nat.sub_add_cancel ha'
      have h3 : b - V + V = b := Nat.sub_add_cancel hb'
      rw [h3] at h1
      rw [h2] at h1
      exact h1
    rw [← Finset.sum_image (s := Finset.Icc (V+1) M) (g := fun m : ℕ => m - V)
      (f := fun k : ℕ => (1:ℝ)/k) hinj]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simp only [Finset.mem_image, Finset.mem_Icc] at hk ⊢
      obtain ⟨m, ⟨h1, h2⟩, rfl⟩ := hk
      omega
    · intro k _ _; positivity
  exact hstep.trans (sum_inv_Icc_le_pt M)


private lemma sum_pf_pt {V : ℕ} (hV : 1 ≤ V) :
    ∑ m ∈ Finset.Icc 1 (V-1), (1:ℝ)/((m:ℝ) * ((V:ℝ) - m)) ≤ 2 * (1 + Real.log V) / V := by
  have hVpos : (0:ℝ) < V := by exact_mod_cast hV
  have hterm : ∀ m ∈ Finset.Icc 1 (V-1), (1:ℝ)/((m:ℝ) * ((V:ℝ) - m))
      = (1/(V:ℝ)) * ((1:ℝ)/m + (1:ℝ)/((V:ℝ) - m)) := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    have hm0 : (m:ℝ) ≠ 0 := by
      have : 0 < m := by omega
      exact_mod_cast ne_of_gt this
    have hVm : (V:ℝ) - m ≠ 0 := by
      have hlt : m < V := by omega
      have : (m:ℝ) < V := by exact_mod_cast hlt
      linarith
    field_simp
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  have h1 : ∑ x ∈ Finset.Icc 1 (V-1), (1:ℝ)/x ≤ 1 + Real.log V := by
    refine (sum_inv_Icc_le_pt (V-1)).trans ?_
    rcases eq_or_lt_of_le hV with h | h
    · subst h; simp
    · have h0 : (0:ℝ) < ((V-1:ℕ):ℝ) := by
        have : 0 < V - 1 := by omega
        exact_mod_cast this
      have hcast : ((V-1:ℕ):ℝ) ≤ (V:ℝ) := by
        have : V - 1 ≤ V := by omega
        exact_mod_cast this
      linarith [Real.log_le_log h0 hcast]
  have h2 : ∑ x ∈ Finset.Icc 1 (V-1), (1:ℝ)/((V:ℝ) - x) ≤ 1 + Real.log V :=
    sum_sub_inv_pt hV
  have hsum : (1/(V:ℝ)) * (∑ x ∈ Finset.Icc 1 (V-1), (1:ℝ)/x
      + ∑ x ∈ Finset.Icc 1 (V-1), (1:ℝ)/((V:ℝ) - x)) ≤ (1/(V:ℝ)) * (2 * (1 + Real.log V)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  refine hsum.trans (le_of_eq ?_)
  field_simp

end PerronSumHelpers4

section PerronSumHelpers5

open Filter Topology


private theorem exists_pow_le_two_pow_pt (k : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ a : ℕ, ((a : ℝ) + 1) ^ k ≤ M * 2 ^ a := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt k (r := 2) one_lt_two
  have ht' : Tendsto (fun a : ℕ => ((a + 1 : ℕ) : ℝ) ^ k / 2 ^ (a + 1)) atTop (𝓝 0) :=
    ht.comp (tendsto_add_atTop_nat 1)
  obtain ⟨S, hS⟩ := ht'.bddAbove_range
  refine ⟨max 1 (2 * S), le_max_left _ _, fun a => ?_⟩
  have h1 : ((a + 1 : ℕ) : ℝ) ^ k / 2 ^ (a + 1) ≤ S := hS ⟨a, rfl⟩
  have h2 : (0 : ℝ) < 2 ^ (a + 1) := by positivity
  rw [div_le_iff₀ h2] at h1
  push_cast at h1
  have h3 : (0 : ℝ) < 2 ^ a := by positivity
  calc ((a : ℝ) + 1) ^ k ≤ S * 2 ^ (a + 1) := h1
    _ = (2 * S) * 2 ^ a := by ring
    _ ≤ max 1 (2 * S) * 2 ^ a := by gcongr; exact le_max_right _ _

private theorem prime_pow_factor_le_pt (k : ℕ) (M : ℝ) (hM1 : 1 ≤ M)
    (hM : ∀ a : ℕ, ((a : ℝ) + 1) ^ k ≤ M * 2 ^ a) (p a : ℕ) (hp : 2 ≤ p) :
    ((a : ℝ) + 1) ^ k ≤ (if p < 2 ^ k then M else 1) * (p : ℝ) ^ a := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  split_ifs with h
  · calc ((a : ℝ) + 1) ^ k ≤ M * 2 ^ a := hM a
      _ ≤ M * (p : ℝ) ^ a := by gcongr
  · push Not at h
    have ha : (a : ℝ) + 1 ≤ 2 ^ a := by
      have := Nat.lt_two_pow_self (n := a)
      exact_mod_cast this
    have hpk : ((2 : ℝ) ^ k) ≤ p := by exact_mod_cast h
    calc ((a : ℝ) + 1) ^ k ≤ ((2 : ℝ) ^ a) ^ k := by gcongr
      _ = ((2 : ℝ) ^ k) ^ a := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (p : ℝ) ^ a := by gcongr
      _ = 1 * (p : ℝ) ^ a := by ring

private theorem card_divisors_pow_le_pt (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ^ k ≤ C * n := by
  obtain ⟨M, hM1, hM⟩ := exists_pow_le_two_pow_pt k
  refine ⟨M ^ (2 ^ k), one_le_pow₀ hM1, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  rw [Nat.card_divisors hn0]
  push_cast
  rw [← prod_pow]
  have hg : ∀ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) ^ k ≤
      (if p < 2 ^ k then M else 1) * (p : ℝ) ^ n.factorization p := by
    intro p hp
    exact prime_pow_factor_le_pt k M hM1 hM p _ (Nat.prime_of_mem_primeFactors hp).two_le
  calc ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) ^ k
      ≤ ∏ p ∈ n.primeFactors, ((if p < 2 ^ k then M else 1) * (p : ℝ) ^ n.factorization p) :=
        prod_le_prod₀ (fun p _ => by positivity) hg
    _ = (∏ p ∈ n.primeFactors, (if p < 2 ^ k then M else 1)) *
          ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := prod_mul_distrib
    _ ≤ M ^ (2 ^ k) * n := by
        have hn' : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
          conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn0]
          push_cast; rfl
        rw [← hn']
        gcongr
        rw [← prod_filter, prod_const]
        apply pow_le_pow_right₀ hM1
        calc (n.primeFactors.filter (· < 2 ^ k)).card ≤ (Finset.range (2 ^ k)).card := by
              apply Finset.card_le_card
              intro p hp
              simp only [Finset.mem_filter] at hp
              simpa using hp.2
          _ = 2 ^ k := Finset.card_range _

private theorem card_divisors_le_rpow_pt (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ((k : ℝ)⁻¹) := by
  obtain ⟨C, hC1, hC⟩ := card_divisors_pow_le_pt k
  refine ⟨C ^ ((k : ℝ)⁻¹), by positivity, fun n hn => ?_⟩
  have hk0 : k ≠ 0 := by omega
  have hd0 : (0 : ℝ) ≤ n.divisors.card := by positivity
  calc (n.divisors.card : ℝ) = ((n.divisors.card : ℝ) ^ k) ^ ((k : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast hd0 hk0).symm
    _ ≤ (C * n) ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) (hC n hn) (by positivity)
    _ = C ^ ((k : ℝ)⁻¹) * (n : ℝ) ^ ((k : ℝ)⁻¹) :=
        Real.mul_rpow (by linarith) (by positivity)

end PerronSumHelpers5

section PerronSumHelpers6


private lemma card_le_of_mem_Icc_pt {s : Finset ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (h : ∀ m ∈ s, a ≤ (m:ℝ) ∧ (m:ℝ) ≤ b) : (s.card : ℝ) ≤ b - a + 1 := by
  have hb0 : 0 ≤ b := le_trans ha hab
  have hsub : s ⊆ Finset.Icc (Nat.ceil a) (Nat.floor b) := by
    intro m hm
    obtain ⟨h1, h2⟩ := h m hm
    simp only [Finset.mem_Icc]
    exact ⟨Nat.ceil_le.mpr h1, Nat.le_floor h2⟩
  have h1 : (s.card : ℝ) ≤ ((Finset.Icc (Nat.ceil a) (Nat.floor b)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  rw [Nat.card_Icc] at h1
  have h2 : ((Nat.floor b : ℕ) : ℝ) ≤ b := Nat.floor_le hb0
  have h3 : a ≤ ((Nat.ceil a : ℕ) : ℝ) := Nat.le_ceil a
  rcases le_or_gt (Nat.ceil a) (Nat.floor b + 1) with hcase | hcase
  · rw [Nat.cast_sub hcase] at h1
    push_cast at h1
    linarith
  · have hz : Nat.floor b + 1 - Nat.ceil a = 0 := by omega
    rw [hz] at h1
    push_cast at h1
    linarith

end PerronSumHelpers6

section PerronSumHelpers7


private lemma near_card_pt {v T : ℝ} (hv : 0 < v) (hT : 2 ≤ T) (M : ℕ) :
    ((Finset.Icc 1 M).filter
      (fun m : ℕ => T * |v - (m:ℝ)| ≤ (m:ℝ) + v ∨ |v - (m:ℝ)| ≤ 1)).card ≤ 8*v/T + 5 := by
  classical
  have hTpos : 0 < T := by linarith
  have hT1 : (0:ℝ) < T - 1 := by linarith
  have hT2 : (0:ℝ) < T + 1 := by linarith
  have hsub1 : ((Finset.Icc 1 M).filter
      (fun m : ℕ => T * |v - (m:ℝ)| ≤ (m:ℝ) + v)).card ≤ 8*v/T + 2 := by
    have hmem : ∀ m ∈ (Finset.Icc 1 M).filter
        (fun m : ℕ => T * |v - (m:ℝ)| ≤ (m:ℝ) + v),
        v*(T-1)/(T+1) ≤ (m:ℝ) ∧ (m:ℝ) ≤ v*(T+1)/(T-1) := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨⟨hm1, hm2⟩, hcond⟩ := hm
      have hmr : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm1
      constructor
      · rcases le_or_gt (m:ℝ) v with h | h
        · have h2 : T*(v - (m:ℝ)) ≤ (m:ℝ) + v := by
            rwa [abs_of_nonneg (by linarith : (0:ℝ) ≤ v - m)] at hcond
          exact (div_le_iff₀ hT2).mpr (by nlinarith)
        · have h2 : v*(T-1)/(T+1) ≤ v := (div_le_iff₀ hT2).mpr (by nlinarith)
          linarith
      · rcases le_or_gt (m:ℝ) v with h | h
        · have h3 : v*(T-1) ≤ v*(T+1) :=
            mul_le_mul_of_nonneg_left (by linarith : T-1 ≤ T+1) (le_of_lt hv)
          have h2 : v ≤ v*(T+1)/(T-1) := (le_div_iff₀ hT1).mpr h3
          linarith
        · have h1 : T*((m:ℝ) - v) ≤ (m:ℝ) + v := by
            rwa [abs_of_neg (by linarith : v - m < 0), neg_sub] at hcond
          exact (le_div_iff₀ hT1).mpr (by nlinarith)
    have hT2m1 : (0:ℝ) < T^2 - 1 := by nlinarith
    have e : v*(T+1)/(T-1) - v*(T-1)/(T+1) = v * (4*T/(T^2-1)) := by
      have h1 : (T:ℝ) - 1 ≠ 0 := ne_of_gt hT1
      have h2 : (T:ℝ) + 1 ≠ 0 := ne_of_gt hT2
      have h3 : (T:ℝ)^2 - 1 ≠ 0 := ne_of_gt hT2m1
      field_simp
      ring
    have hnn : 0 ≤ v*(T+1)/(T-1) - v*(T-1)/(T+1) := by
      rw [e]
      have : (0:ℝ) < 4*T/(T^2-1) := by positivity
      nlinarith
    have h1 : (((Finset.Icc 1 M).filter
        (fun m : ℕ => T * |v - (m:ℝ)| ≤ (m:ℝ) + v)).card : ℝ)
        ≤ v*(T+1)/(T-1) - v*(T-1)/(T+1) + 1 := by
      apply card_le_of_mem_Icc_pt (a := v*(T-1)/(T+1)) (b := v*(T+1)/(T-1))
      · positivity
      · linarith
      · exact hmem
    have h2 : v*(T+1)/(T-1) - v*(T-1)/(T+1) + 1 ≤ 8*v/T + 2 := by
      rw [e]
      have h4 : 4*T/(T^2-1) ≤ 8/T := by
        rw [div_le_iff₀ (by nlinarith : (0:ℝ) < T^2 - 1)]
        rw [div_mul_eq_mul_div, le_div_iff₀ hTpos]
        nlinarith
      have h5 : v * (4*T/(T^2-1)) ≤ v * (8/T) := mul_le_mul_of_nonneg_left h4 (le_of_lt hv)
      have h6 : v * (8/T) = 8*v/T := by ring
      rw [h6] at h5
      linarith
    linarith
  have hsub2 : (((Finset.Icc 1 M).filter
      (fun m : ℕ => |v - (m:ℝ)| ≤ 1)).card : ℝ) ≤ 3 := by
    have hmem : ∀ m ∈ (Finset.Icc 1 M).filter (fun m : ℕ => |v - (m:ℝ)| ≤ 1),
        v - 1 ≤ (m:ℝ) ∧ (m:ℝ) ≤ v + 1 := by
      intro m hm
      simp only [Finset.mem_filter] at hm
      have hle := abs_le.mp hm.2
      constructor <;> linarith [hle.1, hle.2]
    have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b - a + 1 ≤ 3 →
        (∀ m ∈ (Finset.Icc 1 M).filter (fun m : ℕ => |v - (m:ℝ)| ≤ 1),
          a ≤ (m:ℝ) ∧ (m:ℝ) ≤ b) →
        (((Finset.Icc 1 M).filter (fun m : ℕ => |v - (m:ℝ)| ≤ 1)).card : ℝ) ≤ 3 := by
      intro a b ha hab hba hmem'
      exact le_trans (card_le_of_mem_Icc_pt (s := (Finset.Icc 1 M).filter
        (fun m : ℕ => |v - (m:ℝ)| ≤ 1)) ha hab hmem') hba
    have h1r : (((Finset.Icc 1 M).filter (fun m : ℕ => |v - (m:ℝ)| ≤ 1)).card : ℝ) ≤ 3 := by
      rcases le_or_gt v 1 with hv1 | hv1
      · refine key 0 (v+1) le_rfl (by linarith) (by linarith) ?_
        intro m hm
        have := hmem m hm
        constructor
        · have : (1:ℝ) ≤ (m:ℝ) := by
            have := (Finset.mem_filter.mp hm).1
            simp only [Finset.mem_Icc] at this
            exact_mod_cast this.1
          linarith
        · exact this.2
      · refine key (v-1) (v+1) (by linarith) (by linarith) (by linarith) ?_
        intro m hm
        exact hmem m hm
    exact h1r
  have hunion : ((Finset.Icc 1 M).filter
      (fun m : ℕ => T * |v - (m:ℝ)| ≤ (m:ℝ) + v ∨ |v - (m:ℝ)| ≤ 1))
      ⊆ (Finset.Icc 1 M).filter (fun m : ℕ => T * |v - (m:ℝ)| ≤ (m:ℝ) + v) ∪
        (Finset.Icc 1 M).filter (fun m : ℕ => |v - (m:ℝ)| ≤ 1) := by
    intro m hm
    simp only [Finset.mem_filter] at hm
    rcases hm.2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm.1, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm.1, h⟩)
  calc (((Finset.Icc 1 M).filter
        (fun m : ℕ => T * |v - (m:ℝ)| ≤ (m:ℝ) + v ∨ |v - (m:ℝ)| ≤ 1)).card : ℝ)
      ≤ (((Finset.Icc 1 M).filter (fun m : ℕ => T * |v - (m:ℝ)| ≤ (m:ℝ) + v) ∪
          (Finset.Icc 1 M).filter (fun m : ℕ => |v - (m:ℝ)| ≤ 1)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hunion
    _ ≤ (((Finset.Icc 1 M).filter (fun m : ℕ => T * |v - (m:ℝ)| ≤ (m:ℝ) + v)).card : ℝ) +
          (((Finset.Icc 1 M).filter (fun m : ℕ => |v - (m:ℝ)| ≤ 1)).card : ℝ) := by
        exact_mod_cast Finset.card_union_le _ _
    _ ≤ 8*v/T + 2 + 3 := by linarith
    _ = 8*v/T + 5 := by ring

end PerronSumHelpers7

section PerronSumHelpers8


private lemma Sfun_low_pt {v T : ℝ} (hv : 0 < v) (hT : 0 < T) {m V : ℕ} (hm : 1 ≤ m)
    (hmv : (m:ℝ) ≤ v - 1) (hmV : m ≤ V - 1) (hVle : (V:ℝ) ≤ v) :
    12 * ((m:ℝ) + v) ^ 2 / ((m:ℝ) * ((m:ℝ) + v + T * |v - (m:ℝ)|))
      ≤ 48 * v^2 / (T * ((m:ℝ) * ((V:ℝ) - (m:ℝ)))) := by
  have hm0 : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have hvm : (0:ℝ) < v - (m:ℝ) := by linarith
  have habs : |v - (m:ℝ)| = v - (m:ℝ) := abs_of_pos hvm
  have hmVr : (m:ℝ) ≤ (V:ℝ) - 1 := by
    have h1 : ((V-1 : ℕ) : ℝ) = (V:ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ V)]; push_cast; ring
    have h2 : (m:ℝ) ≤ ((V-1 : ℕ) : ℝ) := by exact_mod_cast hmV
    linarith
  have hV0 : (0:ℝ) < (V:ℝ) - (m:ℝ) := by linarith
  have hD1 : (0:ℝ) < (m:ℝ) * ((m:ℝ) + v + T * (v - (m:ℝ))) := by positivity
  have hb : (0:ℝ) < (m:ℝ) * (T * (v - (m:ℝ))) := by positivity
  have hb' : (0:ℝ) < (m:ℝ) * (T * ((V:ℝ) - (m:ℝ))) := by positivity
  have hD2 : (m:ℝ) * (T * (v - (m:ℝ))) ≤ (m:ℝ) * ((m:ℝ) + v + T * (v - (m:ℝ))) := by
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hm0)
    linarith
  have hD3 : (m:ℝ) * (T * ((V:ℝ) - (m:ℝ))) ≤ (m:ℝ) * (T * (v - (m:ℝ))) := by
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hm0)
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hT)
    linarith
  have hnum : 12 * ((m:ℝ) + v) ^ 2 ≤ 12 * (2*v)^2 := by
    have h1 : (m:ℝ) + v ≤ 2*v := by linarith
    have h2 : (0:ℝ) ≤ (m:ℝ) + v := by linarith
    have h3 := pow_le_pow_left₀ h2 h1 2
    linarith
  rw [habs]
  refine le_trans (div_le_div_of_nonneg_right hnum (le_of_lt hD1)) ?_
  refine le_trans (div_le_div_of_nonneg_left (by positivity) hb hD2) ?_
  refine le_trans (div_le_div_of_nonneg_left (by positivity) hb' hD3) ?_
  have hfin : 12 * (2*v)^2 = 48 * v^2 := by ring
  have hden : (m:ℝ) * (T * ((V:ℝ) - (m:ℝ))) = T * ((m:ℝ) * ((V:ℝ) - (m:ℝ))) := by ring
  rw [hfin, hden]


private lemma Sfun_high_pt {v T : ℝ} (hv : 0 < v) (hT : 0 < T) {m V : ℕ} (hm : 1 ≤ m)
    (hmv : v + 1 ≤ (m:ℝ)) (hmV : V + 1 ≤ m) (hVle : v ≤ (V:ℝ)) :
    12 * ((m:ℝ) + v) ^ 2 / ((m:ℝ) * ((m:ℝ) + v + T * |v - (m:ℝ)|))
      ≤ 48 / T * (1 + v / ((m:ℝ) - (V:ℝ))) := by
  have hm0 : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have hvm : (0:ℝ) < (m:ℝ) - v := by linarith
  have habs : |v - (m:ℝ)| = (m:ℝ) - v := by
    rw [abs_of_neg (by linarith : v - (m:ℝ) < 0)]; ring
  have hV0 : (0:ℝ) < (m:ℝ) - (V:ℝ) := by
    have : (V:ℝ) + 1 ≤ (m:ℝ) := by exact_mod_cast hmV
    linarith
  have hD1 : (0:ℝ) < (m:ℝ) * ((m:ℝ) + v + T * ((m:ℝ) - v)) := by positivity
  have hb : (0:ℝ) < (m:ℝ) * (T * ((m:ℝ) - v)) := by positivity
  have hD2 : (m:ℝ) * (T * ((m:ℝ) - v)) ≤ (m:ℝ) * ((m:ℝ) + v + T * ((m:ℝ) - v)) := by
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hm0)
    linarith
  have hnum : 12 * ((m:ℝ) + v) ^ 2 ≤ 12 * (2*(m:ℝ))^2 := by
    have h1 : (m:ℝ) + v ≤ 2*(m:ℝ) := by linarith
    have h2 : (0:ℝ) ≤ (m:ℝ) + v := by linarith
    have h3 := pow_le_pow_left₀ h2 h1 2
    linarith
  rw [habs]
  refine le_trans (div_le_div_of_nonneg_right hnum (le_of_lt hD1)) ?_
  refine le_trans (div_le_div_of_nonneg_left (by positivity) hb hD2) ?_
  have hkey : 12 * (2*(m:ℝ))^2 / ((m:ℝ) * (T * ((m:ℝ) - v)))
      = 48 / T * ((m:ℝ) / ((m:ℝ) - v)) := by
    field_simp
    ring
  rw [hkey]
  have hsplit : (m:ℝ) / ((m:ℝ) - v) = 1 + v / ((m:ℝ) - v) := by
    field_simp
    ring
  rw [hsplit]
  have hle : v / ((m:ℝ) - v) ≤ v / ((m:ℝ) - (V:ℝ)) := by
    apply div_le_div_of_nonneg_left (le_of_lt hv) hV0
    linarith
  have h1 : (0:ℝ) ≤ 48 / T := by positivity
  have h2 := mul_le_mul_of_nonneg_left (by linarith : 1 + v/((m:ℝ)-v) ≤ 1 + v/((m:ℝ)-(V:ℝ))) h1
  linarith

end PerronSumHelpers8

section PerronSumHelpers9


private lemma Sfun_near_pt {v T : ℝ} (hv : 0 < v) (hT : 2 ≤ T) {m : ℕ} (hm : 1 ≤ m)
    (h : T * |v - (m:ℝ)| ≤ (m:ℝ) + v ∨ |v - (m:ℝ)| ≤ 1) :
    12 * ((m:ℝ) + v) ^ 2 / ((m:ℝ) * ((m:ℝ) + v + T * |v - (m:ℝ)|)) ≤ 48 := by
  have hm0 : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have habs : (0:ℝ) ≤ |v - (m:ℝ)| := abs_nonneg _
  have hbase : 12 * ((m:ℝ) + v) ^ 2 / ((m:ℝ) * ((m:ℝ) + v + T * |v - (m:ℝ)|))
      ≤ 12 * ((m:ℝ) + v) ^ 2 / ((m:ℝ) * ((m:ℝ) + v)) := by
    apply div_le_div_of_nonneg_left (by positivity)
    · exact mul_pos hm0 (by linarith)
    · apply mul_le_mul_of_nonneg_left _ (le_of_lt hm0)
      have hT0 : (0:ℝ) < T := by linarith
      have := mul_nonneg (le_of_lt hT0) habs
      linarith
  have halg : 12 * ((m:ℝ) + v) ^ 2 / ((m:ℝ) * ((m:ℝ) + v)) = 12 * (1 + v/(m:ℝ)) := by
    field_simp <;> ring
  have hratio : v/(m:ℝ) ≤ 3 := by
    rcases h with h | h
    · rcases le_or_gt v (m:ℝ) with hmv | hmv
      · rw [div_le_iff₀ hm0]; linarith
      · have h2 : T * (v - (m:ℝ)) ≤ (m:ℝ) + v := by
          rwa [abs_of_pos (by linarith : (0:ℝ) < v - m)] at h
        have h3 : v*(T-1) ≤ (m:ℝ)*(T+1) := by nlinarith
        have h4 : (0:ℝ) < T - 1 := by linarith
        have h6 : (m:ℝ) * (T+1) ≤ 3 * (m:ℝ) * (T-1) := by nlinarith
        have h7 : v * (T-1) ≤ 3 * (m:ℝ) * (T-1) := le_trans h3 h6
        have h8 : v ≤ 3 * (m:ℝ) := le_of_mul_le_mul_right h7 h4
        rw [div_le_iff₀ hm0]; linarith
    · have h2 : v ≤ (m:ℝ) + 1 := by linarith [abs_le.mp h]
      rw [div_le_iff₀ hm0]
      linarith
  rw [halg] at hbase
  nlinarith


private lemma sum_S_bound_pt {v T : ℝ} (hv : 1 ≤ v) (hT : 2 ≤ T) (M : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, 12 * ((m:ℝ) + v) ^ 2 / ((m:ℝ) * ((m:ℝ) + v + T * |v - (m:ℝ)|))
      ≤ 48 * (8*v/T + 5) + 384 * v * (1 + Real.log v) / T
        + 96 * (M:ℝ)/T + 96 * v * (1 + Real.log M)/T := by
  classical
  have hv0 : 0 < v := by linarith
  have hT0 : 0 < T := by linarith
  set V := ⌊v⌋₊ with hVdef
  set Vc := ⌈v⌉₊ with hVcdef
  have hV1 : 1 ≤ V := by rw [hVdef]; exact Nat.le_floor (show ((1:ℕ):ℝ) ≤ v by exact_mod_cast hv)
  have hVle : (V:ℝ) ≤ v := by rw [hVdef]; exact Nat.floor_le (by linarith)
  have hVcle : v ≤ (Vc:ℝ) := by rw [hVcdef]; exact Nat.le_ceil v
  have hVclt : (Vc:ℝ) < v + 1 := by rw [hVcdef]; exact Nat.ceil_lt_add_one (by linarith)
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M)
    (fun m : ℕ => T * |v - (m:ℝ)| ≤ (m:ℝ) + v ∨ |v - (m:ℝ)| ≤ 1)
    (f := fun m => 12 * ((m:ℝ) + v) ^ 2 / ((m:ℝ) * ((m:ℝ) + v + T * |v - (m:ℝ)|)))
  rw [← hsplit]
  -- near part
  have hnear : ∑ m ∈ (Finset.Icc 1 M).filter
      (fun m : ℕ => T * |v - (m:ℝ)| ≤ (m:ℝ) + v ∨ |v - (m:ℝ)| ≤ 1),
      12 * ((m:ℝ) + v) ^ 2 / ((m:ℝ) * ((m:ℝ) + v + T * |v - (m:ℝ)|)) ≤ 48 * (8*v/T + 5) := by
    have hpt : ∀ m ∈ (Finset.Icc 1 M).filter
        (fun m : ℕ => T * |v - (m:ℝ)| ≤ (m:ℝ) + v ∨ |v - (m:ℝ)| ≤ 1),
        12 * ((m:ℝ) + v) ^ 2 / ((m:ℝ) * ((m:ℝ) + v + T * |v - (m:ℝ)|)) ≤ 48 := by
      intro m hm'
      have hm1' : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm').1).1
      exact Sfun_near_pt hv0 hT hm1' (Finset.mem_filter.mp hm').2
    calc ∑ m ∈ (Finset.Icc 1 M).filter
          (fun m : ℕ => T * |v - (m:ℝ)| ≤ (m:ℝ) + v ∨ |v - (m:ℝ)| ≤ 1),
          12 * ((m:ℝ) + v) ^ 2 / ((m:ℝ) * ((m:ℝ) + v + T * |v - (m:ℝ)|))
        ≤ ∑ _m ∈ (Finset.Icc 1 M).filter
          (fun m : ℕ => T * |v - (m:ℝ)| ≤ (m:ℝ) + v ∨ |v - (m:ℝ)| ≤ 1), (48:ℝ) :=
          Finset.sum_le_sum hpt
      _ = 48 * (((Finset.Icc 1 M).filter
          (fun m : ℕ => T * |v - (m:ℝ)| ≤ (m:ℝ) + v ∨ |v - (m:ℝ)| ≤ 1)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 48 * (8*v/T + 5) := by
          have hc : (((Finset.Icc 1 M).filter
              (fun m : ℕ => T * |v - (m:ℝ)| ≤ (m:ℝ) + v ∨ |v - (m:ℝ)| ≤ 1)).card : ℝ)
              ≤ 8*v/T + 5 := by
            exact_mod_cast near_card_pt hv0 hT M
          nlinarith
  -- far part
  have hfar : ∑ m ∈ (Finset.Icc 1 M).filter
      (fun m : ℕ => ¬ (T * |v - (m:ℝ)| ≤ (m:ℝ) + v ∨ |v - (m:ℝ)| ≤ 1)),
      12 * ((m:ℝ) + v) ^ 2 / ((m:ℝ) * ((m:ℝ) + v + T * |v - (m:ℝ)|))
      ≤ 384 * v * (1 + Real.log v) / T + (96 * (M:ℝ)/T + 96 * v * (1 + Real.log M)/T) := by
    set sF := (Finset.Icc 1 M).filter
      (fun m : ℕ => ¬ (T * |v - (m:ℝ)| ≤ (m:ℝ) + v ∨ |v - (m:ℝ)| ≤ 1)) with hsF
    have hsub : sF ⊆ (Finset.Icc 1 M).filter
        (fun m : ℕ => (m:ℝ) ≤ v - 1 ∧ 1 < |v - (m:ℝ)|) ∪
        (Finset.Icc 1 M).filter (fun m : ℕ => v + 1 ≤ (m:ℝ) ∧ 1 < |v - (m:ℝ)|) := by
      intro m hm'
      have hmI : m ∈ Finset.Icc 1 M := (Finset.mem_filter.mp hm').1
      have hnot := (Finset.mem_filter.mp hm').2
      have h2 : (1:ℝ) < |v - (m:ℝ)| := not_le.mp (fun hc => hnot (Or.inr hc))
      have hlt := lt_abs.mp h2
      rcases hlt with hgl | hgr
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmI, ⟨by linarith, h2⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmI, ⟨by linarith, h2⟩⟩)
    have hdisj : Disjoint ((Finset.Icc 1 M).filter
          (fun m : ℕ => (m:ℝ) ≤ v - 1 ∧ 1 < |v - (m:ℝ)|))
        ((Finset.Icc 1 M).filter (fun m : ℕ => v + 1 ≤ (m:ℝ) ∧ 1 < |v - (m:ℝ)|)) := by
      apply Finset.disjoint_filter.mpr
      intro m _ h1 h2
      linarith [h1.1, h2.1]
    have hstep : ∑ m ∈ sF, 12 * ((m:ℝ) + v) ^ 2 / ((m:ℝ) * ((m:ℝ) + v + T * |v - (m:ℝ)|))
        ≤ ∑ m ∈ ((Finset.Icc 1 M).filter
            (fun m : ℕ => (m:ℝ) ≤ v - 1 ∧ 1 < |v - (m:ℝ)|)) ∪
          ((Finset.Icc 1 M).filter (fun m : ℕ => v + 1 ≤ (m:ℝ) ∧ 1 < |v - (m:ℝ)|)),
          12 * ((m:ℝ) + v) ^ 2 / ((m:ℝ) * ((m:ℝ) + v + T * |v - (m:ℝ)|)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro i _ _
      positivity
    rw [Finset.sum_union hdisj] at hstep
    refine hstep.trans ?_
    have hlowb : ∑ m ∈ (Finset.Icc 1 M).filter
        (fun m : ℕ => (m:ℝ) ≤ v - 1 ∧ 1 < |v - (m:ℝ)|),
        12 * ((m:ℝ) + v) ^ 2 / ((m:ℝ) * ((m:ℝ) + v + T * |v - (m:ℝ)|))
        ≤ 384 * v * (1 + Real.log v) / T := by
      have hMV : ∀ m ∈ (Finset.Icc 1 M).filter
          (fun m : ℕ => (m:ℝ) ≤ v - 1 ∧ 1 < |v - (m:ℝ)|), m ≤ V - 1 := by
        intro m hm'
        obtain ⟨hmI, hmv, -⟩ := Finset.mem_filter.mp hm'
        have h1 : m + 1 ≤ V := Nat.le_floor (a := v) (n := m+1) (by push_cast; linarith)
        omega
      have hpt : ∀ m ∈ (Finset.Icc 1 M).filter
          (fun m : ℕ => (m:ℝ) ≤ v - 1 ∧ 1 < |v - (m:ℝ)|),
          12 * ((m:ℝ) + v) ^ 2 / ((m:ℝ) * ((m:ℝ) + v + T * |v - (m:ℝ)|))
          ≤ 48 * v^2 / (T * ((m:ℝ) * ((V:ℝ) - (m:ℝ)))) := by
        intro m hm'
        obtain ⟨hmI, hmv, -⟩ := Finset.mem_filter.mp hm'
        have hm1' : 1 ≤ m := (Finset.mem_Icc.mp hmI).1
        exact Sfun_low_pt hv0 hT0 hm1' hmv (hMV m hm') hVle
      have hsub2 : (Finset.Icc 1 M).filter (fun m : ℕ => (m:ℝ) ≤ v - 1 ∧ 1 < |v - (m:ℝ)|)
          ⊆ Finset.Icc 1 (V-1) := by
        intro m hm'
        obtain ⟨hmI, hmv, -⟩ := Finset.mem_filter.mp hm'
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hmI).1, hMV m hm'⟩
      have hsum2 : ∑ m ∈ (Finset.Icc 1 M).filter
          (fun m : ℕ => (m:ℝ) ≤ v - 1 ∧ 1 < |v - (m:ℝ)|),
          (1:ℝ) / ((m:ℝ) * ((V:ℝ) - (m:ℝ))) ≤ 2 * (1 + Real.log V) / V := by
        refine le_trans ?_ (sum_pf_pt hV1)
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub2
        intro i hi _
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have hiV : i ≤ V - 1 := (Finset.mem_Icc.mp hi).2
        have h1 : (0:ℝ) < (i:ℝ) := by exact_mod_cast hi1
        have h2 : (0:ℝ) < (V:ℝ) - (i:ℝ) := by
          have h3 : ((V-1:ℕ):ℝ) = (V:ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ V)]; push_cast; ring
          have h4 : (i:ℝ) ≤ ((V-1:ℕ):ℝ) := by exact_mod_cast hiV
          rw [h3] at h4; linarith
        exact le_of_lt (div_pos one_pos (mul_pos h1 h2))
      calc ∑ m ∈ (Finset.Icc 1 M).filter
            (fun m : ℕ => (m:ℝ) ≤ v - 1 ∧ 1 < |v - (m:ℝ)|),
            12 * ((m:ℝ) + v) ^ 2 / ((m:ℝ) * ((m:ℝ) + v + T * |v - (m:ℝ)|))
          ≤ ∑ m ∈ (Finset.Icc 1 M).filter
              (fun m : ℕ => (m:ℝ) ≤ v - 1 ∧ 1 < |v - (m:ℝ)|),
              48 * v^2 / (T * ((m:ℝ) * ((V:ℝ) - (m:ℝ)))) := Finset.sum_le_sum hpt
        _ = (48 * v^2 / T) * ∑ m ∈ (Finset.Icc 1 M).filter
              (fun m : ℕ => (m:ℝ) ≤ v - 1 ∧ 1 < |v - (m:ℝ)|),
              (1:ℝ) / ((m:ℝ) * ((V:ℝ) - (m:ℝ))) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro m _
            field_simp <;> ring
        _ ≤ (48 * v^2 / T) * (2 * (1 + Real.log V) / V) := by
            apply mul_le_mul_of_nonneg_left hsum2 (by positivity)
        _ ≤ 384 * v * (1 + Real.log v) / T := by
            have hVpos : (0:ℝ) < V := by exact_mod_cast hV1
            have hlogv0 : (0:ℝ) ≤ Real.log v := Real.log_nonneg hv
            have hlogV0 : (0:ℝ) ≤ Real.log (V:ℝ) := Real.log_nonneg (by exact_mod_cast hV1)
            have hvV2 : v ≤ 2 * (V:ℝ) := by
              have h1 : v < (V:ℝ) + 1 := by rw [hVdef]; exact Nat.lt_floor_add_one v
              have h2 : (1:ℝ) ≤ (V:ℝ) := by exact_mod_cast hV1
              linarith
            have hlogV : Real.log (V:ℝ) ≤ Real.log v := Real.log_le_log hVpos hVle
            have e1 : (48 * v^2 / T) * (2 * (1 + Real.log (V:ℝ)) / V)
                = 96 * (v/T) * ((v/(V:ℝ)) * (1 + Real.log (V:ℝ))) := by
              field_simp <;> ring
            have e2 : 384 * v * (1 + Real.log v) / T = 96 * (v/T) * (4 * (1 + Real.log v)) := by
              field_simp <;> ring
            rw [e1, e2]
            apply mul_le_mul_of_nonneg_left _ (by positivity : (0:ℝ) ≤ 96 * (v/T))
            have h2 : v/(V:ℝ) ≤ 2 := by rw [div_le_iff₀ hVpos]; linarith
            have h3 : (0:ℝ) ≤ v/(V:ℝ) := by positivity
            have h4 : (1:ℝ) + Real.log (V:ℝ) ≤ 2 * (1 + Real.log v) := by linarith
            have h5 : (0:ℝ) ≤ 1 + Real.log (V:ℝ) := by linarith
            nlinarith [h2, h3, h4, h5]
    have hhighb : ∑ m ∈ (Finset.Icc 1 M).filter
        (fun m : ℕ => v + 1 ≤ (m:ℝ) ∧ 1 < |v - (m:ℝ)|),
        12 * ((m:ℝ) + v) ^ 2 / ((m:ℝ) * ((m:ℝ) + v + T * |v - (m:ℝ)|))
        ≤ 96 * (M:ℝ)/T + 96 * v * (1 + Real.log M)/T := by
      have hMV : ∀ m ∈ (Finset.Icc 1 M).filter
          (fun m : ℕ => v + 1 ≤ (m:ℝ) ∧ 1 < |v - (m:ℝ)|), Vc + 1 ≤ m := by
        intro m hm'
        obtain ⟨hmI, hmv, -⟩ := Finset.mem_filter.mp hm'
        have hVc1 : (Vc:ℝ) ≤ v + 1 := le_of_lt hVclt
        have h1 : (Vc:ℝ) < (m:ℝ) := by linarith
        have h2 : Vc < m := by exact_mod_cast h1
        omega
      have hpt : ∀ m ∈ (Finset.Icc 1 M).filter
          (fun m : ℕ => v + 1 ≤ (m:ℝ) ∧ 1 < |v - (m:ℝ)|),
          12 * ((m:ℝ) + v) ^ 2 / ((m:ℝ) * ((m:ℝ) + v + T * |v - (m:ℝ)|))
          ≤ 48 / T * (1 + v / ((m:ℝ) - (Vc:ℝ))) := by
        intro m hm'
        obtain ⟨hmI, hmv, -⟩ := Finset.mem_filter.mp hm'
        have hm1' : 1 ≤ m := (Finset.mem_Icc.mp hmI).1
        exact Sfun_high_pt hv0 hT0 hm1' hmv (hMV m hm') hVcle
      have hsub3 : (Finset.Icc 1 M).filter (fun m : ℕ => v + 1 ≤ (m:ℝ) ∧ 1 < |v - (m:ℝ)|)
          ⊆ Finset.Icc (Vc+1) M := by
        intro m hm'
        obtain ⟨hmI, hmv, -⟩ := Finset.mem_filter.mp hm'
        exact Finset.mem_Icc.mpr ⟨hMV m hm', (Finset.mem_Icc.mp hmI).2⟩
      have hsum3 : ∑ m ∈ (Finset.Icc 1 M).filter
          (fun m : ℕ => v + 1 ≤ (m:ℝ) ∧ 1 < |v - (m:ℝ)|),
          (1:ℝ) / ((m:ℝ) - (Vc:ℝ)) ≤ 1 + Real.log M := by
        refine le_trans ?_ (sum_sub_inv_high_pt Vc M hM)
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub3
        intro i hi _
        have hi1 : Vc + 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have h1 : (Vc:ℝ) + 1 ≤ (i:ℝ) := by exact_mod_cast hi1
        have h2 : (0:ℝ) < (i:ℝ) - (Vc:ℝ) := by linarith
        exact le_of_lt (div_pos one_pos h2)
      have hcount : (((Finset.Icc 1 M).filter
          (fun m : ℕ => v + 1 ≤ (m:ℝ) ∧ 1 < |v - (m:ℝ)|)).card : ℝ) ≤ M := by
        have hc : ((Finset.Icc 1 M).filter
            (fun m : ℕ => v + 1 ≤ (m:ℝ) ∧ 1 < |v - (m:ℝ)|)).card ≤ (Finset.Icc 1 M).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        have hc2 : (Finset.Icc 1 M).card = M := by
          rw [Nat.card_Icc]; omega
        rw [hc2] at hc
        exact_mod_cast hc
      calc ∑ m ∈ (Finset.Icc 1 M).filter
            (fun m : ℕ => v + 1 ≤ (m:ℝ) ∧ 1 < |v - (m:ℝ)|),
            12 * ((m:ℝ) + v) ^ 2 / ((m:ℝ) * ((m:ℝ) + v + T * |v - (m:ℝ)|))
          ≤ ∑ m ∈ (Finset.Icc 1 M).filter
              (fun m : ℕ => v + 1 ≤ (m:ℝ) ∧ 1 < |v - (m:ℝ)|),
              48 / T * (1 + v / ((m:ℝ) - (Vc:ℝ))) := Finset.sum_le_sum hpt
        _ ≤ 96 * (M:ℝ)/T + 96 * v * (1 + Real.log M)/T := by
            set S := (Finset.Icc 1 M).filter
              (fun m : ℕ => v + 1 ≤ (m:ℝ) ∧ 1 < |v - (m:ℝ)|) with hSdef
            rw [← Finset.mul_sum]
            have hterm : ∀ m ∈ S, (1 + v / ((m:ℝ) - (Vc:ℝ)))
                = 1 + v * (1 / ((m:ℝ) - (Vc:ℝ))) := by
              intro m _; ring
            rw [Finset.sum_congr rfl hterm]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            have hcard : ((S.card : ℝ)) ≤ M := hcount
            have hsum3' : ∑ m ∈ S, (1:ℝ) / ((m:ℝ) - (Vc:ℝ)) ≤ 1 + Real.log M := hsum3
            have hA : ∑ _m ∈ S, (1:ℝ) ≤ M := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
              exact hcard
            have hB : ∑ m ∈ S, (1:ℝ) / ((m:ℝ) - (Vc:ℝ)) ≤ 1 + Real.log M := hsum3'
            have hv0' : (0:ℝ) ≤ v := le_of_lt hv0
            have hpos : (0:ℝ) ≤ 48 / T := by positivity
            have h1 : (48 / T) * (∑ _m ∈ S, (1:ℝ) + v * ∑ m ∈ S, (1:ℝ) / ((m:ℝ) - (Vc:ℝ)))
                ≤ (48 / T) * (M + v * (1 + Real.log M)) := by
              apply mul_le_mul_of_nonneg_left _ hpos
              have := mul_le_mul_of_nonneg_left hB hv0'
              linarith
            have h2 : (48 / T) * (M + v * (1 + Real.log M))
                = 48 * (M:ℝ)/T + 48 * v * (1 + Real.log M)/T := by
              field_simp <;> ring
            have h3 : (0:ℝ) ≤ 48 * (M:ℝ)/T := by positivity
            have h4 : (0:ℝ) ≤ 48 * v * (1 + Real.log M)/T := by positivity
            calc (48 / T) * (∑ _m ∈ S, (1:ℝ) + v * ∑ m ∈ S, (1:ℝ) / ((m:ℝ) - (Vc:ℝ)))
                ≤ (48 / T) * (M + v * (1 + Real.log M)) := h1
              _ = 48 * (M:ℝ)/T + 48 * v * (1 + Real.log M)/T := h2
              _ ≤ 96 * (M:ℝ)/T + 96 * v * (1 + Real.log M)/T := by
                have e1 : (96:ℝ) * (M:ℝ)/T = 2 * (48 * (M:ℝ)/T) := by ring
                have e2 : (96:ℝ) * v * (1 + Real.log M)/T
                    = 2 * (48 * v * (1 + Real.log M)/T) := by ring
                rw [e1, e2]; linarith
    linarith
  linarith

end PerronSumHelpers9

section PerronSumHelpers10


private lemma fiber_card_le_pt (m : ℕ) {Nv : Fin 20 → ℝ} :
    (((Fintype.piFinset (fun j : Fin 20 => dyad (Nv j))).filter
      (fun n => (∏ j, n j) = m))).card ≤ (m.divisors.card) ^ 20 := by
  classical
  set T := Fintype.piFinset (fun j : Fin 20 => dyad (Nv j)) with hT
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have hempty : T.filter (fun n => (∏ j, n j) = 0) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro n hn hprod
      have hpos : (0:ℝ) < ( ∏ j, ((n) j : ℝ)) := Pn_pos_pt (Nv := Nv) hn
      have hcastn : ((∏ j, n j : ℕ) : ℝ) = ( ∏ j, ((n) j : ℝ)) := by rw [Nat.cast_prod]
      rw [hprod] at hcastn
      simp only [Nat.cast_zero] at hcastn
      linarith
    rw [hempty]; simp
  · have hsub : T.filter (fun n => (∏ j, n j) = m)
        ⊆ Fintype.piFinset (fun _ : Fin 20 => m.divisors) := by
      intro n hn
      have hmem : n ∈ T := (Finset.mem_filter.mp hn).1
      have hprod : (∏ j, n j) = m := (Finset.mem_filter.mp hn).2
      rw [Fintype.mem_piFinset]
      intro j
      have hdiv : n j ∣ m := by
        rw [← hprod]
        exact Finset.dvd_prod_of_mem (f := fun i : Fin 20 => n i) (Finset.mem_univ j)
      exact Nat.mem_divisors.mpr ⟨hdiv, by omega⟩
    calc (T.filter (fun n => (∏ j, n j) = m)).card
        ≤ (Fintype.piFinset (fun _ : Fin 20 => m.divisors)).card := Finset.card_le_card hsub
      _ = (m.divisors.card) ^ 20 := by
          rw [Fintype.card_piFinset]
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]


private lemma sum_coef_le_pt {q : ℕ} (χ : DirichletCharacter ℂ q) {N : ℕ} {Nv : Fin 20 → ℝ}
    (hC : Cond35 N Nv) (hN : 2 ≤ N) {Cc Adiv : ℝ} (hCc0 : 0 ≤ Cc) (hAdiv0 : 0 ≤ Adiv)
    (hCc : ∀ n ∈ Fintype.piFinset (fun j : Fin 20 => dyad (Nv j)), ‖(  ∏ j : Fin 20, aj (j.val + 1) ((n) j) * (χ) ((n) j))‖ ≤ Cc)
    (hAdiv : ∀ m : ℕ, 1 ≤ m → m ≤ 2 ^ 20 * N + 1 → ((m.divisors.card : ℝ)) ^ 20 ≤ Adiv)
    (F : ℕ → ℝ) (hF : ∀ m, 0 ≤ F m) :
    ∑ n ∈ Fintype.piFinset (fun j : Fin 20 => dyad (Nv j)), ‖(  ∏ j : Fin 20, aj (j.val + 1) ((n) j) * (χ) ((n) j))‖ * F (∏ j, n j)
      ≤ Cc * Adiv * ∑ m ∈ Finset.Icc 1 (2 ^ 20 * N + 1), F m := by
  classical
  set T := Fintype.piFinset (fun j : Fin 20 => dyad (Nv j)) with hT
  set M₀ := 2 ^ 20 * N + 1 with hM₀
  have hmaps : ∀ i ∈ T, (∏ j, i j) ∈ Finset.image (fun n => ∏ j, n j) T :=
    fun i hi => Finset.mem_image_of_mem _ hi
  have hcast : ∀ n : Fin 20 → ℕ, ((∏ j, n j : ℕ) : ℝ) = ( ∏ j, ((n) j : ℝ)) := by
    intro n
    rw [Nat.cast_prod]
  -- step 1: replace the coefficient norms by Cc
  have h1 : ∑ n ∈ T, ‖(  ∏ j : Fin 20, aj (j.val + 1) ((n) j) * (χ) ((n) j))‖ * F (∏ j, n j) ≤ ∑ n ∈ T, Cc * F (∏ j, n j) := by
    apply Finset.sum_le_sum
    intro n hn
    exact mul_le_mul_of_nonneg_right (hCc n hn) (hF _)
  have h2 : ∑ n ∈ T, Cc * F (∏ j, n j) = Cc * ∑ n ∈ T, F (∏ j, n j) := by
    rw [Finset.mul_sum]
  -- step 2: reindex by the product
  have h3 : ∑ n ∈ T, F (∏ j, n j)
      = ∑ m ∈ Finset.image (fun n => ∏ j, n j) T,
          ∑ n ∈ T.filter (fun n => (∏ j, n j) = m), F (∏ j, n j) := by
    rw [Finset.sum_fiberwise_of_maps_to hmaps]
  -- step 3: bound each fiber
  have h4 : ∑ m ∈ Finset.image (fun n => ∏ j, n j) T,
      ∑ n ∈ T.filter (fun n => (∏ j, n j) = m), F (∏ j, n j)
      ≤ ∑ m ∈ Finset.image (fun n => ∏ j, n j) T, Adiv * F m := by
    apply Finset.sum_le_sum
    intro m hm
    have hcard : ((T.filter (fun n => (∏ j, n j) = m)).card : ℝ) ≤ Adiv := by
      obtain ⟨n₀, hn₀, hmn⟩ := Finset.mem_image.mp hm
      subst hmn
      have hm1 : (1:ℝ) ≤ ((∏ j, n₀ j : ℕ) : ℝ) := by
        rw [hcast n₀]; exact Pn_one_le_pt hn₀
      have hmM : ((∏ j, n₀ j : ℕ) : ℝ) ≤ ((2 ^ 20 * N + 1 : ℕ) : ℝ) := by
        have h1 : ( ∏ j, ((n₀) j : ℝ)) ≤ 2 ^ 20 * (N:ℝ) := Pn_le_pt hC hn₀
        have h2 : ((∏ j, n₀ j : ℕ) : ℝ) = ( ∏ j, ((n₀) j : ℝ)) := hcast n₀
        rw [h2]; push_cast; linarith
      refine le_trans (by exact_mod_cast fiber_card_le_pt (∏ j, n₀ j))
        (hAdiv (∏ j, n₀ j) (by exact_mod_cast hm1) (by exact_mod_cast hmM))
    calc ∑ n ∈ T.filter (fun n => (∏ j, n j) = m), F (∏ j, n j)
        = ∑ n ∈ T.filter (fun n => (∏ j, n j) = m), F m := by
          apply Finset.sum_congr rfl
          intro n hn
          rw [(Finset.mem_filter.mp hn).2]
      _ = ((T.filter (fun n => (∏ j, n j) = m)).card : ℝ) * F m := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Adiv * F m := mul_le_mul_of_nonneg_right hcard (hF m)
  -- step 4: extend to the interval
  have hsub : Finset.image (fun n => ∏ j, n j) T ⊆ Finset.Icc 1 M₀ := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
    have hpos : 1 ≤ ∏ j, n j := by
      have h1 : (1:ℝ) ≤ ((∏ j, n j : ℕ) : ℝ) := by
        rw [hcast n]; exact Pn_one_le_pt hn
      exact_mod_cast h1
    have hle : (∏ j, n j) ≤ M₀ := by
      have h1 : ( ∏ j, ((n) j : ℝ)) ≤ 2 ^ 20 * (N:ℝ) := Pn_le_pt hC hn
      have h2 : ((∏ j, n j : ℕ) : ℝ) = ( ∏ j, ((n) j : ℝ)) := hcast n
      have : ((∏ j, n j : ℕ) : ℝ) ≤ ((2 ^ 20 * N : ℕ) : ℝ) := by
        rw [h2]; push_cast; linarith
      have := Nat.cast_le.mp this
      rw [hM₀]; omega
    exact Finset.mem_Icc.mpr ⟨hpos, hle⟩
  have h5 : ∑ m ∈ Finset.image (fun n => ∏ j, n j) T, Adiv * F m
      ≤ ∑ m ∈ Finset.Icc 1 M₀, Adiv * F m := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro i _ _
    exact mul_nonneg hAdiv0 (hF i)
  have h6 : ∑ m ∈ Finset.Icc 1 M₀, Adiv * F m = Adiv * ∑ m ∈ Finset.Icc 1 M₀, F m := by
    rw [Finset.mul_sum]
  calc ∑ n ∈ T, ‖(  ∏ j : Fin 20, aj (j.val + 1) ((n) j) * (χ) ((n) j))‖ * F (∏ j, n j)
      ≤ ∑ n ∈ T, Cc * F (∏ j, n j) := h1
    _ = Cc * ∑ n ∈ T, F (∏ j, n j) := h2
    _ = Cc * ∑ m ∈ Finset.image (fun n => ∏ j, n j) T,
          ∑ n ∈ T.filter (fun n => (∏ j, n j) = m), F (∏ j, n j) := by rw [h3]
    _ ≤ Cc * ∑ m ∈ Finset.image (fun n => ∏ j, n j) T, Adiv * F m := by
        apply mul_le_mul_of_nonneg_left h4 hCc0
    _ ≤ Cc * ∑ m ∈ Finset.Icc 1 M₀, Adiv * F m := by
        apply mul_le_mul_of_nonneg_left h5 hCc0
    _ = Cc * Adiv * ∑ m ∈ Finset.Icc 1 M₀, F m := by rw [h6]; ring

end PerronSumHelpers10

section PerronSumHelpers11


private lemma sum_S_bound2_pt {v T : ℝ} (hv : 1 ≤ v) (hT : 2 ≤ T) (M : ℕ) (hM : 1 ≤ M)
    (hTM : T ≤ (M:ℝ)) (hvM : v ≤ (M:ℝ)) :
    ∑ m ∈ Finset.Icc 1 M, 12 * ((m:ℝ) + v) ^ 2 / ((m:ℝ) * ((m:ℝ) + v + T * |v - (m:ℝ)|))
      ≤ 1200 * (M:ℝ) * (1 + Real.log M) / T := by
  have hT0 : 0 < T := by linarith
  have hM0 : (0:ℝ) ≤ (M:ℝ) := by positivity
  have hM1 : (1:ℝ) ≤ (M:ℝ) := by exact_mod_cast hM
  have hlogM : (0:ℝ) ≤ Real.log M := Real.log_nonneg hM1
  have hlogv : (0:ℝ) ≤ Real.log v := Real.log_nonneg hv
  have hlogvM : Real.log v ≤ Real.log M := Real.log_le_log (by linarith) hvM
  have base := sum_S_bound_pt hv hT M hM
  have h1 : 48 * (8*v/T + 5) ≤ 624 * ((M:ℝ) * (1 + Real.log M) / T) := by
    have e : 48 * (8*v/T + 5) = 384*v/T + 240 := by ring
    rw [e]
    have ha : 384*v/T ≤ 384 * ((M:ℝ) * (1 + Real.log M) / T) := by
      have e2 : 384 * ((M:ℝ) * (1 + Real.log M) / T) = 384*((M:ℝ)*(1 + Real.log M))/T := by ring
      rw [e2]
      apply div_le_div_of_nonneg_right _ (le_of_lt hT0)
      nlinarith
    have hb : (240:ℝ) ≤ 240 * ((M:ℝ) * (1 + Real.log M) / T) := by
      have e2 : 240 * ((M:ℝ) * (1 + Real.log M) / T) = 240*((M:ℝ)*(1 + Real.log M))/T := by ring
      rw [e2, le_div_iff₀ hT0]
      nlinarith
    linarith
  have h2 : 384 * v * (1 + Real.log v)/T ≤ 384 * ((M:ℝ) * (1 + Real.log M) / T) := by
    have e2 : 384 * ((M:ℝ) * (1 + Real.log M) / T) = 384*((M:ℝ)*(1 + Real.log M))/T := by ring
    rw [e2]
    apply div_le_div_of_nonneg_right _ (le_of_lt hT0)
    nlinarith
  have h3 : 96 * (M:ℝ)/T ≤ 96 * ((M:ℝ) * (1 + Real.log M) / T) := by
    have e2 : 96 * ((M:ℝ) * (1 + Real.log M) / T) = 96*((M:ℝ)*(1 + Real.log M))/T := by ring
    rw [e2]
    apply div_le_div_of_nonneg_right _ (le_of_lt hT0)
    nlinarith
  have h4 : 96 * v * (1 + Real.log M)/T ≤ 96 * ((M:ℝ) * (1 + Real.log M) / T) := by
    have e2 : 96 * ((M:ℝ) * (1 + Real.log M) / T) = 96*((M:ℝ)*(1 + Real.log M))/T := by ring
    rw [e2]
    apply div_le_div_of_nonneg_right _ (le_of_lt hT0)
    nlinarith
  have hsum : 624 * ((M:ℝ) * (1 + Real.log M) / T) + 384 * ((M:ℝ) * (1 + Real.log M) / T)
      + 96 * ((M:ℝ) * (1 + Real.log M) / T) + 96 * ((M:ℝ) * (1 + Real.log M) / T)
      = 1200 * (M:ℝ) * (1 + Real.log M) / T := by
    field_simp
    ring
  linarith [base, h1, h2, h3, h4, hsum]

end PerronSumHelpers11

set_option maxHeartbeats 2000000 in

private theorem perron_sum_leaf_pt : ∀ ε : ℝ, 0 < ε → ∃ K N₀ : ℝ, 0 < K ∧ ∀ (N : ℕ) (A T u : ℝ)
    (q : ℕ) (χ : DirichletCharacter ℂ q) (Nv : Fin 20 → ℝ), N₀ ≤ N → 0 ≤ A →
    A ≤ (N : ℝ) ^ (2 / 3 : ℝ) → Cond35 N Nv → 2 ≤ T → T ≤ N → (N : ℝ) - A ≤ u → u ≤ N →
    ∑ n ∈ Fintype.piFinset (fun j : Fin 20 => dyad (Nv j)),
      ‖(  ∏ j : Fin 20, aj (j.val + 1) ((n) j) * (χ) ((n) j))‖ * ((  if (((u / ( ∏ j, ((n) j : ℝ))) : ℝ)) = 1 then 1 / 2 + (((1 + 1 / Real.log N) : ℝ)) / ((T : ℝ)) else 2 * (((u / ( ∏ j, ((n) j : ℝ))) : ℝ)) ^ (((1 + 1 / Real.log N) : ℝ)) * min 1 (1 / (((T : ℝ)) * |Real.log (((u / ( ∏ j, ((n) j : ℝ))) : ℝ))|))) +
        (  if (((((N : ℝ) - A) / ( ∏ j, ((n) j : ℝ))) : ℝ)) = 1 then 1 / 2 + (((1 + 1 / Real.log N) : ℝ)) / ((T : ℝ)) else 2 * (((((N : ℝ) - A) / ( ∏ j, ((n) j : ℝ))) : ℝ)) ^ (((1 + 1 / Real.log N) : ℝ)) * min 1 (1 / (((T : ℝ)) * |Real.log (((((N : ℝ) - A) / ( ∏ j, ((n) j : ℝ))) : ℝ))|))))
      ≤ K * (N : ℝ) ^ (1 + ε) / T := by
  intro ε hε
  set k : ℕ := ⌈80/ε⌉₊ + 1 with hkdef
  have hk1 : 1 ≤ k := by omega
  have hkR : (0:ℝ) < (k:ℝ) := by exact_mod_cast hk1
  obtain ⟨Cdiv, hCdivpos, hCdiv⟩ := card_divisors_le_rpow_pt k hk1
  have hkbound : 20 * ((k:ℝ)⁻¹) ≤ ε/4 := by
    have h1 : (80:ℝ)/ε ≤ (k:ℝ) := by
      have ha : ((⌈80/ε⌉₊ : ℕ) : ℝ) ≤ (k:ℝ) := by
        have : ⌈80/ε⌉₊ ≤ k := by omega
        exact_mod_cast this
      have hb : (80:ℝ)/ε ≤ ((⌈80/ε⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
      linarith
    have h2 : (k:ℝ)⁻¹ ≤ ε/80 := by
      have h3 : (1:ℝ) ≤ (ε/80) * (k:ℝ) := by
        have h4 : (0:ℝ) < ε/80 := by positivity
        have h6 : (ε/80) * ((80:ℝ)/ε) ≤ (ε/80) * (k:ℝ) :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt h4)
        have h7 : (ε/80) * ((80:ℝ)/ε) = 1 := by field_simp
        linarith
      have h5 : (k:ℝ)⁻¹ = 1/(k:ℝ) := (one_div (k:ℝ)).symm
      rw [h5]
      exact (div_le_iff₀ hkR).mpr (by linarith)
    have h8 : 20 * (k:ℝ)⁻¹ ≤ 20 * (ε/80) := mul_le_mul_of_nonneg_left h2 (by norm_num)
    have h9 : 20 * (ε/80) = ε/4 := by ring
    linarith
  set Kc : ℝ := 2400 * Cdiv^20 * (2:ℝ)^(21*ε/4) * 2^21 * 24 * 42^20 with hKc
  have hKcpos : (0:ℝ) < Kc := by
    rw [hKc]
    have h1 : (0:ℝ) < Cdiv^20 := by positivity
    have h2 : (0:ℝ) < (2:ℝ)^(21*ε/4) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  refine ⟨Kc, max (max 8 (((2:ℝ)^21 / (ε/168)^21)^(8/ε))) 2, hKcpos, ?_⟩
  intro N A T u q χ Nv hN hA hA2 hC hT2 hTN hu1 hu2
  set X : ℝ := Kc * (N:ℝ)^(1+ε) / T with hX
  have hN₀8 : (8:ℝ) ≤ (N:ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₀X : ((2:ℝ)^21 / (ε/168)^21)^(8/ε) ≤ (N:ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN₀2 : (2:ℝ) ≤ (N:ℝ) := le_trans (le_max_right _ _) hN
  have hN2 : 2 ≤ N := by exact_mod_cast hN₀2
  have hNpos : (0:ℝ) < (N:ℝ) := by linarith
  have hδpos : (0:ℝ) < ε/168 := by positivity
  -- the coefficient bound
  have hcoefpow : (2:ℝ)^21 / (ε/168)^21 ≤ (N:ℝ)^(ε/8) := by
    have hx : (((2:ℝ)^21 / (ε/168)^21)^(8/ε))^(ε/8) = (2:ℝ)^21 / (ε/168)^21 := by
      rw [← Real.rpow_mul (by positivity : (0:ℝ) ≤ (2:ℝ)^21 / (ε/168)^21)]
      have : (8/ε)*(ε/8) = 1 := by field_simp
      rw [this, Real.rpow_one]
    rw [← hx]
    exact Real.rpow_le_rpow (by positivity) hN₀X (by linarith)
  -- the logarithmic gain
  have hlogkey : (1 + Real.log (N:ℝ))^21 ≤ (N:ℝ)^(ε/4) := by
    have hlog3 : (1:ℝ) < Real.log (3:ℝ) := by
      have h1 : Real.exp 1 < (3:ℝ) := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.log (Real.exp 1) < Real.log (3:ℝ) := Real.log_lt_log (Real.exp_pos 1) h1
      rwa [Real.log_exp] at h2
    have hlogN1 : (1:ℝ) ≤ Real.log (N:ℝ) := by
      have h2 : Real.log (3:ℝ) ≤ Real.log (N:ℝ) :=
        Real.log_le_log (by norm_num) (by linarith : (3:ℝ) ≤ (N:ℝ))
      linarith
    have hlogNpos : (0:ℝ) < Real.log (N:ℝ) := by linarith
    have hb : Real.log (N:ℝ) ≤ (N:ℝ)^(ε/168)/(ε/168) :=
      Real.log_le_rpow_div (by linarith) hδpos
    have e1 : (1 + Real.log (N:ℝ))^21 ≤ (2 * ((N:ℝ)^(ε/168)/(ε/168)))^21 := by
      apply pow_le_pow_left₀ (by linarith)
      linarith
    have e2 : (2 * ((N:ℝ)^(ε/168)/(ε/168)))^21
        = ((2:ℝ)^21 / (ε/168)^21) * ((N:ℝ)^(ε/168))^21 := by
      rw [mul_pow, div_pow]
      ring
    have e3 : ((N:ℝ)^(ε/168))^21 = (N:ℝ)^(ε/8) := by
      rw [← Real.rpow_natCast ((N:ℝ)^(ε/168)) 21, ← Real.rpow_mul (by linarith)]
      congr 1
      ring
    have eqt : (2 * ((N:ℝ)^(ε/168)/(ε/168)))^21
        = ((2:ℝ)^21 / (ε/168)^21) * (N:ℝ)^(ε/8) := by
      rw [e2, e3]
    have hp1 : ((2:ℝ)^21 / (ε/168)^21) * (N:ℝ)^(ε/8) ≤ (N:ℝ)^(ε/8) * ((N:ℝ)^(ε/8)) := by
      apply mul_le_mul_of_nonneg_right hcoefpow (by positivity)
    have e5 : (N:ℝ)^(ε/8) * ((N:ℝ)^(ε/8)) = (N:ℝ)^(ε/4) := by
      rw [← Real.rpow_add (by linarith)]
      congr 1
      ring
    calc (1 + Real.log (N:ℝ))^21 ≤ (2 * ((N:ℝ)^(ε/168)/(ε/168)))^21 := e1
      _ = ((2:ℝ)^21 / (ε/168)^21) * (N:ℝ)^(ε/8) := eqt
      _ ≤ (N:ℝ)^(ε/8) * ((N:ℝ)^(ε/8)) := hp1
      _ = (N:ℝ)^(ε/4) := e5
  -- per tuple bound
  have hcast : ∀ n : Fin 20 → ℕ, ((∏ j, n j : ℕ) : ℝ) = ( ∏ j, ((n) j : ℝ)) := by
    intro n
    rw [Nat.cast_prod]
  have hNA : (0:ℝ) < (N:ℝ) - A := by
    have h1 : (N:ℝ) ^ (2/3:ℝ) < (N:ℝ) ^ (1:ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
    rw [Real.rpow_one] at h1
    linarith
  have hcbrt : (2:ℝ) ≤ (N:ℝ)^(1/3:ℝ) := by
    have h1 : ((2:ℝ))^3 ≤ (N:ℝ) := by
      have h9 : (8:ℝ) ≤ (N:ℝ) := hN₀8
      have h10 : ((2:ℝ))^3 = 8 := by norm_num
      linarith
    have hexp : (2:ℝ) = ((2:ℝ)^3)^(1/3:ℝ) := by
      rw [← Real.rpow_natCast (2:ℝ) 3, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      exact (show (2:ℝ)^(((3:ℕ):ℝ) * (1/3:ℝ)) = (2:ℝ) from by
        rw [show ((3:ℕ):ℝ) * (1/3:ℝ) = (1:ℝ) by norm_num, Real.rpow_one]).symm
    rw [hexp]
    exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have h23 : (N:ℝ)^(2/3:ℝ) ≤ (N:ℝ)/2 := by
    have h1 : (N:ℝ)^(2/3:ℝ) = (N:ℝ)^(1/3:ℝ) * (N:ℝ)^(1/3:ℝ) := by
      rw [← Real.rpow_add (by linarith)]
      congr 1
      ring
    have h3 : (N:ℝ)^(1/3:ℝ) * (N:ℝ)^(1/3:ℝ) * (N:ℝ)^(1/3:ℝ) = (N:ℝ) := by
      rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
      rw [show (1/3:ℝ) + 1/3 + 1/3 = 1 by ring, Real.rpow_one]
    have h4 : (0:ℝ) ≤ (N:ℝ)^(1/3:ℝ) := by positivity
    have h5 : (N:ℝ)^(1/3:ℝ) * (N:ℝ)^(1/3:ℝ) * 2
        ≤ (N:ℝ)^(1/3:ℝ) * (N:ℝ)^(1/3:ℝ) * (N:ℝ)^(1/3:ℝ) := by
      have h6 : (0:ℝ) ≤ (N:ℝ)^(1/3:ℝ) * (N:ℝ)^(1/3:ℝ) := by positivity
      nlinarith
    rw [h1, h3] at *
    linarith
  have hu1 : 1 ≤ u := by linarith
  have hu'1 : 1 ≤ (N:ℝ) - A := by linarith
  have hu0 : 0 < u := by linarith
  have huN : u ≤ N := hu2
  have hu'0 : 0 < (N:ℝ) - A := by linarith
  have hu'N : (N:ℝ) - A ≤ (N:ℝ) := by linarith
  set S1 : ℕ → ℝ := fun m => 12 * ((m:ℝ) + u) ^ 2 /
    ((m:ℝ) * ((m:ℝ) + u + T * |u - (m:ℝ)|)) with hS1
  set S2 : ℕ → ℝ := fun m => 12 * ((m:ℝ) + ((N:ℝ) - A)) ^ 2 /
    ((m:ℝ) * ((m:ℝ) + ((N:ℝ) - A) + T * |((N:ℝ) - A) - (m:ℝ)|)) with hS2
  have hS1nn : ∀ m, 0 ≤ S1 m := by
    intro m; rw [hS1]; positivity
  have hS2nn : ∀ m, 0 ≤ S2 m := by
    intro m; rw [hS2]; positivity
  have hper : ∀ n ∈ Fintype.piFinset (fun j : Fin 20 => dyad (Nv j)),
      ‖(  ∏ j : Fin 20, aj (j.val + 1) ((n) j) * (χ) ((n) j))‖ * ((  if (((u / ( ∏ j, ((n) j : ℝ))) : ℝ)) = 1 then 1 / 2 + (((1 + 1 / Real.log N) : ℝ)) / ((T : ℝ)) else 2 * (((u / ( ∏ j, ((n) j : ℝ))) : ℝ)) ^ (((1 + 1 / Real.log N) : ℝ)) * min 1 (1 / (((T : ℝ)) * |Real.log (((u / ( ∏ j, ((n) j : ℝ))) : ℝ))|))) +
        (  if (((((N : ℝ) - A) / ( ∏ j, ((n) j : ℝ))) : ℝ)) = 1 then 1 / 2 + (((1 + 1 / Real.log N) : ℝ)) / ((T : ℝ)) else 2 * (((((N : ℝ) - A) / ( ∏ j, ((n) j : ℝ))) : ℝ)) ^ (((1 + 1 / Real.log N) : ℝ)) * min 1 (1 / (((T : ℝ)) * |Real.log (((((N : ℝ) - A) / ( ∏ j, ((n) j : ℝ))) : ℝ))|))))
      ≤ ‖(  ∏ j : Fin 20, aj (j.val + 1) ((n) j) * (χ) ((n) j))‖ * (S1 (∏ j, n j) + S2 (∏ j, n j)) := by
    intro n hn
    have hm1 : 1 ≤ ∏ j, n j := by
      have h1 : (1:ℝ) ≤ ((∏ j, n j : ℕ) : ℝ) := by
        rw [hcast n]; exact Pn_one_le_pt hn
      exact_mod_cast h1
    have hPn : ( ∏ j, ((n) j : ℝ)) = ((∏ j, n j : ℕ) : ℝ) := (hcast n).symm
    have h1 := Bterm_v_bound_pt (N := N) hN2 (T := T) (v := u) hT2 hu0 huN hm1
    have h2 := Bterm_v_bound_pt (N := N) hN2 (T := T) (v := (N:ℝ) - A) hT2 hu'0 hu'N hm1
    have h1' : (  if (((u / ((∏ j, n j : ℕ) : ℝ)) : ℝ)) = 1 then 1 / 2 + (((1 + 1 / Real.log N) : ℝ)) / ((T : ℝ)) else 2 * (((u / ((∏ j, n j : ℕ) : ℝ)) : ℝ)) ^ (((1 + 1 / Real.log N) : ℝ)) * min 1 (1 / (((T : ℝ)) * |Real.log (((u / ((∏ j, n j : ℕ) : ℝ)) : ℝ))|)))
        ≤ S1 (∏ j, n j) := by
      rw [hS1]
      exact h1
    have h2' : (  if (((((N:ℝ) - A) / ((∏ j, n j : ℕ) : ℝ)) : ℝ)) = 1 then 1 / 2 + (((1 + 1 / Real.log N) : ℝ)) / ((T : ℝ)) else 2 * (((((N:ℝ) - A) / ((∏ j, n j : ℕ) : ℝ)) : ℝ)) ^ (((1 + 1 / Real.log N) : ℝ)) * min 1 (1 / (((T : ℝ)) * |Real.log (((((N:ℝ) - A) / ((∏ j, n j : ℕ) : ℝ)) : ℝ))|)))
        ≤ S2 (∏ j, n j) := by
      rw [hS2]
      exact h2
    rw [hPn]
    exact mul_le_mul_of_nonneg_left (add_le_add h1' h2') (norm_nonneg _)
  refine le_trans (Finset.sum_le_sum hper) ?_
  have hdist : ∑ n ∈ Fintype.piFinset (fun j : Fin 20 => dyad (Nv j)),
      ‖(  ∏ j : Fin 20, aj (j.val + 1) ((n) j) * (χ) ((n) j))‖ * (S1 (∏ j, n j) + S2 (∏ j, n j))
      = (∑ n ∈ Fintype.piFinset (fun j : Fin 20 => dyad (Nv j)), ‖(  ∏ j : Fin 20, aj (j.val + 1) ((n) j) * (χ) ((n) j))‖ * S1 (∏ j, n j))
        + ∑ n ∈ Fintype.piFinset (fun j : Fin 20 => dyad (Nv j)), ‖(  ∏ j : Fin 20, aj (j.val + 1) ((n) j) * (χ) ((n) j))‖ * S2 (∏ j, n j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [hdist]
  have hCc : ∀ n ∈ Fintype.piFinset (fun j : Fin 20 => dyad (Nv j)),
      ‖(  ∏ j : Fin 20, aj (j.val + 1) ((n) j) * (χ) ((n) j))‖ ≤ (21 * Real.log (2 * N))^20 := fun n hn => coef_norm_le_pt χ hC hN2 hn
  have hCc0 : (0:ℝ) ≤ (21 * Real.log (2 * N))^20 := by positivity
  have hM₀1 : 1 ≤ 2^20 * N + 1 := by omega
  have hAdivdef : ∀ m : ℕ, 1 ≤ m → m ≤ 2^20 * N + 1 →
      ((m.divisors.card : ℝ))^20 ≤ Cdiv^20 * (((2^20 * N + 1 : ℕ)) : ℝ)^(ε/4) := by
    intro m hm1 hmM
    have h1 : (m.divisors.card : ℝ) ≤ Cdiv * (m:ℝ)^((k:ℝ)⁻¹) := hCdiv m hm1
    have h2 : (0:ℝ) ≤ (m.divisors.card : ℝ) := by positivity
    have h3 : ((m.divisors.card : ℝ))^20 ≤ (Cdiv * (m:ℝ)^((k:ℝ)⁻¹))^20 :=
      pow_le_pow_left₀ h2 h1 20
    have h5 : ((m:ℝ)^((k:ℝ)⁻¹))^20 = (m:ℝ)^(20*(k:ℝ)⁻¹) := by
      rw [← Real.rpow_natCast ((m:ℝ)^((k:ℝ)⁻¹)) 20, ← Real.rpow_mul (by positivity)]
      congr 1
      ring
    have h6 : (m:ℝ)^(20*(k:ℝ)⁻¹) ≤ (m:ℝ)^(ε/4) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) hkbound
    have h7 : (m:ℝ)^(ε/4) ≤ (((2^20 * N + 1 : ℕ)) : ℝ)^(ε/4) := by
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      exact_mod_cast hmM
    have h8 : (0:ℝ) ≤ Cdiv^20 := by positivity
    calc ((m.divisors.card : ℝ))^20
        ≤ (Cdiv * (m:ℝ)^((k:ℝ)⁻¹))^20 := h3
      _ = Cdiv^20 * ((m:ℝ)^((k:ℝ)⁻¹))^20 := by rw [mul_pow]
      _ = Cdiv^20 * (m:ℝ)^(20*(k:ℝ)⁻¹) := by rw [h5]
      _ ≤ Cdiv^20 * (m:ℝ)^(ε/4) := by
          apply mul_le_mul_of_nonneg_left h6 h8
      _ ≤ Cdiv^20 * (((2^20 * N + 1 : ℕ)) : ℝ)^(ε/4) := by
          apply mul_le_mul_of_nonneg_left h7 h8
  have hb1 := sum_coef_le_pt (χ := χ) hC hN2 (Cc := (21 * Real.log (2 * N))^20)
    (Adiv := Cdiv^20 * (((2^20 * N + 1 : ℕ)) : ℝ)^(ε/4)) hCc0 (by positivity) hCc hAdivdef
    S1 hS1nn
  have hb2 := sum_coef_le_pt (χ := χ) hC hN2 (Cc := (21 * Real.log (2 * N))^20)
    (Adiv := Cdiv^20 * (((2^20 * N + 1 : ℕ)) : ℝ)^(ε/4)) hCc0 (by positivity) hCc hAdivdef
    S2 hS2nn
  have hs1 : ∑ m ∈ Finset.Icc 1 (2^20 * N + 1), S1 m
      ≤ 1200 * (((2^20 * N + 1 : ℕ)) : ℝ) * (1 + Real.log (((2^20 * N + 1 : ℕ)) : ℝ)) / T := by
    have h := sum_S_bound2_pt (v := u) (T := T) (M := 2^20 * N + 1)
      hu1 hT2 hM₀1 (by push_cast; nlinarith) (by push_cast; linarith)
    rw [hS1]
    exact h
  have hs2 : ∑ m ∈ Finset.Icc 1 (2^20 * N + 1), S2 m
      ≤ 1200 * (((2^20 * N + 1 : ℕ)) : ℝ) * (1 + Real.log (((2^20 * N + 1 : ℕ)) : ℝ)) / T := by
    have h := sum_S_bound2_pt (v := (N:ℝ) - A) (T := T) (M := 2^20 * N + 1)
      hu'1 hT2 hM₀1 (by push_cast; nlinarith) (by push_cast; linarith)
    rw [hS2]
    exact h
  have hM₀le : (((2^20 * N + 1 : ℕ)) : ℝ) ≤ 2^21 * (N:ℝ) := by push_cast; nlinarith
  have hlogM₀ : 1 + Real.log (((2^20 * N + 1 : ℕ)) : ℝ) ≤ 24 * (1 + Real.log (N:ℝ)) := by
    have h1 : (1:ℝ) ≤ ((2^20 * N + 1 : ℕ) : ℝ) := by push_cast; nlinarith
    have h2 : Real.log (((2^20 * N + 1 : ℕ)) : ℝ) ≤ Real.log (2^21 * (N:ℝ)) :=
      Real.log_le_log (by linarith) hM₀le
    have h3 : Real.log (2^21 * (N:ℝ)) = 21 * Real.log 2 + Real.log (N:ℝ) := by
      rw [Real.log_mul (by norm_num) (by linarith), Real.log_pow]; push_cast; ring
    have hlog2 : Real.log 2 ≤ (1:ℝ) := by
      have := Real.log_two_lt_d9
      linarith
    have hLnonneg : (0:ℝ) ≤ Real.log (N:ℝ) :=
      Real.log_nonneg (by linarith : (1:ℝ) ≤ (N:ℝ))
    linarith
  have hAdivle : Cdiv^20 * (((2^20 * N + 1 : ℕ)) : ℝ)^(ε/4)
      ≤ Cdiv^20 * ((2:ℝ)^(21*ε/4) * (N:ℝ)^(ε/4)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hbase : (((2^20 * N + 1 : ℕ)) : ℝ)^(ε/4) ≤ (2^21 * (N:ℝ))^(ε/4) :=
      Real.rpow_le_rpow (by positivity) hM₀le (by linarith)
    have heq : (2^21 * (N:ℝ))^(ε/4) = (2:ℝ)^(21*ε/4) * (N:ℝ)^(ε/4) := by
      rw [Real.mul_rpow (by norm_num) (by linarith)]
      have h2 : ((2:ℝ)^21)^(ε/4) = (2:ℝ)^(21*ε/4) := by
        rw [← Real.rpow_natCast (2:ℝ) 21, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
        congr 1
        ring
      rw [h2]
    exact hbase.trans (le_of_eq heq)
  have hCcle : (21 * Real.log (2 * N))^20 ≤ 42^20 * (1 + Real.log (N:ℝ))^20 := by
    have h1 : Real.log (2 * (N:ℝ)) = Real.log 2 + Real.log (N:ℝ) := by
      rw [Real.log_mul (by norm_num) (by linarith)]
    have h2 : Real.log 2 ≤ (1:ℝ) := by
      have := Real.log_two_lt_d9
      linarith
    have h6 : (21:ℝ) * Real.log (2 * ↑N) ≤ 42 * (1 + Real.log (↑N)) := by
      rw [h1]
      have h5 : (0:ℝ) ≤ Real.log (↑N) := Real.log_nonneg (by linarith)
      nlinarith
    calc (21 * Real.log (2 * N))^20 ≤ (42 * (1 + Real.log (N:ℝ)))^20 := by
          have hpos : (0:ℝ) ≤ 21 * Real.log (2 * (N:ℝ)) := by
            have h7 : (0:ℝ) ≤ Real.log (2 * (N:ℝ)) :=
              Real.log_nonneg (by linarith : (1:ℝ) ≤ 2 * (N:ℝ))
            linarith
          exact pow_le_pow_left₀ hpos h6 20
      _ = 42^20 * (1 + Real.log (N:ℝ))^20 := by rw [mul_pow]
  have hlam : (0:ℝ) < T := by linarith
  have hM₀1R : (1:ℝ) ≤ (((2^20 * N + 1 : ℕ)) : ℝ) := by
    have h2 : (((2^20 * N + 1 : ℕ)) : ℝ) = (2:ℝ)^20 * (N:ℝ) + 1 := by push_cast; ring
    rw [h2]
    have h3 : (0:ℝ) < (2:ℝ)^20 := by positivity
    have h4 : (0:ℝ) ≤ (N:ℝ) := by linarith
    nlinarith
  have hlogM₀nn : (0:ℝ) ≤ Real.log (((2^20 * N + 1 : ℕ)) : ℝ) := Real.log_nonneg hM₀1R
  have hbig : (21 * Real.log (2 * N))^20 * (Cdiv^20 * (((2^20 * N + 1 : ℕ)) : ℝ)^(ε/4))
        * (1200 * (((2^20 * N + 1 : ℕ)) : ℝ) * (1 + Real.log (((2^20 * N + 1 : ℕ)) : ℝ)) / T)
      ≤ (1/2) * X := by
    have hB' : (0:ℝ) ≤ Cdiv^20 * (((2^20 * N + 1 : ℕ)) : ℝ)^(ε/4) := by positivity
    have hposA : (0:ℝ) ≤ (42^20 * (1 + Real.log (N:ℝ))^20) * (Cdiv^20 * ((2:ℝ)^(21*ε/4) * (N:ℝ)^(ε/4))) := by
      have h7 : (0:ℝ) ≤ Real.log (N:ℝ) := Real.log_nonneg (by linarith)
      have h8 : (0:ℝ) ≤ 1 + Real.log (N:ℝ) := by linarith
      exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg h8 20))
        (mul_nonneg (pow_nonneg (le_of_lt hCdivpos) 20)
          (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by linarith) _)))
    have hposlog : (0:ℝ) ≤ 1 + Real.log (N:ℝ) := by
      have h7 : (0:ℝ) ≤ Real.log (N:ℝ) := Real.log_nonneg (by linarith)
      linarith
    have hA : (0:ℝ) ≤ 42^20 * (1 + Real.log (N:ℝ))^20 :=
      mul_nonneg (by norm_num) (pow_nonneg hposlog 20)
    have hB : (0:ℝ) ≤ Cdiv^20 * ((2:ℝ)^(21*ε/4) * (N:ℝ)^(ε/4)) :=
      mul_nonneg (pow_nonneg (le_of_lt hCdivpos) 20)
        (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by linarith) _))
    have e3 : 1200 * (((2^20 * N + 1 : ℕ)) : ℝ) * (1 + Real.log (((2^20 * N + 1 : ℕ)) : ℝ)) / T
        ≤ 1200 * (2^21 * (N:ℝ)) * (24 * (1 + Real.log (N:ℝ))) / T := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hlam)
      have h1 : (0:ℝ) ≤ (((2^20 * N + 1 : ℕ)) : ℝ) := by positivity
      have ha : 1200 * (((2^20 * N + 1 : ℕ)) : ℝ) ≤ 1200 * (2^21 * (N:ℝ)) :=
        mul_le_mul_of_nonneg_left hM₀le (by norm_num)
      have hb : (1 + Real.log (((2^20 * N + 1 : ℕ)) : ℝ)) ≤ 24 * (1 + Real.log (N:ℝ)) := hlogM₀
      calc 1200 * (((2^20 * N + 1 : ℕ)) : ℝ) * (1 + Real.log (((2^20 * N + 1 : ℕ)) : ℝ))
          ≤ 1200 * (2^21 * (N:ℝ)) * (1 + Real.log (((2^20 * N + 1 : ℕ)) : ℝ)) := by
            apply mul_le_mul_of_nonneg_right ha; linarith
        _ ≤ 1200 * (2^21 * (N:ℝ)) * (24 * (1 + Real.log (N:ℝ))) := by
            apply mul_le_mul_of_nonneg_left hb; positivity
    have hs : (21 * Real.log (2 * N))^20 * (Cdiv^20 * (((2^20 * N + 1 : ℕ)) : ℝ)^(ε/4))
          * (1200 * (((2^20 * N + 1 : ℕ)) : ℝ) * (1 + Real.log (((2^20 * N + 1 : ℕ)) : ℝ)) / T)
        ≤ (42^20 * (1 + Real.log (N:ℝ))^20) * (Cdiv^20 * ((2:ℝ)^(21*ε/4) * (N:ℝ)^(ε/4)))
          * (1200 * (2^21 * (N:ℝ)) * (24 * (1 + Real.log (N:ℝ))) / T) := by
      exact mul_le_mul (mul_le_mul hCcle hAdivle hB' hA) e3 (by positivity) hposA
    refine hs.trans ?_
    have hsplit2 : (N:ℝ)^(1+ε/4) = (N:ℝ)^(ε/4) * (N:ℝ) := by
      nth_rewrite 1 [show (1:ℝ) + ε/4 = ε/4 + 1 by ring]
      rw [Real.rpow_add (by linarith : (0:ℝ) < (N:ℝ)), Real.rpow_one]
    have hCst : (42^20 * (1 + Real.log (N:ℝ))^20) * (Cdiv^20 * ((2:ℝ)^(21*ε/4) * (N:ℝ)^(ε/4)))
          * (1200 * (2^21 * (N:ℝ)) * (24 * (1 + Real.log (N:ℝ))) / T)
        = (Kc/2) * ((1 + Real.log (N:ℝ))^21 * ((N:ℝ)^(ε/4) * (N:ℝ)) / T) := by
      rw [hKc]
      field_simp
      ring
    rw [hCst]
    have hlog1 : (1:ℝ) ≤ 1 + Real.log (N:ℝ) := by
      have h7 : (0:ℝ) ≤ Real.log (N:ℝ) := Real.log_nonneg (by linarith)
      linarith
    have hpow : (1 + Real.log (N:ℝ))^20 * (1 + Real.log (N:ℝ)) = (1 + Real.log (N:ℝ))^21 := by
      ring
    have hfin : (Kc/2) * ((1 + Real.log (N:ℝ))^21 * ((N:ℝ)^(ε/4) * (N:ℝ)) / T)
        ≤ (1/2) * X := by
      have h1 : (1 + Real.log (N:ℝ))^21 * ((N:ℝ)^(ε/4) * (N:ℝ))
          ≤ (N:ℝ)^(ε/4) * ((N:ℝ)^(ε/4) * (N:ℝ)) := by
        apply mul_le_mul_of_nonneg_right hlogkey
        positivity
      have h2 : (N:ℝ)^(ε/4) * ((N:ℝ)^(ε/4) * (N:ℝ)) = (N:ℝ)^(1+ε/2) := by
        rw [← hsplit2, ← Real.rpow_add (by linarith : (0:ℝ) < (N:ℝ))]
        congr 1
        ring
      have h3 : (N:ℝ)^(1+ε/2) ≤ (N:ℝ)^(1+ε) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ (N:ℝ)) (by linarith)
      have hT0 : (0:ℝ) < T := hlam
      have hstep : (1 + Real.log (N:ℝ))^21 * ((N:ℝ)^(ε/4) * (N:ℝ)) / T ≤ (N:ℝ)^(1+ε)/T := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hT0)
        linarith [h1, h2, h3]
      have hKc0 : (0:ℝ) ≤ Kc/2 := by linarith [hKcpos]
      have hstep2 : (Kc/2) * ((1 + Real.log (N:ℝ))^21 * ((N:ℝ)^(ε/4) * (N:ℝ)) / T)
          ≤ (Kc/2) * ((N:ℝ)^(1+ε)/T) := by
        apply mul_le_mul_of_nonneg_left hstep hKc0
      have hXeq : (Kc/2) * ((N:ℝ)^(1+ε)/T) = (1/2) * X := by
        rw [hX]
        ring
      rw [hXeq] at hstep2
      exact hstep2
    exact hfin
  have hsumA1 : ∑ n ∈ Fintype.piFinset (fun j : Fin 20 => dyad (Nv j)), ‖(  ∏ j : Fin 20, aj (j.val + 1) ((n) j) * (χ) ((n) j))‖ * S1 (∏ j, n j)
      ≤ (21 * Real.log (2 * N))^20 * (Cdiv^20 * (((2^20 * N + 1 : ℕ)) : ℝ)^(ε/4))
        * (1200 * (((2^20 * N + 1 : ℕ)) : ℝ) * (1 + Real.log (((2^20 * N + 1 : ℕ)) : ℝ)) / T) :=
    le_trans hb1 (mul_le_mul_of_nonneg_left hs1 (by positivity))
  have hsumA2 : ∑ n ∈ Fintype.piFinset (fun j : Fin 20 => dyad (Nv j)), ‖(  ∏ j : Fin 20, aj (j.val + 1) ((n) j) * (χ) ((n) j))‖ * S2 (∏ j, n j)
      ≤ (21 * Real.log (2 * N))^20 * (Cdiv^20 * (((2^20 * N + 1 : ℕ)) : ℝ)^(ε/4))
        * (1200 * (((2^20 * N + 1 : ℕ)) : ℝ) * (1 + Real.log (((2^20 * N + 1 : ℕ)) : ℝ)) / T) :=
    le_trans hb2 (mul_le_mul_of_nonneg_left hs2 (by positivity))
  have hsum1 : ∑ n ∈ Fintype.piFinset (fun j : Fin 20 => dyad (Nv j)), ‖(  ∏ j : Fin 20, aj (j.val + 1) ((n) j) * (χ) ((n) j))‖ * S1 (∏ j, n j)
      ≤ (1/2) * X := by linarith [hsumA1, hbig]
  have hsum2 : ∑ n ∈ Fintype.piFinset (fun j : Fin 20 => dyad (Nv j)), ‖(  ∏ j : Fin 20, aj (j.val + 1) ((n) j) * (χ) ((n) j))‖ * S2 (∏ j, n j)
      ≤ (1/2) * X := by linarith [hsumA2, hbig]
  linarith [hsum1, hsum2]


private theorem perron_error_pt : ∀ ε : ℝ, 0 < ε → ∃ K N₀ : ℝ, 0 < K ∧ ∀ (N : ℕ) (A T u : ℝ)
    (q : ℕ) (χ : DirichletCharacter ℂ q) (Nv : Fin 20 → ℝ), N₀ ≤ N → 0 ≤ A →
    A ≤ (N : ℝ) ^ (2 / 3 : ℝ) → Cond35 N Nv → 2 ≤ T → T ≤ N → (N : ℝ) - A ≤ u → u ≤ N →
    ∑ n ∈ Fintype.piFinset (fun j : Fin 20 => dyad (Nv j)),
      ‖(  ∏ j : Fin 20, aj (j.val + 1) ((n) j) * (χ) ((n) j))‖ * (‖( if 1 ≤ (((u / ( ∏ j, ((n) j : ℝ))) : ℝ)) then 1 else 0) - (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), ((((u / ( ∏ j, ((n) j : ℝ))) : ℝ)) : ℂ) ^ (((((1 + 1 / Real.log N) : ℝ)) : ℂ) + t * Complex.I) / (((((1 + 1 / Real.log N) : ℝ)) : ℂ) + t * Complex.I))‖ +
        ‖( if 1 ≤ (((((N : ℝ) - A) / ( ∏ j, ((n) j : ℝ))) : ℝ)) then 1 else 0) -
          (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), ((((((N : ℝ) - A) / ( ∏ j, ((n) j : ℝ))) : ℝ)) : ℂ) ^ (((((1 + 1 / Real.log N) : ℝ)) : ℂ) + t * Complex.I) / (((((1 + 1 / Real.log N) : ℝ)) : ℂ) + t * Complex.I))‖)
      ≤ K * (N : ℝ) ^ (1 + ε) / T := by
  intro ε hε
  obtain ⟨K, N₀, hK, hS⟩ := perron_sum_leaf_pt ε hε
  refine ⟨K, max N₀ 2, hK, ?_⟩
  intro N A T u q χ Nv hN hA hA2 hC hT2 hTN hu1 hu2
  have hN0 : N₀ ≤ (N : ℝ) := le_trans (le_max_left _ _) hN
  have hN2 : (2 : ℝ) ≤ N := le_trans (le_max_right _ _) hN
  have hNA : 0 < (N : ℝ) - A := by
    have : (N : ℝ) ^ (2 / 3 : ℝ) < (N : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
    rw [Real.rpow_one] at this
    linarith
  have hc : 0 < 1 + 1 / Real.log N := by
    have : 0 ≤ 1 / Real.log N := by
      apply div_nonneg zero_le_one; exact Real.log_natCast_nonneg N
    linarith
  refine le_trans ?_ (hS N A T u q χ Nv hN0 hA hA2 hC hT2 hTN hu1 hu2)
  apply Finset.sum_le_sum
  intro n hn
  have hP := Pn_pos_pt hn
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact add_le_add
    (perron_single_leaf_pt _ T _ hc (by linarith) (div_pos (lt_of_lt_of_le hNA hu1) hP))
    (perron_single_leaf_pt _ T _ hc (by linarith) (div_pos hNA hP))


private theorem dsum_eq_step_pt {q : ℕ} (Nv : Fin 20 → ℝ) (χ : DirichletCharacter ℂ q) (N : ℕ) (A u : ℝ)
    (hu : (N : ℝ) - A ≤ u) :
    (  ∑ n ∈ (Fintype.piFinset fun j : Fin 20 => dyad ((Nv) j)).filter
      (fun n => ((N) : ℝ) - ((A : ℝ)) < ∏ j, (n j : ℝ) ∧ ∏ j, (n j : ℝ) ≤ ((u : ℝ))),
    ∏ j : Fin 20, aj (j.val + 1) (n j) * (χ) (n j)) = ∑ n ∈ Fintype.piFinset (fun j : Fin 20 => dyad (Nv j)),
      (  ∏ j : Fin 20, aj (j.val + 1) ((n) j) * (χ) ((n) j)) * (( if 1 ≤ (((u / ( ∏ j, ((n) j : ℝ))) : ℝ)) then 1 else 0) - ( if 1 ≤ (((((N : ℝ) - A) / ( ∏ j, ((n) j : ℝ))) : ℝ)) then 1 else 0)) := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  have hP := Pn_pos_pt hn
  have e1 : (1 ≤ u / ( ∏ j, ((n) j : ℝ))) ↔ ( ∏ j, ((n) j : ℝ)) ≤ u := by rw [le_div_iff₀ hP, one_mul]
  have e2 : (1 ≤ ((N : ℝ) - A) / ( ∏ j, ((n) j : ℝ))) ↔ ( ∏ j, ((n) j : ℝ)) ≤ (N : ℝ) - A := by
    rw [le_div_iff₀ hP, one_mul]
  simp only [e1, e2]
  by_cases h1 : (N : ℝ) - A < ( ∏ j, ((n) j : ℝ))
  · have h3 : ¬ ( ∏ j, ((n) j : ℝ)) ≤ (N : ℝ) - A := not_le.mpr h1
    by_cases h2 : ( ∏ j, ((n) j : ℝ)) ≤ u
    · simp [h1, h2, h3]
    · simp [h1, h2, h3]
  · have h1' : ( ∏ j, ((n) j : ℝ)) ≤ (N : ℝ) - A := not_lt.mp h1
    have h2 : ( ∏ j, ((n) j : ℝ)) ≤ u := le_trans h1' hu
    simp [h1, h2, h1']


private theorem perronTrunc_split_pt : (  ∀ ε : ℝ, 0 < ε → ∃ K N₀ : ℝ, 0 < K ∧ ∀ (N : ℕ) (A T u : ℝ) (q : ℕ)
    (χ : DirichletCharacter ℂ q) (Nv : Fin 20 → ℝ), N₀ ≤ N → 0 ≤ A →
    A ≤ (N : ℝ) ^ (2 / 3 : ℝ) → Cond35 N Nv → 2 ≤ T → T ≤ N → (N : ℝ) - A ≤ u → u ≤ N →
    ‖(  ∑ n ∈ (Fintype.piFinset fun j : Fin 20 => dyad ((Nv) j)).filter
      (fun n => ((N) : ℝ) - ((A : ℝ)) < ∏ j, (n j : ℝ) ∧ ∏ j, (n j : ℝ) ≤ ((u : ℝ))),
    ∏ j : Fin 20, aj (j.val + 1) (n j) * (χ) (n j)) - (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1 + 1 / Real.log N) : ℝ)) : ℂ) + t * Complex.I) *
    (((((u : ℝ)) : ℂ) ^ (((((1 + 1 / Real.log N) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 + 1 / Real.log N) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 + 1 / Real.log N) : ℝ)) : ℂ) + t * Complex.I)))‖ ≤ K * (N : ℝ) ^ (1 + ε) / T) := by
  intro ε hε
  obtain ⟨K, N₀, hK, hB⟩ := perron_error_pt ε hε
  refine ⟨K, max N₀ 2, hK, ?_⟩
  intro N A T u q χ Nv hN hA hA2 hC hT2 hTN hu1 hu2
  have hN0 : N₀ ≤ (N : ℝ) := le_trans (le_max_left _ _) hN
  have hN2 : (2 : ℝ) ≤ N := le_trans (le_max_right _ _) hN
  have hNA : 0 < (N : ℝ) - A := by
    have : (N : ℝ) ^ (2 / 3 : ℝ) < (N : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
    rw [Real.rpow_one] at this
    linarith
  rw [dsum_eq_step_pt Nv χ N A u hu1,
    vline_expand_pt N A T u q χ Nv hNA hu1 (by linarith), ← Finset.sum_sub_distrib]
  refine le_trans (norm_sum_le _ _) (le_trans ?_ (hB N A T u q χ Nv hN0 hA hA2 hC hT2 hTN hu1 hu2))
  apply Finset.sum_le_sum
  intro n _
  rw [← mul_sub, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  set c : ℝ := 1 + 1 / Real.log N
  calc ‖( if 1 ≤ (((u / ( ∏ j, ((n) j : ℝ))) : ℝ)) then 1 else 0) - ( if 1 ≤ (((((N : ℝ) - A) / ( ∏ j, ((n) j : ℝ))) : ℝ)) then 1 else 0) -
        ((  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), ((((u / ( ∏ j, ((n) j : ℝ))) : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I)) - (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), ((((((N : ℝ) - A) / ( ∏ j, ((n) j : ℝ))) : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I)))‖
      = ‖(( if 1 ≤ (((u / ( ∏ j, ((n) j : ℝ))) : ℝ)) then 1 else 0) - (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), ((((u / ( ∏ j, ((n) j : ℝ))) : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I))) -
          (( if 1 ≤ (((((N : ℝ) - A) / ( ∏ j, ((n) j : ℝ))) : ℝ)) then 1 else 0) - (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), ((((((N : ℝ) - A) / ( ∏ j, ((n) j : ℝ))) : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I)))‖ := by
        congr 1; ring
    _ ≤ _ := norm_sub_le _ _

end




open Finset Real
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

noncomputable section




private theorem tChoice_proved : (  ∀ B c1 c2 c3 ε : ℝ, 0 < B → 0 < c1 → 0 < c2 → c1 ≤ c3 → 0 < ε → ε ≤ 1 / 20 →
    ∃ K N₀ : ℝ, ∀ (N : ℕ) (A lam : ℝ) (q : ℕ), N₀ ≤ N → Hyp2 c1 c2 c3 N A lam q →
      2 ≤ Tcut q N A lam ε ∧ Tcut q N A lam ε ≤ N ∧
      (q : ℝ) * (1 + 2 * π * |lam| * A) *
          (Real.log N ^ (20 : ℝ) * (N : ℝ) ^ (1 + ε) / Tcut q N A lam ε)
        ≤ K * (q : ℝ) ^ (1 / 2 : ℝ) * A * Real.log N ^ (-B - 1)) := by
  intro B c1 c2 c3 ε hB hc1 hc2 hc13 hε hε20
  set β : ℝ := B + 21 with hβ
  have hβpos : 0 < β := by linarith
  set δ : ℝ := ε / β with hδ
  have hδpos : 0 < δ := div_pos hε hβpos
  refine ⟨2 * π * (δ ^ β)⁻¹, 1024, ?_⟩
  intro N A lam q hN hyp
  obtain ⟨hlo, hhi, hq1, -, hqτ, hlam⟩ := hyp
  have hNpos : (0 : ℝ) < N := by linarith
  set L := Real.log (N : ℝ) with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hNpos]; linarith [Real.exp_one_lt_d9]
  have hLpos : 0 < L := by linarith
  have hs : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
    have e : (1024 : ℝ) = (2 : ℝ) ^ (10 : ℝ) := by
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1024) hN (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rw [e, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hA1 : 1 ≤ A := by
    refine le_trans ?_ hlo
    have := Real.one_le_rpow hN1 (show (0 : ℝ) ≤ 3 / 5 by norm_num)
    have := Real.one_le_rpow hL1 (show (0 : ℝ) ≤ c3 by linarith)
    nlinarith
  have hApos : 0 < A := by linarith
  -- powers of N
  have pw : ∀ a b : ℝ, (N : ℝ) ^ a * (N : ℝ) ^ b = (N : ℝ) ^ (a + b) := fun a b =>
    (Real.rpow_add hNpos a b).symm
  have hN13 : (N : ℝ) ^ (1 / 10 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hNA : (N : ℝ) ^ (1 / 3 : ℝ) ≤ N / A := by
    rw [le_div_iff₀ hApos]
    calc (N : ℝ) ^ (1 / 3 : ℝ) * A ≤ (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left hhi (by positivity)
      _ = N := by rw [pw]; norm_num
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (q : ℝ) ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := hr ▸ Real.one_le_rpow hq1' (by norm_num)
  have hr0 : 0 < r := by linarith
  have hrr : r * r = q := by rw [hr, ← Real.rpow_add hq0]; norm_num
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = A ^ 2 / N * L ^ (-c1) := ⟨_, rfl⟩
  rw [← hτ] at hqτ hlam
  have hLc1 : 0 < L ^ (-c1) := Real.rpow_pos_of_pos hLpos _
  have hτpos : 0 < τ := by rw [hτ]; exact mul_pos (div_pos (pow_pos hApos 2) hNpos) hLc1
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = N / A + |lam| * N := ⟨_, rfl⟩
  have hPpos : 0 < P := by
    rw [hP]; exact add_pos_of_pos_of_nonneg (div_pos hNpos hApos) (mul_nonneg (abs_nonneg _) hNpos.le)
  obtain ⟨n1, hn1⟩ : ∃ n1 : ℝ, n1 = (N : ℝ) ^ ε := ⟨_, rfl⟩
  have hn1pos : 0 < n1 := by rw [hn1]; exact Real.rpow_pos_of_pos hNpos _
  have hTdef : Tcut q N A lam ε = r * P * (n1 * n1) := by
    rw [Tcut, hr, hP, hn1, pw, show ε + ε = 2 * ε by ring]
  have hn11 : n1 * n1 ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
    rw [hn1, pw]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hn11' : 1 ≤ n1 * n1 := by
    have := Real.one_le_rpow hN1 hε.le; rw [hn1]; nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hTdef]
    have : N / A ≤ P := by rw [hP]; have := abs_nonneg lam; nlinarith
    have h2 : 2 ≤ P := by linarith
    calc (2 : ℝ) ≤ P := h2
      _ ≤ r * P := le_mul_of_one_le_left hPpos.le hr1
      _ ≤ r * P * (n1 * n1) := le_mul_of_one_le_right (mul_pos hr0 hPpos).le hn11'
  · -- T ≤ N
    have ha : r * (N / A) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      apply Real.le_sqrt_of_sq_le
      have h1 : (r * (N / A)) ^ 2 = (r * r) * N ^ 2 / A ^ 2 := by
        field_simp
      rw [h1, hrr, div_le_iff₀ (pow_pos hApos 2)]
      have h2 : (q : ℝ) * N ^ 2 ≤ τ * N ^ 2 := mul_le_mul_of_nonneg_right hqτ (by positivity)
      have h3 : τ * N ^ 2 = N * L ^ (-c1) * A ^ 2 := by rw [hτ]; field_simp
      have h4 : L ^ (-c1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
      have : (N : ℝ) * L ^ (-c1) * A ^ 2 ≤ N * A ^ 2 := by
        have h0 : 0 ≤ (N : ℝ) * A ^ 2 := by positivity
        calc (N : ℝ) * L ^ (-c1) * A ^ 2 = ((N : ℝ) * A ^ 2) * L ^ (-c1) := by ring
          _ ≤ ((N : ℝ) * A ^ 2) * 1 := mul_le_mul_of_nonneg_left h4 h0
          _ = N * A ^ 2 := by ring
      linarith
    have hb : r * (|lam| * N) ≤ (N : ℝ) ^ (4 / 5 : ℝ) := by
      have hl : |lam| ≤ 1 / (q * τ) := hlam
      have h1 : r * (|lam| * N) ≤ r * (N / (q * τ)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        rw [div_eq_mul_one_div]; rw [mul_comm]; exact mul_le_mul_of_nonneg_left hl hNpos.le
      have h2 : r * (N / (q * τ)) ≤ N / τ := by
        rw [← hrr, show r * (N / (r * r * τ)) = N / τ / r by field_simp]
        exact div_le_self (by positivity) hr1
      have h3 : N / τ = N ^ 2 * L ^ c1 / A ^ 2 := by
        rw [hτ, Real.rpow_neg hLpos.le]; field_simp
      have hA2 : (N : ℝ) ^ (6 / 5 : ℝ) * L ^ c1 ≤ A ^ 2 := by
        have hc : L ^ c1 ≤ L ^ (2 * c3) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        have ea : ((N : ℝ) ^ (3 / 5 : ℝ)) ^ 2 = (N : ℝ) ^ (6 / 5 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
        have eb : (L ^ c3) ^ 2 = L ^ (2 * c3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
        have e : ((N : ℝ) ^ (3 / 5 : ℝ) * L ^ c3) ^ 2 = (N : ℝ) ^ (6 / 5 : ℝ) * L ^ (2 * c3) := by
          rw [mul_pow, ea, eb]
        have hlo2 : ((N : ℝ) ^ (3 / 5 : ℝ) * L ^ c3) ^ 2 ≤ A ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (by positivity) (Real.rpow_nonneg hLpos.le _)) hlo 2
        rw [e] at hlo2
        have : (N : ℝ) ^ (6 / 5 : ℝ) * L ^ c1 ≤ (N : ℝ) ^ (6 / 5 : ℝ) * L ^ (2 * c3) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
        linarith
      have h4 : (N : ℝ) ^ 2 * L ^ c1 / A ^ 2 ≤ (N : ℝ) ^ (4 / 5 : ℝ) := by
        rw [div_le_iff₀ (pow_pos hApos 2)]
        have e2 : (N : ℝ) ^ 2 = (N : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (6 / 5 : ℝ) := by
          rw [pw]; norm_num
        rw [e2]
        have := mul_le_mul_of_nonneg_left hA2 (show 0 ≤ (N : ℝ) ^ (4 / 5 : ℝ) by positivity)
        calc (N : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (6 / 5 : ℝ) * L ^ c1
            = (N : ℝ) ^ (4 / 5 : ℝ) * ((N : ℝ) ^ (6 / 5 : ℝ) * L ^ c1) := by ring
          _ ≤ (N : ℝ) ^ (4 / 5 : ℝ) * A ^ 2 := this
      linarith
    have h12 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (4 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have hrP : r * P ≤ 2 * (N : ℝ) ^ (4 / 5 : ℝ) := by rw [hP, mul_add]; linarith
    rw [hTdef]
    have e3 : (N : ℝ) = (N : ℝ) ^ (1 / 10 : ℝ) * (N : ℝ) ^ (9 / 10 : ℝ) := by
      rw [pw]; norm_num
    have h45 : (N : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) = (N : ℝ) ^ (9 / 10 : ℝ) := by
      rw [pw]; norm_num
    calc r * P * (n1 * n1) ≤ 2 * (N : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) :=
          mul_le_mul hrP hn11 (mul_pos hn1pos hn1pos).le (by positivity)
      _ = 2 * (N : ℝ) ^ (9 / 10 : ℝ) := by rw [mul_assoc, h45]
      _ ≤ (N : ℝ) ^ (1 / 10 : ℝ) * (N : ℝ) ^ (9 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_right hs (by positivity)
      _ = N := e3.symm
  · -- the error
    have hLE : L ^ (20 : ℝ) / n1 ≤ (δ ^ β)⁻¹ * L ^ (-B - 1) := by
      have hlog : L ≤ (N : ℝ) ^ δ / δ := Real.log_le_rpow_div hNpos.le hδpos
      have hpow : L ^ β ≤ ((N : ℝ) ^ δ / δ) ^ β := Real.rpow_le_rpow hLpos.le hlog hβpos.le
      have hdb : δ * β = ε := by rw [hδ]; field_simp
      have e1 : ((N : ℝ) ^ δ / δ) ^ β = n1 / δ ^ β := by
        rw [Real.div_rpow (by positivity) hδpos.le, ← Real.rpow_mul hNpos.le, hdb, hn1]
      have e2 : L ^ (20 : ℝ) = L ^ β * L ^ (-B - 1) := by
        rw [← Real.rpow_add hLpos]; congr 1; rw [hβ]; ring
      rw [e2, div_le_iff₀ hn1pos]
      rw [e1] at hpow
      have hd : 0 < δ ^ β := Real.rpow_pos_of_pos hδpos _
      calc L ^ β * L ^ (-B - 1) ≤ n1 / δ ^ β * L ^ (-B - 1) :=
            mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hLpos.le _)
        _ = (δ ^ β)⁻¹ * L ^ (-B - 1) * n1 := by ring
    have hg : (1 + 2 * π * |lam| * A) * N ≤ 2 * π * A * P := by
      rw [hP]
      have hpi : 1 ≤ 2 * π := by linarith [Real.pi_gt_three]
      have e : 2 * π * A * (N / A + |lam| * N) = 2 * π * N + 2 * π * |lam| * A * N := by
        field_simp
      rw [e]
      have hNN : (N : ℝ) ≤ 2 * π * N := le_mul_of_one_le_left hNpos.le hpi
      calc (1 + 2 * π * |lam| * A) * N = N + 2 * π * |lam| * A * N := by ring
        _ ≤ 2 * π * N + 2 * π * |lam| * A * N := by linarith
    have hN1e : (N : ℝ) ^ (1 + ε) = N * n1 := by rw [hn1, ← pw, Real.rpow_one]
    rw [hN1e, hTdef, ← hr]
    have hL20 : 0 ≤ L ^ (20 : ℝ) := Real.rpow_nonneg hLpos.le _
    calc (q : ℝ) * (1 + 2 * π * |lam| * A) * (L ^ (20 : ℝ) * (N * n1) / (r * P * (n1 * n1)))
        = r * ((1 + 2 * π * |lam| * A) * N) * (L ^ (20 : ℝ) / n1) / P := by
          rw [← hrr]; field_simp
      _ ≤ r * (2 * π * A * P) * (L ^ (20 : ℝ) / n1) / P := by
          apply div_le_div_of_nonneg_right _ hPpos.le
          apply mul_le_mul_of_nonneg_right _ (div_nonneg (Real.rpow_nonneg hLpos.le _) hn1pos.le)
          exact mul_le_mul_of_nonneg_left hg (by linarith)
      _ = 2 * π * r * A * (L ^ (20 : ℝ) / n1) := by field_simp
      _ ≤ 2 * π * r * A * ((δ ^ β)⁻¹ * L ^ (-B - 1)) :=
          mul_le_mul_of_nonneg_left hLE (mul_nonneg (mul_nonneg (by positivity) hr0.le) hApos.le)
      _ = 2 * π * (δ ^ β)⁻¹ * r * A * L ^ (-B - 1) := by ring





private theorem psum_heathBrown {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) (A u : ℝ) (hN : 1 ≤ N)
    (hu0 : 0 ≤ u) (hu : u ≤ N) :
    (  ∑ n ∈ (Finset.Icc 1 ⌊((u : ℝ))⌋₊).filter (fun n : ℕ => ((N) : ℝ) - ((A : ℝ)) < n), (Λ n : ℂ) * (χ) n) = ∑ j ∈ Finset.Icc 1 10,
      ((-1 : ℂ) ^ (j - 1) * (Nat.choose 10 j : ℂ)) * (  ∑ n ∈ (Finset.Icc 1 ⌊((u : ℝ))⌋₊).filter (fun n : ℕ => ((N) : ℝ) - ((A : ℝ)) < n),
    (((ArithmeticFunction.log * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ ((j) - 1) *
      muTrunc (((N) : ℝ) ^ (1 / 10 : ℝ)) ^ (j)) n : ℝ) : ℂ) * (χ) n) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hX : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := Real.one_le_rpow hN' (by norm_num)
  have hX10 : ((N : ℝ) ^ (1 / 10 : ℝ)) ^ (10 : ℕ) = N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn
  have hnN : (n : ℝ) ≤ ((N : ℝ) ^ (1 / 10 : ℝ)) ^ 10 := by
    rw [hX10]
    have h1 : (n : ℝ) ≤ (⌊u⌋₊ : ℝ) := by exact_mod_cast hn.1.2
    linarith [Nat.floor_le hu0]
  rw [heathBrown_identity 10 _ hX n hn.1.1 hnN]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring


private theorem hyp2_mono_c3 {c1 c2 c3 c3' : ℝ} {N : ℕ} {A lam : ℝ} {q : ℕ} (h : c3 ≤ c3')
    (hL : 1 ≤ Real.log N) (hH : Hyp2 c1 c2 c3' N A lam q) : Hyp2 c1 c2 c3 N A lam q := by
  obtain ⟨h1, h2⟩ := hH
  exact ⟨le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL h)
    (by positivity)) h1, h2⟩


private theorem card_chars_le (q : ℕ) [NeZero q] :
    ((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1)).card ≤ (q : ℝ) := by
  have h1 := Finset.card_filter_le (Finset.univ : Finset (DirichletCharacter ℂ q)) (· ≠ 1)
  have h2 : (Finset.univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have h3 := Nat.totient_le q
  exact_mod_cast le_trans h1 (h2 ▸ h3)


private theorem eq31_of_parts (h38 : Eq38) (hD : (  ∃ K N₀ : ℝ, ∀ (N : ℕ) (A : ℝ), N₀ ≤ N → 0 ≤ A → A ≤ (N : ℝ) ^ (2 / 3 : ℝ) →
    ∀ j ∈ Finset.Icc 1 10, ∃ ι : Finset (Fin 20 → ℝ),
      (ι.card : ℝ) ≤ K * Real.log N ^ (20 : ℝ) ∧ (∀ Nv ∈ ι, Cond35 N Nv) ∧
      ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (u : ℝ), (N : ℝ) - A ≤ u → u ≤ N →
        (  ∑ n ∈ (Finset.Icc 1 ⌊((u : ℝ))⌋₊).filter (fun n : ℕ => ((N) : ℝ) - ((A : ℝ)) < n),
    (((ArithmeticFunction.log * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ ((j) - 1) *
      muTrunc (((N) : ℝ) ^ (1 / 10 : ℝ)) ^ (j)) n : ℝ) : ℂ) * (χ) n) = ∑ Nv ∈ ι, (  ∑ n ∈ (Fintype.piFinset fun j : Fin 20 => dyad ((Nv) j)).filter
      (fun n => ((N) : ℝ) - ((A : ℝ)) < ∏ j, (n j : ℝ) ∧ ∏ j, (n j : ℝ) ≤ ((u : ℝ))),
    ∏ j : Fin 20, aj (j.val + 1) (n j) * (χ) (n j)))) (hP : (  ∀ ε : ℝ, 0 < ε → ∃ K N₀ : ℝ, 0 < K ∧ ∀ (N : ℕ) (A T u : ℝ) (q : ℕ)
    (χ : DirichletCharacter ℂ q) (Nv : Fin 20 → ℝ), N₀ ≤ N → 0 ≤ A →
    A ≤ (N : ℝ) ^ (2 / 3 : ℝ) → Cond35 N Nv → 2 ≤ T → T ≤ N → (N : ℝ) - A ≤ u → u ≤ N →
    ‖(  ∑ n ∈ (Fintype.piFinset fun j : Fin 20 => dyad ((Nv) j)).filter
      (fun n => ((N) : ℝ) - ((A : ℝ)) < ∏ j, (n j : ℝ) ∧ ∏ j, (n j : ℝ) ≤ ((u : ℝ))),
    ∏ j : Fin 20, aj (j.val + 1) (n j) * (χ) (n j)) - (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1 + 1 / Real.log N) : ℝ)) : ℂ) + t * Complex.I) *
    (((((u : ℝ)) : ℂ) ^ (((((1 + 1 / Real.log N) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 + 1 / Real.log N) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 + 1 / Real.log N) : ℝ)) : ℂ) + t * Complex.I)))‖ ≤ K * (N : ℝ) ^ (1 + ε) / T)) (hS : (  ∀ ε : ℝ, 0 < ε → ∃ K N₀ : ℝ, 0 < K ∧ ∀ (N : ℕ) (A T u : ℝ) (q : ℕ)
    (χ : DirichletCharacter ℂ q) (Nv : Fin 20 → ℝ), N₀ ≤ N → 0 ≤ A →
    A ≤ (N : ℝ) ^ (2 / 3 : ℝ) → Cond35 N Nv → 2 ≤ T → T ≤ N → (N : ℝ) - A ≤ u → u ≤ N →
    ‖(  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1 + 1 / Real.log N) : ℝ)) : ℂ) + t * Complex.I) *
    (((((u : ℝ)) : ℂ) ^ (((((1 + 1 / Real.log N) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 + 1 / Real.log N) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 + 1 / Real.log N) : ℝ)) : ℂ) + t * Complex.I))) - (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (Nv) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((u : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I)))‖
      ≤ K * (N : ℝ) ^ (1 + ε) / T))
    (hH : (  ∃ K N₀ : ℝ, 0 < K ∧ ∀ (N : ℕ) (A lam T : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q)
    (κ : Type) (ι : Finset κ) (Nf : κ → Fin 20 → ℝ) (c : κ → ℂ) (E : ℝ),
    N₀ ≤ N → 1 ≤ A → A ≤ (N : ℝ) ^ (2 / 3 : ℝ) → 1 ≤ T →
    (∀ u : ℝ, (N : ℝ) - A ≤ u → u ≤ N →
      ‖(  ∑ n ∈ (Finset.Icc 1 ⌊((u : ℝ))⌋₊).filter (fun n : ℕ => ((N) : ℝ) - ((A : ℝ)) < n), (Λ n : ℂ) * (χ) n) - ∑ i ∈ ι, c i * (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod ((Nf i)) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((u : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I)))‖ ≤ E) →
    ‖Schi χ lam N A‖ ≤ K * (N : ℝ) ^ (-(1 / 2) : ℝ) * (∑ i ∈ ι, ‖c i‖ *
        ∫ t in Set.Icc (-T) T, wt38 N A lam t * ‖Fprod (Nf i) χ (1 / 2 + t * Complex.I)‖)
      + (1 + 2 * π * |lam| * A) * E)) (hT : (  ∀ B c1 c2 c3 ε : ℝ, 0 < B → 0 < c1 → 0 < c2 → c1 ≤ c3 → 0 < ε → ε ≤ 1 / 20 →
    ∃ K N₀ : ℝ, ∀ (N : ℕ) (A lam : ℝ) (q : ℕ), N₀ ≤ N → Hyp2 c1 c2 c3 N A lam q →
      2 ≤ Tcut q N A lam ε ∧ Tcut q N A lam ε ≤ N ∧
      (q : ℝ) * (1 + 2 * π * |lam| * A) *
          (Real.log N ^ (20 : ℝ) * (N : ℝ) ^ (1 + ε) / Tcut q N A lam ε)
        ≤ K * (q : ℝ) ^ (1 / 2 : ℝ) * A * Real.log N ^ (-B - 1))) : Eq31 := by
  intro B hB
  obtain ⟨c1m, h38⟩ := h38 B hB 21 (by norm_num) (1 / 20) (by norm_num)
  refine ⟨max c1m 1, fun c1 hc1 => ?_⟩
  obtain ⟨c2m, h38⟩ := h38 c1 (le_trans (le_max_left _ _) hc1)
  have hc1p : 0 < c1 := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hc1)
  refine ⟨max c2m 1, fun c2 hc2 => ?_⟩
  obtain ⟨c3, hc3, K8, N8, e38⟩ := h38 c2 (le_trans (le_max_left _ _) hc2)
  have hc2p : 0 < c2 := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hc2)
  obtain ⟨KD, ND, eD⟩ := hD
  obtain ⟨KP, NP, hKP, eP⟩ := hP (1 / 20) (by norm_num)
  obtain ⟨KS, NS, hKS, eS⟩ := hS (1 / 20) (by norm_num)
  obtain ⟨KH, NH, hKH, eH⟩ := hH
  obtain ⟨KT, NT, eT⟩ := hT B c1 c2 (max c3 c1) (1 / 20) hB hc1p hc2p (le_max_right _ _)
    (by norm_num) le_rfl
  set Cc : ℝ := 1024 * 10 * KD with hCc
  refine ⟨max c3 c1, lt_of_lt_of_le hc3 (le_max_left _ _),
    KH * Cc * max K8 0 + (KP + KS) * Cc * KT,
    max (max (max N8 ND) (max NP NS)) (max (max NH NT) 3), ?_⟩
  intro N A lam q _ hN hyp
  have hN8 : N8 ≤ N := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_left _ _))) hN
  have hND : ND ≤ N := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_max_left _ _))) hN
  have hNP : NP ≤ N := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_left _ _))) hN
  have hNS : NS ≤ N := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_left _ _))) hN
  have hNH : NH ≤ N := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))) hN
  have hNT : NT ≤ N := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))) hN
  have hN3 : (3 : ℝ) ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  set L := Real.log (N : ℝ) with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  have hLpos : 0 < L := by linarith
  have hN1 : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ N by linarith)
  have hyp3 : Hyp2 c1 c2 c3 N A lam q := hyp2_mono_c3 (le_max_left _ _) hL1 hyp
  have hlo := hyp.1
  have hhi := hyp.2.1
  have hA1 : 1 ≤ A := by
    refine le_trans ?_ hlo
    have := Real.one_le_rpow (show (1 : ℝ) ≤ N by linarith) (show (0 : ℝ) ≤ 3 / 5 by norm_num)
    have := Real.one_le_rpow hL1 (le_trans hc3.le (le_max_left c3 c1))
    nlinarith
  have hA0 : 0 ≤ A := by linarith
  obtain ⟨hT2, hTN, hTerr⟩ := eT N A lam q hNT hyp
  have hAN : A ≤ N := by
    refine le_trans hhi ?_
    calc (N : ℝ) ^ (2 / 3 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = N := Real.rpow_one _
  set T := Tcut q N A lam (1 / 20) with hTdef
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hTpos : 0 < T := by linarith
  have hDj := eD N A hND hA0 hhi
  choose! ιf hιcard hιc hιeq using hDj
  set ι : Finset (Σ _ : ℕ, Fin 20 → ℝ) := (Finset.Icc 1 10).sigma ιf with hιdef
  set c : (Σ _ : ℕ, Fin 20 → ℝ) → ℂ :=
    fun p => (-1 : ℂ) ^ (p.1 - 1) * (Nat.choose 10 p.1 : ℂ) with hcdef
  set X : ℝ := (N : ℝ) ^ (1 + 1 / 20 : ℝ) / T with hXdef
  set Ctot : ℝ := ∑ p ∈ ι, ‖c p‖ with hCtot
  have hc_le : ∀ p, ‖c p‖ ≤ 1024 := by
    intro p
    have h := Nat.choose_le_two_pow 10 p.1
    have h' : ((Nat.choose 10 p.1 : ℕ) : ℝ) ≤ 1024 := by exact_mod_cast h
    simpa [hcdef, norm_mul, norm_pow] using h'
  have hLpow : 0 < L ^ (20 : ℝ) := Real.rpow_pos_of_pos hLpos _
  have hKD : 0 ≤ KD := by
    by_contra hneg
    push Not at hneg
    have h1 := hιcard 1 (by simp)
    have h2 := mul_neg_of_neg_of_pos hneg hLpow
    have h3 : (0 : ℝ) ≤ ((ιf 1).card : ℝ) := Nat.cast_nonneg _
    linarith
  have hCbound : Ctot ≤ Cc * L ^ (20 : ℝ) := by
    calc Ctot = ∑ j ∈ Finset.Icc 1 10, ∑ Nv ∈ ιf j, ‖c ⟨j, Nv⟩‖ := by
          rw [hCtot, hιdef, Finset.sum_sigma]
      _ ≤ ∑ j ∈ Finset.Icc 1 10, ((ιf j).card : ℝ) * 1024 := by
          apply Finset.sum_le_sum
          intro j _
          refine le_trans (Finset.sum_le_card_nsmul _ _ 1024 (fun x _ => hc_le _)) ?_
          rw [nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.Icc 1 10, (KD * L ^ (20 : ℝ)) * 1024 :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hιcard j hj) (by norm_num)
      _ = Cc * L ^ (20 : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, hCc]; push_cast; ring
  have hCtot0 : 0 ≤ Ctot := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hrep : ∀ χ : DirichletCharacter ℂ q, ∀ u : ℝ, (N : ℝ) - A ≤ u → u ≤ N →
      ‖(  ∑ n ∈ (Finset.Icc 1 ⌊((u : ℝ))⌋₊).filter (fun n : ℕ => ((N) : ℝ) - ((A : ℝ)) < n), (Λ n : ℂ) * (χ) n) - ∑ p ∈ ι, c p * (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (p.2) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((u : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I)))‖
        ≤ Ctot * ((KP + KS) * X) := by
    intro χ u hu1 hu2
    have hu0 : 0 ≤ u := by linarith
    have e1 : (  ∑ n ∈ (Finset.Icc 1 ⌊((u : ℝ))⌋₊).filter (fun n : ℕ => ((N) : ℝ) - ((A : ℝ)) < n), (Λ n : ℂ) * (χ) n) = ∑ p ∈ ι, c p * (  ∑ n ∈ (Fintype.piFinset fun j : Fin 20 => dyad ((p.2) j)).filter
      (fun n => ((N) : ℝ) - ((A : ℝ)) < ∏ j, (n j : ℝ) ∧ ∏ j, (n j : ℝ) ≤ ((u : ℝ))),
    ∏ j : Fin 20, aj (j.val + 1) (n j) * (χ) (n j)) := by
      rw [psum_heathBrown χ N A u hN1 hu0 hu2, hιdef, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hιeq j hj q χ u hu1 hu2, Finset.mul_sum]
    rw [e1, ← Finset.sum_sub_distrib, hCtot, Finset.sum_mul]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun p hp => ?_)
    rw [← mul_sub, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hp2 : Cond35 N p.2 := by
      rw [hιdef, Finset.mem_sigma] at hp; exact hιc p.1 hp.1 p.2 hp.2
    have a1 := eP N A T u q χ p.2 hNP hA0 hhi hp2 hT2 hTN hu1 hu2
    have a2 := eS N A T u q χ p.2 hNS hA0 hhi hp2 hT2 hTN hu1 hu2
    calc ‖(  ∑ n ∈ (Fintype.piFinset fun j : Fin 20 => dyad ((p.2) j)).filter
      (fun n => ((N) : ℝ) - ((A : ℝ)) < ∏ j, (n j : ℝ) ∧ ∏ j, (n j : ℝ) ≤ ((u : ℝ))),
    ∏ j : Fin 20, aj (j.val + 1) (n j) * (χ) (n j)) - (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (p.2) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((u : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I)))‖
        ≤ ‖(  ∑ n ∈ (Fintype.piFinset fun j : Fin 20 => dyad ((p.2) j)).filter
      (fun n => ((N) : ℝ) - ((A : ℝ)) < ∏ j, (n j : ℝ) ∧ ∏ j, (n j : ℝ) ≤ ((u : ℝ))),
    ∏ j : Fin 20, aj (j.val + 1) (n j) * (χ) (n j)) - (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (p.2) (χ) (((((1 + 1 / Real.log N) : ℝ)) : ℂ) + t * Complex.I) *
    (((((u : ℝ)) : ℂ) ^ (((((1 + 1 / Real.log N) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 + 1 / Real.log N) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 + 1 / Real.log N) : ℝ)) : ℂ) + t * Complex.I)))‖ +
          ‖(  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (p.2) (χ) (((((1 + 1 / Real.log N) : ℝ)) : ℂ) + t * Complex.I) *
    (((((u : ℝ)) : ℂ) ^ (((((1 + 1 / Real.log N) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 + 1 / Real.log N) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 + 1 / Real.log N) : ℝ)) : ℂ) + t * Complex.I))) - (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), Fprod (p.2) (χ) (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) *
    (((((u : ℝ)) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I) - ((((N) : ℝ) - ((A : ℝ)) : ℝ) : ℂ) ^ (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I))
      / (((((1 / 2) : ℝ)) : ℂ) + t * Complex.I)))‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ KP * (N : ℝ) ^ (1 + 1 / 20 : ℝ) / T + KS * (N : ℝ) ^ (1 + 1 / 20 : ℝ) / T :=
          add_le_add a1 a2
      _ = (KP + KS) * X := by rw [hXdef]; ring
  set F := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1) with hF
  set Y : ℝ := ((q : ℝ) * N) ^ (1 / 2 : ℝ) * A * L ^ (-B - 21) with hY
  have hY0 : 0 ≤ Y := mul_nonneg (mul_nonneg (by positivity) hA0) (Real.rpow_nonneg hLpos.le _)
  set g : ℝ := 1 + 2 * π * |lam| * A with hg
  have hg0 : 0 ≤ g := add_nonneg zero_le_one (mul_nonneg (by positivity) hA0)
  have hper : ∀ χ ∈ F, ‖Schi χ lam N A‖ ≤ KH * (N : ℝ) ^ (-(1 / 2) : ℝ) *
      (∑ p ∈ ι, ‖c p‖ * ∫ t in Set.Icc (-T) T,
        wt38 N A lam t * ‖Fprod p.2 χ (1 / 2 + t * Complex.I)‖) + g * (Ctot * ((KP + KS) * X)) := by
    intro χ _
    have h := eH N A lam T q χ (Σ _ : ℕ, Fin 20 → ℝ) ι (fun p => p.2) c
      (Ctot * ((KP + KS) * X)) hNH hA1 hhi hT1 (hrep χ)
    exact h
  have hI : ∀ p ∈ ι, ∑ χ ∈ F, ∫ t in Set.Icc (-T) T,
      wt38 N A lam t * ‖Fprod p.2 χ (1 / 2 + t * Complex.I)‖ ≤ max K8 0 * Y := by
    intro p hp
    have hp2 : Cond35 N p.2 := by
      rw [hιdef, Finset.mem_sigma] at hp; exact hιc p.1 hp.1 p.2 hp.2
    have h := e38 N A lam q p.2 hN8 hyp3 hp2
    refine le_trans h ?_
    have : K8 * ((q : ℝ) * N) ^ (1 / 2 : ℝ) * A * L ^ (-B - 21) = K8 * Y := by
      rw [hY]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hY0
  have hswap : ∑ χ ∈ F, ∑ p ∈ ι, ‖c p‖ * ∫ t in Set.Icc (-T) T,
        wt38 N A lam t * ‖Fprod p.2 χ (1 / 2 + t * Complex.I)‖
      = ∑ p ∈ ι, ‖c p‖ * ∑ χ ∈ F, ∫ t in Set.Icc (-T) T,
        wt38 N A lam t * ‖Fprod p.2 χ (1 / 2 + t * Complex.I)‖ := by
    rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
  have hb2 : ∑ p ∈ ι, ‖c p‖ * ∑ χ ∈ F, ∫ t in Set.Icc (-T) T,
        wt38 N A lam t * ‖Fprod p.2 χ (1 / 2 + t * Complex.I)‖ ≤ Ctot * (max K8 0 * Y) := by
    rw [hCtot, Finset.sum_mul]
    exact Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hI p hp) (norm_nonneg _)
  have hNh : 0 ≤ (N : ℝ) ^ (-(1 / 2) : ℝ) := by positivity
  have hsum : ∑ χ ∈ F, ‖Schi χ lam N A‖ ≤ KH * (N : ℝ) ^ (-(1 / 2) : ℝ) * (Ctot * (max K8 0 * Y))
      + (F.card : ℝ) * (g * (Ctot * ((KP + KS) * X))) := by
    refine le_trans (Finset.sum_le_sum hper) ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hswap, Finset.sum_const, nsmul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hb2 (mul_nonneg hKH.le hNh)) le_rfl
  have eN : (N : ℝ) ^ (-(1 / 2) : ℝ) * ((q : ℝ) * N) ^ (1 / 2 : ℝ) = (q : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity)]
    have : (0 : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    field_simp
  have eLL : L ^ (20 : ℝ) * L ^ (-B - 21) = L ^ (-B - 1) := by
    rw [← Real.rpow_add hLpos]; congr 1; ring
  have t1 : KH * (N : ℝ) ^ (-(1 / 2) : ℝ) * (Ctot * (max K8 0 * Y))
      ≤ KH * Cc * max K8 0 * ((q : ℝ) ^ (1 / 2 : ℝ) * A * L ^ (-B - 1)) := by
    have hk : 0 ≤ KH * (N : ℝ) ^ (-(1 / 2) : ℝ) * (max K8 0 * Y) :=
      mul_nonneg (mul_nonneg hKH.le hNh) (mul_nonneg (le_max_right _ _) hY0)
    calc KH * (N : ℝ) ^ (-(1 / 2) : ℝ) * (Ctot * (max K8 0 * Y))
        = (KH * (N : ℝ) ^ (-(1 / 2) : ℝ) * (max K8 0 * Y)) * Ctot := by ring
      _ ≤ (KH * (N : ℝ) ^ (-(1 / 2) : ℝ) * (max K8 0 * Y)) * (Cc * L ^ (20 : ℝ)) :=
          mul_le_mul_of_nonneg_left hCbound hk
      _ = KH * Cc * max K8 0 * (((N : ℝ) ^ (-(1 / 2) : ℝ) * ((q : ℝ) * N) ^ (1 / 2 : ℝ)) *
            (L ^ (20 : ℝ) * L ^ (-B - 21))) * A := by rw [hY]; ring
      _ = KH * Cc * max K8 0 * ((q : ℝ) ^ (1 / 2 : ℝ) * A * L ^ (-B - 1)) := by
          rw [eN, eLL]; ring
  have hX0 : 0 ≤ X := div_nonneg (by positivity) hTpos.le
  have hW : 0 ≤ (KP + KS) * X := mul_nonneg (by linarith) hX0
  have hCc0 : 0 ≤ Cc := by rw [hCc]; positivity
  have t2 : (F.card : ℝ) * (g * (Ctot * ((KP + KS) * X)))
      ≤ (KP + KS) * Cc * KT * ((q : ℝ) ^ (1 / 2 : ℝ) * A * L ^ (-B - 1)) := by
    calc (F.card : ℝ) * (g * (Ctot * ((KP + KS) * X)))
        ≤ (q : ℝ) * (g * (Cc * L ^ (20 : ℝ) * ((KP + KS) * X))) :=
          mul_le_mul (card_chars_le q)
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCbound hW) hg0)
            (mul_nonneg hg0 (mul_nonneg hCtot0 hW)) (by positivity)
      _ = (KP + KS) * Cc * ((q : ℝ) * (1 + 2 * π * |lam| * A) *
            (L ^ (20 : ℝ) * (N : ℝ) ^ (1 + 1 / 20 : ℝ) / T)) := by rw [hXdef, hg]; ring
      _ ≤ (KP + KS) * Cc * (KT * (q : ℝ) ^ (1 / 2 : ℝ) * A * L ^ (-B - 1)) :=
          mul_le_mul_of_nonneg_left hTerr (mul_nonneg (by linarith) hCc0)
      _ = (KP + KS) * Cc * KT * ((q : ℝ) ^ (1 / 2 : ℝ) * A * L ^ (-B - 1)) := by ring
  calc ∑ χ ∈ F, ‖Schi χ lam N A‖
      ≤ KH * Cc * max K8 0 * ((q : ℝ) ^ (1 / 2 : ℝ) * A * L ^ (-B - 1)) +
        (KP + KS) * Cc * KT * ((q : ℝ) ^ (1 / 2 : ℝ) * A * L ^ (-B - 1)) :=
        le_trans hsum (add_le_add t1 t2)
    _ = (KH * Cc * max K8 0 + (KP + KS) * Cc * KT) * (q : ℝ) ^ (1 / 2 : ℝ) * A *
        L ^ (-B - 1) := by ring


end


end Zhan1122_port_eq31

/-- LEAF: pages 263 to 265, displays (3.2) to (3.7) and Lemma 1: Heath-Brown's identity with
`k = 10`, Perron's formula (3.3), dyadic splitting (3.4) and (3.5), the line shift to
`Re s = 1/2`, partial summation against `e(λu)` and Lemma 1 for the inner `u` integral reduce
(3.1) to (3.8). Class HARD. -/
theorem eq31_of_eq38_leaf (h38 : Eq38) : Eq31 :=
  eq31_of_parts h38 dyadicSplit_split_dy perronTrunc_split_pt lineShift_proof_ls
    (partialSum_lemma1_ps zhan_lemma1_leaf) tChoice_proved

/-- Display (3.11), page 265: `Σ_{χ≠χ₀} ∫_{T₁}^{T₁+H} |F(1/2+it, χ)| dt ≪ (qN)^{1/2} L^{-B-c₀}`
for `|T₁| ≤ 2T₀`, `H = N A⁻¹`. -/
def Eq311 : Prop :=
  ∀ B : ℝ, 0 < B → ∀ c0 : ℝ, 0 < c0 → ∃ c1m : ℝ, ∀ c1 ≥ c1m, ∃ c2m : ℝ,
    ∀ c2 ≥ c2m, ∃ c3 : ℝ, 0 < c3 ∧ ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (T1 : ℝ), N₀ ≤ N →
      Hyp2 c1 c2 c3 N A lam q → Cond35 N Nv → |T1| ≤ 2 * T0cut N A lam →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in Set.Ioc T1 (T1 + N / A), ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖
        ≤ K * ((q : ℝ) * N) ^ (1 / 2 : ℝ) * Real.log N ^ (-B - c0)

/-- Display (3.12), page 265: `Σ_{χ≠χ₀} ∫_{T₂}^{2T₂} |F(1/2+it, χ)| dt ≪ (q N⁻¹)^{1/2} A T₂
L^{-B-c₀}` for `T₀ ≤ |T₂| ≤ 2T`; the range between `T₂` and `2T₂` is taken unoriented and the
right side uses `|T₂|`. -/
def Eq312 : Prop :=
  ∀ B : ℝ, 0 < B → ∀ c0 : ℝ, 0 < c0 → ∀ ε : ℝ, 0 < ε → ∃ c1m : ℝ, ∀ c1 ≥ c1m, ∃ c2m : ℝ,
    ∀ c2 ≥ c2m, ∃ c3 : ℝ, 0 < c3 ∧ ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (T2 : ℝ), N₀ ≤ N →
      Hyp2 c1 c2 c3 N A lam q → Cond35 N Nv → T0cut N A lam ≤ |T2| →
      |T2| ≤ 2 * Tcut q N A lam ε →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in Set.uIoc T2 (2 * T2), ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖
        ≤ K * ((q : ℝ) / N) ^ (1 / 2 : ℝ) * A * |T2| * Real.log N ^ (-B - c0)

section Zhan1122_eq38_of_eq311_eq312_helpers
open MeasureTheory
/-- The weight of (3.8) is nonnegative. -/
private theorem wt38_nonneg' (N : ℕ) (A lam t : ℝ) (hA : 0 ≤ A) : 0 ≤ wt38 N A lam t := by
  unfold wt38
  simp only
  have hm : 0 ≤ sInf ((fun u => |t + 2 * π * lam * u|) '' Set.Icc ((N : ℝ) - A) N) :=
    Real.sInf_nonneg (by rintro _ ⟨u, _, rfl⟩; exact abs_nonneg _)
  split_ifs
  · exact hA
  · exact le_min hA (div_nonneg (Nat.cast_nonneg _) hm)

/-- The weight of (3.8) is at most `A`. -/
private theorem wt38_le_A (N : ℕ) (A lam t : ℝ) : wt38 N A lam t ≤ A := by
  unfold wt38
  simp only
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- If `|t + 2πλu| ≥ μ > 0` on `[N - A, N]` then the weight of (3.8) is at most `N/μ`. -/
private theorem wt38_le_of (N : ℕ) (A lam t mu38 : ℝ) (hA : 0 ≤ A) (hμ : 0 < mu38)
    (h : ∀ u ∈ Set.Icc ((N : ℝ) - A) N, mu38 ≤ |t + 2 * π * lam * u|) :
    wt38 N A lam t ≤ N / mu38 := by
  unfold wt38
  simp only
  have hne : (Set.Icc ((N : ℝ) - A) N).Nonempty := ⟨N, by constructor <;> linarith⟩
  have hm : mu38 ≤ sInf ((fun u => |t + 2 * π * lam * u|) '' Set.Icc ((N : ℝ) - A) N) :=
    le_csInf (hne.image _) (by rintro _ ⟨u, hu, rfl⟩; exact h u hu)
  rw [if_neg (by linarith)]
  exact (min_le_right _ _).trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hμ hm)

/-- `F(1/2 + it, χ)` of display (3.6) is continuous in `t`. -/
private theorem Fprod_continuous {q : ℕ} (Nv : Fin 20 → ℝ) (χ : DirichletCharacter ℂ q) :
    Continuous (fun t : ℝ => Fprod Nv χ (1 / 2 + t * Complex.I)) := by
  unfold Fprod fj
  apply continuous_finsetProd
  intro j _
  apply continuous_finsetSum
  intro n hn
  have hn1 : 1 ≤ n := by
    simp only [dyad, Finset.mem_filter, Finset.mem_Icc] at hn
    exact hn.1.1
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hn0))

/-- A finite covering bound: if `w ≤ Σ cᵢ 1_{Iᵢ}` on `[a, b]`, then
`∫_a^b w f ≤ Σ cᵢ ∫_{Iᵢ} f` for nonnegative `w`, `f` with `f` integrable on each `Iᵢ`. -/
private theorem integral_le_pieces {ι : Type*} (s : Finset ι) (I : ι → Set ℝ) (c : ι → ℝ)
    (w f : ℝ → ℝ) (a b : ℝ) (hI : ∀ i, MeasurableSet (I i))
    (hfI : ∀ i ∈ s, IntegrableOn f (I i)) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hw : ∀ t, 0 ≤ w t) (hf : ∀ t, 0 ≤ f t)
    (hcov : ∀ t ∈ Set.Icc a b, w t ≤ ∑ i ∈ s, (I i).indicator (fun _ => c i) t) :
    ∫ t in Set.Icc a b, w t * f t ≤ ∑ i ∈ s, c i * ∫ t in I i, f t := by
  set G : ℝ → ℝ := fun t => ∑ i ∈ s, (I i).indicator (fun t => c i * f t) t with hG
  have hGi : Integrable G := by
    apply integrable_finsetSum
    intro i hi
    exact (integrable_indicator_iff (hI i)).2 ((hfI i hi).const_mul (c i))
  have hG0 : ∀ t, 0 ≤ G t := by
    intro t
    apply Finset.sum_nonneg
    intro i hi
    exact Set.indicator_nonneg (fun t _ => mul_nonneg (hc i hi) (hf t)) t
  have h1 : ∫ t in Set.Icc a b, w t * f t ≤ ∫ t in Set.Icc a b, G t := by
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall (fun t => mul_nonneg (hw t) (hf t))
    · exact hGi.integrableOn
    · refine ae_restrict_of_forall_mem measurableSet_Icc (fun t ht => ?_)
      have := mul_le_mul_of_nonneg_right (hcov t ht) (hf t)
      refine this.trans (le_of_eq ?_)
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hti : t ∈ I i
      · simp [Set.indicator_of_mem hti]
      · simp [Set.indicator_of_notMem hti]
  have h2 : ∫ t in Set.Icc a b, G t ≤ ∫ t, G t :=
    setIntegral_le_integral hGi (Filter.Eventually.of_forall hG0)
  have h3 : ∫ t, G t = ∑ i ∈ s, c i * ∫ t in I i, f t := by
    rw [hG, integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [integral_indicator (hI i), integral_const_mul]
    · intro i hi
      exact (integrable_indicator_iff (hI i)).2 ((hfI i hi).const_mul (c i))
  linarith

/-- The harmonic sum with the `m = 0` term read as `1`: `Σ_{m ≤ R} 1/max(1, m) ≤ 2 + log R`. -/
private theorem sum_inv_max_le (R : ℕ) :
    ∑ m ∈ Finset.range (R + 1), 1 / max 1 (m : ℝ) ≤ 2 + Real.log R := by
  rw [Finset.sum_range_succ']
  have hh := harmonic_le_one_add_log R
  have hcast : ((harmonic R : ℚ) : ℝ) = ∑ i ∈ Finset.range R, 1 / ((i : ℝ) + 1) := by
    simp [harmonic, Rat.cast_sum]
  have heq : ∑ i ∈ Finset.range R, 1 / max 1 (((i + 1 : ℕ) : ℝ)) =
      ∑ i ∈ Finset.range R, 1 / ((i : ℝ) + 1) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [max_eq_right (by push_cast; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])]
    push_cast; ring
  rw [heq, ← hcast]
  simp only [Nat.cast_zero, max_eq_left (zero_le_one' ℝ), div_one]
  linarith

/-- Dyadic location: every `x > 1` has `2^j < x ≤ 2^{j+1}` for some `j`. -/
private theorem exists_two_pow_between (x : ℝ) (hx : 1 < x) :
    ∃ j : ℕ, (2 : ℝ) ^ j < x ∧ x ≤ 2 ^ (j + 1) := by
  classical
  have hex : ∃ n : ℕ, x ≤ (2 : ℝ) ^ n := (pow_unbounded_of_one_lt x (by norm_num : (1:ℝ) < 2)).imp fun _ h => h.le
  obtain ⟨n, hn⟩ : ∃ n, n = Nat.find hex := ⟨_, rfl⟩
  have hspec : x ≤ (2 : ℝ) ^ n := hn ▸ Nat.find_spec hex
  have hn0 : n ≠ 0 := by
    intro h
    rw [h, pow_zero] at hspec
    linarith
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  refine ⟨j, ?_, hspec⟩
  by_contra hcon
  push_neg at hcon
  have := Nat.find_min hex (show j < Nat.find hex by omega)
  exact this hcon

set_option maxHeartbeats 2000000 in
/-- Page 265, displays (3.9) and (3.10): (3.11) and (3.12) give (3.8). The range `|t| ≤ T₀` is
cut into the intervals `(s₀ + mH, s₀ + (m+1)H]` and `(s₀ - (m+1)H, s₀ - mH]`, `s₀ = -2πλN`,
`H = N/A`, with weight `2A/m`; the range `T₀ < |t| ≤ T` into `±(T₀2^j, T₀2^{j+1}]` with weight
`2N/(T₀2^j)`. Both inputs are used with `c₀ + 1`. -/
private theorem eq38_of_eq311_eq312_proof (h311 : Eq311) (h312 : Eq312) : Eq38 := by
  intro B hB c0 hc0 ε hε
  obtain ⟨c1a, hc1a⟩ := h311 B hB (c0 + 1) (by linarith)
  obtain ⟨c1b, hc1b⟩ := h312 B hB (c0 + 1) (by linarith) ε hε
  refine ⟨max (max c1a c1b) 0, fun c1 hc1 => ?_⟩
  have hc1a' : c1a ≤ c1 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc1
  have hc1b' : c1b ≤ c1 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc1
  have hc10 : 0 ≤ c1 := le_trans (le_max_right _ _) hc1
  obtain ⟨c2a, hc2a⟩ := hc1a c1 hc1a'
  obtain ⟨c2b, hc2b⟩ := hc1b c1 hc1b'
  refine ⟨max (max c2a c2b) (c1 + 1), fun c2 hc2 => ?_⟩
  have hc2a' : c2a ≤ c2 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc2
  have hc2b' : c2b ≤ c2 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc2
  have hc21 : c1 + 1 ≤ c2 := le_trans (le_max_right _ _) hc2
  obtain ⟨c3a, hc3a, K1, N1, H1⟩ := hc2a c2 hc2a'
  obtain ⟨c3b, hc3b, K2, N2, H2⟩ := hc2b c2 hc2b'
  refine ⟨max c3a c3b, lt_max_of_lt_left hc3a,
    12 * max K1 0 + 4 * (3 + 4 * ε) * max K2 0, max (max N1 N2) (Real.exp 20), ?_⟩
  intro N A lam q _ Nv hN hyp hc
  have hNa : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNb : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNe : Real.exp 20 ≤ N := le_trans (le_max_right _ _) hN
  have Npos : (0 : ℝ) < N := lt_of_lt_of_le (Real.exp_pos _) hNe
  have hexp : (21 : ℝ) ≤ Real.exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hNbig : (21 : ℝ) ≤ N := by linarith
  have hL20 : 20 ≤ Real.log N := (Real.le_log_iff_exp_le Npos).2 hNe
  set L := Real.log N with hLdef
  have Lpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  obtain ⟨hA1, hA2, hq1, hq2, hq3, hlam⟩ := hyp
  have hc3mono : ∀ c3' ≤ max c3a c3b, (N : ℝ) ^ (3 / 5 : ℝ) * L ^ c3' ≤ A := fun c3' h =>
    le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 h)
      (Real.rpow_nonneg Npos.le _)) hA1
  have hypa : Hyp2 c1 c2 c3a N A lam q :=
    ⟨hc3mono _ (le_max_left _ _), hA2, hq1, hq2, hq3, hlam⟩
  have hypb : Hyp2 c1 c2 c3b N A lam q :=
    ⟨hc3mono _ (le_max_right _ _), hA2, hq1, hq2, hq3, hlam⟩
  have hA1' : 1 ≤ A := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    have h2 : (1 : ℝ) ≤ L ^ (max c3a c3b) := Real.one_le_rpow hL1 (le_max_of_le_left hc3a.le)
    nlinarith
  have Apos : 0 < A := by linarith
  have hAN : A ≤ N := by
    have := Real.rpow_le_rpow_of_exponent_le hN1 (show (2 / 3 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at this
    linarith
  have hq1r : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  set H := (N : ℝ) / A with hHdef
  have Hpos : 0 < H := div_pos Npos Apos
  have hHN : H ≤ N := div_le_self Npos.le hA1'
  have hpi4 : π ≤ 4 := Real.pi_le_four
  have hpi3 : 3 < π := Real.pi_gt_three
  -- `4π|λ|A ≤ H`, from `|λ| ≤ 1/(qτ)`, `q ≥ L^{c₂}`, `c₂ ≥ c₁ + 1` and `L ≥ 4π`
  have hlamb : 4 * π * |lam| * A ≤ H := by
    have hτpos : 0 < A ^ 2 / N * L := by positivity
    have hLc : L ≤ L ^ c2 * L ^ (-c1) := by
      rw [← Real.rpow_add Lpos]
      calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
        _ ≤ L ^ (c2 + -c1) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hX : A ^ 2 / N * L ≤ q * (A ^ 2 / N * L ^ (-c1)) := by
      calc A ^ 2 / N * L ≤ A ^ 2 / N * (L ^ c2 * L ^ (-c1)) :=
            mul_le_mul_of_nonneg_left hLc (by positivity)
        _ = L ^ c2 * (A ^ 2 / N * L ^ (-c1)) := by ring
        _ ≤ q * (A ^ 2 / N * L ^ (-c1)) :=
            mul_le_mul_of_nonneg_right hq2 (by positivity)
    have hl : |lam| ≤ 1 / (A ^ 2 / N * L) := hlam.trans (one_div_le_one_div_of_le hτpos hX)
    have e : 4 * π * (1 / (A ^ 2 / N * L)) * A = (4 * π / L) * H := by
      rw [hHdef]; field_simp
    have h4 : 4 * π / L ≤ 1 := by rw [div_le_one Lpos]; linarith
    calc 4 * π * |lam| * A ≤ 4 * π * (1 / (A ^ 2 / N * L)) * A := by gcongr
      _ = (4 * π / L) * H := e
      _ ≤ 1 * H := mul_le_mul_of_nonneg_right h4 Hpos.le
      _ = H := one_mul H
  set s0 : ℝ := -2 * π * lam * N with hs0def
  set T0 := T0cut N A lam with hT0def
  set T := Tcut q N A lam ε with hTdef
  have hT0 : T0 = 4 * π * (|lam| * N + H) := rfl
  have hlN : 0 ≤ |lam| * N := by positivity
  have hs0 : |s0| = 2 * π * |lam| * N := by
    rw [hs0def, show -2 * π * lam * (N : ℝ) = -(2 * π * N * lam) by ring, abs_neg, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * π * N)]
    ring
  have hpH : 0 ≤ π * H := by positivity
  have hs0T : |s0| ≤ T0 / 2 := by rw [hs0]; linarith [hT0, hpH]
  have hHT0 : 4 * H ≤ T0 := by
    nlinarith [hT0, mul_pos (show (0 : ℝ) < π - 1 by linarith) Hpos,
      mul_nonneg Real.pi_pos.le hlN]
  have T0pos : 0 < T0 := by linarith
  have hs0b := abs_le.1 hs0T
  -- pointwise bounds for the weight
  have hw0 : ∀ t, 0 ≤ wt38 N A lam t := fun t => wt38_nonneg' N A lam t Apos.le
  have hwA : ∀ t, wt38 N A lam t ≤ A := fun t => wt38_le_A N A lam t
  have hwfar : ∀ t, H ≤ |t - s0| → wt38 N A lam t ≤ 2 * N / |t - s0| := by
    intro t ht
    have hpos : 0 < |t - s0| / 2 := by linarith
    have hb0 := wt38_le_of N A lam t (|t - s0| / 2) Apos.le hpos (by
      intro u hu
      have hu1 : |u - N| ≤ A := by rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
      have hb : |2 * π * lam * (u - N)| ≤ H / 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
        have := mul_le_mul_of_nonneg_left hu1 (by positivity : (0 : ℝ) ≤ 2 * π * |lam|)
        linarith
      have he : t + 2 * π * lam * u = (t - s0) - (-(2 * π * lam * (u - N))) := by
        rw [hs0def]; ring
      rw [he]
      have := abs_sub_abs_le_abs_sub (t - s0) (-(2 * π * lam * (u - N)))
      rw [abs_neg] at this
      linarith)
    calc wt38 N A lam t ≤ N / (|t - s0| / 2) := hb0
      _ = 2 * N / |t - s0| := by rw [div_div_eq_mul_div]; ring
  have hwbig : ∀ t, T0 ≤ |t| → wt38 N A lam t ≤ 2 * N / |t| := by
    intro t ht
    have hpos : 0 < |t| / 2 := by linarith
    have hb0 := wt38_le_of N A lam t (|t| / 2) Apos.le hpos (by
      intro u hu
      have hu0 : 0 ≤ u := by linarith [hu.1]
      have hu1 : |u| ≤ N := by rw [abs_of_nonneg hu0]; exact hu.2
      have hb : |2 * π * lam * u| ≤ T0 / 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
        have := mul_le_mul_of_nonneg_left hu1 (by positivity : (0 : ℝ) ≤ 2 * π * |lam|)
        linarith [hT0, hpH]
      have := abs_sub_abs_le_abs_sub t (-(2 * π * lam * u))
      rw [abs_neg, sub_neg_eq_add] at this
      linarith)
    calc wt38 N A lam t ≤ N / (|t| / 2) := hb0
      _ = 2 * N / |t| := by rw [div_div_eq_mul_div]; ring
  have hwm : ∀ (m : ℕ) (t : ℝ), (m : ℝ) * H ≤ |t - s0| →
      wt38 N A lam t ≤ 2 * A / max 1 (m : ℝ) := by
    intro m t ht
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      rw [Nat.cast_zero, max_eq_left zero_le_one, div_one]
      linarith [hwA t]
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      rw [max_eq_right hm1]
      have hH : H ≤ |t - s0| := le_trans (by nlinarith) ht
      have hpos : 0 < (m : ℝ) * H := by positivity
      calc wt38 N A lam t ≤ 2 * N / |t - s0| := hwfar t hH
        _ ≤ 2 * N / ((m : ℝ) * H) := div_le_div_of_nonneg_left (by positivity) hpos ht
        _ = 2 * A / m := by rw [hHdef]; field_simp
  -- the pieces
  set R := ⌈2 * T0 / H⌉₊ + 1 with hRdef
  set M := ⌊2 * (1 + 2 * ε) * L⌋₊ + 1 with hMdef
  let T1p : ℕ → ℝ := fun m => s0 + m * H
  let T1n : ℕ → ℝ := fun m => s0 - (m + 1) * H
  let T2p : ℕ → ℝ := fun j => T0 * 2 ^ j
  have hT2pos : ∀ j, 0 < T2p j := fun j => mul_pos T0pos (by positivity)
  let I : (ℕ ⊕ ℕ) ⊕ (ℕ ⊕ ℕ) → Set ℝ :=
    Sum.elim (Sum.elim (fun m => Set.Ioc (T1p m) (T1p m + H))
        (fun m => Set.Ioc (T1n m) (T1n m + H)))
      (Sum.elim (fun j => Set.uIoc (T2p j) (2 * T2p j))
        (fun j => Set.uIoc (-T2p j) (2 * -T2p j)))
  let c : (ℕ ⊕ ℕ) ⊕ (ℕ ⊕ ℕ) → ℝ :=
    Sum.elim (Sum.elim (fun m => if |T1p m| ≤ 2 * T0 then 2 * A / max 1 (m : ℝ) else 0)
        (fun m => if |T1n m| ≤ 2 * T0 then 2 * A / max 1 (m : ℝ) else 0))
      (Sum.elim (fun j => if T2p j ≤ T then 2 * N / T2p j else 0)
        (fun j => if T2p j ≤ T then 2 * N / T2p j else 0))
  let s : Finset ((ℕ ⊕ ℕ) ⊕ (ℕ ⊕ ℕ)) :=
    ((range R).disjSum (range R)).disjSum ((range M).disjSum (range M))
  have hmaxpos : ∀ m : ℕ, (0 : ℝ) < max 1 (m : ℝ) := fun m => lt_of_lt_of_le one_pos (le_max_left _ _)
  have hc0 : ∀ i, 0 ≤ c i := by
    intro i
    rcases i with (m | m) | (j | j)
    · show 0 ≤ (if |T1p m| ≤ 2 * T0 then 2 * A / max 1 (m : ℝ) else 0)
      split_ifs
      · exact div_nonneg (by linarith) (hmaxpos m).le
      · exact le_rfl
    · show 0 ≤ (if |T1n m| ≤ 2 * T0 then 2 * A / max 1 (m : ℝ) else 0)
      split_ifs
      · exact div_nonneg (by linarith) (hmaxpos m).le
      · exact le_rfl
    · show 0 ≤ (if T2p j ≤ T then 2 * N / T2p j else 0)
      split_ifs
      · exact div_nonneg (by positivity) (hT2pos j).le
      · exact le_rfl
    · show 0 ≤ (if T2p j ≤ T then 2 * N / T2p j else 0)
      split_ifs
      · exact div_nonneg (by positivity) (hT2pos j).le
      · exact le_rfl
  -- the dyadic range has `≪ L` pieces
  have hNq : (q : ℝ) ≤ N := by
    have hLc1 : L ^ (-c1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
    have h2 : A ^ 2 / N ≤ N := by rw [div_le_iff₀ Npos]; nlinarith
    calc (q : ℝ) ≤ A ^ 2 / N * L ^ (-c1) := hq3
      _ ≤ A ^ 2 / N * 1 := mul_le_mul_of_nonneg_left hLc1 (by positivity)
      _ ≤ N := by rw [mul_one]; exact h2
  have hTle : T ≤ N * N ^ (2 * ε) * T0 := by
    have hq12 : (q : ℝ) ^ (1 / 2 : ℝ) ≤ N := by
      calc (q : ℝ) ^ (1 / 2 : ℝ) ≤ (q : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hq1r (by norm_num)
        _ = q := Real.rpow_one _
        _ ≤ N := hNq
    have hin : H + |lam| * N ≤ T0 := by
      nlinarith [hT0, mul_nonneg (show (0 : ℝ) ≤ 4 * π - 1 by linarith) (add_nonneg hlN Hpos.le)]
    show (q : ℝ) ^ (1 / 2 : ℝ) * (N / A + |lam| * N) * (N : ℝ) ^ (2 * ε) ≤ _
    calc (q : ℝ) ^ (1 / 2 : ℝ) * (N / A + |lam| * N) * (N : ℝ) ^ (2 * ε)
        ≤ N * T0 * (N : ℝ) ^ (2 * ε) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hq12 hin (by positivity) Npos.le)
            (Real.rpow_nonneg Npos.le _)
      _ = N * N ^ (2 * ε) * T0 := by ring
  have hjM : ∀ j : ℕ, (2 : ℝ) ^ j ≤ N * N ^ (2 * ε) → j ∈ range M := by
    intro j hj
    have hlog : (j : ℝ) * Real.log 2 ≤ L + 2 * ε * L := by
      have := Real.log_le_log (by positivity) hj
      rw [Real.log_pow, Real.log_mul Npos.ne' (Real.rpow_pos_of_pos Npos _).ne',
        Real.log_rpow Npos] at this
      linarith
    have hl2 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hjx : (j : ℝ) ≤ 2 * (1 + 2 * ε) * L := by
      nlinarith [mul_nonneg hj0 (le_of_lt (sub_pos.2 hl2))]
    rw [Finset.mem_range, hMdef]
    have := Nat.le_floor hjx
    omega
  have hTT0 : ∀ t, t ≤ T → t / T0 ≤ N * N ^ (2 * ε) := by
    intro t ht
    rw [div_le_iff₀ T0pos]
    linarith
  -- every `t` in `[-T, T]` lies in a piece whose weight dominates `wt38`
  have hcov : ∀ t ∈ Set.Icc (-T) T,
      wt38 N A lam t ≤ ∑ i ∈ s, (I i).indicator (fun _ => c i) t := by
    intro t ht
    have hpick : ∀ i ∈ s, t ∈ I i → wt38 N A lam t ≤ c i →
        wt38 N A lam t ≤ ∑ i ∈ s, (I i).indicator (fun _ => c i) t := by
      intro i hi hti hwc
      refine hwc.trans (le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun i => (I i).indicator (fun _ => c i) t)
        (fun k _ => Set.indicator_nonneg (fun _ _ => hc0 k) t) hi))
      show c i = (I i).indicator (fun _ => c i) t
      rw [Set.indicator_of_mem hti]
    have hRb : ∀ m : ℕ, (m : ℝ) ≤ 2 * T0 / H → m ∈ range R := by
      intro m hm
      rw [Finset.mem_range, hRdef]
      have h1 : (m : ℝ) ≤ ⌈2 * T0 / H⌉₊ := hm.trans (Nat.le_ceil _)
      have h2 : m ≤ ⌈2 * T0 / H⌉₊ := by exact_mod_cast h1
      omega
    by_cases hsmall : |t| ≤ T0
    · have ht1 := abs_le.1 hsmall
      by_cases hts : s0 < t
      · set x := (t - s0) / H with hx
        have hxpos : 0 < x := div_pos (by linarith) Hpos
        have hxH : x * H = t - s0 := by rw [hx]; field_simp
        have hcx : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.2 hxpos).ne'
        set m := ⌈x⌉₊ - 1 with hm
        have hmc' : m + 1 = ⌈x⌉₊ := by omega
        have hmc : (m : ℝ) + 1 = ⌈x⌉₊ := by exact_mod_cast hmc'
        have hlt : (m : ℝ) < x := by have := Nat.ceil_lt_add_one hxpos.le; linarith
        have hle : x ≤ (m : ℝ) + 1 := by rw [hmc]; exact Nat.le_ceil x
        have hA' : (m : ℝ) * H < t - s0 := by rw [← hxH]; exact mul_lt_mul_of_pos_right hlt Hpos
        have hB' : t - s0 ≤ ((m : ℝ) + 1) * H := by
          rw [← hxH]; exact mul_le_mul_of_nonneg_right hle Hpos.le
        have he : ((m : ℝ) + 1) * H = m * H + H := by ring
        have hmR : m ∈ range R := by
          apply hRb
          have hx2 : x ≤ 2 * T0 / H := by
            rw [hx]; apply div_le_div_of_nonneg_right _ Hpos.le; linarith
          linarith
        apply hpick (Sum.inl (Sum.inl m)) (by simp [s, hmR])
        · show t ∈ Set.Ioc (T1p m) (T1p m + H)
          constructor
          · show s0 + m * H < t
            linarith
          · show t ≤ s0 + m * H + H
            linarith
        · show wt38 N A lam t ≤ (if |T1p m| ≤ 2 * T0 then 2 * A / max 1 (m : ℝ) else 0)
          rw [if_pos]
          · apply hwm m t
            rw [abs_of_pos (by linarith)]
            linarith
          · show |s0 + m * H| ≤ 2 * T0
            rw [abs_le]; constructor <;> linarith
      · push_neg at hts
        set x := (s0 - t) / H with hx
        have hx0 : 0 ≤ x := div_nonneg (by linarith) Hpos.le
        have hxH : x * H = s0 - t := by rw [hx]; field_simp
        set m := ⌊x⌋₊ with hm
        have hle : (m : ℝ) ≤ x := Nat.floor_le hx0
        have hlt : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
        have hA' : (m : ℝ) * H ≤ s0 - t := by
          rw [← hxH]; exact mul_le_mul_of_nonneg_right hle Hpos.le
        have hB' : s0 - t < ((m : ℝ) + 1) * H := by
          rw [← hxH]; exact mul_lt_mul_of_pos_right hlt Hpos
        have he : ((m : ℝ) + 1) * H = m * H + H := by ring
        have hmR : m ∈ range R := by
          apply hRb
          have hx2 : x ≤ 2 * T0 / H := by
            rw [hx]; apply div_le_div_of_nonneg_right _ Hpos.le; linarith
          linarith
        apply hpick (Sum.inl (Sum.inr m)) (by simp [s, hmR])
        · show t ∈ Set.Ioc (T1n m) (T1n m + H)
          constructor
          · show s0 - (m + 1) * H < t
            linarith
          · show t ≤ s0 - (m + 1) * H + H
            linarith
        · show wt38 N A lam t ≤ (if |T1n m| ≤ 2 * T0 then 2 * A / max 1 (m : ℝ) else 0)
          rw [if_pos]
          · apply hwm m t
            rw [abs_of_nonpos (by linarith)]
            linarith
          · show |s0 - (m + 1) * H| ≤ 2 * T0
            rw [abs_le]; constructor <;> linarith
    · push_neg at hsmall
      by_cases htpos : 0 < t
      · have habs : |t| = t := abs_of_pos htpos
        rw [habs] at hsmall
        obtain ⟨j, hj1, hj2⟩ :=
          exists_two_pow_between (t / T0) (by rw [one_lt_div T0pos]; exact hsmall)
        have hT2a : T0 * 2 ^ j < t := by rwa [lt_div_iff₀ T0pos, mul_comm] at hj1
        have hT2b : t ≤ 2 * (T0 * 2 ^ j) := by
          rw [div_le_iff₀ T0pos] at hj2
          have e : (2 : ℝ) ^ (j + 1) * T0 = 2 * (T0 * 2 ^ j) := by ring
          rw [e] at hj2
          exact hj2
        have hjm : j ∈ range M := hjM j (le_trans hj1.le (hTT0 t ht.2))
        apply hpick (Sum.inr (Sum.inl j)) (by simp [s, hjm])
        · show t ∈ Set.uIoc (T2p j) (2 * T2p j)
          rw [Set.mem_uIoc]
          exact Or.inl ⟨hT2a, hT2b⟩
        · show wt38 N A lam t ≤ (if T2p j ≤ T then 2 * N / T2p j else 0)
          rw [if_pos (show T0 * 2 ^ j ≤ T by linarith [ht.2])]
          calc wt38 N A lam t ≤ 2 * N / |t| := hwbig t (by rw [habs]; linarith)
            _ ≤ 2 * N / T2p j := by
              rw [habs]
              exact div_le_div_of_nonneg_left (by positivity) (hT2pos j) hT2a.le
      · push_neg at htpos
        have habs : |t| = -t := abs_of_nonpos htpos
        rw [habs] at hsmall
        obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near
          (show 1 ≤ -t / T0 by rw [one_le_div T0pos]; linarith) (by norm_num : (1 : ℝ) < 2)
        have hT2a : T0 * 2 ^ j ≤ -t := by rwa [le_div_iff₀ T0pos, mul_comm] at hj1
        have hT2b : -t < 2 * (T0 * 2 ^ j) := by
          rw [div_lt_iff₀ T0pos] at hj2
          have e : (2 : ℝ) ^ (j + 1) * T0 = 2 * (T0 * 2 ^ j) := by ring
          rw [e] at hj2
          exact hj2
        have hjm : j ∈ range M := hjM j (le_trans hj1 (hTT0 (-t) (by linarith [ht.1])))
        apply hpick (Sum.inr (Sum.inr j)) (by simp [s, hjm])
        · show t ∈ Set.uIoc (-T2p j) (2 * -T2p j)
          rw [Set.mem_uIoc]
          right
          constructor
          · show 2 * -(T0 * 2 ^ j) < t
            linarith
          · show t ≤ -(T0 * 2 ^ j)
            linarith
        · show wt38 N A lam t ≤ (if T2p j ≤ T then 2 * N / T2p j else 0)
          rw [if_pos (show T0 * 2 ^ j ≤ T by linarith [ht.1])]
          calc wt38 N A lam t ≤ 2 * N / |t| := hwbig t (by rw [habs]; linarith)
            _ ≤ 2 * N / T2p j := by
              rw [habs]
              exact div_le_div_of_nonneg_left (by positivity) (hT2pos j) hT2a
  -- integrate
  have hf : ∀ χ : DirichletCharacter ℂ q,
      Continuous (fun t : ℝ => ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖) :=
    fun χ => (Fprod_continuous Nv χ).norm
  have hIm : ∀ i, MeasurableSet (I i) := by
    intro i
    rcases i with (m | m) | (j | j)
    · exact measurableSet_Ioc
    · exact measurableSet_Ioc
    · exact measurableSet_uIoc
    · exact measurableSet_uIoc
  have hIi : ∀ χ : DirichletCharacter ℂ q, ∀ i,
      IntegrableOn (fun t : ℝ => ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖) (I i) := by
    intro χ i
    rcases i with (m | m) | (j | j)
    · exact (hf χ).integrableOn_Ioc
    · exact (hf χ).integrableOn_Ioc
    · exact (hf χ).integrableOn_uIoc
    · exact (hf χ).integrableOn_uIoc
  let S : (ℕ ⊕ ℕ) ⊕ (ℕ ⊕ ℕ) → ℝ := fun i =>
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
      ∫ t in I i, ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖
  have hstep : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in Set.Icc (-T) T, wt38 N A lam t * ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖
      ≤ ∑ i ∈ s, c i * S i := by
    calc ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in Set.Icc (-T) T, wt38 N A lam t * ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖
        ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
            ∑ i ∈ s, c i * ∫ t in I i, ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖ := by
          apply Finset.sum_le_sum
          intro χ _
          exact integral_le_pieces s I c (wt38 N A lam)
            (fun t => ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖) (-T) T hIm
            (fun i _ => hIi χ i) (fun i _ => hc0 i) hw0 (fun t => norm_nonneg _) hcov
      _ = ∑ i ∈ s, c i * S i := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          exact (Finset.mul_sum _ _ _).symm
  -- per-piece bounds from (3.11) and (3.12)
  set E := ((q : ℝ) * N) ^ (1 / 2 : ℝ) * A * L ^ (-B - (c0 + 1)) with hE
  have hX0 : 0 ≤ ((q : ℝ) * N) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hY0 : 0 ≤ L ^ (-B - (c0 + 1)) := Real.rpow_nonneg Lpos.le _
  have hE0 : 0 ≤ E := mul_nonneg (mul_nonneg hX0 Apos.le) hY0
  have hK1 : 0 ≤ max K1 0 := le_max_right _ _
  have hK2 : 0 ≤ max K2 0 := le_max_right _ _
  have hqN : ((q : ℝ) / N) ^ (1 / 2 : ℝ) * N = ((q : ℝ) * N) ^ (1 / 2 : ℝ) := by
    rw [Real.div_rpow (Nat.cast_nonneg _) Npos.le, Real.mul_rpow (Nat.cast_nonneg _) Npos.le]
    have hs : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = N := by
      rw [← Real.rpow_add Npos]; norm_num
    have hpos : 0 < (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos Npos _
    rw [div_mul_eq_mul_div, div_eq_iff hpos.ne', mul_assoc, hs]
  have hZ0 : 0 ≤ ((q : ℝ) / N) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hshortb : ∀ T1 : ℝ, |T1| ≤ 2 * T0 →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in Set.Ioc T1 (T1 + H), ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖
      ≤ max K1 0 * ((q : ℝ) * N) ^ (1 / 2 : ℝ) * L ^ (-B - (c0 + 1)) := by
    intro T1 hv
    refine le_trans (H1 N A lam q Nv T1 hNa hypa hc hv) ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hX0) hY0
  have hdyb : ∀ T2 : ℝ, T0 ≤ |T2| → |T2| ≤ 2 * T →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in Set.uIoc T2 (2 * T2), ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖
      ≤ max K2 0 * ((q : ℝ) / N) ^ (1 / 2 : ℝ) * A * |T2| * L ^ (-B - (c0 + 1)) := by
    intro T2 hv1 hv2
    refine le_trans (H2 N A lam q Nv T2 hNb hypb hc hv1 hv2) ?_
    have hp : 0 ≤ ((q : ℝ) / N) ^ (1 / 2 : ℝ) * A * |T2| * L ^ (-B - (c0 + 1)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hZ0 Apos.le) (abs_nonneg _)) hY0
    nlinarith [mul_le_mul_of_nonneg_right (le_max_left K2 0) hp]
  have hfam1 : ∀ m ∈ range R, c (Sum.inl (Sum.inl m)) * S (Sum.inl (Sum.inl m)) ≤
      2 / max 1 (m : ℝ) * (max K1 0 * E) := by
    intro m _
    have hm0 : (0 : ℝ) ≤ 2 / max 1 (m : ℝ) := div_nonneg (by norm_num) (hmaxpos m).le
    show (if |T1p m| ≤ 2 * T0 then 2 * A / max 1 (m : ℝ) else 0) * S (Sum.inl (Sum.inl m)) ≤ _
    split_ifs with hv
    · have hb := hshortb (T1p m) hv
      calc 2 * A / max 1 (m : ℝ) * S (Sum.inl (Sum.inl m))
          ≤ 2 * A / max 1 (m : ℝ) *
              (max K1 0 * ((q : ℝ) * N) ^ (1 / 2 : ℝ) * L ^ (-B - (c0 + 1))) :=
            mul_le_mul_of_nonneg_left hb (div_nonneg (by linarith) (hmaxpos m).le)
        _ = 2 / max 1 (m : ℝ) * (max K1 0 * E) := by rw [hE]; ring
    · rw [zero_mul]; exact mul_nonneg hm0 (mul_nonneg hK1 hE0)
  have hfam2 : ∀ m ∈ range R, c (Sum.inl (Sum.inr m)) * S (Sum.inl (Sum.inr m)) ≤
      2 / max 1 (m : ℝ) * (max K1 0 * E) := by
    intro m _
    have hm0 : (0 : ℝ) ≤ 2 / max 1 (m : ℝ) := div_nonneg (by norm_num) (hmaxpos m).le
    show (if |T1n m| ≤ 2 * T0 then 2 * A / max 1 (m : ℝ) else 0) * S (Sum.inl (Sum.inr m)) ≤ _
    split_ifs with hv
    · have hb := hshortb (T1n m) hv
      calc 2 * A / max 1 (m : ℝ) * S (Sum.inl (Sum.inr m))
          ≤ 2 * A / max 1 (m : ℝ) *
              (max K1 0 * ((q : ℝ) * N) ^ (1 / 2 : ℝ) * L ^ (-B - (c0 + 1))) :=
            mul_le_mul_of_nonneg_left hb (div_nonneg (by linarith) (hmaxpos m).le)
        _ = 2 / max 1 (m : ℝ) * (max K1 0 * E) := by rw [hE]; ring
    · rw [zero_mul]; exact mul_nonneg hm0 (mul_nonneg hK1 hE0)
  have hfam3 : ∀ j ∈ range M, c (Sum.inr (Sum.inl j)) * S (Sum.inr (Sum.inl j)) ≤
      2 * (max K2 0 * E) := by
    intro j _
    show (if T2p j ≤ T then 2 * N / T2p j else 0) * S (Sum.inr (Sum.inl j)) ≤ _
    have hp := hT2pos j
    split_ifs with hv
    · have hv1 : T0 ≤ |T2p j| := by
        rw [abs_of_pos hp]
        exact le_mul_of_one_le_right T0pos.le (one_le_pow₀ (by norm_num))
      have hv2 : |T2p j| ≤ 2 * T := by rw [abs_of_pos hp]; linarith
      have hb := hdyb (T2p j) hv1 hv2
      rw [abs_of_pos hp] at hb
      calc 2 * N / T2p j * S (Sum.inr (Sum.inl j))
          ≤ 2 * N / T2p j * (max K2 0 * ((q : ℝ) / N) ^ (1 / 2 : ℝ) * A * T2p j *
              L ^ (-B - (c0 + 1))) :=
            mul_le_mul_of_nonneg_left hb (div_nonneg (by positivity) hp.le)
        _ = 2 * (max K2 0 * ((((q : ℝ) / N) ^ (1 / 2 : ℝ) * N) * A * L ^ (-B - (c0 + 1)))) := by
            field_simp
        _ = 2 * (max K2 0 * E) := by rw [hqN]
    · rw [zero_mul]; exact mul_nonneg (by norm_num) (mul_nonneg hK2 hE0)
  have hfam4 : ∀ j ∈ range M, c (Sum.inr (Sum.inr j)) * S (Sum.inr (Sum.inr j)) ≤
      2 * (max K2 0 * E) := by
    intro j _
    show (if T2p j ≤ T then 2 * N / T2p j else 0) * S (Sum.inr (Sum.inr j)) ≤ _
    have hp := hT2pos j
    split_ifs with hv
    · have hv1 : T0 ≤ |-T2p j| := by
        rw [abs_neg, abs_of_pos hp]
        exact le_mul_of_one_le_right T0pos.le (one_le_pow₀ (by norm_num))
      have hv2 : |-T2p j| ≤ 2 * T := by rw [abs_neg, abs_of_pos hp]; linarith
      have hb := hdyb (-T2p j) hv1 hv2
      rw [abs_neg, abs_of_pos hp] at hb
      calc 2 * N / T2p j * S (Sum.inr (Sum.inr j))
          ≤ 2 * N / T2p j * (max K2 0 * ((q : ℝ) / N) ^ (1 / 2 : ℝ) * A * T2p j *
              L ^ (-B - (c0 + 1))) :=
            mul_le_mul_of_nonneg_left hb (div_nonneg (by positivity) hp.le)
        _ = 2 * (max K2 0 * ((((q : ℝ) / N) ^ (1 / 2 : ℝ) * N) * A * L ^ (-B - (c0 + 1)))) := by
            field_simp
        _ = 2 * (max K2 0 * E) := by rw [hqN]
    · rw [zero_mul]; exact mul_nonneg (by norm_num) (mul_nonneg hK2 hE0)
  -- the harmonic sum and the count of dyadic pieces
  have hy : 2 * T0 / H ≤ 2 * N + 32 := by
    have e : 2 * T0 / H = 8 * π * (|lam| * A) + 8 * π := by
      have hAH : A * H = N := by rw [hHdef]; field_simp
      rw [div_eq_iff Hpos.ne']
      linear_combination 2 * hT0 - 8 * π * |lam| * hAH
    rw [e]
    nlinarith
  have hypos : 0 < 2 * T0 / H := div_pos (by linarith) Hpos
  have hceil : (⌈2 * T0 / H⌉₊ : ℝ) ≤ (N : ℝ) ^ 2 := by
    have := Nat.ceil_lt_add_one hypos.le
    nlinarith
  have hlogc : Real.log (⌈2 * T0 / H⌉₊ : ℝ) ≤ 2 * L := by
    have hpos : (0 : ℝ) < ⌈2 * T0 / H⌉₊ := by exact_mod_cast Nat.ceil_pos.2 hypos
    calc Real.log (⌈2 * T0 / H⌉₊ : ℝ) ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log hpos hceil
      _ = 2 * L := by rw [Real.log_pow, hLdef]; norm_num
  have hharm : ∑ m ∈ range R, 1 / max 1 (m : ℝ) ≤ 2 + 2 * L :=
    (sum_inv_max_le ⌈2 * T0 / H⌉₊).trans (by linarith)
  have hshort : ∑ m ∈ range R, 2 / max 1 (m : ℝ) * (max K1 0 * E) ≤
      (2 + 2 * L) * (2 * (max K1 0 * E)) := by
    calc ∑ m ∈ range R, 2 / max 1 (m : ℝ) * (max K1 0 * E)
        = (∑ m ∈ range R, 1 / max 1 (m : ℝ)) * (2 * (max K1 0 * E)) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro m _
          ring
      _ ≤ (2 + 2 * L) * (2 * (max K1 0 * E)) :=
          mul_le_mul_of_nonneg_right hharm (by positivity)
  have hMle : (M : ℝ) ≤ (3 + 4 * ε) * L := by
    have h1 : (M : ℝ) = (⌊2 * (1 + 2 * ε) * L⌋₊ : ℝ) + 1 := by rw [hMdef]; push_cast; ring
    have h2 := Nat.floor_le (show 0 ≤ 2 * (1 + 2 * ε) * L by positivity)
    rw [h1]
    nlinarith
  have hdy : ∑ j ∈ range M, 2 * (max K2 0 * E) = M * (2 * (max K2 0 * E)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hLexp : L ^ (-B - c0) = L ^ (-B - (c0 + 1)) * L := by
    rw [← Real.rpow_add_one Lpos.ne']
    congr 1
    ring
  have hsplit : ∑ i ∈ s, c i * S i =
      (∑ m ∈ range R, c (Sum.inl (Sum.inl m)) * S (Sum.inl (Sum.inl m)) +
        ∑ m ∈ range R, c (Sum.inl (Sum.inr m)) * S (Sum.inl (Sum.inr m))) +
      (∑ j ∈ range M, c (Sum.inr (Sum.inl j)) * S (Sum.inr (Sum.inl j)) +
        ∑ j ∈ range M, c (Sum.inr (Sum.inr j)) * S (Sum.inr (Sum.inr j))) := by
    simp only [s, Finset.sum_disjSum]
  have hKE1 : 0 ≤ max K1 0 * E := mul_nonneg hK1 hE0
  have hKE2 : 0 ≤ max K2 0 * E := mul_nonneg hK2 hE0
  calc ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in Set.Icc (-T) T, wt38 N A lam t * ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖
      ≤ ∑ i ∈ s, c i * S i := hstep
    _ ≤ (∑ m ∈ range R, 2 / max 1 (m : ℝ) * (max K1 0 * E) +
          ∑ m ∈ range R, 2 / max 1 (m : ℝ) * (max K1 0 * E)) +
        (∑ j ∈ range M, 2 * (max K2 0 * E) + ∑ j ∈ range M, 2 * (max K2 0 * E)) := by
        rw [hsplit]
        exact add_le_add (add_le_add (Finset.sum_le_sum hfam1) (Finset.sum_le_sum hfam2))
          (add_le_add (Finset.sum_le_sum hfam3) (Finset.sum_le_sum hfam4))
    _ ≤ 2 * ((2 + 2 * L) * (2 * (max K1 0 * E))) + 2 * (M * (2 * (max K2 0 * E))) := by
        rw [hdy]; linarith [hshort]
    _ ≤ (12 * max K1 0 + 4 * (3 + 4 * ε) * max K2 0) * E * L := by
        have h1 := mul_le_mul_of_nonneg_right (show 4 * (2 + 2 * L) ≤ 12 * L by linarith) hKE1
        have h2 := mul_le_mul_of_nonneg_right hMle hKE2
        nlinarith
    _ = (12 * max K1 0 + 4 * (3 + 4 * ε) * max K2 0) * ((q : ℝ) * N) ^ (1 / 2 : ℝ) * A *
          Real.log N ^ (-B - c0) := by
        rw [hLexp, hE]; ring
end Zhan1122_eq38_of_eq311_eq312_helpers

/-- LEAF: page 265, displays (3.9) and (3.10): split `|t| ≤ T₀` into intervals of length
`H = N A⁻¹ ≥ 4π|λ|A`, weight `A` on the one with `|t + 2πλN| ≤ H` and `N/(kH)` on the `k`-th,
and the tail `T₀ ≤ |t| ≤ T` with weight `≪ N/|t|` cut dyadically; so (3.11) and (3.12) give
(3.8). Class MEDIUM. -/
theorem eq38_of_eq311_eq312_leaf (h311 : Eq311) (h312 : Eq312) : Eq38 :=
  eq38_of_eq311_eq312_proof h311 h312

/-- LEAF: pages 265 to 269, proof of (3.11): Propositions 1, 2, 3 with Lemmas 2, 3, 6, 7 and
(3.13) to (3.18), then Cases a) and b) on how many `N_j > N^{1/5}`. Class HARD. -/
theorem eq311_leaf : Eq311 := by
  sorry

/- Private helpers closing `eq312_leaf`, transplanted from SPLIT_prop3_312_S9,
SPLIT_prop1_312_S9, SPLIT_prop2_312_S9 and the assembly of SPLIT_eq312_1122d, with new
names ending in `_m4w8q`. -/
section Zhan1122_eq312_helpers_m4w8q
open Filter MeasureTheory
/-- PROVED: the hypotheses of Theorem 2 are monotone in `c₃`, since `L ≥ 1`. -/
theorem hyp2_mono_c3_312_m4w8q {c1 c2 c3 c3' : ℝ} {N : ℕ} {A lam : ℝ} {q : ℕ} (h : c3 ≤ c3')
    (hL : 1 ≤ Real.log N) (hH : Hyp2 c1 c2 c3' N A lam q) : Hyp2 c1 c2 c3 N A lam q := by
  obtain ⟨h1, h2⟩ := hH
  exact ⟨le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL h)
    (by positivity)) h1, h2⟩

/-- PROVED, page 268, Case a): the greedy choice of `j₁, …, j_{l+1}`. Starting from a product
`P ≤ X` and adding factors `≤ Y` one at a time, either the product first exceeds `X`, when it is
still `≤ X Y`, or all factors are used. -/
theorem greedy_312_m4w8q (Nv : Fin 20 → ℝ) (X Y P : ℝ) (hY : 1 ≤ Y) (hP : 0 < P)
    (hPX : P ≤ X) (S : Finset (Fin 20)) (hS : ∀ j ∈ S, 0 < Nv j ∧ Nv j ≤ Y) :
    ∃ T ⊆ S, P * ∏ j ∈ T, Nv j ≤ X * Y ∧ (X < P * ∏ j ∈ T, Nv j ∨ T = S) := by
  revert hS
  refine Finset.induction_on S ?_ ?_
  · intro _
    refine ⟨∅, Finset.Subset.refl _, ?_, Or.inr rfl⟩
    simp only [Finset.prod_empty, mul_one]
    nlinarith
  · intro a S' ha ih hS
    obtain ⟨T', hT', hb, hor⟩ := ih (fun j hj => hS j (Finset.mem_insert_of_mem hj))
    rcases hor with h | h
    · exact ⟨T', hT'.trans (Finset.subset_insert _ _), hb, Or.inl h⟩
    · subst h
      by_cases hx : X < P * ∏ j ∈ T', Nv j
      · exact ⟨T', Finset.subset_insert _ _, hb, Or.inl hx⟩
      · push_neg at hx
        refine ⟨insert a T', Finset.Subset.refl _, ?_, Or.inr rfl⟩
        obtain ⟨ha0, haY⟩ := hS a (Finset.mem_insert_self _ _)
        rw [Finset.prod_insert ha]
        calc P * (Nv a * ∏ j ∈ T', Nv j) = (P * ∏ j ∈ T', Nv j) * Nv a := by ring
          _ ≤ X * Y := mul_le_mul hx haY ha0.le (by linarith)

/-- PROVED, pages 268 and 269, Cases a) and b): under (3.5), `A ≥ N^{3/5} L^{c₃}`, (3.17) and
(3.18) with `ε = 1/6`, and `c₅ ≤ c₆ ≤ c₃`, the index set splits as in (3.16). -/
theorem partition_312_m4w8q {N : ℕ} {A c3 c5 c6 : ℝ} {Nv : Fin 20 → ℝ}
    (hL : 1 ≤ Real.log N) (hc6 : 0 ≤ c6) (hc56 : c5 ≤ c6) (hc36 : c6 ≤ c3)
    (hA1 : (N : ℝ) ^ (3 / 5 : ℝ) * Real.log N ^ c3 ≤ A) (hC : Cond35 N Nv)
    (h317 : ∀ j, Nv j ≤ (N : ℝ) / A * Real.log N ^ c5)
    (h318 : ∀ i j, i ≠ j → Nv i * Nv j ≤ ((N : ℝ) / A) ^ ((4 / 3 : ℝ) + 1 / 6)) :
    ∃ J1 : Finset (Fin 20), ∏ j ∈ J1, Nv j ≤ A * Real.log N ^ (-c6) ∧
      ∏ j ∈ J1ᶜ, Nv j ≤ A * Real.log N ^ (-c6) := by
  have hN0 : (N : ℝ) ≠ 0 := by
    intro h; rw [h, Real.log_zero] at hL; linarith
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (by exact_mod_cast hN0))
  have hNp : (0 : ℝ) ≤ N := by linarith
  set L := Real.log N with hLdef
  set s : ℝ := (N : ℝ) ^ (1 / 5 : ℝ) with hsdef
  have hs1 : 1 ≤ s := Real.one_le_rpow hN1 (by norm_num)
  have hs0 : 0 < s := by linarith
  have hs5 : s ^ 5 = N := by
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul hNp]; norm_num
  have hs3 : (N : ℝ) ^ (3 / 5 : ℝ) = s ^ 3 := by
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul hNp]; norm_num
  set l : ℝ := L ^ c6 with hldef
  have hl1 : 1 ≤ l := Real.one_le_rpow hL hc6
  have hl0 : 0 < l := by linarith
  have hl5 : L ^ c5 ≤ l := Real.rpow_le_rpow_of_exponent_le hL hc56
  have hl3 : l ≤ L ^ c3 := Real.rpow_le_rpow_of_exponent_le hL hc36
  have hM : L ^ (-c6) = l⁻¹ := Real.rpow_neg (by linarith) c6
  rw [hM]
  have hA : s ^ 3 * l ≤ A := by
    rw [hs3] at hA1
    exact le_trans (mul_le_mul_of_nonneg_left hl3 (by positivity)) hA1
  have hApos : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hNv : ∀ j, 0 < Nv j := fun j => lt_of_lt_of_le (by norm_num) (hC.1 j)
  have hprod : ∏ j, Nv j ≤ s ^ 5 := hs5 ▸ hC.2.2.1
  have hsplit : ∀ J : Finset (Fin 20), (∏ j ∈ J, Nv j) * ∏ j ∈ Jᶜ, Nv j ≤ s ^ 5 := by
    intro J; rw [Finset.prod_mul_prod_compl]; exact hprod
  have hpos : ∀ J : Finset (Fin 20), 0 < ∏ j ∈ J, Nv j :=
    fun J => Finset.prod_pos (fun j _ => hNv j)
  -- the four size facts
  have F3 : s ^ 3 ≤ A * l⁻¹ := by
    rw [le_mul_inv_iff₀ hl0]; exact hA
  have F1 : (N : ℝ) / A * l * s ≤ A * l⁻¹ := by
    rw [← hs5, le_mul_inv_iff₀ hl0, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_le_iff₀ hApos]
    have h2 : (s ^ 3 * l) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (by positivity) hA 2
    nlinarith
  have F4 : ((N : ℝ) / A) ^ ((4 / 3 : ℝ) + 1 / 6) ≤ A * l⁻¹ := by
    have hr : (0 : ℝ) ≤ (N : ℝ) / A := by positivity
    have he : ((N : ℝ) / A) ^ ((4 / 3 : ℝ) + 1 / 6) = (((N : ℝ) / A) ^ (1 / 2 : ℝ)) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr]; norm_num
    rw [he]
    set u := ((N : ℝ) / A) ^ (1 / 2 : ℝ) with hu
    have hu0 : 0 ≤ u := by positivity
    have hu2 : u ^ 2 = (N : ℝ) / A := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hr]; norm_num
    have hAl : 0 ≤ A * l⁻¹ := by positivity
    rw [← pow_le_pow_iff_left₀ (by positivity) hAl (by norm_num : (2 : ℕ) ≠ 0)]
    have h6 : (u ^ 3) ^ 2 = (s ^ 5 / A) ^ 3 := by
      calc (u ^ 3) ^ 2 = (u ^ 2) ^ 3 := by ring
        _ = (s ^ 5 / A) ^ 3 := by rw [hu2, hs5]
    have h5 : (s ^ 3 * l) ^ 5 ≤ A ^ 5 := pow_le_pow_left₀ (by positivity) hA 5
    have hl25 : l ^ 2 ≤ l ^ 5 := pow_le_pow_right₀ hl1 (by norm_num)
    have key : (s ^ 5) ^ 3 * l ^ 2 ≤ A ^ 5 := by
      have : (s ^ 5) ^ 3 * l ^ 2 ≤ (s ^ 5) ^ 3 * l ^ 5 :=
        mul_le_mul_of_nonneg_left hl25 (by positivity)
      calc (s ^ 5) ^ 3 * l ^ 2 ≤ (s ^ 5) ^ 3 * l ^ 5 := this
        _ = (s ^ 3 * l) ^ 5 := by ring
        _ ≤ A ^ 5 := h5
    rw [h6, div_pow, mul_pow, inv_pow, div_le_iff₀ (by positivity)]
    have hl2 : (0 : ℝ) < l ^ 2 := by positivity
    calc (s ^ 5) ^ 3 = (s ^ 5) ^ 3 * l ^ 2 * (l ^ 2)⁻¹ := by field_simp
      _ ≤ A ^ 5 * (l ^ 2)⁻¹ := mul_le_mul_of_nonneg_right key (by positivity)
      _ = A ^ 2 * (l ^ 2)⁻¹ * A ^ 3 := by ring
  have hM1 : 1 ≤ A * l⁻¹ := le_trans (one_le_pow₀ hs1) F3
  by_cases hb : ∃ i j, i ≠ j ∧ s < Nv i ∧ s < Nv j
  · -- Case b), page 269
    obtain ⟨i, j, hij, hi, hj⟩ := hb
    refine ⟨{i, j}, ?_, ?_⟩
    · rw [Finset.prod_pair hij]; exact le_trans (h318 i j hij) F4
    · have h1 := hsplit {i, j}
      rw [Finset.prod_pair hij] at h1
      have hP2 := hpos ({i, j}ᶜ)
      have hss : s * s < Nv i * Nv j := mul_lt_mul'' hi hj hs0.le hs0.le
      have : (∏ k ∈ ({i, j} : Finset (Fin 20))ᶜ, Nv k) * (s * s) < s ^ 3 * (s * s) := by
        calc (∏ k ∈ ({i, j} : Finset (Fin 20))ᶜ, Nv k) * (s * s)
            < (∏ k ∈ ({i, j} : Finset (Fin 20))ᶜ, Nv k) * (Nv i * Nv j) :=
              mul_lt_mul_of_pos_left hss hP2
          _ = Nv i * Nv j * ∏ k ∈ ({i, j} : Finset (Fin 20))ᶜ, Nv k := by ring
          _ ≤ s ^ 5 := h1
          _ = s ^ 3 * (s * s) := by ring
      exact le_trans (lt_of_mul_lt_mul_right this (by positivity)).le F3
  · -- Case a), page 268
    push_neg at hb
    have hj0 : ∃ j0, ∀ j, j ≠ j0 → Nv j ≤ s := by
      by_cases h : ∃ j0, s < Nv j0
      · obtain ⟨j0, hj0⟩ := h
        exact ⟨j0, fun j hj => hb j0 j (Ne.symm hj) hj0⟩
      · push_neg at h
        exact ⟨0, fun j _ => h j⟩
    obtain ⟨j0, hj0⟩ := hj0
    set X : ℝ := (N : ℝ) / A * l with hX
    have hX0 : Nv j0 ≤ X := le_trans (h317 j0) (mul_le_mul_of_nonneg_left hl5 (by positivity))
    obtain ⟨T, hT, hb1, hor⟩ := greedy_312_m4w8q Nv X s (Nv j0) hs1 (hNv j0) hX0
      (Finset.univ.erase j0) (fun j hj => ⟨hNv j, hj0 j (Finset.ne_of_mem_erase hj)⟩)
    have hj0T : j0 ∉ T := fun h => (Finset.notMem_erase j0 _) (hT h)
    refine ⟨insert j0 T, ?_, ?_⟩
    · rw [Finset.prod_insert hj0T]; exact le_trans hb1 F1
    · rcases hor with h | h
      · have h1 := hsplit (insert j0 T)
        rw [Finset.prod_insert hj0T] at h1
        have hP2 := hpos ((insert j0 T)ᶜ)
        have hXpos : 0 < X := by positivity
        have hMX : A * l⁻¹ * X = s ^ 5 := by
          rw [hX, ← hs5]; field_simp
        have : (∏ k ∈ (insert j0 T)ᶜ, Nv k) * X < A * l⁻¹ * X := by
          calc (∏ k ∈ (insert j0 T)ᶜ, Nv k) * X
              < (∏ k ∈ (insert j0 T)ᶜ, Nv k) * (Nv j0 * ∏ k ∈ T, Nv k) :=
                mul_lt_mul_of_pos_left h hP2
            _ = Nv j0 * (∏ k ∈ T, Nv k) * ∏ k ∈ (insert j0 T)ᶜ, Nv k := by ring
            _ ≤ s ^ 5 := h1
            _ = A * l⁻¹ * X := hMX.symm
        exact (lt_of_mul_lt_mul_right this hXpos.le).le
      · rw [h, Finset.insert_erase (Finset.mem_univ _), Finset.compl_univ, Finset.prod_empty]
        exact hM1

/-- PROVED, pages 268 and 269 with page 269 last paragraph: (3.12) from Propositions 1, 2 and 3
for (3.12), with `δ = 1/6` in Proposition 2, `c₆ = max (c₆ of Prop 3, c₅ + 1)` and `c₃` the
maximum of the three `c₃` and `c₆`, exactly as for (3.11). -/
theorem eq312_of_props_m4w8q (h1 : (∀ B : ℝ, 0 < B → ∀ c0 : ℝ, 0 < c0 → ∀ ε : ℝ, 0 < ε → ∃ c5 : ℝ, 0 < c5 ∧ ∃ c1m : ℝ,
    ∀ c1 ≥ c1m, ∃ c2m : ℝ, ∀ c2 ≥ c2m, ∃ c3 : ℝ, 0 < c3 ∧ ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (T2 : ℝ), N₀ ≤ N →
      Hyp2 c1 c2 c3 N A lam q → Cond35 N Nv → T0cut N A lam ≤ |T2| →
      |T2| ≤ 2 * Tcut q N A lam ε →
      (∃ j, (N : ℝ) / A * Real.log N ^ c5 ≤ Nv j) →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in Set.uIoc T2 (2 * T2), ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖
        ≤ K * ((q : ℝ) / N) ^ (1 / 2 : ℝ) * A * |T2| * Real.log N ^ (-B - c0))) (h2 : (∀ δ : ℝ, 0 < δ → ∀ B : ℝ, 0 < B → ∀ c0 : ℝ, 0 < c0 → ∀ ε : ℝ, 0 < ε → ∀ c5 : ℝ, 0 < c5 →
    ∃ c1m : ℝ, ∀ c1 ≥ c1m, ∃ c2m : ℝ, ∀ c2 ≥ c2m, ∃ c3 : ℝ, 0 < c3 ∧ ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (T2 : ℝ), N₀ ≤ N →
      Hyp2 c1 c2 c3 N A lam q → Cond35 N Nv → T0cut N A lam ≤ |T2| →
      |T2| ≤ 2 * Tcut q N A lam ε →
      (∀ j, Nv j ≤ (N : ℝ) / A * Real.log N ^ c5) →
      (∃ i j, i ≠ j ∧ ((N : ℝ) / A) ^ ((4 / 3 : ℝ) + δ) ≤ Nv i * Nv j) →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in Set.uIoc T2 (2 * T2), ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖
        ≤ K * ((q : ℝ) / N) ^ (1 / 2 : ℝ) * A * |T2| * Real.log N ^ (-B - c0))) (h3 : (∀ B : ℝ, 0 < B → ∀ c0 : ℝ, 0 < c0 → ∀ ε : ℝ, 0 < ε → ∃ c6m : ℝ, ∀ c6 ≥ c6m, ∃ c1m : ℝ,
    ∀ c1 ≥ c1m, ∃ c2m : ℝ, ∀ c2 ≥ c2m, ∃ c3 : ℝ, 0 < c3 ∧ ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (T2 : ℝ), N₀ ≤ N →
      Hyp2 c1 c2 c3 N A lam q → Cond35 N Nv → T0cut N A lam ≤ |T2| →
      |T2| ≤ 2 * Tcut q N A lam ε →
      ∀ J1 : Finset (Fin 20), ∏ j ∈ J1, Nv j ≤ A * Real.log N ^ (-c6) →
      ∏ j ∈ J1ᶜ, Nv j ≤ A * Real.log N ^ (-c6) →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in Set.uIoc T2 (2 * T2), ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖
        ≤ K * ((q : ℝ) / N) ^ (1 / 2 : ℝ) * A * |T2| * Real.log N ^ (-B - c0))) :
    Eq312 := by
  intro B hB c0 hc0 ε hε
  obtain ⟨c5, hc5, P1⟩ := h1 B hB c0 hc0 ε hε
  obtain ⟨c6m, P3⟩ := h3 B hB c0 hc0 ε hε
  set c6 := max c6m (c5 + 1) with hc6
  obtain ⟨c1m3, P3⟩ := P3 c6 (le_max_left _ _)
  obtain ⟨c1m2, P2⟩ := h2 (1 / 6) (by norm_num) B hB c0 hc0 ε hε c5 hc5
  obtain ⟨c1m1, P1⟩ := P1
  refine ⟨max c1m1 (max c1m2 c1m3), fun c1 hc1 => ?_⟩
  obtain ⟨c2m1, P1⟩ := P1 c1 (le_trans (le_max_left _ _) hc1)
  obtain ⟨c2m2, P2⟩ := P2 c1 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc1)
  obtain ⟨c2m3, P3⟩ := P3 c1 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc1)
  refine ⟨max c2m1 (max c2m2 c2m3), fun c2 hc2 => ?_⟩
  obtain ⟨c3a, hc3a, K1, N1, P1⟩ := P1 c2 (le_trans (le_max_left _ _) hc2)
  obtain ⟨c3b, hc3b, K2, N2, P2⟩ :=
    P2 c2 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc2)
  obtain ⟨c3c, hc3c, K3, N3, P3⟩ :=
    P3 c2 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc2)
  have hc6p : 0 ≤ c6 := le_trans (by linarith) (le_max_right c6m (c5 + 1))
  set c3 := max (max c3a c3b) (max c3c c6) with hc3
  refine ⟨c3, lt_of_lt_of_le hc3a (le_trans (le_max_left _ _) (le_max_left _ _)),
    max K1 (max K2 K3), max (max N1 N2) (max N3 3), ?_⟩
  intro N A lam q _ Nv T2 hN hH hC hT hT'
  have hN3 : (3 : ℝ) ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hL : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) hN3
  have hA0 : 0 ≤ A := le_trans (by positivity) hH.1
  have hR : 0 ≤ ((q : ℝ) / N) ^ (1 / 2 : ℝ) * A * |T2| * Real.log N ^ (-B - c0) := by
    positivity
  have mono : ∀ Ki : ℝ, Ki ≤ max K1 (max K2 K3) →
      Ki * ((q : ℝ) / N) ^ (1 / 2 : ℝ) * A * |T2| * Real.log N ^ (-B - c0)
        ≤ max K1 (max K2 K3) * ((q : ℝ) / N) ^ (1 / 2 : ℝ) * A * |T2| *
          Real.log N ^ (-B - c0) := by
    intro Ki hK
    have e : ∀ K' : ℝ, K' * ((q : ℝ) / N) ^ (1 / 2 : ℝ) * A * |T2| * Real.log N ^ (-B - c0)
        = K' * (((q : ℝ) / N) ^ (1 / 2 : ℝ) * A * |T2| * Real.log N ^ (-B - c0)) :=
      fun _ => by ring
    rw [e, e]
    exact mul_le_mul_of_nonneg_right hK hR
  have hNa : N1 ≤ (N : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNb : N2 ≤ (N : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNc : N3 ≤ (N : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hHa := hyp2_mono_c3_312_m4w8q (le_trans (le_max_left _ _) (le_max_left _ _)) hL hH
  have hHb := hyp2_mono_c3_312_m4w8q (le_trans (le_max_right _ _) (le_max_left _ _)) hL hH
  have hHc := hyp2_mono_c3_312_m4w8q (le_trans (le_max_left _ _) (le_max_right _ _)) hL hH
  by_cases e1 : ∃ j, (N : ℝ) / A * Real.log N ^ c5 ≤ Nv j
  · exact le_trans (P1 N A lam q Nv T2 hNa hHa hC hT hT' e1) (mono K1 (le_max_left _ _))
  push_neg at e1
  have h317 : ∀ j, Nv j ≤ (N : ℝ) / A * Real.log N ^ c5 := fun j => (e1 j).le
  by_cases e2 : ∃ i j, i ≠ j ∧ ((N : ℝ) / A) ^ ((4 / 3 : ℝ) + 1 / 6) ≤ Nv i * Nv j
  · exact le_trans (P2 N A lam q Nv T2 hNb hHb hC hT hT' h317 e2)
      (mono K2 (le_trans (le_max_left _ _) (le_max_right _ _)))
  push_neg at e2
  obtain ⟨J1, hJ1, hJ2⟩ := partition_312_m4w8q hL hc6p
    (le_trans (by linarith) (le_max_right c6m (c5 + 1)))
    (le_trans (le_max_right _ _) (le_max_right _ _)) hH.1 hC h317
    (fun i j hij => (e2 i j hij).le)
  exact le_trans (P3 N A lam q Nv T2 hNc hHc hC hT hT' J1 hJ1 hJ2)
    (mono K3 (le_trans (le_max_right _ _) (le_max_right _ _)))


/-- Private helper: `Π_{j ∈ J} f_j(1/2 + it, χ)` of page 268 is continuous in `t`. -/
private theorem prodFJ_continuous_312_S9_m4w8q {q : ℕ} (Nv : Fin 20 → ℝ) (J : Finset (Fin 20))
    (χ : DirichletCharacter ℂ q) :
    Continuous (fun t : ℝ => ∏ j ∈ J, fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)) := by
  unfold fj
  apply continuous_finsetProd
  intro j _
  apply continuous_finsetSum
  intro n hn
  have hn1 : 1 ≤ n := by
    simp only [dyad, Finset.mem_filter, Finset.mem_Icc] at hn
    exact hn.1.1
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hn0))

open MeasureTheory in
/-- Private helper: Cauchy's inequality for integrals over `(a, b]` of continuous nonnegative
functions. -/
private theorem integral_cauchy_Ioc_312_S9_m4w8q (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ t, 0 ≤ f t) (hg0 : ∀ t, 0 ≤ g t) (a b : ℝ) :
    ∫ t in Set.Ioc a b, f t * g t ≤
      Real.sqrt (∫ t in Set.Ioc a b, f t ^ 2) * Real.sqrt (∫ t in Set.Ioc a b, g t ^ 2) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  have hfm : MemLp f (ENNReal.ofReal 2) (volume.restrict (Set.Ioc a b)) := by
    rw [h2]
    exact (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
      ((hf.pow 2).integrableOn_Ioc)
  have hgm : MemLp g (ENNReal.ofReal 2) (volume.restrict (Set.Ioc a b)) := by
    rw [h2]
    exact (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2
      ((hg.pow 2).integrableOn_Ioc)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg
    («μ» := volume.restrict (Set.Ioc a b)) hpq
    (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall hg0) hfm hgm
  simp only [Real.rpow_two] at h
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  exact h


/-- LEAF: page 268, first inequality of the proof of Proposition 3, run over `[T₂, 2T₂]` as
page 269 says: Cauchy's inequality over `χ ≠ χ₀` and `t` with `F = F₁ F₂`,
`F₁ = Π_{J₁} f_j`, `F₂ = Π_{J \ J₁} f_j`. Class EASY. -/
theorem cauchy_312_leaf_S9_m4w8q (Nv : Fin 20 → ℝ) (q : ℕ) [NeZero q] (J1 : Finset (Fin 20))
    (T2 : ℝ) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in Set.uIoc T2 (2 * T2), ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖
      ≤ Real.sqrt (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in Set.uIoc T2 (2 * T2),
            ‖∏ j ∈ J1, fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2) *
        Real.sqrt (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in Set.uIoc T2 (2 * T2),
            ‖∏ j ∈ J1ᶜ, fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2) := by
  have hsplit : ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
      ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖ =
        ‖∏ j ∈ J1, fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ *
          ‖∏ j ∈ J1ᶜ, fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ := by
    intro χ t
    rw [← norm_mul]
    unfold Fprod
    rw [Finset.prod_mul_prod_compl]
  calc _ = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in Set.uIoc T2 (2 * T2),
            ‖∏ j ∈ J1, fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ *
              ‖∏ j ∈ J1ᶜ, fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ := by
        simp only [hsplit]
    _ ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          Real.sqrt (∫ t in Set.uIoc T2 (2 * T2),
            ‖∏ j ∈ J1, fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2) *
          Real.sqrt (∫ t in Set.uIoc T2 (2 * T2),
            ‖∏ j ∈ J1ᶜ, fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro χ _
        rcases le_total T2 (2 * T2) with hle | hge
        · rw [Set.uIoc_of_le hle]
          exact integral_cauchy_Ioc_312_S9_m4w8q _ _ (prodFJ_continuous_312_S9_m4w8q Nv J1 χ).norm
            (prodFJ_continuous_312_S9_m4w8q Nv J1ᶜ χ).norm (fun _ => norm_nonneg _)
            (fun _ => norm_nonneg _) _ _
        · rw [Set.uIoc_of_ge hge]
          exact integral_cauchy_Ioc_312_S9_m4w8q _ _ (prodFJ_continuous_312_S9_m4w8q Nv J1 χ).norm
            (prodFJ_continuous_312_S9_m4w8q Nv J1ᶜ χ).norm (fun _ => norm_nonneg _)
            (fun _ => norm_nonneg _) _ _
    _ ≤ _ := Real.sum_sqrt_mul_sqrt_le _ (fun χ => MeasureTheory.integral_nonneg (fun _ => by positivity))
          (fun χ => MeasureTheory.integral_nonneg (fun _ => by positivity))

/-! ### Ports of the reciprocal divisor-moment chain -/

private theorem card_divisors_mul_le_S9_m4w8q (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul]; exact Finset.card_mul_le

private theorem divisors_eq_filter_S9_m4w8q (N n : ℕ) (hn : n ∈ Icc 1 N) :
    n.divisors = (Icc 1 N).filter (· ∣ n) := by
  have h1 := (mem_Icc.mp hn).1
  have h2 := (mem_Icc.mp hn).2
  ext d
  simp only [Nat.mem_divisors, mem_filter, mem_Icc]
  constructor
  · rintro ⟨hd, _⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans h2⟩, hd⟩
  · rintro ⟨_, hd⟩; exact ⟨hd, by omega⟩

private theorem divisor_expand_S9_m4w8q (N : ℕ) (w : ℕ → ℝ) :
    ∑ n ∈ Icc 1 N, w n * (n.divisors.card : ℝ) =
      ∑ a ∈ Icc 1 N, ∑ n ∈ (Icc 1 N).filter (a ∣ ·), w n := by
  have he : ∀ n ∈ Icc 1 N, w n * (n.divisors.card : ℝ) =
      ∑ a ∈ Icc 1 N, if a ∣ n then w n else 0 := by
    intro n hn
    rw [← sum_filter, ← divisors_eq_filter_S9_m4w8q N n hn, sum_const, nsmul_eq_mul]
    ring
  rw [sum_congr rfl he, sum_comm]
  exact sum_congr rfl fun a _ => (sum_filter _ _).symm

private theorem sum_multiples_le_S9_m4w8q (N a : ℕ) (ha : 1 ≤ a) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    ∑ n ∈ (Icc 1 N).filter (a ∣ ·), f n ≤
      ∑ b ∈ Icc 1 (N / a), f (a * b) := by
  have hsub : (Icc 1 N).filter (a ∣ ·) ⊆ (Icc 1 (N / a)).image (a * ·) := by
    intro k hk
    rcases mem_filter.mp hk with ⟨hk, b, rfl⟩
    rcases mem_Icc.mp hk with ⟨hk1, hkN⟩
    refine mem_image.mpr ⟨b, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos b with h | h
      · subst h; simp at hk1
      · exact h
    · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hf _)).trans_eq ?_
  rw [sum_image]
  intro x _ y _ h
  exact Nat.eq_of_mul_eq_mul_left (by omega) h

private theorem harmonic_mono_S9_m4w8q {M N : ℕ} (h : M ≤ N) :
    (harmonic M : ℝ) ≤ (harmonic N : ℝ) := by
  have h1 : ((harmonic M : ℚ) : ℝ) = ∑ i ∈ Icc 1 M, ((i : ℚ) : ℝ)⁻¹ := by
    rw [harmonic_eq_sum_Icc]; push_cast; rfl
  have h2 : ((harmonic N : ℚ) : ℝ) = ∑ i ∈ Icc 1 N, ((i : ℚ) : ℝ)⁻¹ := by
    rw [harmonic_eq_sum_Icc]; push_cast; rfl
  rw [h1, h2]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro k hk
  simp only [mem_Icc] at hk ⊢
  exact ⟨hk.1, hk.2.trans h⟩

private theorem harmonic_nonneg_S9_m4w8q (N : ℕ) : (0 : ℝ) ≤ (harmonic N : ℝ) := by
  have h := harmonic_mono_S9_m4w8q (M := 0) (N := N) (Nat.zero_le N)
  simpa using h

private theorem reciprocal_step_S9_m4w8q (N r e : ℕ)
    (h : ∀ M ≤ N, ∑ n ∈ Icc 1 M, (n.divisors.card : ℝ) ^ r / n ≤ (harmonic M : ℝ) ^ e) :
    ∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ (r + 1) / n ≤ (harmonic N : ℝ) ^ (2 * e) := by
  have hHN := harmonic_nonneg_S9_m4w8q N
  have he : (∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ (r + 1) / n) =
      ∑ a ∈ Icc 1 N, ∑ n ∈ (Icc 1 N).filter (a ∣ ·), (n.divisors.card : ℝ) ^ r / n := by
    rw [← divisor_expand_S9_m4w8q]
    refine sum_congr rfl fun n _ => ?_
    rw [pow_succ]
    ring
  rw [he]
  calc
    _ ≤ ∑ a ∈ Icc 1 N,
        ((a.divisors.card : ℝ) ^ r / a) * (harmonic N : ℝ) ^ e := by
      refine sum_le_sum fun a ha => ?_
      have ha1 := (mem_Icc.mp ha).1
      refine (sum_multiples_le_S9_m4w8q N a ha1 _ (fun _ => by positivity)).trans ?_
      calc
        _ ≤ ∑ b ∈ Icc 1 (N / a), ((a.divisors.card : ℝ) ^ r / a) *
            ((b.divisors.card : ℝ) ^ r / b) := by
          refine sum_le_sum fun b hb => ?_
          have hd : ((a * b).divisors.card : ℝ) ≤ (a.divisors.card : ℝ) * b.divisors.card :=
            by exact_mod_cast card_divisors_mul_le_S9_m4w8q a b
          have hp := pow_le_pow_left₀ (by positivity) hd r
          calc
            _ ≤ ((a.divisors.card : ℝ) * b.divisors.card) ^ r / (a * b : ℕ) :=
              div_le_div_of_nonneg_right hp (by positivity)
            _ = _ := by push_cast; rw [mul_pow]; ring
        _ = ((a.divisors.card : ℝ) ^ r / a) *
            ∑ b ∈ Icc 1 (N / a), (b.divisors.card : ℝ) ^ r / b := by rw [mul_sum]
        _ ≤ ((a.divisors.card : ℝ) ^ r / a) * (harmonic (N / a) : ℝ) ^ e :=
          mul_le_mul_of_nonneg_left (h _ (Nat.div_le_self _ _)) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (harmonic_nonneg_S9_m4w8q _) (harmonic_mono_S9_m4w8q (Nat.div_le_self _ _)) e)
          (by positivity)
    _ = (∑ a ∈ Icc 1 N, (a.divisors.card : ℝ) ^ r / a) * (harmonic N : ℝ) ^ e := by
        rw [sum_mul]
    _ ≤ (harmonic N : ℝ) ^ e * (harmonic N : ℝ) ^ e :=
        mul_le_mul_of_nonneg_right (h N le_rfl) (by positivity)
    _ = (harmonic N : ℝ) ^ (2 * e) := by rw [two_mul, pow_add]

private theorem tau_power_reciprocal_S9_m4w8q : ∀ (r N : ℕ),
    ∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ r / n ≤ (harmonic N : ℝ) ^ (2 ^ r) := by
  intro r
  induction r with
  | zero =>
    intro N
    rw [pow_zero, pow_one]
    have h1 : ((harmonic N : ℚ) : ℝ) = ∑ i ∈ Icc 1 N, ((i : ℝ))⁻¹ := by
      rw [harmonic_eq_sum_Icc]; push_cast; rfl
    rw [h1]
    refine le_of_eq (sum_congr rfl fun x _ => ?_)
    simp [one_div]
  | succ r ih =>
    intro N
    have hstep := reciprocal_step_S9_m4w8q N r (2 ^ r) (fun M _ => ih M)
    have h2 : 2 * 2 ^ r = 2 ^ (r + 1) := by ring
    rw [← h2]
    exact hstep

/-! ### The coefficient energy of the product of dyadic blocks -/

/-- The number of tuples in the boxes with product `m` is at most `d(m)^{20}`. -/
private theorem card_pi_filter_le_S9_m4w8q (J : Finset (Fin 20)) (t : Fin 20 → Finset ℕ) (X : ℕ)
    (h1 : ∀ i ∈ J, ∀ n ∈ t i, 1 ≤ n) (h2 : ∀ i ∈ J, ∀ n ∈ t i, n ≤ X) :
    ∀ m ∈ Icc 1 X,
      (((J.pi t).filter (fun p => ∏ x ∈ J.attach, p x x.2 = m)).card : ℝ) ≤
        ((m.divisors.card : ℝ)) ^ 20 := by
  intro m hm
  obtain ⟨hm1, hmX⟩ := mem_Icc.mp hm
  have hm0 : m ≠ 0 := by omega
  have hsub : (J.pi t).filter (fun p => ∏ x ∈ J.attach, p x x.2 = m) ⊆
      J.pi (fun _ : Fin 20 => m.divisors) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
    refine Finset.mem_pi.mpr ?_
    intro i hi
    have hpt : p i hi ∈ t i := Finset.mem_pi.mp hp1 i hi
    have hpi1 : 1 ≤ p i hi := h1 i hi (p i hi) hpt
    have hdvd : p i hi ∣ m := by
      rw [← hp2]
      exact Finset.dvd_prod_of_mem (f := fun x : ↥J => p x.1 x.2) (Finset.mem_attach J ⟨i, hi⟩)
    exact Nat.mem_divisors.mpr ⟨hdvd, hm0⟩
  calc (((J.pi t).filter (fun p => ∏ x ∈ J.attach, p x x.2 = m)).card : ℝ)
      ≤ ((J.pi (fun _ : Fin 20 => m.divisors)).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ = ((m.divisors.card : ℝ)) ^ J.card := by
        rw [card_pi]
        push_cast
        rw [prod_const]
    _ ≤ ((m.divisors.card : ℝ)) ^ 20 := by
        refine pow_le_pow_right₀ ?_ (card_le_univ J)
        have hpos : 0 < m.divisors.card :=
          Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm0⟩
        exact_mod_cast hpos

/-- The energy of the coefficient sequence of the product of dyadic blocks. -/
private theorem energy_S9_m4w8q (J : Finset (Fin 20)) (t : Fin 20 → Finset ℕ) (X : ℕ)
    (h1 : ∀ i ∈ J, ∀ n ∈ t i, 1 ≤ n) (h2 : ∀ i ∈ J, ∀ n ∈ t i, n ≤ X) (hX : 1 ≤ X) :
    ∑ m ∈ Icc 1 X, (((J.pi t).filter (fun p => ∏ x ∈ J.attach, p x x.2 = m)).card : ℝ) ^ 2 / m
      ≤ (harmonic X : ℝ) ^ (2 ^ 40) := by
  calc ∑ m ∈ Icc 1 X,
        (((J.pi t).filter (fun p => ∏ x ∈ J.attach, p x x.2 = m)).card : ℝ) ^ 2 / m
      ≤ ∑ m ∈ Icc 1 X, ((((m.divisors.card : ℝ)) ^ 20) ^ 2) / m := by
        refine sum_le_sum fun m hm => ?_
        have hC := card_pi_filter_le_S9_m4w8q J t X h1 h2 m hm
        have hC0 : (0 : ℝ) ≤
            (((J.pi t).filter (fun p => ∏ x ∈ J.attach, p x x.2 = m)).card : ℝ) := by
          positivity
        have h2' := pow_le_pow_left₀ hC0 hC 2
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.zero_le m
        exact div_le_div_of_nonneg_right h2' hm0
    _ = ∑ m ∈ Icc 1 X, ((m.divisors.card : ℝ)) ^ 40 / m := by
        refine sum_congr rfl fun m _ => ?_
        rw [← pow_mul]
    _ ≤ (harmonic X : ℝ) ^ (2 ^ 40) := tau_power_reciprocal_S9_m4w8q 40 X

/-- `‖a_j(n)‖ ≤ 1 + log X` on the dyadic block of `X`. -/
private theorem aj_norm_le_S9_m4w8q (j n X : ℕ) (hn1 : 1 ≤ n) (hnX : n ≤ X) (hX : 1 ≤ X) :
    ‖aj j n‖ ≤ 1 + Real.log X := by
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlog0 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX)
  have hlogmono : Real.log n ≤ Real.log X := Real.log_le_log hn0 (by exact_mod_cast hnX)
  unfold aj
  split_ifs with hj1 hj10
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hn1))]
    linarith
  · rw [norm_one]; linarith
  · have h := ArithmeticFunction.abs_moebius_le_one (n := n)
    have h2 : |(((ArithmeticFunction.moebius n : ℤ)) : ℝ)| ≤ 1 := by exact_mod_cast h
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    linarith

/-- A product of nonnegative reals each at most `B` is at most `B ^ card`. -/
private theorem prod_le_pow_card_S9_m4w8q {ι : Type*} (s : Finset ι) (f : ι → ℝ) (B : ℝ)
    (h0 : ∀ x ∈ s, 0 ≤ f x) (h1 : ∀ x ∈ s, f x ≤ B) (hB : 0 ≤ B) :
    ∏ x ∈ s, f x ≤ B ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have hfa := h1 a (Finset.mem_insert_self a s)
    have ih' : ∏ x ∈ s, f x ≤ B ^ s.card :=
      ih (fun x hx => h0 x (Finset.mem_insert_of_mem hx))
        (fun x hx => h1 x (Finset.mem_insert_of_mem hx))
    have hp0 : (0 : ℝ) ≤ ∏ x ∈ s, f x :=
      Finset.prod_nonneg (fun x hx => h0 x (Finset.mem_insert_of_mem hx))
    calc f a * ∏ x ∈ s, f x ≤ B * B ^ s.card := mul_le_mul hfa ih' hp0 hB
      _ = B ^ s.card * B := by ring

/-- The weighted coefficient moment of the product of the dyadic blocks: the input (3.13). -/
private theorem coeff_moment_S9_m4w8q (J : Finset (Fin 20)) (t : Fin 20 → Finset ℕ) (X : ℕ)
    (h1 : ∀ i ∈ J, ∀ n ∈ t i, 1 ≤ n) (h2 : ∀ i ∈ J, ∀ n ∈ t i, n ≤ X) (hX : 1 ≤ X)
    (q : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    ∑ m ∈ Icc 1 X,
        ((q : ℝ) * T + m) *
          ‖∑ p ∈ (J.pi t).filter (fun p => ∏ x ∈ J.attach, p x x.2 = m),
              ∏ x ∈ J.attach, aj (x.val.val + 1) (p x x.2)‖ ^ 2 * (m : ℝ) ^ (-2 * (1 / 2 : ℝ))
      ≤ ((q : ℝ) * T + X) * (1 + Real.log X) ^ 40 * (harmonic X : ℝ) ^ (2 ^ 40) := by
  classical
  have h1X : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hbase : (1 : ℝ) ≤ 1 + Real.log X := by
    have := Real.log_nonneg h1X; linarith
  set C : ℕ → ℕ := fun m => ((J.pi t).filter (fun p => ∏ x ∈ J.attach, p x x.2 = m)).card
    with hCdef
  set b : ℕ → ℂ := fun m =>
    ∑ p ∈ (J.pi t).filter (fun p => ∏ x ∈ J.attach, p x x.2 = m),
      ∏ x ∈ J.attach, aj (x.val.val + 1) (p x x.2) with hbdef
  -- the uniform bound on one term of the coefficient sum
  have hterm : ∀ (m : ℕ) (_ : m ∈ Icc 1 X) (p : (a : Fin 20) → a ∈ J → ℕ),
      p ∈ (J.pi t).filter (fun p => ∏ x ∈ J.attach, p x x.2 = m) →
      ‖∏ x ∈ J.attach, aj (x.val.val + 1) (p x x.2)‖ ≤ (1 + Real.log X) ^ 20 := by
    intro m hm p hp
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
    rw [norm_prod]
    have hstep : ∀ x ∈ J.attach, ‖aj (x.val.val + 1) (p x x.2)‖ ≤ 1 + Real.log X := by
      intro x _
      refine aj_norm_le_S9_m4w8q _ _ X ?_ ?_ hX
      · exact h1 x.val x.2 (p x.val x.2) (mem_pi.mp hp1 x.val x.2)
      · exact h2 x.val x.2 (p x.val x.2) (mem_pi.mp hp1 x.val x.2)
    calc ∏ x ∈ J.attach, ‖aj (x.val.val + 1) (p x x.2)‖
          ≤ (1 + Real.log X) ^ J.attach.card :=
          prod_le_pow_card_S9_m4w8q _ _ _ (fun _ _ => norm_nonneg _) hstep (by linarith)
      _ = (1 + Real.log X) ^ J.card := by rw [card_attach]
      _ ≤ (1 + Real.log X) ^ 20 := pow_le_pow_right₀ hbase (card_le_univ J)
  -- the bound on the coefficient sequence
  have hnorm : ∀ m ∈ Icc 1 X, ‖b m‖ ≤ (1 + Real.log X) ^ 20 * (C m : ℝ) := by
    intro m hm
    calc ‖b m‖ = ‖∑ p ∈ (J.pi t).filter (fun p => ∏ x ∈ J.attach, p x x.2 = m),
              ∏ x ∈ J.attach, aj (x.val.val + 1) (p x x.2)‖ := rfl
      _ ≤ ∑ p ∈ (J.pi t).filter (fun p => ∏ x ∈ J.attach, p x x.2 = m),
            ‖∏ x ∈ J.attach, aj (x.val.val + 1) (p x x.2)‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ (J.pi t).filter (fun p => ∏ x ∈ J.attach, p x x.2 = m), (1 + Real.log X) ^ 20 :=
          sum_le_sum (fun p hp => hterm m hm p hp)
      _ = (C m : ℝ) * (1 + Real.log X) ^ 20 := by
          rw [sum_const, nsmul_eq_mul]
      _ = (1 + Real.log X) ^ 20 * (C m : ℝ) := by ring
  -- square it
  have hsq : ∀ m ∈ Icc 1 X, ‖b m‖ ^ 2 ≤ (1 + Real.log X) ^ 40 * (C m : ℝ) ^ 2 := by
    intro m hm
    refine (pow_le_pow_left₀ (norm_nonneg _) (hnorm m hm) 2).trans_eq ?_
    rw [mul_pow, ← pow_mul]
  -- turn the `rpow` weight into `1 / m`
  have hrpow : ∀ m ∈ Icc 1 X, (m : ℝ) ^ (-2 * (1 / 2 : ℝ)) = 1 / (m : ℝ) := by
    intro m hm
    have h1 : -2 * (1 / 2 : ℝ) = -1 := by norm_num
    rw [h1, Real.rpow_neg_one, one_div]
  rw [sum_congr rfl (fun m hm => by rw [hrpow m hm])]
  -- step A: the reciprocal weighted moment
  have hA : ∑ m ∈ Icc 1 X, ‖b m‖ ^ 2 * (1 / (m : ℝ))
      ≤ (1 + Real.log X) ^ 40 * (harmonic X : ℝ) ^ (2 ^ 40) := by
    have hpt : ∀ m ∈ Icc 1 X, ‖b m‖ ^ 2 * (1 / (m : ℝ))
        ≤ (1 + Real.log X) ^ 40 * ((C m : ℝ) ^ 2 / m) := by
      intro m hm
      obtain ⟨hm1, _⟩ := mem_Icc.mp hm
      have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      calc ‖b m‖ ^ 2 * (1 / (m : ℝ))
          = ‖b m‖ ^ 2 / (m : ℝ) := by ring
        _ ≤ ((1 + Real.log X) ^ 40 * (C m : ℝ) ^ 2) / (m : ℝ) :=
            div_le_div_of_nonneg_right (hsq m hm) hm0.le
        _ = (1 + Real.log X) ^ 40 * ((C m : ℝ) ^ 2 / m) := by ring
    refine (sum_le_sum hpt).trans ?_
    rw [← mul_sum]
    simp only [hCdef]
    exact mul_le_mul_of_nonneg_left (energy_S9_m4w8q J t X h1 h2 hX) (by positivity)
  -- step B: the unweighted moment, from `m ≤ X`
  have hB : ∑ m ∈ Icc 1 X, ‖b m‖ ^ 2 ≤ (X : ℝ) * ∑ m ∈ Icc 1 X, ‖b m‖ ^ 2 * (1 / (m : ℝ)) := by
    rw [mul_sum]
    refine sum_le_sum fun m hm => ?_
    obtain ⟨hm1, hmX⟩ := mem_Icc.mp hm
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hXm : (m : ℝ) ≤ (X : ℝ) := by exact_mod_cast hmX
    have hbb : (0 : ℝ) ≤ ‖b m‖ ^ 2 := by positivity
    calc ‖b m‖ ^ 2 = (m : ℝ) * (‖b m‖ ^ 2 * (1 / (m : ℝ))) := by field_simp
      _ ≤ (X : ℝ) * (‖b m‖ ^ 2 * (1 / (m : ℝ))) := by
          refine mul_le_mul_of_nonneg_right hXm ?_
          positivity
  -- assemble
  have hsplit : ∑ m ∈ Icc 1 X, ((q : ℝ) * T + m) * ‖b m‖ ^ 2 * (1 / (m : ℝ))
      = (q : ℝ) * T * (∑ m ∈ Icc 1 X, ‖b m‖ ^ 2 * (1 / (m : ℝ))) +
        ∑ m ∈ Icc 1 X, ‖b m‖ ^ 2 := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun m hm => ?_
    obtain ⟨hm1, _⟩ := mem_Icc.mp hm
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    field_simp
  rw [hsplit]
  have hqT : (0 : ℝ) ≤ (q : ℝ) * T := by positivity
  have hP : (0 : ℝ) ≤ ∑ m ∈ Icc 1 X, ‖b m‖ ^ 2 * (1 / (m : ℝ)) :=
    sum_nonneg (fun m _ => by positivity)
  have hA' : (q : ℝ) * T * (∑ m ∈ Icc 1 X, ‖b m‖ ^ 2 * (1 / (m : ℝ)))
      ≤ (q : ℝ) * T * ((1 + Real.log X) ^ 40 * (harmonic X : ℝ) ^ (2 ^ 40)) :=
    mul_le_mul_of_nonneg_left hA hqT
  have hB' : ∑ m ∈ Icc 1 X, ‖b m‖ ^ 2
      ≤ (X : ℝ) * ((1 + Real.log X) ^ 40 * (harmonic X : ℝ) ^ (2 ^ 40)) :=
    hB.trans (mul_le_mul_of_nonneg_left hA (by positivity))
  have hfin := add_le_add hA' hB'
  calc (q : ℝ) * T * (∑ m ∈ Icc 1 X, ‖b m‖ ^ 2 * (1 / (m : ℝ))) +
        ∑ m ∈ Icc 1 X, ‖b m‖ ^ 2
      ≤ (q : ℝ) * T * ((1 + Real.log X) ^ 40 * (harmonic X : ℝ) ^ (2 ^ 40)) +
        (X : ℝ) * ((1 + Real.log X) ^ 40 * (harmonic X : ℝ) ^ (2 ^ 40)) := hfin
    _ = ((q : ℝ) * T + X) * (1 + Real.log X) ^ 40 * (harmonic X : ℝ) ^ (2 ^ 40) := by ring


/-! ### Expansion of the product of the dyadic blocks as one Dirichlet polynomial -/

/-- `(Π f_i)^z = Π f_i^z` for natural numbers `f_i`. -/
private theorem natCast_prod_cpow_S9_m4w8q {ι : Type*} (s : Finset ι) (f : ι → ℕ) (z : ℂ) :
    ((∏ i ∈ s, f i : ℕ) : ℂ) ^ z = ∏ i ∈ s, ((f i : ℕ) : ℂ) ^ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow, ih]

/-- The members of `I_j = (N_j, 2N_j]` are `1 ≤ n ≤ ⌊2N_j⌋₊`. -/
private theorem mem_dyad_bounds_S9_m4w8q {x : ℝ} {n : ℕ} (h : n ∈ dyad x) :
    1 ≤ n ∧ n ≤ ⌊2 * x⌋₊ := by
  simp only [dyad, Finset.mem_filter, Finset.mem_Icc] at h
  exact h.1

/-- A product of finite Dirichlet series with character `χ` over positive integers `n ≤ B_i`
is the Dirichlet series over `1 ≤ m ≤ Π B_i` with the convolved coefficients. -/
private theorem prod_dirpoly_S9_m4w8q {ι : Type*} [DecidableEq ι] {q : ℕ} (s : Finset ι)
    (t : ι → Finset ℕ) (B : ι → ℕ) (ht : ∀ i, ∀ n ∈ t i, 1 ≤ n ∧ n ≤ B i) (c : ι → ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (z : ℂ) :
    ∏ i ∈ s, ∑ n ∈ t i, c i n * χ n * (n : ℂ) ^ (-z)
      = ∑ m ∈ Finset.Icc 1 (∏ i ∈ s, B i),
          (∑ p ∈ (s.pi t).filter (fun p => ∏ x ∈ s.attach, p x x.2 = m),
            ∏ x ∈ s.attach, c x (p x x.2)) * χ m * (m : ℂ) ^ (-z) := by
  classical
  rw [Finset.prod_sum]
  have hmap : ∀ p ∈ s.pi t, (∏ x ∈ s.attach, p x x.2) ∈ Finset.Icc 1 (∏ i ∈ s, B i) := by
    intro p hp
    rw [Finset.mem_pi] at hp
    rw [Finset.mem_Icc]
    constructor
    · exact Finset.one_le_prod' (fun x _ => (ht x (p x x.2) (hp x x.2)).1)
    · rw [← Finset.prod_attach s B]
      exact Finset.prod_le_prod' (fun x _ => (ht x (p x x.2) (hp x x.2)).2)
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hpm := (Finset.mem_filter.mp hp).2
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← hpm, natCast_prod_cpow_S9_m4w8q,
    Nat.cast_prod, map_prod]

/-- `(T₂, 2T₂]` as an interval of length `|T₂|` starting at `min T₂ (2T₂)`. -/
private theorem uIoc_eq_312_S9_m4w8q (T2 : ℝ) :
    Set.uIoc T2 (2 * T2) = Set.Ioc (min T2 (2 * T2)) (min T2 (2 * T2) + |T2|) := by
  rcases le_total 0 T2 with h | h
  · rw [Set.uIoc_of_le (by linarith), abs_of_nonneg h, min_eq_left (by linarith)]
    congr 1; ring
  · rw [Set.uIoc_of_ge (by linarith), abs_of_nonpos h, min_eq_right (by linarith)]
    congr 1; ring

/-- Monotone products of nonnegative reals. -/
private theorem prod_le_prod_S9_m4w8q {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ x ∈ s, 0 ≤ f x) (h : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := h a (Finset.mem_insert_self a s)
    have hf0 := h0 a (Finset.mem_insert_self a s)
    have ih' : ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x :=
      ih (fun x hx => h0 x (Finset.mem_insert_of_mem hx))
        (fun x hx => h x (Finset.mem_insert_of_mem hx))
    have hp0 : (0 : ℝ) ≤ ∏ x ∈ s, f x :=
      Finset.prod_nonneg (fun x hx => h0 x (Finset.mem_insert_of_mem hx))
    exact mul_le_mul hfa ih' hp0 (le_trans hf0 hfa)

/-- A product of reals each at least `c ≥ 0` is at least `c ^ card`. -/
private theorem prod_ge_pow_card_S9_m4w8q {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ)
    (h : ∀ x ∈ s, c ≤ f x) (hc : 0 ≤ c) :
    c ^ s.card ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have hfa := h a (Finset.mem_insert_self a s)
    have ih' : c ^ s.card ≤ ∏ x ∈ s, f x :=
      ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    have hp0 : (0 : ℝ) ≤ c ^ s.card := by positivity
    calc c ^ s.card * c = c * c ^ s.card := by ring
      _ ≤ f a * ∏ x ∈ s, f x := mul_le_mul hfa ih' hp0 (le_trans hc hfa)

/-- LEAF, proved from the cited mean value theorem `zhan_lemma6_leaf` (Lemma 6 of the paper) and
the divisor moment (3.13) of `coeff_moment_S9_m4w8q`: page 268, second and third lines of the proof of
Proposition 3, run over `[T₂, 2T₂]` as page 269 says. -/
theorem mv_FJ_312_leaf_S9_m4w8q : ∃ c7 : ℝ, 0 ≤ c7 ∧ ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (J : Finset (Fin 20)) (T2 : ℝ),
      N₀ ≤ N → Cond35 N Nv → 1 ≤ |T2| →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in Set.uIoc T2 (2 * T2),
            ‖∏ j ∈ J, fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2
        ≤ K * ((q : ℝ) * |T2| + ∏ j ∈ J, Nv j) * Real.log N ^ c7 := by
  obtain ⟨K6, h6⟩ := zhan_lemma6_leaf
  classical
  refine ⟨((40 + 2 ^ 40 : ℕ) : ℝ), by exact_mod_cast Nat.zero_le (40 + 2 ^ 40),
    max K6 0 * 2 ^ 20 * (64 : ℝ) ^ (40 + 2 ^ 40 : ℕ), 3, ?_⟩
  intro N q _ Nv J T2 hN hC hT
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  set L : ℝ := Real.log N with hLdef
  have hL : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hNpos]
    have := Real.exp_one_lt_d9
    linarith
  set B : Fin 20 → ℕ := fun j => ⌊2 * Nv j⌋₊ with hBdef
  set t : Fin 20 → Finset ℕ := fun j => dyad (Nv j) with htdef
  set X : ℕ := ∏ j ∈ J, B j with hXdef
  set M : ℝ := ∏ j ∈ J, Nv j with hMdef
  set b : ℕ → ℂ := fun m => ∑ p ∈ (J.pi t).filter (fun p => ∏ x ∈ J.attach, p x x.2 = m),
      ∏ x ∈ J.attach, aj (x.val.val + 1) (p x x.2) with hbdef
  have hB1 : ∀ j ∈ J, 1 ≤ B j := by
    intro j _
    have h2 : ((1 : ℕ) : ℝ) ≤ 2 * Nv j := by
      push_cast
      have := hC.1 j
      linarith
    exact Nat.le_floor h2
  have hX1 : 1 ≤ X := by rw [hXdef]; exact Finset.one_le_prod' hB1
  have hMpos : (0 : ℝ) < M := by
    rw [hMdef]
    exact Finset.prod_pos (fun j _ => by have := hC.1 j; linarith)
  -- `M ≤ 2^20 N`
  have hMN : M ≤ 2 ^ 20 * (N : ℝ) := by
    have hprod := Finset.prod_mul_prod_compl J Nv
    have htot : M * ∏ j ∈ Jᶜ, Nv j ≤ (N : ℝ) := by
      rw [hMdef, hprod]
      exact hC.2.2.1
    have hc1 : (1 / 2 : ℝ) ^ 20 ≤ ∏ j ∈ Jᶜ, Nv j := by
      refine le_trans ?_ (prod_ge_pow_card_S9_m4w8q (Jᶜ) Nv (1 / 2) (fun j _ => hC.1 j) (by norm_num))
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (card_le_univ (Jᶜ))
    have hM1 : M * (1 / 2 : ℝ) ^ 20 ≤ (N : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hc1 hMpos.le) htot
    have hid : (1 / 2 : ℝ) ^ 20 * 2 ^ 20 = 1 := by norm_num
    calc M = M * ((1 / 2 : ℝ) ^ 20 * 2 ^ 20) := by rw [hid, mul_one]
      _ = M * (1 / 2 : ℝ) ^ 20 * 2 ^ 20 := by ring
      _ ≤ (N : ℝ) * 2 ^ 20 := mul_le_mul_of_nonneg_right hM1 (by positivity)
      _ = 2 ^ 20 * (N : ℝ) := by ring
  have hbox1 : ∀ i ∈ J, ∀ n ∈ t i, 1 ≤ n := fun i _ n hn => (mem_dyad_bounds_S9_m4w8q hn).1
  have hbox2 : ∀ i ∈ J, ∀ n ∈ t i, n ≤ X := by
    intro i hi n hn
    rw [hXdef]
    exact le_trans (mem_dyad_bounds_S9_m4w8q hn).2 (Finset.single_le_prod' hB1 hi)
  -- the Dirichlet polynomial identity
  have hrep : ∀ (χ : DirichletCharacter ℂ q) (s : ℂ),
      ∏ j ∈ J, fj (j.val + 1) (Nv j) χ s = ∑ m ∈ Icc 1 X, b m * χ m * (m : ℂ) ^ (-s) := by
    intro χ s
    rw [hXdef, hbdef]
    unfold fj
    exact prod_dirpoly_S9_m4w8q J t B (fun j n hn => mem_dyad_bounds_S9_m4w8q hn)
      (fun j n => aj (j.val + 1) n) χ s
  -- the integrands
  set g : DirichletCharacter ℂ q → ℝ → ℝ := fun χ u =>
    ‖∏ j ∈ J, fj (j.val + 1) (Nv j) χ (1 / 2 + u * Complex.I)‖ ^ 2 with hgdef
  set G : DirichletCharacter ℂ q → ℝ → ℝ := fun χ u =>
    ‖∑ m ∈ Icc 1 X, b m * χ m * (m : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + u * Complex.I))‖ ^ 2
      with hGdef
  have hgc : ∀ χ, Continuous (g χ) := fun χ => (prodFJ_continuous_312_S9_m4w8q Nv J χ).norm.pow 2
  have hg0 : ∀ χ u, 0 ≤ g χ u := fun χ u => by positivity
  have hgr : ∀ χ u, g χ u = G χ u := by
    intro χ u
    simp only [hgdef, hGdef]
    rw [hrep χ (1 / 2 + (u : ℂ) * Complex.I)]
    push_cast
    rfl
  -- the mean value theorem of Lemma 6
  set U : ℝ := min T2 (2 * T2) with hUdef
  set S : ℝ := ∑ m ∈ Icc 1 X,
      ((q : ℝ) * |T2| + m) * ‖b m‖ ^ 2 * (m : ℝ) ^ (-2 * (1 / 2 : ℝ)) with hSdef
  have hmv := h6 q 0 X b |T2| U (1 / 2) hT
  have hmv' : ∫ u in U..(U + |T2|), ∑ χ : DirichletCharacter ℂ q, G χ u ≤ K6 * S := by
    have h := hmv
    simp only [Nat.zero_add] at h
    exact h
  -- the coefficient moment (3.13)
  have hmom := coeff_moment_S9_m4w8q J t X hbox1 hbox2 hX1 q |T2| (abs_nonneg T2)
  have hUT : U ≤ U + |T2| := by have := abs_nonneg T2; linarith
  have hchain : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ u in Set.uIoc T2 (2 * T2), g χ u
      ≤ max K6 0 * (((q : ℝ) * |T2| + (X : ℝ)) * (1 + Real.log X) ^ 40 *
          (harmonic X : ℝ) ^ (2 ^ 40)) := by
    have hstep1 : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ u in Set.uIoc T2 (2 * T2), g χ u
        = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ u in U..(U + |T2|), g χ u := by
      refine Finset.sum_congr rfl (fun χ _ => ?_)
      rw [intervalIntegral.integral_of_le hUT, hUdef, uIoc_eq_312_S9_m4w8q]
    rw [hstep1]
    have hA : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ u in U..(U + |T2|), g χ u
        ≤ ∫ u in U..(U + |T2|), ∑ χ : DirichletCharacter ℂ q, g χ u := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun χ _ _ => intervalIntegral.integral_nonneg hUT (fun u _ => hg0 χ u))) ?_
      exact le_of_eq (intervalIntegral.integral_finset_sum
        (fun χ _ => (hgc χ).intervalIntegrable _ _)).symm
    have hB' : ∫ u in U..(U + |T2|), ∑ χ : DirichletCharacter ℂ q, g χ u
        = ∫ u in U..(U + |T2|), ∑ χ : DirichletCharacter ℂ q, G χ u := by
      congr 1
      funext u
      exact Finset.sum_congr rfl (fun χ _ => hgr χ u)
    have hC' : ∫ u in U..(U + |T2|), ∑ χ : DirichletCharacter ℂ q, G χ u ≤ K6 * S := hmv'
    have hD : K6 * S ≤ max K6 0 * (((q : ℝ) * |T2| + (X : ℝ)) * (1 + Real.log X) ^ 40 *
        (harmonic X : ℝ) ^ (2 ^ 40)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hmom (le_max_right K6 0))
      rcases le_total 0 K6 with h | h
      · rw [max_eq_left h]
      · have hS0 : (0 : ℝ) ≤ S := by
          rw [hSdef]
          exact Finset.sum_nonneg (fun m _ => by positivity)
        have : K6 * S ≤ 0 := by nlinarith
        exact le_trans this (by positivity)
    exact le_trans hA (le_trans (le_of_eq hB') (le_trans hC' hD))
  -- the constant arithmetic
  have hXM : (X : ℝ) ≤ 2 ^ 20 * M := by
    rw [hXdef, hMdef, Nat.cast_prod]
    have hstep : ∏ j ∈ J, ((B j : ℕ) : ℝ) ≤ ∏ j ∈ J, (2 * Nv j) := by
      refine prod_le_prod_S9_m4w8q _ _ _ (fun j _ => by positivity) (fun j _ => ?_)
      rw [hBdef]
      exact Nat.floor_le (mul_nonneg (by norm_num) (by have := hC.1 j; linarith))
    have h2 : ∏ j ∈ J, (2 * Nv j) = (2 : ℝ) ^ J.card * M := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    refine le_trans hstep ?_
    rw [h2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (card_le_univ J)) hMpos.le
  have hlogX : 1 + Real.log X ≤ 64 * L := by
    have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
    have h1 : Real.log X ≤ Real.log (2 ^ 40 * (N : ℝ)) := by
      refine Real.log_le_log hX0 ?_
      refine le_trans hXM ?_
      refine le_trans (mul_le_mul_of_nonneg_left hMN (by norm_num)) ?_
      have : (2 : ℝ) ^ 20 * (2 ^ 20 * (N : ℝ)) = 2 ^ 40 * (N : ℝ) := by ring
      rw [← this]
    have h2 : Real.log (2 ^ 40 * (N : ℝ)) = 40 * Real.log 2 + L := by
      rw [Real.log_mul (by positivity) hNpos.ne', Real.log_pow]
      push_cast
      ring
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    linarith
  have hharm0 : (0 : ℝ) ≤ (harmonic X : ℝ) := harmonic_nonneg_S9_m4w8q X
  have hharm : (harmonic X : ℝ) ≤ 1 + Real.log X := harmonic_le_one_add_log X
  have hQ : (0 : ℝ) ≤ (q : ℝ) * |T2| := by positivity
  have e1 : (q : ℝ) * |T2| + (X : ℝ) ≤ (q : ℝ) * |T2| + 2 ^ 20 * M := by linarith
  have e2 : (1 + Real.log X) ^ 40 ≤ (64 * L) ^ 40 :=
    pow_le_pow_left₀ (by linarith) hlogX 40
  have e3 : (harmonic X : ℝ) ^ (2 ^ 40) ≤ (64 * L) ^ (2 ^ 40) :=
    pow_le_pow_left₀ hharm0 (le_trans hharm hlogX) (2 ^ 40)
  have e4 : ((q : ℝ) * |T2| + 2 ^ 20 * M) ≤ 2 ^ 20 * ((q : ℝ) * |T2| + M) := by
    have h2 : (1 : ℝ) ≤ 2 ^ 20 := by norm_num
    nlinarith [mul_nonneg hQ (by norm_num : (0 : ℝ) ≤ 2 ^ 20 - 1), hMpos]
  have hS1 : (0 : ℝ) ≤ (1 + Real.log X) ^ 40 := by positivity
  have hS2 : (0 : ℝ) ≤ (harmonic X : ℝ) ^ (2 ^ 40) := by positivity
  have hS3 : (0 : ℝ) ≤ (64 * L) ^ 40 := by positivity
  have hS4 : (0 : ℝ) ≤ (64 * L) ^ (2 ^ 40) := by positivity
  have f1 : ((q : ℝ) * |T2| + (X : ℝ)) * (1 + Real.log X) ^ 40 * (harmonic X : ℝ) ^ (2 ^ 40)
      ≤ ((q : ℝ) * |T2| + 2 ^ 20 * M) * (64 * L) ^ 40 * (64 * L) ^ (2 ^ 40) :=
    mul_le_mul (mul_le_mul e1 e2 hS1 (by positivity)) e3 hS2 (by positivity)
  have hpow : (64 * L) ^ 40 * (64 * L) ^ (2 ^ 40 : ℕ)
      = (64 : ℝ) ^ (40 + 2 ^ 40 : ℕ) * L ^ (40 + 2 ^ 40 : ℕ) := by
    rw [← pow_add, mul_pow]
  have f2 : ((q : ℝ) * |T2| + 2 ^ 20 * M) * (64 * L) ^ 40 * (64 * L) ^ (2 ^ 40)
      = ((q : ℝ) * |T2| + 2 ^ 20 * M) * ((64 : ℝ) ^ (40 + 2 ^ 40 : ℕ) *
          L ^ (40 + 2 ^ 40 : ℕ)) := by
    rw [mul_assoc, hpow]
  refine le_trans hchain ?_
  refine le_trans (mul_le_mul_of_nonneg_left f1 (le_max_right K6 0)) ?_
  rw [f2]
  have g1 : ((q : ℝ) * |T2| + 2 ^ 20 * M) * ((64 : ℝ) ^ (40 + 2 ^ 40 : ℕ) *
        L ^ (40 + 2 ^ 40 : ℕ))
      ≤ (2 ^ 20 * ((q : ℝ) * |T2| + M)) * ((64 : ℝ) ^ (40 + 2 ^ 40 : ℕ) *
        L ^ (40 + 2 ^ 40 : ℕ)) := by
    refine mul_le_mul_of_nonneg_right e4 ?_
    positivity
  refine le_trans (mul_le_mul_of_nonneg_left g1 (le_max_right K6 0)) ?_
  rw [Real.rpow_natCast]
  simp only [hLdef]
  exact le_of_eq (by ring)


/-- PROVED, page 268 last two lines, read for (3.12): with `a = q T`, `T ≥ N/A`,
`M₁, M₂ ≤ A L^{-c₆}` and `M₁ M₂ ≤ N`,
`(a + M₁)(a + M₂) ≤ 4 q N (T A / N)² L^{-E}` once `c₁, c₂, c₆ ≥ E`. -/
theorem prop3_312_arith_S9_m4w8q {N : ℕ} {A q L E c1 c2 c6 M1 M2 T : ℝ} (hL : 1 ≤ L) (hA : 0 < A)
    (hN : 0 < (N : ℝ)) (hq0 : 0 < q) (hc1 : E ≤ c1) (hc2 : E ≤ c2) (hc6 : E ≤ c6)
    (hq1 : L ^ c2 ≤ q) (hq2 : q ≤ A ^ 2 / N * L ^ (-c1)) (hT : N / A ≤ T)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hM1A : M1 ≤ A * L ^ (-c6)) (hM2A : M2 ≤ A * L ^ (-c6))
    (hMM : M1 * M2 ≤ N) :
    (q * T + M1) * (q * T + M2) ≤ 4 * (q * N) * (T * A / N) ^ 2 * L ^ (-E) := by
  have hL0 : 0 < L := by linarith
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have e1 : L ^ (-c1) ≤ L ^ (-E) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have e6 : L ^ (-c6) ≤ L ^ (-E) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have e2 : L ^ (-E) * L ^ c2 ≥ 1 := by
    rw [← Real.rpow_add hL0]
    exact Real.one_le_rpow hL (by linarith)
  have hE0 : 0 < L ^ (-E) := Real.rpow_pos_of_pos hL0 _
  have hR : (q * N) * (T * A / N) ^ 2 = q * T ^ 2 * A ^ 2 / N := by field_simp
  have hTA : (N : ℝ) ≤ T * A := by rw [div_le_iff₀ hA] at hT; linarith
  have hTA1 : 1 ≤ T * A / N := by rw [le_div_iff₀ hN]; linarith
  -- (qT)² ≤ R L^{-E}
  have t1 : (q * T) * (q * T) ≤ (q * N) * (T * A / N) ^ 2 * L ^ (-E) := by
    rw [hR]
    have h := mul_le_mul_of_nonneg_right hq2 (by positivity : (0 : ℝ) ≤ q * T ^ 2)
    have h' : A ^ 2 / N * L ^ (-c1) * (q * T ^ 2) = q * T ^ 2 * A ^ 2 / N * L ^ (-c1) := by
      ring
    rw [h'] at h
    calc (q * T) * (q * T) = q * (q * T ^ 2) := by ring
      _ ≤ q * T ^ 2 * A ^ 2 / N * L ^ (-c1) := h
      _ ≤ q * T ^ 2 * A ^ 2 / N * L ^ (-E) := mul_le_mul_of_nonneg_left e1 (by positivity)
  have tM : ∀ M : ℝ, 0 ≤ M → M ≤ A * L ^ (-c6) →
      q * T * M ≤ (q * N) * (T * A / N) ^ 2 * L ^ (-E) := by
    intro M hM hMA
    rw [hR]
    calc q * T * M ≤ q * T * (A * L ^ (-c6)) := mul_le_mul_of_nonneg_left hMA (by positivity)
      _ ≤ q * T * A * L ^ (-E) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left e6 (by positivity)
      _ = q * T * A * 1 * L ^ (-E) := by ring
      _ ≤ q * T * A * (T * A / N) * L ^ (-E) := by gcongr
      _ = q * T ^ 2 * A ^ 2 / N * L ^ (-E) := by ring
  have t3 : M1 * M2 ≤ (q * N) * (T * A / N) ^ 2 * L ^ (-E) := by
    have hsq : 1 ≤ (T * A / N) ^ 2 := one_le_pow₀ hTA1
    calc M1 * M2 ≤ N := hMM
      _ ≤ N * (L ^ (-E) * L ^ c2) := le_mul_of_one_le_right hN.le e2
      _ ≤ N * (L ^ (-E) * q) := by gcongr
      _ = (q * N) * 1 * L ^ (-E) := by ring
      _ ≤ (q * N) * (T * A / N) ^ 2 * L ^ (-E) := by gcongr
  have := tM M1 hM1 hM1A
  have := tM M2 hM2 hM2A
  nlinarith

/-- PROVED: `T₀ = 4π (|λ| N + N A⁻¹) ≥ N A⁻¹ ≥ 1` for `0 < A ≤ N`, page 265. -/
theorem T0cut_ge_H_S9_m4w8q {N : ℕ} {A lam : ℝ} (hA : 0 < A) (hN : 0 ≤ (N : ℝ)) :
    (N : ℝ) / A ≤ T0cut N A lam := by
  unfold T0cut
  have h1 : 0 ≤ |lam| * N := by positivity
  have h2 : 0 ≤ (N : ℝ) / A := by positivity
  nlinarith [Real.pi_gt_three]

/-- PROVED: the target of (3.12) written as `(qN)^{1/2} (|T₂| A / N) L^{-B-c₀}`. -/
theorem eq312_rhs_S9_m4w8q {N : ℕ} {q A T L e : ℝ} (hN : 0 < (N : ℝ)) (hq : 0 ≤ q) :
    (q / N) ^ (1 / 2 : ℝ) * A * T * L ^ e = (q * N) ^ (1 / 2 : ℝ) * (T * A / N) * L ^ e := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have h : q * N = q / N * (N : ℝ) ^ 2 := by field_simp
  rw [h, Real.sqrt_mul (by positivity), Real.sqrt_sq hN.le]
  field_simp

/-- PROVED from the two LEAFs: Proposition 3 for (3.12), `(∀ B : ℝ, 0 < B → ∀ c0 : ℝ, 0 < c0 → ∀ ε : ℝ, 0 < ε → ∃ c6m : ℝ, ∀ c6 ≥ c6m, ∃ c1m : ℝ,
    ∀ c1 ≥ c1m, ∃ c2m : ℝ, ∀ c2 ≥ c2m, ∃ c3 : ℝ, 0 < c3 ∧ ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (T2 : ℝ), N₀ ≤ N →
      Hyp2 c1 c2 c3 N A lam q → Cond35 N Nv → T0cut N A lam ≤ |T2| →
      |T2| ≤ 2 * Tcut q N A lam ε →
      ∀ J1 : Finset (Fin 20), ∏ j ∈ J1, Nv j ≤ A * Real.log N ^ (-c6) →
      ∏ j ∈ J1ᶜ, Nv j ≤ A * Real.log N ^ (-c6) →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in Set.uIoc T2 (2 * T2), ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖
        ≤ K * ((q : ℝ) / N) ^ (1 / 2 : ℝ) * A * |T2| * Real.log N ^ (-B - c0))`. Constants:
`E = 2 (B + c₀ + c₇)`, `c₆, c₁, c₂ ≥ E`, `c₃ = 1`, `K = 2 max(K₆, 0)`, `N₀ = max(N₀', 3)`. -/
theorem prop3_312_of_leaves_S9_m4w8q : (∀ B : ℝ, 0 < B → ∀ c0 : ℝ, 0 < c0 → ∀ ε : ℝ, 0 < ε → ∃ c6m : ℝ, ∀ c6 ≥ c6m, ∃ c1m : ℝ,
    ∀ c1 ≥ c1m, ∃ c2m : ℝ, ∀ c2 ≥ c2m, ∃ c3 : ℝ, 0 < c3 ∧ ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (T2 : ℝ), N₀ ≤ N →
      Hyp2 c1 c2 c3 N A lam q → Cond35 N Nv → T0cut N A lam ≤ |T2| →
      |T2| ≤ 2 * Tcut q N A lam ε →
      ∀ J1 : Finset (Fin 20), ∏ j ∈ J1, Nv j ≤ A * Real.log N ^ (-c6) →
      ∏ j ∈ J1ᶜ, Nv j ≤ A * Real.log N ^ (-c6) →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in Set.uIoc T2 (2 * T2), ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖
        ≤ K * ((q : ℝ) / N) ^ (1 / 2 : ℝ) * A * |T2| * Real.log N ^ (-B - c0)) := by
  intro B _ c0 _ ε _
  obtain ⟨c7, hc7, KB, N0B, hMV⟩ := mv_FJ_312_leaf_S9_m4w8q
  set E : ℝ := 2 * (B + c0 + c7) with hEdef
  refine ⟨E, fun c6 hc6 => ⟨E, fun c1 hc1 => ⟨E, fun c2 hc2 => ⟨1, one_pos,
    2 * max KB 0, max N0B 3, ?_⟩⟩⟩⟩
  intro N A lam q _ Nv T2 hN0 hH hC hT0 _ J1 hJ1 hJ2
  have hN3 : (3 : ℝ) ≤ N := le_trans (le_max_right _ _) hN0
  have hNB : N0B ≤ N := le_trans (le_max_left _ _) hN0
  set L := Real.log N with hLdef
  have hL : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hL0 : 0 < L := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  obtain ⟨hA1, hA2, _, hq1, hq3, _⟩ := hH
  have hA : 0 < A := lt_of_lt_of_le (by positivity) hA1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have hHge : 1 ≤ (N : ℝ) / A := by
    rw [le_div_iff₀ hA, one_mul]
    calc A ≤ (N : ℝ) ^ (2 / 3 : ℝ) := hA2
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = N := Real.rpow_one _
  have hTH : (N : ℝ) / A ≤ |T2| := le_trans (T0cut_ge_H_S9_m4w8q hA hNpos.le) hT0
  have hT1 : 1 ≤ |T2| := le_trans hHge hTH
  have hpos : ∀ J : Finset (Fin 20), 0 ≤ ∏ j ∈ J, Nv j :=
    fun J => Finset.prod_nonneg (fun j _ => le_trans (by norm_num) (hC.1 j))
  have hMM : (∏ j ∈ J1, Nv j) * ∏ j ∈ J1ᶜ, Nv j ≤ N := by
    rw [Finset.prod_mul_prod_compl]; exact hC.2.2.1
  have h1 := hMV N q Nv J1 T2 hNB hC hT1
  have h2 := hMV N q Nv J1ᶜ T2 hNB hC hT1
  have hcs := cauchy_312_leaf_S9_m4w8q Nv q J1 T2
  set K' := max KB 0 with hK'
  have hK'0 : 0 ≤ K' := le_max_right _ _
  set M1 := ∏ j ∈ J1, Nv j
  set M2 := ∏ j ∈ J1ᶜ, Nv j
  have hLc7 : 0 ≤ L ^ c7 := (Real.rpow_pos_of_pos hL0 _).le
  have b1 : KB * ((q : ℝ) * |T2| + M1) * L ^ c7 ≤ K' * ((q : ℝ) * |T2| + M1) * L ^ c7 := by
    gcongr
    · have := hpos J1; positivity
    · exact le_max_left _ _
  have b2 : KB * ((q : ℝ) * |T2| + M2) * L ^ c7 ≤ K' * ((q : ℝ) * |T2| + M2) * L ^ c7 := by
    gcongr
    · have := hpos J1ᶜ; positivity
    · exact le_max_left _ _
  have har := prop3_312_arith_S9_m4w8q (N := N) (q := (q : ℝ)) (L := L) (E := E) (T := |T2|) hL hA
    hNpos hq0 hc1 hc2 hc6 hq1 hq3 hTH (hpos J1) (hpos J1ᶜ) hJ1 hJ2 hMM
  have hX1 : 0 ≤ (q : ℝ) * |T2| + M1 := by have := hpos J1; positivity
  have hX2 : 0 ≤ (q : ℝ) * |T2| + M2 := by have := hpos J1ᶜ; positivity
  have hW : 0 ≤ |T2| * A / N := by positivity
  rw [show ∀ x : ℝ, 2 * max KB 0 * x * A * |T2| * L ^ (-B - c0)
      = 2 * max KB 0 * (x * A * |T2| * L ^ (-B - c0)) from fun x => by ring,
    eq312_rhs_S9_m4w8q hNpos hq0.le]
  refine le_trans hcs ?_
  calc _ ≤ Real.sqrt (K' * ((q : ℝ) * |T2| + M1) * L ^ c7) *
        Real.sqrt (K' * ((q : ℝ) * |T2| + M2) * L ^ c7) := by
        gcongr
        · exact le_trans h1 b1
        · exact le_trans h2 b2
    _ = Real.sqrt ((K' * L ^ c7) ^ 2 *
          (((q : ℝ) * |T2| + M1) * ((q : ℝ) * |T2| + M2))) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1; ring
    _ = K' * L ^ c7 * Real.sqrt (((q : ℝ) * |T2| + M1) * ((q : ℝ) * |T2| + M2)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    _ ≤ K' * L ^ c7 * Real.sqrt (4 * ((q : ℝ) * N) * (|T2| * A / N) ^ 2 * L ^ (-E)) := by
        gcongr
    _ = 2 * K' * (((q : ℝ) * N) ^ (1 / 2 : ℝ) * (|T2| * A / N) * L ^ (-B - c0)) := by
        have hqN : (0 : ℝ) ≤ (q : ℝ) * N := by positivity
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by norm_num), Real.sqrt_sq hW,
          show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
          Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le]
        have : L ^ c7 * L ^ (-E * (1 / 2)) = L ^ (-B - c0) := by
          rw [← Real.rpow_add hL0]; congr 1; rw [hEdef]; ring
        calc K' * L ^ c7 * (2 * ((q : ℝ) * N) ^ (1 / 2 : ℝ) * (|T2| * A / N) *
              L ^ (-E * (1 / 2)))
            = 2 * K' * (((q : ℝ) * N) ^ (1 / 2 : ℝ) * (|T2| * A / N) *
              (L ^ c7 * L ^ (-E * (1 / 2)))) := by ring
          _ = _ := by rw [this]

/-- The LEAF `prop3_312_leaf` of SPLIT_eq312_1122d.lean, wired through the split. -/
theorem prop3_312_split_S9_m4w8q : (∀ B : ℝ, 0 < B → ∀ c0 : ℝ, 0 < c0 → ∀ ε : ℝ, 0 < ε → ∃ c6m : ℝ, ∀ c6 ≥ c6m, ∃ c1m : ℝ,
    ∀ c1 ≥ c1m, ∃ c2m : ℝ, ∀ c2 ≥ c2m, ∃ c3 : ℝ, 0 < c3 ∧ ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (T2 : ℝ), N₀ ≤ N →
      Hyp2 c1 c2 c3 N A lam q → Cond35 N Nv → T0cut N A lam ≤ |T2| →
      |T2| ≤ 2 * Tcut q N A lam ε →
      ∀ J1 : Finset (Fin 20), ∏ j ∈ J1, Nv j ≤ A * Real.log N ^ (-c6) →
      ∏ j ∈ J1ᶜ, Nv j ≤ A * Real.log N ^ (-c6) →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in Set.uIoc T2 (2 * T2), ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖
        ≤ K * ((q : ℝ) / N) ^ (1 / 2 : ℝ) * A * |T2| * Real.log N ^ (-B - c0)) := prop3_312_of_leaves_S9_m4w8q



private theorem two_pow_card_sq_le_four_mul_prod_k7q2_m4w8q (s : Finset ℕ)
    (hp : ∀ p ∈ s, p.Prime) :
    (2 : ℕ) ^ (2 * s.card) ≤ 4 * ∏ p ∈ s, p := by
  classical
  have aux : ∀ n, ∀ s : Finset ℕ, s.card = n → (∀ p ∈ s, p.Prime) →
      (2 : ℕ) ^ (2 * s.card) ≤ 4 * ∏ p ∈ s, p := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro s hs hp
      by_cases hsmall : s.card ≤ 2
      · have hcard0 : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
        rcases hcard0 with h0 | h1 | h2
        · have hs0 : s = ∅ := Finset.card_eq_zero.mp h0
          subst hs0; simp
        · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
          have hx := hp x (Finset.mem_singleton_self x)
          have hx2 : 2 ≤ x := hx.two_le
          simp only [Finset.card_singleton, Finset.prod_singleton]
          have hpow : (2 : ℕ) ^ (2 * 1) = 4 := by norm_num
          rw [hpow]
          nlinarith
        · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
          have hx := hp x (by simp)
          have hy := hp y (by simp)
          have hx2 : 2 ≤ x := hx.two_le
          have hy2 : 2 ≤ y := hy.two_le
          have hne : x ≠ y := hxy
          have hprod : 6 ≤ x * y := by
            by_cases hx2' : x = 2
            · subst hx2'
              have hy3 : 3 ≤ y := by
                have := hy.two_le
                omega
              nlinarith
            · have hx3 : 3 ≤ x := by omega
              nlinarith
          simp only [Finset.card_pair hxy, Finset.prod_pair hxy]
          norm_num
          nlinarith
      · push Not at hsmall
        have hex : ∃ p ∈ s, 5 ≤ p := by
          by_contra h
          push Not at h
          have hsub : s ⊆ ({2, 3} : Finset ℕ) := by
            intro q hq
            have hqp := hp q hq
            have hq5 := h q hq
            have hq2 := hqp.two_le
            have hq4 : q < 5 := by omega
            interval_cases q
            · simp
            · simp
            · norm_num at hqp
          have hc := Finset.card_le_card hsub
          simp at hc
          omega
        obtain ⟨p, hps, hp5⟩ := hex
        have hcard_erase : (s.erase p).card = n - 1 := by
          rw [Finset.card_erase_of_mem hps, hs]
        have hsub : ∀ q ∈ s.erase p, q.Prime := fun q hq => hp q (Finset.mem_of_mem_erase hq)
        have hih := ih (n - 1) (by omega) (s.erase p) hcard_erase hsub
        have hprod : ∏ q ∈ s, q = p * ∏ q ∈ s.erase p, q := by
          conv_lhs => rw [← Finset.insert_erase hps]
          rw [Finset.prod_insert (Finset.notMem_erase p s)]
        have hcard_eq : s.card = (s.erase p).card + 1 := by
          rw [Finset.card_erase_of_mem hps]; omega
        rw [hprod, hcard_eq]
        -- 2 ^ (2 * ((s.erase p).card + 1)) = 4 * 2 ^ (2 * (s.erase p).card)
        have hpow : (2 : ℕ) ^ (2 * ((s.erase p).card + 1)) =
            4 * (2 : ℕ) ^ (2 * (s.erase p).card) := by
          rw [mul_add, mul_one, pow_add]; ring
        rw [hpow]
        have h4 : 4 * (2 : ℕ) ^ (2 * (s.erase p).card) ≤
            4 * (4 * ∏ q ∈ s.erase p, q) := Nat.mul_le_mul_left 4 hih
        have hstep : 4 * (4 * ∏ q ∈ s.erase p, q) ≤
            4 * (p * ∏ q ∈ s.erase p, q) := by
          apply Nat.mul_le_mul_left
          exact Nat.mul_le_mul_right _ (by omega)
        exact le_trans h4 hstep
  exact aux s.card s rfl hp

private theorem two_pow_card_le_two_mul_sqrt_prod_k7q2_m4w8q (s : Finset ℕ)
    (hp : ∀ p ∈ s, p.Prime) :
    (2 : ℝ) ^ s.card ≤ 2 * Real.sqrt (∏ p ∈ s, p) := by
  have hnat := two_pow_card_sq_le_four_mul_prod_k7q2_m4w8q s hp
  have hcast : (2 : ℝ) ^ (2 * s.card) ≤ 4 * ((∏ p ∈ s, p : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hcast' : ((∏ p ∈ s, p : ℕ) : ℝ) = ∏ p ∈ s, (p : ℝ) := by push_cast; simp
  rw [hcast'] at hcast
  have hP0 : 0 ≤ ∏ p ∈ s, (p : ℝ) := Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)
  have hsq : ((2 : ℝ) ^ s.card) ^ 2 ≤ (2 * Real.sqrt (∏ p ∈ s, (p : ℝ))) ^ 2 := by
    have hpow : ((2 : ℝ) ^ s.card) ^ 2 = (2 : ℝ) ^ (2 * s.card) := by
      rw [← pow_mul]; congr 1; ring
    rw [hpow, mul_pow, Real.sq_sqrt hP0]
    norm_num
    linarith
  have hR : 0 ≤ 2 * Real.sqrt (∏ p ∈ s, (p : ℝ)) := by positivity
  have hL : 0 ≤ (2 : ℝ) ^ s.card := by positivity
  have habs := (sq_le_sq.mp hsq)
  simpa only [abs_of_nonneg hL, abs_of_nonneg hR] using habs

private theorem card_divisors_prod_primes_k7q2_m4w8q (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).divisors.card = 2 ^ s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert p s hpnot ih =>
    have hps : ∀ q ∈ s, q.Prime := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have hpprime : p.Prime := hp p (Finset.mem_insert_self p s)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      rw [Nat.coprime_prod_right_iff]
      intro q hq
      have hqprime := hps q hq
      refine hpprime.coprime_iff_not_dvd.mpr ?_
      intro hpq
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpprime hqprime).mp hpq
      exact hpnot (heq ▸ hq)
    rw [Finset.prod_insert hpnot, Finset.card_insert_of_notMem hpnot]
    rw [Nat.Coprime.card_divisors_mul hcop, ih hps]
    have hpcard : p.divisors.card = 2 := by
      rw [hpprime.divisors]
      exact Finset.card_pair (Ne.symm hpprime.ne_one)
    rw [hpcard, pow_succ]
    ring


private theorem sum_mu_divisors_eq_indicator_k7q2_m4w8q (m n : ℕ) (hm : 0 < m) :
    (∑ e ∈ m.divisors,
        if e ∣ n then (ArithmeticFunction.moebius e : ℂ) else 0)
      = if Nat.Coprime n m then (1 : ℂ) else 0 := by
  classical
  have hfilt : m.divisors.filter (fun e => e ∣ n) = (Nat.gcd n m).divisors := by
    have h1 := Nat.divisors_filter_dvd_of_dvd (n := m) (m := Nat.gcd n m) hm.ne'
      (Nat.gcd_dvd_right n m)
    rw [← h1]
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hem, hmne⟩, hen⟩
      exact ⟨⟨hem, hmne⟩, Nat.dvd_gcd hen hem⟩
    · rintro ⟨⟨hem, hmne⟩, hgcd⟩
      exact ⟨⟨hem, hmne⟩, hgcd.trans (Nat.gcd_dvd_left n m)⟩
  have hsum : (∑ e ∈ m.divisors,
      if e ∣ n then (ArithmeticFunction.moebius e : ℂ) else 0)
      = ∑ e ∈ (Nat.gcd n m).divisors, (ArithmeticFunction.moebius e : ℂ) := by
    rw [← hfilt, Finset.sum_filter]
  rw [hsum]
  have hmul : ((ArithmeticFunction.moebius : ArithmeticFunction ℂ) *
      ArithmeticFunction.zeta) (Nat.gcd n m)
      = ∑ e ∈ (Nat.gcd n m).divisors, (ArithmeticFunction.moebius e : ℂ) := by
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    rfl
  rw [← hmul]
  have hone : ((ArithmeticFunction.moebius : ArithmeticFunction ℂ) *
      ArithmeticFunction.zeta) = (1 : ArithmeticFunction ℂ) :=
    ArithmeticFunction.coe_moebius_mul_coe_zeta
  rw [hone, ArithmeticFunction.one_apply]

private theorem coprime_prod_primes_iff_k7q2_m4w8q (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (n : ℕ) :
    (∀ p ∈ S, ¬ p ∣ n) ↔ Nat.Coprime n (∏ p ∈ S, p) := by
  constructor
  · intro h
    rw [Nat.coprime_prod_right_iff]
    intro p hp
    exact ((hS p hp).coprime_iff_not_dvd.mpr (h p hp)).symm
  · intro h p hp hpn
    have hpp := hS p hp
    have hpm : p ∣ ∏ q ∈ S, q := Finset.dvd_prod_of_mem (fun q => q) hp
    have hgd : p ∣ Nat.gcd n (∏ q ∈ S, q) := Nat.dvd_gcd hpn hpm
    rw [Nat.Coprime] at h
    rw [h] at hgd
    exact hpp.not_dvd_one hgd

private theorem apply_eq_primitive_mul_indicator_k7q2_m4w8q {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (n : ℕ) :
    χ (n : ZMod q) =
      χ.primitiveCharacter (n : ZMod χ.conductor) *
        (if ∀ p ∈ (q.primeFactors.filter (fun p => ¬ p ∣ χ.conductor)),
            ¬ p ∣ n then (1 : ℂ) else 0) := by
  classical
  set d := χ.conductor with hddef
  have hdvd : d ∣ q := χ.conductor_dvd_level
  have hdne0 : d ≠ 0 := χ.conductor_ne_zero
  haveI : NeZero d := ⟨hdne0⟩
  set S : Finset ℕ := q.primeFactors.filter (fun p => ¬ p ∣ d) with hSdef
  by_cases hdiv : ∀ p ∈ S, ¬ p ∣ n
  · rw [if_pos hdiv]
    by_cases hχ0 : χ.primitiveCharacter (n : ZMod d) = 0
    · rw [hχ0, zero_mul]
      have hnotd : ¬ Nat.Coprime n d := by
        intro hc
        have hcZ : IsCoprime (n : ℤ) d := Nat.isCoprime_iff_coprime.mpr hc
        have hz : χ.primitiveCharacter (n : ℤ) = 0 := by simpa using hχ0
        exact (DirichletCharacter.apply_eq_zero_iff χ.primitiveCharacter (n : ℤ)).mp hz hcZ
      have hnotq : ¬ Nat.Coprime n q := fun hc => hnotd (hc.of_dvd_right hdvd)
      have hz := (DirichletCharacter.apply_eq_zero_iff χ (n : ℤ)).mpr
        (fun h => hnotq (Nat.isCoprime_iff_coprime.mp h))
      simpa using hz
    · have hcopd : IsCoprime (n : ℤ) d := by
        by_contra h
        apply hχ0
        have hz := (DirichletCharacter.apply_eq_zero_iff χ.primitiveCharacter (n : ℤ)).mpr h
        simpa using hz
      have hcopdNat : Nat.Coprime n d := Nat.isCoprime_iff_coprime.mp hcopd
      have hcopqNat : Nat.Coprime n q := by
        by_contra hnot
        obtain ⟨p, hpprime, hpn, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
        by_cases hpd : p ∣ d
        · have hpdvd : p ∣ Nat.gcd n d := Nat.dvd_gcd hpn hpd
          rw [hcopdNat] at hpdvd
          exact hpprime.not_dvd_one hpdvd
        · have hpS : p ∈ S := by
            rw [hSdef]
            exact Finset.mem_filter.mpr
              ⟨Nat.mem_primeFactors.mpr ⟨hpprime, hpq, NeZero.ne q⟩, hpd⟩
          exact hdiv p hpS hpn
      have hcopq : IsCoprime (n : ℤ) q := Nat.isCoprime_iff_coprime.mpr hcopqNat
      have h := χ.primitiveCharacter_apply_of_isCoprime (a := (n : ℤ)) hcopq
      simpa using h.symm
  · rw [if_neg hdiv, mul_zero]
    push Not at hdiv
    obtain ⟨p, hpqmem, hpn⟩ := hdiv
    rw [hSdef] at hpqmem
    obtain ⟨hpqmem, hpd⟩ := Finset.mem_filter.mp hpqmem
    have hpq : p ∣ q := Nat.dvd_of_mem_primeFactors hpqmem
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpqmem
    have hnotq : ¬ Nat.Coprime n q :=
      Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hpprime, hpn, hpq⟩
    have hz := (DirichletCharacter.apply_eq_zero_iff χ (n : ℤ)).mpr
      (fun h => hnotq (Nat.isCoprime_iff_coprime.mp h))
    simpa using hz

private theorem norm_sum_Icc_all_char_le_k7q2_m4w8q (q : ℕ) [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (y : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 y, χ (n : ZMod q)‖ ≤
      2 * Real.sqrt q * (1 + Real.log q) := by
  classical
  set d := χ.conductor with hddef
  have hdvd : d ∣ q := χ.conductor_dvd_level
  have hdne0 : d ≠ 0 := χ.conductor_ne_zero
  haveI : NeZero d := ⟨hdne0⟩
  have hdpos : 0 < d := Nat.pos_of_ne_zero hdne0
  have hd1 : 1 < d := by
    by_contra hnot
    have hd_eq1 : d = 1 := by omega
    exact hχ ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr hd_eq1)
  have hχ0prim : χ.primitiveCharacter.IsPrimitive := χ.primitiveCharacter_isPrimitive
  set S : Finset ℕ := q.primeFactors.filter (fun p => ¬ p ∣ d) with hSdef
  have hpS : ∀ p ∈ S, p.Prime := by
    intro p hp
    rw [hSdef] at hp
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  set m : ℕ := ∏ p ∈ S, p with hmdef
  have hm_ne0 : m ≠ 0 := by
    rw [hmdef]
    exact Finset.prod_ne_zero_iff.mpr (fun p hp => (hpS p hp).ne_zero)
  have hm_dvd_q : m ∣ q := by
    have hsub : S ⊆ q.primeFactors := by
      intro p hp
      rw [hSdef] at hp
      exact (Finset.mem_filter.mp hp).1
    have h1 : m ∣ ∏ p ∈ q.primeFactors, p := by
      rw [hmdef]
      exact Finset.prod_dvd_prod_of_subset S q.primeFactors id hsub
    exact h1.trans (Nat.prod_primeFactors_dvd q)
  have hcop_md : Nat.Coprime m d := by
    rw [Nat.coprime_prod_left_iff]
    intro p hp
    have hpp := hpS p hp
    have hn : ¬ p ∣ d := by
      rw [hSdef] at hp
      exact (Finset.mem_filter.mp hp).2
    exact hpp.coprime_iff_not_dvd.mpr hn
  have hq_eq : q = d * (q / d) := (Nat.mul_div_cancel' hdvd).symm
  have hm_dvd_qd : m ∣ q / d := by
    have hmul : m ∣ d * (q / d) := by
      rw [← hq_eq]
      exact hm_dvd_q
    rw [mul_comm] at hmul
    exact (Nat.Coprime.dvd_mul_right hcop_md).mp hmul
  have hdm_le_q : d * m ≤ q := by
    have hle : m ≤ q / d := Nat.le_of_dvd
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hdvd) hdpos) hm_dvd_qd
    calc d * m ≤ d * (q / d) := Nat.mul_le_mul_left d hle
      _ = q := hq_eq.symm
  have hcard : m.divisors.card = 2 ^ S.card := by
    rw [hmdef]
    exact card_divisors_prod_primes_k7q2_m4w8q S hpS
  have hbound0 : ∀ r : ℕ,
      ‖∑ n ∈ Finset.Icc 1 r, χ.primitiveCharacter (n : ZMod d)‖ ≤
        Real.sqrt d * (1 + Real.log d) := by
    intro r
    exact LeanLab.PNTPort.BV.polya_vinogradov_Icc hd1 hχ0prim r
  have hpoint : ∀ n : ℕ,
      χ (n : ZMod q) =
        χ.primitiveCharacter (n : ZMod d) *
          (∑ e ∈ m.divisors,
            if e ∣ n then (ArithmeticFunction.moebius e : ℂ) else 0) := by
    intro n
    rw [apply_eq_primitive_mul_indicator_k7q2_m4w8q χ hχ n]
    congr 1
    have hmu := sum_mu_divisors_eq_indicator_k7q2_m4w8q m n (Nat.pos_of_ne_zero hm_ne0)
    rw [hmu]
    have hiff : (∀ p ∈ (q.primeFactors.filter (fun p => ¬ p ∣ χ.conductor)), ¬ p ∣ n)
        ↔ Nat.Coprime n m := by
      simpa [hmdef, hSdef, hddef] using coprime_prod_primes_iff_k7q2_m4w8q S hpS n
    by_cases hC : Nat.Coprime n m
    · have hP : ∀ p ∈ (q.primeFactors.filter (fun p => ¬ p ∣ χ.conductor)), ¬ p ∣ n :=
        hiff.mpr hC
      rw [if_pos hP, if_pos hC]
    · have hP : ¬ ∀ p ∈ (q.primeFactors.filter (fun p => ¬ p ∣ χ.conductor)), ¬ p ∣ n :=
        fun hh => hC (hiff.mp hh)
      rw [if_neg hP, if_neg hC]
  have hreindex : ∀ e ∈ m.divisors,
      ∑ n ∈ (Finset.Icc 1 y).filter (fun n => e ∣ n), χ.primitiveCharacter (n : ZMod d)
        = χ.primitiveCharacter (e : ZMod d) *
          ∑ r ∈ Finset.Icc 1 (y / e), χ.primitiveCharacter (r : ZMod d) := by
    intro e he
    have hepos : 0 < e := Nat.pos_of_mem_divisors he
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (s := (Finset.Icc 1 y).filter (fun n => e ∣ n))
      (t := Finset.Icc 1 (y / e)) (fun n => n / e) (fun r => e * r)
      (f := fun n => χ.primitiveCharacter (n : ZMod d))
      (g := fun r => χ.primitiveCharacter (e : ZMod d) * χ.primitiveCharacter (r : ZMod d))
      ?_ ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨⟨hn1, hny⟩, hen⟩ := hn
      rw [Finset.mem_Icc]
      constructor
      · have hele : e ≤ n := Nat.le_of_dvd (by omega) hen
        exact Nat.div_pos hele hepos
      · exact Nat.div_le_div_right hny
    · intro r hr
      rw [Finset.mem_Icc] at hr
      rw [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · constructor
        · exact Nat.mul_pos hepos (by omega)
        · have hmul : e * r ≤ e * (y / e) := Nat.mul_le_mul_left e hr.2
          have hdivle : e * (y / e) ≤ y := Nat.mul_div_le y e
          exact hmul.trans hdivle
      · exact dvd_mul_right e r
    · intro n hn
      rw [Finset.mem_filter] at hn
      exact Nat.mul_div_cancel' hn.2
    · intro r _
      exact Nat.mul_div_cancel_left r hepos
    · intro n hn
      rw [Finset.mem_filter] at hn
      have hcast : (n : ZMod d) = (e : ZMod d) * ((n / e : ℕ) : ZMod d) := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hn.2]
      rw [hcast, map_mul]
  have hsum_rewrite :
      ‖∑ n ∈ Finset.Icc 1 y, χ (n : ZMod q)‖
        = ‖∑ e ∈ m.divisors, (ArithmeticFunction.moebius e : ℂ) *
            (χ.primitiveCharacter (e : ZMod d) *
              ∑ r ∈ Finset.Icc 1 (y / e), χ.primitiveCharacter (r : ZMod d))‖ := by
    congr 1
    rw [Finset.sum_congr rfl (fun n _ => hpoint n)]
    have hLsum : ∑ n ∈ Finset.Icc 1 y,
        χ.primitiveCharacter (n : ZMod d) *
          ∑ e ∈ m.divisors,
            (if e ∣ n then (ArithmeticFunction.moebius e : ℂ) else 0)
        = ∑ n ∈ Finset.Icc 1 y, ∑ e ∈ m.divisors,
            χ.primitiveCharacter (n : ZMod d) *
              (if e ∣ n then (ArithmeticFunction.moebius e : ℂ) else 0) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.mul_sum]
    rw [hLsum, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e he => ?_)
    have hL : ∑ n ∈ Finset.Icc 1 y,
        χ.primitiveCharacter (n : ZMod d) *
          (if e ∣ n then (ArithmeticFunction.moebius e : ℂ) else 0)
        = ∑ n ∈ (Finset.Icc 1 y).filter (fun n => e ∣ n),
            χ.primitiveCharacter (n : ZMod d) * (ArithmeticFunction.moebius e : ℂ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n hn
      by_cases h : e ∣ n <;> simp [h]
    rw [hL, ← hreindex e he, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    ring
  rw [hsum_rewrite]
  have hnorm_sum : ‖∑ e ∈ m.divisors, (ArithmeticFunction.moebius e : ℂ) *
            (χ.primitiveCharacter (e : ZMod d) *
              ∑ r ∈ Finset.Icc 1 (y / e), χ.primitiveCharacter (r : ZMod d))‖
      ≤ ∑ e ∈ m.divisors, Real.sqrt d * (1 + Real.log d) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun e he => ?_))
    have hμ : ‖(ArithmeticFunction.moebius e : ℂ)‖ ≤ 1 := by
      have h1 : |ArithmeticFunction.moebius e| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
      rw [show (ArithmeticFunction.moebius e : ℂ) =
        ((ArithmeticFunction.moebius e : ℤ) : ℂ) by simp, Complex.norm_intCast]
      have h2 : ((|ArithmeticFunction.moebius e| : ℤ) : ℝ) ≤ 1 := by exact_mod_cast h1
      simpa [Int.cast_abs] using h2
    have hχ0e : ‖χ.primitiveCharacter (e : ZMod d)‖ ≤ 1 :=
      DirichletCharacter.norm_le_one χ.primitiveCharacter _
    have hA := hbound0 (y / e)
    calc
      ‖(ArithmeticFunction.moebius e : ℂ) *
          (χ.primitiveCharacter (e : ZMod d) *
            ∑ r ∈ Finset.Icc 1 (y / e), χ.primitiveCharacter (r : ZMod d))‖
          = ‖(ArithmeticFunction.moebius e : ℂ)‖ *
              ‖χ.primitiveCharacter (e : ZMod d)‖ *
              ‖∑ r ∈ Finset.Icc 1 (y / e), χ.primitiveCharacter (r : ZMod d)‖ := by
            rw [norm_mul, norm_mul, mul_assoc]
      _ ≤ 1 * 1 * (Real.sqrt d * (1 + Real.log d)) := by
            apply mul_le_mul
            · exact mul_le_mul hμ hχ0e (norm_nonneg _) (by positivity)
            · exact hA
            · positivity
            · positivity
      _ = Real.sqrt d * (1 + Real.log d) := by ring
  refine hnorm_sum.trans ?_
  have hcard' : ∑ e ∈ m.divisors, Real.sqrt d * (1 + Real.log d)
      = (m.divisors.card : ℝ) * (Real.sqrt d * (1 + Real.log d)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hcard', hcard]
  push_cast
  have h2m : (2 : ℝ) ^ S.card ≤ 2 * Real.sqrt m := by
    simpa [hmdef] using two_pow_card_le_two_mul_sqrt_prod_k7q2_m4w8q S hpS
  have hlogd : 0 ≤ 1 + Real.log d := by
    have : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd1.le)
    linarith
  have hmain : (2 : ℝ) ^ S.card * (Real.sqrt d * (1 + Real.log d))
      ≤ (2 * Real.sqrt m) * (Real.sqrt d * (1 + Real.log d)) := by
    apply mul_le_mul_of_nonneg_right h2m
    positivity
  refine hmain.trans ?_
  have hsqrt_eq : 2 * Real.sqrt m * (Real.sqrt d * (1 + Real.log d))
      = 2 * (Real.sqrt m * Real.sqrt d) * (1 + Real.log d) := by ring
  rw [hsqrt_eq]
  have hsqrtmd : Real.sqrt m * Real.sqrt d = Real.sqrt ((d * m : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg d)]
    ring
  rw [hsqrtmd]
  have hdm : Real.sqrt ((d * m : ℕ) : ℝ) ≤ Real.sqrt q := by
    apply Real.sqrt_le_sqrt
    exact_mod_cast hdm_le_q
  have hdq : d ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hdvd
  have hlog_le : Real.log d ≤ Real.log q := by
    apply Real.log_le_log (by exact_mod_cast hdpos)
    exact_mod_cast hdq
  have h1log : 0 ≤ 1 + Real.log d := hlogd
  calc
    2 * Real.sqrt ((d * m : ℕ) : ℝ) * (1 + Real.log d)
        = 2 * (Real.sqrt ((d * m : ℕ) : ℝ) * (1 + Real.log d)) := by ring
    _ ≤ 2 * (Real.sqrt q * (1 + Real.log q)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul hdm (by linarith [hlog_le]) h1log (Real.sqrt_nonneg q)
    _ = 2 * Real.sqrt q * (1 + Real.log q) := by ring



private theorem prod_ge_pow_card_k7q2_m4w8q {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ)
    (h : ∀ x ∈ s, c ≤ f x) (hc : 0 ≤ c) : c ^ s.card ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
      have hfa := h a (Finset.mem_insert_self a s)
      have hih := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
      have hp0 : 0 ≤ c ^ s.card := pow_nonneg hc _
      calc c ^ s.card * c = c * c ^ s.card := by ring
        _ ≤ f a * ∏ x ∈ s, f x := mul_le_mul hfa hih hp0 (le_trans hc hfa)

private theorem cond35_x_le_k7q2_m4w8q {N : ℕ} {Nv : Fin 20 → ℝ} {j : Fin 20}
    (hC : Cond35 N Nv) : Nv j ≤ (2 : ℝ) ^ 19 * (N : ℝ) := by
  classical
  have hprod := hC.2.2.1
  have hsplit := Finset.prod_mul_prod_compl ({j} : Finset (Fin 20)) Nv
  rw [Finset.prod_singleton] at hsplit
  have hcard : (({j} : Finset (Fin 20))ᶜ).card = 19 := by
    rw [Finset.compl_singleton, Finset.card_erase_of_mem (Finset.mem_univ j)]
    norm_num
  have hrest0 := prod_ge_pow_card_k7q2_m4w8q (({j} : Finset (Fin 20))ᶜ) Nv (1 / 2)
    (fun i _ => hC.1 i) (by norm_num)
  rw [hcard] at hrest0
  have hx0 : 0 ≤ Nv j := le_trans (by norm_num) (hC.1 j)
  have h1 : Nv j * (1 / 2 : ℝ) ^ 19 ≤ (N : ℝ) := by
    calc Nv j * (1 / 2 : ℝ) ^ 19
        ≤ Nv j * ∏ i ∈ ({j} : Finset (Fin 20))ᶜ, Nv i :=
          mul_le_mul_of_nonneg_left hrest0 hx0
      _ = ∏ i : Fin 20, Nv i := hsplit
      _ ≤ (N : ℝ) := hprod
  have h2 : ((1 / 2 : ℝ) ^ 19) * (2 : ℝ) ^ 19 = 1 := by norm_num
  calc Nv j = Nv j * (((1 / 2 : ℝ) ^ 19) * (2 : ℝ) ^ 19) := by rw [h2, mul_one]
    _ = (Nv j * (1 / 2 : ℝ) ^ 19) * (2 : ℝ) ^ 19 := by ring
    _ ≤ (N : ℝ) * (2 : ℝ) ^ 19 := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (2 : ℝ) ^ 19 * (N : ℝ) := by ring

private theorem abel_Icc_k7q2_m4w8q (w c : ℕ → ℂ) {lo : ℕ} (hlo : 1 ≤ lo) :
    ∀ n : ℕ,
      ∑ x ∈ Finset.Icc lo (lo + n), w x * c x =
        w (lo + n) * (∑ x ∈ Finset.Icc lo (lo + n), c x) -
        ∑ x ∈ Finset.Icc lo (lo + n - 1),
          (w (x + 1) - w x) * (∑ y ∈ Finset.Icc lo x, c y) := by
  intro n
  induction n with
  | zero =>
      have hempty : Finset.Icc lo (lo - 1) = ∅ := Finset.Icc_eq_empty (by omega)
      simp only [add_zero]
      rw [hempty, Finset.sum_empty, sub_zero]
      simp [Finset.Icc_self]
  | succ n ih =>
      have hle : lo ≤ lo + n := by omega
      have hstep : lo + (n + 1) = lo + n + 1 := by omega
      have hlast : lo + n + 1 - 1 = lo + n := by omega
      rw [hstep, hlast]
      have hs1 : ∑ x ∈ Finset.Icc lo (lo + n + 1), w x * c x =
          (∑ x ∈ Finset.Icc lo (lo + n), w x * c x) + w (lo + n + 1) * c (lo + n + 1) := by
        rw [Finset.sum_Icc_succ_top (by omega : lo ≤ lo + n + 1)]
      have hs2 : ∑ x ∈ Finset.Icc lo (lo + n + 1), c x =
          (∑ x ∈ Finset.Icc lo (lo + n), c x) + c (lo + n + 1) := by
        rw [Finset.sum_Icc_succ_top (by omega : lo ≤ lo + n + 1)]
      have hs3 : ∑ x ∈ Finset.Icc lo (lo + n),
          (w (x + 1) - w x) * (∑ y ∈ Finset.Icc lo x, c y)
          = (∑ x ∈ Finset.Icc lo (lo + n - 1),
              (w (x + 1) - w x) * (∑ y ∈ Finset.Icc lo x, c y)) +
            (w (lo + n + 1) - w (lo + n)) *
              (∑ y ∈ Finset.Icc lo (lo + n), c y) := by
        have hrew : (lo + n) = (lo + n - 1) + 1 := by omega
        conv_lhs => rw [hrew]
        rw [Finset.sum_Icc_succ_top (by omega : lo ≤ (lo + n - 1) + 1)]
        rw [show lo + n - 1 + 1 = lo + n by omega]
      rw [hs1, hs2, hs3, ih]
      ring

private lemma norm_exp_sub_one_min_k7q2_m4w8q (z : ℂ) (hz : |z.re| ≤ Real.log 2 / 2) :
    ‖Complex.exp z - 1‖ ≤ 3 * min 1 ‖z‖ := by
  by_cases hz1 : ‖z‖ ≤ 1
  · have h := Complex.norm_exp_sub_one_le hz1
    have hmin : min (1 : ℝ) ‖z‖ = ‖z‖ := min_eq_right hz1
    rw [hmin]
    linarith [norm_nonneg z]
  · have h1 : 1 ≤ ‖z‖ := le_of_lt (lt_of_not_ge hz1)
    rw [min_eq_left h1]
    have hre : z.re ≤ Real.log 2 / 2 := le_trans (le_abs_self _) hz
    have he : ‖Complex.exp z‖ = Real.exp z.re := Complex.norm_exp z
    have hle : ‖Complex.exp z - 1‖ ≤ ‖Complex.exp z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    have hExp : ‖Complex.exp z‖ ≤ 2 := by
      rw [he]
      refine le_trans (Real.exp_le_exp.mpr hre) ?_
      have hl2 : Real.log 2 / 2 ≤ Real.log 2 := by
        have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
        linarith
      refine le_trans (Real.exp_le_exp.mpr hl2) ?_
      rw [Real.exp_log (by norm_num)]
    rw [norm_one] at hle
    linarith

private theorem norm_cpow_step_k7q2_m4w8q (n : ℕ) (hn : 1 ≤ n) (c T : ℝ)
    (hT : 1 ≤ T) (hc : |c| ≤ 2 * T) :
    ‖(((n + 1 : ℕ) : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I)) -
      ((n : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I))))‖
    ≤ 9 / Real.sqrt (n : ℝ) * min 1 (T / (n : ℝ)) := by
  let s : ℂ := (1 / 2 : ℂ) + (c : ℂ) * Complex.I
  have hTpos : 0 < T := by linarith
  have hs_re : s.re = 1 / 2 := by
    dsimp only [s]
    simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re]
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn1c : ((n + 1 : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (show n + 1 ≠ 0 by omega)
  have hlogpos_n : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlogpos_n1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + 1 by omega)
  set Δ : ℝ := Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) with hΔdef
  have hpow (m : ℕ) (hm : 1 ≤ m) :
      ((m : ℂ) ^ (-s)) = Complex.exp ((-s) * (Real.log m : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (show m ≠ 0 by omega)),
      ← Complex.natCast_log]
    congr 1
    ring
  have hdiff : ((n + 1 : ℕ) : ℂ) ^ (-s) - (n : ℂ) ^ (-s)
      = Complex.exp (-s * (Real.log (n : ℝ) : ℂ)) *
        (Complex.exp ((-s) * ((Δ : ℝ) : ℂ)) - 1) := by
    rw [hpow (n + 1) (by omega), hpow n hn]
    have harg : (-s) * (Real.log ((n + 1 : ℕ) : ℝ) : ℂ)
        = (-s) * (Real.log (n : ℝ) : ℂ) + (-s) * ((Δ : ℝ) : ℂ) := by
      rw [hΔdef]; push_cast; ring
    rw [harg, Complex.exp_add]
    ring
  rw [hdiff, norm_mul, ← hpow n hn, Complex.norm_natCast_cpow_of_pos (show 0 < n by omega)]
  have hnormpref : ((n : ℝ) ^ (-s).re) = 1 / Real.sqrt (n : ℝ) := by
    have hre : (-s).re = -(1 / 2 : ℝ) := by
      rw [Complex.neg_re, hs_re]
    rw [hre, Real.rpow_neg hlogpos_n.le, Real.sqrt_eq_rpow]
    ring
  rw [hnormpref]
  set z : ℂ := (-s) * ((Δ : ℝ) : ℂ) with hzdef
  have hΔge : 0 ≤ Δ := by
    rw [hΔdef]
    exact sub_nonneg.mpr (Real.log_le_log hlogpos_n (by exact_mod_cast (by omega : n ≤ n + 1)))
  have hΔle_log2 : Δ ≤ Real.log 2 := by
    rw [hΔdef, ← Real.log_div hlogpos_n1.ne' hlogpos_n.ne']
    apply Real.log_le_log (div_pos hlogpos_n1 hlogpos_n)
    rw [div_le_iff₀ hlogpos_n]
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast
    linarith
  have hΔle_inv : Δ ≤ 1 / (n : ℝ) := by
    rw [hΔdef, ← Real.log_div hlogpos_n1.ne' hlogpos_n.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos hlogpos_n1 hlogpos_n)
    rw [div_sub_one hlogpos_n.ne'] at h
    have he : (((n + 1 : ℕ) : ℝ) - (n : ℝ)) / (n : ℝ) = 1 / (n : ℝ) := by
      push_cast
      field_simp [hlogpos_n.ne']
      ring
    linarith [h, he]
  have hzre : |z.re| ≤ Real.log 2 / 2 := by
    have hz_re : z.re = -(1 / 2 : ℝ) * Δ := by
      rw [hzdef, Complex.mul_re]
      simp [Complex.neg_re, hs_re]
    rw [hz_re, abs_mul, abs_neg, abs_of_nonneg hΔge, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith
  have hnorm12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hnormcI : ‖(c : ℂ) * Complex.I‖ = |c| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hsnorm : ‖s‖ ≤ 1 + |c| := by
    change ‖((1 / 2 : ℂ) + (c : ℂ) * Complex.I)‖ ≤ 1 + |c|
    calc ‖((1 / 2 : ℂ) + (c : ℂ) * Complex.I)‖
        ≤ ‖(1 / 2 : ℂ)‖ + ‖(c : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = 1 / 2 + |c| := by rw [hnorm12, hnormcI]
      _ ≤ 1 + |c| := by linarith [abs_nonneg c]
  have hsT : ‖s‖ ≤ 3 * T := by
    calc ‖s‖ ≤ 1 + |c| := hsnorm
      _ ≤ 1 + 2 * T := by linarith
      _ ≤ 3 * T := by linarith
  have hznorm : ‖z‖ ≤ 3 * T / (n : ℝ) := by
    have : ‖z‖ = ‖s‖ * Δ := by
      rw [hzdef, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΔge]
    rw [this]
    calc ‖s‖ * Δ ≤ (3 * T) * (1 / (n : ℝ)) := by
          apply mul_le_mul hsT hΔle_inv hΔge (by linarith : 0 ≤ 3 * T)
      _ = 3 * T / (n : ℝ) := by ring
  have hminle : min 1 ‖z‖ ≤ 3 * min 1 (T / (n : ℝ)) := by
    have hmn : min (1 : ℝ) (3 * T / (n : ℝ)) ≤ 3 * min 1 (T / (n : ℝ)) := by
      by_cases hle : T / (n : ℝ) ≤ 1
      · have hR : min (1 : ℝ) (T / (n : ℝ)) = T / (n : ℝ) := min_eq_right hle
        rw [hR]
        have hmin3 : min (1 : ℝ) (3 * T / (n : ℝ)) ≤ 3 * T / (n : ℝ) := min_le_right _ _
        have he : 3 * T / (n : ℝ) = 3 * (T / (n : ℝ)) := by ring
        linarith [hmin3, he]
      · have hR : min (1 : ℝ) (T / (n : ℝ)) = 1 := min_eq_left (le_of_not_ge hle)
        rw [hR]
        exact le_trans (min_le_left _ _) (by norm_num)
    have hfirst : min 1 ‖z‖ ≤ min 1 (3 * T / (n : ℝ)) := by
      exact min_le_min le_rfl hznorm
    exact le_trans hfirst hmn
  have hexp := norm_exp_sub_one_min_k7q2_m4w8q z hzre
  calc (1 / Real.sqrt (n : ℝ)) * ‖Complex.exp z - 1‖
      ≤ (1 / Real.sqrt (n : ℝ)) * (3 * min 1 ‖z‖) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ ≤ (1 / Real.sqrt (n : ℝ)) * (3 * (3 * min 1 (T / (n : ℝ)))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [hminle]
    _ = 9 / Real.sqrt (n : ℝ) * min 1 (T / (n : ℝ)) := by ring



private theorem norm_aj_le_k7q2_m4w8q {j n : ℕ} (hj1 : 1 ≤ j) (hj10 : j ≤ 10) (hn : 1 ≤ n) :
    ‖aj j n‖ ≤ 1 + Real.log (n : ℝ) := by
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  by_cases h1 : j = 1
  · unfold aj
    rw [if_pos h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog0]
    linarith
  · unfold aj
    rw [if_neg h1, if_pos hj10, norm_one]
    linarith

private theorem norm_aj_step_k7q2_m4w8q {j : ℕ} (hj10 : j ≤ 10) (n : ℕ) (hn : 1 ≤ n) :
    ‖aj j (n + 1) - aj j n‖ ≤ 1 / (n : ℝ) := by
  rcases eq_or_ne j 1 with rfl | hjne
  · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn10 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hlogdiff : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hn10 hn0)
      rw [Real.log_div hn10.ne' hn0.ne'] at h
      have he : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
        rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
        field_simp [hn0.ne']
        ring
      linarith
    have hlogdiff0 : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
      apply sub_nonneg.mpr (Real.log_le_log hn0 ?_)
      push_cast
      linarith
    simp only [aj, if_true]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogdiff0]
    exact hlogdiff
  · have h1 : ¬ j = 1 := hjne
    have h10 : j ≤ 10 := hj10
    simp [aj, h1, h10]

private theorem norm_w_step_k7q2_m4w8q (j0 : ℕ) (hj0 : 1 ≤ j0 ∧ j0 ≤ 10)
    (n : ℕ) (hn : 1 ≤ n) (c T x : ℝ) (hT : 1 ≤ T) (hc : |c| ≤ 2 * T)
    (hx : 1 ≤ x) (hnx : x ≤ (n : ℝ)) (hnx2 : (n : ℝ) + 1 ≤ 2 * x) :
    ‖aj j0 (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I))) -
      aj j0 n * ((n : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I)))‖
    ≤ 9 * (1 + Real.log (2 * x)) / Real.sqrt x * min 1 (T / x) +
        1 / (x * Real.sqrt x) := by
  set m : ℕ := n + 1 with hmdef
  have hxpos : 0 < x := by linarith
  have hm1 : 1 ≤ m := by omega
  have hpow := norm_cpow_step_k7q2_m4w8q n hn c T hT hc
  have hpow' : ‖((m : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I)) -
      (n : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I)))‖
      ≤ 9 / Real.sqrt x * min 1 (T / x) := by
    refine le_trans hpow ?_
    have hsq : Real.sqrt (n : ℝ) ≥ Real.sqrt x := Real.sqrt_le_sqrt hnx
    have hdiv : T / (n : ℝ) ≤ T / x := by
      exact div_le_div_of_nonneg_left (by linarith) (by linarith) hnx
    have hmin : min 1 (T / (n : ℝ)) ≤ min 1 (T / x) := min_le_min le_rfl hdiv
    have hpos : 0 ≤ min 1 (T / x) := le_min (by norm_num) (by positivity)
    calc 9 / Real.sqrt (n : ℝ) * min 1 (T / (n : ℝ))
        ≤ 9 / Real.sqrt x * min 1 (T / (n : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (le_min (by norm_num) (by positivity))
          apply div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by linarith)) hsq
      _ ≤ 9 / Real.sqrt x * min 1 (T / x) :=
          mul_le_mul_of_nonneg_left hmin (by positivity)
  have hdecomp : aj j0 (n + 1) * ((m : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I))) -
      aj j0 n * ((n : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I)))
      = aj j0 (n + 1) * (((m : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I))) -
          ((n : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I)))) +
        (aj j0 (n + 1) - aj j0 n) * ((n : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I))) := by
    ring
  rw [hdecomp]
  refine le_trans (norm_add_le _ _) ?_
  have haj1 : ‖aj j0 (n + 1)‖ ≤ 1 + Real.log ((n : ℝ) + 1) := by
    have h := norm_aj_le_k7q2_m4w8q hj0.1 hj0.2 hm1
    rw [hmdef] at h
    simpa using h
  have hlogle : Real.log ((n : ℝ) + 1) ≤ Real.log (2 * x) := by
    apply Real.log_le_log (by linarith)
    linarith
  have haj1' : ‖aj j0 (n + 1)‖ ≤ 1 + Real.log (2 * x) := by linarith
  have h1 : ‖aj j0 (n + 1) * (((m : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I))) -
          ((n : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I))))‖
      ≤ (1 + Real.log (2 * x)) * (9 / Real.sqrt x * min 1 (T / x)) := by
    rw [norm_mul]
    have hnonneg : 0 ≤ 1 + Real.log (2 * x) := by
      have : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
      linarith
    exact mul_le_mul haj1' hpow' (norm_nonneg _) hnonneg
  have h2 : ‖(aj j0 (n + 1) - aj j0 n) * ((n : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I)))‖
      ≤ 1 / (x * Real.sqrt x) := by
    have hnstep := norm_aj_step_k7q2_m4w8q hj0.2 n hn
    have hnorm : ‖(n : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I))‖ = 1 / Real.sqrt (n : ℝ) := by
      rw [Complex.norm_natCast_cpow_of_pos (show 0 < n by omega)]
      have hre : (-(1 / 2 + (c : ℂ) * Complex.I)).re = -(1 / 2 : ℝ) := by
        simp [Complex.mul_re, Complex.add_re]
      rw [hre, Real.rpow_neg (Nat.cast_nonneg n), Real.sqrt_eq_rpow]
      ring
    rw [norm_mul, hnorm]
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hsqrtpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
    have hnx_sqrt : Real.sqrt x ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hnx
    calc ‖aj j0 (n + 1) - aj j0 n‖ * (1 / Real.sqrt (n : ℝ))
        ≤ (1 / (n : ℝ)) * (1 / Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hnstep (by positivity)
      _ = 1 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by field_simp [hnpos.ne']
      _ ≤ 1 / (x * Real.sqrt x) := by
          apply one_div_le_one_div_of_le (by positivity)
          exact mul_le_mul hnx hnx_sqrt (by positivity) (by positivity)
  have hsum := add_le_add h1 h2
  have heq : (1 + Real.log (2 * x)) * (9 / Real.sqrt x * min 1 (T / x)) +
      1 / (x * Real.sqrt x) =
      9 * (1 + Real.log (2 * x)) / Real.sqrt x * min 1 (T / x) + 1 / (x * Real.sqrt x) := by
    ring
  linarith [hsum, heq]



private theorem sum_Icc_char_weight_k7q2_m4w8q {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {lo hi : ℕ} (hlo : 1 ≤ lo) (hlohi : lo ≤ hi)
    (w : ℕ → ℂ) {B0 Bstep : ℝ} (hB0 : 0 ≤ B0) (hBstep : 0 ≤ Bstep)
    (hsup : ‖w hi‖ ≤ B0)
    (hstep : ∀ n, lo ≤ n → n < hi → ‖w (n + 1) - w n‖ ≤ Bstep) :
    ‖∑ n ∈ Finset.Icc lo hi, w n * χ (n : ZMod q)‖
      ≤ 2 * (2 * Real.sqrt q * (1 + Real.log q)) *
          (B0 + ((hi - lo : ℕ) : ℝ) * Bstep) := by
  classical
  set P : ℝ := 2 * Real.sqrt q * (1 + Real.log q) with hPdef
  have hP0 : 0 ≤ P := by
    rw [hPdef]
    have hlogq0 : 0 ≤ 1 + Real.log q := by
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
      have := Real.log_nonneg hq1
      linarith
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg q)) hlogq0
  have hpart : ∀ x : ℕ, lo ≤ x →
      ‖∑ y ∈ Finset.Icc lo x, χ (y : ZMod q)‖ ≤ 2 * P := by
    intro x hx
    have h1 := norm_sum_Icc_all_char_le_k7q2_m4w8q q hq χ hχ x
    have h0 := norm_sum_Icc_all_char_le_k7q2_m4w8q q hq χ hχ (lo - 1)
    have hu : Finset.Icc 1 (lo - 1) ∪ Finset.Icc lo x = Finset.Icc 1 x := by
      ext y
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    have hd : Disjoint (Finset.Icc 1 (lo - 1)) (Finset.Icc lo x) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [Finset.mem_Icc] at hy1 hy2
      omega
    have hsplit := Finset.sum_union (f := fun y : ℕ => χ (y : ZMod q)) hd
    rw [hu] at hsplit
    have hcur : ∑ y ∈ Finset.Icc lo x, χ (y : ZMod q)
        = (∑ y ∈ Finset.Icc 1 x, χ (y : ZMod q)) -
          (∑ y ∈ Finset.Icc 1 (lo - 1), χ (y : ZMod q)) := by
      rw [eq_sub_iff_add_eq]
      simpa [add_comm] using hsplit.symm
    rw [hcur]
    refine le_trans (norm_sub_le _ _) ?_
    linarith [h1, h0]
  have hform := abel_Icc_k7q2_m4w8q w (fun y => χ (y : ZMod q)) hlo (hi - lo)
  have hlo_eq : lo + (hi - lo) = hi := Nat.add_sub_of_le hlohi
  have hlast_eq : lo + (hi - lo) - 1 = hi - 1 := by omega
  rw [hlast_eq, hlo_eq] at hform
  rw [hform]
  have hSbound : ‖∑ x ∈ Finset.Icc lo hi, χ (x : ZMod q)‖ ≤ 2 * P := by
    simpa using hpart hi hlohi
  have hb1 : ‖w hi * (∑ x ∈ Finset.Icc lo hi, χ (x : ZMod q))‖ ≤ B0 * (2 * P) := by
    rw [norm_mul]
    exact mul_le_mul hsup hSbound (norm_nonneg _) hB0
  have hb2 : ‖∑ x ∈ Finset.Icc lo (hi - 1),
        (w (x + 1) - w x) * (∑ y ∈ Finset.Icc lo x, χ (y : ZMod q))‖
      ≤ (((hi - lo : ℕ) : ℝ) * Bstep) * (2 * P) := by
    have hcard : (Finset.Icc lo (hi - 1)).card = hi - lo := by
      rw [Nat.card_Icc]
      omega
    refine le_trans (norm_sum_le _ _) ?_
    have hterm : ∀ x ∈ Finset.Icc lo (hi - 1),
        ‖(w (x + 1) - w x) * (∑ y ∈ Finset.Icc lo x, χ (y : ZMod q))‖
          ≤ Bstep * (2 * P) := by
      intro x hx
      rw [Finset.mem_Icc] at hx
      rw [norm_mul]
      have hxle : lo ≤ x := hx.1
      have hxlt : x < hi := by omega
      have hs := hpart x hxle
      exact mul_le_mul (hstep x hxle hxlt) hs (norm_nonneg _) hBstep
    calc ∑ x ∈ Finset.Icc lo (hi - 1),
          ‖(w (x + 1) - w x) * (∑ y ∈ Finset.Icc lo x, χ (y : ZMod q))‖
        ≤ ∑ x ∈ Finset.Icc lo (hi - 1), (Bstep * (2 * P)) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Icc lo (hi - 1)).card : ℝ) * (Bstep * (2 * P)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (((hi - lo : ℕ) : ℝ) * Bstep) * (2 * P) := by
          rw [hcard]; ring
  calc ‖w hi * (∑ x ∈ Finset.Icc lo hi, χ (x : ZMod q)) -
        ∑ x ∈ Finset.Icc lo (hi - 1),
          (w (x + 1) - w x) * (∑ y ∈ Finset.Icc lo x, χ (y : ZMod q))‖
      ≤ ‖w hi * (∑ x ∈ Finset.Icc lo hi, χ (x : ZMod q))‖ +
        ‖∑ x ∈ Finset.Icc lo (hi - 1),
          (w (x + 1) - w x) * (∑ y ∈ Finset.Icc lo x, χ (y : ZMod q))‖ := norm_sub_le _ _
    _ ≤ B0 * (2 * P) + (((hi - lo : ℕ) : ℝ) * Bstep) * (2 * P) := add_le_add hb1 hb2
    _ = 2 * P * (B0 + ((hi - lo : ℕ) : ℝ) * Bstep) := by ring



private theorem mem_window_iff_k7q2_m4w8q {x u T : ℝ} (hx : 1 ≤ x) (hT : 1 ≤ T) (n : ℕ) :
    (n ∈ dyad x ∧
      u ∈ Set.Icc (-Real.log (n : ℝ) / (2 * Real.pi) - 1 / (2 * Real.pi * T))
                  (-Real.log (n : ℝ) / (2 * Real.pi)))
    ↔ max (Nat.floor x + 1) (Nat.ceil (Real.exp (-(2 * Real.pi * u + 1 / T)))) ≤ n ∧
      n ≤ min (Nat.floor (2 * x)) (Nat.floor (Real.exp (-2 * Real.pi * u))) := by
  constructor
  · rintro ⟨hdy, hu⟩
    simp only [dyad, Finset.mem_filter, Finset.mem_Icc] at hdy
    obtain ⟨⟨hn1, hn2⟩, hnx⟩ := hdy
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hx0 : 0 ≤ x := by linarith
    have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    simp only [Set.mem_Icc] at hu
    obtain ⟨hu1, hu2⟩ := hu
    have hpi2 : 0 < 2 * Real.pi := by positivity
    have hTne : T ≠ 0 := by linarith
    have hTpos : (0 : ℝ) < T := by linarith
    have hpi_ne : (2 * Real.pi) ≠ 0 := by positivity
    have hlog_upper : Real.log (n : ℝ) ≤ -2 * Real.pi * u := by
      have hm := mul_le_mul_of_nonneg_right hu2 (le_of_lt hpi2)
      have he : (-Real.log (n : ℝ) / (2 * Real.pi)) * (2 * Real.pi) = -Real.log (n : ℝ) := by
        field_simp [hpi_ne]
      nlinarith [hm, he]
    have hlog_lower : -(2 * Real.pi * u + 1 / T) ≤ Real.log (n : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hu1 (le_of_lt hpi2)
      have he : (-Real.log (n : ℝ) / (2 * Real.pi) - 1 / (2 * Real.pi * T)) * (2 * Real.pi)
          = -Real.log (n : ℝ) - 1 / T := by
        have hden : (2 * Real.pi * T) ≠ 0 := by positivity
        field_simp [hpi_ne, hden]
      nlinarith [hm, he]
    have hlefloor : Nat.floor x < n := (Nat.floor_lt hx0).mpr hnx
    have hfloorx : Nat.floor x + 1 ≤ n := by omega
    have hexpule : (n : ℝ) ≤ Real.exp (-2 * Real.pi * u) :=
      (Real.log_le_iff_le_exp hnpos).mp hlog_upper
    have hfloorB : n ≤ Nat.floor (Real.exp (-2 * Real.pi * u)) := Nat.le_floor hexpule
    have hexplow : Real.exp (-(2 * Real.pi * u + 1 / T)) ≤ (n : ℝ) :=
      (Real.le_log_iff_exp_le hnpos).mp hlog_lower
    have hceilA : Nat.ceil (Real.exp (-(2 * Real.pi * u + 1 / T))) ≤ n :=
      (Nat.ceil_le).mpr hexplow
    exact ⟨max_le hfloorx hceilA, le_min hn2 hfloorB⟩
  · rintro ⟨hlo, hhi⟩
    have h1 : Nat.floor x + 1 ≤ n := le_trans (le_max_left _ _) hlo
    have h2 : Nat.ceil (Real.exp (-(2 * Real.pi * u + 1 / T))) ≤ n :=
      le_trans (le_max_right _ _) hlo
    have h3 : n ≤ Nat.floor (2 * x) := le_trans hhi (min_le_left _ _)
    have h4 : n ≤ Nat.floor (Real.exp (-2 * Real.pi * u)) :=
      le_trans hhi (min_le_right _ _)
    have hn2 : 1 ≤ n := by
      have hfx : 1 ≤ Nat.floor x := by
        apply Nat.le_floor
        simpa using hx
      omega
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hnx : x < (n : ℝ) := by
      have hx0 : 0 ≤ x := by linarith
      exact (Nat.floor_lt hx0).mp (by omega : Nat.floor x < n)
    have hdy : n ∈ dyad x := by
      simp only [dyad, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hn2, h3⟩, hnx⟩
    have hA : Real.exp (-(2 * Real.pi * u + 1 / T)) ≤ (n : ℝ) := (Nat.ceil_le).mp h2
    have hB : (n : ℝ) ≤ Real.exp (-2 * Real.pi * u) :=
      (Nat.le_floor_iff (le_of_lt (Real.exp_pos _))).mp h4
    have hlog_upper : Real.log (n : ℝ) ≤ -2 * Real.pi * u :=
      (Real.log_le_iff_le_exp hnpos).mpr hB
    have hlog_lower : -(2 * Real.pi * u + 1 / T) ≤ Real.log (n : ℝ) :=
      (Real.le_log_iff_exp_le hnpos).mpr hA
    have hpi2 : 0 < 2 * Real.pi := by positivity
    have hTne : T ≠ 0 := by linarith
    have hTpos : (0 : ℝ) < T := by linarith
    have hpi_ne : (2 * Real.pi) ≠ 0 := by positivity
    have hu2 : u ≤ -Real.log (n : ℝ) / (2 * Real.pi) := by
      have hdiv : Real.log (n : ℝ) / (2 * Real.pi) ≤ -u := by
        rw [div_le_iff₀ hpi2]
        nlinarith [hlog_upper]
      have := neg_le_neg hdiv
      simpa [neg_div] using this
    have hu1 : -Real.log (n : ℝ) / (2 * Real.pi) - 1 / (2 * Real.pi * T) ≤ u := by
      have hneglog : -Real.log (n : ℝ) ≤ 2 * Real.pi * u + 1 / T := by linarith [hlog_lower]
      have hdiv : (-Real.log (n : ℝ) - 1 / T) / (2 * Real.pi) ≤ u := by
        rw [div_le_iff₀ hpi2]
        nlinarith [hneglog]
      have hsplit : (-Real.log (n : ℝ) - 1 / T) / (2 * Real.pi) =
          -Real.log (n : ℝ) / (2 * Real.pi) - 1 / (2 * Real.pi * T) := by
        have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        have hden : (2 * Real.pi * T) ≠ 0 := by positivity
        field_simp [hpi0, hden]
      rw [hsplit] at hdiv
      exact hdiv
    exact ⟨hdy, ⟨hu1, hu2⟩⟩

private theorem window_filter_eq_Icc_k7q2_m4w8q {x u T : ℝ} (hx : 1 ≤ x) (hT : 1 ≤ T) :
    (dyad x).filter (fun n : ℕ =>
        u ∈ Set.Icc (-Real.log (n : ℝ) / (2 * Real.pi) - 1 / (2 * Real.pi * T))
                    (-Real.log (n : ℝ) / (2 * Real.pi))) =
      Finset.Icc
        (max (Nat.floor x + 1) (Nat.ceil (Real.exp (-(2 * Real.pi * u + 1 / T)))))
        (min (Nat.floor (2 * x)) (Nat.floor (Real.exp (-2 * Real.pi * u)))) := by
  ext n
  rw [Finset.mem_filter, Finset.mem_Icc]
  exact mem_window_iff_k7q2_m4w8q hx hT n



private theorem log_two_x_le_k7q2_m4w8q {N : ℕ} {x : ℝ} (hN3 : (3 : ℝ) ≤ N)
    (hx1 : 1 ≤ x) (hxN : x ≤ (2 : ℝ) ^ 19 * (N : ℝ)) :
    Real.log (2 * x) ≤ 15 * Real.log (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hL1 : 1 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNpos]
    have := Real.exp_one_lt_d9
    linarith
  have hle : Real.log (2 * x) ≤ Real.log (2 * ((2 : ℝ) ^ 19 * (N : ℝ))) := by
    apply Real.log_le_log (by positivity)
    linarith
  have hprod : 2 * ((2 : ℝ) ^ 19 * (N : ℝ)) = (2 : ℝ) ^ 20 * (N : ℝ) := by
    have h2 : (2 : ℝ) ^ 20 = 2 * (2 : ℝ) ^ 19 := by norm_num
    rw [h2]; ring
  rw [hprod, Real.log_mul (by positivity) hNpos.ne', Real.log_pow] at hle
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hcast : ((20 : ℕ) : ℝ) = 20 := by norm_num
  rw [hcast] at hle
  nlinarith [hle, hL1, hlog2]

private theorem window_single_le_k7q2_m4w8q {N : ℕ} {q : ℕ} [NeZero q] (hq : 1 < q)
    {x : ℝ} (hx1 : 1 ≤ x) (hxN : x ≤ (2 : ℝ) ^ 19 * (N : ℝ)) (hN3 : (3 : ℝ) ≤ N)
    (j0 : ℕ) (hj0 : 1 ≤ j0 ∧ j0 ≤ 10)
    (T : ℝ) (hT : 1 ≤ T) (c : ℝ) (hc : |c| ≤ 2 * T)
    (hlogq : 1 + Real.log q ≤ 2 * Real.log N) (u : ℝ)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ‖LeanLab.BHP1997.Gallagher605.frequencyWindow (dyad x)
        (fun n => aj j0 n * χ (n : ZMod q) *
          ((n : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I))))
        (fun n : ℕ => -Real.log (n : ℝ) / (2 * Real.pi))
        (1 / (2 * Real.pi * T)) u‖
      ≤ 3000 * Real.sqrt q * (1 + Real.log q) * Real.log N / Real.sqrt x := by
  classical
  set L : ℝ := Real.log N with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < N)]
    have := Real.exp_one_lt_d9
    linarith
  have hL0 : 0 < L := by linarith
  have hTpos : 0 < T := by linarith
  have hx0 : 0 < x := by linarith
  have hlog2x := log_two_x_le_k7q2_m4w8q hN3 hx1 hxN
  have hlog2x' : Real.log (2 * x) ≤ 15 * L := by simpa [hLdef] using hlog2x
  have hlog2x16 : 1 + Real.log (2 * x) ≤ 16 * L := by linarith
  set freq : ℕ → ℝ := fun n => -Real.log (n : ℝ) / (2 * Real.pi) with hfreqdef
  set δ : ℝ := 1 / (2 * Real.pi * T) with hδdef
  set A : ℝ := Real.exp (-(2 * Real.pi * u + 1 / T)) with hAdef
  set B : ℝ := Real.exp (-2 * Real.pi * u) with hBdef
  set lo : ℕ := max (Nat.floor x + 1) (Nat.ceil A) with hldef
  set hi : ℕ := min (Nat.floor (2 * x)) (Nat.floor B) with hhidef
  have hfilter : (dyad x).filter (fun n : ℕ =>
        u ∈ Set.Icc (freq n - δ) (freq n)) = Finset.Icc lo hi := by
    have h := window_filter_eq_Icc_k7q2_m4w8q (x := x) (u := u) (T := T) hx1 hT
    simpa [hfreqdef, hδdef, hAdef, hBdef, hldef, hhidef] using h
  have hP0 : 0 ≤ 2 * Real.sqrt q * (1 + Real.log q) := by
    have hlogq0 : 0 ≤ 1 + Real.log q := by
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
      have := Real.log_nonneg hq1
      linarith
    positivity
  set P : ℝ := 2 * Real.sqrt q * (1 + Real.log q) with hPdef
  -- pointwise bound for each nonprincipal character
  have hchi : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖LeanLab.BHP1997.Gallagher605.frequencyWindow (dyad x)
          (fun n => aj j0 n * χ (n : ZMod q) *
            ((n : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I))))
          (fun n : ℕ => -Real.log (n : ℝ) / (2 * Real.pi))
          (1 / (2 * Real.pi * T)) u‖
        ≤ 3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x := by
    intro χ hχ
    set w : ℕ → ℂ := fun n => aj j0 n * ((n : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I)))
      with hwdef
    have hwin : LeanLab.BHP1997.Gallagher605.frequencyWindow (dyad x)
        (fun n => aj j0 n * χ (n : ZMod q) *
          ((n : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I))))
        freq δ u
        = ∑ n ∈ Finset.Icc lo hi, w n * χ (n : ZMod q) := by
      unfold LeanLab.BHP1997.Gallagher605.frequencyWindow
      have h1 : (∑ i ∈ dyad x,
          (Set.Icc (freq i - δ) (freq i)).indicator
            (fun _ => aj j0 i * χ (i : ZMod q) *
              ((i : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I)))) u)
          = ∑ i ∈ (dyad x).filter (fun n : ℕ => u ∈ Set.Icc (freq n - δ) (freq n)),
              aj j0 i * χ (i : ZMod q) *
                ((i : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I))) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hmem : u ∈ Set.Icc (freq i - δ) (freq i)
        · rw [Set.indicator_of_mem hmem, if_pos hmem]
        · rw [Set.indicator_of_notMem hmem, if_neg hmem]
      rw [h1, hfilter]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [hwdef]
      ring
    rw [hwin]
    by_cases hlohi : lo ≤ hi
    · have hdy_mem : ∀ n : ℕ, lo ≤ n → n ≤ hi → n ∈ dyad x ∧ x < (n : ℝ) ∧
          (n : ℝ) ≤ 2 * x := by
        intro n hln hnh
        have hlo_le : max (Nat.floor x + 1) (Nat.ceil A) ≤ n := by
          simpa [hldef] using hln
        have hhi_le : n ≤ min (Nat.floor (2 * x)) (Nat.floor B) := by
          simpa [hhidef] using hnh
        have h1n : Nat.floor x + 1 ≤ n := le_trans (le_max_left _ _) hlo_le
        have h2n : n ≤ Nat.floor (2 * x) := le_trans hhi_le (min_le_left _ _)
        have hxlt : x < (n : ℝ) := (Nat.floor_lt (by linarith : 0 ≤ x)).mp (by omega)
        have hnle : (n : ℝ) ≤ 2 * x :=
          le_trans (by exact_mod_cast h2n) (Nat.floor_le (by linarith : 0 ≤ 2 * x))
        have hn1 : 1 ≤ n := by
          have hfx : 1 ≤ Nat.floor x := by
            apply Nat.le_floor
            simpa using hx1
          omega
        have hdy : n ∈ dyad x := by
          simp only [dyad, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hn1, h2n⟩, hxlt⟩
        exact ⟨hdy, hxlt, hnle⟩
      have hlength : ((hi - lo : ℕ) : ℝ) ≤ 4 * x / T := by
        have hAc : A ≤ (Nat.ceil A : ℝ) := Nat.le_ceil A
        have hloA : A ≤ (lo : ℝ) := by
          have : (Nat.ceil A : ℝ) ≤ (lo : ℝ) := by
            norm_cast
            exact le_max_right _ _
          linarith
        have hhiB : (hi : ℝ) ≤ B := by
          have h1 : hi ≤ Nat.floor B := by rw [hhidef]; exact min_le_right _ _
          exact le_trans (by exact_mod_cast h1) (Nat.floor_le (le_of_lt (Real.exp_pos _)))
        have hA2x : A ≤ 2 * x := by
          have hlo_hi : (lo : ℝ) ≤ hi := by exact_mod_cast hlohi
          have hhi2x : (hi : ℝ) ≤ 2 * x := by
            have h1 : hi ≤ Nat.floor (2 * x) := by
              rw [hhidef]; exact min_le_left _ _
            exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by linarith : 0 ≤ 2 * x))
          linarith
        have hBA : B - A = A * (Real.exp (1 / T) - 1) := by
          have hBeq : B = A * Real.exp (1 / T) := by
            rw [hAdef, hBdef, ← Real.exp_add]
            congr 1
            ring
          rw [hBeq]
          ring
        have hexp : Real.exp (1 / T) - 1 ≤ 2 / T := by
          have hy0 : 0 < 1 / T := by positivity
          have hyle : |1 / T| ≤ 1 := by
            rw [abs_of_pos hy0]
            rw [div_le_one (by linarith : 0 < T)]
            exact hT
          have h := Real.abs_exp_sub_one_le hyle
          have hone : 0 < Real.exp (1 / T) - 1 := by
            have := Real.one_lt_exp_iff.mpr hy0
            linarith
          rw [abs_of_pos hone] at h
          rw [abs_of_pos hy0] at h
          have he2 : 2 * (1 / T) = 2 / T := by ring
          linarith [h, he2]
        have hBAle : B - A ≤ 4 * x / T := by
          have hA0 : 0 ≤ A := by rw [hAdef]; positivity
          have hmul := mul_le_mul_of_nonneg_left hexp hA0
          have hAe : A * Real.exp (1 / T) - A = A * (Real.exp (1 / T) - 1) := by ring
          rw [hBA]
          calc A * (Real.exp (1 / T) - 1) ≤ A * (2 / T) := hmul
            _ ≤ (2 * x) * (2 / T) := by
                apply mul_le_mul_of_nonneg_right hA2x (by positivity)
            _ = 4 * x / T := by ring
        have hcastsub : ((hi - lo : ℕ) : ℝ) = (hi : ℝ) - (lo : ℝ) := by
          rw [Nat.cast_sub hlohi]
        rw [hcastsub]
        calc (hi : ℝ) - (lo : ℝ) ≤ B - A := by linarith
          _ ≤ 4 * x / T := hBAle
      have hsup_w : ‖w hi‖ ≤ 16 * L / Real.sqrt x := by
        have hhi_dy := hdy_mem hi hlohi le_rfl
        have hhi1 : 1 ≤ hi := by
          have hx0 : 0 ≤ x := by linarith
          have hfx : 1 ≤ Nat.floor x := by
            apply Nat.le_floor
            simpa using hx1
          have hlo1 : Nat.floor x + 1 ≤ lo := by
            have : Nat.floor x + 1 ≤ max (Nat.floor x + 1) (Nat.ceil A) := le_max_left _ _
            simpa [hldef] using this
          omega
        have hhi_le2x : (hi : ℝ) ≤ 2 * x := hhi_dy.2.2
        have hlogn_le : Real.log (hi : ℝ) ≤ Real.log (2 * x) := by
          apply Real.log_le_log (by exact_mod_cast (by omega : 0 < hi)) hhi_le2x
        have haj_bound := norm_aj_le_k7q2_m4w8q hj0.1 hj0.2 hhi1
        have hpow_norm : ‖((hi : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I)))‖
            = 1 / Real.sqrt (hi : ℝ) := by
          rw [Complex.norm_natCast_cpow_of_pos (by omega)]
          have hre : (-(1 / 2 + (c : ℂ) * Complex.I)).re = -(1 / 2 : ℝ) := by
            simp [Complex.mul_re, Complex.add_re]
          rw [hre, Real.rpow_neg (Nat.cast_nonneg hi), Real.sqrt_eq_rpow]
          ring
        rw [hwdef]
        simp only
        rw [norm_mul, hpow_norm]
        have hsqrt_hi : Real.sqrt x ≤ Real.sqrt (hi : ℝ) :=
          Real.sqrt_le_sqrt hhi_dy.2.1.le
        have h1 : ‖aj j0 hi‖ ≤ 16 * L := by
          linarith [haj_bound, hlogn_le, hlog2x']
        calc ‖aj j0 hi‖ * (1 / Real.sqrt (hi : ℝ))
            ≤ (16 * L) * (1 / Real.sqrt x) := by
              apply mul_le_mul h1 _ (by positivity) (by positivity)
              exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hx0) hsqrt_hi
          _ = 16 * L / Real.sqrt x := by ring
      have hstep_w : ∀ n : ℕ, lo ≤ n → n < hi →
          ‖w (n + 1) - w n‖ ≤
            9 * (16 * L) / Real.sqrt x * min 1 (T / x) + 1 / (x * Real.sqrt x) := by
        intro n hln hnh
        have hn_dy := hdy_mem n hln (le_of_lt hnh)
        have hn1_eq : 1 ≤ n := by
          have hfx : 1 ≤ Nat.floor x := by
            apply Nat.le_floor
            simpa using hx1
          have hlo1 : Nat.floor x + 1 ≤ lo := by
            have : Nat.floor x + 1 ≤ max (Nat.floor x + 1) (Nat.ceil A) := le_max_left _ _
            simpa [hldef] using this
          omega
        have hn_x : x ≤ (n : ℝ) := le_of_lt hn_dy.2.1
        have hn2x : (n : ℝ) + 1 ≤ 2 * x := by
          have hn1_le_hi : n + 1 ≤ hi := by omega
          have hnh2 : n + 1 ≤ Nat.floor (2 * x) := by
            have hhi_le : hi ≤ Nat.floor (2 * x) := by
              have : min (Nat.floor (2 * x)) (Nat.floor B) ≤ Nat.floor (2 * x) := min_le_left _ _
              simpa [hhidef] using this
            omega
          have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
          rw [← hcast]
          exact le_trans (by exact_mod_cast hnh2) (Nat.floor_le (by linarith : 0 ≤ 2 * x))
        have hstep := norm_w_step_k7q2_m4w8q j0 hj0 n hn1_eq c T x hT hc hx1 hn_x hn2x
        have hmono : (1 + Real.log (2 * x)) * 9 / Real.sqrt x * min 1 (T / x)
            ≤ 9 * (16 * L) / Real.sqrt x * min 1 (T / x) := by
          have hmin0 : 0 ≤ min 1 (T / x) := le_min (by norm_num) (by positivity)
          have hA : 1 + Real.log (2 * x) ≤ 16 * L := hlog2x16
          have hcoef : (1 + Real.log (2 * x)) * 9 / Real.sqrt x
              ≤ 9 * (16 * L) / Real.sqrt x := by
            apply div_le_div_of_nonneg_right _ (Real.sqrt_pos.mpr hx0).le
            nlinarith
          exact mul_le_mul_of_nonneg_right hcoef hmin0
        have hrew : 9 * (1 + Real.log (2 * x)) / Real.sqrt x * min 1 (T / x) +
            1 / (x * Real.sqrt x) =
            (1 + Real.log (2 * x)) * 9 / Real.sqrt x * min 1 (T / x) +
            1 / (x * Real.sqrt x) := by ring
        rw [hwdef]
        simp only
        rw [hrew] at hstep
        exact le_trans hstep (add_le_add_left hmono (1 / (x * Real.sqrt x)))
      have habel := sum_Icc_char_weight_k7q2_m4w8q hq χ hχ (lo := lo) (hi := hi)
        (by
          have hx0 : 0 ≤ x := by linarith
          have hfx : 1 ≤ Nat.floor x := by
            apply Nat.le_floor
            simpa using hx1
          have : Nat.floor x + 1 ≤ lo := by
            have := le_max_left (Nat.floor x + 1) (Nat.ceil A)
            simpa [hldef] using this
          omega)
        hlohi w (by positivity : 0 ≤ 16 * L / Real.sqrt x)
        (by positivity : 0 ≤ 9 * (16 * L) / Real.sqrt x * min 1 (T / x) + 1 / (x * Real.sqrt x))
        hsup_w hstep_w
      have hlenT : ((hi - lo : ℕ) : ℝ) * (9 * (16 * L) / Real.sqrt x * min 1 (T / x) +
          1 / (x * Real.sqrt x)) ≤
          576 * L / Real.sqrt x + 4 / Real.sqrt x := by
        have h1 : ((hi - lo : ℕ) : ℝ) * (9 * (16 * L) / Real.sqrt x * min 1 (T / x))
            ≤ (4 * x / T) * (9 * (16 * L) / Real.sqrt x * min 1 (T / x)) := by
          apply mul_le_mul_of_nonneg_right hlength
          have hmin0 : 0 ≤ min 1 (T / x) := le_min (by norm_num) (by positivity)
          exact mul_nonneg (by positivity) hmin0
        have h2 : ((hi - lo : ℕ) : ℝ) * (1 / (x * Real.sqrt x))
            ≤ (4 * x / T) * (1 / (x * Real.sqrt x)) := by
          apply mul_le_mul_of_nonneg_right hlength
          positivity
        have h3 : (4 * x / T) * (9 * (16 * L) / Real.sqrt x * min 1 (T / x))
            = 576 * L / Real.sqrt x * ((x / T) * min 1 (T / x)) := by ring
        have h4 : (x / T) * min 1 (T / x) ≤ 1 := by
          by_cases hab : T / x ≤ 1
          · have hmin : min 1 (T / x) = T / x := min_eq_right hab
            rw [hmin]
            field_simp [hx0.ne', (by linarith : T ≠ 0)]
            norm_num
          · push_neg at hab
            have hmin : min 1 (T / x) = 1 := min_eq_left (le_of_lt hab)
            rw [hmin]
            have hxT : x ≤ T := by
              have hxT' : x < T := by
                have hxpos : 0 < x := hx0
                rwa [lt_div_iff₀ hxpos, one_mul] at hab
              linarith
            have : x / T ≤ 1 := by
              rw [div_le_one (by linarith : 0 < T)]
              exact hxT
            linarith
        have h5 : (4 * x / T) * (1 / (x * Real.sqrt x)) = 4 / (T * Real.sqrt x) := by
          field_simp [hx0.ne', (by linarith : T ≠ 0)]
        have h6 : 4 / (T * Real.sqrt x) ≤ 4 / Real.sqrt x := by
          have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
          apply div_le_div_of_nonneg_left (by norm_num) hs
          nlinarith
        calc ((hi - lo : ℕ) : ℝ) * (9 * (16 * L) / Real.sqrt x * min 1 (T / x) +
              1 / (x * Real.sqrt x))
            = ((hi - lo : ℕ) : ℝ) * (9 * (16 * L) / Real.sqrt x * min 1 (T / x)) +
              ((hi - lo : ℕ) : ℝ) * (1 / (x * Real.sqrt x)) := by ring
          _ ≤ (4 * x / T) * (9 * (16 * L) / Real.sqrt x * min 1 (T / x)) +
              (4 * x / T) * (1 / (x * Real.sqrt x)) := add_le_add h1 h2
          _ = 576 * L / Real.sqrt x * ((x / T) * min 1 (T / x)) +
              4 / (T * Real.sqrt x) := by rw [h3, h5]
          _ ≤ 576 * L / Real.sqrt x * 1 + 4 / Real.sqrt x := by
              have hbase : 0 ≤ 576 * L / Real.sqrt x := by positivity
              exact add_le_add (mul_le_mul_of_nonneg_left h4 hbase) h6
          _ ≤ 576 * L / Real.sqrt x + 4 / Real.sqrt x := by simp
      refine le_trans habel ?_
      have hinside : 16 * L / Real.sqrt x +
          ((hi - lo : ℕ) : ℝ) * (9 * (16 * L) / Real.sqrt x * min 1 (T / x) +
            1 / (x * Real.sqrt x)) ≤ 600 * L / Real.sqrt x := by
        have hstepA : 16 * L / Real.sqrt x +
            ((hi - lo : ℕ) : ℝ) * (9 * (16 * L) / Real.sqrt x * min 1 (T / x) +
              1 / (x * Real.sqrt x)) ≤
            16 * L / Real.sqrt x + (576 * L / Real.sqrt x + 4 / Real.sqrt x) := by
          linarith [hlenT]
        have hcomb : 16 * L / Real.sqrt x + (576 * L / Real.sqrt x + 4 / Real.sqrt x)
            = (16 * L + (576 * L + 4)) / Real.sqrt x := by
          field_simp [(Real.sqrt_pos.mpr hx0).ne']
        refine le_trans hstepA ?_
        rw [hcomb]
        apply div_le_div_of_nonneg_right _ (Real.sqrt_pos.mpr hx0).le
        linarith [hL1]
      have hfin := mul_le_mul_of_nonneg_left hinside (by positivity : 0 ≤ 2 * P)
      have heqP : 2 * P = 4 * Real.sqrt q * (1 + Real.log q) := by rw [hPdef]; ring
      calc 2 * (2 * Real.sqrt q * (1 + Real.log q)) *
            (16 * L / Real.sqrt x +
              ((hi - lo : ℕ) : ℝ) * (9 * (16 * L) / Real.sqrt x * min 1 (T / x) +
                1 / (x * Real.sqrt x)))
          = 2 * P * (16 * L / Real.sqrt x +
              ((hi - lo : ℕ) : ℝ) * (9 * (16 * L) / Real.sqrt x * min 1 (T / x) +
                1 / (x * Real.sqrt x))) := by rw [hPdef]
        _ ≤ 2 * P * (600 * L / Real.sqrt x) := hfin
        _ = 2400 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x := by
            rw [hPdef]; ring
        _ ≤ 3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x := by
            have hfac : 0 ≤ Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x := by
              have hlogq0 : 0 ≤ 1 + Real.log q := by
                have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
                have := Real.log_nonneg hq1; linarith
              positivity
            have hthis : 2400 * (Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) ≤
                3000 * (Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) := by
              exact mul_le_mul_of_nonneg_right (by norm_num) hfac
            calc 2400 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x
                = 2400 * (Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) := by ring
              _ ≤ 3000 * (Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) := hthis
              _ = 3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x := by ring
    · have hempty : Finset.Icc lo hi = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty, norm_zero]
      have hpos : 0 ≤ 3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x := by
        have hlogq0 : 0 ≤ 1 + Real.log q := by
          have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
          have := Real.log_nonneg hq1; linarith
        positivity
      exact hpos
  exact hchi χ hχ


private theorem uIoc_integral_shift_k7q2_m4w8q (f : ℝ → ℝ) (T2 : ℝ) :
    ∫ t in Set.uIoc T2 (2 * T2), f t =
      ∫ s in (-(|T2| / 2))..(|T2| / 2), f (3 * T2 / 2 + s) := by
  set T : ℝ := |T2| with hTdef
  have habs : 0 ≤ T := abs_nonneg T2
  have h1 : Set.uIoc T2 (2 * T2) = Set.Ioc (3 * T2 / 2 - T / 2) (3 * T2 / 2 + T / 2) := by
    rcases le_total 0 T2 with h | h
    · rw [Set.uIoc_of_le (by linarith : T2 ≤ 2 * T2), hTdef, abs_of_nonneg h]
      congr 1 <;> ring
    · rw [Set.uIoc_of_ge (by linarith : 2 * T2 ≤ T2), hTdef, abs_of_nonpos h]
      congr 1 <;> ring
  rw [h1, ← intervalIntegral.integral_of_le (by linarith : 3 * T2 / 2 - T / 2 ≤ 3 * T2 / 2 + T / 2)]
  rw [show (3 * T2 / 2 - T / 2 : ℝ) = 3 * T2 / 2 + (-(T / 2)) by ring]
  rw [show (3 * T2 / 2 + T / 2 : ℝ) = 3 * T2 / 2 + (T / 2) by ring]
  rw [← intervalIntegral.integral_comp_add_left (f := f) (a := -(T / 2)) (b := T / 2)
    (d := 3 * T2 / 2)]

set_option maxHeartbeats 800000 in
private theorem fj_window_moment_le_k7q2_m4w8q {N : ℕ} {A lam c1 c2 c3 : ℝ} {q : ℕ} [NeZero q]
    {Nv : Fin 20 → ℝ} {T2 : ℝ} {j : Fin 20}
    (hN3 : (3 : ℝ) ≤ N) (hc1 : 0 ≤ c1)
    (hH : Hyp2 c1 c2 c3 N A lam q) (hC : Cond35 N Nv)
    (hq_gt1 : 1 < q) (hj : j.val < 10) (hx1 : 1 ≤ Nv j) (hT1 : 1 ≤ |T2|) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in Set.uIoc T2 (2 * T2),
          ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2
      ≤ (10 : ℝ) ^ 12 * (Real.log N) ^ 6 * (q : ℝ) ^ 2 * |T2| ^ 2 / Nv j := by
  classical
  set L : ℝ := Real.log N with hLdef
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hNpos]
    have := Real.exp_one_lt_d9
    linarith
  have hL0 : 0 < L := by linarith
  let x : ℝ := Nv j
  have hx0 : 0 < x := by linarith
  have hsqrtx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hxN : x ≤ (2 : ℝ) ^ 19 * (N : ℝ) := cond35_x_le_k7q2_m4w8q hC
  have hx1' : 1 ≤ x := hx1
  have hTpos : 0 < |T2| := by linarith
  set T : ℝ := |T2| with hTdef
  have hT1' : 1 ≤ T := by rw [hTdef]; exact hT1
  set c : ℝ := 3 * T2 / 2 with hcdef
  have hc_bound : |c| ≤ 2 * T := by
    rw [hcdef, hTdef]
    rw [show 3 * T2 / 2 = (3 / 2 : ℝ) * T2 by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    nlinarith [abs_nonneg T2]
  have hqpos : 1 ≤ q := by
    have := NeZero.pos q
    omega
  -- q ≤ N, hence log q ≤ log N
  have hqN : (q : ℝ) ≤ (N : ℝ) := by
    obtain ⟨hA1, hA2, _, _, hqle, _⟩ := hH
    have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA1
    have hA_le_N : A ≤ (N : ℝ) := by
      calc A ≤ (N : ℝ) ^ (2 / 3 : ℝ) := hA2
        _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = N := Real.rpow_one _
    have hbase : 1 ≤ Real.log N := by rw [← hLdef]; exact hL1
    have hLneg : Real.log N ^ (-c1) ≤ 1 := by
      calc Real.log N ^ (-c1) ≤ Real.log N ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
        _ = 1 := Real.rpow_zero _
    have htau_le : A ^ 2 / (N : ℝ) * Real.log N ^ (-c1) ≤ (N : ℝ) := by
      have hA2N : A ^ 2 / (N : ℝ) ≤ (N : ℝ) := by
        rw [div_le_iff₀ hNpos]
        have : A ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ hA0.le hA_le_N 2
        nlinarith
      have hfac0 : 0 ≤ A ^ 2 / (N : ℝ) := by positivity
      calc A ^ 2 / (N : ℝ) * Real.log N ^ (-c1)
          ≤ A ^ 2 / (N : ℝ) * 1 := by
            apply mul_le_mul_of_nonneg_left hLneg hfac0
        _ = A ^ 2 / (N : ℝ) := mul_one _
        _ ≤ (N : ℝ) := hA2N
    exact le_trans hqle htau_le
  have hlogq_le : Real.log q ≤ Real.log N := by
    apply Real.log_le_log (by exact_mod_cast (by omega : 0 < q))
    exact hqN
  have hlogq : 1 + Real.log q ≤ 2 * L := by
    rw [hLdef]; linarith [hlogq_le, hL1]
  have hlogqN : 1 + Real.log q ≤ 2 * Real.log N := by
    rw [← hLdef]; exact hlogq
  -- support interval for the frequency window
  set aa : ℝ := -Real.log (2 * x) / (2 * Real.pi) - 1 / (2 * Real.pi * T) with haadef
  set bb : ℝ := -Real.log x / (2 * Real.pi) with hbbdef
  set J : Set ℝ := Set.Icc aa bb with hJdef
  have hvolJ : MeasureTheory.volume.real J ≤ 1 := by
    rw [hJdef, Real.volume_real_Icc, max_le_iff]
    constructor
    · have hle : bb - aa = Real.log 2 / (2 * Real.pi) + 1 / (2 * Real.pi * T) := by
        rw [haadef, hbbdef]
        have hlogmul : Real.log (2 * x) = Real.log 2 + Real.log x :=
          Real.log_mul (by norm_num) hx0.ne'
        rw [hlogmul]
        have hpi_ne : (2 * Real.pi) ≠ 0 := by positivity
        have hT0 : 0 < T := by linarith
        have hden : (2 * Real.pi * T) ≠ 0 := by positivity
        field_simp [hpi_ne, hden]
        ring
      rw [hle]
      have hpi3 : 3 < Real.pi := Real.pi_gt_three
      have hlog2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
      have hT0 : 0 < T := by linarith
      have h1 : Real.log 2 / (2 * Real.pi) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have h2 : 1 / (2 * Real.pi * T) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    · positivity
  -- the pointwise single-character window bound
  set freq : ℕ → ℝ := fun n => -Real.log (n : ℝ) / (2 * Real.pi) with hfreqdef
  set δ : ℝ := 1 / (2 * Real.pi * T) with hδdef
  have hδpos : 0 < δ := by rw [hδdef]; positivity
  have hpoint_win : ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ u : ℝ,
      ‖LeanLab.BHP1997.Gallagher605.frequencyWindow (dyad x)
          (fun n => aj (j.val + 1) n * χ (n : ZMod q) *
            ((n : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I))))
          freq δ u‖
        ≤ 3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x := by
    intro χ hχ u
    have h := window_single_le_k7q2_m4w8q hq_gt1 hx1' hxN hN3 (j.val + 1) ⟨by omega, by omega⟩
      T hT1' c hc_bound hlogqN u χ hχ
    simpa [hLdef, hfreqdef, hδdef] using h
  have hzero_out : ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ u : ℝ, u ∉ J →
      LeanLab.BHP1997.Gallagher605.frequencyWindow (dyad x)
          (fun n => aj (j.val + 1) n * χ (n : ZMod q) *
            ((n : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I))))
          freq δ u = 0 := by
    intro χ hχ u hu
    unfold LeanLab.BHP1997.Gallagher605.frequencyWindow
    apply Finset.sum_eq_zero
    intro n hn
    have hnot : u ∉ Set.Icc (freq n - δ) (freq n) := by
      intro huI
      apply hu
      simp only [dyad, Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨⟨hn1, hn2⟩, hnx⟩ := hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hnle2x : (n : ℝ) ≤ 2 * x :=
        le_trans (by exact_mod_cast hn2) (Nat.floor_le (by linarith : 0 ≤ 2 * x))
      simp only [Set.mem_Icc] at huI
      simp only [hfreqdef, hδdef] at huI
      obtain ⟨hu1, hu2⟩ := huI
      have hpi2 : 0 < 2 * Real.pi := by positivity
      have hlogn_le : Real.log (n : ℝ) ≤ Real.log (2 * x) :=
        Real.log_le_log hnpos hnle2x
      have hlogx_le : Real.log x ≤ Real.log (n : ℝ) :=
        Real.log_le_log hx0 (le_of_lt hnx)
      have hfreq_ge : -Real.log (2 * x) / (2 * Real.pi) ≤ -Real.log (n : ℝ) / (2 * Real.pi) := by
        have := div_le_div_of_nonneg_right (neg_le_neg hlogn_le) (le_of_lt hpi2)
        simpa [neg_div] using this
      have hfreq_le : -Real.log (n : ℝ) / (2 * Real.pi) ≤ -Real.log x / (2 * Real.pi) := by
        have := div_le_div_of_nonneg_right (neg_le_neg hlogx_le) (le_of_lt hpi2)
        simpa [neg_div] using this
      simp only [hJdef, Set.mem_Icc, haadef, hbbdef, hδdef, hfreqdef] at hu ⊢
      constructor
      · have := hfreq_ge
        linarith [hu1]
      · have := hfreq_le
        linarith [hu2]
    rw [Set.indicator_of_notMem hnot]
  -- bound each character's time integral
  have hchar : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
      ∫ t in Set.uIoc T2 (2 * T2),
          ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2
        ≤ Real.pi ^ 4 * T ^ 2 *
            (3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) ^ 2 := by
    intro χ hχmem
    have hχ : χ ≠ 1 := (Finset.mem_filter.mp hχmem).2
    set aχ : ℕ → ℂ := fun n => aj (j.val + 1) n * χ (n : ZMod q) *
      ((n : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I))) with haχdef
    set gχ : ℝ → ℝ := fun u => ‖LeanLab.BHP1997.Gallagher605.frequencyWindow (dyad x) aχ freq δ u‖ ^ 2
      with hgχdef
    -- pointwise bound and support of gχ
    have hg_bound : ∀ u : ℝ, gχ u ≤
        (3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) ^ 2 := by
      intro u
      have hb := hpoint_win χ hχ u
      have h0 := norm_nonneg (LeanLab.BHP1997.Gallagher605.frequencyWindow (dyad x) aχ freq δ u)
      have h1 := pow_le_pow_left₀ h0 hb 2
      simpa [hgχdef, haχdef] using h1
    have hg_zero : ∀ u : ℝ, u ∉ J → gχ u = 0 := by
      intro u hu
      have hz := hzero_out χ hχ u hu
      simp only [hgχdef, haχdef]
      rw [hz]
      norm_num
    -- integral over R equals integral over J and is bounded
    have hint_eq : ∫ u : ℝ, gχ u = ∫ u in J, gχ u :=
      (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun u hu => hg_zero u hu)).symm
    have hint_nonneg : 0 ≤ ∫ u in J, gχ u :=
      MeasureTheory.setIntegral_nonneg_of_ae (Filter.Eventually.of_forall (fun u => by
        simp only [hgχdef]
        positivity))
    have hJmeas : MeasureTheory.volume J < ⊤ := by
      rw [hJdef, Real.volume_Icc]
      exact ENNReal.ofReal_lt_top
    have hint_bound : ‖∫ u in J, gχ u‖ ≤
        (3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) ^ 2 *
          MeasureTheory.volume.real J := by
      apply MeasureTheory.norm_setIntegral_le_of_norm_le_const hJmeas
      intro u huJ
      have hb := hg_bound u
      have hnn : 0 ≤ gχ u := by simp [hgχdef]
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact hb
    have hint_le : ∫ u : ℝ, gχ u ≤
        (3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) ^ 2 := by
      rw [hint_eq]
      have h1 : ∫ u in J, gχ u ≤
          (3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) ^ 2 *
            MeasureTheory.volume.real J := by
        have := hint_bound
        rw [Real.norm_eq_abs, abs_of_nonneg hint_nonneg] at this
        exact this
      have hC0 : 0 ≤ (3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) ^ 2 := by
        positivity
      calc ∫ u in J, gχ u
          ≤ (3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) ^ 2 *
              MeasureTheory.volume.real J := h1
        _ ≤ (3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) ^ 2 * 1 := by
            apply mul_le_mul_of_nonneg_left hvolJ hC0
        _ = (3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) ^ 2 := mul_one _
    -- shift the time interval and compare with the frequency polynomial
    have htime_shift : ∫ t in Set.uIoc T2 (2 * T2),
          ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2
        = ∫ s in (-(T / 2))..(T / 2),
            ‖fj (j.val + 1) (Nv j) χ (1 / 2 + ((c + s : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
      have h := uIoc_integral_shift_k7q2_m4w8q
        (fun t : ℝ => ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2) T2
      have hT2 : |T2| = T := hTdef.symm
      have hc3 : 3 * T2 / 2 = c := hcdef.symm
      simpa [hT2, hc3] using h
    have hpoly : ∀ s : ℝ,
        fj (j.val + 1) (Nv j) χ (1 / 2 + ((c + s : ℝ) : ℂ) * Complex.I)
          = ∑ n ∈ dyad x, aχ n * LeanLab.PNTPort.LargeSieve.e (freq n * s) := by
      intro s
      unfold fj
      refine Finset.sum_congr rfl fun n hn => ?_
      have hmem := Finset.mem_filter.mp hn
      have hnIcc := Finset.mem_Icc.mp hmem.1
      have hn1 : 1 ≤ n := hnIcc.1
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      rw [haχdef]
      simp only
      have hsplit : (-(1 / 2 + ((c + s : ℝ) : ℂ) * Complex.I))
          = (-(1 / 2 + (c : ℂ) * Complex.I)) + (-(((s : ℝ) : ℂ) * Complex.I)) := by
        push_cast; ring
      rw [hsplit, Complex.cpow_add _ _ hn0]
      have he : ((n : ℂ) ^ (-(((s : ℝ) : ℂ) * Complex.I)))
          = LeanLab.PNTPort.LargeSieve.e (freq n * s) := by
        rw [Complex.cpow_def_of_ne_zero hn0, ← Complex.natCast_log]
        unfold LeanLab.PNTPort.LargeSieve.e
        rw [hfreqdef]
        congr 1
        push_cast
        have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        field_simp [hpi0]
      rw [he]
      ring
    have htime_poly : ∫ s in (-(T / 2))..(T / 2),
          ‖fj (j.val + 1) (Nv j) χ (1 / 2 + ((c + s : ℝ) : ℂ) * Complex.I)‖ ^ 2
        = ∫ s in (-(T / 2))..(T / 2),
            ‖∑ n ∈ dyad x, aχ n * LeanLab.PNTPort.LargeSieve.e (freq n * s)‖ ^ 2 := by
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp only
      rw [hpoly s]
    have hδT : δ * (T / 2) ≤ 1 / 2 := by
      rw [hδdef]
      have hTpos : 0 < T := by linarith
      have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      field_simp [hTpos.ne', hpi0]
      linarith [Real.pi_gt_three]
    have hgall := LeanLab.BHP1997.Gallagher605.gallagher_window_smoothing
      (dyad x) aχ freq hδpos (by linarith : 0 ≤ T / 2) hδT
    have hcoef : Real.pi ^ 2 / (4 * δ ^ 2) = Real.pi ^ 4 * T ^ 2 := by
      rw [hδdef]
      have hT0 : T ≠ 0 := by linarith
      have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      field_simp [hpi0, hT0]
      ring
    rw [htime_shift, htime_poly]
    calc ∫ s in (-(T / 2))..(T / 2),
          ‖∑ n ∈ dyad x, aχ n * LeanLab.PNTPort.LargeSieve.e (freq n * s)‖ ^ 2
        ≤ Real.pi ^ 2 / (4 * δ ^ 2) * ∫ u : ℝ, ‖LeanLab.BHP1997.Gallagher605.frequencyWindow (dyad x) aχ freq δ u‖ ^ 2 := hgall
      _ = Real.pi ^ 4 * T ^ 2 * ∫ u : ℝ, gχ u := by
          rw [hcoef]
      _ ≤ Real.pi ^ 4 * T ^ 2 *
            (3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) ^ 2 := by
          apply mul_le_mul_of_nonneg_left hint_le
          positivity
  -- sum over the characters
  have hsum := Finset.sum_le_sum hchar
  have hcard : (((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1)).card : ℝ) ≤ q := by
    have h1 : ((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1)).card ≤
        Fintype.card (DirichletCharacter ℂ q) := by
      rw [← Finset.card_univ]; exact Finset.card_filter_le _ _
    have h2 : Fintype.card (DirichletCharacter ℂ q) = Nat.totient q := by
      simpa only [Nat.card_eq_fintype_card] using
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    have h3 : Nat.totient q ≤ q := Nat.totient_le q
    exact_mod_cast le_trans h1 (h2 ▸ h3)
  have hsum_const : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
      Real.pi ^ 4 * T ^ 2 *
        (3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) ^ 2
      = (((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1)).card : ℝ) *
        (Real.pi ^ 4 * T ^ 2 *
          (3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) ^ 2) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  refine le_trans hsum ?_
  rw [hsum_const]
  have hstep1 : (((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1)).card : ℝ) *
        (Real.pi ^ 4 * T ^ 2 *
          (3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) ^ 2)
      ≤ (q : ℝ) * (Real.pi ^ 4 * T ^ 2 *
          (3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) ^ 2) := by
    apply mul_le_mul_of_nonneg_right hcard
    positivity
  refine le_trans hstep1 ?_
  have hsqx : (3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) ^ 2
      = (3000 : ℝ) ^ 2 * (q : ℝ) * (1 + Real.log q) ^ 2 * L ^ 2 / x := by
    have hsq : (Real.sqrt q) ^ 2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
    have hsx : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx0.le
    rw [div_pow, mul_pow, mul_pow, mul_pow, hsq, hsx]
  have hlogq_sq : (1 + Real.log q) ^ 2 ≤ 4 * L ^ 2 := by
    have h0 : 0 ≤ 1 + Real.log q := by
      have hlogq0 : 0 ≤ Real.log q :=
        Real.log_nonneg (by exact_mod_cast (le_of_lt hq_gt1))
      linarith
    have hle := pow_le_pow_left₀ h0 hlogq 2
    have h4 : (2 * L) ^ 2 = 4 * L ^ 2 := by ring
    rwa [h4] at hle
  have hLle6 : L ^ 4 ≤ L ^ 6 := by
    have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
    have hL4 : 0 ≤ L ^ 4 := pow_nonneg hL0.le 4
    calc L ^ 4 = L ^ 4 * 1 := by ring
      _ ≤ L ^ 4 * L ^ 2 := mul_le_mul_of_nonneg_left hL2 hL4
      _ = L ^ 6 := by ring
  have hconst : Real.pi ^ 4 * (3000 : ℝ) ^ 2 * 4 ≤ (10 : ℝ) ^ 12 := by
    have hpi4 : Real.pi ≤ 4 := by linarith [Real.pi_lt_four]
    have hpi4pow : Real.pi ^ 4 ≤ 256 := by
      calc Real.pi ^ 4 ≤ (4 : ℝ) ^ 4 :=
            pow_le_pow_left₀ (le_of_lt Real.pi_pos) hpi4 4
        _ = 256 := by norm_num
    nlinarith [hpi4pow]
  rw [hsqx]
  calc (q : ℝ) * (Real.pi ^ 4 * T ^ 2 *
          ((3000 : ℝ) ^ 2 * (q : ℝ) * (1 + Real.log q) ^ 2 * L ^ 2 / x))
      = Real.pi ^ 4 * (3000 : ℝ) ^ 2 * ((1 + Real.log q) ^ 2) *
          (q : ℝ) ^ 2 * T ^ 2 * L ^ 2 / x := by ring
    _ ≤ Real.pi ^ 4 * (3000 : ℝ) ^ 2 * (4 * L ^ 2) *
          (q : ℝ) ^ 2 * T ^ 2 * L ^ 2 / x := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hT2 : 0 ≤ T ^ 2 := sq_nonneg T
        have hq2 : 0 ≤ (q : ℝ) ^ 2 := sq_nonneg _
        have hbase : 0 ≤ Real.pi ^ 4 * (3000 : ℝ) ^ 2 * (q : ℝ) ^ 2 * T ^ 2 * L ^ 2 := by
          positivity
        have hmul := mul_le_mul_of_nonneg_left hlogq_sq hbase
        nlinarith [hmul]
    _ = (Real.pi ^ 4 * (3000 : ℝ) ^ 2 * 4) * (q : ℝ) ^ 2 * T ^ 2 * L ^ 4 / x := by ring
    _ ≤ (10 : ℝ) ^ 12 * (q : ℝ) ^ 2 * T ^ 2 * L ^ 4 / x := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hbase : 0 ≤ (q : ℝ) ^ 2 * T ^ 2 * L ^ 4 := by positivity
        calc (Real.pi ^ 4 * (3000 : ℝ) ^ 2 * 4) * (q : ℝ) ^ 2 * T ^ 2 * L ^ 4
            = (Real.pi ^ 4 * (3000 : ℝ) ^ 2 * 4) * ((q : ℝ) ^ 2 * T ^ 2 * L ^ 4) := by ring
          _ ≤ (10 : ℝ) ^ 12 * ((q : ℝ) ^ 2 * T ^ 2 * L ^ 4) :=
                mul_le_mul_of_nonneg_right hconst hbase
          _ = (10 : ℝ) ^ 12 * (q : ℝ) ^ 2 * T ^ 2 * L ^ 4 := by ring
    _ ≤ (10 : ℝ) ^ 12 * (q : ℝ) ^ 2 * T ^ 2 * L ^ 6 / x := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hbase : 0 ≤ (10 : ℝ) ^ 12 * (q : ℝ) ^ 2 * T ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_left hLle6 hbase
    _ = (10 : ℝ) ^ 12 * L ^ 6 * (q : ℝ) ^ 2 * |T2| ^ 2 / Nv j := by
        rw [hTdef]; ring


/-- LEAF: Proposition 1 for (3.12), page 269 last paragraph with page 266: for `j₀ ≤ 10` in the
paper's numbering, here `j.val < 10`, and `N_{j₀} ≥ N A⁻¹ L^{c₅}`, Perron's formula for `f_{j₀}`
with `c = 1/2 + L⁻¹`, the shift to the line `Re w = 0` with Lemma 7, Cauchy in `v` and the usual
second power moment `Σ_χ ∫_{T₂}^{2T₂} |L'(1/2+it, χ)|² dt ≪ q|T₂| L^c` in place of Lemma 2 give
`Σ_{χ≠χ₀} ∫_{T₂}^{2T₂} |f_{j₀}(1/2+it, χ)|² dt ≪ q|T₂| L^{c₈}` for `T₀ ≤ |T₂| ≤ 2T`. The power
`c₈` is fixed before `ε` and `c₅`; for (3.11) the paper has `L⁵`. Class HARD. -/
theorem f_j0_moment_312_leaf_S9_m4w8q : ∃ c8 : ℝ, 0 ≤ c8 ∧ ∀ ε : ℝ, 0 < ε → ∃ c5m : ℝ, 0 < c5m ∧
    ∀ c5 ≥ c5m, ∃ c1m : ℝ, ∀ c1 ≥ c1m, ∃ c2m : ℝ, ∀ c2 ≥ c2m, ∃ c3 : ℝ, 0 < c3 ∧ ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (T2 : ℝ) (j : Fin 20),
      N₀ ≤ N → Hyp2 c1 c2 c3 N A lam q → Cond35 N Nv → T0cut N A lam ≤ |T2| →
      |T2| ≤ 2 * Tcut q N A lam ε → j.val < 10 → (N : ℝ) / A * Real.log N ^ c5 ≤ Nv j →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in Set.uIoc T2 (2 * T2), ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2
        ≤ K * Real.log N ^ c8 * q * |T2| := by
  -- Two complementary bounds for the single-block moment: the proved mean value LEAF
  -- `mv_FJ_312_leaf_S9_m4w8q` gives `K_B (q|T2| + Nv j) L^{c7}`, while the frequency-window
  -- argument `fj_window_moment_le_k7q2_m4w8q` gives `Cw L^6 q^2 |T2|^2 / Nv j`.  If
  -- `Nv j ≤ q|T2|` the first bound is `≤ 2 K_B L^{c7} q|T2|`; if `q|T2| < Nv j` the
  -- second is `≤ Cw L^6 q|T2|`.  The two cases cover all parameters.
  obtain ⟨c7, hc7, KB, N0B, hMV⟩ := mv_FJ_312_leaf_S9_m4w8q
  refine ⟨max c7 6 + 1, by linarith [le_max_right c7 6], fun ε _ => ⟨1, one_pos, fun c5 hc5 =>
    ⟨0, fun c1 hc1 => ⟨0, fun c2 hc2 => ⟨1, one_pos,
      max (2 * max KB 0) ((10 : ℝ) ^ 12), max N0B 3, ?_⟩⟩⟩⟩⟩
  intro N A lam q _ Nv T2 j hN0 hH hC hT0 hT' hj hjN
  have hN3 : (3 : ℝ) ≤ N := le_trans (le_max_right _ _) hN0
  have hNB : N0B ≤ N := le_trans (le_max_left _ _) hN0
  set L := Real.log N with hLdef
  have hNpos : (0 : ℝ) < N := by linarith
  have hL : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hNpos]
    have := Real.exp_one_lt_d9; linarith
  have hL0 : 0 < L := by linarith
  have hH' := hH
  obtain ⟨hA1, hA2, _, _, _, _⟩ := hH'
  have hA : 0 < A := lt_of_lt_of_le (by positivity) hA1
  have hNgeA : A ≤ (N : ℝ) := by
    calc A ≤ (N : ℝ) ^ (2 / 3 : ℝ) := hA2
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = N := Real.rpow_one _
  have hTH : (N : ℝ) / A ≤ |T2| := le_trans (T0cut_ge_H_S9_m4w8q hA hNpos.le) hT0
  have hT1 : (1 : ℝ) ≤ |T2| := by
    have h1 : (1 : ℝ) * A ≤ (N : ℝ) := by rw [one_mul]; exact hNgeA
    exact le_trans ((le_div_iff₀ hA).mpr h1) hTH
  have hHge : 1 ≤ (N : ℝ) / A := by
    rw [le_div_iff₀ hA, one_mul]
    exact hNgeA
  have hLc5 : 1 ≤ L ^ c5 := Real.one_le_rpow hL (by linarith : 0 ≤ c5)
  have hx1 : 1 ≤ Nv j := by
    have hmul : 1 ≤ (N : ℝ) / A * L ^ c5 := one_le_mul_of_one_le_of_one_le hHge hLc5
    exact le_trans hmul hjN
  have hc1' : 0 ≤ c1 := hc1
  have hc8ge7 : c7 ≤ max c7 6 + 1 := by linarith [le_max_left c7 6]
  have hc8ge6 : (6 : ℝ) ≤ max c7 6 + 1 := by linarith [le_max_right c7 6]
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have hTabs : 0 ≤ |T2| := abs_nonneg T2
  by_cases hq1 : q = 1
  · subst q
    have hempty : (Finset.univ : Finset (DirichletCharacter ℂ 1)).filter (· ≠ 1) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro χ _
      intro h
      exact h (Subsingleton.elim χ 1)
    have hK0 : 0 ≤ max (2 * max KB 0) ((10 : ℝ) ^ 12) :=
      le_trans (by norm_num) (le_max_right _ _)
    have hLp : 0 ≤ L ^ (max c7 6 + 1) := Real.rpow_nonneg hL0.le _
    have hRHS : 0 ≤ max (2 * max KB 0) ((10 : ℝ) ^ 12) * L ^ (max c7 6 + 1) *
        ((1 : ℕ) : ℝ) * |T2| := by
      have h1 : (0 : ℝ) ≤ ((1 : ℕ) : ℝ) := by norm_num
      exact mul_nonneg (mul_nonneg (mul_nonneg hK0 hLp) h1) hTabs
    rw [hempty, Finset.sum_empty]
    simpa using hRHS
  have hq_gt1 : 1 < q := by
    have := NeZero.pos q
    omega
  by_cases hcase : Nv j ≤ (q : ℝ) * |T2|
  · have hmv := hMV N q Nv {j} T2 hNB hC hT1
    simp only [Finset.prod_singleton] at hmv
    rw [← hLdef] at hmv
    refine le_trans hmv ?_
    have hLc7le : L ^ c7 ≤ L ^ (max c7 6 + 1) :=
      Real.rpow_le_rpow_of_exponent_le hL hc8ge7
    have hLc0 : 0 ≤ L ^ c7 := Real.rpow_nonneg hL0.le _
    have hsum0 : 0 ≤ (q : ℝ) * |T2| + Nv j := by positivity
    have hKBle : KB ≤ max KB 0 := le_max_left _ _
    have h1 : KB * ((q : ℝ) * |T2| + Nv j) * L ^ c7
        ≤ (max KB 0) * ((q : ℝ) * |T2| + Nv j) * L ^ c7 := by
      apply mul_le_mul_of_nonneg_right _ hLc0
      exact mul_le_mul_of_nonneg_right hKBle hsum0
    have h2 : (max KB 0) * ((q : ℝ) * |T2| + Nv j) * L ^ c7
        ≤ (max KB 0) * (2 * ((q : ℝ) * |T2|)) * L ^ c7 := by
      apply mul_le_mul_of_nonneg_right ?_ hLc0
      exact mul_le_mul_of_nonneg_left (by linarith [hcase]) (le_max_right KB 0)
    have h3 : (max KB 0) * (2 * ((q : ℝ) * |T2|)) * L ^ c7
        = (2 * max KB 0) * (((q : ℝ) * |T2|)) * L ^ c7 := by ring
    have h4 : (2 * max KB 0) * (((q : ℝ) * |T2|)) * L ^ c7
        ≤ max (2 * max KB 0) ((10 : ℝ) ^ 12) * (((q : ℝ) * |T2|)) *
          L ^ (max c7 6 + 1) := by
      have hKle : 2 * max KB 0 ≤ max (2 * max KB 0) ((10 : ℝ) ^ 12) := le_max_left _ _
      have hfac0 : 0 ≤ ((q : ℝ) * |T2|) := by positivity
      have hLc0' : 0 ≤ L ^ (max c7 6 + 1) := Real.rpow_nonneg hL0.le _
      have hstep1 : (2 * max KB 0) * (((q : ℝ) * |T2|)) * L ^ c7
          ≤ (2 * max KB 0) * (((q : ℝ) * |T2|)) * L ^ (max c7 6 + 1) := by
        apply mul_le_mul_of_nonneg_left hLc7le
        exact mul_nonneg (mul_nonneg (by norm_num) (le_max_right KB 0)) (by positivity)
      have hstep2 : (2 * max KB 0) * (((q : ℝ) * |T2|)) * L ^ (max c7 6 + 1)
          ≤ max (2 * max KB 0) ((10 : ℝ) ^ 12) * (((q : ℝ) * |T2|)) *
            L ^ (max c7 6 + 1) := by
        have hnonneg : 0 ≤ (((q : ℝ) * |T2|)) * L ^ (max c7 6 + 1) := by positivity
        have hstep2a := mul_le_mul_of_nonneg_right hKle hnonneg
        calc (2 * max KB 0) * (((q : ℝ) * |T2|)) * L ^ (max c7 6 + 1)
            = (2 * max KB 0) * ((((q : ℝ) * |T2|)) * L ^ (max c7 6 + 1)) := by ring
          _ ≤ max (2 * max KB 0) ((10 : ℝ) ^ 12) *
              ((((q : ℝ) * |T2|)) * L ^ (max c7 6 + 1)) := hstep2a
          _ = max (2 * max KB 0) ((10 : ℝ) ^ 12) * (((q : ℝ) * |T2|)) *
              L ^ (max c7 6 + 1) := by ring
      exact le_trans hstep1 hstep2
    calc KB * ((q : ℝ) * |T2| + Nv j) * L ^ c7
        ≤ max (2 * max KB 0) ((10 : ℝ) ^ 12) * (((q : ℝ) * |T2|)) *
            L ^ (max c7 6 + 1) := le_trans h1 (le_trans h2 (le_trans (le_of_eq h3) h4))
      _ = max (2 * max KB 0) ((10 : ℝ) ^ 12) * L ^ (max c7 6 + 1) * q * |T2| := by
          ring
  · push_neg at hcase
    have hwin := fj_window_moment_le_k7q2_m4w8q hN3 hc1' hH hC hq_gt1 hj hx1 hT1
    rw [← hLdef] at hwin
    rw [← Real.rpow_natCast L 6] at hwin
    refine le_trans hwin ?_
    have hL6le8 : L ^ (6 : ℝ) ≤ L ^ (max c7 6 + 1) := by
      apply Real.rpow_le_rpow_of_exponent_le hL hc8ge6
    -- since q|T2| < Nv j, q²|T2|²/Nv j ≤ q|T2|
    have hratio : (q : ℝ) ^ 2 * |T2| ^ 2 / Nv j ≤ (q : ℝ) * |T2| := by
      have hx0 : 0 < Nv j := by linarith
      rw [div_le_iff₀ hx0]
      have hqT : (q : ℝ) * |T2| ≤ Nv j := le_of_lt hcase
      have hnonneg : 0 ≤ (q : ℝ) * |T2| := by positivity
      have hsq : ((q : ℝ) * |T2|) ^ 2 ≤ ((q : ℝ) * |T2|) * Nv j := by
        nlinarith [mul_nonneg hnonneg (sub_nonneg.mpr hqT)]
      calc (q : ℝ) ^ 2 * |T2| ^ 2 = ((q : ℝ) * |T2|) ^ 2 := by ring
        _ ≤ ((q : ℝ) * |T2|) * Nv j := hsq
    have hstep : (10 : ℝ) ^ 12 * L ^ (6 : ℝ) * (q : ℝ) ^ 2 * |T2| ^ 2 / Nv j
        ≤ (10 : ℝ) ^ 12 * L ^ (max c7 6 + 1) * (q : ℝ) * |T2| := by
      have hC0 : 0 ≤ (10 : ℝ) ^ 12 * L ^ (6 : ℝ) := by positivity
      have h := mul_le_mul_of_nonneg_left hratio hC0
      have heq1 : (10 : ℝ) ^ 12 * L ^ (6 : ℝ) * ((q : ℝ) ^ 2 * |T2| ^ 2 / Nv j)
          = (10 : ℝ) ^ 12 * L ^ (6 : ℝ) * (q : ℝ) ^ 2 * |T2| ^ 2 / Nv j := by ring
      have heq2 : (10 : ℝ) ^ 12 * L ^ (6 : ℝ) * ((q : ℝ) * |T2|)
          = (10 : ℝ) ^ 12 * L ^ (6 : ℝ) * (q : ℝ) * |T2| := by ring
      rw [heq1, heq2] at h
      have h2 : (10 : ℝ) ^ 12 * L ^ (6 : ℝ) * (q : ℝ) * |T2| ≤
          (10 : ℝ) ^ 12 * L ^ (max c7 6 + 1) * (q : ℝ) * |T2| := by
        have hC := mul_le_mul_of_nonneg_left hL6le8 (by norm_num : (0 : ℝ) ≤ (10 : ℝ) ^ 12)
        have hmul := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ (q : ℝ) * |T2|)
        calc (10 : ℝ) ^ 12 * L ^ (6 : ℝ) * (q : ℝ) * |T2|
            = (10 : ℝ) ^ 12 * L ^ (6 : ℝ) * ((q : ℝ) * |T2|) := by ring
          _ ≤ (10 : ℝ) ^ 12 * L ^ (max c7 6 + 1) * ((q : ℝ) * |T2|) := hmul
          _ = (10 : ℝ) ^ 12 * L ^ (max c7 6 + 1) * (q : ℝ) * |T2| := by ring
      exact le_trans h h2
    refine le_trans hstep ?_
    have hKle : (10 : ℝ) ^ 12 ≤ max (2 * max KB 0) ((10 : ℝ) ^ 12) := le_max_right _ _
    have hnonneg : 0 ≤ L ^ (max c7 6 + 1) * (q : ℝ) * |T2| := by positivity
    have hmul := mul_le_mul_of_nonneg_right hKle hnonneg
    have hrew : max (2 * max KB 0) ((10 : ℝ) ^ 12) * L ^ (max c7 6 + 1) *
        (q : ℝ) * |T2|
        = max (2 * max KB 0) ((10 : ℝ) ^ 12) * (L ^ (max c7 6 + 1) *
          (q : ℝ) * |T2|) := by ring
    calc (10 : ℝ) ^ 12 * L ^ (max c7 6 + 1) * (q : ℝ) * |T2|
        = (10 : ℝ) ^ 12 * (L ^ (max c7 6 + 1) * (q : ℝ) * |T2|) := by ring
      _ ≤ max (2 * max KB 0) ((10 : ℝ) ^ 12) *
            (L ^ (max c7 6 + 1) * (q : ℝ) * |T2|) := hmul
      _ = max (2 * max KB 0) ((10 : ℝ) ^ 12) * L ^ (max c7 6 + 1) *
            (q : ℝ) * |T2| := by ring

/-- PROVED, page 266: by (3.5), an `N_{j₀} ≥ N A⁻¹ L^{c₅}` has `j₀ ≤ 10`, since
`N_j ≤ N^{1/10}` for `j > 10` while `N A⁻¹ ≥ N^{1/3}` for `A ≤ N^{2/3}`. -/
theorem j0_le_ten_312_S9_m4w8q {N : ℕ} {A c5 : ℝ} {Nv : Fin 20 → ℝ} {j : Fin 20} (hN : 1 < (N : ℝ))
    (hA : 0 < A) (hA2 : A ≤ (N : ℝ) ^ (2 / 3 : ℝ)) (hc5 : 1 ≤ Real.log N ^ c5)
    (hC : Cond35 N Nv) (hj : (N : ℝ) / A * Real.log N ^ c5 ≤ Nv j) : j.val < 10 := by
  by_contra h
  push_neg at h
  have h1 := hC.2.2.2 j h
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have h3 : (N : ℝ) ^ (1 / 3 : ℝ) ≤ N / A := by
    rw [le_div_iff₀ hA]
    calc (N : ℝ) ^ (1 / 3 : ℝ) * A ≤ (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left hA2 (by positivity)
      _ = N := by rw [← Real.rpow_add (by linarith)]; norm_num
  have h4 : (N : ℝ) ^ (1 / 10 : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hN (by norm_num)
  have h5 : (N : ℝ) / A ≤ (N : ℝ) / A * Real.log N ^ c5 :=
    le_mul_of_one_le_right (by positivity) hc5
  linarith

/-- PROVED, page 267 top, read for (3.12): with `a = qT`, `T ≥ N/A` and `M ≤ A L^{-c₅}`,
`a (a + M) ≤ 2 q N (T A / N)² L^{-E}` once `c₁, c₅ ≥ E`. -/
theorem prop1_312_arith_S9_m4w8q {N : ℕ} {A q L E c1 c5 M T : ℝ} (hL : 1 ≤ L) (hA : 0 < A)
    (hN : 0 < (N : ℝ)) (hq0 : 0 < q) (hc1 : E ≤ c1) (hc5 : E ≤ c5)
    (hq2 : q ≤ A ^ 2 / N * L ^ (-c1)) (hT : N / A ≤ T) (hM : 0 ≤ M)
    (hMA : M ≤ A * L ^ (-c5)) :
    (q * T) * (q * T + M) ≤ 2 * (q * N) * (T * A / N) ^ 2 * L ^ (-E) := by
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have e1 : L ^ (-c1) ≤ L ^ (-E) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have e5 : L ^ (-c5) ≤ L ^ (-E) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hR : (q * N) * (T * A / N) ^ 2 = q * T ^ 2 * A ^ 2 / N := by field_simp
  have hTA : (N : ℝ) ≤ T * A := by rw [div_le_iff₀ hA] at hT; linarith
  have hTA1 : 1 ≤ T * A / N := by rw [le_div_iff₀ hN]; linarith
  have t1 : (q * T) * (q * T) ≤ (q * N) * (T * A / N) ^ 2 * L ^ (-E) := by
    rw [hR]
    have h := mul_le_mul_of_nonneg_right hq2 (by positivity : (0 : ℝ) ≤ q * T ^ 2)
    have h' : A ^ 2 / N * L ^ (-c1) * (q * T ^ 2) = q * T ^ 2 * A ^ 2 / N * L ^ (-c1) := by
      ring
    rw [h'] at h
    calc (q * T) * (q * T) = q * (q * T ^ 2) := by ring
      _ ≤ q * T ^ 2 * A ^ 2 / N * L ^ (-c1) := h
      _ ≤ q * T ^ 2 * A ^ 2 / N * L ^ (-E) := mul_le_mul_of_nonneg_left e1 (by positivity)
  have t2 : q * T * M ≤ (q * N) * (T * A / N) ^ 2 * L ^ (-E) := by
    rw [hR]
    calc q * T * M ≤ q * T * (A * L ^ (-c5)) := mul_le_mul_of_nonneg_left hMA (by positivity)
      _ ≤ q * T * A * L ^ (-E) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left e5 (by positivity)
      _ = q * T * A * 1 * L ^ (-E) := by ring
      _ ≤ q * T * A * (T * A / N) * L ^ (-E) := by gcongr
      _ = q * T ^ 2 * A ^ 2 / N * L ^ (-E) := by ring
  nlinarith

/-- PROVED from the LEAFs `f_j0_moment_312_leaf_S9_m4w8q`, `cauchy_312_leaf_S9_m4w8q` and
`mv_FJ_312_leaf_S9_m4w8q`: Proposition 1 for (3.12), `(∀ B : ℝ, 0 < B → ∀ c0 : ℝ, 0 < c0 → ∀ ε : ℝ, 0 < ε → ∃ c5 : ℝ, 0 < c5 ∧ ∃ c1m : ℝ,
    ∀ c1 ≥ c1m, ∃ c2m : ℝ, ∀ c2 ≥ c2m, ∃ c3 : ℝ, 0 < c3 ∧ ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (T2 : ℝ), N₀ ≤ N →
      Hyp2 c1 c2 c3 N A lam q → Cond35 N Nv → T0cut N A lam ≤ |T2| →
      |T2| ≤ 2 * Tcut q N A lam ε →
      (∃ j, (N : ℝ) / A * Real.log N ^ c5 ≤ Nv j) →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in Set.uIoc T2 (2 * T2), ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖
        ≤ K * ((q : ℝ) / N) ^ (1 / 2 : ℝ) * A * |T2| * Real.log N ^ (-B - c0))`. Constants:
`E = 2 (B + c₀) + c₈ + c₇`, `c₅ = max(c₅', E)`, `c₁ ≥ max(c₁', E)`, the rest from the `f_{j₀}`
LEAF, `K = (2 max(K₁, 0) max(K₆, 0))^{1/2}`. -/
theorem prop1_312_of_leaves_S9_m4w8q : (∀ B : ℝ, 0 < B → ∀ c0 : ℝ, 0 < c0 → ∀ ε : ℝ, 0 < ε → ∃ c5 : ℝ, 0 < c5 ∧ ∃ c1m : ℝ,
    ∀ c1 ≥ c1m, ∃ c2m : ℝ, ∀ c2 ≥ c2m, ∃ c3 : ℝ, 0 < c3 ∧ ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (T2 : ℝ), N₀ ≤ N →
      Hyp2 c1 c2 c3 N A lam q → Cond35 N Nv → T0cut N A lam ≤ |T2| →
      |T2| ≤ 2 * Tcut q N A lam ε →
      (∃ j, (N : ℝ) / A * Real.log N ^ c5 ≤ Nv j) →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in Set.uIoc T2 (2 * T2), ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖
        ≤ K * ((q : ℝ) / N) ^ (1 / 2 : ℝ) * A * |T2| * Real.log N ^ (-B - c0)) := by
  intro B _ c0 _ ε hε
  obtain ⟨c7, hc7, KB, N0B, hMV⟩ := mv_FJ_312_leaf_S9_m4w8q
  obtain ⟨c8, hc8, hF⟩ := f_j0_moment_312_leaf_S9_m4w8q
  obtain ⟨c5m, hc5m, hF⟩ := hF ε hε
  set E : ℝ := 2 * (B + c0) + c8 + c7 with hEdef
  set c5 := max c5m E with hc5def
  have hc5pos : 0 < c5 := lt_of_lt_of_le hc5m (le_max_left _ _)
  obtain ⟨c1m', hF1⟩ := hF c5 (le_max_left _ _)
  refine ⟨c5, hc5pos, max c1m' E, fun c1 hc1 => ?_⟩
  obtain ⟨c2m', hF2⟩ := hF1 c1 (le_trans (le_max_left _ _) hc1)
  refine ⟨c2m', fun c2 hc2 => ?_⟩
  obtain ⟨c3, hc3, KC, N0C, hFC⟩ := hF2 c2 hc2
  refine ⟨c3, hc3, Real.sqrt (2 * max KC 0 * max KB 0), max (max N0B N0C) 3, ?_⟩
  intro N A lam q _ Nv T2 hN0 hH hC hT0 hT' hj
  obtain ⟨j, hj⟩ := hj
  have hN3 : (3 : ℝ) ≤ N := le_trans (le_max_right _ _) hN0
  have hNB : N0B ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN0
  have hNC : N0C ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN0
  set L := Real.log N with hLdef
  have hL : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hL0 : 0 < L := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hH' := hH
  obtain ⟨hA1, hA2, _, _, hq3, _⟩ := hH'
  have hA : 0 < A := lt_of_lt_of_le (by positivity) hA1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have hHge : 1 ≤ (N : ℝ) / A := by
    rw [le_div_iff₀ hA, one_mul]
    calc A ≤ (N : ℝ) ^ (2 / 3 : ℝ) := hA2
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = N := Real.rpow_one _
  have hTH : (N : ℝ) / A ≤ |T2| := le_trans (T0cut_ge_H_S9_m4w8q hA hNpos.le) hT0
  have hT1 : 1 ≤ |T2| := le_trans hHge hTH
  have hLc5 : 1 ≤ L ^ c5 := Real.one_le_rpow hL hc5pos.le
  have hj10 : j.val < 10 := j0_le_ten_312_S9_m4w8q (by linarith) hA hA2 hLc5 hC hj
  have hfC := hFC N A lam q Nv T2 j hNC hH hC hT0 hT' hj10 hj
  have hmv := hMV N q Nv {j}ᶜ T2 hNB hC hT1
  have hcs := cauchy_312_leaf_S9_m4w8q Nv q {j} T2
  simp only [Finset.prod_singleton] at hcs
  set M := ∏ i ∈ ({j} : Finset (Fin 20))ᶜ, Nv i with hMdef
  have hM0 : 0 ≤ M := Finset.prod_nonneg (fun i _ => le_trans (by norm_num) (hC.1 i))
  have hMN : Nv j * M ≤ N := by
    have := Finset.prod_mul_prod_compl ({j} : Finset (Fin 20)) Nv
    rw [Finset.prod_singleton] at this
    rw [this]; exact hC.2.2.1
  have hMA : M ≤ A * L ^ (-c5) := by
    have hpos : 0 < (N : ℝ) / A * L ^ c5 := by positivity
    have h1 : (N : ℝ) / A * L ^ c5 * M ≤ N := le_trans (mul_le_mul_of_nonneg_right hj hM0) hMN
    rw [Real.rpow_neg hL0.le]
    rw [← le_div_iff₀' hpos] at h1
    calc M ≤ N / ((N : ℝ) / A * L ^ c5) := h1
      _ = A * (L ^ c5)⁻¹ := by field_simp
  have har := prop1_312_arith_S9_m4w8q (N := N) (q := (q : ℝ)) (L := L) (E := E) (T := |T2|) hL hA
    hNpos hq0 (le_trans (le_max_right _ _) hc1) (le_max_right _ _) hq3 hTH hM0 hMA
  set KC' := max KC 0
  set KB' := max KB 0
  have hKC : 0 ≤ KC' := le_max_right _ _
  have hKB : 0 ≤ KB' := le_max_right _ _
  have hX : 0 ≤ (q : ℝ) * |T2| + M := by positivity
  have hL8 : 0 ≤ L ^ c8 := by positivity
  have hLc7 : 0 ≤ L ^ c7 := by positivity
  have hW : 0 ≤ |T2| * A / N := by positivity
  have b1 : KC * L ^ c8 * q * |T2| ≤ KC' * L ^ c8 * q * |T2| := by
    gcongr; exact le_max_left _ _
  have b2 : KB * ((q : ℝ) * |T2| + M) * L ^ c7 ≤ KB' * ((q : ℝ) * |T2| + M) * L ^ c7 := by
    gcongr; exact le_max_left _ _
  rw [show ∀ x : ℝ, Real.sqrt (2 * KC' * KB') * x * A * |T2| * L ^ (-B - c0)
      = Real.sqrt (2 * KC' * KB') * (x * A * |T2| * L ^ (-B - c0)) from fun x => by ring,
    eq312_rhs_S9_m4w8q hNpos hq0.le]
  refine le_trans hcs ?_
  calc _ ≤ Real.sqrt (KC' * L ^ c8 * q * |T2|) *
        Real.sqrt (KB' * ((q : ℝ) * |T2| + M) * L ^ c7) := by
        gcongr
        · exact le_trans hfC b1
        · exact le_trans hmv b2
    _ = Real.sqrt ((KC' * KB' * (L ^ c8 * L ^ c7)) *
          (((q : ℝ) * |T2|) * ((q : ℝ) * |T2| + M))) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1; ring
    _ ≤ Real.sqrt ((KC' * KB' * (L ^ c8 * L ^ c7)) *
          (2 * ((q : ℝ) * N) * (|T2| * A / N) ^ 2 * L ^ (-E))) := by
        gcongr
    _ = Real.sqrt (2 * KC' * KB') *
          (((q : ℝ) * N) ^ (1 / 2 : ℝ) * (|T2| * A / N) * L ^ (-B - c0)) := by
        have hqN : (0 : ℝ) ≤ (q : ℝ) * N := by positivity
        have hpow : L ^ c8 * L ^ c7 * L ^ (-E) = (L ^ (-B - c0)) ^ 2 := by
          rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_natCast,
            ← Real.rpow_mul hL0.le]
          congr 1; rw [hEdef]; push_cast; ring
        have : (KC' * KB' * (L ^ c8 * L ^ c7)) *
              (2 * ((q : ℝ) * N) * (|T2| * A / N) ^ 2 * L ^ (-E))
            = (2 * KC' * KB') * ((q : ℝ) * N) * ((|T2| * A / N) * L ^ (-B - c0)) ^ 2 := by
          rw [mul_pow, ← hpow]; ring
        rw [this, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow ((q : ℝ) * N)]
        ring

/-- The LEAF `prop1_312_leaf` of SPLIT_eq312_1122d.lean, wired through the split. -/
theorem prop1_312_split_S9_m4w8q : (∀ B : ℝ, 0 < B → ∀ c0 : ℝ, 0 < c0 → ∀ ε : ℝ, 0 < ε → ∃ c5 : ℝ, 0 < c5 ∧ ∃ c1m : ℝ,
    ∀ c1 ≥ c1m, ∃ c2m : ℝ, ∀ c2 ≥ c2m, ∃ c3 : ℝ, 0 < c3 ∧ ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (T2 : ℝ), N₀ ≤ N →
      Hyp2 c1 c2 c3 N A lam q → Cond35 N Nv → T0cut N A lam ≤ |T2| →
      |T2| ≤ 2 * Tcut q N A lam ε →
      (∃ j, (N : ℝ) / A * Real.log N ^ c5 ≤ Nv j) →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in Set.uIoc T2 (2 * T2), ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖
        ≤ K * ((q : ℝ) / N) ^ (1 / 2 : ℝ) * A * |T2| * Real.log N ^ (-B - c0)) := prop1_312_of_leaves_S9_m4w8q




/-! ### Private helpers for the Hölder step of Proposition 2

Transplanted verbatim (renamed) from `LeanLab/Zhan1991/Cauchy312Proof_S9.lean` and
`LeanLab/Zhan1991/Holder312Proof_S9.lean` on main, where the same two steps are PROVED; kept
here so that this file needs no extra import. -/

/-- `Π_{j ∈ J} f_j(1/2 + it, χ)` is continuous in `t`. -/
theorem prodFJ_cont_312_pS9_m4w8q {q : ℕ} (Nv : Fin 20 → ℝ) (J : Finset (Fin 20))
    (χ : DirichletCharacter ℂ q) :
    Continuous (fun t : ℝ => ∏ j ∈ J, fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)) := by
  unfold fj
  apply continuous_finsetProd
  intro j _
  apply continuous_finsetSum
  intro n hn
  have hn1 : 1 ≤ n := by
    simp only [dyad, Finset.mem_filter, Finset.mem_Icc] at hn
    exact hn.1.1
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hn0))

/- Cauchy's inequality for integrals over `(a, b]` of continuous nonnegative functions. -/
open MeasureTheory in
theorem integral_cauchy_Ioc_312_pS9_m4w8q (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ t, 0 ≤ f t) (hg0 : ∀ t, 0 ≤ g t) (a b : ℝ) :
    ∫ t in Set.Ioc a b, f t * g t ≤
      Real.sqrt (∫ t in Set.Ioc a b, f t ^ 2) * Real.sqrt (∫ t in Set.Ioc a b, g t ^ 2) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  have hfm : MemLp f (ENNReal.ofReal 2) (volume.restrict (Set.Ioc a b)) := by
    rw [h2]
    exact (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
      ((hf.pow 2).integrableOn_Ioc)
  have hgm : MemLp g (ENNReal.ofReal 2) (volume.restrict (Set.Ioc a b)) := by
    rw [h2]
    exact (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2
      ((hg.pow 2).integrableOn_Ioc)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg («μ» := volume.restrict (Set.Ioc a b)) hpq
    (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall hg0) hfm hgm
  simp only [Real.rpow_two] at h
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  exact h

/-- `x^{1/4} = √√x` for `x ≥ 0`. -/
theorem rpow_quarter_312_pS9_m4w8q {x : ℝ} (hx : 0 ≤ x) :
    x ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt x) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]; norm_num

/-- Hölder with exponents `4, 4, 2` for finite sums of nonnegative reals, as two Cauchy steps. -/
theorem sum_holder442_312_pS9_m4w8q {ι : Type*} (s : Finset ι) (a b c : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i) :
    ∑ i ∈ s, Real.sqrt (Real.sqrt (a i) * Real.sqrt (b i)) * Real.sqrt (c i)
      ≤ Real.sqrt (Real.sqrt (∑ i ∈ s, a i)) * Real.sqrt (Real.sqrt (∑ i ∈ s, b i)) *
        Real.sqrt (∑ i ∈ s, c i) := by
  calc _ ≤ Real.sqrt (∑ i ∈ s, Real.sqrt (a i) * Real.sqrt (b i)) *
        Real.sqrt (∑ i ∈ s, c i) :=
        Real.sum_sqrt_mul_sqrt_le s (fun i => by positivity) hc
    _ ≤ Real.sqrt (Real.sqrt (∑ i ∈ s, a i) * Real.sqrt (∑ i ∈ s, b i)) *
        Real.sqrt (∑ i ∈ s, c i) := by
        gcongr
        exact Real.sum_sqrt_mul_sqrt_le s ha hb
    _ = _ := by rw [Real.sqrt_mul (Real.sqrt_nonneg _)]

/-- LEAF: page 267, the two applications of Hölder's inequality in the proof of Proposition 2,
run over `[T₂, 2T₂]` as page 269 says: for `j₁ ≠ j₂`, with `G = Π_{j ≠ j₁, j₂} f_j`,
`Σ_χ ∫ |F| ≤ (Σ_χ ∫ |f_{j₁}|⁴)^{1/4} (Σ_χ ∫ |f_{j₂}|⁴)^{1/4} (Σ_χ ∫ |G|²)^{1/2}`.
Class EASY. -/
theorem holder_312_leaf_S9_m4w8q (Nv : Fin 20 → ℝ) (q : ℕ) [NeZero q] (i j : Fin 20) (hij : i ≠ j)
    (T2 : ℝ) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in Set.uIoc T2 (2 * T2), ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖
      ≤ (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in Set.uIoc T2 (2 * T2),
            ‖fj (i.val + 1) (Nv i) χ (1 / 2 + t * Complex.I)‖ ^ 4) ^ (1 / 4 : ℝ) *
        (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in Set.uIoc T2 (2 * T2),
            ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 4) ^ (1 / 4 : ℝ) *
        Real.sqrt (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in Set.uIoc T2 (2 * T2),
            ‖∏ k ∈ ({i, j} : Finset (Fin 20))ᶜ, fj (k.val + 1) (Nv k) χ
              (1 / 2 + t * Complex.I)‖ ^ 2) := by
  -- continuity of the single factors
  have hcont : ∀ (k : Fin 20) (χ : DirichletCharacter ℂ q),
      Continuous (fun t : ℝ => ‖fj (k.val + 1) (Nv k) χ (1 / 2 + t * Complex.I)‖) := by
    intro k χ
    have h := prodFJ_cont_312_pS9_m4w8q Nv {k} χ
    simp only [Finset.prod_singleton] at h
    exact h.norm
  have hG : ∀ χ : DirichletCharacter ℂ q,
      Continuous (fun t : ℝ => ‖∏ k ∈ ({i, j} : Finset (Fin 20))ᶜ, fj (k.val + 1) (Nv k) χ
        (1 / 2 + t * Complex.I)‖) := fun χ => (prodFJ_cont_312_pS9_m4w8q Nv _ χ).norm
  set fi := fun (χ : DirichletCharacter ℂ q) (t : ℝ) =>
    ‖fj (i.val + 1) (Nv i) χ (1 / 2 + t * Complex.I)‖ with hfi
  set fjj := fun (χ : DirichletCharacter ℂ q) (t : ℝ) =>
    ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ with hfjj
  set g := fun (χ : DirichletCharacter ℂ q) (t : ℝ) =>
    ‖∏ k ∈ ({i, j} : Finset (Fin 20))ᶜ, fj (k.val + 1) (Nv k) χ (1 / 2 + t * Complex.I)‖
    with hg
  have hsplit : ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
      ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖ = fi χ t * fjj χ t * g χ t := by
    intro χ t
    simp only [hfi, hfjj, hg]
    rw [← norm_mul, ← norm_mul]
    unfold Fprod
    rw [← Finset.prod_mul_prod_compl ({i, j} : Finset (Fin 20)), Finset.prod_pair hij]
  -- the pointwise step for each character
  have hpt : ∀ χ : DirichletCharacter ℂ q,
      ∫ t in Set.uIoc T2 (2 * T2), fi χ t * fjj χ t * g χ t ≤
        Real.sqrt (Real.sqrt (∫ t in Set.uIoc T2 (2 * T2), fi χ t ^ 4) *
          Real.sqrt (∫ t in Set.uIoc T2 (2 * T2), fjj χ t ^ 4)) *
        Real.sqrt (∫ t in Set.uIoc T2 (2 * T2), g χ t ^ 2) := by
    intro χ
    have c1 : ∫ t in Set.uIoc T2 (2 * T2), fi χ t * fjj χ t * g χ t ≤
        Real.sqrt (∫ t in Set.uIoc T2 (2 * T2), (fi χ t * fjj χ t) ^ 2) *
          Real.sqrt (∫ t in Set.uIoc T2 (2 * T2), g χ t ^ 2) :=
      integral_cauchy_Ioc_312_pS9_m4w8q (fun t => fi χ t * fjj χ t) (g χ)
        ((hcont i χ).mul (hcont j χ)) (hG χ) (fun t => by positivity) (fun t => by positivity)
        _ _
    have c2 : ∫ t in Set.uIoc T2 (2 * T2), fi χ t ^ 2 * fjj χ t ^ 2 ≤
        Real.sqrt (∫ t in Set.uIoc T2 (2 * T2), (fi χ t ^ 2) ^ 2) *
          Real.sqrt (∫ t in Set.uIoc T2 (2 * T2), (fjj χ t ^ 2) ^ 2) :=
      integral_cauchy_Ioc_312_pS9_m4w8q (fun t => fi χ t ^ 2) (fun t => fjj χ t ^ 2)
        ((hcont i χ).pow 2) ((hcont j χ).pow 2) (fun t => by positivity)
        (fun t => by positivity) _ _
    have e1 : ∀ t, (fi χ t * fjj χ t) ^ 2 = fi χ t ^ 2 * fjj χ t ^ 2 := fun t => by ring
    have e2 : ∀ t, (fi χ t ^ 2) ^ 2 = fi χ t ^ 4 := fun t => by ring
    have e3 : ∀ t, (fjj χ t ^ 2) ^ 2 = fjj χ t ^ 4 := fun t => by ring
    simp only [e1] at c1
    simp only [e2, e3] at c2
    calc ∫ t in Set.uIoc T2 (2 * T2), fi χ t * fjj χ t * g χ t ≤ _ := c1
      _ ≤ _ := by gcongr
  have hnn2 : ∀ (h : DirichletCharacter ℂ q → ℝ → ℝ) (n : ℕ) (χ : DirichletCharacter ℂ q),
      (∀ t, 0 ≤ h χ t) → 0 ≤ ∫ t in Set.uIoc T2 (2 * T2), h χ t ^ n :=
    fun h n χ hh => MeasureTheory.integral_nonneg (fun t => pow_nonneg (hh t) n)
  rw [rpow_quarter_312_pS9_m4w8q (Finset.sum_nonneg (fun χ _ => hnn2 fi 4 χ (fun t => by positivity))),
    rpow_quarter_312_pS9_m4w8q (Finset.sum_nonneg (fun χ _ => hnn2 fjj 4 χ (fun t => by positivity)))]
  calc _ = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in Set.uIoc T2 (2 * T2), fi χ t * fjj χ t * g χ t := by
        simp only [hsplit]
    _ ≤ _ := Finset.sum_le_sum (fun χ _ => hpt χ)
    _ ≤ _ := sum_holder442_312_pS9_m4w8q _ _ _ _
          (fun χ => hnn2 fi 4 χ (fun t => by positivity))
          (fun χ => hnn2 fjj 4 χ (fun t => by positivity))
          (fun χ => hnn2 g 2 χ (fun t => by positivity))

/-- LEAF: Proposition 2 for (3.12), page 269 last paragraph with page 267, displays (3.14) and
(3.15): Perron's formula for `f_j`, the line shift with Lemma 7 and the usual fourth power
moment `Σ_χ ∫_{T₂}^{2T₂} |L'(1/2+it, χ)|⁴ dt ≪ q|T₂| L^c` in place of Lemma 3 give, when all
`N_k ≤ N A⁻¹ L^{c₅}` and `T₀ ≤ |T₂| ≤ 2T`,
`Σ_{χ≠χ₀} ∫_{T₂}^{2T₂} |f_j(1/2+it, χ)|⁴ dt ≪ q|T₂| L^{c₈}`. For `j > 10` in the paper's
numbering, `N_j ≤ N^{1/10}` and the mean value theorem for `f_j²` gives the same bound.
Class HARD. -/
/- Private helpers for the fourth-moment leaf of Zhan (1991) Proposition 2 for (3.12). -/
private theorem sum_inv_sqrt_succ_le_pS9_m4w8q (N : ℕ) :
    (1 : ℝ) / Real.sqrt ((N + 1 : ℕ) : ℝ) ≤ 2 * (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt (N : ℝ)) := by
  set A : ℝ := Real.sqrt ((N + 1 : ℕ) : ℝ) with hAdef
  set B : ℝ := Real.sqrt (N : ℝ) with hBdef
  have hApos : 0 < A := by rw [hAdef]; exact Real.sqrt_pos.mpr (by positivity)
  have hA2 : A ^ 2 = (N : ℝ) + 1 := by
    rw [hAdef, Real.sq_sqrt (by positivity)]
    norm_num
  have hB2 : B ^ 2 = (N : ℝ) := by rw [hBdef, Real.sq_sqrt (by positivity)]
  have hAB_nonneg : 0 ≤ A * B := mul_nonneg (le_of_lt hApos) (Real.sqrt_nonneg _)
  have hAB_sq : (A * B) ^ 2 ≤ ((N : ℝ) + 1 / 2) ^ 2 := by
    rw [mul_pow, hA2, hB2]
    nlinarith
  have hAB : A * B ≤ (N : ℝ) + 1 / 2 := le_of_sq_le_sq hAB_sq (by positivity)
  have hkey : (1 : ℝ) ≤ 2 * A * (A - B) := by
    have : 2 * A * (A - B) = 2 * A ^ 2 - 2 * (A * B) := by ring
    rw [this, hA2]
    linarith
  rw [hAdef, hBdef]
  rw [div_le_iff₀ hApos]
  nlinarith
private theorem sum_inv_sqrt_range_le_pS9_m4w8q (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hstep := sum_inv_sqrt_succ_le_pS9_m4w8q N
    have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by norm_num
    rw [hcast] at hstep ⊢
    linarith
private theorem sum_inv_sqrt_le_pS9_m4w8q (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  have hset : Finset.Icc 1 N = (Finset.range N).image (fun k : ℕ => k + 1) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h
      exact ⟨n - 1, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  rw [hset, Finset.sum_image (by intro a _ b _ h; exact Nat.succ.inj h)]
  simpa using sum_inv_sqrt_range_le_pS9_m4w8q N
private theorem sum_log_inv_sqrt_le_pS9_m4w8q (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  calc ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) / Real.sqrt (n : ℝ)
      ≤ ∑ n ∈ Finset.Icc 1 N, Real.log (N : ℝ) * (1 / Real.sqrt (n : ℝ)) := by
        apply Finset.sum_le_sum
        intro n hn
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
        have hlog : Real.log (n : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hnN)
        have hnon : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ := by positivity
        rw [div_eq_mul_inv, one_div]
        exact mul_le_mul_of_nonneg_right hlog hnon
    _ = Real.log (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt (n : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ Real.log (N : ℝ) * (2 * Real.sqrt (N : ℝ)) := by
        exact mul_le_mul_of_nonneg_left (sum_inv_sqrt_le_pS9_m4w8q N) hlog0
    _ = 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by ring
private theorem exp_neg_half_log_eq_inv_sqrt_pS9_m4w8q {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-(Real.log (n : ℝ) / 2)) = 1 / Real.sqrt (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1 : Real.exp (-(Real.log (n : ℝ) / 2)) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_def_of_pos hnpos]
    congr 1
    ring
  have h2 : (n : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (n : ℝ))⁻¹ := by
    rw [Real.rpow_neg (le_of_lt hnpos), Real.sqrt_eq_rpow]
  rw [h1, h2, one_div]
private theorem norm_exp_imag_sub_le_pS9_m4w8q (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ 2 * |x - y| := by
  have hsplit : Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)
      = Complex.exp ((y : ℂ) * Complex.I) * (Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hsplit, norm_mul]
  have hy : ‖Complex.exp ((y : ℂ) * Complex.I)‖ = 1 := by
    simpa using (Complex.norm_exp_ofReal_mul_I y)
  rw [hy, one_mul]
  have hz_norm : ‖(((x - y : ℝ) : ℂ) * Complex.I)‖ = |x - y| := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  by_cases hle : ‖(((x - y : ℝ) : ℂ) * Complex.I)‖ ≤ 1
  · have h := Complex.norm_exp_sub_one_le hle
    rw [hz_norm] at h
    exact le_trans h (by linarith [abs_nonneg (x - y)])
  · push_neg at hle
    have hz : ‖Complex.exp (((x - y : ℝ) : ℂ) * Complex.I)‖ = 1 := by
      simpa using (Complex.norm_exp_ofReal_mul_I (x - y))
    have h2 : ‖Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) - 1‖ ≤ 2 := by
      calc ‖Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) - 1‖
          ≤ ‖Complex.exp (((x - y : ℝ) : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [hz, norm_one]; norm_num
    rw [hz_norm] at hle
    linarith
private theorem norm_cpow_neg_half_sub_le_pS9_m4w8q (n : ℕ) (hn : 1 ≤ n) (t s : ℝ) :
    ‖(n : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half t)) - (n : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half s))‖ ≤ 2 * Real.log (n : ℝ) * |t - s| / Real.sqrt (n : ℝ) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
    have := Complex.ofReal_log (x := (n : ℝ)) (by positivity)
    simpa using this
  set L : ℝ := Real.log (n : ℝ) with hLdef
  have hcpow (x : ℝ) : (n : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half x))
      = Complex.exp ((-(L / 2) : ℝ) : ℂ) * Complex.exp (-(((L * x : ℝ) : ℂ)) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hn0, hlog, hLdef]
    have hexp : (((Real.log (n : ℝ) : ℝ) : ℂ) * -(1 / 2 + (x : ℂ) * Complex.I))
        = ((-(Real.log (n : ℝ) / 2) : ℝ) : ℂ) + (-(((Real.log (n : ℝ) * x : ℝ) : ℂ)) * Complex.I) := by
      push_cast
      ring
    unfold LeanLab.BHP1997.Thm4.half
    rw [hexp, Complex.exp_add]
  rw [hcpow t, hcpow s, ← mul_sub, norm_mul, Complex.norm_exp_ofReal, exp_neg_half_log_eq_inv_sqrt_pS9_m4w8q hn]
  have hLnon : 0 ≤ L := by
    rw [hLdef]
    exact Real.log_nonneg (by exact_mod_cast hn)
  have hdiff := norm_exp_imag_sub_le_pS9_m4w8q (-(L * t)) (-(L * s))
  have hdiff' : ‖Complex.exp (-(((L * t : ℝ) : ℂ)) * Complex.I) - Complex.exp (-(((L * s : ℝ) : ℂ)) * Complex.I)‖ ≤ 2 * (L * |t - s|) := by
    have heq : |-(L * t) - (-(L * s))| = L * |t - s| := by
      rw [show -(L * t) - (-(L * s)) = -(L * (t - s)) by ring]
      rw [abs_neg, abs_mul, abs_of_nonneg hLnon]
    rw [heq] at hdiff
    simpa only [Complex.ofReal_neg] using hdiff
  have hnormsq : 0 ≤ 1 / Real.sqrt (n : ℝ) := by positivity
  calc (1 / Real.sqrt (n : ℝ)) * ‖Complex.exp (-(((L * t : ℝ) : ℂ)) * Complex.I) - Complex.exp (-(((L * s : ℝ) : ℂ)) * Complex.I)‖
      ≤ (1 / Real.sqrt (n : ℝ)) * (2 * (L * |t - s|)) := mul_le_mul_of_nonneg_left hdiff' hnormsq
    _ = 2 * L * |t - s| / Real.sqrt (n : ℝ) := by
        field_simp
private theorem partialSum_norm_le_pS9_m4w8q (U : ℝ) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) (hU0 : 0 ≤ U) :
    ‖LeanLab.BHP1997.MeanValue132.partialSum U χ t‖ ≤ 2 * Real.sqrt U := by
  unfold LeanLab.BHP1997.MeanValue132.partialSum
  set N : ℕ := ⌊U⌋₊
  have hNle : (N : ℝ) ≤ U := Nat.floor_le hU0
  have hterm (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      ‖χ (n : ZMod q) / (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half t)‖ = ‖χ (n : ZMod q)‖ / Real.sqrt (n : ℝ) := by
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnpos : 0 < n := by omega
    rw [norm_div, Complex.norm_natCast_cpow_of_pos hnpos]
    have hre : (LeanLab.BHP1997.Thm4.half t).re = (1 / 2 : ℝ) := by
      simp [LeanLab.BHP1997.Thm4.half]
    rw [hre, ← Real.sqrt_eq_rpow]
  calc ‖∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q) / (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half t)‖
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖χ (n : ZMod q) / (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half t)‖ := norm_sum_le _ _
    _ = ∑ n ∈ Finset.Icc 1 N, ‖χ (n : ZMod q)‖ / Real.sqrt (n : ℝ) := by
        apply Finset.sum_congr rfl
        intro n hn; exact hterm n hn
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt (n : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        exact div_le_div_of_nonneg_right (DirichletCharacter.norm_le_one χ (n : ZMod q)) (by positivity)
    _ ≤ 2 * Real.sqrt (N : ℝ) := sum_inv_sqrt_le_pS9_m4w8q N
    _ ≤ 2 * Real.sqrt U := by
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hNle) (by norm_num)
private theorem partialSum_sub_norm_le_pS9_m4w8q (U : ℝ) (hU1 : 1 ≤ U) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (t s : ℝ) :
    ‖LeanLab.BHP1997.MeanValue132.partialSum U χ t - LeanLab.BHP1997.MeanValue132.partialSum U χ s‖ ≤ 4 * Real.sqrt U * Real.log (2 * U) * |t - s| := by
  unfold LeanLab.BHP1997.MeanValue132.partialSum
  set N : ℕ := ⌊U⌋₊
  have hNpos : 1 ≤ N := Nat.le_floor (by exact_mod_cast hU1)
  have hNle : (N : ℝ) ≤ U := Nat.floor_le (by positivity)
  have hlogU0 : 0 ≤ Real.log (2 * U) := Real.log_nonneg (by linarith)
  have hterm (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      ‖χ (n : ZMod q) / (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half t) - χ (n : ZMod q) / (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half s)‖ ≤ 2 * Real.log (n : ℝ) * |t - s| / Real.sqrt (n : ℝ) := by
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnpos : 0 < n := by omega
    have hdiv : χ (n : ZMod q) / (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half t) - χ (n : ZMod q) / (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half s)
        = χ (n : ZMod q) * ((n : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half t)) - (n : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half s))) := by
      rw [mul_sub]
      have ht : χ (n : ZMod q) * (n : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half t))
          = χ (n : ZMod q) / (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half t) := by
        rw [div_eq_mul_inv, Complex.cpow_neg]
      have hs : χ (n : ZMod q) * (n : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half s))
          = χ (n : ZMod q) / (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half s) := by
        rw [div_eq_mul_inv, Complex.cpow_neg]
      rw [← ht, ← hs]
    rw [hdiv, norm_mul]
    calc ‖χ (n : ZMod q)‖ * ‖(n : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half t)) - (n : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half s))‖
        ≤ 1 * (2 * Real.log (n : ℝ) * |t - s| / Real.sqrt (n : ℝ)) := by
          apply mul_le_mul (DirichletCharacter.norm_le_one χ _)
            (norm_cpow_neg_half_sub_le_pS9_m4w8q n hn1 t s) (norm_nonneg _) (by norm_num)
        _ = _ := by ring
  calc ‖∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q) / (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half t) - ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q) / (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half s)‖
      = ‖∑ n ∈ Finset.Icc 1 N, (χ (n : ZMod q) / (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half t) - χ (n : ZMod q) / (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half s))‖ := by
          rw [Finset.sum_sub_distrib]
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖χ (n : ZMod q) / (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half t) - χ (n : ZMod q) / (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half s)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N, 2 * Real.log (n : ℝ) * |t - s| / Real.sqrt (n : ℝ) := Finset.sum_le_sum hterm
    _ = 2 * |t - s| * ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n hn; ring
    _ ≤ 2 * |t - s| * (2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) := by
          apply mul_le_mul_of_nonneg_left
          · exact sum_log_inv_sqrt_le_pS9_m4w8q N hNpos
          · positivity
    _ ≤ 4 * Real.sqrt U * Real.log (2 * U) * |t - s| := by
          have hlogN : Real.log (N : ℝ) ≤ Real.log (2 * U) := Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) (by linarith)
          have hsqrtN : Real.sqrt (N : ℝ) ≤ Real.sqrt U := Real.sqrt_le_sqrt hNle
          have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hNpos)
          have hprod : Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ Real.sqrt U * Real.log (2 * U) := mul_le_mul hsqrtN hlogN hlogN0 (Real.sqrt_nonneg U)
          have hm := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 2 * |t - s|)
          nlinarith
private theorem partialSum_continuous_pS9_m4w8q (U : ℝ) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    Continuous (fun t : ℝ => LeanLab.BHP1997.MeanValue132.partialSum U χ t) := by
  unfold LeanLab.BHP1997.MeanValue132.partialSum
  apply continuous_finsetSum
  intro n hn
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hhalf : Continuous (fun t : ℝ => LeanLab.BHP1997.Thm4.half t) := by
    unfold LeanLab.BHP1997.Thm4.half
    fun_prop
  have hc : Continuous (fun t : ℝ => (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half t)) := hhalf.const_cpow (Or.inl hn0)
  exact continuous_const.div hc (fun t => Complex.cpow_ne_zero_iff.mpr (Or.inl hn0))
private theorem integral_uIoc_le_symm_pS9_m4w8q (T2 : ℝ) (F : ℝ → ℝ)
    (hF : Continuous F) (hF0 : ∀ t, 0 ≤ F t) :
    ∫ t in Set.uIoc T2 (2 * T2), F t ≤ ∫ t in (-(2 * |T2|))..(2 * |T2|), F t := by
  set T : ℝ := 2 * |T2| with hTdef
  have hTnon : 0 ≤ T := by positivity
  have hsub : Set.uIoc T2 (2 * T2) ⊆ Set.Ioc (-T) T := by
    intro x hx
    rw [Set.uIoc] at hx
    obtain ⟨h1, h2⟩ := hx
    constructor
    · by_cases hsign : 0 ≤ T2
      · have habs : |T2| = T2 := abs_of_nonneg hsign
        have hmin : min T2 (2 * T2) = T2 := min_eq_left (by linarith)
        rw [hmin] at h1
        rw [hTdef, habs]
        linarith
      · have hneg : T2 ≤ 0 := le_of_not_ge hsign
        have habs : |T2| = -T2 := abs_of_nonpos hneg
        have hmin : min T2 (2 * T2) = 2 * T2 := min_eq_right (by linarith)
        rw [hmin] at h1
        rw [hTdef, habs]
        linarith
    · by_cases hsign : 0 ≤ T2
      · have habs : |T2| = T2 := abs_of_nonneg hsign
        have hmax : max T2 (2 * T2) = 2 * T2 := max_eq_right (by linarith)
        rw [hmax] at h2
        rw [hTdef, habs]
        linarith
      · have hneg : T2 ≤ 0 := le_of_not_ge hsign
        have habs : |T2| = -T2 := abs_of_nonpos hneg
        have hmax : max T2 (2 * T2) = T2 := max_eq_left (by linarith)
        rw [hmax] at h2
        rw [hTdef, habs]
        linarith
  have hle : ∫ t in Set.uIoc T2 (2 * T2), F t ≤ ∫ t in Set.Ioc (-T) T, F t := MeasureTheory.setIntegral_mono_set (hF.integrableOn_Ioc (a := -T) (b := T))
      (Filter.Eventually.of_forall hF0) hsub.eventuallySubset
  calc ∫ t in Set.uIoc T2 (2 * T2), F t
      ≤ ∫ t in Set.Ioc (-T) T, F t := hle
    _ = ∫ t in (-T)..T, F t := by
        rw [intervalIntegral.integral_of_le (by linarith)]
private theorem sum_grid_eq_pS9_m4w8q (T : ℝ) (M0 L : ℕ) (hL : (L : ℝ) ≠ 0) (F : ℝ → ℝ) :
    ∑ i ∈ Finset.range (M0 * L), F (-T + (i : ℝ) / (L : ℝ)) = ∑ m ∈ Finset.range M0, ∑ k ∈ Finset.range L, F (-T + (m : ℝ) + (k : ℝ) / (L : ℝ)) := by
  induction M0 with
  | zero => simp
  | succ M0 ih =>
    have hmul : (M0 + 1) * L = M0 * L + L := by ring
    rw [hmul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    congr 1
    push_cast
    field_simp
    ring
private theorem add_four_le_eight_pS9_m4w8q {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  have h1 : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
  have h2 : (x ^ 2 + y ^ 2) ^ 2 ≤ 2 * (x ^ 4 + y ^ 4) := by
    nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]
  calc (x + y) ^ 4 = ((x + y) ^ 2) ^ 2 := by ring
    _ ≤ (2 * (x ^ 2 + y ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = 4 * (x ^ 2 + y ^ 2) ^ 2 := by ring
    _ ≤ 8 * (x ^ 4 + y ^ 4) := by linarith
private theorem card_filter_char_le_pS9_m4w8q (q : ℕ) [NeZero q] :
    ((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1)).card ≤ q := by
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  calc ((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1)).card
      ≤ (Finset.univ : Finset (DirichletCharacter ℂ q)).card := Finset.card_filter_le _ _
    _ = Fintype.card (DirichletCharacter ℂ q) := by rw [Finset.card_univ]
    _ = q.totient := hcard
    _ ≤ q := Nat.totient_le q
private theorem one_le_abs_nat_sub_pS9_m4w8q {a b : ℕ} (h : a ≠ b) :
    (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hb : (b : ℝ) ≥ (a : ℝ) + 1 := by
      have : b ≥ a + 1 := by omega
      exact_mod_cast this
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have ha : (a : ℝ) ≥ (b : ℝ) + 1 := by
      have : a ≥ b + 1 := by omega
      exact_mod_cast this
    rw [abs_of_nonneg (by linarith)]
    linarith
private theorem norm_fourth_sub_le_pS9_m4w8q (U : ℝ) (hU : 1 ≤ U) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (t s : ℝ) :
    |‖LeanLab.BHP1997.MeanValue132.partialSum U χ t‖ ^ 4 - ‖LeanLab.BHP1997.MeanValue132.partialSum U χ s‖ ^ 4| ≤ 128 * U ^ 2 * Real.log (2 * U) * |t - s| := by
  set a : ℝ := ‖LeanLab.BHP1997.MeanValue132.partialSum U χ t‖ with hadef
  set b : ℝ := ‖LeanLab.BHP1997.MeanValue132.partialSum U χ s‖ with hbdef
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have hU0 : 0 ≤ U := by linarith
  have hM : Real.sqrt U ≤ U := by
    rw [Real.sqrt_le_iff]
    exact ⟨hU0, by nlinarith⟩
  have haU : a ≤ 2 * Real.sqrt U := partialSum_norm_le_pS9_m4w8q U q χ t hU0
  have hbU : b ≤ 2 * Real.sqrt U := partialSum_norm_le_pS9_m4w8q U q χ s hU0
  have hdiff : |a - b| ≤ 4 * Real.sqrt U * Real.log (2 * U) * |t - s| := by
    have h1 : |a - b| ≤ ‖LeanLab.BHP1997.MeanValue132.partialSum U χ t - LeanLab.BHP1997.MeanValue132.partialSum U χ s‖ := by
      simpa [a, b] using abs_norm_sub_norm_le
        (LeanLab.BHP1997.MeanValue132.partialSum U χ t)
        (LeanLab.BHP1997.MeanValue132.partialSum U χ s)
    exact h1.trans (partialSum_sub_norm_le_pS9_m4w8q U hU q χ t s)
  have hsum1 : a + b ≤ 4 * Real.sqrt U := by linarith
  have hsum2 : a ^ 2 + b ^ 2 ≤ 8 * U := by
    have hsq : (2 * Real.sqrt U) ^ 2 = 4 * U := by
      rw [mul_pow, Real.sq_sqrt hU0]; norm_num
    have ha2 : a ^ 2 ≤ (2 * Real.sqrt U) ^ 2 := pow_le_pow_left₀ ha0 haU 2
    have hb2 : b ^ 2 ≤ (2 * Real.sqrt U) ^ 2 := pow_le_pow_left₀ hb0 hbU 2
    linarith
  have hfactor : a ^ 4 - b ^ 4 = (a - b) * (a + b) * (a ^ 2 + b ^ 2) := by ring
  have hnon : 0 ≤ Real.log (2 * U) := Real.log_nonneg (by linarith)
  have habs0 : 0 ≤ |t - s| := abs_nonneg _
  have hb1 : 0 ≤ 4 * Real.sqrt U * Real.log (2 * U) * |t - s| := by positivity
  have hprod := mul_le_mul hdiff hsum1 (by positivity) hb1
  have hprod2 := mul_le_mul hprod hsum2 (by positivity) (by positivity)
  calc |a ^ 4 - b ^ 4| = |(a - b) * (a + b) * (a ^ 2 + b ^ 2)| := by rw [hfactor]
    _ = |a - b| * |a + b| * |a ^ 2 + b ^ 2| := by rw [abs_mul, abs_mul]
    _ = |a - b| * (a + b) * (a ^ 2 + b ^ 2) := by
        rw [abs_of_nonneg (by linarith : 0 ≤ a + b), abs_of_nonneg (by positivity : 0 ≤ a ^ 2 + b ^ 2)]
    _ ≤ (4 * Real.sqrt U * Real.log (2 * U) * |t - s|) * (4 * Real.sqrt U) * (8 * U) := hprod2
    _ = 128 * U * (Real.sqrt U * Real.sqrt U) * Real.log (2 * U) * |t - s| := by ring
    _ = 128 * U ^ 2 * Real.log (2 * U) * |t - s| := by
        have hsq : Real.sqrt U * Real.sqrt U = U := Real.mul_self_sqrt hU0
        rw [hsq]; ring
private theorem partialSum_fourth_sum_lipschitz_pS9_m4w8q (U : ℝ) (hU : 1 ≤ U) (q : ℕ) [NeZero q]
    (t s : ℝ) :
    |(∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum U χ t‖ ^ 4) - (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum U χ s‖ ^ 4)| ≤ ((q : ℝ) * (128 * U ^ 2 * Real.log (2 * U))) * |t - s| := by
  set fullχ : Finset (DirichletCharacter ℂ q) := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1) with hfull
  have hrewrite : (∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum U χ t‖ ^ 4) - (∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum U χ s‖ ^ 4)
      = ∑ χ ∈ fullχ, (‖LeanLab.BHP1997.MeanValue132.partialSum U χ t‖ ^ 4 - ‖LeanLab.BHP1997.MeanValue132.partialSum U χ s‖ ^ 4) := by
    rw [Finset.sum_sub_distrib]
  rw [hrewrite]
  calc |∑ χ ∈ fullχ, (‖LeanLab.BHP1997.MeanValue132.partialSum U χ t‖ ^ 4 - ‖LeanLab.BHP1997.MeanValue132.partialSum U χ s‖ ^ 4)|
      ≤ ∑ χ ∈ fullχ, |‖LeanLab.BHP1997.MeanValue132.partialSum U χ t‖ ^ 4 - ‖LeanLab.BHP1997.MeanValue132.partialSum U χ s‖ ^ 4| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _χ ∈ fullχ, (128 * U ^ 2 * Real.log (2 * U) * |t - s|) := by
        apply Finset.sum_le_sum
        intro χ hχ
        exact norm_fourth_sub_le_pS9_m4w8q U hU q χ t s
    _ = (fullχ.card : ℝ) * (128 * U ^ 2 * Real.log (2 * U) * |t - s|) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q : ℝ) * (128 * U ^ 2 * Real.log (2 * U)) * |t - s| := by
        have hcard : (fullχ.card : ℝ) ≤ q := by exact_mod_cast card_filter_char_le_pS9_m4w8q q
        have hnon : 0 ≤ 128 * U ^ 2 * Real.log (2 * U) * |t - s| := by
          have hlog : 0 ≤ Real.log (2 * U) := Real.log_nonneg (by linarith)
          positivity
        calc (fullχ.card : ℝ) * (128 * U ^ 2 * Real.log (2 * U) * |t - s|)
            ≤ (q : ℝ) * (128 * U ^ 2 * Real.log (2 * U) * |t - s|) := mul_le_mul_of_nonneg_right hcard hnon
          _ = (q : ℝ) * (128 * U ^ 2 * Real.log (2 * U)) * |t - s| := by ring
private theorem integral_le_grid_sum_pS9_m4w8q (T : ℝ) (hT : 1 ≤ T) (L : ℕ) (hL : 0 < L)
    (g : ℝ → ℝ) (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t) (Cg : ℝ)
    (hlip : ∀ i ∈ Finset.range ((⌊2 * T⌋₊ + 1) * L), ∀ t ∈ Set.Icc (-T + (i : ℝ) / (L : ℝ)) (-T + (i : ℝ) / (L : ℝ) + 1 / (L : ℝ)), g t ≤ g (-T + (i : ℝ) / (L : ℝ)) + Cg / (L : ℝ)) :
    ∫ t in (-T)..T, g t ≤ (1 / (L : ℝ)) * (∑ i ∈ Finset.range ((⌊2 * T⌋₊ + 1) * L), g (-T + (i : ℝ) / (L : ℝ))) + ((⌊2 * T⌋₊ + 1 : ℕ) : ℝ) * Cg / (L : ℝ) := by
  classical
  set M0 : ℕ := ⌊2 * T⌋₊ + 1 with hM0def
  set Lr : ℝ := (L : ℝ) with hLrdef
  have hLr0 : 0 < Lr := by rw [hLrdef]; exact_mod_cast hL
  set a : ℕ → ℝ := fun i => -T + (i : ℝ) / Lr with hadef
  have hM0ge : 2 * T ≤ (M0 : ℝ) := by
    have hlt : 2 * T < (⌊2 * T⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (2 * T)
    rw [hM0def]
    push_cast
    linarith
  have ha0 : a 0 = -T := by simp [a]
  have haN : a (M0 * L) = -T + (M0 : ℝ) := by
    simp only [a, hLrdef]
    rw [Nat.cast_mul]
    field_simp [hLr0.ne']
  have haNge : T ≤ a (M0 * L) := by rw [haN]; linarith
  have hmono : ∫ t in (-T)..T, g t ≤ ∫ t in (-T)..a (M0 * L), g t := by
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T), intervalIntegral.integral_of_le (by linarith : -T ≤ a (M0 * L))]
    apply MeasureTheory.setIntegral_mono_set
    · exact hg.integrableOn_Ioc
    · exact Filter.Eventually.of_forall hg0
    · exact (Set.Ioc_subset_Ioc (le_rfl : -T ≤ -T) haNge).eventuallySubset
  have hsplit : ∫ t in (-T)..a (M0 * L), g t = ∑ i ∈ Finset.range (M0 * L), ∫ t in a i..a (i + 1), g t := by
    rw [← ha0]
    exact (intervalIntegral.sum_integral_adjacent_intervals (f := g) (a := a)
      (fun i _ => hg.intervalIntegrable _ _)).symm
  have hcell : ∀ i ∈ Finset.range (M0 * L), ∫ t in a i..a (i + 1), g t ≤ (1 / Lr) * (g (a i) + Cg / Lr) := by
    intro i hi
    have hai_le : a i ≤ a (i + 1) := by
      simp only [a]
      have hle : (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hdiv : (i : ℝ) / Lr ≤ ((i + 1 : ℕ) : ℝ) / Lr := div_le_div_of_nonneg_right hle hLr0.le
      linarith
    have hnext : a (i + 1) = a i + 1 / Lr := by
      simp only [a]
      push_cast
      field_simp [hLr0.ne']
      ring
    have hbound := hlip i hi
    have hgi : IntervalIntegrable g MeasureTheory.volume (a i) (a (i + 1)) := hg.intervalIntegrable _ _
    have hci : IntervalIntegrable (fun _ : ℝ => g (a i) + Cg / Lr)
        MeasureTheory.volume (a i) (a (i + 1)) := intervalIntegrable_const
    calc ∫ t in a i..a (i + 1), g t
        ≤ ∫ _t in a i..a (i + 1), (g (a i) + Cg / Lr) := by
          apply intervalIntegral.integral_mono_on hai_le hgi hci
          intro t ht
          have ht' : t ∈ Set.Icc (a i) (a i + 1 / Lr) := by
            rw [hnext] at ht
            exact ht
          exact hbound t ht'
      _ = (1 / Lr) * (g (a i) + Cg / Lr) := by
          rw [intervalIntegral.integral_const, hnext]
          ring
  calc ∫ t in (-T)..T, g t
      ≤ ∫ t in (-T)..a (M0 * L), g t := hmono
    _ = ∑ i ∈ Finset.range (M0 * L), ∫ t in a i..a (i + 1), g t := hsplit
    _ ≤ ∑ i ∈ Finset.range (M0 * L), (1 / Lr) * (g (a i) + Cg / Lr) := Finset.sum_le_sum hcell
    _ = (1 / Lr) * (∑ i ∈ Finset.range (M0 * L), g (a i)) + ((M0 * L : ℕ) : ℝ) * ((1 / Lr) * (Cg / Lr)) := by
        rw [Finset.sum_congr rfl (fun i _ => by rw [mul_add]), Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_range]
    _ = (1 / Lr) * (∑ i ∈ Finset.range (M0 * L), g (a i)) + (M0 : ℝ) * Cg / Lr := by
        congr 1
        rw [Nat.cast_mul]
        field_simp [hLr0.ne']
        ring
set_option maxHeartbeats 2000000 in
private theorem partialSum_integral_bound_pS9_m4w8q
    {B9 C9 : ℝ} (hB9 : 0 ≤ B9) (hC9 : 0 < C9)
    (hL9 : ∀ (x N T : ℝ) (q : ℕ) (S : Finset (ℝ × DirichletCharacter ℂ q)), 2 ≤ x → 2 ≤ N → N ≤ x → 2 ≤ T → T ≤ x → 1 ≤ q → (q : ℝ) ≤ x → LeanLab.BHP1997.Thm4.WellSpaced S → (∀ p ∈ S, |p.1| ≤ T) → ∑ p ∈ S, ‖LeanLab.BHP1997.MeanValue132.partialSum N p.2 p.1‖ ^ 4 ≤ C9 * ((q : ℝ) * T * Real.log x ^ B9 + LeanLab.BHP1997.MeanValue132.remainder x N T S))
    (q : ℕ) [NeZero q] (U T X d : ℝ)
    (hq1 : 1 ≤ q) (hU : 3 ≤ U) (hT : 2 ≤ T) (hX2 : 2 ≤ X)
    (hUX : 2 * U ≤ X) (hTX : 2 * T ≤ X) (hqX : (q : ℝ) ≤ X)
    (hqT : (q : ℝ) ≤ T) (hd : 0 ≤ d)
    (hUXlog : U ≤ T * Real.log X ^ d)
    (hlogX : 1 ≤ Real.log X) :
    ∫ t in (-T)..T, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum U χ t‖ ^ 4 ≤ (10 * C9 + 384) * (q : ℝ) * T * Real.log X ^ (B9 + 4 + 2 * d) := by
  classical
  set Lx : ℝ := Real.log X with hLxdef
  have hLx0 : 0 ≤ Lx := by linarith
  set M0 : ℕ := ⌊2 * T⌋₊ + 1 with hM0def
  set Lgrid : ℕ := ⌊U ^ 2 * Lx ^ 2⌋₊ + 1 with hLgriddef
  set T9 : ℝ := 2 * T with hT9def
  set fullχ : Finset (DirichletCharacter ℂ q) := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1) with hfulldef
  let g : ℝ → ℝ := fun t => ∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum U χ t‖ ^ 4
  have hLgrid_gt : U ^ 2 * Lx ^ 2 < (Lgrid : ℝ) := by
    rw [hLgriddef]
    push_cast
    exact Nat.lt_floor_add_one _
  have hLgrid_pos : 0 < Lgrid := by
    have hnon : 0 ≤ U ^ 2 * Lx ^ 2 := by positivity
    have : (0 : ℝ) < (Lgrid : ℝ) := lt_of_le_of_lt hnon hLgrid_gt
    exact_mod_cast this
  have hLgrid_ne : (Lgrid : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hLgrid_pos)
  have hLgrid_ge : U ^ 2 * Lx ^ 2 ≤ (Lgrid : ℝ) := le_of_lt hLgrid_gt
  have hM0le : (M0 : ℝ) ≤ 2 * T + 1 := by
    have hfloor : (⌊2 * T⌋₊ : ℝ) ≤ 2 * T := Nat.floor_le (by positivity)
    rw [hM0def]
    push_cast
    linarith
  have hM0le3 : (M0 : ℝ) ≤ 3 * T := by linarith
  have hM0pos : 0 < M0 := by
    rw [hM0def]; omega
  have hU0 : 0 ≤ U := by linarith
  have hlog2U_le : Real.log (2 * U) ≤ Lx := by
    rw [hLxdef]
    apply Real.log_le_log (by positivity)
    linarith
  have hlog2U0 : 0 ≤ Real.log (2 * U) := Real.log_nonneg (by linarith)
  have hScard (k : ℕ) : ((fullχ.card : ℕ) ≤ q) := by
    rw [hfulldef]
    exact card_filter_char_le_pS9_m4w8q q
  have hSsum (k : ℕ) (f : (ℝ × DirichletCharacter ℂ q) → ℝ) :
      ∑ p ∈ ((Finset.range M0) ×ˢ  fullχ).image
          (fun p : ℕ × DirichletCharacter ℂ q => (-T + (p.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ), p.2)), f p = ∑ m ∈ Finset.range M0, ∑ χ ∈ fullχ, f (-T + (m : ℝ) + (k : ℝ) / (Lgrid : ℝ), χ) := by
    have hinj : Set.InjOn (fun p : ℕ × DirichletCharacter ℂ q => (-T + (p.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ), p.2))
        ↑((Finset.range M0) ×ˢ  fullχ) := by
      intro a ha b hb hEq
      simp only [Finset.mem_coe, Finset.mem_product] at ha hb
      have hEq' := Prod.mk.injEq _ _ _ _ |>.mp hEq
      have hmul : (a.1 : ℝ) = (b.1 : ℝ) := by linarith [hEq'.1]
      have hmn : a.1 = b.1 := by exact_mod_cast hmul
      exact Prod.ext hmn hEq'.2
    rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
    change (∑ x ∈ (Finset.range M0) ×ˢ  fullχ, (fun p : ℕ × DirichletCharacter ℂ q => f (-T + (p.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ), p.2)) x) = _
    rw [Finset.sum_product]
  have hspace (k : ℕ) :
      LeanLab.BHP1997.Thm4.WellSpaced
        (((Finset.range M0) ×ˢ  fullχ).image
          (fun p : ℕ × DirichletCharacter ℂ q => (-T + (p.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ), p.2))) := by
    intro p hp p' hp' hne hchi
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range] at hp hp'
    rcases hp with ⟨a, ha, rfl⟩
    rcases hp' with ⟨b, hb, rfl⟩
    have hmn : a.1 ≠ b.1 := by
      intro h
      apply hne
      have hχ : a.2 = b.2 := hchi
      cases a with
      | mk ma χa =>
        cases b with
        | mk mb χb =>
          simp only at h hχ
          subst h
          subst hχ
          rfl
    have hdiff : (-T + (a.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ)) - (-T + (b.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ)) = (a.1 : ℝ) - (b.1 : ℝ) := by ring
    rw [hdiff]
    exact one_le_abs_nat_sub_pS9_m4w8q hmn
  have hSbound (k : ℕ) (hk : k < Lgrid) :
      ∀ p ∈ ((Finset.range M0) ×ˢ  fullχ).image
          (fun p : ℕ × DirichletCharacter ℂ q => (-T + (p.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ), p.2)), |p.1| ≤ T9 := by
    intro p hp
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range] at hp
    rcases hp with ⟨a, ha, rfl⟩
    have hmle : (a.1 : ℝ) ≤ 2 * T := by
      have hfloor : (⌊2 * T⌋₊ : ℝ) ≤ 2 * T := Nat.floor_le (by positivity)
      have hm : a.1 ≤ ⌊2 * T⌋₊ := by
        have := ha.1
        rw [hM0def] at this
        omega
      exact (by exact_mod_cast hm : (a.1 : ℝ) ≤ (⌊2 * T⌋₊ : ℝ)).trans hfloor
    have hklt : (k : ℝ) < Lgrid := by exact_mod_cast hk
    have hkdiv : (k : ℝ) / (Lgrid : ℝ) < 1 := by
      rw [div_lt_one (by exact_mod_cast hLgrid_pos)]
      exact hklt
    have hkdiv0 : 0 ≤ (k : ℝ) / (Lgrid : ℝ) := by positivity
    have htime_low : -T ≤ -T + (a.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ) := by
      have : 0 ≤ (a.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ) := by positivity
      linarith
    have htime_high : -T + (a.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ) ≤ T + 1 := by
      have : (k : ℝ) / (Lgrid : ℝ) < 1 := hkdiv
      linarith
    have hT1 : T + 1 ≤ 2 * T := by linarith
    rw [abs_le]
    constructor
    · linarith
    · have := htime_high.trans hT1
      rw [hT9def]; linarith
  have hScard_le (k : ℕ) :
      ((((Finset.range M0) ×ˢ  fullχ).image
        (fun p : ℕ × DirichletCharacter ℂ q => (-T + (p.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ), p.2))).card : ℝ) ≤ 3 * T * q := by
    have h1 : ((((Finset.range M0) ×ˢ  fullχ).image
        (fun p : ℕ × DirichletCharacter ℂ q => (-T + (p.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ), p.2))).card : ℕ) ≤ M0 * q := by
      calc (((Finset.range M0) ×ˢ  fullχ).image _).card
          ≤ ((Finset.range M0) ×ˢ  fullχ).card := Finset.card_image_le
        _ = M0 * fullχ.card := by simp only [Finset.card_product, Finset.card_range]
        _ ≤ M0 * q := Nat.mul_le_mul_left M0 (hScard k)
    have h1R : ((((Finset.range M0) ×ˢ  fullχ).image
        (fun p : ℕ × DirichletCharacter ℂ q => (-T + (p.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ), p.2))).card : ℝ) ≤ (M0 : ℝ) * q := by
      exact_mod_cast h1
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    calc ((((Finset.range M0) ×ˢ  fullχ).image _).card : ℝ)
        ≤ (M0 : ℝ) * q := h1R
      _ ≤ (3 * T) * q := by gcongr
  have hSk_nonprincipal (k : ℕ) :
      ∀ p ∈ ((Finset.range M0) ×ˢ  fullχ).image
          (fun p : ℕ × DirichletCharacter ℂ q => (-T + (p.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ), p.2)), p.2 ≠ 1 := by
    intro p hp
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range] at hp
    rcases hp with ⟨a, ha, rfl⟩
    have hχ : a.2 ∈ fullχ := ha.2
    rw [hfulldef] at hχ
    simpa using (Finset.mem_filter.mp hχ).2
  have hL9app (k : ℕ) (hk : k < Lgrid) :
      ∑ p ∈ ((Finset.range M0) ×ˢ  fullχ).image
          (fun p : ℕ × DirichletCharacter ℂ q => (-T + (p.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ), p.2)), ‖LeanLab.BHP1997.MeanValue132.partialSum U p.2 p.1‖ ^ 4 ≤ C9 * ((q : ℝ) * T9 * Lx ^ B9 + LeanLab.BHP1997.MeanValue132.remainder X U T9
            (((Finset.range M0) ×ˢ  fullχ).image
              (fun p : ℕ × DirichletCharacter ℂ q => (-T + (p.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ), p.2)))) := by
    apply hL9 X U T9 q _
    · exact hX2
    · linarith
    · linarith
    · rw [hT9def]; linarith
    · rw [hT9def]; linarith
    · exact hq1
    · exact hqX
    · exact hspace k
    · exact hSbound k hk
  have hrem_bound (k : ℕ) :
      C9 * ((q : ℝ) * T9 * Lx ^ B9 + LeanLab.BHP1997.MeanValue132.remainder X U T9
            (((Finset.range M0) ×ˢ  fullχ).image
              (fun p : ℕ × DirichletCharacter ℂ q => (-T + (p.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ), p.2))))
        ≤ 10 * C9 * ((q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d)) := by
    set S : Finset (ℝ × DirichletCharacter ℂ q) := ((Finset.range M0) ×ˢ  fullχ).image
        (fun p : ℕ × DirichletCharacter ℂ q => (-T + (p.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ), p.2)) with hSdef
    have hrem_eq : LeanLab.BHP1997.MeanValue132.remainder X U T9 S = Lx ^ 4 * (S.card : ℝ) * ((q : ℝ) ^ 2 / T9 ^ 2 + U ^ 2 / T9 ^ 4) := by
      unfold LeanLab.BHP1997.MeanValue132.remainder
      rw [← hLxdef]
      have hzero : ∑ p ∈ S, (if p.2 = 1 then (1 : ℝ) / (1 + |p.1|) ^ 4 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        have hpne := hSk_nonprincipal k p hp
        simp [hpne]
      rw [Finset.sum_eq_zero]
      · simp [mul_zero, add_zero]
      · intro p hp
        exact if_neg (hSk_nonprincipal k p hp)
    have hrem_nonneg : 0 ≤ LeanLab.BHP1997.MeanValue132.remainder X U T9 S := by
      rw [hrem_eq]
      have hcard0 : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
      have hbr0 : 0 ≤ (q : ℝ) ^ 2 / T9 ^ 2 + U ^ 2 / T9 ^ 4 := by positivity
      positivity
    have hrem_le : LeanLab.BHP1997.MeanValue132.remainder X U T9 S ≤ 8 * (q : ℝ) * T * Lx ^ (4 + 2 * d) := by
      rw [hrem_eq]
      have hcardS : (S.card : ℝ) ≤ 3 * T * q := hScard_le k
      have hqT0 : (0 : ℝ) < T := by linarith
      have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
      have hbr : (q : ℝ) ^ 2 / T9 ^ 2 + U ^ 2 / T9 ^ 4 ≤ 2 * Lx ^ (2 * d) := by
        have hT9eq : T9 = 2 * T := hT9def
        have hfirst : (q : ℝ) ^ 2 / T9 ^ 2 ≤ 1 := by
          rw [hT9eq, div_le_one (by positivity)]
          have hqs : (q : ℝ) ≤ T := hqT
          nlinarith [hqs, hT]
        have hsecond : U ^ 2 / T9 ^ 4 ≤ Lx ^ (2 * d) := by
          have hUsq : U ^ 2 ≤ T ^ 2 * (Real.log X ^ d) ^ 2 := by
            have hU0' : 0 ≤ U := by linarith
            have hTX := hUXlog
            nlinarith [sq_nonneg (T * Real.log X ^ d - U), Real.log X ^ d]
          have hlogsq : (Real.log X ^ d) ^ 2 = Lx ^ (2 * d) := by
            rw [← hLxdef, ← Real.rpow_natCast (Lx ^ d) 2, ← Real.rpow_mul hLx0]
            norm_num
            rw [mul_comm]
          have hT9pow : T9 ^ 4 = 16 * T ^ 4 := by
            rw [hT9eq]; ring
          rw [hT9pow]
          calc U ^ 2 / (16 * T ^ 4) ≤ (T ^ 2 * Lx ^ (2 * d)) / (16 * T ^ 4) := by
                apply div_le_div_of_nonneg_right _ (by positivity)
                simpa [hlogsq] using hUsq
            _ = Lx ^ (2 * d) / (16 * T ^ 2) := by field_simp
            _ ≤ Lx ^ (2 * d) := by
                have hden : 1 ≤ 16 * T ^ 2 := by nlinarith
                have hnum : 0 ≤ Lx ^ (2 * d) := by positivity
                rw [div_le_iff₀ (by positivity)]
                nlinarith
        have hLx2d1 : 1 ≤ Lx ^ (2 * d) := by
          have h2d : 0 ≤ 2 * d := by linarith
          calc (1 : ℝ) = (1 : ℝ) ^ (2 * d) := by simp
            _ ≤ Lx ^ (2 * d) := Real.rpow_le_rpow (by norm_num) hlogX h2d
        linarith
      have hLx4 : 0 ≤ Lx ^ 4 := by positivity
      have hprod : (S.card : ℝ) * ((q : ℝ) ^ 2 / T9 ^ 2 + U ^ 2 / T9 ^ 4)
          ≤ (3 * T * q) * (2 * Lx ^ (2 * d)) := by
        apply mul_le_mul hcardS hbr (by positivity) (by positivity)
      calc Lx ^ 4 * (S.card : ℝ) * ((q : ℝ) ^ 2 / T9 ^ 2 + U ^ 2 / T9 ^ 4)
          = Lx ^ 4 * ((S.card : ℝ) * ((q : ℝ) ^ 2 / T9 ^ 2 + U ^ 2 / T9 ^ 4)) := by ring
        _ ≤ Lx ^ 4 * ((3 * T * q) * (2 * Lx ^ (2 * d))) := by
            exact mul_le_mul_of_nonneg_left hprod hLx4
        _ = 6 * (q : ℝ) * T * (Lx ^ 4 * Lx ^ (2 * d)) := by ring
        _ = 6 * (q : ℝ) * T * Lx ^ (4 + 2 * d) := by
            rw [← Real.rpow_natCast Lx 4, ← Real.rpow_add (by linarith : (0 : ℝ) < Lx)]
            norm_num
        _ ≤ 8 * (q : ℝ) * T * Lx ^ (4 + 2 * d) := by
            have hmain : 0 ≤ (q : ℝ) * T * Lx ^ (4 + 2 * d) := by positivity
            nlinarith
    have hc9exp : B9 + 4 + 2 * d = (B9 + 4 + 2 * d) := rfl
    have hLxpow_le1 : Lx ^ B9 ≤ Lx ^ (B9 + 4 + 2 * d) := by
      apply Real.rpow_le_rpow_of_exponent_le hlogX
      linarith
    have hLxpow_le2 : Lx ^ (4 + 2 * d) ≤ Lx ^ (B9 + 4 + 2 * d) := by
      apply Real.rpow_le_rpow_of_exponent_le hlogX
      linarith
    have hqT0 : (0 : ℝ) ≤ (q : ℝ) * T := by positivity
    have hrem_le2 : LeanLab.BHP1997.MeanValue132.remainder X U T9 S ≤ 8 * (q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d) := by
      calc _ ≤ 8 * (q : ℝ) * T * Lx ^ (4 + 2 * d) := hrem_le
        _ ≤ 8 * (q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d) := by
            apply mul_le_mul_of_nonneg_left hLxpow_le2 (by positivity)
    have hmain_le : (q : ℝ) * T9 * Lx ^ B9 ≤ 2 * (q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d) := by
      rw [hT9def]
      have h := mul_le_mul_of_nonneg_left hLxpow_le1 (by positivity : 0 ≤ 2 * (q : ℝ) * T)
      nlinarith
    have hinside : (q : ℝ) * T9 * Lx ^ B9 + LeanLab.BHP1997.MeanValue132.remainder X U T9 S ≤ 10 * (q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d) := by
      have h10 : 2 + 8 = 10 := by norm_num
      linarith
    calc C9 * ((q : ℝ) * T9 * Lx ^ B9 + LeanLab.BHP1997.MeanValue132.remainder X U T9 S)
        ≤ C9 * (10 * (q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d)) := mul_le_mul_of_nonneg_left hinside hC9.le
      _ = 10 * C9 * ((q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d)) := by ring
  have hgrid_sum_le :
      ∑ i ∈ Finset.range (M0 * Lgrid), g (-T + (i : ℝ) / (Lgrid : ℝ)) ≤ (Lgrid : ℝ) * ((10 * C9) * ((q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d))) := by
    rw [sum_grid_eq_pS9_m4w8q T M0 Lgrid hLgrid_ne g]
    calc ∑ m ∈ Finset.range M0, ∑ k ∈ Finset.range Lgrid, g (-T + (m : ℝ) + (k : ℝ) / (Lgrid : ℝ))
        = ∑ k ∈ Finset.range Lgrid, ∑ m ∈ Finset.range M0, g (-T + (m : ℝ) + (k : ℝ) / (Lgrid : ℝ)) := Finset.sum_comm
      _ = ∑ k ∈ Finset.range Lgrid, ∑ p ∈ ((Finset.range M0) ×ˢ  fullχ).image
              (fun p : ℕ × DirichletCharacter ℂ q => (-T + (p.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ), p.2)), ‖LeanLab.BHP1997.MeanValue132.partialSum U p.2 p.1‖ ^ 4 := by
            apply Finset.sum_congr rfl
            intro k hk
            dsimp [g]
            rw [← hSsum k (fun p => ‖LeanLab.BHP1997.MeanValue132.partialSum U p.2 p.1‖ ^ 4)]
      _ ≤ ∑ k ∈ Finset.range Lgrid, 10 * C9 * ((q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d)) := by
            apply Finset.sum_le_sum
            intro k hk
            have hk' : k < Lgrid := Finset.mem_range.mp hk
            exact (hL9app k hk').trans (hrem_bound k)
      _ = (Lgrid : ℝ) * (10 * C9 * ((q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hgcont : Continuous g := by
    dsimp [g]
    apply continuous_finsetSum
    intro χ hχ
    have hc := partialSum_continuous_pS9_m4w8q U q χ
    exact (hc.norm.pow 4)
  have hg0 : ∀ t, 0 ≤ g t := by
    intro t; dsimp [g]; apply Finset.sum_nonneg; intro χ hχ; positivity
  have hCg_nonneg : 0 ≤ (q : ℝ) * (128 * U ^ 2 * Real.log (2 * U)) := by
    have : 0 ≤ Real.log (2 * U) := hlog2U0
    positivity
  have hlip_cell : ∀ i ∈ Finset.range (M0 * Lgrid), ∀ t ∈ Set.Icc (-T + (i : ℝ) / (Lgrid : ℝ))
        (-T + (i : ℝ) / (Lgrid : ℝ) + 1 / (Lgrid : ℝ)), g t ≤ g (-T + (i : ℝ) / (Lgrid : ℝ)) + ((q : ℝ) * (128 * U ^ 2 * Real.log (2 * U))) / (Lgrid : ℝ) := by
    intro i hi t ht
    have hU1 : 1 ≤ U := by linarith
    have hlip := partialSum_fourth_sum_lipschitz_pS9_m4w8q U hU1 q t
      (-T + (i : ℝ) / (Lgrid : ℝ))
    have hdist : |t - (-T + (i : ℝ) / (Lgrid : ℝ))| ≤ 1 / (Lgrid : ℝ) := by
      have ht' := ht
      rw [abs_le]
      constructor
      · linarith [ht'.1, show (0 : ℝ) ≤ 1 / (Lgrid : ℝ) by positivity]
      · linarith [ht'.2]
    have hle : |g t - g (-T + (i : ℝ) / (Lgrid : ℝ))| ≤ ((q : ℝ) * (128 * U ^ 2 * Real.log (2 * U))) * (1 / (Lgrid : ℝ)) := by
      exact hlip.trans (mul_le_mul_of_nonneg_left hdist hCg_nonneg)
    calc g t = g (-T + (i : ℝ) / (Lgrid : ℝ)) + (g t - g (-T + (i : ℝ) / (Lgrid : ℝ))) := by ring
      _ ≤ g (-T + (i : ℝ) / (Lgrid : ℝ)) +
          |g t - g (-T + (i : ℝ) / (Lgrid : ℝ))| := by
            have := le_abs_self (g t - g (-T + (i : ℝ) / (Lgrid : ℝ)))
            linarith
      _ ≤ g (-T + (i : ℝ) / (Lgrid : ℝ)) + ((q : ℝ) * (128 * U ^ 2 * Real.log (2 * U))) * (1 / (Lgrid : ℝ)) := by
            linarith
      _ = g (-T + (i : ℝ) / (Lgrid : ℝ)) + ((q : ℝ) * (128 * U ^ 2 * Real.log (2 * U))) / (Lgrid : ℝ) := by ring
  have hgrid_ineq := integral_le_grid_sum_pS9_m4w8q T (by linarith) Lgrid hLgrid_pos g
    hgcont hg0 ((q : ℝ) * (128 * U ^ 2 * Real.log (2 * U))) hlip_cell
  have hterm_main : (1 / (Lgrid : ℝ)) * (∑ i ∈ Finset.range (M0 * Lgrid), g (-T + (i : ℝ) / (Lgrid : ℝ))) ≤ 10 * C9 * ((q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d)) := by
    have h := mul_le_mul_of_nonneg_left hgrid_sum_le (by positivity : 0 ≤ 1 / (Lgrid : ℝ))
    calc (1 / (Lgrid : ℝ)) * (∑ i ∈ Finset.range (M0 * Lgrid), g (-T + (i : ℝ) / (Lgrid : ℝ)))
        ≤ (1 / (Lgrid : ℝ)) * ((Lgrid : ℝ) * (10 * C9 * ((q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d)))) := h
      _ = 10 * C9 * ((q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d)) := by
            field_simp
  have hterm_err : (M0 : ℝ) * ((q : ℝ) * (128 * U ^ 2 * Real.log (2 * U))) / (Lgrid : ℝ) ≤ 384 * ((q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d)) := by
    have hlogU_le : U ^ 2 * Real.log (2 * U) ≤ U ^ 2 * Lx := by
      have hU2 : 0 ≤ U ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_left hlog2U_le hU2
    have hnum_le : (M0 : ℝ) * ((q : ℝ) * (128 * U ^ 2 * Real.log (2 * U))) ≤ (3 * T) * ((q : ℝ) * (128 * (U ^ 2 * Lx))) := by
      have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
      have hU2 : 0 ≤ U ^ 2 := by positivity
      have h1 : (M0 : ℝ) * ((q : ℝ) * (128 * U ^ 2 * Real.log (2 * U)))
          = 128 * (q : ℝ) * (M0 : ℝ) * (U ^ 2 * Real.log (2 * U)) := by ring
      have h2 : (3 * T) * ((q : ℝ) * (128 * (U ^ 2 * Lx)))
          = 128 * (q : ℝ) * (3 * T) * (U ^ 2 * Lx) := by ring
      rw [h1, h2]
      have h3 : (M0 : ℝ) ≤ 3 * T := hM0le3
      have h4 : U ^ 2 * Real.log (2 * U) ≤ U ^ 2 * Lx := hlogU_le
      have h5 : 0 ≤ 128 * (q : ℝ) := by positivity
      nlinarith [mul_le_mul h3 h4 (by positivity) (by positivity : 0 ≤ 3 * T), mul_nonneg h5 (mul_nonneg (by positivity : 0 ≤ 3 * T) (by positivity : 0 ≤ U ^ 2 * Lx))]
    have hden : (Lgrid : ℝ) ≥ U ^ 2 * Lx ^ 2 := hLgrid_ge
    have hdenpos : 0 < Lgrid := by exact_mod_cast hLgrid_pos
    have hLxpos : 0 < Lx := by linarith
    have hU2pos : 0 < U ^ 2 := by positivity
    have hratio : ((3 * T) * ((q : ℝ) * (128 * (U ^ 2 * Lx)))) / (Lgrid : ℝ) ≤ 384 * ((q : ℝ) * T) := by
      have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
      apply div_le_iff₀ (by positivity : (0 : ℝ) < Lgrid) |>.mpr
      calc (3 * T) * ((q : ℝ) * (128 * (U ^ 2 * Lx)))
          = 384 * ((q : ℝ) * T) * (U ^ 2 * Lx) := by ring
        _ ≤ 384 * ((q : ℝ) * T) * Lgrid := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            -- need U^2 * Lx ≤ Lgrid
            calc U ^ 2 * Lx ≤ U ^ 2 * Lx ^ 2 := by
                  apply mul_le_mul_of_nonneg_left _ hU2pos.le
                  have : 1 ≤ Lx := hlogX
                  nlinarith
              _ ≤ (Lgrid : ℝ) := hden
    have hratio2 : (M0 : ℝ) * ((q : ℝ) * (128 * U ^ 2 * Real.log (2 * U))) / (Lgrid : ℝ) ≤ (3 * T) * ((q : ℝ) * (128 * (U ^ 2 * Lx))) / (Lgrid : ℝ) := by
      exact div_le_div_of_nonneg_right hnum_le (by exact_mod_cast hLgrid_pos.le)
    have hLx1 : 1 ≤ Lx ^ (B9 + 4 + 2 * d) := by
      calc (1 : ℝ) = (1 : ℝ) ^ (B9 + 4 + 2 * d) := by simp
        _ ≤ Lx ^ (B9 + 4 + 2 * d) := Real.rpow_le_rpow (by norm_num) hlogX (by linarith)
    calc (M0 : ℝ) * ((q : ℝ) * (128 * U ^ 2 * Real.log (2 * U))) / (Lgrid : ℝ)
        ≤ (3 * T) * ((q : ℝ) * (128 * (U ^ 2 * Lx))) / (Lgrid : ℝ) := hratio2
      _ ≤ 384 * ((q : ℝ) * T) := hratio
      _ ≤ 384 * ((q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d)) := by
            have hqT : 0 ≤ (q : ℝ) * T := by positivity
            calc 384 * ((q : ℝ) * T) = 384 * ((q : ℝ) * T * 1) := by ring
              _ ≤ 384 * ((q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d)) := by
                    apply mul_le_mul_of_nonneg_left _ (by norm_num)
                    exact mul_le_mul_of_nonneg_left hLx1 hqT
  calc ∫ t in (-T)..T, g t
      ≤ (1 / (Lgrid : ℝ)) * (∑ i ∈ Finset.range (M0 * Lgrid), g (-T + (i : ℝ) / (Lgrid : ℝ))) + (M0 : ℝ) * ((q : ℝ) * (128 * U ^ 2 * Real.log (2 * U))) / (Lgrid : ℝ) := hgrid_ineq
    _ ≤ 10 * C9 * ((q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d)) + 384 * ((q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d)) := add_le_add hterm_main hterm_err
    _ = (10 * C9 + 384) * ((q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d)) := by ring
    _ = (10 * C9 + 384) * (q : ℝ) * T * Real.log X ^ (B9 + 4 + 2 * d) := by
          rw [hLxdef]
          ring
private theorem sum_Icc_one_eq_sum_range_pS9_m4w8q (N : ℕ) (G : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 N, G n = ∑ k ∈ Finset.range N, G (k + 1) := by
  have hset : Finset.Icc 1 N = (Finset.range N).image (fun k : ℕ => k + 1) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h; exact ⟨n - 1, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩; omega
  rw [hset, Finset.sum_image (by intro a _ b _ h; exact Nat.succ.inj h)]
private theorem sum_Icc_floor_eq_range_pS9_m4w8q (L M : ℕ) (hLM : L ≤ M) (G : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc (L + 1) M, G n = ∑ j ∈ Finset.range (M - L), G (L + j + 1) := by
  have hset : Finset.Icc (L + 1) M = (Finset.range (M - L)).image (fun j : ℕ => L + j + 1) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h; exact ⟨n - L - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; omega
  rw [hset, Finset.sum_image (by intro a _ b _ h; exact Nat.add_left_cancel (Nat.succ.inj h))]
private theorem dyad_eq_Icc_floor_pS9_m4w8q {x : ℝ} (hx : 0 ≤ x) :
    dyad x = Finset.Icc (⌊x⌋₊ + 1) ⌊2 * x⌋₊ := by
  ext n
  simp only [dyad, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨?_, h2⟩
    by_contra h
    push_neg at h
    have hle : n ≤ ⌊x⌋₊ := by omega
    have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx).mp hle
    linarith
  · rintro ⟨h1, h2⟩
    have hxlt : x < (n : ℝ) := by
      by_contra hle
      push_neg at hle
      have : n ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx).mpr hle
      omega
    exact ⟨⟨by omega, h2⟩, hxlt⟩
private theorem dyad_eq_Icc_sdiff_pS9_m4w8q {x : ℝ} (hx : 0 ≤ x) :
    dyad x = Finset.Icc 1 ⌊2 * x⌋₊ \ Finset.Icc 1 ⌊x⌋₊ := by
  ext n
  simp only [dyad, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc]
  have hx' : n ≤ ⌊x⌋₊ ↔ (n : ℝ) ≤ x := Nat.le_floor_iff hx
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    intro hle
    have hnx : (n : ℝ) ≤ x := hx'.mp hle.2
    linarith
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    have hnot : ¬ (n : ℝ) ≤ x := by
      intro hle
      exact h3 ⟨h1, hx'.mpr hle⟩
    linarith [not_le.mp hnot]
private theorem partialSum_nat_succ_sub_pS9_m4w8q (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) (k : ℕ) :
    LeanLab.BHP1997.MeanValue132.partialSum ((k + 1 : ℕ) : ℝ) χ t - LeanLab.BHP1997.MeanValue132.partialSum (k : ℝ) χ t = χ (((k + 1 : ℕ) : ZMod q)) * (((k + 1 : ℕ) : ℂ) ^
          (-(LeanLab.BHP1997.Thm4.half t))) := by
  unfold LeanLab.BHP1997.MeanValue132.partialSum
  have h1 : ⌊((k + 1 : ℕ) : ℝ)⌋₊ = k + 1 := Nat.floor_natCast (k + 1)
  have h0 : ⌊(k : ℝ)⌋₊ = k := Nat.floor_natCast k
  rw [h1, h0, sum_Icc_one_eq_sum_range_pS9_m4w8q (k + 1)
    (fun n : ℕ => χ (n : ZMod q) / (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half t)), sum_Icc_one_eq_sum_range_pS9_m4w8q k
    (fun n : ℕ => χ (n : ZMod q) / (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half t)), Finset.sum_range_succ]
  have hcancel :
      (∑ x ∈ Finset.range k, χ ((x + 1 : ℕ) : ZMod q) / (((x + 1 : ℕ) : ℂ) ^ (LeanLab.BHP1997.Thm4.half t))) + χ (((k + 1 : ℕ) : ZMod q)) / (((k + 1 : ℕ) : ℂ) ^ (LeanLab.BHP1997.Thm4.half t)) - (∑ x ∈ Finset.range k, χ (((x + 1 : ℕ) : ZMod q)) / (((x + 1 : ℕ) : ℂ) ^ (LeanLab.BHP1997.Thm4.half t))) = χ (((k + 1 : ℕ) : ZMod q)) / (((k + 1 : ℕ) : ℂ) ^ (LeanLab.BHP1997.Thm4.half t)) := by
    ring
  rw [hcancel, div_eq_mul_inv, Complex.cpow_neg]
private theorem fj_const_eq_partialSum_sub_pS9_m4w8q {q : ℕ} [NeZero q] (j : ℕ)
    (hj : 2 ≤ j) (hj2 : j ≤ 10) (x : ℝ) (hx : 0 ≤ x)
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    fj j x χ (LeanLab.BHP1997.Thm4.half t) = LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t - LeanLab.BHP1997.MeanValue132.partialSum x χ t := by
  have hset := dyad_eq_Icc_sdiff_pS9_m4w8q hx
  have hsub : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 ⌊2 * x⌋₊ := by
    intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    have hfloor : ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.floor_mono (by linarith)
    exact ⟨hn.1, le_trans hn.2 hfloor⟩
  unfold fj
  calc ∑ n ∈ dyad x, aj j n * χ n * (n : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half t))
      = ∑ n ∈ Finset.Icc 1 ⌊2 * x⌋₊ \ Finset.Icc 1 ⌊x⌋₊, χ (n : ZMod q) / (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half t) := by
        rw [hset]
        apply Finset.sum_congr rfl
        intro n hn
        have hnI : n ∈ Finset.Icc 1 ⌊2 * x⌋₊ := (Finset.mem_sdiff.mp hn).1
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
        have haj : aj j n = 1 := by
          unfold aj
          have h1 : ¬ j = 1 := by omega
          have h2 : j ≤ 10 := hj2
          simp [h1, h2]
        rw [haj, one_mul, div_eq_mul_inv, Complex.cpow_neg]
    _ = LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t - LeanLab.BHP1997.MeanValue132.partialSum x χ t := by
        unfold LeanLab.BHP1997.MeanValue132.partialSum
        rw [eq_sub_iff_add_eq]
        exact Finset.sum_sdiff hsub
private theorem fj_continuous_pS9_m4w8q (j : ℕ) (x : ℝ) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    Continuous (fun t : ℝ => fj j x χ (LeanLab.BHP1997.Thm4.half t)) := by
  unfold fj
  apply continuous_finsetSum
  intro n hn
  have hn1 : 1 ≤ n := by
    simp only [dyad, Finset.mem_filter, Finset.mem_Icc] at hn
    exact hn.1.1
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hcp : Continuous (fun t : ℝ => (n : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half t))) := by
    have hhalf : Continuous (fun t : ℝ => -(LeanLab.BHP1997.Thm4.half t)) := by
      unfold LeanLab.BHP1997.Thm4.half
      fun_prop
    exact hhalf.const_cpow (Or.inl hn0)
  exact continuous_const.mul hcp
private theorem partialSum_integral_le_pS9_m4w8q {B9 C9 : ℝ} (hB9 : 0 ≤ B9) (hC9 : 0 < C9)
    (hL9 : ∀ (x N T : ℝ) (q : ℕ) (S : Finset (ℝ × DirichletCharacter ℂ q)), 2 ≤ x → 2 ≤ N → N ≤ x → 2 ≤ T → T ≤ x → 1 ≤ q → (q : ℝ) ≤ x → LeanLab.BHP1997.Thm4.WellSpaced S → (∀ p ∈ S, |p.1| ≤ T) → ∑ p ∈ S, ‖LeanLab.BHP1997.MeanValue132.partialSum N p.2 p.1‖ ^ 4 ≤ C9 * ((q : ℝ) * T * Real.log x ^ B9 + LeanLab.BHP1997.MeanValue132.remainder x N T S))
    (q : ℕ) [NeZero q] (U T X d : ℝ)
    (hq1 : 1 ≤ q) (hU : 3 ≤ U) (hT : 2 ≤ T) (hX2 : 2 ≤ X)
    (hUX : 2 * U ≤ X) (hTX : 2 * T ≤ X) (hqX : (q : ℝ) ≤ X)
    (hqT : (q : ℝ) ≤ T) (hd : 0 ≤ d)
    (hUXlog : U ≤ T * Real.log X ^ d)
    (hlogX : 1 ≤ Real.log X) :
    ∫ t in (-T)..T, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum U χ t‖ ^ 4 ≤ (10 * C9 + 384) * (q : ℝ) * T * Real.log X ^ (B9 + 4 + 2 * d) := by
  exact partialSum_integral_bound_pS9_m4w8q hB9 hC9 hL9 q U T X d hq1 hU hT hX2 hUX hTX hqX hqT hd hUXlog hlogX
private theorem fj_const_integral_bound_pS9_m4w8q
    {B9 C9 : ℝ} (hB9 : 0 ≤ B9) (hC9 : 0 < C9)
    (hL9 : ∀ (x N T : ℝ) (q : ℕ) (S : Finset (ℝ × DirichletCharacter ℂ q)), 2 ≤ x → 2 ≤ N → N ≤ x → 2 ≤ T → T ≤ x → 1 ≤ q → (q : ℝ) ≤ x → LeanLab.BHP1997.Thm4.WellSpaced S → (∀ p ∈ S, |p.1| ≤ T) → ∑ p ∈ S, ‖LeanLab.BHP1997.MeanValue132.partialSum N p.2 p.1‖ ^ 4 ≤ C9 * ((q : ℝ) * T * Real.log x ^ B9 + LeanLab.BHP1997.MeanValue132.remainder x N T S))
    (q : ℕ) [NeZero q] (x T X d : ℝ) (j : ℕ)
    (hj : 2 ≤ j) (hj2 : j ≤ 10)
    (hq1 : 1 ≤ q) (hx : 3 ≤ x) (hT : 2 ≤ T) (hX2 : 2 ≤ X)
    (h4xX : 4 * x ≤ X) (hTX : 2 * T ≤ X) (hqX : (q : ℝ) ≤ X)
    (hqT : (q : ℝ) ≤ T) (hd : 0 ≤ d)
    (hxT : 2 * x ≤ T * Real.log X ^ d)
    (hlogX : 1 ≤ Real.log X) :
    ∫ t in (-T)..T, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖fj j x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4 ≤ 16 * (10 * C9 + 384) * (q : ℝ) * T * Real.log X ^ (B9 + 4 + 2 * d) := by
  have hbound2x := partialSum_integral_bound_pS9_m4w8q hB9 hC9 hL9 q (2 * x) T X d
    hq1 (by linarith) hT hX2 (by linarith) hTX hqX hqT hd hxT hlogX
  have hboundx := partialSum_integral_bound_pS9_m4w8q hB9 hC9 hL9 q x T X d
    hq1 hx hT hX2 (by linarith) hTX hqX hqT hd (by linarith) hlogX
  have hnorm2x := partialSum_continuous_pS9_m4w8q (2 * x) q
  have hpt : ∀ t : ℝ, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖fj j x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4 ≤ 8 * ((∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t‖ ^ 4) + (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4)) := by
    intro t
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro χ hχ
    have hid := fj_const_eq_partialSum_sub_pS9_m4w8q j hj hj2 x (by linarith) χ t
    have htri := norm_sub_le
      (LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t)
      (LeanLab.BHP1997.MeanValue132.partialSum x χ t)
    calc ‖fj j x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4
        = ‖LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t - LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4 := by rw [hid]
      _ ≤ (‖LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t‖ + ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖) ^ 4 := by
            gcongr
      _ ≤ 8 * (‖LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t‖ ^ 4 + ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4) := add_four_le_eight_pS9_m4w8q (norm_nonneg _) (norm_nonneg _)
      _ = 8 * ‖LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t‖ ^ 4 + 8 * ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4 := by ring
  have hint_left : IntervalIntegrable (fun t : ℝ => ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖fj j x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4) MeasureTheory.volume (-T) T := by
    apply Continuous.intervalIntegrable
    apply continuous_finsetSum
    intro χ hχ
    exact ((fj_continuous_pS9_m4w8q j x q χ).norm).pow 4
  have hint_2x : IntervalIntegrable (fun t : ℝ => ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t‖ ^ 4)
      MeasureTheory.volume (-T) T := by
    apply Continuous.intervalIntegrable
    apply continuous_finsetSum
    intro χ hχ
    exact ((partialSum_continuous_pS9_m4w8q (2 * x) q χ).norm).pow 4
  have hint_x : IntervalIntegrable (fun t : ℝ => ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4)
      MeasureTheory.volume (-T) T := by
    apply Continuous.intervalIntegrable
    apply continuous_finsetSum
    intro χ hχ
    exact ((partialSum_continuous_pS9_m4w8q x q χ).norm).pow 4
  have hint_rhs : IntervalIntegrable (fun t : ℝ => 8 * ((∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t‖ ^ 4) + (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4)))
      MeasureTheory.volume (-T) T := by
    exact (hint_2x.add hint_x).const_mul 8
  have hint_le : ∫ t in (-T)..T, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖fj j x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4 ≤ 8 * ((∫ t in (-T)..T, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t‖ ^ 4) + (∫ t in (-T)..T, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4)) := by
    calc ∫ t in (-T)..T, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖fj j x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4
        ≤ ∫ t in (-T)..T, 8 * ((∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t‖ ^ 4) + (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4)) := by
            apply intervalIntegral.integral_mono_on (by linarith) hint_left hint_rhs
            intro t ht; exact hpt t
      _ = 8 * ((∫ t in (-T)..T, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t‖ ^ 4) + (∫ t in (-T)..T, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4)) := by
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_2x hint_x]
  -- combine bounds
  have hnon2x : 0 ≤ (10 * C9 + 384) := by positivity
  calc ∫ t in (-T)..T, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖fj j x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4
      ≤ 8 * ((∫ t in (-T)..T, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t‖ ^ 4) + (∫ t in (-T)..T, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4)) := hint_le
    _ ≤ 8 * (((10 * C9 + 384) * (q : ℝ) * T * Real.log X ^ (B9 + 4 + 2 * d)) + ((10 * C9 + 384) * (q : ℝ) * T * Real.log X ^ (B9 + 4 + 2 * d))) := by
          gcongr
    _ = 16 * (10 * C9 + 384) * (q : ℝ) * T * Real.log X ^ (B9 + 4 + 2 * d) := by ring
private theorem sum_weighted_fourth_le_pS9_m4w8q {ι : Type*} (s : Finset ι) (w V : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hV : ∀ i, 0 ≤ V i) :
    (∑ i ∈ s, w i * V i) ^ 4 ≤ (∑ i ∈ s, w i) ^ 3 * ∑ i ∈ s, w i * V i ^ 4 := by
  have h := Real.inner_le_weight_mul_Lp_of_nonneg s (p := 4) (by norm_num) w V hw hV
  simp only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  have hsum0 : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg (fun i _ => hw i)
  have hR0 : 0 ≤ ∑ i ∈ s, w i * V i ^ 4 := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (pow_nonneg (hV i) 4))
  have hLHS0 : 0 ≤ ∑ i ∈ s, w i * V i := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hV i))
  have hpow := pow_le_pow_left₀ hLHS0 h 4
  have h1 : ((∑ i ∈ s, w i) ^ (1 - (4 : ℝ)⁻¹)) ^ 4 = (∑ i ∈ s, w i) ^ 3 := by
    rw [← Real.rpow_natCast ((∑ i ∈ s, w i) ^ (1 - (4 : ℝ)⁻¹)) 4, ← Real.rpow_mul hsum0]
    norm_num
  have h2 : ((∑ i ∈ s, w i * V i ^ 4) ^ (4 : ℝ)⁻¹) ^ 4 = ∑ i ∈ s, w i * V i ^ 4 := by
    rw [← Real.rpow_natCast ((∑ i ∈ s, w i * V i ^ 4) ^ (4 : ℝ)⁻¹) 4, ← Real.rpow_mul hR0]
    norm_num
  calc (∑ i ∈ s, w i * V i) ^ 4
      ≤ ((∑ i ∈ s, w i) ^ (1 - (4 : ℝ)⁻¹) * (∑ i ∈ s, w i * V i ^ 4) ^ (4 : ℝ)⁻¹) ^ 4 := hpow
    _ = ((∑ i ∈ s, w i) ^ (1 - (4 : ℝ)⁻¹)) ^ 4 * ((∑ i ∈ s, w i * V i ^ 4) ^ (4 : ℝ)⁻¹) ^ 4 := by rw [mul_pow]
    _ = (∑ i ∈ s, w i) ^ 3 * ∑ i ∈ s, w i * V i ^ 4 := by rw [h1, h2]
private theorem sum_range_sub_mul_by_parts_pS9_m4w8q (L N : ℕ) (A f : ℕ → ℂ) (hAL : A L = 0) :
    ∑ j ∈ Finset.range N, f (L + j + 1) * (A (L + j + 1) - A (L + j)) = f (L + N) * A (L + N) - ∑ j ∈ Finset.range N, (f (L + j + 1) - f (L + j)) * A (L + j) := by
  induction N with
  | zero => simp [hAL]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hA : L + (N + 1) = L + N + 1 := by omega
    rw [hA]
    ring
private theorem fj_one_identity_pS9_m4w8q {q : ℕ} [NeZero q] (x : ℝ) (hx : 0 ≤ x)
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    fj 1 x χ (LeanLab.BHP1997.Thm4.half t) = ((Real.log ((⌊2 * x⌋₊ : ℕ) : ℝ) : ℝ) : ℂ) * (LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t - LeanLab.BHP1997.MeanValue132.partialSum x χ t) - ∑ j ∈ Finset.range (⌊2 * x⌋₊ - ⌊x⌋₊), (((Real.log (((⌊x⌋₊ + j + 1 : ℕ) : ℝ)) : ℝ) : ℂ) - ((Real.log (((⌊x⌋₊ + j : ℕ) : ℝ)) : ℝ) : ℂ)) * (LeanLab.BHP1997.MeanValue132.partialSum
              (((⌊x⌋₊ + j : ℕ) : ℝ)) χ t - LeanLab.BHP1997.MeanValue132.partialSum x χ t) := by
  set L : ℕ := ⌊x⌋₊ with hLdef
  set M : ℕ := ⌊2 * x⌋₊ with hMdef
  set N : ℕ := M - L with hNdef
  have hLM : L ≤ M := by
    rw [hLdef, hMdef]
    exact Nat.floor_mono (by linarith : x ≤ 2 * x)
  have hLN : L + N = M := by
    rw [hNdef]; exact Nat.add_sub_of_le hLM
  let A : ℕ → ℂ := fun k => LeanLab.BHP1997.MeanValue132.partialSum ((k : ℕ) : ℝ) χ t - LeanLab.BHP1997.MeanValue132.partialSum x χ t
  let f : ℕ → ℂ := fun n => ((Real.log ((n : ℕ) : ℝ)) : ℂ)
  have hAL : A L = 0 := by
    simp only [A]
    have hfl : LeanLab.BHP1997.MeanValue132.partialSum ((L : ℕ) : ℝ) χ t = LeanLab.BHP1997.MeanValue132.partialSum x χ t := by
      unfold LeanLab.BHP1997.MeanValue132.partialSum
      rw [Nat.floor_natCast, hLdef]
    rw [hfl, sub_self]
  have hfj_eq : fj 1 x χ (LeanLab.BHP1997.Thm4.half t) = ∑ j ∈ Finset.range N, f (L + j + 1) * (A (L + j + 1) - A (L + j)) := by
    unfold fj
    rw [dyad_eq_Icc_floor_pS9_m4w8q hx, ← hLdef, ← hMdef]
    have hre := sum_Icc_floor_eq_range_pS9_m4w8q L M hLM
      (fun n : ℕ => aj 1 n * χ n * (n : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half t)))
    have hML : M - L = N := hNdef.symm
    rw [hML] at hre
    rw [hre]
    apply Finset.sum_congr rfl
    intro j hj
    have hdiff := partialSum_nat_succ_sub_pS9_m4w8q q χ t (L + j)
    have hAsub : A (L + j + 1) - A (L + j) = LeanLab.BHP1997.MeanValue132.partialSum (((L + j + 1 : ℕ)) : ℝ) χ t - LeanLab.BHP1997.MeanValue132.partialSum (((L + j : ℕ)) : ℝ) χ t := by
      simp only [A]; ring
    have hstep : L + j + 1 = (L + j) + 1 := by omega
    rw [hAsub, hstep, hdiff]
    have haj : aj 1 (L + j + 1) = ((Real.log (((L + j + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
      unfold aj; simp
    rw [haj]
    ring
  rw [hfj_eq]
  have hprime := sum_range_sub_mul_by_parts_pS9_m4w8q L N A f hAL
  rw [hprime]
  have hA_M : A (L + N) = LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t - LeanLab.BHP1997.MeanValue132.partialSum x χ t := by
    simp only [A]
    rw [hLN]
    have hfloorM : ⌊(M : ℝ)⌋₊ = ⌊2 * x⌋₊ := by rw [Nat.floor_natCast, hMdef]
    unfold LeanLab.BHP1997.MeanValue132.partialSum
    rw [hfloorM]
  have hf_M : f (L + N) = ((Real.log ((⌊2 * x⌋₊ : ℕ) : ℝ) : ℝ) : ℂ) := by
    simp only [f, hLN]
    rw [hMdef]
  rw [hA_M, hf_M]
private theorem fj_one_integral_bound_pS9_m4w8q
    {B9 C9 : ℝ} (hB9 : 0 ≤ B9) (hC9 : 0 < C9)
    (hL9 : ∀ (x N T : ℝ) (q : ℕ) (S : Finset (ℝ × DirichletCharacter ℂ q)), 2 ≤ x → 2 ≤ N → N ≤ x → 2 ≤ T → T ≤ x → 1 ≤ q → (q : ℝ) ≤ x → LeanLab.BHP1997.Thm4.WellSpaced S → (∀ p ∈ S, |p.1| ≤ T) → ∑ p ∈ S, ‖LeanLab.BHP1997.MeanValue132.partialSum N p.2 p.1‖ ^ 4 ≤ C9 * ((q : ℝ) * T * Real.log x ^ B9 + LeanLab.BHP1997.MeanValue132.remainder x N T S))
    (q : ℕ) [NeZero q] (x T X d : ℝ)
    (hq1 : 1 ≤ q) (hx : 3 ≤ x) (hT : 2 ≤ T) (hX2 : 2 ≤ X)
    (h4xX : 4 * x ≤ X) (hTX : 2 * T ≤ X) (hqX : (q : ℝ) ≤ X)
    (hqT : (q : ℝ) ≤ T) (hd : 0 ≤ d)
    (hxT : 2 * x ≤ T * Real.log X ^ d)
    (hlogX : 1 ≤ Real.log X) :
    ∫ t in (-T)..T, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖fj 1 x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4 ≤ 256 * (10 * C9 + 384) * (q : ℝ) * T * Real.log X ^ (B9 + 8 + 2 * d) := by
  classical
  set Lx : ℝ := Real.log X with hLxdef
  have hLx0 : 0 ≤ Lx := by linarith
  set L : ℕ := ⌊x⌋₊ with hLdef
  set M : ℕ := ⌊2 * x⌋₊ with hMdef
  set N : ℕ := M - L with hNdef
  have hLM : L ≤ M := by
    rw [hLdef, hMdef]
    exact Nat.floor_mono (by linarith : x ≤ 2 * x)
  have hLN : L + N = M := by
    rw [hNdef]; exact Nat.add_sub_of_le hLM
  have hL3 : 3 ≤ L := by
    rw [hLdef]
    exact Nat.le_floor (by exact_mod_cast hx)
  have hMpos : 0 < M := by
    have : L ≤ M := hLM
    omega
  have hNpos : 1 ≤ N := by
    have hM2L : 2 * L ≤ M := by
      rw [hMdef, hLdef]
      apply Nat.le_floor
      have hLle : (L : ℝ) ≤ x := by
        rw [hLdef]; exact Nat.floor_le (by linarith)
      push_cast
      linarith
    omega
  have hlogM_le : Real.log (M : ℝ) ≤ Lx := by
    rw [hLxdef]
    apply Real.log_le_log (by exact_mod_cast hMpos)
    have hMle : (M : ℝ) ≤ 2 * x := by
      rw [hMdef]
      exact Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * x)
    linarith
  have hlogM0 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
  let W : ℕ → ℝ := fun k =>
    if k = 0 then Real.log (M : ℝ)
    else Real.log (((L + (k - 1) + 1 : ℕ) : ℝ)) - Real.log (((L + (k - 1) : ℕ) : ℝ))
  let U : ℕ → ℝ := fun k =>
    if k = 0 then 2 * x else (((L + (k - 1) : ℕ) : ℝ))
  have hW_nonneg : ∀ k, 0 ≤ W k := by
    intro k
    dsimp [W]
    by_cases hk : k = 0
    · simp [hk, hlogM0]
    · rw [if_neg hk]
      have h1 : 1 ≤ L + (k - 1) := by omega
      have h2 : L + (k - 1) ≤ L + (k - 1) + 1 := by omega
      exact sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast (show 0 < L + (k - 1) by omega))
        (by exact_mod_cast h2))
  have hWsum_le : ∑ k ∈ Finset.range (N + 1), W k ≤ 2 * Lx := by
    have hWsum' : ∑ k ∈ Finset.range (N + 1), W k = Real.log (M : ℝ) + ∑ k ∈ Finset.range N, (Real.log (((L + k + 1 : ℕ) : ℝ)) - Real.log (((L + k : ℕ) : ℝ))) := by
      rw [Finset.sum_range_succ']
      have hW0 : W 0 = Real.log (M : ℝ) := by simp [W]
      rw [hW0, add_comm]
      congr 1
    have htel : ∑ k ∈ Finset.range N, (Real.log (((L + k + 1 : ℕ) : ℝ)) - Real.log (((L + k : ℕ) : ℝ))) = Real.log (M : ℝ) - Real.log (L : ℝ) := by
      have h := Finset.sum_range_sub (fun k : ℕ => Real.log (((L + k : ℕ) : ℝ))) N
      simp only [Nat.add_assoc]
      rw [h]
      have hLN' : L + N = M := hLN
      simp only [Nat.add_zero, hLN']
    rw [hWsum', htel]
    have hlogL0 : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ L by omega))
    have hlogMle := hlogM_le
    linarith
  have hU_ge3 : ∀ k ∈ Finset.range (N + 1), 3 ≤ U k := by
    intro k hk
    dsimp [U]
    by_cases hk0 : k = 0
    · simp [hk0]; linarith
    · simp only [hk0, if_false]
      have : 1 ≤ k := by omega
      have hLle : L ≤ L + (k - 1) := by omega
      have : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL3
      have : (L : ℝ) ≤ ((L + (k - 1) : ℕ) : ℝ) := by exact_mod_cast hLle
      linarith
  have hU_2leX : ∀ k ∈ Finset.range (N + 1), 2 * U k ≤ X := by
    intro k hk
    dsimp [U]
    by_cases hk0 : k = 0
    · simp [hk0]; linarith
    · simp only [hk0, if_false]
      have hklt : k < N + 1 := Finset.mem_range.mp hk
      have hk_le : k ≤ N := by omega
      have hUle : (L + (k - 1) : ℕ) ≤ M := by
        have : L + (k - 1) ≤ L + N := by omega
        simpa [hLN] using this
      have hUleR : ((L + (k - 1) : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hUle
      have hMle : (M : ℝ) ≤ 2 * x := by
        rw [hMdef]; exact Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * x)
      linarith
  have hU_leT : ∀ k ∈ Finset.range (N + 1), U k ≤ T * Lx ^ d := by
    intro k hk
    dsimp [U]
    by_cases hk0 : k = 0
    · simp [hk0]; rw [hLxdef]; exact hxT
    · simp only [hk0, if_false]
      have hklt : k < N + 1 := Finset.mem_range.mp hk
      have hk_le : k ≤ N := by omega
      have hUle : ((L + (k - 1) : ℕ) : ℝ) ≤ 2 * x := by
        have hUle_nat : L + (k - 1) ≤ M := by
          have : L + (k - 1) ≤ L + N := by omega
          simpa [hLN] using this
        have hMle : (M : ℝ) ≤ 2 * x := by
          rw [hMdef]; exact Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * x)
        exact (by exact_mod_cast hUle_nat : ((L + (k - 1) : ℕ) : ℝ) ≤ (M : ℝ)).trans hMle
      rw [hLxdef] at hxT
      linarith
  have hU_integral_bound : ∀ k ∈ Finset.range (N + 1), ∫ t in (-T)..T, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4 ≤ (10 * C9 + 384) * (q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d) := by
    intro k hk
    have hU3 := hU_ge3 k hk
    have hU2X := hU_2leX k hk
    have hUT := hU_leT k hk
    have hlogX' : 1 ≤ Real.log X := hlogX
    have hUT' : U k ≤ T * Real.log X ^ d := by rwa [hLxdef] at hUT
    have := partialSum_integral_bound_pS9_m4w8q hB9 hC9 hL9 q (U k) T X d
      hq1 hU3 hT hX2 hU2X hTX hqX hqT hd hUT' hlogX'
    simpa [hLxdef] using this
  have hPSx_integral_bound :
      ∫ t in (-T)..T, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4 ≤ (10 * C9 + 384) * (q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d) := by
    have hxT' : x ≤ T * Real.log X ^ d := by
      have h := hxT
      rw [hLxdef] at h
      linarith
    have h := partialSum_integral_bound_pS9_m4w8q hB9 hC9 hL9 q x T X d
      hq1 hx hT hX2 (by linarith) hTX hqX hqT hd hxT' hlogX
    simpa [hLxdef] using h
  have hpoint (t : ℝ) (χ : DirichletCharacter ℂ q) :
      ‖fj 1 x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4 ≤ 8 * (2 * Lx) ^ 3 * ∑ k ∈ Finset.range (N + 1), W k * (‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4 + ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4) := by
    have hid := fj_one_identity_pS9_m4w8q x (by linarith) χ t
    let V : ℕ → ℝ := fun k =>
      if k = 0 then
        ‖LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t‖ + ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖
      else
        ‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ + ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖
    have hV_nonneg : ∀ k, 0 ≤ V k := by
      intro k; dsimp [V]; split_ifs <;> positivity
    have hfj_le : ‖fj 1 x χ (LeanLab.BHP1997.Thm4.half t)‖ ≤ ∑ k ∈ Finset.range (N + 1), W k * V k := by
      let T1 : ℂ := ((Real.log ((⌊2 * x⌋₊ : ℕ) : ℝ) : ℝ) : ℂ) * (LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t - LeanLab.BHP1997.MeanValue132.partialSum x χ t)
      let T2 : ℂ := ∑ j ∈ Finset.range (⌊2 * x⌋₊ - ⌊x⌋₊), (((Real.log (((⌊x⌋₊ + j + 1 : ℕ) : ℝ)) : ℝ) : ℂ) - ((Real.log (((⌊x⌋₊ + j : ℕ) : ℝ)) : ℝ) : ℂ)) * (LeanLab.BHP1997.MeanValue132.partialSum
              (((⌊x⌋₊ + j : ℕ) : ℝ)) χ t - LeanLab.BHP1997.MeanValue132.partialSum x χ t)
      have htri : ‖T1 - T2‖ ≤ ‖T1‖ + ‖T2‖ := norm_sub_le _ _
      have hT1 : ‖T1‖ ≤ W 0 * V 0 := by
        dsimp [T1, W, V]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlogM0]
        have h := norm_sub_le
          (LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t)
          (LeanLab.BHP1997.MeanValue132.partialSum x χ t)
        have hsimp : (Real.log ((⌊2 * x⌋₊ : ℕ) : ℝ)) = Real.log (M : ℝ) := by rw [hMdef]
        rw [hsimp]
        exact mul_le_mul_of_nonneg_left h hlogM0
      have hT2 : ‖T2‖ ≤ ∑ j ∈ Finset.range N, W (j + 1) * V (j + 1) := by
        have hNsub : ⌊2 * x⌋₊ - ⌊x⌋₊ = N := by
          rw [hNdef, hMdef, hLdef]
        dsimp only [T2]
        rw [hNsub]
        calc ‖∑ j ∈ Finset.range N, (((Real.log (((⌊x⌋₊ + j + 1 : ℕ) : ℝ)) : ℝ) : ℂ) - ((Real.log (((⌊x⌋₊ + j : ℕ) : ℝ)) : ℝ) : ℂ)) * (LeanLab.BHP1997.MeanValue132.partialSum (((⌊x⌋₊ + j : ℕ) : ℝ)) χ t - LeanLab.BHP1997.MeanValue132.partialSum x χ t)‖
            ≤ ∑ j ∈ Finset.range N, ‖(((Real.log (((⌊x⌋₊ + j + 1 : ℕ) : ℝ)) : ℝ) : ℂ) - ((Real.log (((⌊x⌋₊ + j : ℕ) : ℝ)) : ℝ) : ℂ)) * (LeanLab.BHP1997.MeanValue132.partialSum (((⌊x⌋₊ + j : ℕ) : ℝ)) χ t - LeanLab.BHP1997.MeanValue132.partialSum x χ t)‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range N, W (j + 1) * V (j + 1) := by
              apply Finset.sum_le_sum
              intro j hj
              rw [norm_mul]
              have hcoef : ‖(((Real.log (((⌊x⌋₊ + j + 1 : ℕ) : ℝ)) : ℝ) : ℂ) - ((Real.log (((⌊x⌋₊ + j : ℕ) : ℝ)) : ℝ) : ℂ))‖ = W (j + 1) := by
                rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
                have hle : Real.log (((⌊x⌋₊ + j : ℕ) : ℝ)) ≤ Real.log (((⌊x⌋₊ + j + 1 : ℕ) : ℝ)) := by
                  apply Real.log_le_log (by exact_mod_cast (show 0 < ⌊x⌋₊ + j by omega))
                  exact_mod_cast (show ⌊x⌋₊ + j ≤ ⌊x⌋₊ + j + 1 by omega)
                rw [abs_of_nonneg (sub_nonneg.mpr hle)]
                dsimp [W]
              have hval : ‖LeanLab.BHP1997.MeanValue132.partialSum (((⌊x⌋₊ + j : ℕ) : ℝ)) χ t - LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ≤ V (j + 1) := by
                have hk : j + 1 ≠ 0 := by omega
                have hsub : j + 1 - 1 = j := by omega
                have hU : U (j + 1) = (((⌊x⌋₊ + j : ℕ)) : ℝ) := by
                  dsimp [U]
                have hVeq : V (j + 1) = ‖LeanLab.BHP1997.MeanValue132.partialSum (U (j + 1)) χ t‖ + ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ := by
                  simp [V, hk]
                rw [hVeq, ← hU]
                exact norm_sub_le _ _
              rw [hcoef]
              exact mul_le_mul_of_nonneg_left hval (hW_nonneg (j + 1))
      calc ‖fj 1 x χ (LeanLab.BHP1997.Thm4.half t)‖
          = ‖T1 - T2‖ := by rw [hid]
        _ ≤ ‖T1‖ + ‖T2‖ := htri
        _ ≤ W 0 * V 0 + ∑ j ∈ Finset.range N, W (j + 1) * V (j + 1) := add_le_add hT1 hT2
        _ = ∑ k ∈ Finset.range (N + 1), W k * V k := by
            rw [Finset.sum_range_succ']
            ring
    have hholder := sum_weighted_fourth_le_pS9_m4w8q (Finset.range (N + 1)) W V hW_nonneg hV_nonneg
    have hpow_le : ‖fj 1 x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4 ≤ (∑ k ∈ Finset.range (N + 1), W k * V k) ^ 4 := by
      exact pow_le_pow_left₀ (norm_nonneg _) hfj_le 4
    have hV4 : ∀ k, V k ^ 4 ≤ 8 * (‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4 + ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4) := by
      intro k
      dsimp [V]
      split_ifs with hk
      · have hU0 : U k = 2 * x := by rw [hk]; dsimp [U]
        rw [hU0]
        exact add_four_le_eight_pS9_m4w8q (norm_nonneg _) (norm_nonneg _)
      · exact add_four_le_eight_pS9_m4w8q (norm_nonneg _) (norm_nonneg _)
    calc ‖fj 1 x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4
        ≤ (∑ k ∈ Finset.range (N + 1), W k * V k) ^ 4 := hpow_le
      _ ≤ (∑ k ∈ Finset.range (N + 1), W k) ^ 3 * ∑ k ∈ Finset.range (N + 1), W k * V k ^ 4 := hholder
      _ ≤ (2 * Lx) ^ 3 * ∑ k ∈ Finset.range (N + 1), W k * V k ^ 4 := by
            have hW3 : (∑ k ∈ Finset.range (N + 1), W k) ^ 3 ≤ (2 * Lx) ^ 3 := pow_le_pow_left₀ (Finset.sum_nonneg (fun (k : ℕ) (_ : k ∈ Finset.range (N + 1)) => hW_nonneg k))
                hWsum_le 3
            have hsumVV : 0 ≤ ∑ k ∈ Finset.range (N + 1), W k * V k ^ 4 := Finset.sum_nonneg (fun k _ => mul_nonneg (hW_nonneg k) (pow_nonneg (hV_nonneg k) 4))
            exact mul_le_mul_of_nonneg_right hW3 hsumVV
      _ ≤ (2 * Lx) ^ 3 * ∑ k ∈ Finset.range (N + 1), W k * (8 * (‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4 + ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Finset.sum_le_sum
            intro k hk
            exact mul_le_mul_of_nonneg_left (hV4 k) (hW_nonneg k)
      _ = 8 * (2 * Lx) ^ 3 * ∑ k ∈ Finset.range (N + 1), W k * (‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4 + ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k hk; ring
  -- integrate pointwise bound
  set fullχ : Finset (DirichletCharacter ℂ q) := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1) with hfulldef
  have hpoint_sum (t : ℝ) :
      ∑ χ ∈ fullχ, ‖fj 1 x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4 ≤ 8 * (2 * Lx) ^ 3 * ∑ χ ∈ fullχ, ∑ k ∈ Finset.range (N + 1), W k * (‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4 + ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro χ hχ
    exact hpoint t χ
  have hcont_term (k : ℕ) :
      Continuous (fun t : ℝ => ∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4) := by
    apply continuous_finsetSum
    intro χ hχ
    exact ((partialSum_continuous_pS9_m4w8q (U k) q χ).norm).pow 4
  have hcont_x :
      Continuous (fun t : ℝ => ∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4) := by
    apply continuous_finsetSum
    intro χ hχ
    exact ((partialSum_continuous_pS9_m4w8q x q χ).norm).pow 4
  have hint_left : IntervalIntegrable (fun t : ℝ => ∑ χ ∈ fullχ, ‖fj 1 x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4)
      MeasureTheory.volume (-T) T := by
    apply Continuous.intervalIntegrable
    apply continuous_finsetSum
    intro χ hχ
    exact ((fj_continuous_pS9_m4w8q 1 x q χ).norm).pow 4
  have hint_right : IntervalIntegrable (fun t : ℝ => 8 * (2 * Lx) ^ 3 * ∑ χ ∈ fullχ, ∑ k ∈ Finset.range (N + 1), W k * (‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4 + ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4))
      MeasureTheory.volume (-T) T := by
    apply Continuous.intervalIntegrable
    apply Continuous.mul continuous_const
    apply continuous_finsetSum
    intro χ hχ
    apply continuous_finsetSum
    intro k hk
    apply Continuous.mul continuous_const
    apply Continuous.add
    · exact (((partialSum_continuous_pS9_m4w8q (U k) q χ).norm).pow 4)
    · exact (((partialSum_continuous_pS9_m4w8q x q χ).norm).pow 4)
  have hint_le : ∫ t in (-T)..T, ∑ χ ∈ fullχ, ‖fj 1 x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4 ≤ ∫ t in (-T)..T, 8 * (2 * Lx) ^ 3 * ∑ χ ∈ fullχ, ∑ k ∈ Finset.range (N + 1), W k * (‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4 + ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4) := by
    apply intervalIntegral.integral_mono_on (by linarith) hint_left hint_right
    intro t ht
    exact hpoint_sum t
  have hterm_cont (k : ℕ) (χ : DirichletCharacter ℂ q) :
      Continuous (fun t : ℝ => ‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4 + ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4) := by
    apply Continuous.add
    · exact (((partialSum_continuous_pS9_m4w8q (U k) q χ).norm).pow 4)
    · exact (((partialSum_continuous_pS9_m4w8q x q χ).norm).pow 4)
  have hrewrite_integral :
      ∫ t in (-T)..T, 8 * (2 * Lx) ^ 3 * ∑ χ ∈ fullχ, ∑ k ∈ Finset.range (N + 1), W k * (‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4 + ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4) = 8 * (2 * Lx) ^ 3 * ∑ k ∈ Finset.range (N + 1), W k * ((∫ t in (-T)..T, ∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4) + (∫ t in (-T)..T, ∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4)) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hinside : ∀ t : ℝ, (∑ χ ∈ fullχ, ∑ k ∈ Finset.range (N + 1), W k * (‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4 + ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4)) = ∑ k ∈ Finset.range (N + 1), W k * (∑ χ ∈ fullχ, (‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4 + ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4)) := by
      intro t
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mul_sum]
    simp_rw [hinside]
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro k hk
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hA : IntervalIntegrable (fun t : ℝ => ∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4) MeasureTheory.volume (-T) T := by
        apply Continuous.intervalIntegrable
        apply continuous_finsetSum
        intro χ hχ
        exact ((partialSum_continuous_pS9_m4w8q (U k) q χ).norm).pow 4
      have hB : IntervalIntegrable (fun t : ℝ => ∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4) MeasureTheory.volume (-T) T := by
        apply Continuous.intervalIntegrable
        apply continuous_finsetSum
        intro χ hχ
        exact ((partialSum_continuous_pS9_m4w8q x q χ).norm).pow 4
      rw [← intervalIntegral.integral_add hA hB]
      congr 1
      funext t
      rw [Finset.sum_add_distrib]
    · intro k hk
      apply Continuous.intervalIntegrable
      apply Continuous.mul continuous_const
      apply continuous_finsetSum
      intro χ hχ
      exact hterm_cont k χ
  have hbound_sum :
      ∑ k ∈ Finset.range (N + 1), W k * ((∫ t in (-T)..T, ∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4) + (∫ t in (-T)..T, ∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4)) ≤ 4 * Lx * ((10 * C9 + 384) * (q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d)) := by
    set Cq : ℝ := (10 * C9 + 384) * (q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d) with hCqdef
    have hCq0 : 0 ≤ Cq := by rw [hCqdef]; positivity
    have hinner : ∀ k ∈ Finset.range (N + 1), ((∫ t in (-T)..T, ∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4) + (∫ t in (-T)..T, ∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4)) ≤ 2 * Cq := by
      intro k hk
      have h1 := hU_integral_bound k hk
      have h2 := hPSx_integral_bound
      have h1' : ∫ t in (-T)..T, ∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4 ≤ (10 * C9 + 384) * (q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d) := by
        simpa [hfulldef] using h1
      have h2' : ∫ t in (-T)..T, ∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4 ≤ (10 * C9 + 384) * (q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d) := by
        simpa [hfulldef] using h2
      linarith
    calc ∑ k ∈ Finset.range (N + 1), W k * ((∫ t in (-T)..T, ∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4) + (∫ t in (-T)..T, ∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4))
        ≤ ∑ k ∈ Finset.range (N + 1), W k * (2 * Cq) := by
            apply Finset.sum_le_sum
            intro k hk
            exact mul_le_mul_of_nonneg_left (hinner k hk) (hW_nonneg k)
      _ = 2 * Cq * ∑ k ∈ Finset.range (N + 1), W k := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k hk; ring
      _ ≤ 2 * Cq * (2 * Lx) := by
            apply mul_le_mul_of_nonneg_left hWsum_le
            positivity
      _ = 4 * Lx * Cq := by ring
  calc ∫ t in (-T)..T, ∑ χ ∈ fullχ, ‖fj 1 x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4
      ≤ ∫ t in (-T)..T, 8 * (2 * Lx) ^ 3 * ∑ χ ∈ fullχ, ∑ k ∈ Finset.range (N + 1), W k * (‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4 + ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4) := hint_le
    _ = 8 * (2 * Lx) ^ 3 * ∑ k ∈ Finset.range (N + 1), W k * ((∫ t in (-T)..T, ∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4) + (∫ t in (-T)..T, ∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4)) := hrewrite_integral
    _ ≤ 8 * (2 * Lx) ^ 3 * (4 * Lx * ((10 * C9 + 384) * (q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d))) := by
        apply mul_le_mul_of_nonneg_left hbound_sum
        positivity
    _ = 256 * (10 * C9 + 384) * (q : ℝ) * T * (Lx ^ 4 * Lx ^ (B9 + 4 + 2 * d)) := by ring
    _ = 256 * (10 * C9 + 384) * (q : ℝ) * T * Lx ^ (B9 + 8 + 2 * d) := by
        have hLxpos : 0 < Lx := by linarith
        rw [← Real.rpow_natCast Lx 4, ← Real.rpow_add hLxpos]
        congr 2
        ring
    _ = 256 * (10 * C9 + 384) * (q : ℝ) * T * Real.log X ^ (B9 + 8 + 2 * d) := by
        rw [hLxdef]
private theorem cpow_neg_half_eq_exp_pS9_m4w8q (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half t)) = Complex.exp (-(Real.log (n : ℝ) / 2 : ℝ)) * Complex.exp (-(((Real.log (n : ℝ) * t : ℝ) : ℂ)) * Complex.I) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
    have := Complex.ofReal_log (x := (n : ℝ)) (by positivity)
    simpa using this
  rw [Complex.cpow_def_of_ne_zero hn0, hlog]
  have hexp : (((Real.log (n : ℝ) : ℝ) : ℂ) * -(1 / 2 + (t : ℂ) * Complex.I))
      = ((-(Real.log (n : ℝ) / 2) : ℝ) : ℂ) + (-(((Real.log (n : ℝ) * t : ℝ) : ℂ)) * Complex.I) := by
    push_cast
    ring
  unfold LeanLab.BHP1997.Thm4.half
  rw [hexp, Complex.exp_add]
  simp only [Complex.ofReal_neg]
private theorem card_pairs_mul_eq_le_divisors_pS9_m4w8q (D : Finset ℕ) (m : ℕ)
    (hDpos : ∀ n ∈ D, 0 < n) (hm : 0 < m) :
    ((D ×ˢ  D).filter (fun p : ℕ × ℕ => p.1 * p.2 = m)).card ≤ m.divisors.card := by
  classical
  let P := (D ×ˢ  D).filter (fun p : ℕ × ℕ => p.1 * p.2 = m)
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1) (P : Set (ℕ × ℕ)) := by
    intro a ha b hb hEq
    simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at ha hb
    have ha1 : 0 < a.1 := hDpos a.1 ha.1.1
    have h1 : a.1 * a.2 = m := ha.2
    have h2 : b.1 * b.2 = m := hb.2
    have hb1eq : b.1 = a.1 := hEq.symm
    have hmul : a.1 * a.2 = a.1 * b.2 := by
      rw [h1, ← h2, hb1eq]
    have h2eq : a.2 = b.2 := Nat.mul_left_cancel ha1 hmul
    exact Prod.ext hEq h2eq
  have hcard := Finset.card_image_of_injOn (s := P) (f := fun p : ℕ × ℕ => p.1) hinj
  have himg_sub : P.image (fun p : ℕ × ℕ => p.1) ⊆ m.divisors := by
    intro d hd
    dsimp [P] at hd
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product] at hd
    rcases hd with ⟨p, hp, rfl⟩
    obtain ⟨⟨h1, h2⟩, hprod⟩ := hp
    have hp1pos : 0 < p.1 := hDpos p.1 h1
    exact Nat.mem_divisors.mpr ⟨⟨p.2, hprod.symm⟩, hm.ne'⟩
  calc P.card = (P.image (fun p : ℕ × ℕ => p.1)).card := hcard.symm
    _ ≤ m.divisors.card := Finset.card_le_card himg_sub
private theorem fj_mobius_sq_eq_poly_pS9_m4w8q {q : ℕ} [NeZero q] (jj : ℕ) (hjj : 11 ≤ jj)
    (x : ℝ) (hx : 0 ≤ x) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    (fj jj x χ (LeanLab.BHP1997.Thm4.half t)) ^ 2 = LeanLab.BHP1997.Gallagher605.characterPolynomial χ
        (fun m : ℕ => (∑ n1 ∈ dyad x, ∑ n2 ∈ dyad x,
            if n1 * n2 = m then
              (ArithmeticFunction.moebius n1 : ℂ) * (ArithmeticFunction.moebius n2 : ℂ)
            else 0) * Complex.exp (-(Real.log (m : ℝ) / 2 : ℝ)))
        (⌊2 * x⌋₊ * ⌊2 * x⌋₊) t := by
  classical
  set D : Finset ℕ := dyad x with hDdef
  set M : ℕ := ⌊2 * x⌋₊ with hMdef
  have hDpos : ∀ n ∈ D, 0 < n := by
    intro n hn
    simp only [D, dyad, Finset.mem_filter, Finset.mem_Icc] at hn
    omega
  have hDle : ∀ n ∈ D, n ≤ M := by
    intro n hn
    simp only [D, dyad, M, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact hn.1.2
  have hDmem : ∀ n ∈ D, 1 ≤ n := fun n hn => by
    have := hDpos n hn; omega
  let c : ℕ → ℂ := fun m => ∑ n1 ∈ D, ∑ n2 ∈ D,
    if n1 * n2 = m then
      (ArithmeticFunction.moebius n1 : ℂ) * (ArithmeticFunction.moebius n2 : ℂ)
    else 0
  let a : ℕ → ℂ := fun m => c m * Complex.exp (-(Real.log (m : ℝ) / 2 : ℝ))
  have haj : ∀ n ∈ D, aj jj n = (ArithmeticFunction.moebius n : ℂ) := by
    intro n hn
    unfold aj
    have h1 : jj ≠ 1 := by omega
    have h2 : ¬ jj ≤ 10 := by omega
    simp [h1, h2]
  have hpair_set : ∀ n1 ∈ D, ∀ n2 ∈ D, n1 * n2 ∈ Finset.Icc 1 (M * M) := by
    intro n1 hn1 n2 hn2
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (hDpos n1 hn1) (hDpos n2 hn2), Nat.mul_le_mul (hDle n1 hn1) (hDle n2 hn2)⟩
  -- LHS as double sum
  have hLHS : (fj jj x χ (LeanLab.BHP1997.Thm4.half t)) ^ 2 = ∑ n1 ∈ D, ∑ n2 ∈ D, (ArithmeticFunction.moebius n1 : ℂ) * (ArithmeticFunction.moebius n2 : ℂ) * χ (((n1 * n2 : ℕ)) : ZMod q) * ((n1 : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half t)) * (n2 : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half t))) := by
    rw [sq]
    unfold fj
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro n1 hn1
    apply Finset.sum_congr rfl
    intro n2 hn2
    rw [haj n1 hn1, haj n2 hn2]
    have hχ : χ n1 * χ n2 = χ (((n1 * n2 : ℕ)) : ZMod q) := by
      have h1 : χ n1 = χ (n1 : ZMod q) := rfl
      have h2 : χ n2 = χ (n2 : ZMod q) := rfl
      have h3 : χ (((n1 * n2 : ℕ)) : ZMod q) = χ ((n1 : ZMod q) * (n2 : ZMod q)) := by
        congr 1
        push_cast
        rfl
      rw [h3, map_mul]
    rw [← hχ]
    ring
  -- RHS as double sum
  have hRHS_expanded : LeanLab.BHP1997.Gallagher605.characterPolynomial χ a (M * M) t = ∑ m ∈ Finset.Icc 1 (M * M), c m * (Complex.exp (-(Real.log (m : ℝ) / 2 : ℝ)) * (χ (m : ZMod q) * Complex.exp (-(((Real.log (m : ℝ) * t : ℝ) : ℂ)) * Complex.I))) := by
    unfold LeanLab.BHP1997.Gallagher605.characterPolynomial
    apply Finset.sum_congr rfl
    intro m hm
    dsimp [a]
    ring
  rw [hLHS, hRHS_expanded]
  -- swap sums and collapse the if
  have hcollapse : ∀ n1 ∈ D, ∀ n2 ∈ D, ∑ m ∈ Finset.Icc 1 (M * M), (if n1 * n2 = m then
          (ArithmeticFunction.moebius n1 : ℂ) * (ArithmeticFunction.moebius n2 : ℂ)
        else 0) * (Complex.exp (-(Real.log (m : ℝ) / 2 : ℝ)) * (χ (m : ZMod q) * Complex.exp (-(((Real.log (m : ℝ) * t : ℝ) : ℂ)) * Complex.I))) = (ArithmeticFunction.moebius n1 : ℂ) * (ArithmeticFunction.moebius n2 : ℂ) * (Complex.exp (-(Real.log (((n1 * n2 : ℕ) : ℝ)) / 2 : ℝ)) * (χ (((n1 * n2 : ℕ)) : ZMod q) * Complex.exp (-(((Real.log (((n1 * n2 : ℕ) : ℝ)) * t : ℝ) : ℂ)) * Complex.I))) := by
    intro n1 hn1 n2 hn2
    have hmem := hpair_set n1 hn1 n2 hn2
    have h := Finset.sum_ite_eq_of_mem (Finset.Icc 1 (M * M))
      (n1 * n2) (fun m : ℕ => (ArithmeticFunction.moebius n1 : ℂ) * (ArithmeticFunction.moebius n2 : ℂ) * (Complex.exp (-(Real.log (m : ℝ) / 2 : ℝ)) * (χ (m : ZMod q) * Complex.exp (-(((Real.log (m : ℝ) * t : ℝ) : ℂ)) * Complex.I)))) hmem
    -- rewrite the summand in h to match
    rw [← h]
    apply Finset.sum_congr rfl
    intro m hm
    by_cases hEq : n1 * n2 = m
    · simp [hEq]
    · simp [hEq]
  have hswap :
      (∑ m ∈ Finset.Icc 1 (M * M), c m * (Complex.exp (-(Real.log (m : ℝ) / 2 : ℝ)) * (χ (m : ZMod q) * Complex.exp (-(((Real.log (m : ℝ) * t : ℝ) : ℂ)) * Complex.I)))) = ∑ m ∈ Finset.Icc 1 (M * M), ∑ n1 ∈ D, ∑ n2 ∈ D, (if n1 * n2 = m then
            (ArithmeticFunction.moebius n1 : ℂ) * (ArithmeticFunction.moebius n2 : ℂ)
          else 0) * (Complex.exp (-(Real.log (m : ℝ) / 2 : ℝ)) * (χ (m : ZMod q) * Complex.exp (-(((Real.log (m : ℝ) * t : ℝ) : ℂ)) * Complex.I))) := by
    apply Finset.sum_congr rfl
    intro m hm
    dsimp [c]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n1 hn1
    rw [Finset.sum_mul]
  rw [hswap]
  have hswap2 :
      (∑ m ∈ Finset.Icc 1 (M * M), ∑ n1 ∈ D, ∑ n2 ∈ D, (if n1 * n2 = m then
            (ArithmeticFunction.moebius n1 : ℂ) * (ArithmeticFunction.moebius n2 : ℂ)
          else 0) * (Complex.exp (-(Real.log (m : ℝ) / 2 : ℝ)) * (χ (m : ZMod q) * Complex.exp (-(((Real.log (m : ℝ) * t : ℝ) : ℂ)) * Complex.I)))) = ∑ n1 ∈ D, ∑ n2 ∈ D, ∑ m ∈ Finset.Icc 1 (M * M), (if n1 * n2 = m then
          (ArithmeticFunction.moebius n1 : ℂ) * (ArithmeticFunction.moebius n2 : ℂ)
        else 0) * (Complex.exp (-(Real.log (m : ℝ) / 2 : ℝ)) * (χ (m : ZMod q) * Complex.exp (-(((Real.log (m : ℝ) * t : ℝ) : ℂ)) * Complex.I))) := by
    -- rearrange three sums
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n1 hn1
    rw [Finset.sum_comm]
  rw [hswap2]
  apply Finset.sum_congr rfl
  intro n1 hn1
  apply Finset.sum_congr rfl
  intro n2 hn2
  rw [hcollapse n1 hn1 n2 hn2]
  -- now term equality
  rw [cpow_neg_half_eq_exp_pS9_m4w8q n1 (hDmem n1 hn1) t, cpow_neg_half_eq_exp_pS9_m4w8q n2 (hDmem n2 hn2) t]
  have hn1pos : (0 : ℝ) < n1 := by exact_mod_cast hDpos n1 hn1
  have hn2pos : (0 : ℝ) < n2 := by exact_mod_cast hDpos n2 hn2
  have hlogprod : Real.log (((n1 * n2 : ℕ) : ℝ)) = Real.log (n1 : ℝ) + Real.log (n2 : ℝ) := by
    push_cast
    exact Real.log_mul (ne_of_gt hn1pos) (ne_of_gt hn2pos)
  have hexpsplit : (((Real.log (((n1 * n2 : ℕ) : ℝ)) * t : ℝ) : ℂ) * Complex.I)
      = ((Real.log (n1 : ℝ) * t : ℝ) : ℂ) * Complex.I + ((Real.log (n2 : ℝ) * t : ℝ) : ℂ) * Complex.I := by
    rw [hlogprod]
    push_cast
    ring
  have hexp1 : Complex.exp (-(((Real.log (n1 : ℝ) * t : ℝ) : ℂ)) * Complex.I) * Complex.exp (-(((Real.log (n2 : ℝ) * t : ℝ) : ℂ)) * Complex.I) = Complex.exp (-(((Real.log (((n1 * n2 : ℕ) : ℝ)) * t : ℝ) : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add, hexpsplit]
    congr 1
    ring
  have hexp2 : Complex.exp (-(Real.log (n1 : ℝ) / 2 : ℝ)) * Complex.exp (-(Real.log (n2 : ℝ) / 2 : ℝ)) = Complex.exp (-(Real.log (((n1 * n2 : ℕ) : ℝ)) / 2 : ℝ)) := by
    rw [← Complex.exp_add, hlogprod]
    congr 1
    push_cast
    ring
  set E1 : ℂ := Complex.exp (-(Real.log (n1 : ℝ) / 2 : ℝ))
  set E2 : ℂ := Complex.exp (-(Real.log (n2 : ℝ) / 2 : ℝ))
  set P1 : ℂ := Complex.exp (-(((Real.log (n1 : ℝ) * t : ℝ) : ℂ)) * Complex.I)
  set P2 : ℂ := Complex.exp (-(((Real.log (n2 : ℝ) * t : ℝ) : ℂ)) * Complex.I)
  have hE : E1 * E2 = Complex.exp (-(Real.log (((n1 * n2 : ℕ) : ℝ)) / 2 : ℝ)) := hexp2
  have hP : P1 * P2 = Complex.exp (-(((Real.log (((n1 * n2 : ℕ) : ℝ)) * t : ℝ) : ℂ) * Complex.I)) := hexp1
  calc (ArithmeticFunction.moebius n1 : ℂ) * (ArithmeticFunction.moebius n2 : ℂ) * χ (((n1 * n2 : ℕ)) : ZMod q) * ((E1 * P1) * (E2 * P2))
      = (ArithmeticFunction.moebius n1 : ℂ) * (ArithmeticFunction.moebius n2 : ℂ) * (E1 * E2) * (χ (((n1 * n2 : ℕ)) : ZMod q) * (P1 * P2)) := by ring
    _ = (ArithmeticFunction.moebius n1 : ℂ) * (ArithmeticFunction.moebius n2 : ℂ) * Complex.exp (-(Real.log (((n1 * n2 : ℕ) : ℝ)) / 2 : ℝ)) * (χ (((n1 * n2 : ℕ)) : ZMod q) * Complex.exp (-(((Real.log (((n1 * n2 : ℕ) : ℝ)) * t : ℝ) : ℂ) * Complex.I))) := by rw [hE, hP]
    _ = _ := by ring
private theorem characterPolynomial_continuous_pS9_m4w8q (q : ℕ) (χ : DirichletCharacter ℂ q)
    (a : ℕ → ℂ) (M : ℕ) :
    Continuous (fun t : ℝ => LeanLab.BHP1997.Gallagher605.characterPolynomial χ a M t) := by
  unfold LeanLab.BHP1997.Gallagher605.characterPolynomial
  apply continuous_finsetSum
  intro n hn
  have hlin : Continuous (fun t : ℝ => -((Real.log (n : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
    fun_prop
  exact continuous_const.mul (Complex.continuous_exp.comp hlin)
private theorem norm_c_le_divisors_pS9_m4w8q {q : ℕ} [NeZero q] (x : ℝ) (hx : 0 ≤ x)
    (m : ℕ) (hm : 0 < m) :
    ‖∑ n1 ∈ dyad x, ∑ n2 ∈ dyad x,
        if n1 * n2 = m then
          (ArithmeticFunction.moebius n1 : ℂ) * (ArithmeticFunction.moebius n2 : ℂ)
        else 0‖ ≤ (m.divisors.card : ℝ) := by
  classical
  let D : Finset ℕ := dyad x
  have hDpos : ∀ n ∈ D, 0 < n := by
    intro n hn
    simp only [D, dyad, Finset.mem_filter, Finset.mem_Icc] at hn
    omega
  let P : Finset (ℕ × ℕ) := (D ×ˢ  D).filter (fun p : ℕ × ℕ => p.1 * p.2 = m)
  have hsum_eq : (∑ n1 ∈ D, ∑ n2 ∈ D,
      if n1 * n2 = m then
        (ArithmeticFunction.moebius n1 : ℂ) * (ArithmeticFunction.moebius n2 : ℂ)
      else 0) = ∑ p ∈ P, (ArithmeticFunction.moebius p.1 : ℂ) * (ArithmeticFunction.moebius p.2 : ℂ) := by
    dsimp [P]
    rw [Finset.sum_filter, Finset.sum_product]
  rw [hsum_eq]
  calc ‖∑ p ∈ P, (ArithmeticFunction.moebius p.1 : ℂ) * (ArithmeticFunction.moebius p.2 : ℂ)‖
      ≤ ∑ p ∈ P, ‖(ArithmeticFunction.moebius p.1 : ℂ) * (ArithmeticFunction.moebius p.2 : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ P, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        rw [norm_mul]
        have h1 : ‖(ArithmeticFunction.moebius p.1 : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := p.1)
        have h2 : ‖(ArithmeticFunction.moebius p.2 : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := p.2)
        exact mul_le_one₀ h1 (norm_nonneg _) h2
    _ = (P.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (m.divisors.card : ℝ) := by
        exact_mod_cast card_pairs_mul_eq_le_divisors_pS9_m4w8q D m hDpos hm
private theorem fj_mobius_integral_bound_pS9_m4w8q (q : ℕ) [NeZero q]
    (jj : ℕ) (hjj : 11 ≤ jj) (x T N : ℝ)
    (hq1 : 1 ≤ q) (hx05 : 1 / 2 ≤ x) (hxN : x ≤ N ^ (1 / 10 : ℝ))
    (hN3 : 3 ≤ N) (hT2 : 2 ≤ T) (hN15 : N ^ (1 / 5 : ℝ) ≤ (q : ℝ) * T) :
    ∫ t in (-T)..T, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖fj jj x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4 ≤ 3000 * Real.pi ^ 3 * (q : ℝ) * T * Real.log N ^ 8 := by
  classical
  set L : ℝ := Real.log N with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef]
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hL0 : 0 ≤ L := by linarith
  set M : ℕ := ⌊2 * x⌋₊ with hMdef
  set M2 : ℕ := M * M with hM2def
  have hM_le : (M : ℝ) ≤ 2 * N ^ (1 / 10 : ℝ) := by
    rw [hMdef]
    have h1 : (M : ℝ) ≤ 2 * x := by
      rw [hMdef]
      exact Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * x)
    linarith
  have hM2_le : (M2 : ℝ) ≤ 4 * N ^ (1 / 5 : ℝ) := by
    rw [hM2def]
    push_cast
    have hsq : (M : ℝ) * (M : ℝ) ≤ (2 * N ^ (1 / 10 : ℝ)) * (2 * N ^ (1 / 10 : ℝ)) := by
      exact mul_le_mul hM_le hM_le (by positivity) (by positivity)
    calc (M : ℝ) * (M : ℝ) ≤ (2 * N ^ (1 / 10 : ℝ)) * (2 * N ^ (1 / 10 : ℝ)) := hsq
      _ = 4 * ((N ^ (1 / 10 : ℝ)) * (N ^ (1 / 10 : ℝ))) := by ring
      _ = 4 * (N ^ (1 / 10 : ℝ)) ^ 2 := by ring
      _ = 4 * N ^ (1 / 5 : ℝ) := by
            congr 1
            rw [← Real.rpow_natCast (N ^ (1 / 10 : ℝ)) 2, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ N)]
            norm_num
  have hM2_pos : 0 < M2 := by
    have hM1 : 1 ≤ M := by
      rw [hMdef]
      apply Nat.le_floor
      have h2 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hx05
      simpa [mul_comm] using h2
    have hMpos' : 0 < M := by omega
    rw [hM2def]
    exact Nat.mul_pos hMpos' hMpos'
  have hlogM2_le : Real.log (M2 : ℝ) ≤ 3 * L := by
    rw [hLdef]
    have hlogbound : Real.log (M2 : ℝ) ≤ Real.log (4 * N ^ (1 / 5 : ℝ)) := Real.log_le_log (by exact_mod_cast hM2_pos) hM2_le
    have h4N : 4 * N ^ (1 / 5 : ℝ) ≤ N ^ (3 : ℝ) := by
      have hpowle : N ^ (1 / 5 : ℝ) ≤ N := by
        have h := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ N)
          (by norm_num : (1 / 5 : ℝ) ≤ 1)
        simpa using h
      have h4le : (4 : ℝ) ≤ N * N := by nlinarith
      have h4Nle : 4 * N ^ (1 / 5 : ℝ) ≤ 4 * N := by
        exact mul_le_mul_of_nonneg_left hpowle (by norm_num)
      have h4N2 : 4 * N ≤ N * N * N := by nlinarith
      have hcube : N * N * N = N ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
      calc 4 * N ^ (1 / 5 : ℝ) ≤ 4 * N := h4Nle
        _ ≤ N * N * N := h4N2
        _ = N ^ (3 : ℝ) := hcube
    have hlogineq : Real.log (4 * N ^ (1 / 5 : ℝ)) ≤ Real.log (N ^ (3 : ℝ)) := Real.log_le_log (by positivity) h4N
    have hlogN3 : Real.log (N ^ (3 : ℝ)) = 3 * Real.log N := by
      rw [Real.log_rpow (by linarith)]
    linarith
  let D : Finset ℕ := dyad x
  let c : ℕ → ℂ := fun m => ∑ n1 ∈ D, ∑ n2 ∈ D,
    if n1 * n2 = m then
      (ArithmeticFunction.moebius n1 : ℂ) * (ArithmeticFunction.moebius n2 : ℂ)
    else 0
  let a : ℕ → ℂ := fun m => c m * Complex.exp (-(Real.log (m : ℝ) / 2 : ℝ))
  have hnorm_fj : ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), ‖fj jj x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4 = ‖LeanLab.BHP1997.Gallagher605.characterPolynomial χ a M2 t‖ ^ 2 := by
    intro χ t
    have hid := fj_mobius_sq_eq_poly_pS9_m4w8q jj hjj x (by linarith) χ t
    have h1 := congrArg (fun z : ℂ => ‖z‖ ^ 2) hid
    rw [norm_pow] at h1
    have hM2eq : (⌊2 * x⌋₊ * ⌊2 * x⌋₊) = M2 := by rw [hM2def, hMdef]
    rw [hM2eq] at h1
    rw [show ‖fj jj x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4
        = (‖fj jj x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 2) ^ 2 from by ring]
    simpa [D, c, a] using h1
  set fullχ : Finset (DirichletCharacter ℂ q) := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1) with hfulldef
  have hsum_le : ∀ t : ℝ, (∑ χ ∈ fullχ, ‖fj jj x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4) ≤ ∑ χ : DirichletCharacter ℂ q, ‖LeanLab.BHP1997.Gallagher605.characterPolynomial χ a M2 t‖ ^ 2 := by
    intro t
    calc ∑ χ ∈ fullχ, ‖fj jj x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4
        = ∑ χ ∈ fullχ, ‖LeanLab.BHP1997.Gallagher605.characterPolynomial χ a M2 t‖ ^ 2 := by
            apply Finset.sum_congr rfl
            intro χ hχ
            exact hnorm_fj χ t
      _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖LeanLab.BHP1997.Gallagher605.characterPolynomial χ a M2 t‖ ^ 2 := by
            rw [hfulldef, Finset.sum_filter]
            apply Finset.sum_le_sum
            intro χ hχ
            split_ifs with h
            · exact le_rfl
            · positivity
  have hcont_fj (χ : DirichletCharacter ℂ q) :
      Continuous (fun t : ℝ => ‖fj jj x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4) := by
    exact ((fj_continuous_pS9_m4w8q jj x q χ).norm).pow 4
  have hcont_poly (χ : DirichletCharacter ℂ q) :
      Continuous (fun t : ℝ => ‖LeanLab.BHP1997.Gallagher605.characterPolynomial χ a M2 t‖ ^ 2) := by
    exact ((characterPolynomial_continuous_pS9_m4w8q q χ a M2).norm).pow 2
  have hint_le : ∫ t in (-T)..T, ∑ χ ∈ fullχ, ‖fj jj x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4 ≤ ∫ t in (-T)..T, ∑ χ : DirichletCharacter ℂ q, ‖LeanLab.BHP1997.Gallagher605.characterPolynomial χ a M2 t‖ ^ 2 := by
    apply intervalIntegral.integral_mono_on (by linarith)
    · apply Continuous.intervalIntegrable
      apply continuous_finsetSum
      intro χ hχ
      exact hcont_fj χ
    · apply Continuous.intervalIntegrable
      apply continuous_finsetSum
      intro χ hχ
      exact hcont_poly χ
    · intro t ht
      exact hsum_le t
  have hswap_int : ∫ t in (-T)..T, ∑ χ : DirichletCharacter ℂ q, ‖LeanLab.BHP1997.Gallagher605.characterPolynomial χ a M2 t‖ ^ 2 = ∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T, ‖LeanLab.BHP1997.Gallagher605.characterPolynomial χ a M2 t‖ ^ 2 := by
    rw [intervalIntegral.integral_finsetSum]
    intro χ hχ
    exact (hcont_poly χ).intervalIntegrable _ _
  have hyb := LeanLab.BHP1997.Decomp513a.fixed_modulus_hybrid_mean_value q M2 a
    (by linarith : (1 : ℝ) ≤ T)
  have hcoef (n : ℕ) (hn : n ∈ Finset.Icc 1 M2) :
      ‖a n‖ ^ 2 ≤ ((n.divisors.card : ℝ) ^ 2) / (n : ℝ) := by
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnpos : 0 < n := by omega
    dsimp only [a]
    rw [norm_mul, mul_pow]
    have hexpnorm : ‖Complex.exp (-(Real.log (n : ℝ) / 2 : ℝ))‖ = Real.exp (-(Real.log (n : ℝ) / 2)) := by
      simpa using Complex.norm_exp_ofReal (-(Real.log (n : ℝ) / 2))
    rw [hexpnorm, exp_neg_half_log_eq_inv_sqrt_pS9_m4w8q hn1]
    have hc := norm_c_le_divisors_pS9_m4w8q (q := q) x (by linarith) n hnpos
    have hc2 : ‖c n‖ ^ 2 ≤ (n.divisors.card : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
    have hinv : (1 / Real.sqrt (n : ℝ)) ^ 2 = 1 / (n : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    rw [hinv]
    calc ‖c n‖ ^ 2 * (1 / (n : ℝ))
        ≤ (n.divisors.card : ℝ) ^ 2 * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_right hc2 (by positivity)
      _ = (n.divisors.card : ℝ) ^ 2 / (n : ℝ) := by ring
  have hrhs_bound :
      (2 * Real.pi ^ 3) * ∑ n ∈ Finset.Icc 1 M2, ((q : ℝ) * T + (n : ℝ)) * ‖a n‖ ^ 2 ≤ 3000 * Real.pi ^ 3 * (q : ℝ) * T * L ^ 8 := by
    have hstep : ∑ n ∈ Finset.Icc 1 M2, ((q : ℝ) * T + (n : ℝ)) * ‖a n‖ ^ 2 ≤ (q : ℝ) * T * (256 * L ^ 4) + (4 * (q : ℝ) * T) * (256 * L ^ 4) := by
      calc ∑ n ∈ Finset.Icc 1 M2, ((q : ℝ) * T + (n : ℝ)) * ‖a n‖ ^ 2
          ≤ ∑ n ∈ Finset.Icc 1 M2, ((q : ℝ) * T + (n : ℝ)) * (((n.divisors.card : ℝ) ^ 2) / (n : ℝ)) := by
              apply Finset.sum_le_sum
              intro n hn
              exact mul_le_mul_of_nonneg_left (hcoef n hn) (by positivity)
        _ = (q : ℝ) * T * (LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment 2 M2) + ∑ n ∈ Finset.Icc 1 M2, ((n.divisors.card : ℝ) ^ 2) := by
              unfold LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment
              have hsplit : ∀ n ∈ Finset.Icc 1 M2, ((q : ℝ) * T + (n : ℝ)) * (((n.divisors.card : ℝ) ^ 2) / (n : ℝ)) = (q : ℝ) * T * (((n.divisors.card : ℝ) ^ 2) / (n : ℝ)) + ((n.divisors.card : ℝ) ^ 2) := by
                intro n hn
                have hnpos : (0 : ℝ) < n := by
                  exact_mod_cast (show 0 < n by
                    have := (Finset.mem_Icc.mp hn).1; omega)
                field_simp
              rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ (q : ℝ) * T * (256 * L ^ 4) + (4 * (q : ℝ) * T) * (256 * L ^ 4) := by
              have hH := LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment_le 2 M2
              have hHle : LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment 2 M2 ≤ 256 * L ^ 4 := by
                have hbase : 1 + Real.log (M2 : ℝ) ≤ 4 * L := by linarith
                have hbase0 : 0 ≤ 1 + Real.log (M2 : ℝ) := by positivity
                calc LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment 2 M2
                    ≤ (1 + Real.log (M2 : ℝ)) ^ (2 ^ 2) := hH
                  _ = (1 + Real.log (M2 : ℝ)) ^ 4 := by norm_num
                  _ ≤ (4 * L) ^ 4 := pow_le_pow_left₀ hbase0 hbase 4
                  _ = 256 * L ^ 4 := by ring
              have hsum_tau : ∑ n ∈ Finset.Icc 1 M2, ((n.divisors.card : ℝ) ^ 2) ≤ (M2 : ℝ) * LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment 2 M2 := by
                unfold LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment
                rw [Finset.mul_sum]
                apply Finset.sum_le_sum
                intro n hn
                have hnpos : (0 : ℝ) < n := by
                  exact_mod_cast (show 0 < n by
                    have := (Finset.mem_Icc.mp hn).1; omega)
                have hnle : (n : ℝ) ≤ (M2 : ℝ) := by
                  exact_mod_cast (Finset.mem_Icc.mp hn).2
                calc ((n.divisors.card : ℝ) ^ 2)
                    = (n : ℝ) * (((n.divisors.card : ℝ) ^ 2) / (n : ℝ)) := by
                      field_simp
                  _ ≤ (M2 : ℝ) * (((n.divisors.card : ℝ) ^ 2) / (n : ℝ)) := by
                      exact mul_le_mul_of_nonneg_right hnle (by positivity)
              have hM2le_qT : (M2 : ℝ) ≤ 4 * ((q : ℝ) * T) := by
                have := mul_le_mul_of_nonneg_right hM2_le (by norm_num : (0 : ℝ) ≤ 4)
                have hqT := hN15
                nlinarith
              have hsum_tau_le : ∑ n ∈ Finset.Icc 1 M2, ((n.divisors.card : ℝ) ^ 2) ≤ 4 * ((q : ℝ) * T) * (256 * L ^ 4) := by
                calc _ ≤ (M2 : ℝ) * LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment 2 M2 := hsum_tau
                  _ ≤ (4 * ((q : ℝ) * T)) * (256 * L ^ 4) := by
                      apply mul_le_mul hM2le_qT hHle (LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment_nonneg 2 M2) (by positivity)
              have hqT0 : 0 ≤ (q : ℝ) * T := by positivity
              nlinarith
    calc (2 * Real.pi ^ 3) * ∑ n ∈ Finset.Icc 1 M2, ((q : ℝ) * T + (n : ℝ)) * ‖a n‖ ^ 2
        ≤ (2 * Real.pi ^ 3) * ((q : ℝ) * T * (256 * L ^ 4) + (4 * (q : ℝ) * T) * (256 * L ^ 4)) := by
            apply mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = 2560 * Real.pi ^ 3 * (q : ℝ) * T * L ^ 4 := by ring
      _ ≤ 3000 * Real.pi ^ 3 * (q : ℝ) * T * L ^ 8 := by
            have hL4 : L ^ 4 ≤ L ^ 8 := pow_le_pow_right₀ hL1 (by norm_num)
            have hqT0 : 0 ≤ (q : ℝ) * T := by positivity
            have hbase : 0 ≤ (q : ℝ) * T * L ^ 4 := by positivity
            have hcoefpi : (2560 : ℝ) * Real.pi ^ 3 ≤ 3000 * Real.pi ^ 3 := by
              have : (0 : ℝ) < Real.pi ^ 3 := by positivity
              nlinarith
            calc 2560 * Real.pi ^ 3 * (q : ℝ) * T * L ^ 4
                = ((2560 : ℝ) * Real.pi ^ 3) * ((q : ℝ) * T * L ^ 4) := by ring
              _ ≤ (3000 * Real.pi ^ 3) * ((q : ℝ) * T * L ^ 8) := by
                  apply mul_le_mul hcoefpi _ hbase (by positivity)
                  exact mul_le_mul_of_nonneg_left hL4 hqT0
              _ = 3000 * Real.pi ^ 3 * (q : ℝ) * T * L ^ 8 := by ring
  calc ∫ t in (-T)..T, ∑ χ ∈ fullχ, ‖fj jj x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4
      ≤ ∫ t in (-T)..T, ∑ χ : DirichletCharacter ℂ q, ‖LeanLab.BHP1997.Gallagher605.characterPolynomial χ a M2 t‖ ^ 2 := hint_le
    _ = ∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T, ‖LeanLab.BHP1997.Gallagher605.characterPolynomial χ a M2 t‖ ^ 2 := hswap_int
    _ ≤ (2 * Real.pi ^ 3) * ∑ n ∈ Finset.Icc 1 M2, ((q : ℝ) * T + (n : ℝ)) * ‖a n‖ ^ 2 := hyb
    _ ≤ 3000 * Real.pi ^ 3 * (q : ℝ) * T * L ^ 8 := hrhs_bound
    _ = 3000 * Real.pi ^ 3 * (q : ℝ) * T * Real.log N ^ 8 := by rw [hLdef]
private theorem logpow_le_rpow_pS9_m4w8q (E δ : ℝ) (hδ : 0 < δ) :
    ∃ N₀ : ℝ, 3 ≤ N₀ ∧ ∀ x : ℝ, N₀ ≤ x → Real.log x ^ E ≤ x ^ δ := by
  have h := (isLittleO_log_rpow_rpow_atTop E hδ).bound one_pos
  obtain ⟨a, ha⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop (3 : ℝ)))
  refine ⟨a, ?_, fun x hx => ?_⟩
  · by_contra hlt
    push_neg at hlt
    have := (ha a le_rfl).2
    linarith
  · obtain ⟨h1, h3⟩ := ha x hx
    have hl : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hl _), Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at h1
    exact h1
private theorem fj_small_x_norm_le_pS9_m4w8q {q : ℕ} [NeZero q] (jj : ℕ) {x : ℝ}
    (hx05 : 1 / 2 ≤ x) (hx3 : x < 3) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖fj jj x χ (LeanLab.BHP1997.Thm4.half t)‖ ≤ 10 := by
  unfold fj
  have hayd : dyad x ⊆ Finset.Icc 1 5 := by
    intro n hn
    simp only [dyad, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    have hfloor : ⌊2 * x⌋₊ ≤ 5 := by
      by_contra h
      have h6 : 6 ≤ ⌊2 * x⌋₊ := by omega
      have h6R : (6 : ℝ) ≤ 2 * x := by
        exact_mod_cast (Nat.le_floor_iff (by linarith : (0 : ℝ) ≤ 2 * x)).mp h6
      linarith
    exact ⟨by omega, by omega⟩
  have hlog5_le2 : Real.log (5 : ℝ) ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 5)]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    rw [h2]
    have h := Real.exp_one_gt_d9
    nlinarith
  have hterm (n : ℕ) (hn : n ∈ dyad x) :
      ‖aj jj n * χ n * (n : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half t))‖ ≤ 2 := by
    have hnI : n ∈ Finset.Icc 1 5 := hayd hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
    have hn5 : n ≤ 5 := (Finset.mem_Icc.mp hnI).2
    have hnpos : 0 < n := by omega
    have hnRpos : (0 : ℝ) < n := by exact_mod_cast hnpos
    rw [norm_mul, norm_mul]
    have hχ := DirichletCharacter.norm_le_one χ (n : ZMod q)
    have haj : ‖aj jj n‖ ≤ 2 := by
      unfold aj
      split_ifs with h1 h2
      · rw [Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hn1))]
        have hle5 : Real.log (n : ℝ) ≤ Real.log (5 : ℝ) := Real.log_le_log hnRpos (by exact_mod_cast hn5)
        linarith
      · simp
      · rw [Complex.norm_intCast]
        have h := ArithmeticFunction.abs_moebius_le_one (n := n)
        have h' : (|(ArithmeticFunction.moebius n : ℤ)| : ℝ) ≤ 1 := by exact_mod_cast h
        linarith [h']
    have hcp : ‖(n : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half t))‖ ≤ 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hnpos]
      have hre : (-(LeanLab.BHP1997.Thm4.half t)).re = -(1 / 2 : ℝ) := by
        simp [LeanLab.BHP1997.Thm4.half]
      rw [hre]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by norm_num)
    calc ‖aj jj n‖ * ‖χ n‖ * ‖(n : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half t))‖
        ≤ 2 * 1 * 1 := by
          apply mul_le_mul (mul_le_mul haj hχ (norm_nonneg _) (by norm_num)) hcp (norm_nonneg _) (by norm_num)
      _ = 2 := by norm_num
  calc ‖∑ n ∈ dyad x, aj jj n * χ n * (n : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half t))‖
      ≤ ∑ n ∈ dyad x, ‖aj jj n * χ n * (n : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half t))‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ dyad x, (2 : ℝ) := Finset.sum_le_sum hterm
    _ ≤ ∑ n ∈ Finset.Icc 1 5, (2 : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hayd
        intro n hn hnn; norm_num
    _ = 10 := by norm_num
set_option maxHeartbeats 4000000 in

theorem f_fourth_moment_312_leaf_S9_m4w8q : ∀ ε : ℝ, 0 < ε → ∀ c5 : ℝ, 0 < c5 → ∃ c8 : ℝ, 0 ≤ c8 ∧
    ∃ c1m : ℝ, ∀ c1 ≥ c1m, ∃ c2m : ℝ, ∀ c2 ≥ c2m, ∃ c3 : ℝ, 0 < c3 ∧ ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (T2 : ℝ) (j : Fin 20),
      N₀ ≤ N → Hyp2 c1 c2 c3 N A lam q → Cond35 N Nv → T0cut N A lam ≤ |T2| →
      |T2| ≤ 2 * Tcut q N A lam ε → (∀ k, Nv k ≤ (N : ℝ) / A * Real.log N ^ c5) →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in Set.uIoc T2 (2 * T2), ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 4
        ≤ K * Real.log N ^ c8 * q * |T2| := by
  intro ε hε c5 hc5
  obtain ⟨B9, C9, hB9, hC9, hL9⟩ := by
    have h9 : LeanLab.BHP1997.MeanValue132.Lemma9 := LeanLab.BHP1997.DecompC165a.lemma9
    unfold LeanLab.BHP1997.MeanValue132.Lemma9 at h9
    exact h9
  set c8 : ℝ := max (B9 + 8 + 2 * c5) 8 with hc8def
  have hc8_nonneg : 0 ≤ c8 := by
    rw [hc8def]
    exact le_trans (by norm_num) (le_max_right _ _)
  have hc8_log : B9 + 8 + 2 * c5 ≤ c8 := le_max_left _ _
  have hc8_ge8 : 8 ≤ c8 := le_max_right _ _
  refine ⟨c8, hc8_nonneg, 1, fun c1 hc1 => ?_⟩
  refine ⟨0, fun c2 hc2 => ?_⟩
  refine ⟨1, by norm_num, ?_⟩
  obtain ⟨NL5, hNL5_ge3, hlog5_le⟩ := logpow_le_rpow_pS9_m4w8q c5 (1 / 10 : ℝ) (by norm_num)
  obtain ⟨NL1, hNL1_ge3, hlog1_le⟩ := logpow_le_rpow_pS9_m4w8q c1 (1 / 30 : ℝ) (by norm_num)
  set K : ℝ := max (512 * (10 * C9 + 384) * (10 + 2 * ε) ^ c8)
    (max (6000 * Real.pi ^ 3) 40000) with hKdef
  refine ⟨K, max (max NL5 NL1) 4, ?_⟩
  intro N A lam q _ Nv T2 j hN0 hH hC hT0 hT' hall
  have hN4 : (4 : ℝ) ≤ N := by
    have h4le : (4 : ℝ) ≤ max (max NL5 NL1) 4 := le_max_right _ _
    exact le_trans h4le hN0
  have hNL5_le : NL5 ≤ (N : ℝ) := by
    exact le_trans (le_trans (le_max_left NL5 NL1) (le_max_left (max NL5 NL1) 4)) hN0
  have hNL1_le : NL1 ≤ (N : ℝ) := by
    exact le_trans (le_trans (le_max_right NL5 NL1) (le_max_left (max NL5 NL1) 4)) hN0
  have hNpos : (0 : ℝ) < N := by linarith
  have hN3 : (3 : ℝ) ≤ N := by linarith
  set L : ℝ := Real.log N with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef]
    rw [Real.le_log_iff_exp_le hNpos]
    have := Real.exp_one_lt_d9
    linarith
  have hL0 : 0 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hlog5N : L ^ c5 ≤ (N : ℝ) ^ (1 / 10 : ℝ) := hlog5_le N hNL5_le
  have hlog1N : L ^ c1 ≤ (N : ℝ) ^ (1 / 30 : ℝ) := hlog1_le N hNL1_le
  have hH' := hH
  unfold Hyp2 at hH'
  simp only [Real.rpow_one] at hH'
  obtain ⟨hA_lo, hA_hi, hq1, hLq, hq_hi, hlam⟩ := hH'
  have hApos : 0 < A := by
    have hNpow : 0 < (N : ℝ) ^ (3 / 5 : ℝ) := Real.rpow_pos_of_pos hNpos _
    have : 0 < (N : ℝ) ^ (3 / 5 : ℝ) * L := mul_pos hNpow hLpos
    linarith
  have hNA_ge : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) / A := by
    rw [le_div_iff₀ hApos]
    calc (N : ℝ) ^ (1 / 3 : ℝ) * A
        ≤ (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) := mul_le_mul_of_nonneg_left hA_hi (by positivity)
      _ = (N : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
  have hA_ge_N35 : (N : ℝ) ^ (3 / 5 : ℝ) * L ≤ A := hA_lo
  have hNA_le : (N : ℝ) / A ≤ (N : ℝ) ^ (2 / 5 : ℝ) / L := by
    have hAposL : 0 < (N : ℝ) ^ (3 / 5 : ℝ) * L := mul_pos (Real.rpow_pos_of_pos hNpos _) hLpos
    calc (N : ℝ) / A ≤ (N : ℝ) / ((N : ℝ) ^ (3 / 5 : ℝ) * L) := by
          exact div_le_div_of_nonneg_left (by linarith) hAposL hA_ge_N35
      _ = (N : ℝ) ^ (2 / 5 : ℝ) / L := by
          have hN35pos : 0 < (N : ℝ) ^ (3 / 5 : ℝ) := Real.rpow_pos_of_pos hNpos _
          rw [div_eq_div_iff (mul_pos hN35pos hLpos).ne' hLpos.ne']
          have hpow : (N : ℝ) ^ (2 / 5 : ℝ) * (N : ℝ) ^ (3 / 5 : ℝ) = (N : ℝ) := by
            rw [← Real.rpow_add hNpos]; norm_num
          calc (N : ℝ) * L = ((N : ℝ) ^ (2 / 5 : ℝ) * (N : ℝ) ^ (3 / 5 : ℝ)) * L := by rw [hpow]
            _ = (N : ℝ) ^ (2 / 5 : ℝ) * ((N : ℝ) ^ (3 / 5 : ℝ) * L) := by ring
  have hNA_le_N : (N : ℝ) / A ≤ N := by
    calc (N : ℝ) / A ≤ (N : ℝ) ^ (2 / 5 : ℝ) / L := hNA_le
      _ ≤ (N : ℝ) ^ (2 / 5 : ℝ) := by
          rw [div_le_iff₀ hLpos]
          have hpow : 0 ≤ (N : ℝ) ^ (2 / 5 : ℝ) := by positivity
          nlinarith
      _ ≤ N := by
          have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ N)
            (by norm_num : (2 / 5 : ℝ) ≤ 1)
          simpa using h
  have hq_le_N13 : (q : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
    have hA2 : A ^ 2 ≤ (N : ℝ) ^ (4 / 3 : ℝ) := by
      calc A ^ 2 ≤ ((N : ℝ) ^ (2 / 3 : ℝ)) ^ 2 := pow_le_pow_left₀ hApos.le hA_hi 2
        _ = (N : ℝ) ^ (4 / 3 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
            norm_num
    have hdiv : A ^ 2 / (N : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
      rw [div_le_iff₀ hNpos]
      calc A ^ 2 ≤ (N : ℝ) ^ (4 / 3 : ℝ) := hA2
        _ = (N : ℝ) ^ (1 / 3 : ℝ) * N := by
            calc (N : ℝ) ^ (4 / 3 : ℝ) = (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 : ℝ) := by
                  rw [← Real.rpow_add hNpos]; norm_num
              _ = (N : ℝ) ^ (1 / 3 : ℝ) * N := by rw [Real.rpow_one]
    have hLneg : L ^ (-c1) ≤ 1 := by
      exact Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
    calc (q : ℝ) ≤ A ^ 2 / (N : ℝ) * L ^ (-c1) := hq_hi
      _ ≤ A ^ 2 / (N : ℝ) * 1 := by
          apply mul_le_mul_of_nonneg_left hLneg
          positivity
      _ = A ^ 2 / (N : ℝ) := by ring
      _ ≤ (N : ℝ) ^ (1 / 3 : ℝ) := hdiv
  have hNA_ge_1 : 1 ≤ (N : ℝ) / A := by
    have h := le_trans (Real.one_le_rpow (by linarith : (1 : ℝ) ≤ N) (by norm_num : (0 : ℝ) ≤ 1 / 3))
      hNA_ge
    simpa using h
  set T : ℝ := 2 * |T2| with hTdef
  have hT_ge : 8 * Real.pi * ((N : ℝ) / A) ≤ T := by
    have h1 : 2 * T0cut N A lam ≤ T := by
      rw [hTdef]
      have hT0' : 4 * Real.pi * (|lam| * (N : ℝ) + (N : ℝ) / A) ≤ |T2| := by
        simpa [T0cut] using hT0
      linarith
    have h2 : 8 * Real.pi * ((N : ℝ) / A) ≤ 2 * T0cut N A lam := by
      rw [T0cut]
      have hNApos : 0 ≤ (N : ℝ) / A := by positivity
      nlinarith [abs_nonneg lam, mul_nonneg (abs_nonneg lam) hNpos.le, Real.pi_pos]
    linarith
  have hT2 : 2 ≤ T := by
    have hpi : (3 : ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
    have hNA1 : 1 ≤ (N : ℝ) / A := hNA_ge_1
    have : 8 * Real.pi * 1 ≤ 8 * Real.pi * ((N : ℝ) / A) := by
      gcongr
    linarith
  have hqT : (q : ℝ) ≤ T := by
    have h1 : (q : ℝ) ≤ (N : ℝ) / A := le_trans hq_le_N13 hNA_ge
    have h2 : (N : ℝ) / A ≤ T := by
      have hpi : (1 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_three]
      have hX : 0 ≤ (N : ℝ) / A := by positivity
      have h := mul_le_mul_of_nonneg_right hpi hX
      simpa using le_trans h hT_ge
    exact le_trans h1 h2
  have hx05 : 1 / 2 ≤ Nv j := hC.1 j
  have hx_le_N : Nv j ≤ N := by
    calc Nv j ≤ ((N : ℝ) / A) * L ^ c5 := hall j
      _ ≤ (N : ℝ) ^ (2 / 5 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) := by
          apply mul_le_mul
          · calc (N : ℝ) / A ≤ (N : ℝ) ^ (2 / 5 : ℝ) / L := hNA_le
              _ ≤ (N : ℝ) ^ (2 / 5 : ℝ) := by
                  rw [div_le_iff₀ hLpos]
                  have hpow : 0 ≤ (N : ℝ) ^ (2 / 5 : ℝ) := by positivity
                  nlinarith
          · exact hlog5N
          · positivity
          · positivity
      _ = (N : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hNpos]; norm_num
      _ ≤ N := by
          have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ N)
            (by norm_num : (1 / 2 : ℝ) ≤ 1)
          simpa using h
  set X : ℝ := (N : ℝ) ^ (10 + 2 * ε) with hXdef
  have hX2 : 2 ≤ X := by
    rw [hXdef]
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ N) (by linarith : (1 : ℝ) ≤ 10 + 2 * ε)
    calc (2 : ℝ) ≤ N := by linarith
      _ = (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ (N : ℝ) ^ (10 + 2 * ε) := h
  have hlogXdef : Real.log X = (10 + 2 * ε) * L := by
    rw [hXdef, Real.log_rpow hNpos, hLdef]
  have hlogX : 1 ≤ Real.log X := by
    rw [hlogXdef]
    nlinarith
  have h4xX : 4 * Nv j ≤ X := by
    have h1 : 4 * Nv j ≤ 4 * N := by linarith
    rw [hXdef]
    have h4N : 4 * N ≤ (N : ℝ) ^ (10 + 2 * ε) := by
      have h4N2 : (4 : ℝ) * N ≤ (N : ℝ) ^ 2 := by
        have hN : (4 : ℝ) ≤ (N : ℝ) := by linarith
        calc (4 : ℝ) * N ≤ (N : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_right hN hNpos.le
          _ = (N : ℝ) ^ 2 := by ring
      have hN2pow : N ^ 2 ≤ (N : ℝ) ^ (10 + 2 * ε) := by
        rw [← Real.rpow_natCast N 2]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ N) (by linarith : (2 : ℝ) ≤ 10 + 2 * ε)
      linarith
    linarith
  have hTX : 2 * T ≤ X := by
    have hqsqrt : (q : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ) := by
      calc (q : ℝ) ^ (1 / 2 : ℝ) ≤ ((N : ℝ) ^ (1 / 3 : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hq_le_N13 (by norm_num)
        _ = (N : ℝ) ^ (1 / 6 : ℝ) := by
            rw [← Real.rpow_mul hNpos.le]; norm_num
    have hRge : (1 : ℝ) ≤ A ^ 2 / (N : ℝ) * L ^ (-c1) := by
      have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      exact le_trans hq1' hq_hi
    have hqRge : (1 : ℝ) ≤ (q : ℝ) * (A ^ 2 / (N : ℝ) * L ^ (-c1)) := by
      have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      nlinarith
    have hdenpos : 0 < (q : ℝ) * (A ^ 2 / (N : ℝ) * L ^ (-c1)) := lt_of_lt_of_le zero_lt_one hqRge
    have hlamN : |lam| * (N : ℝ) ≤ (N : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hlam hNpos.le
      have hsimp : (1 / ((q : ℝ) * (A ^ 2 / (N : ℝ) * L ^ (-c1)))) * (N : ℝ) ≤ N := by
        have hinv : 1 / ((q : ℝ) * (A ^ 2 / (N : ℝ) * L ^ (-c1))) ≤ 1 := by
          rw [div_le_one hdenpos]; exact hqRge
        exact mul_le_of_le_one_left hNpos.le hinv
      exact le_trans hmul hsimp
    have hsumNA : (N : ℝ) / A + |lam| * (N : ℝ) ≤ 2 * (N : ℝ) := by
      have h1 : (N : ℝ) / A ≤ (N : ℝ) := hNA_le_N
      linarith
    have hTcut_bound : Tcut q N A lam ε ≤ 2 * (N : ℝ) ^ (7 / 6 + 2 * ε) := by
      unfold Tcut
      have hNpowle : (N : ℝ) ^ (2 * ε) = (N : ℝ) ^ (2 * ε) := rfl
      have h1 : (q : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) / A + |lam| * (N : ℝ)) ≤ (N : ℝ) ^ (1 / 6 : ℝ) * (2 * N) := by
        apply mul_le_mul hqsqrt hsumNA (by positivity) (by positivity)
      have h2 : (N : ℝ) ^ (1 / 6 : ℝ) * (2 * N) ≤ 2 * (N : ℝ) ^ (7 / 6 : ℝ) := by
        have hpow : (N : ℝ) ^ (1 / 6 : ℝ) * N = (N : ℝ) ^ (7 / 6 : ℝ) := by
          calc (N : ℝ) ^ (1 / 6 : ℝ) * N = (N : ℝ) ^ (1 / 6 : ℝ) * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = (N : ℝ) ^ (1 / 6 + 1 : ℝ) := by rw [← Real.rpow_add hNpos]
            _ = (N : ℝ) ^ (7 / 6 : ℝ) := by norm_num
        have hEq : (N : ℝ) ^ (1 / 6 : ℝ) * (2 * N) = 2 * (N : ℝ) ^ (7 / 6 : ℝ) :=
          (mul_left_comm _ _ _).trans (congrArg (fun z : ℝ => 2 * z) hpow)
        exact le_of_eq hEq
      have h3 : (q : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) / A + |lam| * (N : ℝ)) * (N : ℝ) ^ (2 * ε) ≤ 2 * (N : ℝ) ^ (7 / 6 : ℝ) * (N : ℝ) ^ (2 * ε) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_trans h1 h2
      have h4 : 2 * (N : ℝ) ^ (7 / 6 : ℝ) * (N : ℝ) ^ (2 * ε) = 2 * (N : ℝ) ^ (7 / 6 + 2 * ε) :=
        (mul_assoc 2 ((N : ℝ) ^ (7 / 6 : ℝ)) ((N : ℝ) ^ (2 * ε))).trans
          (congrArg (fun z : ℝ => 2 * z) (Real.rpow_add hNpos (7 / 6) (2 * ε)).symm)
      linarith
    have hT_bound : T ≤ 4 * Tcut q N A lam ε := by
      rw [hTdef]
      have h := hT'
      have : 2 * |T2| ≤ 4 * Tcut q N A lam ε := by linarith
      exact this
    have hTX1 : T ≤ 4 * (2 * (N : ℝ) ^ (7 / 6 + 2 * ε)) := le_trans hT_bound (mul_le_mul_of_nonneg_left hTcut_bound (by norm_num))
    have hXeq : X = (N : ℝ) ^ (10 + 2 * ε) := hXdef
    rw [hXeq]
    have hpow : (N : ℝ) ^ (7 / 6 + 2 * ε) ≤ (N : ℝ) ^ (10 + 2 * ε) := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ N) (by linarith)
    have h8 : 16 * (N : ℝ) ^ (7 / 6 + 2 * ε) ≤ (N : ℝ) ^ (10 + 2 * ε) := by
      have hNpowpos : 0 < (N : ℝ) ^ (7 / 6 + 2 * ε) := Real.rpow_pos_of_pos hNpos _
      have h1' : (16 : ℝ) ≤ (N : ℝ) ^ (53 / 6 : ℝ) := by
        have hbase : (1 : ℝ) ≤ N := by linarith
        have hpow2 : (N : ℝ) ^ (2 : ℝ) ≤ (N : ℝ) ^ (53 / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase (by norm_num)
        have hN2ge : (16 : ℝ) ≤ (N : ℝ) ^ 2 := by
          have hm := mul_le_mul hN4 hN4 (by norm_num : (0 : ℝ) ≤ 4) (by linarith : (0 : ℝ) ≤ N)
          norm_num at hm
          simpa [pow_two] using hm
        have hN2eq : (N : ℝ) ^ (2 : ℝ) = (N : ℝ) ^ 2 := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        calc (16 : ℝ) ≤ (N : ℝ) ^ 2 := hN2ge
          _ = (N : ℝ) ^ (2 : ℝ) := hN2eq.symm
          _ ≤ (N : ℝ) ^ (53 / 6 : ℝ) := hpow2
      have hsplit : (N : ℝ) ^ (10 + 2 * ε) = (N : ℝ) ^ (7 / 6 + 2 * ε) * (N : ℝ) ^ (53 / 6 : ℝ) := by
        rw [← Real.rpow_add hNpos]
        congr 1
        ring
      rw [hsplit]
      have hle := mul_le_mul_of_nonneg_right h1' hNpowpos.le
      simpa [mul_comm] using hle
    have hTX1' : T ≤ 8 * (N : ℝ) ^ (7 / 6 + 2 * ε) := by linarith [hTX1]
    linarith
  have hqX : (q : ℝ) ≤ X := by
    have h1 : (q : ℝ) ≤ N := by
      exact le_trans hq_le_N13 (le_trans (by
        have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ N)
          (by norm_num : (1 / 3 : ℝ) ≤ 1)
        simpa using h) le_rfl)
    have h2 : (N : ℝ) ≤ X := by
      rw [hXdef]
      have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ N)
        (by linarith : (1 : ℝ) ≤ 10 + 2 * ε)
      simpa using h
    linarith
  have hxT : 2 * Nv j ≤ T * Real.log X ^ c5 := by
    have hx_hall : Nv j ≤ ((N : ℝ) / A) * L ^ c5 := hall j
    have hTNA : 2 * ((N : ℝ) / A) ≤ T := by
      have hpi : (1 : ℝ) ≤ 4 * Real.pi := by
        have := Real.pi_gt_three; nlinarith
      have := hT_ge
      nlinarith [show (0 : ℝ) ≤ (N : ℝ) / A by positivity]
    have hlogXL : L ≤ Real.log X := by rw [hlogXdef]; nlinarith
    have hpow_le : L ^ c5 ≤ Real.log X ^ c5 := by
      exact Real.rpow_le_rpow hL0 hlogXL hc5.le
    calc 2 * Nv j ≤ 2 * (((N : ℝ) / A) * L ^ c5) := by linarith
      _ = (2 * ((N : ℝ) / A)) * L ^ c5 := by ring
      _ ≤ T * Real.log X ^ c5 := by
          apply mul_le_mul hTNA hpow_le (by positivity) (by linarith)
  set F : ℝ → ℝ := fun t => ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖fj (j.val + 1) (Nv j) χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4 with hFdef
  have hFcont : Continuous F := by
    apply continuous_finsetSum
    intro χ hχ
    exact ((fj_continuous_pS9_m4w8q (j.val + 1) (Nv j) q χ).norm).pow 4
  have hF0 : ∀ t, 0 ≤ F t := by
    intro t
    apply Finset.sum_nonneg
    intro χ hχ
    positivity
  have hcmp := integral_uIoc_le_symm_pS9_m4w8q T2 F hFcont hF0
  have hgoal_eq : (∫ t in Set.uIoc T2 (2 * T2), ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 4) = ∫ t in Set.uIoc T2 (2 * T2), F t := by
    simp only [F, LeanLab.BHP1997.Thm4.half]
  have hK_nonneg : 0 ≤ K := by
    rw [hKdef]
    have h1 : 0 ≤ 512 * (10 * C9 + 384) * (10 + 2 * ε) ^ c8 := by positivity
    exact le_trans h1 (le_max_left _ _)
  have hK_ge_big : 512 * (10 * C9 + 384) * (10 + 2 * ε) ^ c8 ≤ K := by
    rw [hKdef]; exact le_max_left _ _
  have hK_ge_mob : 6000 * Real.pi ^ 3 ≤ K := by
    rw [hKdef]
    exact le_trans (le_max_left (6000 * Real.pi ^ 3) 40000) (le_max_right _ _)
  have hK_ge_small : 40000 ≤ K := by
    rw [hKdef]
    exact le_trans (le_max_right (6000 * Real.pi ^ 3) 40000) (le_max_right _ _)
  have hLc8_ge1 : 1 ≤ L ^ c8 := by
    calc (1 : ℝ) = (1 : ℝ) ^ c8 := by simp
      _ ≤ L ^ c8 := Real.rpow_le_rpow (by norm_num) hL1 hc8_nonneg
  have htarget : ∫ t in Set.uIoc T2 (2 * T2), F t ≤ K * L ^ c8 * (q : ℝ) * |T2| := by
    by_cases hj10 : j.val < 10
    · have hjj_le10 : j.val + 1 ≤ 10 := by omega
      by_cases hx3 : Nv j < 3
      · -- small x
        have hsmall_norm : ∀ (t : ℝ) (χ : DirichletCharacter ℂ q), ‖fj (j.val + 1) (Nv j) χ (LeanLab.BHP1997.Thm4.half t)‖ ≤ 10 := by
          intro t χ
          exact fj_small_x_norm_le_pS9_m4w8q (j.val + 1) hx05 hx3 χ t
        have hF_le : ∀ t, F t ≤ (q : ℝ) * 10000 := by
          intro t
          dsimp [F]
          calc ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖fj (j.val + 1) (Nv j) χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4
              ≤ ∑ _χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), (10000 : ℝ) := by
                apply Finset.sum_le_sum
                intro χ hχ
                have hn := hsmall_norm t χ
                calc ‖fj (j.val + 1) (Nv j) χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4
                    ≤ 10 ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hn 4
                  _ = 10000 := by norm_num
            _ = (((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1)).card : ℝ) * 10000 := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (q : ℝ) * 10000 := by
                apply mul_le_mul_of_nonneg_right _ (by norm_num)
                exact_mod_cast card_filter_char_le_pS9_m4w8q q
        have hcmp_const : ∫ t in (-T)..T, F t ≤ ∫ t in (-T)..T, ((q : ℝ) * 10000) := by
          apply intervalIntegral.integral_mono_on (by linarith)
          · exact hFcont.intervalIntegrable _ _
          · exact intervalIntegrable_const
          · intro t ht; exact hF_le t
        have hconst_val : ∫ t in (-T)..T, ((q : ℝ) * 10000) = (q : ℝ) * 10000 * (2 * T) := by
          rw [intervalIntegral.integral_const]
          ring
        have hbound : ∫ t in (-T)..T, F t ≤ 40000 * (q : ℝ) * |T2| := by
          calc ∫ t in (-T)..T, F t ≤ ∫ t in (-T)..T, ((q : ℝ) * 10000) := hcmp_const
            _ = (q : ℝ) * 10000 * (2 * T) := hconst_val
            _ = (q : ℝ) * 10000 * (2 * (2 * |T2|)) := by rw [hTdef]
            _ = 40000 * (q : ℝ) * |T2| := by ring
        calc ∫ t in Set.uIoc T2 (2 * T2), F t
            ≤ ∫ t in (-(2 * |T2|))..(2 * |T2|), F t := hcmp
          _ = ∫ t in (-T)..T, F t := by rw [hTdef]
          _ ≤ 40000 * (q : ℝ) * |T2| := hbound
          _ ≤ K * L ^ c8 * (q : ℝ) * |T2| := by
              have hqT2 : 0 ≤ (q : ℝ) * |T2| := by positivity
              have h1 : (40000 : ℝ) ≤ K * L ^ c8 := by
                have := mul_le_mul_of_nonneg_right hK_ge_small (by linarith [hLc8_ge1] : 0 ≤ L ^ c8)
                nlinarith
              nlinarith
      · have hx_ge3 : 3 ≤ Nv j := not_lt.mp hx3
        by_cases hjj1 : j.val + 1 = 1
        · -- log weight
          have hlogB := fj_one_integral_bound_pS9_m4w8q hB9 hC9 hL9 q (Nv j) T X c5
            (by exact_mod_cast hq1) hx_ge3 hT2 hX2 h4xX hTX hqX hqT (le_of_lt hc5) hxT hlogX
          have hstep : ∫ t in (-T)..T, F t ≤ 256 * (10 * C9 + 384) * (q : ℝ) * T * Real.log X ^ (B9 + 8 + 2 * c5) := by
            simpa [F, hjj1] using hlogB
          have hlogXpow : Real.log X ^ (B9 + 8 + 2 * c5) ≤ (10 + 2 * ε) ^ c8 * L ^ c8 := by
            rw [hlogXdef]
            have hbase : 1 ≤ 10 + 2 * ε := by linarith
            have hbase0 : 0 ≤ 10 + 2 * ε := by linarith
            rw [Real.mul_rpow hbase0 hL0]
            apply mul_le_mul
            · exact Real.rpow_le_rpow_of_exponent_le hbase (by linarith [hc8_log])
            · exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [hc8_log])
            · positivity
            · positivity
          have hKbig : 512 * (10 * C9 + 384) * (10 + 2 * ε) ^ c8 ≤ K := hK_ge_big
          have hC9pos : 0 < 10 * C9 + 384 := by linarith
          calc ∫ t in Set.uIoc T2 (2 * T2), F t
              ≤ ∫ t in (-(2 * |T2|))..(2 * |T2|), F t := hcmp
            _ = ∫ t in (-T)..T, F t := by rw [hTdef]
            _ ≤ 256 * (10 * C9 + 384) * (q : ℝ) * T * Real.log X ^ (B9 + 8 + 2 * c5) := hstep
            _ = 256 * (10 * C9 + 384) * (q : ℝ) * (2 * |T2|) * Real.log X ^ (B9 + 8 + 2 * c5) := by rw [hTdef]
            _ ≤ 256 * (10 * C9 + 384) * (q : ℝ) * (2 * |T2|) * ((10 + 2 * ε) ^ c8 * L ^ c8) := by
                apply mul_le_mul_of_nonneg_left hlogXpow
                positivity
            _ = (256 * (10 * C9 + 384) * (q : ℝ) * |T2| * 2) * ((10 + 2 * ε) ^ c8 * L ^ c8) := by ring
            _ ≤ K * L ^ c8 * (q : ℝ) * |T2| := by
                have hden : 0 ≤ (q : ℝ) * |T2| := by positivity
                have hKL : 512 * (10 * C9 + 384) * (10 + 2 * ε) ^ c8 ≤ K := hKbig
                have hpowpos : 0 ≤ (10 + 2 * ε) ^ c8 := by positivity
                have hLnon : 0 ≤ L ^ c8 := by positivity
                have hmul : 512 * (10 * C9 + 384) * (10 + 2 * ε) ^ c8 * L ^ c8 ≤ K * L ^ c8 := mul_le_mul_of_nonneg_right hKL hLnon
                nlinarith [mul_nonneg hLnon hden]
        · -- constant weight
          have hjj_ge2 : 2 ≤ j.val + 1 := by omega
          have hconB := fj_const_integral_bound_pS9_m4w8q hB9 hC9 hL9 q (Nv j) T X c5 (j.val + 1)
            hjj_ge2 hjj_le10 (by exact_mod_cast hq1) hx_ge3 hT2 hX2 h4xX hTX hqX hqT
            (le_of_lt hc5) hxT hlogX
          have hstep : ∫ t in (-T)..T, F t ≤ 16 * (10 * C9 + 384) * (q : ℝ) * T * Real.log X ^ (B9 + 4 + 2 * c5) := by
            simpa [F] using hconB
          have hlogXpow : Real.log X ^ (B9 + 4 + 2 * c5) ≤ (10 + 2 * ε) ^ c8 * L ^ c8 := by
            rw [hlogXdef]
            have hbase : 1 ≤ 10 + 2 * ε := by linarith
            have hbase0 : 0 ≤ 10 + 2 * ε := by linarith
            rw [Real.mul_rpow hbase0 hL0]
            apply mul_le_mul
            · exact Real.rpow_le_rpow_of_exponent_le hbase (by linarith [hc8_log])
            · exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [hc8_log])
            · positivity
            · positivity
          have hKbig : 512 * (10 * C9 + 384) * (10 + 2 * ε) ^ c8 ≤ K := hK_ge_big
          calc ∫ t in Set.uIoc T2 (2 * T2), F t
              ≤ ∫ t in (-(2 * |T2|))..(2 * |T2|), F t := hcmp
            _ = ∫ t in (-T)..T, F t := by rw [hTdef]
            _ ≤ 16 * (10 * C9 + 384) * (q : ℝ) * T * Real.log X ^ (B9 + 4 + 2 * c5) := hstep
            _ = 16 * (10 * C9 + 384) * (q : ℝ) * (2 * |T2|) * Real.log X ^ (B9 + 4 + 2 * c5) := by rw [hTdef]
            _ ≤ 16 * (10 * C9 + 384) * (q : ℝ) * (2 * |T2|) * ((10 + 2 * ε) ^ c8 * L ^ c8) := by
                apply mul_le_mul_of_nonneg_left hlogXpow
                positivity
            _ ≤ K * L ^ c8 * (q : ℝ) * |T2| := by
                have hden : 0 ≤ (q : ℝ) * |T2| := by positivity
                have hpowpos : 0 ≤ (10 + 2 * ε) ^ c8 := by positivity
                have hLnon : 0 ≤ L ^ c8 := by positivity
                have hmul : 512 * (10 * C9 + 384) * (10 + 2 * ε) ^ c8 * L ^ c8 ≤ K * L ^ c8 := mul_le_mul_of_nonneg_right hKbig hLnon
                nlinarith [mul_nonneg hLnon hden]
    · -- Mobius
      have hj10' : 10 ≤ j.val := not_lt.mp hj10
      have hjj11 : 11 ≤ j.val + 1 := by omega
      have hx10 : Nv j ≤ (N : ℝ) ^ (1 / 10 : ℝ) := hC.2.2.2 j hj10'
      have hN15 : (N : ℝ) ^ (1 / 5 : ℝ) ≤ (q : ℝ) * T := by
        have hpowle : (N : ℝ) ^ (1 / 5 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ N) (by norm_num)
        have hTge : (N : ℝ) ^ (1 / 3 : ℝ) ≤ T := by
          have h1 : (1 : ℝ) ≤ 8 * Real.pi := by
            have := Real.pi_gt_three; nlinarith
          have := hT_ge
          nlinarith [show (0 : ℝ) ≤ (N : ℝ) / A by positivity, show (0 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) by positivity]
        have hqge1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
        nlinarith [show (0 : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) by positivity]
      have hmob := fj_mobius_integral_bound_pS9_m4w8q q (j.val + 1) hjj11 (Nv j) T N
        (by exact_mod_cast hq1) hx05 hx10 hN3 hT2 hN15
      have hstep : ∫ t in (-T)..T, F t ≤ 3000 * Real.pi ^ 3 * (q : ℝ) * T * L ^ 8 := by
        simpa [F, hLdef] using hmob
      calc ∫ t in Set.uIoc T2 (2 * T2), F t
          ≤ ∫ t in (-(2 * |T2|))..(2 * |T2|), F t := hcmp
        _ = ∫ t in (-T)..T, F t := by rw [hTdef]
        _ ≤ 3000 * Real.pi ^ 3 * (q : ℝ) * T * L ^ 8 := hstep
        _ = 3000 * Real.pi ^ 3 * (q : ℝ) * (2 * |T2|) * L ^ 8 := by rw [hTdef]
        _ ≤ K * L ^ c8 * (q : ℝ) * |T2| := by
            have hden : 0 ≤ (q : ℝ) * |T2| := by positivity
            have hL8 : L ^ 8 ≤ L ^ c8 := by
              rw [← Real.rpow_natCast L 8]
              exact Real.rpow_le_rpow_of_exponent_le hL1 hc8_ge8
            have hmul : 6000 * Real.pi ^ 3 ≤ K := hK_ge_mob
            have hLnon : 0 ≤ L ^ 8 := by positivity
            have hLc8non : 0 ≤ L ^ c8 := by positivity
            have hmul2 : 6000 * Real.pi ^ 3 * L ^ 8 ≤ K * L ^ c8 := by
              apply mul_le_mul hmul hL8 hLnon hK_nonneg
            have := mul_le_mul_of_nonneg_right hmul2 hden
            calc 3000 * Real.pi ^ 3 * (q : ℝ) * (2 * |T2|) * L ^ 8
                = (6000 * Real.pi ^ 3 * L ^ 8) * ((q : ℝ) * |T2|) := by ring
              _ ≤ (K * L ^ c8) * ((q : ℝ) * |T2|) := this
              _ = K * L ^ c8 * (q : ℝ) * |T2| := by ring
  have hsum_int : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in Set.uIoc T2 (2 * T2), ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 4)
      = ∫ t in Set.uIoc T2 (2 * T2), ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 4 := by
    rw [MeasureTheory.integral_finsetSum]
    intro χ hχ
    rw [Set.uIoc]
    have hc : Continuous (fun t : ℝ => ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 4) := by
      change Continuous (fun t : ℝ => ‖fj (j.val + 1) (Nv j) χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4)
      exact ((fj_continuous_pS9_m4w8q (j.val + 1) (Nv j) q χ).norm).pow 4
    exact hc.integrableOn_Ioc
  calc ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ∫ t in Set.uIoc T2 (2 * T2), ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 4
      = ∫ t in Set.uIoc T2 (2 * T2), ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 4 := hsum_int
    _ = ∫ t in Set.uIoc T2 (2 * T2), F t := hgoal_eq
    _ ≤ K * L ^ c8 * (q : ℝ) * |T2| := htarget
    _ = K * Real.log N ^ c8 * (q : ℝ) * |T2| := by rw [hLdef]


/-- PROVED: `L^E ≤ x^{1/9}` for all large `x`, from `log x ^ E = o(x^{1/9})`. -/
theorem logpow_le_ninth_S9_m4w8q (E : ℝ) : ∃ N₀ : ℝ, ∀ x : ℝ, N₀ ≤ x →
    Real.log x ^ E ≤ x ^ (1 / 9 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop E (by norm_num : (0 : ℝ) < 1 / 9)).bound one_pos
  obtain ⟨a, ha⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop (3 : ℝ)))
  refine ⟨a, fun x hx => ?_⟩
  obtain ⟨h1, h3⟩ := ha x hx
  have hl : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at h1
  exact h1

/-- PROVED, page 267 read for (3.12): if `N_{j₁} N_{j₂} M ≤ N`,
`N_{j₁} N_{j₂} ≥ H^{4/3+δ}` with `H = N A⁻¹ ≥ 1`, and `L^E ≤ H^{1/3}`, then `M ≤ A L^{-E}`. -/
theorem prop2_312_M_S9_m4w8q {N A L E δ P M : ℝ} (hA : 0 < A) (hH : 1 ≤ N / A) (hδ : 0 ≤ δ)
    (hL : 0 < L) (hM : 0 ≤ M) (hPM : P * M ≤ N) (hP : (N / A) ^ ((4 / 3 : ℝ) + δ) ≤ P)
    (hLE : L ^ E ≤ (N / A) ^ (1 / 3 : ℝ)) : M ≤ A * L ^ (-E) := by
  set H := N / A with hHdef
  have hH0 : 0 < H := by linarith
  have hN : N = A * H := by rw [hHdef]; field_simp
  have h43 : H * H ^ (1 / 3 : ℝ) ≤ H ^ ((4 / 3 : ℝ) + δ) := by
    calc H * H ^ (1 / 3 : ℝ) = H ^ (4 / 3 : ℝ) := by
          rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add hH0, Real.rpow_one]
      _ ≤ H ^ ((4 / 3 : ℝ) + δ) := Real.rpow_le_rpow_of_exponent_le hH (by linarith)
  have h3 : 0 < H ^ (1 / 3 : ℝ) := by positivity
  have hMH : M * H ^ (1 / 3 : ℝ) ≤ A := by
    have : H * (M * H ^ (1 / 3 : ℝ)) ≤ H * A := by
      calc H * (M * H ^ (1 / 3 : ℝ)) = (H * H ^ (1 / 3 : ℝ)) * M := by ring
        _ ≤ P * M := mul_le_mul_of_nonneg_right (le_trans h43 hP) hM
        _ ≤ N := hPM
        _ = H * A := by rw [hN]; ring
    exact le_of_mul_le_mul_left this hH0
  have hLE0 : 0 < L ^ E := by positivity
  rw [Real.rpow_neg hL.le, ← div_eq_mul_inv, le_div_iff₀ hLE0]
  calc M * L ^ E ≤ M * H ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left hLE hM
    _ ≤ A := hMH

/-- PROVED from the LEAFs `holder_312_leaf_S9_m4w8q`, `f_fourth_moment_312_leaf_S9_m4w8q` and
`mv_FJ_312_leaf_S9_m4w8q`: Proposition 2 for (3.12), `(∀ δ : ℝ, 0 < δ → ∀ B : ℝ, 0 < B → ∀ c0 : ℝ, 0 < c0 → ∀ ε : ℝ, 0 < ε → ∀ c5 : ℝ, 0 < c5 →
    ∃ c1m : ℝ, ∀ c1 ≥ c1m, ∃ c2m : ℝ, ∀ c2 ≥ c2m, ∃ c3 : ℝ, 0 < c3 ∧ ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (T2 : ℝ), N₀ ≤ N →
      Hyp2 c1 c2 c3 N A lam q → Cond35 N Nv → T0cut N A lam ≤ |T2| →
      |T2| ≤ 2 * Tcut q N A lam ε →
      (∀ j, Nv j ≤ (N : ℝ) / A * Real.log N ^ c5) →
      (∃ i j, i ≠ j ∧ ((N : ℝ) / A) ^ ((4 / 3 : ℝ) + δ) ≤ Nv i * Nv j) →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in Set.uIoc T2 (2 * T2), ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖
        ≤ K * ((q : ℝ) / N) ^ (1 / 2 : ℝ) * A * |T2| * Real.log N ^ (-B - c0))`. Constants:
`E = 2 (B + c₀) + c₈ + c₇`, `c₁ ≥ max(c₁', E)`, the rest from the fourth moment LEAF,
`K = (2 max(K₄, 0) max(K₆, 0))^{1/2}`, `N₀` also so large that `L^E ≤ N^{1/9}`. -/
theorem prop2_312_of_leaves_S9_m4w8q : (∀ δ : ℝ, 0 < δ → ∀ B : ℝ, 0 < B → ∀ c0 : ℝ, 0 < c0 → ∀ ε : ℝ, 0 < ε → ∀ c5 : ℝ, 0 < c5 →
    ∃ c1m : ℝ, ∀ c1 ≥ c1m, ∃ c2m : ℝ, ∀ c2 ≥ c2m, ∃ c3 : ℝ, 0 < c3 ∧ ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (T2 : ℝ), N₀ ≤ N →
      Hyp2 c1 c2 c3 N A lam q → Cond35 N Nv → T0cut N A lam ≤ |T2| →
      |T2| ≤ 2 * Tcut q N A lam ε →
      (∀ j, Nv j ≤ (N : ℝ) / A * Real.log N ^ c5) →
      (∃ i j, i ≠ j ∧ ((N : ℝ) / A) ^ ((4 / 3 : ℝ) + δ) ≤ Nv i * Nv j) →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in Set.uIoc T2 (2 * T2), ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖
        ≤ K * ((q : ℝ) / N) ^ (1 / 2 : ℝ) * A * |T2| * Real.log N ^ (-B - c0)) := by
  intro δ hδ B _ c0 _ ε hε c5 hc5
  obtain ⟨c7, hc7, KB, N0B, hMV⟩ := mv_FJ_312_leaf_S9_m4w8q
  obtain ⟨c8, hc8, hF⟩ := f_fourth_moment_312_leaf_S9_m4w8q ε hε c5 hc5
  set E : ℝ := 2 * (B + c0) + c8 + c7 with hEdef
  obtain ⟨N0L, hN0L⟩ := logpow_le_ninth_S9_m4w8q E
  obtain ⟨c1m', hF1⟩ := hF
  refine ⟨max c1m' E, fun c1 hc1 => ?_⟩
  obtain ⟨c2m', hF2⟩ := hF1 c1 (le_trans (le_max_left _ _) hc1)
  refine ⟨c2m', fun c2 hc2 => ?_⟩
  obtain ⟨c3, hc3, KC, N0C, hFC⟩ := hF2 c2 hc2
  refine ⟨c3, hc3, Real.sqrt (2 * max KC 0 * max KB 0), max (max N0B N0C) (max N0L 3), ?_⟩
  intro N A lam q _ Nv T2 hN0 hH hC hT0 hT' hall hpair
  obtain ⟨i, j, hij, hp⟩ := hpair
  have hN3 : (3 : ℝ) ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN0
  have hNL : N0L ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN0
  have hNB : N0B ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN0
  have hNC : N0C ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN0
  set L := Real.log N with hLdef
  have hL : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hL0 : 0 < L := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hH' := hH
  obtain ⟨hA1, hA2, _, _, hq3, _⟩ := hH'
  have hA : 0 < A := lt_of_lt_of_le (by positivity) hA1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have hN13 : (N : ℝ) ^ (1 / 3 : ℝ) ≤ N / A := by
    rw [le_div_iff₀ hA]
    calc (N : ℝ) ^ (1 / 3 : ℝ) * A ≤ (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left hA2 (by positivity)
      _ = N := by rw [← Real.rpow_add hNpos]; norm_num
  have hHge : 1 ≤ (N : ℝ) / A :=
    le_trans (Real.one_le_rpow (by linarith) (by norm_num)) hN13
  have hTH : (N : ℝ) / A ≤ |T2| := le_trans (T0cut_ge_H_S9_m4w8q hA hNpos.le) hT0
  have hLE : L ^ E ≤ ((N : ℝ) / A) ^ (1 / 3 : ℝ) := by
    calc L ^ E ≤ (N : ℝ) ^ (1 / 9 : ℝ) := hN0L N hNL
      _ = ((N : ℝ) ^ (1 / 3 : ℝ)) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_mul hNpos.le]; norm_num
      _ ≤ ((N : ℝ) / A) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hN13 (by norm_num)
  have hfi := hFC N A lam q Nv T2 i hNC hH hC hT0 hT' hall
  have hfj := hFC N A lam q Nv T2 j hNC hH hC hT0 hT' hall
  have hmv := hMV N q Nv ({i, j} : Finset (Fin 20))ᶜ T2 hNB hC (le_trans hHge hTH)
  have hhol := holder_312_leaf_S9_m4w8q Nv q i j hij T2
  set M := ∏ k ∈ ({i, j} : Finset (Fin 20))ᶜ, Nv k with hMdef
  have hM0 : 0 ≤ M := Finset.prod_nonneg (fun k _ => le_trans (by norm_num) (hC.1 k))
  have hMN : Nv i * Nv j * M ≤ N := by
    have := Finset.prod_mul_prod_compl ({i, j} : Finset (Fin 20)) Nv
    rw [Finset.prod_pair hij] at this
    rw [this]; exact hC.2.2.1
  have hMA : M ≤ A * L ^ (-E) := prop2_312_M_S9_m4w8q hA hHge hδ.le hL0 hM0 hMN hp hLE
  have har := prop1_312_arith_S9_m4w8q (N := N) (q := (q : ℝ)) (L := L) (E := E) (T := |T2|) hL hA
    hNpos hq0 (le_trans (le_max_right _ _) hc1) le_rfl hq3 hTH hM0 hMA
  set KC' := max KC 0
  set KB' := max KB 0
  have hKC : 0 ≤ KC' := le_max_right _ _
  have hKB : 0 ≤ KB' := le_max_right _ _
  have hX : 0 ≤ (q : ℝ) * |T2| + M := by positivity
  have hL8 : 0 ≤ L ^ c8 := by positivity
  have hLc7 : 0 ≤ L ^ c7 := by positivity
  have hW : 0 ≤ |T2| * A / N := by positivity
  set Z := KC' * L ^ c8 * q * |T2| with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have b1 : KC * L ^ c8 * q * |T2| ≤ Z := by
    rw [hZ]; gcongr; exact le_max_left _ _
  have b2 : KB * ((q : ℝ) * |T2| + M) * L ^ c7 ≤ KB' * ((q : ℝ) * |T2| + M) * L ^ c7 := by
    gcongr; exact le_max_left _ _
  have hnn : ∀ k : Fin 20, 0 ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
      (· ≠ 1), ∫ t in Set.uIoc T2 (2 * T2),
        ‖fj (k.val + 1) (Nv k) χ (1 / 2 + t * Complex.I)‖ ^ 4 :=
    fun k => Finset.sum_nonneg (fun χ _ => MeasureTheory.integral_nonneg (fun t => by positivity))
  have q1 := Real.rpow_le_rpow (hnn i) (le_trans hfi b1) (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have q2 := Real.rpow_le_rpow (hnn j) (le_trans hfj b1) (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hsq : Z ^ (1 / 4 : ℝ) * Z ^ (1 / 4 : ℝ) = Real.sqrt Z := by
    rw [← Real.rpow_add' hZ0 (by norm_num), Real.sqrt_eq_rpow]; norm_num
  rw [show ∀ x : ℝ, Real.sqrt (2 * KC' * KB') * x * A * |T2| * L ^ (-B - c0)
      = Real.sqrt (2 * KC' * KB') * (x * A * |T2| * L ^ (-B - c0)) from fun x => by ring,
    eq312_rhs_S9_m4w8q hNpos hq0.le]
  refine le_trans hhol ?_
  calc _ ≤ Z ^ (1 / 4 : ℝ) * Z ^ (1 / 4 : ℝ) *
        Real.sqrt (KB' * ((q : ℝ) * |T2| + M) * L ^ c7) := by
        apply mul_le_mul (mul_le_mul q1 q2 (Real.rpow_nonneg (hnn j) _)
          (Real.rpow_nonneg hZ0 _)) (Real.sqrt_le_sqrt (le_trans hmv b2))
          (Real.sqrt_nonneg _) (by positivity)
    _ = Real.sqrt (KC' * L ^ c8 * q * |T2|) *
        Real.sqrt (KB' * ((q : ℝ) * |T2| + M) * L ^ c7) := by rw [hsq]
    _ = Real.sqrt ((KC' * KB' * (L ^ c8 * L ^ c7)) *
          (((q : ℝ) * |T2|) * ((q : ℝ) * |T2| + M))) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1; ring
    _ ≤ Real.sqrt ((KC' * KB' * (L ^ c8 * L ^ c7)) *
          (2 * ((q : ℝ) * N) * (|T2| * A / N) ^ 2 * L ^ (-E))) := by
        gcongr
    _ = Real.sqrt (2 * KC' * KB') *
          (((q : ℝ) * N) ^ (1 / 2 : ℝ) * (|T2| * A / N) * L ^ (-B - c0)) := by
        have hqN : (0 : ℝ) ≤ (q : ℝ) * N := by positivity
        have hpow : L ^ c8 * L ^ c7 * L ^ (-E) = (L ^ (-B - c0)) ^ 2 := by
          rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_natCast,
            ← Real.rpow_mul hL0.le]
          congr 1; rw [hEdef]; push_cast; ring
        have : (KC' * KB' * (L ^ c8 * L ^ c7)) *
              (2 * ((q : ℝ) * N) * (|T2| * A / N) ^ 2 * L ^ (-E))
            = (2 * KC' * KB') * ((q : ℝ) * N) * ((|T2| * A / N) * L ^ (-B - c0)) ^ 2 := by
          rw [mul_pow, ← hpow]; ring
        rw [this, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow ((q : ℝ) * N)]
        ring

/-- The LEAF `prop2_312_leaf` of SPLIT_eq312_1122d.lean, wired through the split. -/
theorem prop2_312_split_S9_m4w8q : (∀ δ : ℝ, 0 < δ → ∀ B : ℝ, 0 < B → ∀ c0 : ℝ, 0 < c0 → ∀ ε : ℝ, 0 < ε → ∀ c5 : ℝ, 0 < c5 →
    ∃ c1m : ℝ, ∀ c1 ≥ c1m, ∃ c2m : ℝ, ∀ c2 ≥ c2m, ∃ c3 : ℝ, 0 < c3 ∧ ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (T2 : ℝ), N₀ ≤ N →
      Hyp2 c1 c2 c3 N A lam q → Cond35 N Nv → T0cut N A lam ≤ |T2| →
      |T2| ≤ 2 * Tcut q N A lam ε →
      (∀ j, Nv j ≤ (N : ℝ) / A * Real.log N ^ c5) →
      (∃ i j, i ≠ j ∧ ((N : ℝ) / A) ^ ((4 / 3 : ℝ) + δ) ≤ Nv i * Nv j) →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in Set.uIoc T2 (2 * T2), ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖
        ≤ K * ((q : ℝ) / N) ^ (1 / 2 : ℝ) * A * |T2| * Real.log N ^ (-B - c0)) := prop2_312_of_leaves_S9_m4w8q

/-- (3.12) from the six LEAFs of the three splits of worker C, burst 20261124. -/
theorem eq312_of_S9_leaves_m4w8q : Eq312 :=
  eq312_of_props_m4w8q prop1_312_of_leaves_S9_m4w8q prop2_312_of_leaves_S9_m4w8q prop3_312_of_leaves_S9_m4w8q


private theorem eq312_proof_m4w8q : Eq312 :=
  eq312_of_S9_leaves_m4w8q

end Zhan1122_eq312_helpers_m4w8q

/-- LEAF: page 269, last paragraph, proof of (3.12), "essentially the same as that of (3.11)"
with the usual power moments of `L`-functions in place of Lemmas 2 and 3. Class HARD. -/
theorem eq312_leaf : Eq312 := eq312_proof_m4w8q

/-! ### Assembly, PROVED from the LEAF steps -/

/-- Theorem 2 from the three ranges of pages 262 and 263: the small range `A ≤ N^{2/3}`, the
reduction of the middle range `N^{2/3} ≤ A ≤ N L⁻¹` to it, and Vinogradov's large range. -/
theorem theorem2_of_ranges (hs : SmallRange) (hr : MiddleReduction) (hl : LargeRange) :
    Theorem2 := by
  intro B hB
  obtain ⟨a1, h1⟩ := hs B hB
  obtain ⟨a3, h3⟩ := hl B hB
  obtain ⟨b1, h1'⟩ := h1 (max (max a1 a3) 1) (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨b3, h3'⟩ := h3 (max (max a1 a3) 1) (le_trans (le_max_right _ _) (le_max_left _ _))
  obtain ⟨c3, hc3, K1, N1, e1⟩ :=
    h1' (max (max b1 b3) 1) (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨K3, N3, e3⟩ := h3' (max (max b1 b3) 1) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hc1 : (0 : ℝ) < max (max a1 a3) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hc2 : (0 : ℝ) < max (max b1 b3) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨K2, N2, e2⟩ := hr B _ _ c3 K1 N1 hB hc1 hc2 hc3 e1
  refine ⟨max (max a1 a3) 1, max (max b1 b3) 1, c3, hc1, hc2, hc3,
    max (max K1 K2) K3, max (max N1 N2) N3, ?_⟩
  intro N A α lam a q hN hlo hhi hcond hq
  have hL : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hA : 0 ≤ A := le_trans (by positivity) hlo
  have hX : 0 ≤ A * Real.log N ^ (-B) := mul_nonneg hA (Real.rpow_nonneg hL _)
  have key : ∀ K', K' ≤ max (max K1 K2) K3 →
      K' * A * Real.log N ^ (-B) ≤ max (max K1 K2) K3 * A * Real.log N ^ (-B) := by
    intro K' hK'
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hK' hX
  have hN1 : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : N3 ≤ N := le_trans (le_max_right _ _) hN
  rcases le_total A ((N : ℝ) ^ (2 / 3 : ℝ)) with h | h
  · exact le_trans (e1 N A α lam a q hN1 hlo h hcond hq)
      (key _ (le_trans (le_max_left _ _) (le_max_left _ _)))
  · rcases le_total A ((N : ℝ) / Real.log N) with h' | h'
    · exact le_trans (e2 N A α lam a q hN2 h h' hcond hq)
        (key _ (le_trans (le_max_right _ _) (le_max_left _ _)))
    · exact le_trans (e3 N A α lam a q hN3 h' hhi hcond hq) (key _ (le_max_right _ _))

/-- Theorem 2 assembled from the LEAF chain: (3.11) and (3.12) give (3.8), (3.8) gives (3.1),
(3.1) with the well-known display gives the small range, then the three ranges. Its axioms
include `sorryAx` through the LEAFs; the assembly steps themselves are proved. -/
theorem theorem2_from_leaves : Theorem2 :=
  theorem2_of_ranges
    (smallRange_of_wellKnown_eq31 wellKnown_leaf
      (eq31_of_eq38_leaf (eq38_of_eq311_eq312_leaf eq311_leaf eq312_leaf)))
    middle_reduction_leaf large_range_leaf

end

end LeanLab.Zhan1991

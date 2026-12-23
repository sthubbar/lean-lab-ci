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

/-- LEAF: page 269, last paragraph, proof of (3.12), "essentially the same as that of (3.11)"
with the usual power moments of `L`-functions in place of Lemmas 2 and 3. Class HARD. -/
theorem eq312_leaf : Eq312 := by
  sorry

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

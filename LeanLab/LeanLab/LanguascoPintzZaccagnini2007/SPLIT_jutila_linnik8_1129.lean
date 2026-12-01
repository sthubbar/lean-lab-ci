import LeanLab.LanguascoPintzZaccagnini2007.Decomp481a
import LeanLab.LanguascoPintzZaccagnini2007.MVUnitBox1129
import LeanLab.PNTPort.DirichletZF.Page

/-!
Proof of `leaf_jutila_linnik_lemma8_1129`, Jutila 1977, Math. Scand. 41, page 51, Lemma-8,
Linnik's density statement: the zeros of `L(s, χ)` in the square `α ≤ σ ≤ 1`,
`|t - t₀| ≤ (1 - α) / 2` number `≪ (1 - α) log (q (|t₀| + 1)) + 1`.

Jutila quotes it from Prachar 1957 page 331, which is not in `papers/`. This file does not need
that copy: the statement is proved here from lab infrastructure and Mathlib.

* Range `4 / 5 ≤ α < 1`, the only range Jutila's section 3 uses: the classical argument run on
  the lab's own local partial fraction bound for `L' / L`, `shift_with_sum` of
  `PNTPort/DirichletZF/Page.lean`, which is Davenport chapter 16 in Borel and Caratheodory form,
  and on `|L' / L (s, χ)| ≤ -ζ' / ζ (σ) ≤ 1 / (σ - 1) + A`. Take `s = 1 + r + i t₀` with
  `r = 1 - α`; every zero in the square gives `Re 1 / (s - ρ) ≥ 2 / (5 r)`, every other zero of
  the disc gives a nonnegative term. See `linnik_near_one1129` and
  `jutila_linnik_lemma8_near_one1129`.
* Range `0 ≤ α < 4 / 5`: the square sits inside the unit box `0 ≤ β ≤ 1`,
  `t₀ - 1 / 2 ≤ γ ≤ t₀ + 1 / 2` and `1 - α > 1 / 5`, so the bound follows from the unit box
  count, Montgomery and Vaughan 2007, Theorem 10.17, page 351, which is proved in
  `MVUnitBox1129.lean` as `mv_theorem10_17_primitive1129`.

No open step and no cited input. AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real Complex
open LeanLab.PNTPort.DirichletZF
open scoped LSeries.notation

noncomputable section

/-- Termwise `|χ(n) Λ(n) n^{-s}| ≤ Λ(n) n^{-σ}`, Davenport chapter 14: the Dirichlet series of
`-L' / L` is dominated by that of `-ζ' / ζ` at the real part. -/
theorem norm_term_twist_le1129 {N : ℕ} (χ : DirichletCharacter ℂ N) (d t : ℝ) (n : ℕ) :
    ‖LSeries.term (↗χ * ↗ArithmeticFunction.vonMangoldt) (1 + d + I * t) n‖ ≤
      (LSeries.term ↗ArithmeticFunction.vonMangoldt ((1 + d : ℝ) : ℂ) n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.norm_term_eq]
  simp only [hn, ↓reduceIte]
  simp only [LSeries.term_of_ne_zero hn, Pi.mul_apply]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have e1 : (n : ℂ) ^ (((1 + d : ℝ)) : ℂ) = (((n : ℝ) ^ (1 + d) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn0.le]
  rw [e1]
  have r2 : ((ArithmeticFunction.vonMangoldt n : ℂ) / (((n : ℝ) ^ (1 + d) : ℝ) : ℂ)).re =
      ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + d) := by
    rw [← Complex.ofReal_div, Complex.ofReal_re]
  rw [r2]
  have hre : ((1 : ℂ) + d + I * t).re = 1 + d := by simp
  rw [hre]
  have ha : 0 < (n : ℝ) ^ (1 + d) := Real.rpow_pos_of_pos hn0 _
  have hL : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  refine div_le_div_of_nonneg_right ?_ ha.le
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL]
  exact mul_le_of_le_one_left hL (DirichletCharacter.norm_le_one χ _)

/-- Davenport chapter 14, the bound `Re L' / L (s, χ) ≤ |L' / L (s, χ)| ≤ -ζ' / ζ (σ)` joined
with `-ζ' / ζ (1 + d) ≤ 1 / d + A`: for every modulus, every character and every real `t`,
`Re L' / L (1 + d + it, χ) ≤ 1 / d + A` for `0 < d < 1`, with `A` absolute. -/
theorem logDeriv_re_le1129 : ∃ A : ℝ, 1 ≤ A ∧ ∀ (N : ℕ) [NeZero N]
    (χ : DirichletCharacter ℂ N) (d t : ℝ), d ∈ Set.Ioo (0 : ℝ) 1 →
    (deriv (DirichletCharacter.LFunction χ) (1 + d + I * t) /
      DirichletCharacter.LFunction χ (1 + d + I * t)).re ≤ 1 / d + A := by
  obtain ⟨C, hC, h⟩ := ShiftZeroBound
  refine ⟨C, hC, fun N _ χ d t hd ↦ ?_⟩
  have hs : 1 < ((1 : ℂ) + d + I * t).re := by simp; linarith [hd.1]
  have hs' : 1 < ((1 + d : ℝ) : ℂ).re := by simp; linarith [hd.1]
  have hcast : ((1 + d : ℝ) : ℂ) = 1 + d := by push_cast; ring
  have e := neg_logDeriv_eq_LSeries χ hs
  have hre : (deriv (DirichletCharacter.LFunction χ) (1 + d + I * t) /
      DirichletCharacter.LFunction χ (1 + d + I * t)).re =
      -(LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) (1 + d + I * t)).re := by
    rw [← e, neg_div, Complex.neg_re, neg_neg]
  have hz := h d hd
  have hζ : LSeries ↗ArithmeticFunction.vonMangoldt ((1 + d : ℝ) : ℂ) =
      -deriv riemannZeta (1 + d) / riemannZeta (1 + d) := by
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs', hcast]
  have s1 : LSeriesSummable (↗χ * ↗ArithmeticFunction.vonMangoldt) (1 + d + I * t) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt _ hs
  have s2 : LSeriesSummable ↗ArithmeticFunction.vonMangoldt ((1 + d : ℝ) : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs'
  have hle : ‖LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) (1 + d + I * t)‖ ≤
      (LSeries ↗ArithmeticFunction.vonMangoldt ((1 + d : ℝ) : ℂ)).re := by
    have s1' : Summable (fun n ↦
        LSeries.term (↗χ * ↗ArithmeticFunction.vonMangoldt) (1 + d + I * t) n) := s1
    simp only [LSeries]
    rw [Complex.re_tsum s2]
    refine (norm_tsum_le_tsum_norm s1'.norm).trans ?_
    exact s1'.norm.tsum_le_tsum (fun n ↦ norm_term_twist_le1129 χ d t n)
      (Complex.reCLM.summable s2)
  rw [hζ, neg_div, Complex.neg_re] at hle
  have habs := Complex.abs_re_le_norm
    (LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) (1 + d + I * t))
  have := neg_abs_le (LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) (1 + d + I * t)).re
  rw [hre]
  linarith

/-- Linnik's density statement near the line `σ = 1`, in the lab's own normalisation: for a non
principal character modulo `N`, `4 / 5 ≤ α < 1`, the zeros of `L(s, χ)` with `α ≤ β` and
`|γ - t₀| ≤ (1 - α) / 2`, counted with multiplicity, number at most
`C ((1 - α) log B(t₀) + 1)` with `B(t) = 2 N Z (|t| + 3)` and `C` absolute. The classical proof
of Prachar page 331 and Jutila page 51 Lemma-8, run on the lab's local partial fraction bound
`shift_with_sum`. No open step. -/
theorem linnik_near_one1129 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N]
    (χ : DirichletCharacter ℂ N) (_hχ : χ ≠ 1) (α t₀ : ℝ), 4 / 5 ≤ α → α < 1 →
    ∀ S : Finset ℂ,
      (∀ ρ ∈ S, DirichletCharacter.LFunction χ ρ = 0 ∧ α ≤ ρ.re ∧
        |ρ.im - t₀| ≤ (1 - α) / 2) →
      (∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤
        C * ((1 - α) * Real.log (Bt N t₀) + 1) := by
  classical
  obtain ⟨A, hA, hlog⟩ := logDeriv_re_le1129
  have hK := K0_pos
  refine ⟨5 / 2 * (K0 + A + 1), by linarith, ?_⟩
  intro N _ χ hχ α t₀ hα hα1 S hS
  set r : ℝ := 1 - α with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hr5 : r ≤ 1 / 5 := by rw [hr]; linarith
  have hrne : r ≠ 0 := hr0.ne'
  have hd0 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr0, by linarith⟩
  set c : ℂ := (3 : ℂ) / 2 + I * t₀ with hc
  have b1 := shift_with_sum hχ t₀ hd0
  have b2 := hlog N χ r t₀ hd0
  have hB : 0 < Real.log (Bt N t₀) := Real.log_pos (one_lt_Bt t₀)
  set w : ℂ → ℂ := fun ρ ↦ (analyticOrderNatAt (fShift χ t₀) ρ : ℂ) / ((r : ℂ) - 1 / 2 - ρ)
    with hw
  have hterm : ∀ ρ ∈ Tset hχ t₀, 0 ≤ (w ρ).re := by
    intro ρ hρ
    refine re_natCast_div_nonneg _ ?_
    have := re_lt_of_mem_Tset hρ
    simp; linarith
  -- the translated zeros
  have hbeta : ∀ ρ ∈ S, ρ.re < 1 := by
    intro ρ hρ
    by_contra hcc; push Not at hcc
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hcc (hS ρ hρ).1
  have hre : ∀ ρ : ℂ, (ρ - c).re = ρ.re - 3 / 2 := by intro ρ; simp [hc]
  have him : ∀ ρ : ℂ, (ρ - c).im = ρ.im - t₀ := by intro ρ; simp [hc]
  have hmem : ∀ ρ ∈ S, ρ - c ∈ Tset hχ t₀ := by
    intro ρ hρ
    obtain ⟨h0, h1, h2⟩ := hS ρ hρ
    have h3 := hbeta ρ hρ
    rw [mem_Tset]
    refine ⟨?_, ?_⟩
    · have hsq : ‖ρ - c‖ ^ 2 = (ρ - c).re ^ 2 + (ρ - c).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [hre, him] at hsq
      have hi := abs_le.mp h2
      have hi2 : (ρ.im - t₀) ^ 2 ≤ 1 / 100 := by
        nlinarith [mul_nonneg (by linarith [hi.2] : (0 : ℝ) ≤ 1 / 10 - (ρ.im - t₀))
          (by linarith [hi.1] : (0 : ℝ) ≤ ρ.im - t₀ + 1 / 10)]
      have hr2 : (ρ.re - 3 / 2) ^ 2 ≤ 49 / 100 := by
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ ρ.re - 3 / 2 + 7 / 10)
          (by linarith : (0 : ℝ) ≤ -(ρ.re - 3 / 2))]
      by_contra hcon
      push Not at hcon
      nlinarith [norm_nonneg (ρ - c), mul_pos (sub_pos.mpr hcon)
        (by linarith [norm_nonneg (ρ - c)] : (0 : ℝ) < ‖ρ - c‖ + 3 / 4)]
    · show DirichletCharacter.LFunction χ (ρ - c + ((3 : ℂ) / 2 + I * t₀)) = 0
      rw [← hc, sub_add_cancel]; exact h0
  have hord : ∀ ρ : ℂ, analyticOrderNatAt (fShift χ t₀) (ρ - c) =
      analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ := by
    intro ρ
    have := analyticOrderNatAt_fun_comp_add_right (DirichletCharacter.LFunction χ) c (ρ - c)
    rw [sub_add_cancel] at this
    exact this
  have hgen : ∀ (m : ℕ) (x y : ℝ) (z : ℂ), z.re = x → z.im = y →
      ((m : ℂ) / z).re = m * x / (x ^ 2 + y ^ 2) := by
    intro m x y z hx hy
    rw [Complex.div_re, Complex.normSq_apply, hx, hy]
    simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div, add_zero]
    ring
  have hbig : ∀ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
      (2 / (5 * r)) ≤ (w (ρ - c)).re := by
    intro ρ hρ
    obtain ⟨h0, h1, h2⟩ := hS ρ hρ
    have h3 := hbeta ρ hρ
    set a : ℝ := r - 1 / 2 - (ρ - c).re with ha
    have ha1 : r < a := by rw [ha, hre]; linarith
    have ha2 : a ≤ 2 * r := by rw [ha, hre, hr]; linarith
    have hi := abs_le.mp h2
    have hb2 : (ρ.im - t₀) ^ 2 ≤ r ^ 2 / 4 := by
      nlinarith [mul_nonneg (by linarith [hi.2] : (0 : ℝ) ≤ r / 2 - (ρ.im - t₀))
        (by linarith [hi.1] : (0 : ℝ) ≤ ρ.im - t₀ + r / 2)]
    have hx : ((r : ℂ) - 1 / 2 - (ρ - c)).re = a := by simp [ha]
    have hy : ((r : ℂ) - 1 / 2 - (ρ - c)).im = -(ρ.im - t₀) := by rw [← him]; simp
    have hwre : (w (ρ - c)).re =
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) * a /
          (a ^ 2 + (ρ.im - t₀) ^ 2) := by
      show ((analyticOrderNatAt (fShift χ t₀) (ρ - c) : ℂ) / ((r : ℂ) - 1 / 2 - (ρ - c))).re = _
      rw [hord, hgen _ a (-(ρ.im - t₀)) _ hx hy, neg_sq]
    rw [hwre]
    have hapos : 0 < a := by linarith
    have hden : 0 < a ^ 2 + (ρ.im - t₀) ^ 2 := by positivity
    have hm0 : (0 : ℝ) ≤ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ :=
      Nat.cast_nonneg _
    have h4 : 2 / (5 * r) ≤ a / (a ^ 2 + (ρ.im - t₀) ^ 2) := by
      rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < 5 * r) hden]
      nlinarith [mul_nonneg (sub_nonneg.mpr ha1.le) (sub_nonneg.mpr ha2),
        mul_nonneg hr0.le (sub_nonneg.mpr ha2), sq_nonneg r]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h4 hm0
  have hinj : Set.InjOn (fun ρ : ℂ ↦ ρ - c) (S : Set ℂ) := fun x _ y _ h ↦ sub_left_injective h
  have hsub : S.image (fun ρ : ℂ ↦ ρ - c) ⊆ Tset hχ t₀ := by
    intro x hx
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hx
    exact hmem ρ hρ
  have hsum : (∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) *
      (2 / (5 * r)) ≤ (∑ ρ ∈ Tset hχ t₀, w ρ).re := by
    rw [Complex.re_sum, Finset.sum_mul]
    calc ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) * (2 / (5 * r))
        ≤ ∑ ρ ∈ S, (w (ρ - c)).re := Finset.sum_le_sum hbig
      _ = ∑ x ∈ S.image (fun ρ : ℂ ↦ ρ - c), (w x).re := (Finset.sum_image (f := fun x ↦ (w x).re) hinj).symm
      _ ≤ ∑ x ∈ Tset hχ t₀, (w x).re :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ ↦ hterm x hx)
  have hupper : (∑ ρ ∈ Tset hχ t₀, w ρ).re ≤ K0 * Real.log (Bt N t₀) + (1 / r + A) := by
    linarith
  have hfin : (∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) *
      (2 / (5 * r)) ≤ K0 * Real.log (Bt N t₀) + (1 / r + A) := hsum.trans hupper
  have h5 : (∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤
      5 / 2 * (r * (K0 * Real.log (Bt N t₀) + (1 / r + A))) := by
    have hfin' := hfin
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : (0 : ℝ) < 5 * r)] at hfin'
    nlinarith
  refine h5.trans ?_
  have e2 : r * (K0 * Real.log (Bt N t₀) + (1 / r + A)) =
      K0 * (r * Real.log (Bt N t₀)) + 1 + A * r := by
    rw [mul_add, mul_add, mul_one_div_cancel hrne]; ring
  rw [e2]
  have hrl : 0 ≤ r * Real.log (Bt N t₀) := mul_nonneg hr0.le hB.le
  have hA0 : 0 ≤ A := by linarith
  have h6 : K0 * (r * Real.log (Bt N t₀)) + 1 + A * r ≤
      (K0 + A + 1) * (r * Real.log (Bt N t₀) + 1) := by
    nlinarith [mul_nonneg hA0 hrl, mul_nonneg hA0 (by linarith : (0 : ℝ) ≤ 1 - r), hrl, hK.le]
  calc 5 / 2 * (K0 * (r * Real.log (Bt N t₀)) + 1 + A * r)
      ≤ 5 / 2 * ((K0 + A + 1) * (r * Real.log (Bt N t₀) + 1)) :=
        mul_le_mul_of_nonneg_left h6 (by norm_num)
    _ = 5 / 2 * (K0 + A + 1) * (r * Real.log (Bt N t₀) + 1) := by ring

/-- Bookkeeping between the statement shape of Jutila's Lemma-8 in this folder, a finite set of
modulus, character, zero triples all carrying one primitive character of modulus at least two,
and a finite set of complex zeros of one Mathlib L function. -/
theorem lemma8_plumbing1129 (c : Σ r : ℕ, DirichletCharacter ℂ r) (α t₀ B : ℝ) (hB : 0 ≤ B)
    (G : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ))
    (hG : ∀ z ∈ G, (⟨z.1, z.2.1⟩ : Σ r : ℕ, DirichletCharacter ℂ r) = c ∧ 2 ≤ z.1 ∧
          z.2.1.IsPrimitive ∧ Lfun481 z.2.1 z.2.2 = 0 ∧ α ≤ z.2.2.re ∧ z.2.2.re ≤ 1 ∧
          |z.2.2.im - t₀| ≤ (1 - α) / 2)
    (h : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), c = ⟨q, χ⟩ → 2 ≤ q → χ.IsPrimitive → χ ≠ 1 →
      ∀ S : Finset ℂ, (∀ ρ ∈ S, DirichletCharacter.LFunction χ ρ = 0 ∧ α ≤ ρ.re ∧ ρ.re ≤ 1 ∧
        |ρ.im - t₀| ≤ (1 - α) / 2) →
        (∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤ B) :
    (∑ z ∈ G, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤ B := by
  classical
  obtain ⟨q, χ⟩ := c
  rcases G.eq_empty_or_nonempty with hGe | ⟨z0, hz0⟩
  · rw [hGe, Finset.sum_empty]; exact hB
  have key : ∀ z ∈ G, z = ⟨q, (χ, z.2.2)⟩ ∧ 2 ≤ q ∧ χ.IsPrimitive ∧
      (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ) = analyticOrderNatAt (Lfun481 χ) z.2.2 ∧
      Lfun481 χ z.2.2 = 0 := by
    rintro ⟨r, ψ, ρ⟩ hz
    obtain ⟨h1, h2, hp, h0, -⟩ := hG _ hz
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.mp h1
    obtain rfl := eq_of_heq h'
    exact ⟨rfl, h2, hp, rfl, h0⟩
  obtain ⟨-, hq2, hprim, -, -⟩ := key z0 hz0
  have hq0 : q ≠ 0 := by omega
  have : NeZero q := ⟨hq0⟩
  have hχ : χ ≠ 1 := by
    intro hχ1
    rw [DirichletCharacter.isPrimitive_def, hχ1, DirichletCharacter.conductor_one] at hprim
    omega
  have hL : Lfun481 χ = DirichletCharacter.LFunction χ := by
    funext s; simp [Lfun481, hq0]
  have hterm : ∀ z ∈ G, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ) =
      analyticOrderNatAt (DirichletCharacter.LFunction χ) z.2.2 := by
    intro z hz
    rw [(key z hz).2.2.2.1, hL]
  have hprop : ∀ z ∈ G, DirichletCharacter.LFunction χ z.2.2 = 0 := by
    intro z hz
    have := (key z hz).2.2.2.2
    rwa [hL] at this
  have hinj : Set.InjOn (fun z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ ↦ z.2.2) (G : Set _) := by
    intro z hz w hw hzw
    have hzw' : z.2.2 = w.2.2 := hzw
    calc z = ⟨q, (χ, z.2.2)⟩ := (key z hz).1
      _ = ⟨q, (χ, w.2.2)⟩ := by rw [hzw']
      _ = w := ((key w hw).1).symm
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.sum_image (f := fun ρ : ℂ ↦
    (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) hinj]
  refine h q χ rfl hq2 hprim hχ _ ?_
  intro ρ hρ
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hρ
  exact ⟨hprop z hz, (hG z hz).2.2.2.2⟩

/-- Jutila 1977 page 51, Lemma-8, Linnik's density statement, in the range `4 / 5 ≤ α < 1`
that Jutila's section 3 uses. Same shape as `leaf_jutila_linnik_lemma8_1129` with `4 / 5 ≤ α`
in place of `0 ≤ α`. No open step and no cited input. -/
theorem jutila_linnik_lemma8_near_one1129 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Σ r : ℕ, DirichletCharacter ℂ r) (α t₀ : ℝ), 4 / 5 ≤ α → α < 1 →
      ∀ G : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ G, (⟨z.1, z.2.1⟩ : Σ r : ℕ, DirichletCharacter ℂ r) = c ∧ 2 ≤ z.1 ∧
          z.2.1.IsPrimitive ∧ Lfun481 z.2.1 z.2.2 = 0 ∧ α ≤ z.2.2.re ∧ z.2.2.re ≤ 1 ∧
          |z.2.2.im - t₀| ≤ (1 - α) / 2) →
        (∑ z ∈ G, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * ((1 - α) * Real.log ((c.1 : ℝ) * (|t₀| + 1)) + 1) := by
  obtain ⟨C1, hC1, h1⟩ := linnik_near_one1129
  have hZ := one_le_Z
  have hlZ : 0 ≤ Real.log (6 * Z) := Real.log_nonneg (by linarith)
  refine ⟨C1 * (1 + Real.log (6 * Z)), mul_nonneg hC1 (by linarith), ?_⟩
  intro c α t₀ hα hα1 G hG
  have hlog0 : 0 ≤ Real.log ((c.1 : ℝ) * (|t₀| + 1)) := by
    rcases Nat.eq_zero_or_pos c.1 with h | h
    · simp [h]
    · apply Real.log_nonneg
      have : (1 : ℝ) ≤ c.1 := by exact_mod_cast h
      nlinarith [abs_nonneg t₀]
  have hr0 : 0 ≤ 1 - α := by linarith
  refine lemma8_plumbing1129 c α t₀ _
    (mul_nonneg (mul_nonneg hC1 (by linarith))
      (by have := mul_nonneg hr0 hlog0; linarith)) G hG ?_
  intro q _ χ hc hq2 hprim hχ S hS
  subst hc
  have b := h1 q χ hχ α t₀ hα hα1 S (fun ρ hρ ↦ ⟨(hS ρ hρ).1, (hS ρ hρ).2.1, (hS ρ hρ).2.2.2⟩)
  refine b.trans ?_
  show C1 * ((1 - α) * Real.log (Bt q t₀) + 1) ≤
    C1 * (1 + Real.log (6 * Z)) * ((1 - α) * Real.log ((q : ℝ) * (|t₀| + 1)) + 1)
  have hlog0 : 0 ≤ Real.log ((q : ℝ) * (|t₀| + 1)) := hlog0
  have hq : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have ht := abs_nonneg t₀
  have hX : 0 < (q : ℝ) * (|t₀| + 1) := by positivity
  have hBt : Real.log (Bt q t₀) ≤ Real.log ((q : ℝ) * (|t₀| + 1)) + Real.log (6 * Z) := by
    rw [← Real.log_mul hX.ne' (mul_pos (by norm_num) Z_pos).ne']
    refine Real.log_le_log (lt_trans one_pos (one_lt_Bt t₀)) ?_
    unfold Bt
    have : 2 * (q : ℝ) * (|t₀| + 3) ≤ (q : ℝ) * (|t₀| + 1) * 6 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ q) ht]
    calc 2 * (q : ℝ) * (|t₀| + 3) * Z ≤ (q : ℝ) * (|t₀| + 1) * 6 * Z :=
          mul_le_mul_of_nonneg_right this (by linarith)
      _ = (q : ℝ) * (|t₀| + 1) * (6 * Z) := by ring
  have h7 : (1 - α) * Real.log (Bt q t₀) + 1 ≤
      (1 + Real.log (6 * Z)) * ((1 - α) * Real.log ((q : ℝ) * (|t₀| + 1)) + 1) := by
    have h8 := mul_le_mul_of_nonneg_left hBt hr0
    nlinarith [mul_nonneg hlZ (mul_nonneg hr0 hlog0), mul_nonneg hlZ (by linarith : 0 ≤ α)]
  calc C1 * ((1 - α) * Real.log (Bt q t₀) + 1)
      ≤ C1 * ((1 + Real.log (6 * Z)) * ((1 - α) * Real.log ((q : ℝ) * (|t₀| + 1)) + 1)) :=
        mul_le_mul_of_nonneg_left h7 hC1
    _ = C1 * (1 + Real.log (6 * Z)) * ((1 - α) * Real.log ((q : ℝ) * (|t₀| + 1)) + 1) := by
        ring

/-- The deduction of Jutila's Lemma-8 in the full range `0 ≤ α < 1` from the unit box count
of Montgomery and Vaughan, Theorem 10.17, taken as a hypothesis in the exact shape of
`mv_theorem10_17_primitive1129`: the range `4 / 5 ≤ α` is `jutila_linnik_lemma8_near_one1129`,
and for `α < 4 / 5` the square lies in a unit box and `1 - α > 1 / 5`. -/
theorem jutila_linnik_lemma8_of_unit_box1129
    (hMV : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 2 ≤ q →
      χ.IsPrimitive → ∀ (T : ℝ) (S : Finset ℂ),
        (∀ ρ ∈ S, DirichletCharacter.LFunction χ ρ = 0 ∧ 0 ≤ ρ.re ∧ ρ.re ≤ 1 ∧
          T ≤ ρ.im ∧ ρ.im ≤ T + 1) →
        (∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤
          C * Real.log ((q : ℝ) * (|T| + 2))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Σ r : ℕ, DirichletCharacter ℂ r) (α t₀ : ℝ), 0 ≤ α → α < 1 →
      ∀ G : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ G, (⟨z.1, z.2.1⟩ : Σ r : ℕ, DirichletCharacter ℂ r) = c ∧ 2 ≤ z.1 ∧
          z.2.1.IsPrimitive ∧ Lfun481 z.2.1 z.2.2 = 0 ∧ α ≤ z.2.2.re ∧ z.2.2.re ≤ 1 ∧
          |z.2.2.im - t₀| ≤ (1 - α) / 2) →
        (∑ z ∈ G, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * ((1 - α) * Real.log ((c.1 : ℝ) * (|t₀| + 1)) + 1) := by
  obtain ⟨C1, hC1, h1⟩ := jutila_linnik_lemma8_near_one1129
  obtain ⟨C2, hC2, h2⟩ := hMV
  refine ⟨C1 + 15 * C2, by linarith, ?_⟩
  intro c α t₀ hα0 hα1 G hG
  have hlog0 : 0 ≤ Real.log ((c.1 : ℝ) * (|t₀| + 1)) := by
    rcases Nat.eq_zero_or_pos c.1 with h | h
    · simp [h]
    · apply Real.log_nonneg
      have : (1 : ℝ) ≤ c.1 := by exact_mod_cast h
      nlinarith [abs_nonneg t₀]
  have hr0 : 0 ≤ 1 - α := by linarith
  have hE : 0 ≤ (1 - α) * Real.log ((c.1 : ℝ) * (|t₀| + 1)) + 1 := by
    have := mul_nonneg hr0 hlog0; linarith
  rcases le_or_gt (4 / 5) α with hα | hα
  · refine (h1 c α t₀ hα hα1 G hG).trans ?_
    have : 0 ≤ 15 * C2 * ((1 - α) * Real.log ((c.1 : ℝ) * (|t₀| + 1)) + 1) :=
      mul_nonneg (by linarith) hE
    linarith
  · have hgoal : 15 * C2 * ((1 - α) * Real.log ((c.1 : ℝ) * (|t₀| + 1)) + 1) ≤
        (C1 + 15 * C2) * ((1 - α) * Real.log ((c.1 : ℝ) * (|t₀| + 1)) + 1) := by
      have := mul_nonneg hC1 hE; linarith
    refine le_trans ?_ hgoal
    refine lemma8_plumbing1129 c α t₀ _ (mul_nonneg (by linarith) hE) G hG ?_
    intro q _ χ hc hq2 hprim hχ S hS
    subst hc
    have b := h2 q χ hq2 hprim (t₀ - 1 / 2) S (fun ρ hρ ↦ by
      obtain ⟨h0, ha, hb, hi⟩ := hS ρ hρ
      have := abs_le.mp hi
      exact ⟨h0, by linarith, hb, by linarith, by linarith⟩)
    refine b.trans ?_
    show C2 * Real.log ((q : ℝ) * (|t₀ - 1 / 2| + 2)) ≤
      15 * C2 * ((1 - α) * Real.log ((q : ℝ) * (|t₀| + 1)) + 1)
    have hq : (2 : ℝ) ≤ q := by exact_mod_cast hq2
    have ht := abs_nonneg t₀
    have hT : |t₀ - 1 / 2| ≤ |t₀| + 1 / 2 := by
      have := abs_sub t₀ (1 / 2)
      rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
    have hqt : 0 ≤ (q : ℝ) * |t₀| := mul_nonneg (by linarith) ht
    have h9 : (q : ℝ) * (|t₀ - 1 / 2| + 2) ≤ (q : ℝ) * (|t₀| + 1) * (5 / 2) := by
      have := mul_le_mul_of_nonneg_left hT (by linarith : (0 : ℝ) ≤ q)
      nlinarith
    set X : ℝ := (q : ℝ) * (|t₀| + 1) with hXd
    have hX2 : (2 : ℝ) ≤ X := by rw [hXd]; nlinarith
    have hXpos : 0 < X := by linarith
    have hL0 : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    have hlog1 : Real.log ((q : ℝ) * (|t₀ - 1 / 2| + 2)) ≤ 3 * Real.log X := by
      have e : 3 * Real.log X = Real.log (X ^ 3) := by
        rw [Real.log_pow]; norm_num
      rw [e]
      refine Real.log_le_log (by positivity) ?_
      have h11 : 0 ≤ (X - 2) * X := mul_nonneg (by linarith) (by linarith)
      have h12 : 0 ≤ (X - 2) * X * X := mul_nonneg h11 (by linarith)
      nlinarith
    have h10 : 3 * Real.log X ≤ 15 * ((1 - α) * Real.log X + 1) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - α - 1 / 5) hL0]
    calc C2 * Real.log ((q : ℝ) * (|t₀ - 1 / 2| + 2))
        ≤ C2 * (15 * ((1 - α) * Real.log X + 1)) :=
          mul_le_mul_of_nonneg_left (hlog1.trans h10) hC2
      _ = 15 * C2 * ((1 - α) * Real.log X + 1) := by ring

/-- Jutila 1977 page 51, Lemma-8, Linnik's density statement, in the full range `0 ≤ α < 1`:
the range `4 / 5 ≤ α` is `jutila_linnik_lemma8_near_one1129`, proved in this file, and the range
`α < 4 / 5` follows from the unit box count `mv_theorem10_17_primitive1129`. Statement byte
identical to `leaf_jutila_linnik_lemma8_1129`. No open step and no cited input. -/
theorem leaf_jutila_linnik_lemma8_1129_proved :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Σ r : ℕ, DirichletCharacter ℂ r) (α t₀ : ℝ), 0 ≤ α → α < 1 →
      ∀ G : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ G, (⟨z.1, z.2.1⟩ : Σ r : ℕ, DirichletCharacter ℂ r) = c ∧ 2 ≤ z.1 ∧
          z.2.1.IsPrimitive ∧ Lfun481 z.2.1 z.2.2 = 0 ∧ α ≤ z.2.2.re ∧ z.2.2.re ≤ 1 ∧
          |z.2.2.im - t₀| ≤ (1 - α) / 2) →
        (∑ z ∈ G, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * ((1 - α) * Real.log ((c.1 : ℝ) * (|t₀| + 1)) + 1) :=
  jutila_linnik_lemma8_of_unit_box1129 mv_theorem10_17_primitive1129

end

end LeanLab.LPZ2007

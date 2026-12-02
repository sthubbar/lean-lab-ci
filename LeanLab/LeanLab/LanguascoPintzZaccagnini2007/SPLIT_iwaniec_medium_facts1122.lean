import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_iwaniec_lemma9_circles1122

/-!
A split of two MEDIUM leaves of the Iwaniec chain into standard facts, each small enough for one
prover: `iwaniec_display14_15_1122` of `SPLIT_iwaniec_no_zero_open_strip481_steps` and
`iwaniec_centre_lower1122` of `SPLIT_iwaniec_display16_17_1122`. Source: H. Iwaniec, On zeros
of Dirichlet's L series, Invent. Math. 23, 1974, pages 102 and 103, read on the page images of
`papers/Iwaniec1974.pdf`.

Display (14) with (15) of page 102 comes from the 3-4-1 inequality, the comparison of the
principal character with `ζ`, and the bound `|ζ'/ζ (σ) + 1/(σ - 1)| < 3` of page 102. The bound at
the centre on page 103 comes from the Euler product, `|L(σ + it, ψ)| ≥ ζ(2σ)/ζ(σ)`, and the size
of `ζ` near one. The assemblies prove the exact parent statements.

The leaf `iwaniec_lemma9_numeric1122` is not split here: it needs a bound of
`Σ_{p ∣ q} p^(η - 1)` in terms of `η log d` and a power of `l`, which is a real number theoretic
estimate, and it is reclassed HARD in the notes.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

open MeasureTheory Filter

open scoped Topology

/-- The logarithmic derivative of a Dirichlet `L`-function at `re s > 1` is minus the `L`-series
of the twist of `Λ` by the character. -/
private lemma logDeriv_Lfun481_eq {q : ℕ} (hq0 : q ≠ 0) (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) :
    logDeriv (Lfun481 χ) s =
      - LSeries ((fun (n : ℕ) => χ (n : ZMod q)) * fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  haveI : NeZero q := ⟨hq0⟩
  have hfun : Lfun481 χ = DirichletCharacter.LFunction χ := by
    funext t
    simp only [Lfun481, dif_neg hq0]
  rw [hfun]
  simp only [logDeriv, Pi.div_apply]
  rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries _ hs,
    DirichletCharacter.LFunction_eq_LSeries _ hs,
    DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs]
  ring

/-- The pointwise inequality behind Iwaniec's 3-4-1 argument (page 102): one summand of
`3 L'/L(σ, χ₀) + 4 L'/L(σ + iγ, χ) + L'/L(σ + 2iγ, χ²)` has nonnegative real part, because
`3 + 4 cos θ + cos 2θ = 2 (1 + cos θ)² ≥ 0`. -/
private lemma three_four_one_summand_nonneg {q : ℕ} (χ : DirichletCharacter ℂ q) (σ γ : ℝ)
    (n : ℕ) :
    0 ≤ ((ArithmeticFunction.vonMangoldt n : ℂ) *
      (3 * ((1 : DirichletCharacter ℂ q) (n : ZMod q)) * (n : ℂ) ^ (-(σ : ℂ)) +
        4 * (χ (n : ZMod q)) *
          (n : ℂ) ^ (-((σ : ℂ) + (γ : ℂ) * Complex.I)) +
        (χ ^ 2) (n : ZMod q) *
          (n : ℂ) ^ (-((σ : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I)))).re := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    simp
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set r : ℝ := (n : ℝ) ^ (-σ) with hr
  set u : ℂ := (n : ℂ) ^ (-((γ : ℂ) * Complex.I)) with hu
  have hr0 : 0 ≤ r := by rw [hr]; exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hpow : (χ ^ 2) (n : ZMod q) = χ (n : ZMod q) ^ 2 := by
    rw [pow_two, pow_two, MulChar.coeToFun_mul, Pi.mul_apply]
  have e1 : (n : ℂ) ^ (-(σ : ℂ)) = (r : ℂ) := by
    rw [hr, (Complex.ofReal_natCast n).symm, (Complex.ofReal_neg σ).symm,
      Complex.ofReal_cpow (show (0 : ℝ) ≤ (n : ℝ) by positivity)]
  have e2 : (n : ℂ) ^ (-((σ : ℂ) + (γ : ℂ) * Complex.I)) = (r : ℂ) * u := by
    have hsplit : -((σ : ℂ) + (γ : ℂ) * Complex.I) = (-(σ : ℂ)) + (-((γ : ℂ) * Complex.I)) := by
      ring
    rw [hsplit, Complex.cpow_add _ _ hn0, e1, hu]
  have e3 : (n : ℂ) ^ (-((σ : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I)) = (r : ℂ) * u ^ 2 := by
    have hsplit : -((σ : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) =
        (-(σ : ℂ)) + (-((γ : ℂ) * Complex.I)) + (-((γ : ℂ) * Complex.I)) := by
      push_cast; ring
    rw [hsplit, Complex.cpow_add _ _ hn0, Complex.cpow_add _ _ hn0, e1, hu]
    ring
  by_cases hz : χ (n : ZMod q) = 0
  · have hnu : ¬ IsUnit (n : ZMod q) := MulChar.apply_eq_zero_iff.mp hz
    have hone0 : (1 : DirichletCharacter ℂ q) (n : ZMod q) = 0 := MulChar.map_nonunit _ hnu
    have hval : (ArithmeticFunction.vonMangoldt n : ℂ) *
        (3 * ((1 : DirichletCharacter ℂ q) (n : ZMod q)) * (n : ℂ) ^ (-(σ : ℂ)) +
          4 * (χ (n : ZMod q)) * (n : ℂ) ^ (-((σ : ℂ) + (γ : ℂ) * Complex.I)) +
          (χ ^ 2) (n : ZMod q) *
            (n : ℂ) ^ (-((σ : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I))) = 0 := by
      rw [e1, e2, e3, hpow, hz, hone0]
      ring
    rw [hval]
    simp
  · have hunit : IsUnit (n : ZMod q) := MulChar.apply_ne_zero_iff.mp hz
    have hone : (1 : DirichletCharacter ℂ q) (n : ZMod q) = 1 := MulChar.one_apply hunit
    set z : ℂ := χ (n : ZMod q) * u with hzdef
    have hval : (ArithmeticFunction.vonMangoldt n : ℂ) *
        (3 * ((1 : DirichletCharacter ℂ q) (n : ZMod q)) * (n : ℂ) ^ (-(σ : ℂ)) +
          4 * (χ (n : ZMod q)) * (n : ℂ) ^ (-((σ : ℂ) + (γ : ℂ) * Complex.I)) +
          (χ ^ 2) (n : ZMod q) *
            (n : ℂ) ^ (-((σ : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I)))
        = (ArithmeticFunction.vonMangoldt n : ℂ) * (r : ℂ) * (3 + 4 * z + z ^ 2) := by
      rw [e1, e2, e3, hpow, hone, hzdef]
      ring
    rw [hval]
    have hsplit : (ArithmeticFunction.vonMangoldt n : ℂ) * (r : ℂ) =
        ((ArithmeticFunction.vonMangoldt n * r : ℝ) : ℂ) := by push_cast; ring
    rw [hsplit, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.add_re]
    have h3 : (3 : ℂ).re = 3 := by norm_num
    have h4z : (4 * z).re = 4 * z.re := by
      rw [show (4 : ℂ) * z = ((4 : ℝ) : ℂ) * z by norm_num, Complex.mul_re]
      norm_num
    have hp : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
      rw [pow_two, Complex.mul_re]; ring
    rw [h3, h4z, hp]
    have hnorm : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
      have h1 : ‖z‖ ≤ 1 := by
        rw [hzdef, Complex.norm_mul]
        have h2 : ‖χ (n : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
        have h3 : ‖u‖ = 1 := by
          rw [hu, Complex.norm_natCast_cpow_of_pos hn]
          norm_num
        rw [h3, mul_one]; exact h2
      have h2 : Complex.normSq z ≤ 1 := by
        rw [Complex.normSq_eq_norm_sq]
        nlinarith [norm_nonneg z]
      rw [Complex.normSq_apply] at h2
      linarith
    have hmain : (0 : ℝ) ≤ 3 + 4 * z.re + (z.re ^ 2 - z.im ^ 2) := by
      nlinarith [sq_nonneg (1 + z.re)]
    have hL : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt n :=
      ArithmeticFunction.vonMangoldt_nonneg
    have : 0 ≤ ArithmeticFunction.vonMangoldt n * r := mul_nonneg hL hr0
    nlinarith

/-- LEAF: Iwaniec 1974 page 102, display (14), the 3-4-1 inequality for log derivatives.
Class: MEDIUM.
H. Iwaniec, On zeros of Dirichlet's L series, Invent. Math. 23, 1974, page 102, display (14):
for `σ > 1`, `3 Re L'/L (σ, χ₀) + 4 Re L'/L (σ + it, χ) + Re L'/L (σ + 2it, χ²) ≤ 0`, from
`-L'/L (s, χ) = Σ Λ(n) χ(n) n^(-s)` and `3 + 4 cos θ + cos 2θ ≥ 0`, the inequality of Mertens. -/
theorem iwaniec_341_logDeriv1122 (q : ℕ) (hq : 1 ≤ q) (χ : DirichletCharacter ℂ q)
    (σ γ : ℝ) (hσ : 1 < σ) :
    3 * (logDeriv (Lfun481 (1 : DirichletCharacter ℂ q)) (σ : ℂ)).re +
      4 * (logDeriv (Lfun481 χ) ((σ : ℂ) + (γ : ℂ) * Complex.I)).re +
      (logDeriv (Lfun481 (χ ^ 2)) ((σ : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I)).re ≤ 0 := by
  have hq0 : q ≠ 0 := by omega
  have hσr : (1 : ℝ) < ((σ : ℂ)).re := by simpa using hσ
  have hs1 : (1 : ℝ) < (((σ : ℂ) + (γ : ℂ) * Complex.I)).re := by
    rw [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]; norm_num
    simpa using hσ
  have hs2 : (1 : ℝ) < (((σ : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I)).re := by
    rw [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]; norm_num
    simpa using hσ
  set f1 : ℕ → ℂ := (fun n : ℕ => (1 : DirichletCharacter ℂ q) (n : ZMod q)) *
    fun n => (ArithmeticFunction.vonMangoldt n : ℂ) with hf1
  set f2 : ℕ → ℂ := (fun n : ℕ => χ (n : ZMod q)) *
    fun n => (ArithmeticFunction.vonMangoldt n : ℂ) with hf2
  set f3 : ℕ → ℂ := (fun n : ℕ => (χ ^ 2) (n : ZMod q)) *
    fun n => (ArithmeticFunction.vonMangoldt n : ℂ) with hf3
  have hlog1 := logDeriv_Lfun481_eq hq0 (1 : DirichletCharacter ℂ q) hσr
  have hlog2 := logDeriv_Lfun481_eq hq0 χ hs1
  have hlog3 := logDeriv_Lfun481_eq hq0 (χ ^ 2) hs2
  set A : ℂ := LSeries f1 (σ : ℂ) with hAdef
  set B : ℂ := LSeries f2 ((σ : ℂ) + (γ : ℂ) * Complex.I) with hBdef
  set C : ℂ := LSeries f3 ((σ : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) with hCdef
  rw [hlog1, hlog2, hlog3, Complex.neg_re, Complex.neg_re, Complex.neg_re]
  suffices hmain : 0 ≤ 3 * A.re + 4 * B.re + C.re by linarith
  have hsumA : LSeriesSummable f1 (σ : ℂ) := by
    rw [hf1]; exact DirichletCharacter.LSeriesSummable_twist_vonMangoldt _ hσr
  have hsumB : LSeriesSummable f2 ((σ : ℂ) + (γ : ℂ) * Complex.I) := by
    rw [hf2]; exact DirichletCharacter.LSeriesSummable_twist_vonMangoldt _ hs1
  have hsumC : LSeriesSummable f3 ((σ : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) := by
    rw [hf3]; exact DirichletCharacter.LSeriesSummable_twist_vonMangoldt _ hs2
  have hAs : HasSum (LSeries.term f1 (σ : ℂ)) A := by
    rw [hAdef]; exact hsumA.hasSum
  have hBs : HasSum (LSeries.term f2 ((σ : ℂ) + (γ : ℂ) * Complex.I)) B := by
    rw [hBdef]; exact hsumB.hasSum
  have hCs : HasSum (LSeries.term f3 ((σ : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I)) C := by
    rw [hCdef]; exact hsumC.hasSum
  set G : ℕ → ℂ := fun n => 3 * LSeries.term f1 (σ : ℂ) n +
    4 * LSeries.term f2 ((σ : ℂ) + (γ : ℂ) * Complex.I) n +
    LSeries.term f3 ((σ : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) n with hG
  have hGs : HasSum G (3 * A + 4 * B + C) := ((hAs.mul_left 3).add (hBs.mul_left 4)).add hCs
  set F : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) *
    (3 * ((1 : DirichletCharacter ℂ q) (n : ZMod q)) * (n : ℂ) ^ (-(σ : ℂ)) +
      4 * (χ (n : ZMod q)) *
        (n : ℂ) ^ (-((σ : ℂ) + (γ : ℂ) * Complex.I)) +
      (χ ^ 2) (n : ZMod q) *
        (n : ℂ) ^ (-((σ : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I))) with hF
  have hzero1 : f1 0 = 0 := by simp [hf1]
  have hzero2 : f2 0 = 0 := by simp [hf2]
  have hzero3 : f3 0 = 0 := by simp [hf3]
  have hkey : ∀ n, F n = G n := by
    intro n
    have e1 : LSeries.term f1 (σ : ℂ) n = f1 n * (n : ℂ) ^ (-(σ : ℂ)) :=
      LSeries.term_def₀ hzero1 _ n
    have e2 : LSeries.term f2 ((σ : ℂ) + (γ : ℂ) * Complex.I) n =
        f2 n * (n : ℂ) ^ (-((σ : ℂ) + (γ : ℂ) * Complex.I)) :=
      LSeries.term_def₀ hzero2 _ n
    have e3 : LSeries.term f3 ((σ : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) n =
        f3 n * (n : ℂ) ^ (-((σ : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I)) :=
      LSeries.term_def₀ hzero3 _ n
    simp only [hF, hG, e1, e2, e3]
    simp only [hf1, hf2, hf3, Pi.mul_apply]
    ring
  have hFeq : F = G := funext hkey
  have hsumF : Summable F := by
    rw [hFeq]
    exact ((hsumA.hasSum.summable.mul_left 3).add
      (hsumB.hasSum.summable.mul_left 4)).add hsumC.hasSum.summable
  have hval : (3 * A + 4 * B + C) = ∑' n, F n := by
    rw [hFeq, ← hGs.tsum_eq]
  have hre : (3 * A + 4 * B + C).re = ∑' n, (F n).re := by
    rw [hval]; exact Complex.re_tsum hsumF
  have hlin : (3 * A + 4 * B + C).re = 3 * A.re + 4 * B.re + C.re := by
    rw [Complex.add_re, Complex.add_re, Complex.mul_re, Complex.mul_re]
    norm_num
  rw [← hlin, hre]
  exact tsum_nonneg (fun n => three_four_one_summand_nonneg χ σ γ n)

/-- LEAF: Iwaniec 1974 page 102, the principal character against `ζ`, before display (15).
Class: MEDIUM.
H. Iwaniec, On zeros of Dirichlet's L series, Invent. Math. 23, 1974, page 102:
`L'/L (s, χ₀) - ζ'/ζ (s) = Σ_{p ∣ q} log p / (p^s - 1)`, which is nonnegative at real `σ > 1`;
so `ζ'/ζ (σ) ≤ L'/L (σ, χ₀)`. -/
theorem iwaniec_principal_ge_zeta1122 (q : ℕ) (hq : 1 ≤ q) (σ : ℝ) (hσ : 1 < σ) :
    (logDeriv riemannZeta (σ : ℂ)).re ≤
      (logDeriv (Lfun481 (1 : DirichletCharacter ℂ q)) (σ : ℂ)).re := by
  have hq0 : q ≠ 0 := by omega
  have hs : (1 : ℝ) < ((σ : ℂ)).re := by simpa using hσ
  have hχ := logDeriv_Lfun481_eq hq0 (1 : DirichletCharacter ℂ q) hs
  have hζ : logDeriv riemannZeta (σ : ℂ) =
      - LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) := by
    have h := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
    have h' : deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ) =
        - LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) := by
      rw [h]; ring
    simpa only [logDeriv, Pi.div_apply] using h'
  set f : ℕ → ℂ := (fun (n : ℕ) => (1 : DirichletCharacter ℂ q) (n : ZMod q)) *
    fun n => (ArithmeticFunction.vonMangoldt n : ℂ) with hf_def
  set g : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) with hg_def
  rw [hζ]
  have hχ' : logDeriv (Lfun481 (1 : DirichletCharacter ℂ q)) (σ : ℂ) = - LSeries f (σ : ℂ) := hχ
  rw [hχ', Complex.neg_re, Complex.neg_re]
  suffices h : (LSeries f (σ : ℂ)).re ≤ (LSeries g (σ : ℂ)).re by linarith
  have hfs : LSeriesSummable f (σ : ℂ) := by
    rw [hf_def]
    exact DirichletCharacter.LSeriesSummable_twist_vonMangoldt (1 : DirichletCharacter ℂ q) hs
  have hgs : LSeriesSummable g (σ : ℂ) := by
    rw [hg_def]
    exact ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  simp only [LSeries]
  rw [Complex.re_tsum hfs, Complex.re_tsum hgs]
  refine Summable.tsum_le_tsum (fun n => ?_) (Complex.reCLM.summable hfs)
    (Complex.reCLM.summable hgs)
  rcases Nat.eq_zero_or_pos n with h0 | hnpos
  · simp [h0, LSeries.term_zero]
  · have hn0 : n ≠ 0 := by omega
    have hg0 : g 0 = 0 := by simp [hg_def]
    have hf0 : f 0 = 0 := by simp [hf_def, hg0]
    rw [LSeries.term_def₀ hf0, LSeries.term_def₀ hg0]
    have hnpos' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
    have hpow : (n : ℂ) ^ (-(σ : ℂ)) = ↑((n : ℝ) ^ (-σ)) := by
      rw [(Complex.ofReal_natCast n).symm, (Complex.ofReal_neg σ).symm,
        Complex.ofReal_cpow (show (0 : ℝ) ≤ (n : ℝ) by positivity)]
    rw [hpow]
    by_cases hunit : IsUnit (n : ZMod q)
    · have hone : (1 : DirichletCharacter ℂ q) (n : ZMod q) = 1 := MulChar.one_apply hunit
      have hfg : f n = g n := by simp [hf_def, hg_def, hone]
      rw [hfg]
    · have hzero : (1 : DirichletCharacter ℂ q) (n : ZMod q) = 0 := MulChar.map_nonunit _ hunit
      have hfz : f n = 0 := by simp [hf_def, hzero]
      rw [hfz, zero_mul, Complex.zero_re]
      have hgz : g n * ↑((n : ℝ) ^ (-σ)) = ↑(ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)) := by
        rw [hg_def]
        simp only [Complex.ofReal_mul]
      rw [hgz, Complex.ofReal_re]
      exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)

private theorem lpz_zeta_ofReal_tsum (σ : ℝ) (hσ : 1 < σ) :
    riemannZeta (σ : ℂ) = ((∑' n : ℕ, 1 / (n + 1 : ℝ) ^ σ : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum, zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hσ)]
  congr 1 with n
  rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (by positivity)]
  norm_cast

private theorem lpz_zeta_ge_inv (σ : ℝ) (hσ : 1 < σ) :
    1 / (σ - 1) ≤ ∑' n : ℕ, 1 / (n + 1 : ℝ) ^ σ := by
  have hs1 : (0 : ℝ) < σ - 1 := by linarith
  have hnn : ∀ n : ℕ, 0 ≤ 1 / (n + 1 : ℝ) ^ σ := fun n => by positivity
  have hsummable : Summable (fun n : ℕ => 1 / (n + 1 : ℝ) ^ σ) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hσ)
    refine h.congr (fun n => ?_)
    push_cast
    rw [one_div]
  have hanti : ∀ N : ℕ, AntitoneOn (fun x : ℝ => x ^ (-σ)) (Set.Icc 1 (1 + (N : ℝ))) := by
    intro N x hx y hy hxy
    simp only [Set.mem_Icc] at hx hy
    have hx0 : (0 : ℝ) < x := by linarith [hx.1]
    have hy0 : (0 : ℝ) < y := by linarith [hy.1]
    show y ^ (-σ) ≤ x ^ (-σ)
    rw [Real.rpow_neg hx0.le, Real.rpow_neg hy0.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx0 σ) (Real.rpow_le_rpow hx0.le hxy (by linarith))
  have hpoint : ∀ N : ℕ, ∫ x in (1 : ℝ)..(1 + (N : ℝ)), x ^ (-σ) ≤
      ∑ i ∈ Finset.range N, 1 / (i + 1 : ℝ) ^ σ := by
    intro N
    have h1 := AntitoneOn.integral_le_sum (hanti N)
    have h2 : ∑ i ∈ Finset.range N, ((1 : ℝ) + i) ^ (-σ) =
        ∑ i ∈ Finset.range N, 1 / (i + 1 : ℝ) ^ σ := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [show ((1 : ℝ) + i) = (i + 1 : ℝ) by ring, Real.rpow_neg (by positivity), one_div]
    rw [h2] at h1
    exact h1
  have hInt : ∀ N : ℕ, ∫ x in (1 : ℝ)..(1 + (N : ℝ)), x ^ (-σ) =
      (1 - (1 + (N : ℝ)) ^ (1 - σ)) / (σ - 1) := by
    intro N
    have hne1 : -σ ≠ (-1 : ℝ) := by linarith
    have hne2 : (0:ℝ) ∉ Set.uIcc (1:ℝ) (1 + (N:ℝ)) := by
      intro h
      rw [Set.mem_uIcc] at h
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact absurd ha (by norm_num)
      · have hN : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
        linarith
    rw [integral_rpow (Or.inr ⟨hne1, hne2⟩)]
    have h1 : -σ + 1 = 1 - σ := by ring
    rw [h1, Real.one_rpow]
    rw [div_eq_div_iff (by linarith : (1 - σ) ≠ 0) (by linarith : (σ - 1) ≠ 0)]
    ring
  have hb : Tendsto (fun N : ℕ => (1 + (N : ℝ)) ^ (1 - σ)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun N : ℕ => (1 + (N : ℝ))) atTop atTop :=
      by simpa [add_comm] using (tendsto_atTop_add_const_right (Filter.atTop) (1:ℝ) tendsto_natCast_atTop_atTop)
    have h3 : Tendsto (fun x : ℝ => x ^ (-(σ - 1))) atTop (𝓝 0) := tendsto_rpow_neg_atTop hs1
    refine (h3.comp h2).congr (fun N => ?_)
    simp only [Function.comp_apply]
    congr 1
    ring
  have hlim : Tendsto (fun N : ℕ => (1 - (1 + (N:ℝ)) ^ (1 - σ)) / (σ - 1)) atTop
      (𝓝 (1 / (σ - 1))) := by
    have hsub : Tendsto (fun N : ℕ => 1 - (1 + (N:ℝ)) ^ (1 - σ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hb
    simpa using hsub.div_const (σ - 1)
  have htend1 : Tendsto (fun N : ℕ => ∫ x in (1 : ℝ)..(1 + (N : ℝ)), x ^ (-σ)) atTop
      (𝓝 (1 / (σ - 1))) :=
    Tendsto.congr' (Eventually.of_forall (fun N => (hInt N).symm)) hlim
  have htend2 : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, 1 / (i + 1 : ℝ) ^ σ) atTop
      (𝓝 (∑' n : ℕ, 1 / (n + 1 : ℝ) ^ σ)) := hsummable.hasSum.tendsto_sum_nat
  exact le_of_tendsto_of_tendsto htend1 htend2 (Eventually.of_forall hpoint)

private theorem lpz_logMul_one_eq (n : ℕ) :
    LSeries.logMul (1 : ℕ → ℂ) n = Complex.log (n : ℂ) := by
  rw [LSeries.logMul]; simp

private theorem lpz_LSeries_log_one (σ : ℝ) :
    LSeries (LSeries.logMul (1 : ℕ → ℂ)) (σ : ℂ) =
      ((∑' n : ℕ, Real.log n / (n : ℝ) ^ σ : ℝ) : ℂ) := by
  rw [LSeries, Complex.ofReal_tsum]
  refine tsum_congr (fun n => ?_)
  rcases eq_or_ne n 0 with h0 | hn
  · subst h0; simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, lpz_logMul_one_eq]
    have h1 : Complex.log (n : ℂ) = ((Real.log n : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast n, Complex.ofReal_log (Nat.cast_nonneg n)]
    have h2 : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast n, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    simp only [h1, h2, ← Complex.ofReal_div, Complex.reCLM_apply, Complex.ofReal_re]

private theorem lpz_deriv_zeta (σ : ℝ) (hσ : 1 < σ) :
    deriv riemannZeta (σ : ℂ) = -(((∑' n : ℕ, Real.log n / (n : ℝ) ^ σ : ℝ)) : ℂ) := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have hderiveq : deriv (LSeries (1 : ℕ → ℂ)) (σ : ℂ) = deriv riemannZeta (σ : ℂ) := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds hs] with z hz
    exact LSeries_one_eq_riemannZeta hz
  have hab : LSeries.abscissaOfAbsConv (1 : ℕ → ℂ) < (σ : ℂ).re := by
    rw [LSeries.abscissaOfAbsConv_one]
    have h : ((1:ℝ) : EReal) < ((σ:ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr hσ
    simpa using h
  rw [← hderiveq, LSeries_deriv hab, lpz_LSeries_log_one]

private theorem lpz_log_tsum_bound (σ : ℝ) (hσ : 1 < σ) :
    (∑' n : ℕ, Real.log n / (n : ℝ) ^ σ) ≤ 1 / (σ - 1) ^ (2:ℕ) + 1.1 := by
  have hs1 : (0 : ℝ) < σ - 1 := by linarith
  have hsummable : Summable (fun n : ℕ => Real.log n / (n : ℝ) ^ σ) := by
    have ha : (0:ℝ) < (σ - 1) / 2 := by linarith
    have hp : (1:ℝ) < (σ + 1) / 2 := by linarith
    have hb : Summable (fun n : ℕ => ((n:ℝ) ^ ((σ + 1)/2))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr hp
    have hb2 : Summable (fun n : ℕ => (2/(σ-1)) * ((n:ℝ) ^ ((σ + 1)/2))⁻¹) :=
      hb.mul_left _
    refine Summable.of_nonneg_of_le (fun n => div_nonneg (Real.log_natCast_nonneg n) (by positivity)) (fun n => ?_) hb2
    rcases eq_or_ne n 0 with h0 | hn
    · subst h0
      have hp0 : ((σ + 1)/2 : ℝ) ≠ 0 := by positivity
      simp [Real.zero_rpow hp0]
    · have hn0 : (0:ℝ) < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hlog : Real.log (n:ℝ) ≤ (n:ℝ) ^ ((σ-1)/2) / ((σ-1)/2) :=
        Real.log_le_rpow_div hn0.le ha
      have hden : 0 < (n:ℝ) ^ σ := Real.rpow_pos_of_pos hn0 σ
      have hAB : (n:ℝ) ^ ((σ-1)/2) / (n:ℝ)^σ = ((n:ℝ) ^ ((σ+1)/2))⁻¹ := by
        rw [← Real.rpow_sub hn0, show (σ-1)/2 - σ = -((σ+1)/2) by ring, Real.rpow_neg hn0.le]
      calc Real.log (n:ℝ) / (n:ℝ) ^ σ
          ≤ ((n:ℝ) ^ ((σ-1)/2) / ((σ-1)/2)) / (n:ℝ)^σ :=
            div_le_div_of_nonneg_right hlog hden.le
        _ = ((n:ℝ) ^ ((σ-1)/2) / (n:ℝ)^σ) / ((σ-1)/2) := by
            field_simp
        _ = ((n:ℝ) ^ ((σ+1)/2))⁻¹ / ((σ-1)/2) := by rw [hAB]
        _ = (2/(σ-1)) * ((n:ℝ) ^ ((σ+1)/2))⁻¹ := by
            field_simp

  have hIntval : ∫ x in Set.Ioi (1 : ℝ), Real.log x * x ^ (-σ) = 1 / (σ - 1) ^ (2:ℕ) := by
    have hsub := integral_comp_log_Ioi (g := fun y : ℝ => y * Real.exp (-(σ - 1) * y)) (a := 1)
      (by norm_num)
    have h1 : ∫ x in Set.Ioi (1 : ℝ), Real.log x * x ^ (-σ) =
        ∫ x in Set.Ioi (1 : ℝ), x⁻¹ • (Real.log x * Real.exp (-(σ - 1) * Real.log x)) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
      rw [Set.mem_Ioi] at hx
      have hx0 : (0 : ℝ) < x := by linarith
      have e1 : Real.exp (-(σ - 1) * Real.log x) = x ^ (-(σ - 1)) := by
        rw [Real.rpow_def_of_pos hx0]; ring_nf
      rw [e1, smul_eq_mul]
      have key : x ^ (-1 : ℝ) * x ^ (-(σ - 1)) = x ^ (-σ) := by
        rw [← Real.rpow_add hx0]
        congr 1
        ring
      rw [← key, ← Real.rpow_neg_one]
      ring
    have h3 : ∫ y : ℝ in Set.Ioi 0, y * Real.exp (-(σ - 1) * y) =
        ∫ t : ℝ in Set.Ioi 0, t ^ ((2 : ℝ) - 1) * Real.exp (-((σ - 1) * t)) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
      have e : ((2 : ℝ) - 1) = 1 := by norm_num
      rw [e, Real.rpow_one]
      ring_nf
    have h2 : ∫ t : ℝ in Set.Ioi 0, t ^ ((2 : ℝ) - 1) * Real.exp (-((σ - 1) * t)) =
        1 / (σ - 1) ^ (2:ℕ) := by
      have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := σ - 1) (by norm_num) hs1
      rw [Real.Gamma_two, mul_one] at h
      rw [h]
      have e : (1 / (σ - 1)) ^ (2:ℝ) = (1 / (σ - 1)) ^ (2:ℕ) := Real.rpow_natCast _ 2
      rw [e, div_pow, one_pow]
    rw [h1, hsub, Real.log_one]
    exact h3.trans h2
  have hanti : ∀ a : ℕ, AntitoneOn (fun t : ℝ => Real.log t * t ^ (-σ)) (Set.Icc 3 (3 + (a : ℝ))) := by
    intro a
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · refine ContinuousOn.mul ?_ ?_
      · refine Real.continuousOn_log.mono ?_
        intro x hx
        simp only [Set.mem_Icc] at hx
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro h
        linarith [hx.1]
      · refine ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl ?_)
        simp only [Set.mem_Icc] at hx
        exact (by linarith [hx.1] : (0:ℝ) < x).ne'
    · refine DifferentiableOn.mul ?_ ?_
      · refine DifferentiableOn.log ?_ (fun x hx => ?_)
        · fun_prop
        · rw [interior_Icc] at hx; linarith [hx.1]
      · refine DifferentiableOn.rpow_const differentiableOn_id (fun x hx => Or.inl ?_)
        rw [interior_Icc] at hx; linarith [hx.1]
    · intro x hx
      have hx3 : 3 < x := by
        rw [interior_Icc] at hx; linarith [hx.1]
      have hx0 : (0 : ℝ) < x := by linarith
      have hderiv : HasDerivAt (fun t : ℝ => Real.log t * t ^ (-σ))
          (1 / x * x ^ (-σ) + Real.log x * (-σ * x ^ (-σ - 1))) x := by
        have h1 : HasDerivAt (fun t : ℝ => Real.log t) (1 / x) x := by
          simpa [one_div] using Real.hasDerivAt_log hx0.ne'
        have h2 : HasDerivAt (fun t : ℝ => t ^ (-σ)) (-σ * x ^ (-σ - 1)) x := by
          simpa using Real.hasDerivAt_rpow_const (x := x) (p := -σ) (Or.inl hx0.ne')
        have hmul := h1.mul h2
        convert hmul using 1
      rw [hderiv.deriv]
      have hl3 : 1 < Real.log x := by
        rw [Real.lt_log_iff_exp_lt hx0]
        calc Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
          _ < 3 := by norm_num
          _ < x := hx3
      have hpos : 0 < x ^ (-σ - 1) := Real.rpow_pos_of_pos hx0 _
      have hfac : 1 / x * x ^ (-σ) + Real.log x * (-σ * x ^ (-σ - 1)) =
          x ^ (-σ - 1) * (1 - σ * Real.log x) := by
        rw [show (1 / x : ℝ) = x ^ (-1 : ℝ) by rw [one_div, Real.rpow_neg_one]]
        rw [← Real.rpow_add hx0]
        rw [show (-1:ℝ) + -σ = -σ - 1 by ring]
        ring
      rw [hfac]
      have : 1 - σ * Real.log x < 0 := by nlinarith
      nlinarith
  have hlog2le : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
  have hlog3le : Real.log 3 ≤ 1.5 := by
    have h34 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; ring
    rw [h4] at h34; nlinarith
  have hg2 : Real.log 2 / (2 : ℝ) ^ σ ≤ 0.4 := by
    have h2 : (2 : ℝ) ^ σ ≥ 2 := by
      calc (2:ℝ) ^ σ ≥ (2:ℝ) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ.le
        _ = 2 := Real.rpow_one 2
    have hpos : 0 < (2 : ℝ) ^ σ := by positivity
    rw [div_le_iff₀ hpos]; nlinarith
  have hg3 : Real.log 3 / (3 : ℝ) ^ σ ≤ 0.5 := by
    have h3 : (3 : ℝ) ^ σ ≥ 3 := by
      calc (3:ℝ) ^ σ ≥ (3:ℝ) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ.le
        _ = 3 := Real.rpow_one 3
    have hpos : 0 < (3 : ℝ) ^ σ := by positivity
    rw [div_le_iff₀ hpos]; nlinarith
  have hsmall : ∑ n ∈ Finset.range 4, Real.log n / (n : ℝ) ^ σ ≤ 0.9 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_empty, zero_add]
    have h0 : Real.log (↑(0:ℕ) : ℝ) / (↑(0:ℕ) : ℝ) ^ σ = 0 := by simp
    have h1 : Real.log (↑(1:ℕ) : ℝ) / (↑(1:ℕ) : ℝ) ^ σ = 0 := by simp
    rw [h0, h1]
    linarith [hg2, hg3]
  have hnonneg : ∀ n : ℕ, 0 ≤ Real.log n / (n : ℝ) ^ σ := fun n =>
    div_nonneg (Real.log_natCast_nonneg n) (by positivity)
  have htail : ∀ N : ℕ, ∑ i ∈ Finset.range N, Real.log (((4 + i : ℕ)) : ℝ) / (((4 + i : ℕ)) : ℝ) ^ σ ≤
      1 / (σ - 1) ^ (2:ℕ) := by
    intro N
    have hstep := AntitoneOn.sum_le_integral (x₀ := 3) (a := N) (hanti N)
    have hcongr : ∑ i ∈ Finset.range N, (fun t : ℝ => Real.log t * t ^ (-σ))
        (3 + ((i : ℕ) + 1 : ℕ)) =
        ∑ i ∈ Finset.range N, Real.log (((4 + i : ℕ)) : ℝ) / (((4 + i : ℕ)) : ℝ) ^ σ := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have e1 : (3 + ((i : ℕ) + 1 : ℕ) : ℝ) = ((4 + i : ℕ) : ℝ) := by push_cast; ring
      rw [e1]
      dsimp only
      rw [Real.rpow_neg (Nat.cast_nonneg (4 + i)), div_eq_mul_inv]
    rw [hcongr] at hstep
    have hint : IntegrableOn (fun x : ℝ => Real.log x * x ^ (-σ)) (Set.Ioi (1:ℝ)) := by
      by_contra hcon
      rw [MeasureTheory.integral_undef hcon] at hIntval
      have hpos : (0:ℝ) < 1 / (σ - 1) ^ (2:ℕ) := by positivity
      linarith
    have hmono : ∫ x in (3 : ℝ)..(3 + (N : ℝ)), Real.log x * x ^ (-σ) ≤
        ∫ x in Set.Ioi (1 : ℝ), Real.log x * x ^ (-σ) := by
      have hsub : Set.Ioc (3:ℝ) (3 + (N:ℝ)) ⊆ Set.Ioi (1:ℝ) := by
        intro x hx
        simp only [Set.mem_Ioc, Set.mem_Ioi] at hx ⊢
        linarith [hx.1]
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (1:ℝ))] (fun x : ℝ => Real.log x * x ^ (-σ)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        rw [Set.mem_Ioi] at hx
        have hx0 : (0:ℝ) < x := by linarith
        exact mul_nonneg (Real.log_nonneg (by linarith)) (Real.rpow_nonneg hx0.le _)
      have h2 := setIntegral_mono_set (s := Set.Ioc (3:ℝ) (3 + (N:ℝ))) (t := Set.Ioi (1:ℝ))
        (f := fun x : ℝ => Real.log x * x ^ (-σ)) hint hnn (Filter.Eventually.of_forall hsub)
      rw [intervalIntegral.integral_of_le (by have h : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N; linarith)]
      exact h2
    linarith [hstep, hmono, hIntval]
  have hpoint : ∀ N : ℕ, ∑ n ∈ Finset.range N, Real.log n / (n : ℝ) ^ σ ≤
      1 / (σ - 1) ^ (2:ℕ) + 1.1 := by
    intro N
    have hsplit : ∑ n ∈ Finset.range (4 + N), Real.log n / (n : ℝ) ^ σ =
        (∑ n ∈ Finset.range 4, Real.log n / (n : ℝ) ^ σ) +
        ∑ i ∈ Finset.range N, Real.log (((4 + i : ℕ)) : ℝ) / (((4 + i : ℕ)) : ℝ) ^ σ :=
      Finset.sum_range_add (fun n => Real.log n / (n : ℝ) ^ σ) 4 N
    have hsub : ∑ n ∈ Finset.range N, Real.log n / (n : ℝ) ^ σ ≤
        ∑ n ∈ Finset.range (4 + N), Real.log n / (n : ℝ) ^ σ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hnonneg i)
      intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    have := htail N
    linarith
  have htend : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, Real.log n / (n : ℝ) ^ σ) atTop
      (𝓝 (∑' n : ℕ, Real.log n / (n : ℝ) ^ σ)) := hsummable.hasSum.tendsto_sum_nat
  exact le_of_tendsto htend (Eventually.of_forall hpoint)


private theorem lpz_zeta_logDeriv_bound (σ : ℝ) (hσ : 1 < σ) :
    -(logDeriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + 3 := by
  have hs1 : (0 : ℝ) < σ - 1 := by linarith
  set Z : ℝ := ∑' n : ℕ, 1 / (n + 1 : ℝ) ^ σ with hZ
  set T : ℝ := ∑' n : ℕ, Real.log n / (n : ℝ) ^ σ with hT
  have hZlow : 1 / (σ - 1) ≤ Z := by rw [hZ]; exact lpz_zeta_ge_inv σ hσ
  have hTup : T ≤ 1 / (σ - 1) ^ (2:ℕ) + 1.1 := by rw [hT]; exact lpz_log_tsum_bound σ hσ
  have hZpos : 0 < Z := lt_of_lt_of_le (by positivity) hZlow
  have hzeta : riemannZeta (σ : ℂ) = ((Z : ℝ) : ℂ) := by
    rw [hZ]; exact lpz_zeta_ofReal_tsum σ hσ
  have hderiv : deriv riemannZeta (σ : ℂ) = -((T : ℝ) : ℂ) := by
    rw [hT]; exact lpz_deriv_zeta σ hσ
  have hmain : -(logDeriv riemannZeta (σ : ℂ)).re = T / Z := by
    have e : logDeriv riemannZeta (σ : ℂ) = -((T : ℂ) / (Z : ℂ)) := by
      rw [logDeriv_apply, hzeta, hderiv, neg_div]
    rw [e]
    simp only [Complex.neg_re, neg_neg, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hmain]
  have hZone : 1 ≤ Z := by
    rw [hZ]
    have hsummable : Summable (fun n : ℕ => 1 / (n + 1 : ℝ) ^ σ) := by
      have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hσ)
      refine h.congr (fun n => ?_)
      push_cast
      rw [one_div]
    have h1 : ∑ n ∈ Finset.range 1, 1 / (n + 1 : ℝ) ^ σ ≤
        ∑' n : ℕ, 1 / (n + 1 : ℝ) ^ σ :=
      Summable.sum_le_tsum (Finset.range 1) (fun i _ => by positivity) hsummable
    simpa using h1
  have hTZ : T ≤ Z * (1 / (σ - 1) + 3) := by
    have hZnn : (0:ℝ) ≤ 1 / (σ - 1) := by positivity
    have h1 : (1 / (σ - 1)) * (1 / (σ - 1)) ≤ Z * (1 / (σ - 1)) :=
      mul_le_mul_of_nonneg_right hZlow hZnn
    have e1 : (1 / (σ - 1)) * (1 / (σ - 1)) = 1 / (σ - 1) ^ (2:ℕ) := by
      field_simp
    have h2 : (3:ℝ) ≤ 3 * Z := by linarith
    have e2 : Z * (1 / (σ - 1) + 3) = Z * (1 / (σ - 1)) + 3 * Z := by ring
    nlinarith [h1, e1, h2, e2, hTup]
  rw [div_le_iff₀ hZpos]
  linarith [hTZ]


/-- LEAF: Iwaniec 1974 page 102, the bound `|ζ'/ζ (s) + 1/(s - 1)| < 3` before display (15), at real `σ > 1`.
Class: MEDIUM.
H. Iwaniec, On zeros of Dirichlet's L series, Invent. Math. 23, 1974, page 102: for real
`σ > 1`, `-ζ'/ζ (σ) ≤ 1/(σ - 1) + 3`. -/
theorem iwaniec_zeta_logDeriv_bound1122 (σ : ℝ) (hσ : 1 < σ) :
    -(logDeriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + 3 := by
  exact lpz_zeta_logDeriv_bound σ hσ

/-- `↑p ^ (-(2σ)) = (↑p ^ (-σ)) ^ 2` for a positive natural `p`. -/
private lemma cpow_neg_two_mul (p : ℕ) (hp : 0 < p) (σ : ℝ) :
    (p : ℂ) ^ (-((((2 * σ : ℝ)) : ℂ))) = ((p : ℂ) ^ (-(σ : ℂ))) ^ 2 := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hp)
  have h1 : -((((2 * σ : ℝ)) : ℂ)) = (-(σ : ℂ)) + (-(σ : ℂ)) := by push_cast; ring
  rw [h1, Complex.cpow_add _ _ hp0, pow_two]

/-- The real power of a positive natural number, read in `ℂ`. -/
private lemma cpow_neg_eq_ofReal (p : ℕ) (hp : 0 < p) (σ : ℝ) :
    (p : ℂ) ^ (-(σ : ℂ)) = ((p : ℝ) ^ (-σ) : ℝ) := by
  rw [(Complex.ofReal_natCast p).symm, (Complex.ofReal_neg σ).symm,
    Complex.ofReal_cpow (show (0 : ℝ) ≤ (p : ℝ) by positivity)]

/-- One Euler factor: `(1 - p^(-2σ))⁻¹ / (1 - p^(-σ))⁻¹ = (1 + p^(-σ))⁻¹`. -/
private lemma euler_factor_ratio (p : ℕ) (hp : p.Prime) (σ : ℝ) (hσ : 0 < σ) :
    (1 - (p : ℂ) ^ (-((((2 * σ : ℝ)) : ℂ))))⁻¹ / (1 - (p : ℂ) ^ (-(σ : ℂ)))⁻¹
      = ((1 + (p : ℝ) ^ (-σ))⁻¹ : ℝ) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  set r : ℝ := (p : ℝ) ^ (-σ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hp0 _
  have hp2 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hsneg : -σ < 0 := by linarith
  have hr1 : r < 1 := by
    rw [hr]
    exact (Real.rpow_lt_one_iff (le_of_lt hp0)).mpr (Or.inr (Or.inl ⟨hp2, hsneg⟩))
  have hsq : (p : ℂ) ^ (-((((2 * σ : ℝ)) : ℂ))) = ((r : ℂ)) ^ 2 := by
    rw [cpow_neg_two_mul p hp.pos σ, cpow_neg_eq_ofReal p hp.pos σ]
  have hx : (p : ℂ) ^ (-(σ : ℂ)) = ((r : ℝ) : ℂ) := cpow_neg_eq_ofReal p hp.pos σ
  have hne1 : (1 : ℂ) - ((r : ℝ) : ℂ) ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    have h' : r = 1 := by exact_mod_cast h.symm
    linarith
  have hne2 : (1 : ℂ) + ((r : ℝ) : ℂ) ≠ 0 := by
    intro h
    have h' : ((r : ℝ) : ℂ) = -1 := by linear_combination h
    have h'' : r = -1 := by exact_mod_cast h'
    linarith
  rw [hsq, hx]
  have hgoal : (1 - ((r : ℝ) : ℂ) ^ 2)⁻¹ / (1 - ((r : ℝ) : ℂ))⁻¹ = (1 + ((r : ℝ) : ℂ))⁻¹ := by
    rw [show (1 : ℂ) - ((r : ℝ) : ℂ) ^ 2 = (1 - ((r : ℝ) : ℂ)) * (1 + ((r : ℝ) : ℂ)) by ring]
    field_simp
  rw [hgoal, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one]

/-- One Euler factor of the comparison: `(1 + p^(-σ))⁻¹ ≤ ‖(1 - ψ(p) p^(-s))⁻¹‖`. -/
private lemma euler_factor_le (q : ℕ) (ψ : DirichletCharacter ℂ q) (σ : ℝ) (s : ℂ)
    (hsre : s.re = σ) (hσ : 0 < σ) (p : ℕ) (hp : p.Prime) :
    ((1 + (p : ℝ) ^ (-σ))⁻¹ : ℝ) ≤ ‖(1 - ψ (p : ZMod q) * (p : ℂ) ^ (-s))⁻¹‖ := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpow : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-σ) := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos]
    congr 1
    rw [Complex.neg_re, hsre]
  have hψ : ‖ψ (p : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
  have hw : ‖ψ (p : ZMod q) * (p : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (-σ) := by
    rw [Complex.norm_mul, hpow]
    calc ‖ψ (p : ZMod q)‖ * (p : ℝ) ^ (-σ) ≤ 1 * (p : ℝ) ^ (-σ) := by
          gcongr
      _ = (p : ℝ) ^ (-σ) := one_mul _
  have hlt : (p : ℝ) ^ (-σ) < 1 := by
    have hp2 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    exact (Real.rpow_lt_one_iff (le_of_lt hp0)).mpr (Or.inr (Or.inl ⟨hp2, by linarith⟩))
  have hsub : ‖1 - ψ (p : ZMod q) * (p : ℂ) ^ (-s)‖ ≤ 1 + (p : ℝ) ^ (-σ) := by
    calc ‖(1 : ℂ) - ψ (p : ZMod q) * (p : ℂ) ^ (-s)‖
        ≤ ‖(1 : ℂ)‖ + ‖ψ (p : ZMod q) * (p : ℂ) ^ (-s)‖ := norm_sub_le _ _
      _ ≤ 1 + (p : ℝ) ^ (-σ) := by rw [norm_one]; linarith
  have hposn : 0 < ‖1 - ψ (p : ZMod q) * (p : ℂ) ^ (-s)‖ := by
    have h1 : ‖ψ (p : ZMod q) * (p : ℂ) ^ (-s)‖ < 1 := lt_of_le_of_lt hw hlt
    have h2 : (0 : ℝ) < 1 - ‖ψ (p : ZMod q) * (p : ℂ) ^ (-s)‖ := by linarith
    have h3 := norm_sub_norm_le (1 : ℂ) (ψ (p : ZMod q) * (p : ℂ) ^ (-s))
    rw [norm_one] at h3
    linarith
  have hreal : ((1 + (p : ℂ) ^ (-(σ : ℂ))) : ℂ) = ((1 + (p : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    rw [cpow_neg_eq_ofReal p hp.pos σ]; push_cast; ring
  have hpos2 : (0 : ℝ) < 1 + (p : ℝ) ^ (-σ) := by positivity
  have hnorm1 : ‖(1 : ℂ) + (p : ℂ) ^ (-(σ : ℂ))‖ = 1 + (p : ℝ) ^ (-σ) := by
    rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos2]
  have hR : ‖(1 - ψ (p : ZMod q) * (p : ℂ) ^ (-s))⁻¹‖ =
      (‖(1 : ℂ) - ψ (p : ZMod q) * (p : ℂ) ^ (-s)‖)⁻¹ := norm_inv _
  have hL : ((1 + (p : ℝ) ^ (-σ))⁻¹ : ℝ) = (‖(1 : ℂ) + (p : ℂ) ^ (-(σ : ℂ))‖)⁻¹ := by
    rw [hnorm1]
  rw [hR]
  simpa only [one_div] using one_div_le_one_div_of_le hposn hsub

/-- The Riemann zeta values at real arguments above one are positive reals, in `ℂ`. -/
private lemma zeta_real_nonneg {u : ℝ} (hu : 1 < u) : 0 ≤ (riemannZeta (u : ℂ)).re := by
  have hZ : riemannZeta (u : ℂ) = ((∑' n : ℕ, 1 / (n + 1 : ℝ) ^ u : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum, zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hu)]
    congr 1 with n
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (by positivity)]
    norm_cast
  rw [hZ, Complex.ofReal_re]
  exact tsum_nonneg (fun n => by positivity)

/-- LEAF: Iwaniec 1974 page 103, the Euler product bound before display (16).
Class: MEDIUM.
H. Iwaniec, On zeros of Dirichlet's L series, Invent. Math. 23, 1974, page 103:
`|L(s₀, χ)|⁻¹ ≤ Σ |μ(n)| n^(-σ₀) = ζ(σ₀)/ζ(2σ₀)`, from the Euler product; stated as
`ζ(2σ)/ζ(σ) ≤ |L(σ + it, ψ)|` for every character and `σ > 1`. -/
theorem iwaniec_euler_lower1122 (q : ℕ) (hq : 1 ≤ q) (ψ : DirichletCharacter ℂ q)
    (σ t : ℝ) (hσ : 1 < σ) :
    ‖riemannZeta ((2 * σ : ℝ) : ℂ)‖ / ‖riemannZeta (σ : ℂ)‖ ≤
      ‖Lfun481 ψ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
  have hq0 : q ≠ 0 := by omega
  have hσ0 : 0 < σ := by linarith
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hsdef
  have hsre : s.re = σ := by simp [hsdef]
  have hs1 : (1 : ℝ) < s.re := by rw [hsre]; exact hσ
  have hL := DirichletCharacter.LSeries_eulerProduct ψ hs1
  have hLval : LSeries (fun n => ψ (n : ZMod q)) s = Lfun481 ψ s := by
    haveI : NeZero q := ⟨hq0⟩
    rw [Lfun481, dif_neg hq0]
    exact (DirichletCharacter.LFunction_eq_LSeries ψ hs1).symm
  have hLnorm : Filter.Tendsto
      (fun n => ‖∏ p ∈ Nat.primesBelow n, (1 - ψ (p : ZMod q) * (p : ℂ) ^ (-s))⁻¹‖)
      Filter.atTop (nhds ‖Lfun481 ψ s‖) := by
    have h := hL.norm
    rwa [hLval] at h
  have hA := riemannZeta_eulerProduct (s := ((2 * σ : ℝ) : ℂ))
    (by rw [Complex.ofReal_re]; linarith)
  have hB := riemannZeta_eulerProduct (s := (σ : ℂ)) (by simpa using hσ)
  have hζ : riemannZeta ((σ : ℂ)) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by simpa using hσ)
  have hdiv : Filter.Tendsto
      (fun n => (∏ p ∈ Nat.primesBelow n, (1 - (p : ℂ) ^ (-(((2 * σ : ℝ)) : ℂ)))⁻¹) /
        (∏ p ∈ Nat.primesBelow n, (1 - (p : ℂ) ^ (-(σ : ℂ)))⁻¹))
      Filter.atTop (nhds (riemannZeta (((2 * σ : ℝ)) : ℂ) / riemannZeta ((σ : ℂ)))) :=
    hA.div hB hζ
  have hquot : ∀ n, (∏ p ∈ Nat.primesBelow n, (1 - (p : ℂ) ^ (-(((2 * σ : ℝ)) : ℂ)))⁻¹) /
        (∏ p ∈ Nat.primesBelow n, (1 - (p : ℂ) ^ (-(σ : ℂ)))⁻¹)
      = ((∏ p ∈ Nat.primesBelow n, (1 + (p : ℝ) ^ (-σ))⁻¹ : ℝ) : ℂ) := by
    intro n
    rw [← Finset.prod_div_distrib, Complex.ofReal_prod]
    exact Finset.prod_congr rfl
      (fun p hpS => euler_factor_ratio p (Nat.prime_of_mem_primesBelow hpS) σ hσ0)
  have h1 : Filter.Tendsto (fun n => ((∏ p ∈ Nat.primesBelow n, (1 + (p : ℝ) ^ (-σ))⁻¹ : ℝ) : ℂ))
      Filter.atTop (nhds (riemannZeta (((2 * σ : ℝ)) : ℂ) / riemannZeta ((σ : ℂ)))) :=
    Filter.Tendsto.congr (fun n => hquot n) hdiv
  have h2 : Filter.Tendsto (fun n => ‖((∏ p ∈ Nat.primesBelow n, (1 + (p : ℝ) ^ (-σ))⁻¹ : ℝ) : ℂ)‖)
      Filter.atTop (nhds ‖riemannZeta (((2 * σ : ℝ)) : ℂ) / riemannZeta ((σ : ℂ))‖) := h1.norm
  have hctend : Filter.Tendsto (fun n => ∏ p ∈ Nat.primesBelow n, (1 + (p : ℝ) ^ (-σ))⁻¹)
      Filter.atTop (nhds (‖riemannZeta (((2 * σ : ℝ)) : ℂ)‖ / ‖riemannZeta ((σ : ℂ))‖)) := by
    have h3 : (fun n => ‖((∏ p ∈ Nat.primesBelow n, (1 + (p : ℝ) ^ (-σ))⁻¹ : ℝ) : ℂ)‖)
        = (fun n => ∏ p ∈ Nat.primesBelow n, (1 + (p : ℝ) ^ (-σ))⁻¹) := by
      funext n
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Finset.prod_nonneg (fun p _ => by positivity))]
    rw [h3] at h2
    rwa [norm_div] at h2
  have hle : ∀ n, (∏ p ∈ Nat.primesBelow n, (1 + (p : ℝ) ^ (-σ))⁻¹) ≤
      ‖∏ p ∈ Nat.primesBelow n, (1 - ψ (p : ZMod q) * (p : ℂ) ^ (-s))⁻¹‖ := by
    intro n
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun p _ => by positivity)
      (fun p hpS => euler_factor_le q ψ σ s hsre hσ0 p (Nat.prime_of_mem_primesBelow hpS))
  exact le_of_tendsto_of_tendsto' hctend hLnorm hle

/-- LEAF: Iwaniec 1974 page 103, the size of `ζ` behind `Σ |μ(n)| n^(-σ₀) < 1/5θ`.
Class: MEDIUM.
H. Iwaniec, On zeros of Dirichlet's L series, Invent. Math. 23, 1974, page 103, before
display (16): `ζ(σ)/ζ(2σ) ≤ 1/(σ - 1)` near one, stated for `1 < σ ≤ 6/5`, where
`(σ - 1) ζ(σ) ≤ σ ≤ 6/5` and `ζ(2σ) ≥ ζ(12/5) > 6/5`. -/
theorem iwaniec_zeta_ratio1122 (σ : ℝ) (hσ : 1 < σ) (hσ' : σ ≤ 6 / 5) :
    (σ - 1) * ‖riemannZeta (σ : ℂ)‖ ≤ ‖riemannZeta ((2 * σ : ℝ) : ℂ)‖ := by
  have hZ : ∀ s : ℝ, 1 < s →
      riemannZeta (s : ℂ) = ((∑' n : ℕ, 1 / (n + 1 : ℝ) ^ s : ℝ) : ℂ) := by
    intro s hs
    rw [Complex.ofReal_tsum, zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs)]
    congr 1 with n
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (by positivity)]
    norm_cast
  have hZnn : ∀ s : ℝ, 0 ≤ ∑' n : ℕ, 1 / (n + 1 : ℝ) ^ s :=
    fun s => tsum_nonneg (fun n => by positivity)
  -- upper bound at σ
  have hup : (∑' n : ℕ, 1 / (n + 1 : ℝ) ^ σ) ≤ σ / (σ - 1) := by
    have h1 := ZetaAsymptotics.termTSum_of_lt hσ
    have h2 : 0 ≤ ZetaAsymptotics.termTSum σ :=
      tsum_nonneg (fun n => ZetaAsymptotics.term_nonneg (n + 1) σ)
    rw [h1] at h2
    have hs0 : 0 < σ := by linarith
    have hs1 : 0 < σ - 1 := by linarith
    rw [le_div_iff₀ hs1]
    have h3 : 1 / σ * (∑' n : ℕ, 1 / (n + 1 : ℝ) ^ σ) ≤ 1 / (σ - 1) := by linarith
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hs0 hs1, one_mul] at h3
    linarith
  -- lower bound at 2σ
  have h2σ : 1 < 2 * σ := by linarith
  have hsum : Summable (fun n : ℕ => 1 / (n + 1 : ℝ) ^ (2 * σ)) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr h2σ)
    refine h.congr (fun n => ?_)
    push_cast
    rw [one_div]
  have hlow : 1 + 1 / (2 : ℝ) ^ (2 * σ) + 1 / (3 : ℝ) ^ (2 * σ) ≤
      ∑' n : ℕ, 1 / (n + 1 : ℝ) ^ (2 * σ) := by
    have h := hsum.sum_le_tsum (Finset.range 3) (fun n _ => by positivity)
    simp [Finset.sum_range_succ] at h
    norm_num at h ⊢
    linarith
  have hx2 : (2 : ℝ) ^ (2 * σ) ≤ 5.7 := by
    have h1 : (2 : ℝ) ^ (2 * σ) ≤ (2 : ℝ) ^ (5 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : ((2 : ℝ) ^ (5 / 2 : ℝ)) ^ (2 : ℕ) = 32 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h3 : 0 ≤ (2 : ℝ) ^ (5 / 2 : ℝ) := by positivity
    nlinarith
  have hx3 : (3 : ℝ) ^ (2 * σ) ≤ 15.7 := by
    have h1 : (3 : ℝ) ^ (2 * σ) ≤ (3 : ℝ) ^ (5 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : ((3 : ℝ) ^ (5 / 2 : ℝ)) ^ (2 : ℕ) = 243 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h3 : 0 ≤ (3 : ℝ) ^ (5 / 2 : ℝ) := by positivity
    nlinarith
  have hp2 : 0 < (2 : ℝ) ^ (2 * σ) := by positivity
  have hp3 : 0 < (3 : ℝ) ^ (2 * σ) := by positivity
  have hi2 : 1 / 5.7 ≤ 1 / (2 : ℝ) ^ (2 * σ) := one_div_le_one_div_of_le hp2 hx2
  have hi3 : 1 / 15.7 ≤ 1 / (3 : ℝ) ^ (2 * σ) := one_div_le_one_div_of_le hp3 hx3
  rw [hZ σ hσ, hZ (2 * σ) h2σ, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (hZnn σ), abs_of_nonneg (hZnn (2 * σ))]
  have hs1 : 0 < σ - 1 := by linarith
  have h4 : (σ - 1) * (∑' n : ℕ, 1 / (n + 1 : ℝ) ^ σ) ≤ σ := by
    have := mul_le_mul_of_nonneg_left hup hs1.le
    rw [mul_div_cancel₀ _ hs1.ne'] at this
    exact this
  have hnum : (1 : ℝ) / 5 ≤ 1 / 5.7 + 1 / 15.7 := by norm_num
  linarith

/-- The exact statement of the leaf `iwaniec_display14_15_1122`, from the 3-4-1 inequality, the
comparison with `ζ` and the bound for `ζ'/ζ`. -/
theorem iwaniec_display14_15_1122_split (q : ℕ) (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q)
    (γ l σ : ℝ) (hl : l = Real.log ((q : ℝ) * (|γ| + 3))) (hσ : 1 < σ) :
    4 * (logDeriv (Lfun481 χ) ((σ : ℂ) + (γ : ℂ) * Complex.I)).re +
      (logDeriv (Lfun481 (χ ^ 2)) ((σ : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I)).re ≤
      3 / (σ - 1) + 6 * Real.log (5 * l) := by
  have h1 := iwaniec_341_logDeriv1122 q (by omega) χ σ γ hσ
  have h2 := iwaniec_principal_ge_zeta1122 q (by omega) σ hσ
  have h3 := iwaniec_zeta_logDeriv_bound1122 σ hσ
  have hq' : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have ht : 0 ≤ |γ| := abs_nonneg _
  have hbase : (9 : ℝ) ≤ (q : ℝ) * (|γ| + 3) := by nlinarith
  have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he2 : Real.exp 2 < 9 := by
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith [Real.exp_pos 1]
  have hl2 : 2 ≤ l := by
    rw [hl, Real.le_log_iff_exp_le (by linarith)]
    linarith
  have h15 : (3 / 2 : ℝ) ≤ Real.log (5 * l) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have : Real.exp (3 / 2) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
    linarith
  have h3' : 3 * (1 / (σ - 1)) = 3 / (σ - 1) := by ring
  linarith

/-- The exact statement of the leaf `iwaniec_centre_lower1122`, from the Euler product bound and
the size of `ζ` near one. -/
theorem iwaniec_centre_lower1122_split (q : ℕ) (hq : 1 ≤ q) (ψ : DirichletCharacter ℂ q)
    (σ t : ℝ) (hσ : 1 < σ) (hσ' : σ ≤ 6 / 5) :
    σ - 1 ≤ ‖Lfun481 ψ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
  have h1 := iwaniec_euler_lower1122 q hq ψ σ t hσ
  have h2 := iwaniec_zeta_ratio1122 σ hσ hσ'
  have hz : riemannZeta (σ : ℂ) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by simpa using hσ)
  have hpos : 0 < ‖riemannZeta (σ : ℂ)‖ := norm_pos_iff.mpr hz
  have h3 : σ - 1 ≤ ‖riemannZeta ((2 * σ : ℝ) : ℂ)‖ / ‖riemannZeta (σ : ℂ)‖ := by
    rw [le_div_iff₀ hpos]; exact h2
  linarith

end

end LeanLab.LPZ2007

/-
Job P15, split of the leaf `psc_leaf_siegel_walfisz_short` of
`PrimeShortIntervalCharacter_Leaves.lean`. Kumchev and Liu 2007, arXiv 0801.0130,
P0088, page 15, Section 4 first paragraph: the short interval form of the Siegel
Walfisz theorem, von Mangoldt weighted, for a nonprincipal character of modulus at
most `(log X)^B`, on the window of length `X^(7/12 + ε/2)`.

The leaf is reduced to four named lemmas, each one a standard published step that a
prover can take alone. Three are stated with `sorry`, one is closed from the lab.

* `p15_L_explicit_formula`, CLOSED 2026-12-25, no `sorry`: the truncated explicit formula
  for a primitive character at an integer, Davenport chapter 19. The statement is copied
  word for word from
  `PNTPort.ExplicitPsi1.CharHalfAssembly1122.davenport_half_formula_assembled` and the
  proof is that theorem, by one `exact`. That module is importable again since the
  repair of `Perelli1996/Decomp582a.lean` on 2026-12-25, which this branch carries.
* `p15_L_density_huxley`, HARD: the zero density estimate with Huxley's exponent 12/5
  for a primitive Dirichlet L function, for modulus at most the height.
* `p15_L_zero_free_prachar`, HARD: the Vinogradov type zero free region for Dirichlet
  L functions, Prachar, Primzahlverteilung, chapter VIII, Satz 6.2.
* `p15_L_zero_count`, MEDIUM: `N(T, χ) ≤ C T log(qT)`.

Two more inputs of the textbook proof are already PROVED in the lab and are used as
they stand:

* Siegel's theorem in the zero free form, `PNTPort.DirichletZF.zero_free_siegel`,
  Davenport chapters 14, 21 and 22;
* the passage from a character to the primitive character that induces it,
  `Split1122A12Corr.primitive_reduction_tail` in `PrimeCharacterCorrections874.lean`,
  Davenport chapter 19.

Proved here, with no open step of their own:

* `p15_L_zero_free_uniform`: for `q ≤ (log X)^B`, every zero up to height `X` of a
  primitive nonprincipal `L(s, χ)` has `β ≤ 1 - c (log X)^(-5/6)`. From the Prachar
  region off the real axis and Siegel's theorem on it. The constant is not effective.
* `psc_leaf_siegel_walfisz_short_of_P15`: the statement of
  `psc_leaf_siegel_walfisz_short`, word for word, from the lemmas and the shared core
  `SPLIT_P15_common.lean`.

Earlier lab work on this leaf: `SiegelWalfiszPrimitiveWindow874.lean` reduces it to the
open leaf `Task5823.primitive_psi_short_leaf`, the same estimate for primitive
characters. The present file goes one level further down, to statements about zeros.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.PrimeShortIntervalCharacter_Leaves
import LeanLab.KumchevLiu2007.SPLIT_P15_common
import LeanLab.KumchevLiu2007.PrimeCharacterCorrections874
import LeanLab.DERZ1997.Decomp1529a
import LeanLab.PNTPort.DirichletZF.ZeroFreeSiegel
import LeanLab.PNTPort.ExplicitPsi1.CharHalfAssembly1122

namespace LeanLab.KumchevLiu2007.Task556a

open Real Complex LeanLab.KumchevLiu2007
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-! ### The four standard inputs, open -/

/-- CLOSED 2026-12-25, no longer a LEAF: this is
`PNTPort.ExplicitPsi1.CharHalfAssembly1122.davenport_half_formula_assembled`, word for
word, and the proof is that theorem.
Davenport, Multiplicative Number Theory, chapter 19, page 117 display (4) with the error
(6) at an integer, and page 118 for `b(χ)`: for `χ` primitive and nonprincipal modulo `q`,
`T ≥ 2` and an integer `n ≥ 2`, the half weighted sum `Σ_{m < n} Λ(m) χ(m) + Λ(n) χ(n)/2`
plus the zero sum `Σ_{|γ| < T} n^ρ/ρ` minus the low reciprocal sum `Σ_{|γ| < 1} 1/ρ` is
`O(n/T log²(qnT) + log q + log n)`, uniformly. -/
theorem p15_L_explicit_formula :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ Z ↔ DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
      ∀ n : ℕ, 2 ≤ n →
      ‖((∑ m ∈ Finset.range n,
          (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod q)) +
          (1 / 2 : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) +
        (∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < T),
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * (n : ℂ) ^ ρ / ρ) -
        ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < 1),
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / ρ‖ ≤
        D * ((n : ℝ) / T * Real.log ((q : ℝ) * n * T) ^ 2 +
          Real.log q + Real.log n) := by
  exact LeanLab.PNTPort.ExplicitPsi1.CharHalfAssembly1122.davenport_half_formula_assembled

/-- LEAF, class HARD. Zero density estimate with Huxley's exponent for one primitive
Dirichlet L function: for `T ≥ 2`, `q ≤ T` and `1/2 ≤ σ ≤ 1` the zeros of `L(s, χ)` with
`Re ρ ≥ σ`, `0 < Re ρ < 1` and `|Im ρ| ≤ T`, counted with multiplicity, number at most
`C (qT)^((12/5)(1 - σ)) (log qT)^A`. Stated for every finite set of such zeros, so also
for all of them. Sources: Ramachandra 1973, Remark 1, page 170, as quoted in the lab leaf
`Perelli1996.Decomp582a.leaf_zero_density`, which bounds the larger sum over all
characters modulo `q` with `A = 22` under `q ≤ T^(4 - δ)`; the present range `q ≤ T` is
the case `δ = 3`. Also Montgomery, Topics in Multiplicative Number Theory, Theorem 12.1,
on `1/2 ≤ σ ≤ 3/4` and Huxley, Large values of Dirichlet polynomials III, Acta Arith. 26,
1975, on `3/4 ≤ σ ≤ 1`, as quoted in `Routes/U1582Huxley.lean`. For `q = 1` this is
Huxley's 1972 estimate for `ζ`. CITED, not checked against the pages by this job. -/
theorem p15_L_density_huxley :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T σ : ℝ, 2 ≤ T → (q : ℝ) ≤ T → 1 / 2 ≤ σ → σ ≤ 1 →
      ∀ Z : Finset ℂ,
      (∀ ρ ∈ Z, DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
      (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re),
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤
        C * ((q : ℝ) * T) ^ (12 / 5 * (1 - σ)) * Real.log ((q : ℝ) * T) ^ A := by
  sorry

/-- LEAF, class HARD. The Vinogradov type zero free region for Dirichlet L functions.
Prachar, Primzahlverteilung, chapter VIII, Satz 6.2, in the form quoted throughout the
literature on exceptional sets: there is `c > 0` such that for every primitive
nonprincipal `χ` modulo `q`, every zero `β + iγ` of `L(s, χ)` in the critical strip has
`β ≤ 1 - c / max(log q, (log(|γ| + 2))^(4/5))`, except possibly a real zero of a real
character. The exception is stated wider than Prachar's single Siegel zero, which makes
this statement weaker. CITED, not checked against the page, no copy in the lab. -/
theorem p15_L_zero_free_prachar :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 →
      0 < ρ.re → ρ.re < 1 →
      (χ ^ 2 = 1 ∧ ρ.im = 0) ∨
      ρ.re ≤ 1 - c / max (Real.log q) (Real.log (|ρ.im| + 2) ^ (4 / 5 : ℝ)) := by
  sorry

/-- LEAF, class MEDIUM. The zero count for a primitive Dirichlet L function, Davenport
chapter 16: for `T ≥ 2` the zeros of `L(s, χ)` in `0 < Re ρ < 1` with `|Im ρ| ≤ T`,
counted with multiplicity, number at most `C T log(qT)`. Stated for every finite set of
such zeros. The lab has `Perelli1996.Decomp582a.zero_order_total_bound`, a proof of the
count for the right half of the strip summed over all characters, in a module that does
not build on main today; with the functional equation it gives this lemma. -/
theorem p15_L_zero_count :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ,
      (∀ ρ ∈ Z, DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
      (∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤
        C * T * Real.log ((q : ℝ) * T) := by
  sorry

/-! ### Proved from the inputs -/

open LeanLab.PNTPort.DirichletZF in
/-- The zero free region in the form the short interval argument uses. For `B > 0` there
are `c > 0` and `X0` such that for `X ≥ X0`, `q ≤ (log X)^B` and `χ` primitive and
nonprincipal modulo `q`, every zero of `L(s, χ)` in the critical strip of height at most
`X` has `β ≤ 1 - c (log X)^(-5/6)`. Off the real axis, or for a complex character, this is
`p15_L_zero_free_prachar`; for a real zero of a real character it is Siegel's theorem,
the lab's proved `zero_free_siegel` with exponent `1/(2B)`. Not effective.
No open step of its own. -/
theorem p15_L_zero_free_uniform (B : ℝ) (hB : 0 < B) :
    ∃ c X0 : ℝ, 0 < c ∧ 3 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X → ∀ (q : ℕ) [NeZero q],
      (q : ℝ) ≤ Real.log X ^ B → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
      ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ X →
      ρ.re ≤ 1 - c * Real.log X ^ (-(5 / 6) : ℝ) := by
  obtain ⟨c1, hc1, hpr⟩ := p15_L_zero_free_prachar
  obtain ⟨c2, hc2, hsg⟩ := zero_free_siegel (1 / (2 * B)) (by positivity)
  obtain ⟨K0, hK0def⟩ : ∃ K0 : ℝ, K0 = |Real.log (6 * Z)| := ⟨_, rfl⟩
  have hK0 : 0 ≤ K0 := by rw [hK0def]; exact abs_nonneg _
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = 6 * B / 5 + 2 + K0 := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hMdef]; positivity
  obtain ⟨cm, hcmdef⟩ : ∃ cm : ℝ, cm = min (c1 / M) (min (c2 / M) c2) := ⟨_, rfl⟩
  have hcm0 : 0 < cm := by
    rw [hcmdef]
    exact lt_min (div_pos hc1 hM0) (lt_min (div_pos hc2 hM0) hc2)
  have hcm1 : cm ≤ c1 / M := by rw [hcmdef]; exact min_le_left _ _
  have hcm2 : cm ≤ c2 / M := by
    rw [hcmdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hcm3 : cm ≤ c2 := by
    rw [hcmdef]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨cm, 3, hcm0, le_rfl, ?_⟩
  intro X hX q _ hq χ hprim hχ ρ hz h0 h1 him
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hL1 : 1 < Real.log X := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    exact lt_of_lt_of_le he3 hX
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log X := ⟨_, rfl⟩
  rw [← hLdef] at hL1 hq ⊢
  have hL0 : 0 < L := by linarith
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = L ^ (5 / 6 : ℝ) := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by rw [hRdef]; exact Real.one_le_rpow hL1.le (by norm_num)
  have hR0 : 0 < R := by linarith
  have hRinv : L ^ (-(5 / 6) : ℝ) = R⁻¹ := by rw [hRdef]; exact Real.rpow_neg hL0.le _
  rw [hRinv]
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hlogq : Real.log q ≤ 6 * B / 5 * R := by
    have h1 : Real.log q ≤ Real.log (L ^ B) := Real.log_le_log hq0 hq
    rw [Real.log_rpow hL0] at h1
    have h2 := Real.log_le_rpow_div hL0.le (by norm_num : (0 : ℝ) < 5 / 6)
    rw [← hRdef] at h2
    have h3 : B * Real.log L ≤ B * (R / (5 / 6)) := mul_le_mul_of_nonneg_left h2 hB.le
    have e : B * (R / (5 / 6)) = 6 * B / 5 * R := by ring
    linarith
  have hMR : 0 < M * R := mul_pos hM0 hR0
  -- it is enough to find `d` with `0 < d ≤ M R` and `β ≤ 1 - c'/d`, `cm ≤ c'/M`
  rcases hpr q χ hprim hχ ρ hz h0 h1 with ⟨hsq, him0⟩ | hreg
  · -- a real zero of a real character: Siegel
    have hs := hsg q χ hχ ρ hz
    rw [him0] at hs
    have hBt1 : 1 < Bt q 0 := one_lt_Bt 0
    have hlogBt0 : 0 < Real.log (Bt q 0) := Real.log_pos hBt1
    have hlogBt : Real.log (Bt q 0) ≤ M * R := by
      have e : Bt q 0 = (q : ℝ) * (6 * Z) := by
        unfold Bt
        rw [abs_zero]
        ring
      rw [e, Real.log_mul hq0.ne' (by have := Z_pos; positivity)]
      have h2 : Real.log (6 * Z) ≤ K0 := by rw [hK0def]; exact le_abs_self _
      have h3 : K0 ≤ K0 * R := le_mul_of_one_le_right hK0 hR1
      have h4 : M * R = 6 * B / 5 * R + 2 * R + K0 * R := by rw [hMdef]; ring
      linarith
    have ha : cm * R⁻¹ ≤ c2 / Real.log (Bt q 0) := by
      calc cm * R⁻¹ ≤ c2 / M * R⁻¹ := mul_le_mul_of_nonneg_right hcm2 (inv_pos.mpr hR0).le
        _ = c2 / (M * R) := by rw [div_mul_eq_mul_div, ← div_eq_mul_inv, div_div, mul_comm R M]
        _ ≤ c2 / Real.log (Bt q 0) := div_le_div_of_nonneg_left hc2.le hlogBt0 hlogBt
    have hb : cm * R⁻¹ ≤ c2 * (q : ℝ) ^ (-(1 / (2 * B))) := by
      have h2 : (L ^ B) ^ (-(1 / (2 * B))) ≤ (q : ℝ) ^ (-(1 / (2 * B))) :=
        Real.rpow_le_rpow_of_nonpos hq0 hq (by
          have : 0 < 1 / (2 * B) := by positivity
          linarith)
      have h3 : (L ^ B) ^ (-(1 / (2 * B))) = L ^ (-(1 / 2) : ℝ) := by
        rw [← Real.rpow_mul hL0.le]
        congr 1
        field_simp
      have h4 : R⁻¹ ≤ L ^ (-(1 / 2) : ℝ) := by
        rw [← hRinv]
        exact Real.rpow_le_rpow_of_exponent_le hL1.le (by norm_num)
      calc cm * R⁻¹ ≤ c2 * R⁻¹ := mul_le_mul_of_nonneg_right hcm3 (inv_pos.mpr hR0).le
        _ ≤ c2 * (q : ℝ) ^ (-(1 / (2 * B))) :=
          mul_le_mul_of_nonneg_left (h4.trans (h3 ▸ h2)) hc2.le
    have := le_min ha hb
    linarith
  · -- the Prachar region
    have hγ2 : (2 : ℝ) ≤ |ρ.im| + 2 := by linarith [abs_nonneg ρ.im]
    have hlogγ0 : 0 < Real.log (|ρ.im| + 2) := Real.log_pos (by linarith)
    have hlogγ : Real.log (|ρ.im| + 2) ≤ 2 * L := by
      have h2 : |ρ.im| + 2 ≤ X ^ 2 := by nlinarith
      calc Real.log (|ρ.im| + 2) ≤ Real.log (X ^ 2) := Real.log_le_log (by linarith) h2
        _ = 2 * L := by
            rw [Real.log_pow, hLdef]
            norm_num
    have hpow : Real.log (|ρ.im| + 2) ^ (4 / 5 : ℝ) ≤ 2 * R := by
      calc Real.log (|ρ.im| + 2) ^ (4 / 5 : ℝ) ≤ (2 * L) ^ (4 / 5 : ℝ) :=
            Real.rpow_le_rpow hlogγ0.le hlogγ (by norm_num)
        _ = (2 : ℝ) ^ (4 / 5 : ℝ) * L ^ (4 / 5 : ℝ) := Real.mul_rpow (by norm_num) hL0.le
        _ ≤ 2 * R := by
            apply mul_le_mul _ _ (Real.rpow_nonneg hL0.le _) (by norm_num)
            · calc (2 : ℝ) ^ (4 / 5 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 2 := Real.rpow_one 2
            · rw [hRdef]
              exact Real.rpow_le_rpow_of_exponent_le hL1.le (by norm_num)
    have hmx0 : 0 < max (Real.log q) (Real.log (|ρ.im| + 2) ^ (4 / 5 : ℝ)) :=
      lt_max_of_lt_right (Real.rpow_pos_of_pos hlogγ0 _)
    have hmx : max (Real.log q) (Real.log (|ρ.im| + 2) ^ (4 / 5 : ℝ)) ≤ M * R := by
      have h4 : M * R = 6 * B / 5 * R + 2 * R + K0 * R := by rw [hMdef]; ring
      have h5 : 0 ≤ K0 * R := mul_nonneg hK0 hR0.le
      apply max_le
      · linarith
      · have h6 : 0 ≤ 6 * B / 5 * R := by positivity
        linarith
    have ha : cm * R⁻¹ ≤ c1 / max (Real.log q) (Real.log (|ρ.im| + 2) ^ (4 / 5 : ℝ)) := by
      calc cm * R⁻¹ ≤ c1 / M * R⁻¹ := mul_le_mul_of_nonneg_right hcm1 (inv_pos.mpr hR0).le
        _ = c1 / (M * R) := by rw [div_mul_eq_mul_div, ← div_eq_mul_inv, div_div, mul_comm R M]
        _ ≤ _ := div_le_div_of_nonneg_left hc1.le hmx0 hmx
    linarith

open LeanLab.KumchevLiu2007.Split1122A12Corr (primitive_reduction_tail) in
open LeanLab.DERZ1997.Decomp1529a (LZeros LZeros_finite) in
/-- The leaf `psc_leaf_siegel_walfisz_short`, same statement, proved from the inputs above,
the lab's proved Siegel theorem and primitive character reduction, and the shared core. Route: pass to
the primitive character `χ*` of conductor `f ≤ q`; the window sum of `Λ χ*` over
`⌈u⌉ ≤ m < ⌈v⌉` is the difference of the half weighted sums of Davenport's formula at the
two integers, up to `2 log X`; the constant term of the formula cancels in the difference;
`p15_short_interval_abstract` bounds the zero sum. No open step of its own. -/
theorem psc_leaf_siegel_walfisz_short_of_P15 (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
    (hε1 : ε ≤ 11 / 36) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ u v : ℝ,
        X - windowY X ε ≤ u → u ≤ v → v ≤ X →
        ‖∑ m ∈ (primeWindow X (windowY X ε)).filter
            (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
            ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ m‖ ≤
          C * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) := by
  obtain ⟨D, hD, hexp⟩ := p15_L_explicit_formula
  obtain ⟨Cc, hCc, hcnt⟩ := p15_L_zero_count
  obtain ⟨Cd, A, hCd, hA, hden⟩ := p15_L_density_huxley
  obtain ⟨c, X2, hc, hX2, hzf⟩ := p15_L_zero_free_uniform B hB
  obtain ⟨C, X0, hC, hX0, habs⟩ := P15.p15_short_interval_abstract B ε hB hε hε1
    (70 * D) Cc Cd A c (by positivity) hCc.le hCd.le hA hc
  obtain ⟨X1, hX1, hwin⟩ := psc_window_facts B ε hB hε hε1
  obtain ⟨X3, hX3⟩ := Filter.eventually_atTop.1 (P15.p15_eventually_logpow_le 1 B 1 one_pos)
  obtain ⟨Ct, Xt, hCt, htail⟩ := primitive_reduction_tail (5 * B) (by positivity) B hB ε hε
    (by linarith)
  refine ⟨C + Ct + 1, max (max X0 X1) (max (max X2 X3) (max 16 Xt)), by linarith, ?_, ?_⟩
  · exact le_trans (by norm_num) ((le_max_left 16 Xt).trans
      ((le_max_right (max X2 X3) _).trans (le_max_right _ _)))
  intro X hX q hq1 hq χ hχ u v hu huv hv
  have hXX0 : X0 ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hXX1 : X1 ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hXX2 : X2 ≤ X :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hX
  have hXX3 : X3 ≤ X :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hX
  have hX16 : (16 : ℝ) ≤ X :=
    ((le_max_left 16 Xt).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hX
  have hXXt : Xt ≤ X :=
    ((le_max_right 16 Xt).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hX
  have htail' := htail X hXXt q hq1 hq χ u v hu huv hv
  obtain ⟨hY1, hY4, hL1, -, hsqrt⟩ := hwin X hXX1
  have hYeq : windowY X ε = X ^ (7 / 12 + ε / 2) := rfl
  have hX0' : 0 < X := by linarith
  have hLBX : Real.log X ^ B ≤ X := by
    have h := hX3 X hXX3
    rwa [one_mul, Real.rpow_one] at h
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log X := ⟨_, rfl⟩
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = windowY X ε := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = (Real.log X ^ B) ^ (-5 : ℤ) := ⟨_, rfl⟩
  rw [← hPdef] at hsqrt
  rw [← hYdef] at hY1 hY4 hsqrt hu
  rw [← hLdef] at hL1 hsqrt
  have hL0 : 0 ≤ L := by linarith
  have hLL : L ≤ L ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hL1 hL0
    rw [mul_one] at h
    rw [pow_two]
    exact h
  have hL2YP : L ^ 2 ≤ Y * P / 6 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt X := Real.one_le_sqrt.mpr (by linarith)
    have h2 : L ^ 2 ≤ Real.sqrt X * L ^ 2 := le_mul_of_one_le_left (sq_nonneg L) h1
    linarith
  -- the characters
  have : NeZero q := ⟨by omega⟩
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hprim : χ.primitiveCharacter.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hχ' : χ.primitiveCharacter ≠ 1 := by
    intro h
    have h1 : χ.primitiveCharacter.conductor = 1 := by
      rw [h]
      exact DirichletCharacter.conductor_one
    have h2 : χ.conductor = 1 := by
      rw [← (DirichletCharacter.isPrimitive_def _).mp hprim]
      exact h1
    exact hχ ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr h2)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqR1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hf1 : (1 : ℝ) ≤ (χ.conductor : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr χ.conductor_ne_zero
  have hfq : (χ.conductor : ℝ) ≤ q := by
    exact_mod_cast Nat.le_of_dvd (by omega) χ.conductor_dvd_level
  have hfLB : (χ.conductor : ℝ) ≤ Real.log X ^ B := hfq.trans hq
  have hfX : (χ.conductor : ℝ) ≤ X := hfLB.trans hLBX
  -- the integers
  have hu0 : 0 < u := by linarith
  obtain ⟨n1, hn1⟩ : ∃ n : ℕ, n = ⌈u⌉₊ := ⟨_, rfl⟩
  obtain ⟨n2, hn2⟩ : ∃ n : ℕ, n = ⌈v⌉₊ := ⟨_, rfl⟩
  have hn12 : n1 ≤ n2 := by rw [hn1, hn2]; exact Nat.ceil_mono huv
  have hn1u : u ≤ (n1 : ℝ) := by rw [hn1]; exact Nat.le_ceil u
  have hn1lt : (n1 : ℝ) < u + 1 := by rw [hn1]; exact Nat.ceil_lt_add_one hu0.le
  have hn2lt : (n2 : ℝ) < v + 1 := by rw [hn2]; exact Nat.ceil_lt_add_one (hu0.le.trans huv)
  have hn12r : (n1 : ℝ) ≤ n2 := by exact_mod_cast hn12
  have hn1X : X / 2 ≤ (n1 : ℝ) := by linarith
  have hn2X : (n2 : ℝ) ≤ 2 * X := by linarith
  have hn1two : 2 ≤ n1 := by
    have h : (2 : ℝ) ≤ n1 := by linarith
    exact_mod_cast h
  have hn2two : 2 ≤ n2 := hn1two.trans hn12
  have hlogn : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 2 * X → Real.log (n : ℝ) ≤ 2 * L := by
    intro n hn hnX
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h2 : (n : ℝ) ≤ X ^ 2 := by
      have h := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ X) hX0'.le
      rw [pow_two]
      linarith
    calc Real.log (n : ℝ) ≤ Real.log (X ^ 2) := Real.log_le_log hn0 h2
      _ = 2 * L := by
          rw [Real.log_pow, hLdef]
          norm_num
  -- the window is an interval of integers
  have hF : (primeWindow X (windowY X ε)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v) =
      Finset.Ico n1 n2 := by
    rw [hn1, hn2]
    apply P15.p15_window_eq_Ico
    intro m
    simp only [Finset.mem_filter, primeWindow, Finset.mem_range]
    constructor
    · rintro ⟨_, h⟩
      exact h
    · rintro ⟨h1, h2⟩
      refine ⟨⟨?_, by rw [← hYdef]; linarith, by linarith⟩, h1, h2⟩
      exact Nat.lt_succ_of_le (Nat.le_floor (by linarith))
  rw [hF, ← hYdef, ← hPdef]
  -- step 1: the primitive character
  have hred : ‖∑ m ∈ Finset.Ico n1 n2, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ m -
      ∑ m ∈ Finset.Ico n1 n2, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
        χ.primitiveCharacter m‖ ≤ Ct * Y * P := by
    have hF' : (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v) =
        Finset.Ico n1 n2 := by
      rw [hn1, hn2]
      apply P15.p15_window_eq_Ico
      intro m
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, h⟩
        exact h
      · rintro ⟨h1, h2⟩
        exact ⟨Nat.lt_succ_of_le (Nat.le_floor (by linarith)), h1, h2⟩
    have hPeq : Real.log X ^ (-(5 * B)) = P := by
      rw [hPdef, ← Real.rpow_intCast, ← Real.rpow_mul (by linarith)]
      congr 1
      push_cast
      ring
    rw [hF', hPeq, ← hYdef] at htail'
    rw [← Finset.sum_sub_distrib]
    simpa only [mul_sub] using htail'
  obtain ⟨χ', hχ'def⟩ : ∃ χ' : DirichletCharacter ℂ χ.conductor, χ' = χ.primitiveCharacter :=
    ⟨_, rfl⟩
  rw [← hχ'def] at hred hprim hχ'
  -- step 2: half weighted sums
  obtain ⟨H, hHdef⟩ : ∃ H : ℕ → ℂ, H = fun n : ℕ =>
      (∑ m ∈ Finset.range n, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
        χ' (m : ZMod χ.conductor)) +
      (1 / 2 : ℂ) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ' (n : ZMod χ.conductor) :=
    ⟨_, rfl⟩
  have hhalf : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 2 * X →
      ‖(1 / 2 : ℂ) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        χ' (n : ZMod χ.conductor)‖ ≤ L := by
    intro n hn hnX
    rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have h1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have h2 := DirichletCharacter.norm_le_one χ' (n : ZMod χ.conductor)
    have h3 : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log
    have h4 := hlogn n hn hnX
    rw [h1]
    calc 1 / 2 * ArithmeticFunction.vonMangoldt n * ‖χ' (n : ZMod χ.conductor)‖
        ≤ 1 / 2 * (2 * L) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (h3.trans h4) (by norm_num)) h2
            (norm_nonneg _) (by positivity)
      _ = L := by ring
  have hW : ∑ m ∈ Finset.Ico n1 n2, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
      χ' (m : ZMod χ.conductor) =
      (H n2 - H n1) -
        (1 / 2 : ℂ) * ((ArithmeticFunction.vonMangoldt n2 : ℝ) : ℂ) * χ' (n2 : ZMod χ.conductor) +
        (1 / 2 : ℂ) * ((ArithmeticFunction.vonMangoldt n1 : ℝ) : ℂ) * χ' (n1 : ZMod χ.conductor) := by
    rw [Finset.sum_Ico_eq_sub _ hn12, hHdef]
    ring
  -- step 3: the abstract core
  have hS : ‖H n2 - H n1‖ ≤ C * Y * P := by
    rw [hYdef, hPdef, hYeq]
    refine habs X hXX0 (χ.conductor : ℝ) hf1 hfLB (H n2 - H n1) (n1 : ℝ) (n2 : ℝ) hn1X hn12r
      ?_ ?_
    · rw [← hYeq, ← hYdef]
      linarith
    intro T hT2 hTX hQT
    have hT0 : 0 < T := by linarith
    have hmem : ∀ ρ : ℂ, ρ ∈ (LZeros_finite χ' T).toFinset ↔
        DirichletCharacter.LFunction χ' ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T := by
      intro ρ
      rw [Set.Finite.mem_toFinset]
      rfl
    have hsub : ∀ ρ ∈ (LZeros_finite χ' T).toFinset.filter (fun ρ => |ρ.im| < T),
        DirichletCharacter.LFunction χ' ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T :=
      fun ρ hρ => (hmem ρ).mp (Finset.mem_filter.mp hρ).1
    refine ⟨(LZeros_finite χ' T).toFinset.filter (fun ρ => |ρ.im| < T),
      fun ρ => analyticOrderNatAt (DirichletCharacter.LFunction χ') ρ, ?_, ?_, ?_, ?_⟩
    · intro ρ hρ
      obtain ⟨hz, h0, h1, him⟩ := hsub ρ hρ
      exact ⟨h0, hzf X hXX2 χ.conductor hfLB χ' hprim hχ' ρ hz h0 h1 (him.trans (by linarith))⟩
    · exact hcnt χ.conductor χ' hprim T hT2 _ hsub
    · intro σ hσ1 hσ2
      exact hden χ.conductor χ' hprim T σ hT2 hQT hσ1 hσ2 _ hsub
    · -- the explicit formula at one integer
      have hone : ∀ n : ℕ, 2 ≤ n → (n : ℝ) ≤ 2 * X →
          D * ((n : ℝ) / T * Real.log ((χ.conductor : ℝ) * n * T) ^ 2 +
            Real.log (χ.conductor : ℝ) + Real.log (n : ℝ)) ≤
          35 * D * (X * Real.log X ^ 2 / T) := by
        intro n hn hnX
        rw [← hLdef]
        have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        have hprod1 : 1 ≤ (χ.conductor : ℝ) * n * T := by
          have h1 : (1 : ℝ) ≤ (χ.conductor : ℝ) * n :=
            one_le_mul_of_one_le_of_one_le hf1 hn1'
          exact one_le_mul_of_one_le_of_one_le h1 (by linarith)
        have hprod : (χ.conductor : ℝ) * n * T ≤ X ^ 4 := by
          have h1 : (χ.conductor : ℝ) * n ≤ X * (2 * X) :=
            mul_le_mul hfX hnX (by linarith) hX0'.le
          have h2 : (χ.conductor : ℝ) * n * T ≤ X * (2 * X) * (X / 4) :=
            mul_le_mul h1 (by linarith) hT0.le (by positivity)
          have h3 : X * (2 * X) * (X / 4) ≤ X ^ 4 := by
            have hXc : 0 ≤ X ^ 3 := (pow_pos hX0' 3).le
            have h := mul_le_mul_of_nonneg_left (by linarith : (1 / 2 : ℝ) ≤ X) hXc
            calc X * (2 * X) * (X / 4) = X ^ 3 * (1 / 2) := by ring
              _ ≤ X ^ 3 * X := h
              _ = X ^ 4 := by ring
          linarith
        have hlog0 : 0 ≤ Real.log ((χ.conductor : ℝ) * n * T) := Real.log_nonneg hprod1
        have hlog4 : Real.log ((χ.conductor : ℝ) * n * T) ≤ 4 * L := by
          calc Real.log ((χ.conductor : ℝ) * n * T) ≤ Real.log (X ^ 4) :=
                Real.log_le_log (by linarith) hprod
            _ = 4 * L := by
                rw [Real.log_pow, hLdef]
                norm_num
        have hXLT : 0 ≤ X * L ^ 2 / T := by positivity
        have a1 : (n : ℝ) / T * Real.log ((χ.conductor : ℝ) * n * T) ^ 2 ≤
            32 * (X * L ^ 2 / T) := by
          calc (n : ℝ) / T * Real.log ((χ.conductor : ℝ) * n * T) ^ 2
              ≤ (2 * X / T) * (4 * L) ^ 2 :=
                mul_le_mul (div_le_div_of_nonneg_right hnX hT0.le)
                  (pow_le_pow_left₀ hlog0 hlog4 2) (sq_nonneg _) (by positivity)
            _ = 32 * (X * L ^ 2 / T) := by ring
        have a2 : L ≤ X * L ^ 2 / T := by
          rw [le_div_iff₀ hT0]
          have h3 : L * T ≤ L * X := mul_le_mul_of_nonneg_left (by linarith) hL0
          have h4 : X * L * 1 ≤ X * L * L :=
            mul_le_mul_of_nonneg_left hL1 (mul_nonneg hX0'.le hL0)
          calc L * T ≤ L * X := h3
            _ = X * L * 1 := by ring
            _ ≤ X * L * L := h4
            _ = X * L ^ 2 := by ring
        have a3 : Real.log (χ.conductor : ℝ) ≤ L := by
          rw [hLdef]
          exact Real.log_le_log (by linarith) hfX
        have a4 := hlogn n (by omega) hnX
        have a5 : (n : ℝ) / T * Real.log ((χ.conductor : ℝ) * n * T) ^ 2 +
            Real.log (χ.conductor : ℝ) + Real.log (n : ℝ) ≤ 35 * (X * L ^ 2 / T) := by
          linarith
        calc _ ≤ D * (35 * (X * L ^ 2 / T)) := mul_le_mul_of_nonneg_left a5 hD
          _ = _ := by ring
      have e2 := (hexp χ.conductor χ' hprim hχ' T hT2 _ hmem n2 hn2two).trans
        (hone n2 hn2two hn2X)
      have e1 := (hexp χ.conductor χ' hprim hχ' T hT2 _ hmem n1 hn1two).trans
        (hone n1 hn1two (hn12r.trans hn2X))
      rw [hHdef]
      have hid : ∀ (h2 h1 R : ℂ) (Zs : Finset ℂ) (w : ℂ → ℂ),
          (h2 - h1) + ∑ ρ ∈ Zs, w ρ * ((((n2 : ℝ) : ℂ)) ^ ρ / ρ - (((n1 : ℝ) : ℂ)) ^ ρ / ρ) =
          (h2 + (∑ ρ ∈ Zs, w ρ * (n2 : ℂ) ^ ρ / ρ) - R) -
          (h1 + (∑ ρ ∈ Zs, w ρ * (n1 : ℂ) ^ ρ / ρ) - R) := by
        intro h2 h1 R Zs w
        simp only [Complex.ofReal_natCast, mul_sub, Finset.sum_sub_distrib, mul_div_assoc]
        ring
      rw [hid _ _ (∑ ρ ∈ (LZeros_finite χ' T).toFinset.filter (fun ρ => |ρ.im| < 1),
        (analyticOrderNatAt (DirichletCharacter.LFunction χ') ρ : ℂ) / ρ)]
      calc _ ≤ 35 * D * (X * Real.log X ^ 2 / T) + 35 * D * (X * Real.log X ^ 2 / T) :=
            (norm_sub_le _ _).trans (add_le_add e2 e1)
        _ = 70 * D * (X * Real.log X ^ 2 / T) := by ring
  -- assembly
  have hWn : ‖∑ m ∈ Finset.Ico n1 n2, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
      χ' (m : ZMod χ.conductor)‖ ≤ C * Y * P + 2 * L := by
    rw [hW]
    have h2 := hhalf n2 (by omega) hn2X
    have h1 := hhalf n1 (by omega) (hn12r.trans hn2X)
    calc _ ≤ ‖H n2 - H n1 - (1 / 2 : ℂ) * ((ArithmeticFunction.vonMangoldt n2 : ℝ) : ℂ) *
            χ' (n2 : ZMod χ.conductor)‖ + ‖(1 / 2 : ℂ) *
            ((ArithmeticFunction.vonMangoldt n1 : ℝ) : ℂ) * χ' (n1 : ZMod χ.conductor)‖ :=
          norm_add_le _ _
      _ ≤ (‖H n2 - H n1‖ + ‖(1 / 2 : ℂ) * ((ArithmeticFunction.vonMangoldt n2 : ℝ) : ℂ) *
            χ' (n2 : ZMod χ.conductor)‖) + ‖(1 / 2 : ℂ) *
            ((ArithmeticFunction.vonMangoldt n1 : ℝ) : ℂ) * χ' (n1 : ZMod χ.conductor)‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ _ := by linarith
  have hfin := norm_sub_le
    (∑ m ∈ Finset.Ico n1 n2, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ m -
      ∑ m ∈ Finset.Ico n1 n2, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
        χ' (m : ZMod χ.conductor))
    (-∑ m ∈ Finset.Ico n1 n2, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
        χ' (m : ZMod χ.conductor))
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at hfin
  have hYP : 0 ≤ Y * P := by
    have : 0 ≤ L ^ 2 := sq_nonneg L
    linarith
  calc _ ≤ Ct * Y * P + (C * Y * P + 2 * L) := hfin.trans (add_le_add hred hWn)
    _ ≤ C * Y * P + Ct * Y * P + Y * P := by linarith
    _ = (C + Ct + 1) * Y * P := by ring

/-- The statement proved here is the statement of the leaf. -/
example : @psc_leaf_siegel_walfisz_short = @psc_leaf_siegel_walfisz_short_of_P15 := rfl

#print axioms p15_L_explicit_formula
#print axioms p15_L_zero_free_uniform
#print axioms psc_leaf_siegel_walfisz_short_of_P15
#print axioms LeanLab.KumchevLiu2007.Split1122A12Corr.primitive_reduction_tail
#print axioms LeanLab.PNTPort.DirichletZF.zero_free_siegel
#print axioms LeanLab.DERZ1997.Decomp1529a.LZeros_finite

end LeanLab.KumchevLiu2007.Task556a

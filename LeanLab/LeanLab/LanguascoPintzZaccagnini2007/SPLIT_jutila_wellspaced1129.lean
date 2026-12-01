import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_jutila_nonprincipal1129

/-!
Split of `leaf_jutila_wellspaced_count1129`, the bound for the size `J` of a well spaced system,
Jutila 1977, Math. Scand. 41, section 3, pages 51 to 54, along the printed argument.

Printed route, pages 52 and 53, with the page 54 changes for display 1.8.
* Page 52, display 3.2, from Lemma-6 of page 50: the Dirichlet polynomial `g(ρ, χ)` of display 2.9,
  built from the Barban and Vehov weights 2.5, 2.6 and the Selberg pseudocharacters `ψ_r` of
  display 1.2, is at least a constant times `(φ(q)/q) log D` at every zero under consideration.
  This is `leaf_jutila_detect1129`.
* Page 53, display 3.7, Huxley's form of the Halasz inequality, a duality inequality. It is PROVED
  here as `jutila_halasz37_1129`.
* Page 52, display 3.6, second step, "the last step by" Lemma-4: the mean square of the
  coefficients against `1 / b_n`. This is `leaf_jutila_meansq1129`.
* Pages 52 and 53, the evaluation of the bilinear form by Lemma-2, Lemma-3, the contour shift, the
  residues and the integration over `ξ, η` of displays 3.4 and 3.5; for display 1.8 page 54 prints
  only the weights `C(m, χ)`, the size of `η_j` and the words "arguing as before". This is
  `leaf_jutila_bilinear_p54_1129`, the one unprinted piece.
* Page 53, the final inequality, which gives `J ≪ x^(2 - 2α)`. It is PROVED here inside
  `leaf_jutila_wellspaced_count1129_split`.
Lemma-6 holds only when `qT` exceeds a bound depending on `ε`; bounded `D` is the separate
elementary `leaf_jutila_wellspaced_smallD1129`, PROVED here, and `α < 1 - δ` for the small working `δ` is the
existing far range leaf.

Scale: page 54 does not say which `D` replaces `D = qT`; this file takes `D = Q^2 T`, the base of
display 1.8, which bounds `q_j q_k (|t_j| + |t_k| + 1)` up to a constant.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- Jutila 1977 page 45, display 1.2, with `f(n) = μ(n) φ(n)` as on page 50, Lemma-6: the Selberg
pseudocharacter `ψ_r(n) = μ((r, n)) φ((r, n))`. -/
def jutPsi1129 (r n : ℕ) : ℝ :=
  (ArithmeticFunction.moebius (Nat.gcd r n) : ℝ) * (Nat.totient (Nat.gcd r n) : ℝ)

/-- Jutila 1977 page 49, displays 2.5 and 2.6, the Barban and Vehov weights: `λ_d = μ(d)` for
`d < z₁`, `λ_d = μ(d) log (z₂ / d) / log (z₂ / z₁)` for `z₁ ≤ d ≤ z₂`, and `0` for `d > z₂`. -/
def jutLam1129 (z₁ z₂ : ℝ) (d : ℕ) : ℝ :=
  if (d : ℝ) < z₁ then (ArithmeticFunction.moebius d : ℝ)
  else if (d : ℝ) ≤ z₂ then
    (ArithmeticFunction.moebius d : ℝ) * (Real.log (z₂ / d) / Real.log (z₂ / z₁))
  else 0

/-- Jutila 1977 page 50, Lemma-6: `a(n) = ∑_{d ∣ n} λ_d`. -/
def jutA1129 (z₁ z₂ : ℝ) (n : ℕ) : ℝ := ∑ d ∈ n.divisors, jutLam1129 z₁ z₂ d

/-- Jutila 1977 page 54, the weight `C(m, χ_j) = ∑_{r ≤ R, (r, q_j) = 1} μ²(r) ψ_r(m) r⁻¹`, which
depends only on the modulus `q` of the character. It is the inner sum over `r` of display 2.9. -/
def jutC1129 (R : ℝ) (q m : ℕ) : ℝ :=
  ∑ r ∈ (Finset.range (⌊R⌋₊ + 1)).filter (fun r => Nat.Coprime r q),
    (ArithmeticFunction.moebius r : ℝ) ^ 2 * jutPsi1129 r m / r

/-- Jutila 1977 page 52, the display before 3.2: `R = D^ε`. -/
def jutR1129 (ε D : ℝ) : ℝ := D ^ ε

/-- Jutila 1977 page 52, the display before 3.2: `z₁ = D^(1/2 + 7ε)`. -/
def jutZ1_1129 (ε D : ℝ) : ℝ := D ^ (1 / 2 + 7 * ε)

/-- Jutila 1977 page 52, the display before 3.2: `z₂ = D^(1/2 + 8ε)`. -/
def jutZ2_1129 (ε D : ℝ) : ℝ := D ^ (1 / 2 + 8 * ε)

/-- Jutila 1977 page 52, the display before 3.2: `X = D^(1 + 12ε)`. -/
def jutX1129 (ε D : ℝ) : ℝ := D ^ (1 + 12 * ε)

/-- Jutila 1977 page 50, Lemma-6, the line before display 2.9: `x = X log² D`. -/
def jutx1129 (ε D : ℝ) : ℝ := jutX1129 ε D * Real.log D ^ 2

/-- Jutila 1977 page 50, display 2.9: the range `z₁ < n ≤ x` of the Dirichlet polynomial. -/
def jutIdx1129 (ε D : ℝ) : Finset ℕ := Finset.Ioc ⌊jutZ1_1129 ε D⌋₊ ⌊jutx1129 ε D⌋₊

/-- Jutila 1977 page 50, display 2.9, in the form of page 54:
`g(ρ, χ) = ∑_{z₁ < n ≤ x} a(n) χ(n) e^(-n/X) n^(-ρ) C(n, χ)`, at the zero `ρ` of `L(s, χ)` carried
by the triple `z`. -/
def jutG1129 (ε D : ℝ) (z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) : ℂ :=
  ∑ n ∈ jutIdx1129 ε D,
    ((jutA1129 (jutZ1_1129 ε D) (jutZ2_1129 ε D) n * Real.exp (-(n / jutX1129 ε D)) : ℝ) : ℂ) *
      ((jutC1129 (jutR1129 ε D) z.1 n : ℝ) : ℂ) * z.2.1 (n : ZMod z.1) * (n : ℂ) ^ (-z.2.2)

/-- Jutila 1977 page 52, the line after display 3.2: the coefficient `a_n` of
`f(s, χ) = g(s + α, χ)` in display 3.7, namely `a(n) e^(-n/X) n^(-α)`. -/
def jutAco1129 (ε D α : ℝ) (n : ℕ) : ℝ :=
  jutA1129 (jutZ1_1129 ε D) (jutZ2_1129 ε D) n * Real.exp (-(n / jutX1129 ε D)) *
    (n : ℝ) ^ (-α)

/-- Jutila 1977 page 53, display 3.7, the vector `C(n, χ_j) χ_j(n) n^(-s_j)` at the shifted point
`s_j = ρ_j - α` of page 52. -/
def jutV1129 (ε D α : ℝ) (z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) (n : ℕ) : ℂ :=
  ((jutC1129 (jutR1129 ε D) z.1 n : ℝ) : ℂ) * z.2.1 (n : ZMod z.1) *
    (n : ℂ) ^ (-(z.2.2 - (α : ℂ)))

/-- Jutila 1977 page 52, display 3.3, without the factor `C(n, χ)²` that display 3.7 of page 53
moves into the bilinear form: `b_n = n⁻¹ (e^(-n/N) - e^(-n/M))`. -/
def jutB1129 (M N : ℝ) (n : ℕ) : ℝ := (Real.exp (-(n / N)) - Real.exp (-(n / M))) / n

/-- Jutila 1977 page 53, display 3.7, Huxley's form of the Halasz inequality, PROVED. For a finite
set `S` of points, a finite range `I`, coefficients `a_n`, positive weights `b_n`, vectors
`v_j(n)`, which in 3.7 are `C(n, χ_j) χ_j(n) n^(-s_j)`, and arbitrary complex `η_j`,
`|∑_j η_j ∑_n a_n v_j(n)|² ≤ (∑_n |a_n|² / b_n) ∑_n b_n |∑_j η_j v_j(n)|²`.
Expanding the last square gives the double sum over `j, k` printed in 3.7, there with the sum over
`m` extended to all `m ≥ 1`, which only enlarges it. -/
theorem jutila_halasz37_1129 {ι : Type*} (S : Finset ι) (I : Finset ℕ) (a : ℕ → ℂ) (b : ℕ → ℝ)
    (hb : ∀ n ∈ I, 0 < b n) (v : ι → ℕ → ℂ) (η : ι → ℂ) :
    ‖∑ j ∈ S, η j * ∑ n ∈ I, a n * v j n‖ ^ 2 ≤
      (∑ n ∈ I, ‖a n‖ ^ 2 / b n) * ∑ n ∈ I, b n * ‖∑ j ∈ S, η j * v j n‖ ^ 2 := by
  have h1 : ∑ j ∈ S, η j * ∑ n ∈ I, a n * v j n = ∑ n ∈ I, a n * ∑ j ∈ S, η j * v j n := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  have h2 : ‖∑ n ∈ I, a n * ∑ j ∈ S, η j * v j n‖ ≤
      ∑ n ∈ I, (‖a n‖ / Real.sqrt (b n)) * (Real.sqrt (b n) * ‖∑ j ∈ S, η j * v j n‖) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have hs : 0 < Real.sqrt (b n) := Real.sqrt_pos.mpr (hb n hn)
    rw [norm_mul]
    apply le_of_eq
    field_simp
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq I (fun n => ‖a n‖ / Real.sqrt (b n))
    (fun n => Real.sqrt (b n) * ‖∑ j ∈ S, η j * v j n‖)
  have h4 : ∑ n ∈ I, (‖a n‖ / Real.sqrt (b n)) ^ 2 = ∑ n ∈ I, ‖a n‖ ^ 2 / b n :=
    Finset.sum_congr rfl fun n hn => by rw [div_pow, Real.sq_sqrt (hb n hn).le]
  have h5 : ∑ n ∈ I, (Real.sqrt (b n) * ‖∑ j ∈ S, η j * v j n‖) ^ 2 =
      ∑ n ∈ I, b n * ‖∑ j ∈ S, η j * v j n‖ ^ 2 :=
    Finset.sum_congr rfl fun n hn => by rw [mul_pow, Real.sq_sqrt (hb n hn).le]
  rw [← h4, ← h5]
  exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans h3

/-- Positivity of the weights `b_n` of display 3.3 for `0 < M < N` and `n ≥ 1`. -/
theorem jutB_pos1129 (M N : ℝ) (hM : 0 < M) (hMN : M < N) (n : ℕ) (hn : 1 ≤ n) :
    0 < jutB1129 M N n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold jutB1129
  apply div_pos _ hn0
  rw [sub_pos, Real.exp_lt_exp, neg_lt_neg_iff]
  exact div_lt_div_of_pos_left hn0 hM hMN

/-- Page 52, the line after display 3.2: `g(ρ, χ) = f(ρ - α, χ)`, the polynomial of display 2.9
written with the coefficients and vectors of display 3.7. -/
theorem jutG_eq1129 (ε D α : ℝ) (z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) :
    jutG1129 ε D z = ∑ n ∈ jutIdx1129 ε D, ((jutAco1129 ε D α n : ℝ) : ℂ) * jutV1129 ε D α z n := by
  unfold jutG1129
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := by
    have := (Finset.mem_Ioc.mp hn).1
    omega
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have e : (n : ℂ) ^ (-z.2.2) = (((n : ℝ) ^ (-α) : ℝ) : ℂ) * (n : ℂ) ^ (-(z.2.2 - (α : ℂ))) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast,
      ← Complex.cpow_add _ _ hn0]
    congr 1
    push_cast
    ring
  rw [e]
  unfold jutAco1129 jutV1129
  push_cast
  ring

/-- A zero in Jutila's rectangle with modulus other than one has positive analytic multiplicity:
the L function of a non principal character is entire and does not vanish at `2`. Used only to
pass from the multiplicity count of the far range leaf to a count of points. -/
theorem jutila_rect_order_pos1129 {α T Q : ℝ} {z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ}
    (hz : z ∈ jutilaRect481 α T Q) (h1 : z.1 ≠ 1) :
    1 ≤ analyticOrderNatAt (Lfun481 z.2.1) z.2.2 := by
  rcases z with ⟨r, χ, ρ⟩
  have hr : 1 ≤ r := hz.1
  have hr0 : r ≠ 0 := by omega
  haveI : NeZero r := ⟨hr0⟩
  have hχ : χ ≠ 1 := by
    intro hχ
    have hprim := hz.2.2.1
    rw [DirichletCharacter.isPrimitive_def, hχ, DirichletCharacter.conductor_one] at hprim
    exact h1 hprim.symm
  have heq : Lfun481 χ = DirichletCharacter.LFunction χ := by
    funext s
    simp [Lfun481, hr0]
  have h2 : DirichletCharacter.LFunction χ 2 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by norm_num)
  have hf : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
    DirichletCharacter.differentiable_LFunction hχ
  have hzero : DirichletCharacter.LFunction χ ρ = 0 := by simpa only [heq] using hz.2.2.2.1
  show 1 ≤ analyticOrderNatAt (Lfun481 χ) ρ
  rw [heq]
  have hfinite : analyticOrderAt (DirichletCharacter.LFunction χ) ρ ≠ ⊤ := by
    intro h
    have hev := analyticOrderAt_eq_top.mp h
    have heq0 : Set.EqOn (DirichletCharacter.LFunction χ) 0 Set.univ :=
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (fun w _ => hf.analyticAt w) isPreconnected_univ (Set.mem_univ ρ) hev
    exact h2 (heq0 (Set.mem_univ 2))
  have hne : analyticOrderAt (DirichletCharacter.LFunction χ) ρ ≠ 0 :=
    (hf.analyticAt ρ).analyticOrderAt_ne_zero.mpr hzero
  apply Nat.pos_of_ne_zero
  intro h
  apply hne
  rw [← Nat.cast_analyticOrderNatAt hfinite, h, Nat.cast_zero]

/-! Note on `leaf_jutila_detect1129`. Lemma-6 rests on Lemma-1 with 2.1 and 2.2, on Lemma-5 and on Mellin's transformation 2.11.
With `D = Q^2 T` in place of `qT` the printed condition `log R ≪ log (qT)` of Lemma-6 is replaced
by `log R ≪ log D`; the printed proof only uses upper bounds in terms of `qT ≤ D`. The
restriction `ε ≤ 1/100` keeps condition 2.8 true at the page 52 parameters, which needs
`ε ≤ 1/21`. -/

/-- LEAF: Jutila 1977 page 52, display 3.2, which is Lemma-6 of page 50 with displays 2.8, 2.9,
2.10 at the page 52 parameters, in the page 54 setting: at every zero `ρ` in `R(α, T)` of a
primitive non principal character modulo `q ≤ Q`, with `α ≥ 1 - ε`, one has
`|g(ρ, χ)| ≥ c (φ(q)/q) log D`, provided `D = Q^2 T` exceeds a bound depending on `ε`.
Adaptation, not printed: `D = Q^2 T` in place of `qT`. See the note above. Class HARD. -/
theorem leaf_jutila_detect1129 :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 100 → ∃ c D₀ : ℝ, 0 < c ∧ ∀ α T Q : ℝ, 1 - ε ≤ α → α ≤ 1 → 1 ≤ T →
      D₀ ≤ Q ^ 2 * T → ∀ z ∈ jutilaRect481 α T Q, z.1 ≠ 1 →
        c * ((Nat.totient z.1 : ℝ) / z.1) * Real.log (Q ^ 2 * T) ≤
          ‖jutG1129 ε (Q ^ 2 * T) z‖ := by
  sorry

/-! Note on `leaf_jutila_meansq1129`. Lemma-4 of page 49 is Graham's asymptotic formula for the Barban and Vehov form 2.4 with the
weights 2.5 and 2.6. The mean square bound follows from it by partial summation, since
`1 / b_n ≪ n` on the range once `x ≥ 2 z₁`, which is why the statement carries a threshold `D₀`. -/

/-- LEAF: Jutila 1977 page 52, display 3.6, second step, "the last step by" Lemma-4: uniformly
for `M ≤ z₁` and `N ≥ x`, which contains the ranges 3.4 and 3.5,
`∑_{z₁ < n ≤ x} |a_n|² / b_n ≪ x^(2 - 2α)` with `a_n = a(n) e^(-n/X) n^(-α)` and `b_n` of 3.3.
No zeros and no characters occur. See the note above. Class HARD. CITED: Lemma-4 is quoted by
Jutila from Graham, his reference 5.
WAITING COPY: S. Graham, An asymptotic estimate related to Selberg's sieve, J. Number Theory 10,
1978, not in papers. -/
theorem leaf_jutila_meansq1129 :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 100 → ∃ C D₀ : ℝ, 0 ≤ C ∧ ∀ D α M N : ℝ, D₀ ≤ D → 1 / 2 ≤ α →
      α ≤ 1 → 0 < M → M ≤ jutZ1_1129 ε D → jutx1129 ε D ≤ N →
        ∑ n ∈ jutIdx1129 ε D, jutAco1129 ε D α n ^ 2 / jutB1129 M N n ≤
          C * jutx1129 ε D ^ (2 - 2 * α) := by
  sorry

/-! Note on `leaf_jutila_bilinear_p54_1129`. The printed evaluation for one modulus, pages 52 and 53, which this statement adapts: the
expansion of `B(s, χ)` by Lemma-2, the contour shift to `Re w = -1 + ε` with the bound for
`I_d(s, χ)`, the residue terms, which occur only for `χ_j = χ_k` by primitivity, the sum over `d`
by Lemma-3, the integration over `ξ, η` of displays 3.4 and 3.5, and the well spacing of the
ordinates. The two terms `J log² D` and `J² x^(2α - 2)` are the two terms on the right of the
last display of page 53 after division by `(log D)⁻² x^(2 - 2α)` and by the area of the `ξ, η`
rectangle. The sum over `m` is cut to `z₁ < m ≤ x`, which only lowers the form, all terms being
non negative; a point `(ξ, η)` where a non negative function is at most its average exists. -/

/-- LEAF: Jutila 1977 pages 52 to 54, the upper bound for the bilinear form on the right of
display 3.7 with the weights `C(m, χ)` and `|η_j| = q_j / φ(q_j)` of page 54. This is the part
that page 54 does not print: it only says "starting from (3.7) and arguing as before". It adapts
the printed page 52 and 53 evaluation. Stated after the integration over `ξ, η` of 3.4 and 3.5 as
a mean value: some `M` and `N` in those ranges make the form `≪ J log² D + J² x^(2α - 2)`.
See the note above. Class HARD. -/
theorem leaf_jutila_bilinear_p54_1129 :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 100 → ∃ C D₀ : ℝ, 0 ≤ C ∧ ∀ α T Q : ℝ, 1 - ε ≤ α → α ≤ 1 → 1 ≤ T →
      D₀ ≤ Q ^ 2 * T →
      ∀ S : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ S, z ∈ jutilaRect481 α T Q ∧ z.1 ≠ 1) →
        (∀ z ∈ S, ∀ w ∈ S, z ≠ w →
          (⟨z.1, z.2.1⟩ : Σ r : ℕ, DirichletCharacter ℂ r) = ⟨w.1, w.2.1⟩ →
          1 / Real.log (Q ^ 2 * T) ≤ |z.2.2.im - w.2.2.im|) →
        ∀ η : (Σ r : ℕ, DirichletCharacter ℂ r × ℂ) → ℂ,
          (∀ z ∈ S, ‖η z‖ = (z.1 : ℝ) / Nat.totient z.1) →
          ∃ M N : ℝ, 0 < M ∧ M < N ∧
            jutZ1_1129 ε (Q ^ 2 * T) ^ (1 - ε) ≤ M ∧ M ≤ jutZ1_1129 ε (Q ^ 2 * T) ∧
            jutx1129 ε (Q ^ 2 * T) ≤ N ∧ N ≤ jutx1129 ε (Q ^ 2 * T) ^ (1 + ε) ∧
            ∑ m ∈ jutIdx1129 ε (Q ^ 2 * T), jutB1129 M N m *
                ‖∑ z ∈ S, η z * jutV1129 ε (Q ^ 2 * T) α z m‖ ^ 2 ≤
              C * ((S.card : ℝ) * Real.log (Q ^ 2 * T) ^ 2 +
                (S.card : ℝ) ^ 2 * jutx1129 ε (Q ^ 2 * T) ^ (2 * α - 2)) := by
  sorry

/-- Jutila 1977 page 50, Lemma-6, the proviso "provided that qT exceeds a certain bound,
depending on ε", and page 52, where it is carried silently: for bounded `D = Q^2 T ≤ D₀` a well
spaced system in the rectangle has boundedly many points. PROVED by an elementary count: the
moduli lie in `[1, D₀]`, each has finitely many characters, and for one character the numbers
`⌊t log D⌋` of distinct selected zeros differ and lie in a bounded range of integers. -/
theorem leaf_jutila_wellspaced_smallD1129 :
    ∀ D₀ : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ α T Q : ℝ, 1 ≤ T → Q ^ 2 * T ≤ D₀ →
      ∀ S : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ S, z ∈ jutilaRect481 α T Q ∧ z.1 ≠ 1) →
        (∀ z ∈ S, ∀ w ∈ S, z ≠ w →
          (⟨z.1, z.2.1⟩ : Σ r : ℕ, DirichletCharacter ℂ r) = ⟨w.1, w.2.1⟩ →
          1 / Real.log (Q ^ 2 * T) ≤ |z.2.2.im - w.2.2.im|) →
        (S.card : ℝ) ≤ C := by
  classical
  intro D₀
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = D₀ * Real.log D₀ := ⟨_, rfl⟩
  have hfinA : {c : Σ r : ℕ, DirichletCharacter ℂ r | 1 ≤ c.1 ∧ c.1 ≤ ⌊D₀⌋₊}.Finite := by
    have hsub : {c : Σ r : ℕ, DirichletCharacter ℂ r | 1 ≤ c.1 ∧ c.1 ≤ ⌊D₀⌋₊} ⊆
        ⋃ r ∈ Set.Icc 1 ⌊D₀⌋₊,
          Set.range (Sigma.mk r : DirichletCharacter ℂ r → Σ r : ℕ, DirichletCharacter ℂ r) := by
      rintro ⟨r, χ⟩ ⟨h1, h2⟩
      simp only [Set.mem_iUnion]
      exact ⟨r, ⟨h1, h2⟩, χ, rfl⟩
    refine Set.Finite.subset (Set.Finite.biUnion (Set.finite_Icc 1 ⌊D₀⌋₊) ?_) hsub
    intro r hr
    haveI : NeZero r := ⟨by have := hr.1; omega⟩
    exact Set.finite_range _
  have hfin := hfinA.prod (Set.finite_Icc (-(⌈B⌉₊ : ℤ) - 1) ((⌈B⌉₊ : ℤ) + 1))
  refine ⟨(hfin.toFinset.card : ℝ), by positivity, ?_⟩
  intro α T Q hT hD S hS hsp
  rcases S.eq_empty_or_nonempty with hSe | ⟨z0, hz0⟩
  · rw [hSe, Finset.card_empty, Nat.cast_zero]; positivity
  have hQ2 : (2 : ℝ) ≤ Q := by
    obtain ⟨⟨h1z, hQz, -⟩, hne⟩ := hS z0 hz0
    have : 2 ≤ z0.1 := by omega
    have : (2 : ℝ) ≤ z0.1 := by exact_mod_cast this
    linarith
  have hQ4 : (4 : ℝ) ≤ Q ^ 2 := by nlinarith
  have hQQ : Q ≤ Q ^ 2 := by nlinarith
  have hQD : Q ^ 2 ≤ Q ^ 2 * T := by
    have : Q ^ 2 * 1 ≤ Q ^ 2 * T := mul_le_mul_of_nonneg_left hT (by positivity)
    linarith
  have hTD : T ≤ Q ^ 2 * T := by
    have : 1 * T ≤ Q ^ 2 * T := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = Q ^ 2 * T := ⟨_, rfl⟩
  rw [← hDdef] at hsp hD hQD hTD
  have hD4 : 4 ≤ D := by linarith
  have hL : 0 < Real.log D := Real.log_pos (by linarith)
  have hLD : Real.log D ≤ Real.log D₀ := Real.log_le_log (by linarith) hD
  have hD₀ : 0 ≤ D₀ := by linarith
  obtain ⟨f, hf⟩ : ∃ f : (Σ r : ℕ, DirichletCharacter ℂ r × ℂ) →
      (Σ r : ℕ, DirichletCharacter ℂ r) × ℤ,
      f = fun z => (⟨z.1, z.2.1⟩, ⌊z.2.2.im * Real.log D⌋) := ⟨_, rfl⟩
  have hmaps : ∀ z ∈ S, f z ∈ hfin.toFinset := by
    intro z hz
    obtain ⟨⟨h1z, hQz, -, -, -, -, him⟩, -⟩ := hS z hz
    have habs : |z.2.2.im * Real.log D| ≤ B := by
      rw [abs_mul, abs_of_pos hL, hB]
      exact mul_le_mul (by linarith) hLD hL.le hD₀
    have hBc : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil B
    have hup := (le_abs_self (z.2.2.im * Real.log D)).trans habs
    have hlo := (neg_abs_le (z.2.2.im * Real.log D))
    rw [Set.Finite.mem_toFinset, hf]
    refine ⟨⟨h1z, Nat.le_floor (by linarith)⟩, ?_, ?_⟩
    · apply Int.le_floor.mpr
      push_cast
      linarith
    · have h1 : ((⌊z.2.2.im * Real.log D⌋ : ℤ) : ℝ) ≤ ((⌈B⌉₊ : ℤ) : ℝ) + 1 := by
        have := Int.floor_le (z.2.2.im * Real.log D)
        push_cast
        linarith
      exact_mod_cast h1
  have hinj : Set.InjOn f (S : Set (Σ r : ℕ, DirichletCharacter ℂ r × ℂ)) := by
    intro z hz w hw hzw
    by_contra hne
    rw [hf] at hzw
    simp only [Prod.mk.injEq] at hzw
    have h1 := hsp z hz w hw hne hzw.1
    have h2 := Int.abs_sub_lt_one_of_floor_eq_floor hzw.2
    rw [← sub_mul, abs_mul, abs_of_pos hL] at h2
    rw [div_le_iff₀ hL] at h1
    linarith
  exact_mod_cast Finset.card_le_card_of_injOn f hmaps hinj

/-- Jutila 1977 page 53, the final inequality
`J² log² D ≪ J x^(2 - 2α) log² D + J²`, in abstract form: it gives `J ≤ (2P / c²) x^(2 - 2α)`
once `c² log² D ≥ 2P`. PROVED. -/
theorem jutila_final_ineq1129 (c P L J Xe : ℝ) (hc : 0 < c) (hL : 0 < L) (hJ : 0 < J)
    (hA : (c * L * J) ^ 2 ≤ P * (J * L ^ 2 * Xe + J ^ 2)) (hB : 2 * P ≤ c ^ 2 * L ^ 2) :
    J ≤ 2 * P / c ^ 2 * Xe := by
  have hJ2 : 0 ≤ J ^ 2 := by positivity
  have h1 : 2 * P * J ^ 2 ≤ c ^ 2 * L ^ 2 * J ^ 2 := mul_le_mul_of_nonneg_right hB hJ2
  have h2 : c ^ 2 * J * (L ^ 2 * J) ≤ 2 * P * Xe * (L ^ 2 * J) := by nlinarith
  have h3 : c ^ 2 * J ≤ 2 * P * Xe := le_of_mul_le_mul_right h2 (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- Jutila 1977 pages 52 to 54: with `x = D^(1 + 12δ) log² D` and `1 - δ ≤ α ≤ 1`,
`x^(2 - 2α) ≤ (4 / δ²) D^((2 + 26δ)(1 - α))`. PROVED. -/
theorem jutila_x_pow_le1129 (δ D α : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) (hD : 1 ≤ D)
    (hα : 1 - δ ≤ α) (hα1 : α ≤ 1) :
    jutx1129 δ D ^ (2 - 2 * α) ≤ 4 / δ ^ 2 * D ^ ((2 + 26 * δ) * (1 - α)) := by
  have hD0 : 0 < D := by linarith
  have hlog0 : 0 ≤ Real.log D := Real.log_nonneg hD
  have hlog : Real.log D ≤ D ^ (δ / 2) / (δ / 2) := Real.log_le_rpow_div hD0.le (by positivity)
  have hlog2 : Real.log D ^ 2 ≤ 4 / δ ^ 2 * D ^ δ := by
    have := pow_le_pow_left₀ hlog0 hlog 2
    have e : (D ^ (δ / 2) / (δ / 2)) ^ 2 = 4 / δ ^ 2 * D ^ δ := by
      rw [div_pow, ← Real.rpow_natCast (D ^ (δ / 2)) 2, ← Real.rpow_mul hD0.le]
      have : δ / 2 * ((2 : ℕ) : ℝ) = δ := by push_cast; ring
      rw [this]
      field_simp
      ring
    rwa [e] at this
  have hXpos : 0 < D ^ (1 + 12 * δ) := Real.rpow_pos_of_pos hD0 _
  have hx : jutx1129 δ D ≤ 4 / δ ^ 2 * D ^ (1 + 13 * δ) := by
    unfold jutx1129 jutX1129
    have e : D ^ (1 + 13 * δ) = D ^ (1 + 12 * δ) * D ^ δ := by
      rw [← Real.rpow_add hD0]; congr 1; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hlog2 hXpos.le
    linarith
  have hx0 : 0 ≤ jutx1129 δ D := by
    unfold jutx1129 jutX1129
    positivity
  have he0 : 0 ≤ 2 - 2 * α := by linarith
  have hK1 : (1 : ℝ) ≤ 4 / δ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  calc jutx1129 δ D ^ (2 - 2 * α) ≤ (4 / δ ^ 2 * D ^ (1 + 13 * δ)) ^ (2 - 2 * α) :=
        Real.rpow_le_rpow hx0 hx he0
    _ = (4 / δ ^ 2) ^ (2 - 2 * α) * D ^ ((2 + 26 * δ) * (1 - α)) := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hD0.le _), ← Real.rpow_mul hD0.le]
        congr 2
        ring
    _ ≤ 4 / δ ^ 2 * D ^ ((2 + 26 * δ) * (1 - α)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hD0.le _)
        calc (4 / δ ^ 2) ^ (2 - 2 * α) ≤ (4 / δ ^ 2) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)
          _ = 4 / δ ^ 2 := Real.rpow_one _

/-- Jutila 1977 pages 51 to 54, the bound for the size `J` of a well spaced system, assembled
from the detection bound 3.2, Huxley's form 3.7 of the Halasz inequality, the mean square step of
3.6, the page 54 bilinear bound, the bounded `D` case and the far range leaf. Statement byte
identical to `leaf_jutila_wellspaced_count1129`. No open step in this proof. -/
theorem leaf_jutila_wellspaced_count1129_split :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ α T Q : ℝ, 4 / 5 ≤ α → 1 - ε ≤ α → α ≤ 1 → 1 ≤ T →
      ∀ S : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ S, z ∈ jutilaRect481 α T Q ∧ z.1 ≠ 1) →
        (∀ z ∈ S, ∀ w ∈ S, z ≠ w →
          (⟨z.1, z.2.1⟩ : Σ r : ℕ, DirichletCharacter ℂ r) = ⟨w.1, w.2.1⟩ →
          1 / Real.log (Q ^ 2 * T) ≤ |z.2.2.im - w.2.2.im|) →
        (S.card : ℝ) ≤ C * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := by
  classical
  intro ε hε
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min ε 1 / 100 := ⟨_, rfl⟩
  have hmin0 : 0 < min ε 1 := lt_min hε one_pos
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hδ1 : δ ≤ 1 / 100 := by
    rw [hδdef]; have := min_le_right ε 1; linarith
  have hδε : 26 * δ ≤ ε := by
    rw [hδdef]; have := min_le_left ε 1; linarith
  obtain ⟨C1, hC1, hfar⟩ := leaf_jutila_far_range1129 δ hδ
  obtain ⟨c, Da, hc, hdet⟩ := leaf_jutila_detect1129 δ hδ hδ1
  obtain ⟨C2, Db, hC2, hms⟩ := leaf_jutila_meansq1129 δ hδ hδ1
  obtain ⟨C3, Dc, hC3, hbil⟩ := leaf_jutila_bilinear_p54_1129 δ hδ hδ1
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 2 * (C2 * C3) / c ^ 2 + 1 := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by
    rw [hKdef]
    have : 0 ≤ 2 * (C2 * C3) / c ^ 2 := by positivity
    linarith
  obtain ⟨Dm, hDmdef⟩ : ∃ Dm : ℝ, Dm = max (max Da Db) (max Dc (Real.exp K)) := ⟨_, rfl⟩
  obtain ⟨C4, hC4, hsmall⟩ := leaf_jutila_wellspaced_smallD1129 Dm
  refine ⟨C1 + C4 + 2 * (C2 * C3) / c ^ 2 * (4 / δ ^ 2), by positivity, ?_⟩
  intro α T Q hα45 hαε hα1 hT S hS hsp
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Q ^ 2 * T := ⟨_, rfl⟩
  rw [← hD] at hsp ⊢
  have hK50 : 0 ≤ 2 * (C2 * C3) / c ^ 2 * (4 / δ ^ 2) := by positivity
  rcases S.eq_empty_or_nonempty with hSe | ⟨z0, hz0⟩
  · rw [hSe, Finset.card_empty, Nat.cast_zero]
    have hD0 : 0 ≤ D := by rw [hD]; positivity
    have := Real.rpow_nonneg hD0 ((2 + ε) * (1 - α))
    positivity
  have hQ2 : (2 : ℝ) ≤ Q := by
    obtain ⟨⟨h1z, hQz, -⟩, hne⟩ := hS z0 hz0
    have : 2 ≤ z0.1 := by omega
    have : (2 : ℝ) ≤ z0.1 := by exact_mod_cast this
    linarith
  have hD4 : 4 ≤ D := by
    rw [hD]
    have h4 : (4 : ℝ) ≤ Q ^ 2 := by nlinarith
    have : Q ^ 2 * 1 ≤ Q ^ 2 * T := mul_le_mul_of_nonneg_left hT (by positivity)
    linarith
  have hD1 : 1 ≤ D := by linarith
  have hD0 : 0 < D := by linarith
  have hexp1 : 1 ≤ D ^ ((2 + ε) * (1 - α)) :=
    Real.one_le_rpow hD1 (mul_nonneg (by linarith) (by linarith))
  have hexp0 : 0 ≤ D ^ ((2 + ε) * (1 - α)) := by linarith
  have hJpos : (0 : ℝ) < S.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨z0, hz0⟩
  have hsplit : (C1 + C4 + 2 * (C2 * C3) / c ^ 2 * (4 / δ ^ 2)) * D ^ ((2 + ε) * (1 - α)) =
      C1 * D ^ ((2 + ε) * (1 - α)) + C4 * D ^ ((2 + ε) * (1 - α)) +
        2 * (C2 * C3) / c ^ 2 * (4 / δ ^ 2) * D ^ ((2 + ε) * (1 - α)) := by ring
  have hC1E : 0 ≤ C1 * D ^ ((2 + ε) * (1 - α)) := mul_nonneg hC1 hexp0
  have hC4E : C4 ≤ C4 * D ^ ((2 + ε) * (1 - α)) := le_mul_of_one_le_right hC4 hexp1
  have hK5E : 0 ≤ 2 * (C2 * C3) / c ^ 2 * (4 / δ ^ 2) * D ^ ((2 + ε) * (1 - α)) :=
    mul_nonneg hK50 hexp0
  rw [hsplit]
  -- far range, `α < 1 - δ`
  rcases lt_or_ge α (1 - δ) with hαδ | hαδ
  · have h := hfar α T Q hα45 hαδ hT S (fun z hz => (hS z hz).1)
    rw [← hD] at h
    have hcard : (S.card : ℝ) ≤ ∑ z ∈ S, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ) := by
      have h1 : (S.card : ℝ) = ∑ _z ∈ S, (1 : ℝ) := by simp
      rw [h1]
      refine Finset.sum_le_sum fun z hz => ?_
      exact_mod_cast jutila_rect_order_pos1129 (hS z hz).1 (hS z hz).2
    have hmono : D ^ ((2 + δ) * (1 - α)) ≤ D ^ ((2 + ε) * (1 - α)) :=
      Real.rpow_le_rpow_of_exponent_le hD1
        (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    have hx1 : C1 * D ^ ((2 + δ) * (1 - α)) ≤ C1 * D ^ ((2 + ε) * (1 - α)) :=
      mul_le_mul_of_nonneg_left hmono hC1
    linarith
  -- bounded `D`
  rcases lt_or_ge D Dm with hDm | hDm
  · have h := hsmall α T Q hT (by rw [← hD]; exact hDm.le) S hS (by rw [← hD]; exact hsp)
    linarith
  -- main case
  have hDa : Da ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hDmdef ▸ hDm)
  have hDb : Db ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hDmdef ▸ hDm)
  have hDc : Dc ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hDmdef ▸ hDm)
  have hDK : Real.exp K ≤ D :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hDmdef ▸ hDm)
  have hLK : K ≤ Real.log D := by
    have := Real.log_le_log (Real.exp_pos K) hDK
    rwa [Real.log_exp] at this
  have hL : 0 < Real.log D := by linarith
  -- the coefficients `η_j` of page 54
  obtain ⟨η, hη⟩ : ∃ η : (Σ r : ℕ, DirichletCharacter ℂ r × ℂ) → ℂ, η = fun z =>
      (((z.1 : ℝ) / Nat.totient z.1 : ℝ) : ℂ) *
        (if jutG1129 δ D z = 0 then 1 else ((‖jutG1129 δ D z‖ : ℝ) : ℂ) / jutG1129 δ D z) :=
    ⟨_, rfl⟩
  have hφ : ∀ z ∈ S, (0 : ℝ) < Nat.totient z.1 ∧ (0 : ℝ) < z.1 := by
    intro z hz
    have h1 : 1 ≤ z.1 := (hS z hz).1.1
    exact ⟨by exact_mod_cast Nat.totient_pos.mpr (by omega), by exact_mod_cast h1⟩
  have hηnorm : ∀ z ∈ S, ‖η z‖ = (z.1 : ℝ) / Nat.totient z.1 := by
    intro z hz
    obtain ⟨h1, h2⟩ := hφ z hz
    have hq : 0 ≤ (z.1 : ℝ) / Nat.totient z.1 := by positivity
    rw [hη]
    simp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq]
    by_cases hG : jutG1129 δ D z = 0
    · rw [ite_cond_eq_true _ _ (eq_true hG), norm_one, mul_one]
    · rw [ite_cond_eq_false _ _ (eq_false hG), norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hG),
        mul_one]
  have hηG : ∀ z ∈ S, η z * jutG1129 δ D z =
      (((z.1 : ℝ) / Nat.totient z.1 * ‖jutG1129 δ D z‖ : ℝ) : ℂ) := by
    intro z hz
    rw [hη]
    simp only
    by_cases hG : jutG1129 δ D z = 0
    · rw [ite_cond_eq_true _ _ (eq_true hG), hG, norm_zero]; simp
    · rw [ite_cond_eq_false _ _ (eq_false hG)]
      push_cast
      field_simp
  have hsumG : ∑ z ∈ S, η z * jutG1129 δ D z =
      ((∑ z ∈ S, (z.1 : ℝ) / Nat.totient z.1 * ‖jutG1129 δ D z‖ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl hηG
  -- detection, display 3.2
  have hlow : c * Real.log D * S.card ≤
      ∑ z ∈ S, (z.1 : ℝ) / Nat.totient z.1 * ‖jutG1129 δ D z‖ := by
    have h1 : c * Real.log D * S.card = ∑ _z ∈ S, c * Real.log D := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [h1]
    refine Finset.sum_le_sum fun z hz => ?_
    obtain ⟨hp1, hp2⟩ := hφ z hz
    have hd := hdet α T Q hαδ hα1 hT (by rw [← hD]; exact hDa) z (hS z hz).1 (hS z hz).2
    rw [← hD] at hd
    have hq : 0 ≤ (z.1 : ℝ) / Nat.totient z.1 := by positivity
    have := mul_le_mul_of_nonneg_left hd hq
    have e : (z.1 : ℝ) / Nat.totient z.1 * (c * ((Nat.totient z.1 : ℝ) / z.1) * Real.log D) =
        c * Real.log D := by
      field_simp
    linarith
  have hlow0 : 0 ≤ c * Real.log D * S.card := by positivity
  -- the bilinear bound of page 54 gives `M` and `N`
  obtain ⟨M, N, hM0, hMN, -, hMz, hxN, -, hB⟩ :=
    hbil α T Q hαδ hα1 hT (by rw [← hD]; exact hDc) S hS (by rw [← hD]; exact hsp) η hηnorm
  rw [← hD] at hMz hxN hB
  have hbpos : ∀ n ∈ jutIdx1129 δ D, 0 < jutB1129 M N n := by
    intro n hn
    have := (Finset.mem_Ioc.mp hn).1
    exact jutB_pos1129 M N hM0 hMN n (by omega)
  -- Huxley's form 3.7
  have hH := jutila_halasz37_1129 S (jutIdx1129 δ D) (fun n => ((jutAco1129 δ D α n : ℝ) : ℂ))
    (jutB1129 M N) hbpos (fun z n => jutV1129 δ D α z n) η
  have hrew : ∑ z ∈ S, η z * ∑ n ∈ jutIdx1129 δ D,
      ((jutAco1129 δ D α n : ℝ) : ℂ) * jutV1129 δ D α z n = ∑ z ∈ S, η z * jutG1129 δ D z :=
    Finset.sum_congr rfl fun z _ => by rw [jutG_eq1129 δ D α z]
  rw [hrew, hsumG, Complex.norm_real, Real.norm_eq_abs] at hH
  have hms' := hms D α M N hDb (by linarith) hα1 hM0 hMz hxN
  have hfirst : ∑ n ∈ jutIdx1129 δ D, ‖((jutAco1129 δ D α n : ℝ) : ℂ)‖ ^ 2 / jutB1129 M N n =
      ∑ n ∈ jutIdx1129 δ D, jutAco1129 δ D α n ^ 2 / jutB1129 M N n :=
    Finset.sum_congr rfl fun n _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hfirst] at hH
  have hxpos : 0 < jutx1129 δ D := by
    unfold jutx1129 jutX1129
    have := Real.rpow_pos_of_pos hD0 (1 + 12 * δ)
    positivity
  obtain ⟨Xe, hXe⟩ : ∃ Xe : ℝ, Xe = jutx1129 δ D ^ (2 - 2 * α) := ⟨_, rfl⟩
  have hXe0 : 0 ≤ Xe := by rw [hXe]; exact Real.rpow_nonneg hxpos.le _
  have hXinv : Xe * jutx1129 δ D ^ (2 * α - 2) = 1 := by
    rw [hXe, ← Real.rpow_add hxpos]
    have : 2 - 2 * α + (2 * α - 2) = 0 := by ring
    rw [this, Real.rpow_zero]
  have hsecond0 : 0 ≤ ∑ m ∈ jutIdx1129 δ D, jutB1129 M N m *
      ‖∑ z ∈ S, η z * jutV1129 δ D α z m‖ ^ 2 :=
    Finset.sum_nonneg fun m hm => mul_nonneg (hbpos m hm).le (by positivity)
  rw [← hXe] at hms'
  have hprod := mul_le_mul hms' hB hsecond0 (mul_nonneg hC2 hXe0)
  have hA : (c * Real.log D * S.card) ^ 2 ≤
      C2 * C3 * ((S.card : ℝ) * Real.log D ^ 2 * Xe + (S.card : ℝ) ^ 2) := by
    have h1 : (c * Real.log D * S.card) ^ 2 ≤
        |∑ z ∈ S, (z.1 : ℝ) / Nat.totient z.1 * ‖jutG1129 δ D z‖| ^ 2 :=
      pow_le_pow_left₀ hlow0 (hlow.trans (le_abs_self _)) 2
    have h2 : C2 * Xe * (C3 * ((S.card : ℝ) * Real.log D ^ 2 +
        (S.card : ℝ) ^ 2 * jutx1129 δ D ^ (2 * α - 2))) =
        C2 * C3 * ((S.card : ℝ) * Real.log D ^ 2 * Xe + (S.card : ℝ) ^ 2) := by
      have : C2 * Xe * (C3 * ((S.card : ℝ) * Real.log D ^ 2 +
          (S.card : ℝ) ^ 2 * jutx1129 δ D ^ (2 * α - 2))) =
          C2 * C3 * ((S.card : ℝ) * Real.log D ^ 2 * Xe +
            (S.card : ℝ) ^ 2 * (Xe * jutx1129 δ D ^ (2 * α - 2))) := by ring
      rw [this, hXinv, mul_one]
    linarith [h1.trans (hH.trans hprod)]
  have hBK : 2 * (C2 * C3) ≤ c ^ 2 * Real.log D ^ 2 := by
    have hc2 : 0 < c ^ 2 := by positivity
    have h1 : 2 * (C2 * C3) ≤ c ^ 2 * K := by
      rw [hKdef, mul_add, mul_div_cancel₀ _ hc2.ne']
      linarith
    have h2 : K ≤ Real.log D ^ 2 := by
      have : Real.log D * 1 ≤ Real.log D * Real.log D :=
        mul_le_mul_of_nonneg_left (by linarith) hL.le
      rw [pow_two]
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hc2.le)
  have hfin := jutila_final_ineq1129 c (C2 * C3) (Real.log D) S.card Xe hc hL hJpos hA hBK
  have hxe := jutila_x_pow_le1129 δ D α hδ hδ1 hD1 hαδ hα1
  rw [← hXe] at hxe
  have hmono : D ^ ((2 + 26 * δ) * (1 - α)) ≤ D ^ ((2 + ε) * (1 - α)) :=
    Real.rpow_le_rpow_of_exponent_le hD1
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hP0 : 0 ≤ 2 * (C2 * C3) / c ^ 2 := by positivity
  have h4δ : (0 : ℝ) ≤ 4 / δ ^ 2 := by positivity
  have hstep : 2 * (C2 * C3) / c ^ 2 * Xe ≤
      2 * (C2 * C3) / c ^ 2 * (4 / δ ^ 2) * D ^ ((2 + ε) * (1 - α)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hxe.trans (mul_le_mul_of_nonneg_left hmono h4δ)) hP0
  linarith

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.jutila_halasz37_1129
#print axioms LeanLab.LPZ2007.jutB_pos1129
#print axioms LeanLab.LPZ2007.jutG_eq1129
#print axioms LeanLab.LPZ2007.jutila_rect_order_pos1129
#print axioms LeanLab.LPZ2007.jutila_final_ineq1129
#print axioms LeanLab.LPZ2007.jutila_x_pow_le1129
#print axioms LeanLab.LPZ2007.leaf_jutila_wellspaced_smallD1129
#print axioms LeanLab.LPZ2007.leaf_jutila_wellspaced_count1129_split

import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_iwaniec_lemma8_blocks1129

/-!
A split of the two HARD block leaves `iwaniec_lemma8_block16_1129` and
`iwaniec_lemma8_block17_1129` of `SPLIT_iwaniec_lemma8_blocks1129`, along the printed route of
H. Iwaniec, On zeros of Dirichlet's L series, Invent. Math. 23, 1974, pages 99, 101 and 102, read
on the page images of `papers/Iwaniec1974.pdf`, PDF pages 3, 5 and 6.

The printed route to the per block display of page 102 is Lemma-7 of page 101 for the primitive
character, at the exponent `z` with `q* (|t| + 3) = N^z`, where `q*` is the conductor. Pointwise
in the block `N`, the point `s` and the conductor, three cases occur:
* `z ≥ 1/2` and the Lemma-7 bound `γ_{200z} N^(1 - Re s - ε_{600z})` is at most the target
  `1/(3l)`: PROVED here from the cited Lemma-7 LEAF;
* `z < 1/2`, where Lemma-7 does not apply: PROVED here by the partial summation of page 101
  with `|R(x)| ≤ q*/2`, no cited input; the block is at most `(4/3) N^(-1/4) ≤ 1/(3l)`;
* `z ≥ 1/2` and the Lemma-7 bound exceeds the target: the residual LEAF, class HARD. This is
  exactly the range the printed route does not cover. The printed easy computation of page 101
  claims this range is empty; S14 proved in Lean that the easy computation fails at sample
  points, so the range is believed not empty for `23.1 < log l < 226.35`.

The parameters `d`, `l`, `η`, `θ` are those of the modulus `q` at the height `γ`, as in the parent
leaves. Lemma-7 is used with the `d` of the conductor, which is at most the `d` of `q`.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- Iwaniec 1974 page 99, Lemma 4, the display after the bound: `γ_k = exp (k log² 6k)`. -/
def iwGammaK1129 (k : ℝ) : ℝ := Real.exp (k * Real.log (6 * k) ^ 2)

/-- Iwaniec 1974 page 99, Lemma 4, the display after the bound:
`ε_k = (3k)^(-2) log^(-1) 6k`. -/
def iwEpsK1129 (k : ℝ) : ℝ := ((3 * k) ^ 2)⁻¹ * (Real.log (6 * k))⁻¹

/-- The exponent `z` of Lemma 6 and Lemma 7, pages 99 and 101, `c (|t| + 3) = N^z`, solved for
`z`: `z = log (c (|t| + 3)) / log N`. -/
def iwZexp1129 (c : ℕ) (t : ℝ) (N : ℕ) : ℝ :=
  Real.log ((c : ℝ) * (|t| + 3)) / Real.log (N : ℝ)

/-- `l ≥ 2` from `q ≥ 3`. -/
private lemma bl7_l_ge_two (q : ℕ) (hq : 3 ≤ q) (γ l : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3))) : 2 ≤ l := by
  have hq' : (9 : ℝ) ≤ (q : ℝ) * (|γ| + 3) := by
    have := abs_nonneg γ
    have h3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  have hexp2 : Real.exp 2 < 9 := by
    have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h1]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  rw [hl, Real.le_log_iff_exp_le (by linarith)]
  linarith

private lemma bl7_sum_range_eq {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) :
    ∑ k ∈ Finset.range N, ψ (k : ZMod N) = ∑ x : ZMod N, ψ x := by
  refine Finset.sum_nbij' (fun k => (k : ZMod N)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · intro k _; exact Finset.mem_univ _
  · intro x _; exact Finset.mem_range.mpr (ZMod.val_lt x)
  · intro k hk; exact ZMod.val_cast_of_lt (Finset.mem_range.mp hk)
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro k _; rfl

private lemma bl7_period {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) (hψ : ψ ≠ 1)
    (a : ℕ) : ∑ k ∈ Finset.Ico a (a + N), ψ (k : ZMod N) = 0 := by
  induction a with
  | zero =>
    rw [zero_add, ← Finset.range_eq_Ico, bl7_sum_range_eq]
    exact MulChar.sum_eq_zero_of_ne_one hψ
  | succ a ih =>
    have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)] at ih
    rw [show a + 1 + N = (a + N) + 1 by ring, Finset.sum_Ico_succ_top (by omega)]
    have hp : ((a + N : ℕ) : ZMod N) = (a : ZMod N) := by
      push_cast; rw [ZMod.natCast_self, add_zero]
    rw [hp]
    linear_combination ih

private lemma bl7_norm_sum_le {N : ℕ} (ψ : DirichletCharacter ℂ N) (a b : ℕ) :
    ‖∑ k ∈ Finset.Ico a b, ψ (k : ZMod N)‖ ≤ (b - a : ℕ) := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ Finset.Ico a b, ‖ψ (k : ZMod N)‖ ≤ ∑ k ∈ Finset.Ico a b, (1 : ℝ) :=
        Finset.sum_le_sum (fun k _ => DirichletCharacter.norm_le_one ψ _)
    _ = (b - a : ℕ) := by simp

/-- `|R(x)| ≤ N/2` for a nonprincipal character mod `N`, as on page 101. -/
private lemma bl7_A_bound {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) (hψ : ψ ≠ 1)
    (n : ℕ) : ‖∑ k ∈ Finset.Ico 1 (n + 1), ψ (k : ZMod N)‖ ≤ (N : ℝ) / 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n N with hn | hn
    · have h1 := bl7_norm_sum_le ψ 1 (n + 1)
      have hsplit := Finset.sum_Ico_consecutive (fun k : ℕ => ψ (k : ZMod N))
        (show 1 ≤ n + 1 by omega) (show n + 1 ≤ 1 + N by omega)
      rw [bl7_period ψ hψ 1] at hsplit
      have heq : ∑ k ∈ Finset.Ico 1 (n + 1), ψ (k : ZMod N) =
          -∑ k ∈ Finset.Ico (n + 1) (1 + N), ψ (k : ZMod N) := by
        linear_combination hsplit
      have h2 := bl7_norm_sum_le ψ (n + 1) (1 + N)
      rw [← norm_neg, ← heq] at h2
      have c1 : ((n + 1 - 1 : ℕ) : ℝ) = n := by
        rw [Nat.add_sub_cancel]
      have c2 : ((1 + N - (n + 1) : ℕ) : ℝ) = N - n := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [c1] at h1; rw [c2] at h2
      linarith
    · have hsplit := Finset.sum_Ico_consecutive (fun k : ℕ => ψ (k : ZMod N))
        (show 1 ≤ n - N + 1 by omega) (show n - N + 1 ≤ n + 1 by omega)
      have hz : ∑ k ∈ Finset.Ico (n - N + 1) (n + 1), ψ (k : ZMod N) = 0 := by
        have := bl7_period ψ hψ (n - N + 1)
        rwa [show n - N + 1 + N = n + 1 by omega] at this
      rw [hz, add_zero] at hsplit
      rw [← hsplit]
      have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
      exact ih (n - N) (by omega)

/-- `|a^(-s) - b^(-s)| ≤ (|s|/δ)(a^(-δ) - b^(-δ))` for `1 ≤ a ≤ b`, `0 < δ ≤ Re s`. -/
private lemma bl7_cpow_diff (s : ℂ) (δ : ℝ) (hδ : 0 < δ) (hs : δ ≤ s.re) (a b : ℝ)
    (ha : 1 ≤ a) (hab : a ≤ b) :
    ‖(a : ℂ) ^ (-s) - (b : ℂ) ^ (-s)‖ ≤ ‖s‖ / δ * (a ^ (-δ) - b ^ (-δ)) := by
  have h0 : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]; intro h; linarith [h.1]
  have hs0 : s ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hs; linarith
  have hr : (-s - 1 : ℂ) ≠ -1 := by
    intro h; apply hs0; linear_combination -h
  have hI := integral_cpow (a := a) (b := b) (Or.inr ⟨hr, h0⟩)
  rw [show (-s - 1 + 1 : ℂ) = -s by ring] at hI
  have hkey : (a : ℂ) ^ (-s) - (b : ℂ) ^ (-s) = s * ∫ x in a..b, (x : ℂ) ^ (-s - 1) := by
    rw [hI]; field_simp; ring
  rw [hkey, norm_mul]
  have hδ1 : (-δ - 1 : ℝ) ≠ -1 := by intro h; linarith
  have hJ := integral_rpow (a := a) (b := b) (Or.inr ⟨hδ1, h0⟩)
  rw [show (-δ - 1 + 1 : ℝ) = -δ by ring] at hJ
  have hbound : ‖∫ x in a..b, (x : ℂ) ^ (-s - 1)‖ ≤ ∫ x in a..b, x ^ (-δ - 1) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hab ?_
      (intervalIntegral.intervalIntegrable_rpow (Or.inr h0))
    refine Filter.Eventually.of_forall (fun x hx => ?_)
    have hx1 : 1 ≤ x := by linarith [hx.1]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    apply Real.rpow_le_rpow_of_exponent_le hx1
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]; linarith
  rw [hJ] at hbound
  have he : (b ^ (-δ) - a ^ (-δ)) / -δ = (a ^ (-δ) - b ^ (-δ)) / δ := by
    field_simp; ring
  rw [he] at hbound
  calc ‖s‖ * ‖∫ x in a..b, (x : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * ((a ^ (-δ) - b ^ (-δ)) / δ) :=
        mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
    _ = ‖s‖ / δ * (a ^ (-δ) - b ^ (-δ)) := by ring


/-- Partial summation, finite form. -/
private lemma bl7_abel {N : ℕ} (ψ : DirichletCharacter ℂ N) (s : ℂ) (m K : ℕ) :
    ∑ n ∈ Finset.Ico (m + 1) (m + 1 + K), ψ (n : ZMod N) * (n : ℂ) ^ (-s) =
      (∑ k ∈ Finset.Ico 1 (m + K + 1), ψ (k : ZMod N)) * ((m + 1 + K : ℕ) : ℂ) ^ (-s) -
        (∑ k ∈ Finset.Ico 1 (m + 1), ψ (k : ZMod N)) * ((m + 1 : ℕ) : ℂ) ^ (-s) +
        ∑ j ∈ Finset.range K, (∑ k ∈ Finset.Ico 1 (m + 1 + j + 1), ψ (k : ZMod N)) *
          (((m + 1 + j : ℕ) : ℂ) ^ (-s) - ((m + 1 + (j + 1) : ℕ) : ℂ) ^ (-s)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show m + 1 + (K + 1) = m + 1 + K + 1 by omega, Finset.sum_Ico_succ_top (by omega), ih,
      Finset.sum_range_succ, show m + (K + 1) + 1 = m + 1 + K + 1 by omega,
      Finset.sum_Ico_succ_top (show 1 ≤ m + 1 + K by omega),
      show m + K + 1 = m + 1 + K by omega]
    push_cast
    ring

/-- `4l ≤ E` when `l ≥ 30`, `l ≤ P`, `X^4 = P^3` and `(15/4)^4 X^4 ≤ E`. -/
private lemma bl7_quarter_num (l P X E : ℝ) (hl : 30 ≤ l) (hP : l ≤ P) (hX4 : X ^ 4 = P ^ 3)
    (hE : 15 ^ 4 * (X / 4) ^ 4 ≤ E) : 4 * l ≤ E := by
  have e5 : l ^ 3 ≤ P ^ 3 := pow_le_pow_left₀ (by linarith) hP 3
  have h900 : 900 ≤ l * l := by nlinarith
  have e6 : 4 * l ≤ l ^ 3 := by
    have : l ^ 3 = l * (l * l) := by ring
    rw [this]; nlinarith
  have e7 : (15 : ℝ) ^ 4 * (X / 4) ^ 4 = 50625 / 256 * X ^ 4 := by ring
  have e8 : (0 : ℝ) ≤ P ^ 3 := pow_nonneg (by linarith) 3
  rw [e7, hX4] at hE
  linarith

/-- Partial summation on one block: `|∑_{N ≤ n < M} ψ(n) n^(-s)| ≤ c N^(-σ) (1 + |s|/(2σ))` for a
nonprincipal character mod `c`, by `|R(x)| ≤ c/2`, Iwaniec 1974 page 101. PROVED. -/
theorem iwaniec_block_abel1129 {c : ℕ} [NeZero c] (ψ : DirichletCharacter ℂ c) (hψ : ψ ≠ 1)
    (s : ℂ) (hσ : 0 < s.re) (m K : ℕ) :
    ‖iwPart1122 ψ s (m + 1) (m + 1 + K)‖ ≤
      (c : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-s.re) * (1 + ‖s‖ / (2 * s.re)) := by
  unfold iwPart1122
  rw [bl7_abel ψ s m K]
  have hc : (0 : ℝ) ≤ (c : ℝ) / 2 := by positivity
  have hpow : ∀ n : ℕ, 1 ≤ n → ‖((n : ℕ) : ℂ) ^ (-s)‖ = (n : ℝ) ^ (-s.re) := fun n hn => by
    rw [Complex.norm_natCast_cpow_of_pos (by omega)]; simp
  have hdiff : ∀ a b : ℕ, 1 ≤ a → a ≤ b → ‖((a : ℕ) : ℂ) ^ (-s) - ((b : ℕ) : ℂ) ^ (-s)‖ ≤
      ‖s‖ / s.re * ((a : ℝ) ^ (-s.re) - (b : ℝ) ^ (-s.re)) := fun a b ha hab => by
    have h := bl7_cpow_diff s s.re hσ le_rfl ((a : ℕ) : ℝ) ((b : ℕ) : ℝ)
      (by exact_mod_cast ha) (by exact_mod_cast hab)
    rw [Complex.ofReal_natCast, Complex.ofReal_natCast] at h
    exact h
  have hmono : ((m + 1 + K : ℕ) : ℝ) ^ (-s.re) ≤ ((m + 1 : ℕ) : ℝ) ^ (-s.re) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast (by omega : m + 1 ≤ m + 1 + K))
      (by linarith)
  have hP0 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ (-s.re) := by positivity
  have h1 : ‖(∑ k ∈ Finset.Ico 1 (m + K + 1), ψ (k : ZMod c)) * ((m + 1 + K : ℕ) : ℂ) ^ (-s)‖ ≤
      (c : ℝ) / 2 * ((m + 1 : ℕ) : ℝ) ^ (-s.re) := by
    rw [norm_mul, hpow _ (by omega)]
    exact mul_le_mul (bl7_A_bound ψ hψ (m + K)) hmono (by positivity) hc
  have h2 : ‖(∑ k ∈ Finset.Ico 1 (m + 1), ψ (k : ZMod c)) * ((m + 1 : ℕ) : ℂ) ^ (-s)‖ ≤
      (c : ℝ) / 2 * ((m + 1 : ℕ) : ℝ) ^ (-s.re) := by
    rw [norm_mul, hpow _ (by omega)]
    exact mul_le_mul_of_nonneg_right (bl7_A_bound ψ hψ m) hP0
  have tel := Finset.sum_range_sub' (fun j : ℕ => ((m + 1 + j : ℕ) : ℝ) ^ (-s.re)) K
  simp only [add_zero] at tel
  have hsσ : 0 ≤ ‖s‖ / s.re := div_nonneg (norm_nonneg _) hσ.le
  have h3 : ‖∑ j ∈ Finset.range K, (∑ k ∈ Finset.Ico 1 (m + 1 + j + 1), ψ (k : ZMod c)) *
      (((m + 1 + j : ℕ) : ℂ) ^ (-s) - ((m + 1 + (j + 1) : ℕ) : ℂ) ^ (-s))‖ ≤
      (c : ℝ) / 2 * (‖s‖ / s.re) * ((m + 1 : ℕ) : ℝ) ^ (-s.re) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Finset.range K, ‖(∑ k ∈ Finset.Ico 1 (m + 1 + j + 1), ψ (k : ZMod c)) *
          (((m + 1 + j : ℕ) : ℂ) ^ (-s) - ((m + 1 + (j + 1) : ℕ) : ℂ) ^ (-s))‖
        ≤ ∑ j ∈ Finset.range K, (c : ℝ) / 2 * (‖s‖ / s.re *
          (((m + 1 + j : ℕ) : ℝ) ^ (-s.re) - ((m + 1 + (j + 1) : ℕ) : ℝ) ^ (-s.re))) :=
          Finset.sum_le_sum (fun j _ => by
            rw [norm_mul]
            exact mul_le_mul (bl7_A_bound ψ hψ (m + 1 + j))
              (hdiff (m + 1 + j) (m + 1 + (j + 1)) (by omega) (by omega)) (norm_nonneg _) hc)
      _ = (c : ℝ) / 2 * (‖s‖ / s.re) *
          (((m + 1 : ℕ) : ℝ) ^ (-s.re) - ((m + 1 + K : ℕ) : ℝ) ^ (-s.re)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, tel]; ring
      _ ≤ (c : ℝ) / 2 * (‖s‖ / s.re) * ((m + 1 : ℕ) : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (mul_nonneg hc hsσ)
  have e : ‖s‖ / (2 * s.re) = ‖s‖ / s.re / 2 := by rw [div_div, mul_comm]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3).trans
    (le_of_eq ?_))
  rw [e]; ring

/-- The per block display of page 102 when `z < 1/2`, in a circle of radius `r ≤ η` about
`1 + 5θ + iτ`: `q* (|t| + 3) < N^(1/2)` and the partial summation of page 101 give
`|∑| ≤ (4/3) N^(-1/4) ≤ 1/(3l)`, using `Y ≤ N ≤ Z`, hence `l ≥ 30`, `η ≤ 1/4` and
`N^(1/4) ≥ exp (15 (l log 2l)^(3/4)) ≥ 4l`. PROVED, no cited input. -/
theorem iwaniec_block_small_z1129 (q : ℕ) (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (τ r : ℝ) (hr : r ≤ η)
    (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + (τ : ℂ) * Complex.I) r)
    (N M : ℕ) (hNY : ⌈iwY1122 l⌉₊ ≤ N) (hNd : (∏ p ∈ q.primeFactors, p : ℕ) ^ 100 < N)
    (hNM : N < M) (hM2 : M ≤ 2 * N) (hMZ : M ≤ ⌊iwZ1122 l⌋₊ + 1)
    (hz : iwZexp1129 χ.conductor s.im N < 1 / 2) :
    ‖iwPart1122 χ.primitiveCharacter s N M‖ ≤ 1 / (3 * l) := by
  have hl2 := bl7_l_ge_two q hq γ l hl
  have hL : 1 ≤ Real.log (2 * l) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hlL : 1 ≤ l * Real.log (2 * l) := by nlinarith
  have hX1 : 1 ≤ (l * Real.log (2 * l)) ^ (3 / 4 : ℝ) := Real.one_le_rpow hlL (by norm_num)
  have hYN : iwY1122 l ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNY)
  have hNZ : (N : ℝ) ≤ iwZ1122 l := by
    have h : N ≤ ⌊iwZ1122 l⌋₊ := by omega
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by unfold iwZ1122; exact (Real.exp_pos _).le))
  have hYZ := hYN.trans hNZ
  unfold iwY1122 iwZ1122 at hYZ
  rw [Real.exp_le_exp] at hYZ
  have hl30 : 30 ≤ l := by linarith
  have hsq : 4 ≤ Real.sqrt l := by
    have := Real.sqrt_le_sqrt (show (16 : ℝ) ≤ l by linarith)
    rwa [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have hLp : 1 ≤ Real.log (2 * l) ^ (3 / 4 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hη4 : η ≤ 1 / 4 := by
    rw [hη, one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)
  have hd1 : 1 ≤ (∏ p ∈ q.primeFactors, p : ℕ) :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero))
  have hlogd : 0 ≤ Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hd1)
  have hθ0 : 0 < θ := by
    rw [hθ]; exact one_div_pos.mpr (mul_pos (by norm_num) (by linarith))
  have hθ1 : θ ≤ 1 / 40000 := by
    have e : (4 * 10 ^ 4 : ℝ) = 40000 := by norm_num
    rw [hθ, e]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  rw [Metric.mem_ball, Complex.dist_eq] at hs
  have hre := Complex.abs_re_le_norm (s - (((1 + 5 * θ : ℝ) : ℂ) + (τ : ℂ) * Complex.I))
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, mul_one,
    add_zero] at hre
  have hre' := abs_le.mp (hre.trans (hs.le.trans hr))
  have hσlo : 3 / 4 ≤ s.re := by linarith [hre'.1]
  have hσhi : s.re ≤ 1.26 := by linarith [hre'.2]
  have hdvd := DirichletCharacter.conductor_dvd_level χ
  have hcpos : 1 ≤ χ.conductor := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have : NeZero χ.conductor := ⟨by omega⟩
  have hne : χ.primitiveCharacter ≠ 1 := fun h1 => hχ (by
    rw [← DirichletCharacter.changeLevel_primitiveCharacter χ, h1, map_one])
  have hN2 : 2 ≤ N := by
    have : 1 ≤ (∏ p ∈ q.primeFactors, p : ℕ) ^ 100 := Nat.one_le_pow _ _ hd1
    omega
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  obtain ⟨K, rfl⟩ : ∃ K, M = m + 1 + K := ⟨M - (m + 1), by omega⟩
  refine (iwaniec_block_abel1129 χ.primitiveCharacter hne s (by linarith) m K).trans ?_
  have hn1 : (1 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < m + 1)
  have hn0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by linarith
  have hc1 : (1 : ℝ) ≤ (χ.conductor : ℝ) := by exact_mod_cast hcpos
  have habs := abs_nonneg s.im
  have hA0 : 0 < (χ.conductor : ℝ) * (|s.im| + 3) := by nlinarith
  unfold iwZexp1129 at hz
  rw [div_lt_iff₀ (Real.log_pos hn1)] at hz
  have hAlt : (χ.conductor : ℝ) * (|s.im| + 3) < ((m + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.exp_log hA0, Real.rpow_def_of_pos hn0, Real.exp_lt_exp]
    linarith
  have hfac : 1 + ‖s‖ / (2 * s.re) ≤ 4 / 3 * (|s.im| + 3) := by
    have h1 : ‖s‖ / (2 * s.re) ≤ ‖s‖ := div_le_self (norm_nonneg _) (by linarith)
    have h2 := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos (by linarith : (0 : ℝ) < s.re)] at h2
    linarith
  have hpow1 : ((m + 1 : ℕ) : ℝ) ^ (-s.re) ≤ ((m + 1 : ℕ) : ℝ) ^ (-(3 / 4) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1.le (by linarith)
  have hquarter : 4 * l ≤ ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
    have hY4 : (iwY1122 l) ^ (1 / 4 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by unfold iwY1122; exact (Real.exp_pos _).le) hYN (by norm_num)
    unfold iwY1122 at hY4
    rw [← Real.exp_mul] at hY4
    refine le_trans ?_ hY4
    have e1 : Real.exp (60 * (l * Real.log (2 * l)) ^ (3 / 4 : ℝ) * (1 / 4)) =
        Real.exp (15 * (l * Real.log (2 * l)) ^ (3 / 4 : ℝ) / 4) ^ 4 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have e2 : 15 * (l * Real.log (2 * l)) ^ (3 / 4 : ℝ) / 4 ≤
        Real.exp (15 * (l * Real.log (2 * l)) ^ (3 / 4 : ℝ) / 4) := by
      linarith [Real.add_one_le_exp (15 * (l * Real.log (2 * l)) ^ (3 / 4 : ℝ) / 4)]
    have e3 := pow_le_pow_left₀ (by linarith) e2 4
    rw [mul_div_assoc, mul_pow] at e3
    have e4 : ((l * Real.log (2 * l)) ^ (3 / 4 : ℝ)) ^ 4 = (l * Real.log (2 * l)) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    rw [e1, mul_div_assoc]
    exact bl7_quarter_num l _ _ _ hl30 (by nlinarith) e4 e3
  have hQ0 : 0 < ((m + 1 : ℕ) : ℝ) ^ (-(3 / 4) : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hPQ : ((m + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-(3 / 4) : ℝ) =
      (((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
    rw [← Real.rpow_add hn0, ← Real.rpow_neg hn0.le]; congr 1; norm_num
  have hinv : (((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ))⁻¹ ≤ (4 * l)⁻¹ :=
    inv_anti₀ (by linarith) hquarter
  have hfin : (4 / 3 : ℝ) * (4 * l)⁻¹ = 1 / (3 * l) := by
    field_simp
  calc (χ.conductor : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-s.re) * (1 + ‖s‖ / (2 * s.re))
      ≤ (χ.conductor : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-(3 / 4) : ℝ) * (4 / 3 * (|s.im| + 3)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow1 (by linarith)) hfac
          (add_nonneg zero_le_one (div_nonneg (norm_nonneg _) (by linarith)))
          (mul_nonneg (by linarith) hQ0.le)
    _ = 4 / 3 * ((χ.conductor : ℝ) * (|s.im| + 3) * ((m + 1 : ℕ) : ℝ) ^ (-(3 / 4) : ℝ)) := by ring
    _ ≤ 4 / 3 * (((m + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-(3 / 4) : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAlt.le hQ0.le) (by norm_num)
    _ = 4 / 3 * (((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by rw [hPQ]
    _ ≤ 4 / 3 * (4 * l)⁻¹ := mul_le_mul_of_nonneg_left hinv (by norm_num)
    _ = 1 / (3 * l) := hfin

/-- LEAF: Iwaniec 1974 page 101, Lemma 7, as printed: `χ` primitive mod `q`,
`d^100 < N < N' ≤ 2N`, `q (|t| + 3) = N^z`, `z ≥ 1/2`, `Re s > 0`, then
`|∑_N^{N'} χ(n) n^(-s)| < γ_{200z} N^(1 - Re s - ε_{600z})`.
Class: HARD.
`d` is the product of the primes dividing `q`, `t = Im s`, `γ_k`, `ε_k` as in Lemma 4, page 99.
The sum is over `N ≤ n < M`, `N < M ≤ 2N`; this adds only the trivial single term block. The
weak inequality is asked. Rests on Lemma 6 and Vinogradov's Lemmas 4 and 5, CITED.
WAITING COPY: Vinogradov, Izv. Akad. Nauk SSSR Ser. Mat. 15, 1951, Iwaniec reference 4. -/
theorem iwaniec_lemma7_1129 (c : ℕ) (ψ : DirichletCharacter ℂ c) (hψ : ψ.IsPrimitive)
    (s : ℂ) (hs : 0 < s.re) (z : ℝ) (hz : 1 / 2 ≤ z) (N M : ℕ)
    (hNd : (∏ p ∈ c.primeFactors, p : ℕ) ^ 100 < N) (hNM : N < M) (hM2 : M ≤ 2 * N)
    (hqz : (c : ℝ) * (|s.im| + 3) = (N : ℝ) ^ z) :
    ‖iwPart1122 ψ s N M‖ ≤
      iwGammaK1129 (200 * z) * (N : ℝ) ^ (1 - s.re - iwEpsK1129 (600 * z)) := by
  sorry

/-- LEAF: Iwaniec 1974 page 102, the per block display of the proof of Lemma 8 in the circle of
display (16), restricted to the residual range that the printed route through Lemma 7 does not
cover: `z ≥ 1/2` and the Lemma 7 bound `γ_{200z} N^(1 - Re s - ε_{600z})` above the target
`1/(3l)`, with `q* (|t| + 3) = N^z` for the conductor `q*`.
Class: HARD.
QUESTION: is the block bound true on this range? The printed easy computation of page 101 says
the range is empty; S14 proved in Lean that it fails at `l = exp 40 / 2` and `l = exp 100 / 2`.
WAITING COPY: Vinogradov, Izv. Akad. Nauk SSSR Ser. Mat. 15, 1951, Iwaniec reference 4. -/
theorem iwaniec_block16_residual1129 (q : ℕ) (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + (γ : ℂ) * Complex.I) η)
    (N M : ℕ) (hNY : ⌈iwY1122 l⌉₊ ≤ N) (hNd : (∏ p ∈ q.primeFactors, p : ℕ) ^ 100 < N)
    (hNM : N < M) (hM2 : M ≤ 2 * N) (hMZ : M ≤ ⌊iwZ1122 l⌋₊ + 1)
    (hz : 1 / 2 ≤ iwZexp1129 χ.conductor s.im N)
    (hres : 1 / (3 * l) < iwGammaK1129 (200 * iwZexp1129 χ.conductor s.im N) *
      (N : ℝ) ^ (1 - s.re - iwEpsK1129 (600 * iwZexp1129 χ.conductor s.im N))) :
    ‖iwPart1122 χ.primitiveCharacter s N M‖ ≤ 1 / (3 * l) := by
  have hσ : 0 < s.re :=
    iwaniec_circle_re_pos1129 q hq γ l η θ hl hη hθ s γ η le_rfl hs
  have hd1 : 1 ≤ (∏ p ∈ q.primeFactors, p : ℕ) :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero))
  have hN2 : 2 ≤ N := by
    have : 1 ≤ (∏ p ∈ q.primeFactors, p : ℕ) ^ 100 := Nat.one_le_pow _ _ hd1
    omega
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  obtain ⟨K, rfl⟩ : ∃ K, M = m + 1 + K := ⟨M - (m + 1), by omega⟩
  have hdvd := DirichletCharacter.conductor_dvd_level χ
  have hcpos : 1 ≤ χ.conductor := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have : NeZero χ.conductor := ⟨by omega⟩
  have hne : χ.primitiveCharacter ≠ 1 := fun h1 => hχ (by
    rw [← DirichletCharacter.changeLevel_primitiveCharacter χ, h1, map_one])
  have habel := iwaniec_block_abel1129 χ.primitiveCharacter hne s hσ m K
  have hnotB : ¬ (iwGammaK1129 (200 * iwZexp1129 χ.conductor s.im N) *
      (N : ℝ) ^ (1 - s.re - iwEpsK1129 (600 * iwZexp1129 χ.conductor s.im N)) ≤
      1 / (3 * l)) := by
    intro hB
    exact (not_lt_of_ge hB) hres
  sorry

/-- LEAF: Iwaniec 1974 page 102, the per block display of the proof of Lemma 8 as page 103 uses
it for display (17), bound `2/(3l)`, restricted to the residual range that the printed route
through Lemma 7 does not cover: `z ≥ 1/2` and the Lemma 7 bound above the target `2/(3l)`.
Class: HARD.
QUESTION: the same as for the circle (16) residual LEAF.
WAITING COPY: Vinogradov 1951, Iwaniec reference 4. -/
theorem iwaniec_block17_residual1129 (q : ℕ) (hq : 3 ≤ q) (ψ : DirichletCharacter ℂ q)
    (hψ : ψ ≠ 1) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) (η / 2))
    (N M : ℕ) (hNY : ⌈iwY1122 l⌉₊ ≤ N) (hNd : (∏ p ∈ q.primeFactors, p : ℕ) ^ 100 < N)
    (hNM : N < M) (hM2 : M ≤ 2 * N) (hMZ : M ≤ ⌊iwZ1122 l⌋₊ + 1)
    (hz : 1 / 2 ≤ iwZexp1129 ψ.conductor s.im N)
    (hres : 2 / (3 * l) < iwGammaK1129 (200 * iwZexp1129 ψ.conductor s.im N) *
      (N : ℝ) ^ (1 - s.re - iwEpsK1129 (600 * iwZexp1129 ψ.conductor s.im N))) :
    ‖iwPart1122 ψ.primitiveCharacter s N M‖ ≤ 2 / (3 * l) := by
  sorry

/-- In both circles `Re s > 0`: `η ≤ 1`, `θ > 0`, and the radius is at most `η`. PROVED. -/
theorem iwaniec_circle_re_pos1129 (q : ℕ) (hq : 3 ≤ q) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (τ r : ℝ) (hr : r ≤ η)
    (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + (τ : ℂ) * Complex.I) r) : 0 < s.re := by
  have hl2 := bl7_l_ge_two q hq γ l hl
  have hL : 1 ≤ Real.log (2 * l) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hsq : 1 ≤ Real.sqrt l := by
    rw [Real.one_le_sqrt]; linarith
  have hX : 1 ≤ Real.log (2 * l) ^ (3 / 4 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hη1 : η ≤ 1 := by
    rw [hη]
    apply inv_le_one_of_one_le₀
    nlinarith
  have hd1 : 1 ≤ (∏ p ∈ q.primeFactors, p : ℕ) :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero))
  have hlogd : 0 ≤ Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hd1)
  have hP : 0 < (l * Real.log (2 * l)) ^ (3 / 4 : ℝ) :=
    Real.rpow_pos_of_pos (by nlinarith) _
  have hθ0 : 0 < θ := by
    rw [hθ]; positivity
  rw [Metric.mem_ball, Complex.dist_eq] at hs
  have hre := Complex.abs_re_le_norm (s - (((1 + 5 * θ : ℝ) : ℂ) + (τ : ℂ) * Complex.I))
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, mul_one,
    zero_mul, add_zero] at hre
  have := abs_le.mp (hre.trans (hs.le.trans hr))
  linarith [this.1]

/-- The `d` of the conductor is at most the `d` of the modulus. -/
private lemma bl7_rad_le {q : ℕ} (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q) :
    (∏ p ∈ χ.conductor.primeFactors, p : ℕ) ≤ (∏ p ∈ q.primeFactors, p : ℕ) := by
  have hdvd := DirichletCharacter.conductor_dvd_level χ
  apply Finset.prod_le_prod_of_subset_of_one_le
    (Nat.primeFactors_mono hdvd (by omega))
  intro p hp _
  exact (Nat.prime_of_mem_primeFactors hp).one_lt.le

/-- The exponent `z` solves `c (|t| + 3) = N^z` when `c ≥ 1` and `N ≥ 2`. -/
private lemma bl7_zexp (c : ℕ) (hc : 1 ≤ c) (t : ℝ) (N : ℕ) (hN : 2 ≤ N) :
    (c : ℝ) * (|t| + 3) = (N : ℝ) ^ iwZexp1129 c t N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hlog : Real.log (N : ℝ) ≠ 0 := (Real.log_pos hN1).ne'
  have hA : 0 < (c : ℝ) * (|t| + 3) := by
    have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
    have := abs_nonneg t
    nlinarith
  unfold iwZexp1129
  rw [Real.rpow_def_of_pos hN0, mul_div_cancel₀ _ hlog, Real.exp_log hA]

/-- The printed route, page 102: a block with `z ≥ 1/2` whose Lemma 7 bound is at most `B` is at
most `B`, for the primitive character inducing `χ`, with the `d` of `q`. PROVED from the cited
Lemma 7 LEAF. -/
theorem iwaniec_block_of_lemma7_1129 (q : ℕ) (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q)
    (s : ℂ) (hs : 0 < s.re) (N M : ℕ)
    (hNd : (∏ p ∈ q.primeFactors, p : ℕ) ^ 100 < N) (hNM : N < M) (hM2 : M ≤ 2 * N) (B : ℝ)
    (hz : 1 / 2 ≤ iwZexp1129 χ.conductor s.im N)
    (hB : iwGammaK1129 (200 * iwZexp1129 χ.conductor s.im N) *
      (N : ℝ) ^ (1 - s.re - iwEpsK1129 (600 * iwZexp1129 χ.conductor s.im N)) ≤ B) :
    ‖iwPart1122 χ.primitiveCharacter s N M‖ ≤ B := by
  have hdvd := DirichletCharacter.conductor_dvd_level χ
  have hc : 1 ≤ χ.conductor := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have hd1 : 1 ≤ (∏ p ∈ q.primeFactors, p : ℕ) :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero))
  have hN2 : 2 ≤ N := by
    have : 1 ≤ (∏ p ∈ q.primeFactors, p : ℕ) ^ 100 := Nat.one_le_pow _ _ hd1
    omega
  have hNd' : (∏ p ∈ χ.conductor.primeFactors, p : ℕ) ^ 100 < N :=
    lt_of_le_of_lt (Nat.pow_le_pow_left (bl7_rad_le hq χ) 100) hNd
  exact (iwaniec_lemma7_1129 χ.conductor χ.primitiveCharacter
    (DirichletCharacter.primitiveCharacter_isPrimitive χ) s hs _ hz N M hNd' hNM hM2
    (bl7_zexp χ.conductor hc s.im N hN2)).trans hB

/-- The leaf `iwaniec_lemma8_block16_1129` of `SPLIT_iwaniec_lemma8_blocks1129`, byte identical
statement, from the cited Lemma 7 LEAF, the proved small `z` case and the residual LEAF. -/
theorem iwaniec_lemma8_block16_1129_split (q : ℕ) (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + (γ : ℂ) * Complex.I) η)
    (N M : ℕ) (hNY : ⌈iwY1122 l⌉₊ ≤ N) (hNd : (∏ p ∈ q.primeFactors, p : ℕ) ^ 100 < N)
    (hNM : N < M) (hM2 : M ≤ 2 * N) (hMZ : M ≤ ⌊iwZ1122 l⌋₊ + 1) :
    ‖iwPart1122 χ.primitiveCharacter s N M‖ ≤ 1 / (3 * l) := by
  rcases lt_or_ge (iwZexp1129 χ.conductor s.im N) (1 / 2) with hz | hz
  · exact iwaniec_block_small_z1129 q hq χ hχ γ l η θ hl hη hθ s γ η le_rfl hs N M hNY hNd hNM hM2
      hMZ hz
  · rcases lt_or_ge (1 / (3 * l)) (iwGammaK1129 (200 * iwZexp1129 χ.conductor s.im N) *
      (N : ℝ) ^ (1 - s.re - iwEpsK1129 (600 * iwZexp1129 χ.conductor s.im N))) with hres | hB
    · exact iwaniec_block16_residual1129 q hq χ hχ γ l η θ hl hη hθ s hs N M hNY hNd hNM hM2
        hMZ hz hres
    · exact iwaniec_block_of_lemma7_1129 q hq χ s
        (iwaniec_circle_re_pos1129 q hq γ l η θ hl hη hθ s γ η le_rfl hs) N M hNd hNM hM2 _ hz hB

/-- The leaf `iwaniec_lemma8_block17_1129` of `SPLIT_iwaniec_lemma8_blocks1129`, byte identical
statement, from the cited Lemma 7 LEAF, the proved small `z` case and the residual LEAF. -/
theorem iwaniec_lemma8_block17_1129_split (q : ℕ) (hq : 3 ≤ q) (ψ : DirichletCharacter ℂ q)
    (hψ : ψ ≠ 1) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) (η / 2))
    (N M : ℕ) (hNY : ⌈iwY1122 l⌉₊ ≤ N) (hNd : (∏ p ∈ q.primeFactors, p : ℕ) ^ 100 < N)
    (hNM : N < M) (hM2 : M ≤ 2 * N) (hMZ : M ≤ ⌊iwZ1122 l⌋₊ + 1) :
    ‖iwPart1122 ψ.primitiveCharacter s N M‖ ≤ 2 / (3 * l) := by
  have hη0 : 0 ≤ η := by
    rw [hη]
    exact inv_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (Real.log_nonneg
      (by have := bl7_l_ge_two q hq γ l hl; linarith)) _))
  rcases lt_or_ge (iwZexp1129 ψ.conductor s.im N) (1 / 2) with hz | hz
  · have h1 := iwaniec_block_small_z1129 q hq ψ hψ γ l η θ hl hη hθ s (2 * γ) (η / 2)
      (by linarith) hs N M hNY hNd hNM hM2 hMZ hz
    have hl2 := bl7_l_ge_two q hq γ l hl
    refine h1.trans ?_
    exact div_le_div_of_nonneg_right (by norm_num) (by linarith)
  · rcases lt_or_ge (2 / (3 * l)) (iwGammaK1129 (200 * iwZexp1129 ψ.conductor s.im N) *
      (N : ℝ) ^ (1 - s.re - iwEpsK1129 (600 * iwZexp1129 ψ.conductor s.im N))) with hres | hB
    · exact iwaniec_block17_residual1129 q hq ψ hψ γ l η θ hl hη hθ s hs N M hNY hNd hNM hM2
        hMZ hz hres
    · exact iwaniec_block_of_lemma7_1129 q hq ψ s
        (iwaniec_circle_re_pos1129 q hq γ l η θ hl hη hθ s (2 * γ) (η / 2) (by linarith) hs)
        N M hNd hNM hM2 _ hz hB

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.iwaniec_lemma8_block16_1129_split
#print axioms LeanLab.LPZ2007.iwaniec_lemma8_block17_1129_split
#print axioms LeanLab.LPZ2007.iwaniec_block_of_lemma7_1129
#print axioms LeanLab.LPZ2007.iwaniec_circle_re_pos1129
#print axioms LeanLab.LPZ2007.iwaniec_block_abel1129
#print axioms LeanLab.LPZ2007.iwaniec_block_small_z1129

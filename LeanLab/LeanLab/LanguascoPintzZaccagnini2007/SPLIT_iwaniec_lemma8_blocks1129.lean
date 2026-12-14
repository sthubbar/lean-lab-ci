import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_iwaniec_lemma8_1122

/-!
A split of the two HARD block leaves `iwaniec_lemma8_blocks16_1122` and
`iwaniec_lemma8_blocks17_1122` of `SPLIT_iwaniec_lemma8_1122`, along the proof of Lemma 8 on
pages 101 and 102 of H. Iwaniec, On zeros of Dirichlet's L series, Invent. Math. 23, 1974,
97 to 104, read on the page images of `papers/Iwaniec1974.pdf` at 300 dpi.

The printed step, page 102: "It follows from Lemmata 6 and 7 that if `d^100 < N < N' ≤ 2N`,
`Y ≤ N ≤ Z` we have `|∑_N^{N'} χ(n) n^(-s)| < γ_{200 z₁} Y^(η - ε_{600 z₁}) < 1/(3l)`", then the
middle range is cut into at most `2l / log 2` such blocks.

PROVED here, with no open leaf:
* `iwaniec_lemma8_dyadic1129`, the dyadic decomposition: a range `[a, b)` with `b ≤ a 2^k` is cut
  into at most `k` blocks `[N, M)` with `a ≤ N < M ≤ 2N`, `M ≤ b`, any character, any `s`;
* the count: when the range is not empty one has `Y ≤ Z`, hence `l ≥ 30`, and
  `k = clog₂ (⌊Z⌋ + 1)` blocks suffice with `k ≤ 3l`, the role of the printed `2l / log 2`;
* the empty case `a = ⌊Z⌋ + 1`, which covers every `q`, `γ` with `Y > Z`, so small `q` is safe;
* the summation `k · 1/(3l) ≤ 1` and `k · 2/(3l) ≤ 2`.

Open: one cited LEAF per circle, the per block display of page 102 itself.

The printed route to that display does not work for every `l`. The "easy computation" of page
101, `η < ε_{600 z₁}` and `3 l γ_{200 z₁} Y^(η - ε_{600 z₁}) < 1` with `z₁ = l / log Y`,
`γ_k = exp (k log² 6k)`, `ε_k = (3k)^(-2) log^(-1) 6k`, is FALSE in floating point for
`23.1 < log l < 226.35`, and `Y ≤ Z` already holds from `log l ≈ 23.1` on. So a LEAF stating the
easy computation would be false; none is stated. The per block LEAFs below are the printed
display, believed true, but their printed justification covers only `log l ≥ 226.35`. See the
notes file `notes/fable-20261129/LanguascoPintzZaccagnini2007-blocks.md`.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

private lemma blk_part_empty {N : ℕ} (ψ : DirichletCharacter ℂ N) (s : ℂ) {a b : ℕ}
    (h : b ≤ a) : iwPart1122 ψ s a b = 0 := by
  unfold iwPart1122
  rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty]

private lemma blk_part_add {N : ℕ} (ψ : DirichletCharacter ℂ N) (s : ℂ) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    iwPart1122 ψ s a c = iwPart1122 ψ s a b + iwPart1122 ψ s b c := by
  unfold iwPart1122
  rw [Finset.sum_Ico_consecutive _ hab hbc]

/-- The dyadic decomposition of page 102: if every block `[N, M)` with `a ≤ N < M ≤ 2N`,
`M ≤ b` has `|∑_{N ≤ n < M} ψ(n) n^(-s)| ≤ B`, and `b ≤ a 2^k`, then
`|∑_{a ≤ n < b} ψ(n) n^(-s)| ≤ k B`. PROVED. -/
theorem iwaniec_lemma8_dyadic1129 {N : ℕ} (ψ : DirichletCharacter ℂ N) (s : ℂ) (B : ℝ)
    (hB : 0 ≤ B) :
    ∀ (k a b : ℕ), 1 ≤ a → b ≤ a * 2 ^ k →
      (∀ n m : ℕ, a ≤ n → n < m → m ≤ 2 * n → m ≤ b → ‖iwPart1122 ψ s n m‖ ≤ B) →
      ‖iwPart1122 ψ s a b‖ ≤ k * B := by
  intro k
  induction k with
  | zero =>
    intro a b _ hb _
    rw [blk_part_empty ψ s (by simpa using hb), norm_zero]
    simp
  | succ k ih =>
    intro a b ha hb hblk
    rcases le_or_gt b a with hba | hab
    · rw [blk_part_empty ψ s hba, norm_zero]
      positivity
    · set c := min (2 * a) b with hc
      have hac : a < c := by omega
      have hcb : c ≤ b := min_le_right _ _
      have hc2 : c ≤ 2 * a := min_le_left _ _
      rw [blk_part_add ψ s hac.le hcb]
      have h1 := hblk a c le_rfl hac hc2 hcb
      have hbc : b ≤ c * 2 ^ k := by
        rcases le_total (2 * a) b with h | h
        · have hce : c = 2 * a := min_eq_left h
          rw [hce]
          calc b ≤ a * 2 ^ (k + 1) := hb
            _ = 2 * a * 2 ^ k := by ring
        · have hce : c = b := min_eq_right h
          rw [hce]
          exact Nat.le_mul_of_pos_right _ (by positivity)
      have h2 := ih c b (by omega) hbc
        (fun n m hn hnm hm hmb => hblk n m (by omega) hnm hm hmb)
      calc ‖iwPart1122 ψ s a c + iwPart1122 ψ s c b‖
          ≤ ‖iwPart1122 ψ s a c‖ + ‖iwPart1122 ψ s c b‖ := norm_add_le _ _
        _ ≤ B + k * B := add_le_add h1 h2
        _ = ((k + 1 : ℕ) : ℝ) * B := by push_cast; ring

/-- `l ≥ 2` from `q ≥ 3`. -/
private lemma blk_l_ge_two (q : ℕ) (hq : 3 ≤ q) (γ l : ℝ)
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

/-- If `Y ≤ Z` then `l ≥ 30`: `60 (l log 2l)^(3/4) ≤ 2l` and `l log 2l ≥ 1`. -/
private lemma blk_l_large (q : ℕ) (hq : 3 ≤ q) (γ l : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3))) (hYZ : iwY1122 l ≤ iwZ1122 l) : 30 ≤ l := by
  have hl2 := blk_l_ge_two q hq γ l hl
  have hL : 1 ≤ Real.log (2 * l) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have h1 : 1 ≤ l * Real.log (2 * l) := by nlinarith
  have hX : 1 ≤ (l * Real.log (2 * l)) ^ (3 / 4 : ℝ) := Real.one_le_rpow h1 (by norm_num)
  unfold iwY1122 iwZ1122 at hYZ
  rw [Real.exp_le_exp] at hYZ
  linarith

/-- The count of blocks: `k = clog₂ (⌊Z⌋ + 1)` satisfies `k ≤ 3l` once `l ≥ 20`, since
`2^(k-1) < ⌊Z⌋ + 1 ≤ 2Z` gives `k < 2 + 2l / log 2`. -/
private lemma blk_count (l : ℝ) (hl : 20 ≤ l) :
    ((Nat.clog 2 (⌊iwZ1122 l⌋₊ + 1) : ℕ) : ℝ) ≤ 3 * l := by
  set k := Nat.clog 2 (⌊iwZ1122 l⌋₊ + 1) with hk
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · rw [h0]; push_cast; linarith
  · have hZ1 : 1 ≤ iwZ1122 l := by unfold iwZ1122; exact Real.one_le_exp (by linarith)
    have hfl : 1 ≤ ⌊iwZ1122 l⌋₊ := Nat.le_floor (by simpa using hZ1)
    have hlt : 2 ^ (k - 1) < ⌊iwZ1122 l⌋₊ + 1 := by
      have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := ⌊iwZ1122 l⌋₊ + 1)
        (by omega)
      rw [← hk] at this
      simpa [Nat.pred_eq_sub_one] using this
    have hltR : (2 : ℝ) ^ (k - 1) < (⌊iwZ1122 l⌋₊ : ℝ) + 1 := by exact_mod_cast hlt
    have hflZ : (⌊iwZ1122 l⌋₊ : ℝ) ≤ iwZ1122 l := Nat.floor_le (by linarith)
    have h2Z : (2 : ℝ) ^ (k - 1) < 2 * iwZ1122 l := by linarith
    have hlog := Real.log_lt_log (by positivity) h2Z
    rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)] at hlog
    unfold iwZ1122 at hlog
    rw [Real.log_exp] at hlog
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hk1] at hlog
    have h2a := Real.log_two_gt_d9
    have h2b := Real.log_two_lt_d9
    by_contra hcon
    push Not at hcon
    nlinarith

/-- From `⌈Y⌉₊ ≤ a ≤ ⌊Z⌋₊` one gets `Y ≤ Z`. -/
private lemma blk_YZ (l : ℝ) (a : ℕ) (haY : ⌈iwY1122 l⌉₊ ≤ a) (haZ : a ≤ ⌊iwZ1122 l⌋₊) :
    iwY1122 l ≤ iwZ1122 l := by
  have h1 := Nat.le_ceil (iwY1122 l)
  have h2 : (⌈iwY1122 l⌉₊ : ℝ) ≤ (⌊iwZ1122 l⌋₊ : ℝ) := by exact_mod_cast haY.trans haZ
  have h3 : (⌊iwZ1122 l⌋₊ : ℝ) ≤ iwZ1122 l :=
    Nat.floor_le (by unfold iwZ1122; exact (Real.exp_pos _).le)
  linarith

/-- The summation of page 102 for any per block bound `c/(3l)`: if the range is not empty,
`k ≤ 3l` blocks of size at most `c/(3l)` give at most `c`; the empty range gives `0`. PROVED. -/
theorem iwaniec_lemma8_blocksum1129 {N : ℕ} (ψ : DirichletCharacter ℂ N) (s : ℂ) (q : ℕ)
    (hq : 3 ≤ q) (γ l c : ℝ) (hl : l = Real.log ((q : ℝ) * (|γ| + 3))) (hc : 0 ≤ c)
    (a : ℕ) (haY : ⌈iwY1122 l⌉₊ ≤ a) (ha1 : 1 ≤ a) (haZ : a ≤ ⌊iwZ1122 l⌋₊ + 1)
    (hblk : ∀ n m : ℕ, a ≤ n → n < m → m ≤ 2 * n → m ≤ ⌊iwZ1122 l⌋₊ + 1 →
      ‖iwPart1122 ψ s n m‖ ≤ c / (3 * l)) :
    ‖iwPart1122 ψ s a (⌊iwZ1122 l⌋₊ + 1)‖ ≤ c := by
  rcases Nat.lt_or_ge a (⌊iwZ1122 l⌋₊ + 1) with haZ' | haZ'
  · have hYZ := blk_YZ l a haY (by omega)
    have hl30 := blk_l_large q hq γ l hl hYZ
    have hk := blk_count l (by linarith)
    have hb : ⌊iwZ1122 l⌋₊ + 1 ≤ a * 2 ^ (Nat.clog 2 (⌊iwZ1122 l⌋₊ + 1)) :=
      le_trans (Nat.le_pow_clog (by norm_num) _) (Nat.le_mul_of_pos_left _ (by omega))
    have h := iwaniec_lemma8_dyadic1129 ψ s (c / (3 * l)) (by positivity)
      (Nat.clog 2 (⌊iwZ1122 l⌋₊ + 1)) a _ ha1 hb hblk
    refine h.trans ?_
    have hl0 : 0 < 3 * l := by linarith
    rw [mul_div_assoc', div_le_iff₀ hl0]
    nlinarith
  · have he : a = ⌊iwZ1122 l⌋₊ + 1 := le_antisymm haZ haZ'
    rw [he, blk_part_empty _ _ le_rfl, norm_zero]
    exact hc

/-- LEAF: Iwaniec 1974 page 102, proof of Lemma 8, the per block display
`|∑_N^{N'} χ(n) n^(-s)| < γ_{200 z₁} Y^(η - ε_{600 z₁}) < 1/(3l)` from Lemmata 6 and 7, for the
block `N ≤ n < M`, `M ≤ 2N`, `Y ≤ N`, `d^100 < N`, `M ≤ ⌊Z⌋₊ + 1`.
Class: HARD.
For the primitive character inducing `χ`, with `d`, `l`, `η`, `Y`, `Z` of the modulus `q` at the
height `γ`, in the circle of display (16). Rests on Vinogradov's Lemmas 4 and 5, CITED to [4].
QUESTION: the printed easy computation fails in floating point for `23.1 < log l < 226.35`; see
the notes file blocks of fable-20261129. 
WAITING COPY: Vinogradov, Izv. Akad. Nauk SSSR Ser. Mat. 15, 1951, Iwaniec reference 4. -/
private lemma blk_partial_summation {q : ℕ} (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + (γ : ℂ) * Complex.I) η)
    (N M : ℕ) (hNM : N < M) :
    ‖iwPart1122 χ.primitiveCharacter s N M‖ ≤
      (q : ℝ) * (N : ℝ) ^ (-(s.re)) * (1 + ‖s‖ / s.re) := by
  sorry

private lemma blk_N_ge_Y {q : ℕ} (hq : 3 ≤ q) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (N M : ℕ) (hNY : ⌈iwY1122 l⌉₊ ≤ N) (hNM : N < M) (hMZ : M ≤ ⌊iwZ1122 l⌋₊ + 1) :
    30 ≤ l := by
  sorry

theorem iwaniec_lemma8_block16_1129 (q : ℕ) (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + (γ : ℂ) * Complex.I) η)
    (N M : ℕ) (hNY : ⌈iwY1122 l⌉₊ ≤ N) (hNd : (∏ p ∈ q.primeFactors, p : ℕ) ^ 100 < N)
    (hNM : N < M) (hM2 : M ≤ 2 * N) (hMZ : M ≤ ⌊iwZ1122 l⌋₊ + 1) :
    ‖iwPart1122 χ.primitiveCharacter s N M‖ ≤ 1 / (3 * l) := by
  sorry

/-- LEAF: Iwaniec 1974 page 102, proof of Lemma 8, the per block display from Lemmata 6 and 7,
as page 103 uses Lemma 8 for display (17), with the factor `2` that page 103 puts into `2M`:
bound `2/(3l)` for the block `N ≤ n < M`, `M ≤ 2N`, `Y ≤ N`, `d^100 < N`, `M ≤ ⌊Z⌋₊ + 1`.
Class: HARD.
For the primitive character inducing a nonprincipal `ψ`, here `χ²`, in the circle
`|s - s₁| < η/2`, `s₁ = 1 + 5θ + 2iγ`, parameters of `q` at the height `γ`. Same QUESTION as the
circle (16) block LEAF. 
WAITING COPY: Vinogradov 1951, Iwaniec reference 4. -/
theorem iwaniec_lemma8_block17_1129 (q : ℕ) (hq : 3 ≤ q) (ψ : DirichletCharacter ℂ q)
    (hψ : ψ ≠ 1) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) (η / 2))
    (N M : ℕ) (hNY : ⌈iwY1122 l⌉₊ ≤ N) (hNd : (∏ p ∈ q.primeFactors, p : ℕ) ^ 100 < N)
    (hNM : N < M) (hM2 : M ≤ 2 * N) (hMZ : M ≤ ⌊iwZ1122 l⌋₊ + 1) :
    ‖iwPart1122 ψ.primitiveCharacter s N M‖ ≤ 2 / (3 * l) := by
  sorry

private lemma blk_a_pos (q a : ℕ) (had : (∏ p ∈ q.primeFactors, p : ℕ) ^ 100 < a) : 1 ≤ a := by
  omega

/-- The leaf `iwaniec_lemma8_blocks16_1122` of `SPLIT_iwaniec_lemma8_1122`, byte identical
statement, from the per block LEAF, the dyadic decomposition and the count. -/
theorem iwaniec_lemma8_blocks16_1122_split (q : ℕ) (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + (γ : ℂ) * Complex.I) η)
    (a : ℕ) (haY : ⌈iwY1122 l⌉₊ ≤ a) (had : (∏ p ∈ q.primeFactors, p : ℕ) ^ 100 < a)
    (haZ : a ≤ ⌊iwZ1122 l⌋₊ + 1) :
    ‖iwPart1122 χ.primitiveCharacter s a (⌊iwZ1122 l⌋₊ + 1)‖ ≤ 1 := by
  exact iwaniec_lemma8_blocksum1129 χ.primitiveCharacter s q hq γ l 1 hl zero_le_one a haY
    (blk_a_pos q a had) haZ (fun n m hn hnm hm hmb =>
      iwaniec_lemma8_block16_1129 q hq χ hχ γ l η θ hl hη hθ s hs n m (haY.trans hn)
        (had.trans_le hn) hnm hm hmb)

/-- The leaf `iwaniec_lemma8_blocks17_1122` of `SPLIT_iwaniec_lemma8_1122`, byte identical
statement, from the per block LEAF, the dyadic decomposition and the count. -/
theorem iwaniec_lemma8_blocks17_1122_split (q : ℕ) (hq : 3 ≤ q) (ψ : DirichletCharacter ℂ q)
    (hψ : ψ ≠ 1) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) (η / 2))
    (a : ℕ) (haY : ⌈iwY1122 l⌉₊ ≤ a) (had : (∏ p ∈ q.primeFactors, p : ℕ) ^ 100 < a)
    (haZ : a ≤ ⌊iwZ1122 l⌋₊ + 1) :
    ‖iwPart1122 ψ.primitiveCharacter s a (⌊iwZ1122 l⌋₊ + 1)‖ ≤ 2 := by
  exact iwaniec_lemma8_blocksum1129 ψ.primitiveCharacter s q hq γ l 2 hl zero_le_two a haY
    (blk_a_pos q a had) haZ (fun n m hn hnm hm hmb =>
      iwaniec_lemma8_block17_1129 q hq ψ hψ γ l η θ hl hη hθ s hs n m (haY.trans hn)
        (had.trans_le hn) hnm hm hmb)

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.iwaniec_lemma8_blocks16_1122_split
#print axioms LeanLab.LPZ2007.iwaniec_lemma8_blocks17_1122_split
#print axioms LeanLab.LPZ2007.iwaniec_lemma8_dyadic1129
#print axioms LeanLab.LPZ2007.iwaniec_lemma8_blocksum1129

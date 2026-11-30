import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_iwaniec_lemma9_circles1122

/-!
A further split of the two HARD leaves `iwaniec_lemma8_circle16_1122` and
`iwaniec_lemma8_circle17_1122` of `SPLIT_iwaniec_lemma9_circles1122`, along the proof of Lemma 8
on pages 101 and 102 of H. Iwaniec, On zeros of Dirichlet's L series, Invent. Math. 23, 1974,
97 to 104, read on the page images of `papers/Iwaniec1974.pdf`.

The printed proof cuts `L(s, χ) = ∑ χ(n) n^(-s)` at `log Z = 2l` and `log Y = 60 (l log 2l)^(3/4)`:
* the tail `n > Z`, by partial summation with `|R(x)| ≤ q/2`: `|∑_{n>Z}| < q(|t|+3) Z^(η-1) < 1`;
* the head `n < Y`, trivially: `|∑_{n<Y}| < ∑_{n<Y} n^(η-1) < η⁻¹ (Y^η - 1) + 1`;
* the middle `Y ≤ n ≤ Z`: dyadic blocks above `d^100` each below `1/(3l)` by Lemmas 6 and 7 and
  the "easy computation", at most `2l/log 2` of them, and the part `n ≤ d^100` trivially:
  `|∑_Y^Z| < (2l/log 2)(1/(3l)) + ∑_{1<n≤d^100} n^(η-1) < (d^(100η) - 1) η⁻¹ + 1`.
Then `η |L| < 3η - 2 + Y^η + d^(100η) ≤ d^(100η) + exp (60 l^(1/4))`, since `Y^η = exp (60 l^(1/4))`
and `η ≤ 2/3`.

Here the two trivial pieces, the head and the part below `d^100`, are PROVED, and the assembly
is PROVED. The cited LEAFs are the tail and the dyadic blocks above `d^100`, for each circle.

The leaves keep the reading of the parent leaves: Lemma 8 is applied to the primitive character
`χ*` inducing `χ` but with `d`, `l`, `η` of the modulus `q` at the height `γ`, as page 102 does in
the proof of Lemma 9. That is NOT a consequence of the printed statement of Lemma 8 for `χ*`; it is
the printed proof rerun with the parameters of `q`. See the notes file
`notes/fable-20261129/LanguascoPintzZaccagnini2007-lemma8.md`.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- The partial sum `∑_{a ≤ n < b} ψ(n) n^(-s)` of the Dirichlet series of `L(s, ψ)`. -/
def iwPart1122 {N : ℕ} (ψ : DirichletCharacter ℂ N) (s : ℂ) (a b : ℕ) : ℂ :=
  ∑ n ∈ Finset.Ico a b, ψ (n : ZMod N) * (n : ℂ) ^ (-s)

/-- The cut `Y` of the proof of Lemma 8: `log Y = 60 (l log 2l)^(3/4)`. -/
def iwY1122 (l : ℝ) : ℝ := Real.exp (60 * (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))

/-- The cut `Z` of the proof of Lemma 8: `log Z = 2l`. -/
def iwZ1122 (l : ℝ) : ℝ := Real.exp (2 * l)

private lemma lpz8_part_self {N : ℕ} (ψ : DirichletCharacter ℂ N) (s : ℂ) (a : ℕ) :
    iwPart1122 ψ s a a = 0 := by
  simp [iwPart1122]

private lemma lpz8_part_add {N : ℕ} (ψ : DirichletCharacter ℂ N) (s : ℂ) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    iwPart1122 ψ s a c = iwPart1122 ψ s a b + iwPart1122 ψ s b c := by
  unfold iwPart1122
  rw [Finset.sum_Ico_consecutive _ hab hbc]

/-- Termwise: `|ψ(n) n^(-s)| ≤ n^(η-1)` for `n ≥ 1` and `Re s > 1 - η`. -/
private lemma lpz8_part_norm_le {N : ℕ} (ψ : DirichletCharacter ℂ N) (s : ℂ) (η : ℝ)
    (hs : 1 - η < s.re) (a b : ℕ) (ha : 1 ≤ a) :
    ‖iwPart1122 ψ s a b‖ ≤ ∑ n ∈ Finset.Ico a b, (n : ℝ) ^ (η - 1) := by
  unfold iwPart1122
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n hn => ?_))
  have hn1 : 1 ≤ n := le_trans ha (Finset.mem_Ico.mp hn).1
  have hn0 : 0 < n := hn1
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn0]
  have h1 := DirichletCharacter.norm_le_one ψ (n : ZMod N)
  have h2 : (n : ℝ) ^ (-s).re ≤ (n : ℝ) ^ (η - 1) := by
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
    rw [Complex.neg_re]; linarith
  have h3 : 0 ≤ (n : ℝ) ^ (-s).re := Real.rpow_nonneg (by positivity) _
  nlinarith

/-- `∑_{2 ≤ n ≤ K} n^(η-1) ≤ (K^η - 1)/η`, by comparison with `∫_1^K x^(η-1) dx`. -/
private lemma lpz8_sum_rpow_le (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (K : ℕ) (hK : 1 ≤ K) :
    ∑ n ∈ Finset.Ico 2 (K + 1), (n : ℝ) ^ (η - 1) ≤ ((K : ℝ) ^ η - 1) / η := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hlen : K + 1 - 2 = K - 1 := by omega
  rw [hlen]
  have hanti : AntitoneOn (fun x : ℝ => x ^ (η - 1)) (Set.Icc 1 (1 + ((K - 1 : ℕ) : ℝ))) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by linarith)
  have hcmp := hanti.sum_le_integral
  have hcast : ∀ k : ℕ, (((2 + k : ℕ) : ℝ)) ^ (η - 1) = (1 + ((k + 1 : ℕ) : ℝ)) ^ (η - 1) := by
    intro k; congr 1; push_cast; ring
  simp only [hcast]
  refine hcmp.trans (le_of_eq ?_)
  have hK' : (1 : ℝ) + ((K - 1 : ℕ) : ℝ) = (K : ℝ) := by
    rw [Nat.cast_sub hK]; push_cast; ring
  rw [hK', integral_rpow (Or.inl (by linarith))]
  have he : η - 1 + 1 = η := by ring
  rw [he, Real.one_rpow]

/-- The head `n < Y` of the proof of Lemma 8, page 101:
`|∑_{n<Y} χ(n) n^(-s)| < ∑_{n<Y} n^(η-1) < η⁻¹ (Y^η - 1) + 1`, for any character. PROVED. -/
theorem iwaniec_lemma8_head1122 {N : ℕ} (ψ : DirichletCharacter ℂ N) (η Y : ℝ) (hη0 : 0 < η)
    (hη1 : η < 1) (hY : 1 ≤ Y) (s : ℂ) (hs : 1 - η < s.re) (m : ℕ) (hm : m ≤ ⌈Y⌉₊) :
    ‖iwPart1122 ψ s 1 m‖ ≤ η⁻¹ * (Y ^ η - 1) + 1 := by
  refine (lpz8_part_norm_le ψ s η hs 1 m le_rfl).trans ?_
  have hYη : 1 ≤ Y ^ η := Real.one_le_rpow hY hη0.le
  have hA : 0 ≤ η⁻¹ * (Y ^ η - 1) := by
    have : 0 ≤ Y ^ η - 1 := by linarith
    positivity
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · have hsub : Finset.Ico 1 m ⊆ {1} := by
      intro n hn; rw [Finset.mem_Ico] at hn; rw [Finset.mem_singleton]; omega
    have h1 : ∑ n ∈ Finset.Ico 1 m, (n : ℝ) ^ (η - 1) ≤
        ∑ n ∈ ({1} : Finset ℕ), (n : ℝ) ^ (η - 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Real.rpow_nonneg (by positivity) _)
    simp at h1
    linarith
  · set K := m - 1 with hKdef
    have hK1 : 1 ≤ K := by omega
    have hmK : m = K + 1 := by omega
    have hsplit : ∑ n ∈ Finset.Ico 1 m, (n : ℝ) ^ (η - 1) =
        ∑ n ∈ Finset.Ico (1 : ℕ) 2, (n : ℝ) ^ (η - 1) + ∑ n ∈ Finset.Ico 2 m, (n : ℝ) ^ (η - 1) :=
      (Finset.sum_Ico_consecutive (fun n : ℕ => (n : ℝ) ^ (η - 1)) (by norm_num : 1 ≤ 2) hm2).symm
    have h12 : ∑ n ∈ Finset.Ico (1 : ℕ) 2, (n : ℝ) ^ (η - 1) = 1 := by
      simp
    have hrest := lpz8_sum_rpow_le η hη0 hη1 K hK1
    rw [← hmK] at hrest
    have hKY : (K : ℝ) ≤ Y := by
      have : K < ⌈Y⌉₊ := by omega
      exact (Nat.lt_ceil.mp this).le
    have hKη : (K : ℝ) ^ η ≤ Y ^ η := Real.rpow_le_rpow (by positivity) hKY hη0.le
    have hdiv : ((K : ℝ) ^ η - 1) / η ≤ η⁻¹ * (Y ^ η - 1) := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [hsplit, h12]
    linarith

/-- The part `1 < n ≤ d^100` of the middle range, page 102:
`∑_{1<n≤d^100} n^(η-1) < (d^(100η) - 1) η⁻¹`, here for any `D ≥ 1` in place of `d^100`. PROVED. -/
theorem iwaniec_lemma8_low1122 {N : ℕ} (ψ : DirichletCharacter ℂ N) (η : ℝ) (hη0 : 0 < η)
    (hη1 : η < 1) (s : ℂ) (hs : 1 - η < s.re) (D a b : ℕ) (hD : 1 ≤ D) (ha : 2 ≤ a)
    (hb : b ≤ D + 1) :
    ‖iwPart1122 ψ s a b‖ ≤ ((D : ℝ) ^ η - 1) * η⁻¹ := by
  refine (lpz8_part_norm_le ψ s η hs a b (by omega)).trans ?_
  have hsub : Finset.Ico a b ⊆ Finset.Ico 2 (D + 1) := Finset.Ico_subset_Ico ha hb
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun (n : ℕ) _ _ => Real.rpow_nonneg (Nat.cast_nonneg n) (η - 1))
  have h2 := lpz8_sum_rpow_le η hη0 hη1 D hD
  rw [div_eq_mul_inv] at h2
  linarith

/-- The assembly of the proof of Lemma 8, pages 101 and 102, for any value `Lval` of the series:
from the tail bound `T` beyond `Zn`, the dyadic block bound `K` on `[a, Zn)` for `a ≥ Y`,
`a > D`, and the two trivial pieces. -/
private lemma lpz8_assemble {N : ℕ} (ψ : DirichletCharacter ℂ N) (η Yr T K : ℝ) (hη0 : 0 < η)
    (hη1 : η < 1) (hY : 1 ≤ Yr) (hY2 : 2 ≤ ⌈Yr⌉₊) (s : ℂ) (hs : 1 - η < s.re) (D Zn : ℕ)
    (hD : 1 ≤ D) (hK : 0 ≤ K) (Lval : ℂ)
    (htail : ‖Lval - iwPart1122 ψ s 1 Zn‖ ≤ T)
    (hblk : ∀ a : ℕ, ⌈Yr⌉₊ ≤ a → D < a → a ≤ Zn → ‖iwPart1122 ψ s a Zn‖ ≤ K) :
    ‖Lval‖ ≤ T + (η⁻¹ * (Yr ^ η - 1) + 1) + (((D : ℝ) ^ η - 1) * η⁻¹ + K) := by
  set Yn := ⌈Yr⌉₊ with hYn
  have hDη : 1 ≤ (D : ℝ) ^ η := Real.one_le_rpow (by exact_mod_cast hD) hη0.le
  have hlow0 : 0 ≤ ((D : ℝ) ^ η - 1) * η⁻¹ := by
    have : 0 ≤ (D : ℝ) ^ η - 1 := by linarith
    positivity
  have hP : ‖iwPart1122 ψ s 1 Zn‖ ≤ (η⁻¹ * (Yr ^ η - 1) + 1) + (((D : ℝ) ^ η - 1) * η⁻¹ + K) := by
    rcases Nat.lt_or_ge Yn Zn with hYZ | hYZ
    · rw [lpz8_part_add ψ s (show 1 ≤ Yn by omega) hYZ.le]
      have hh := iwaniec_lemma8_head1122 ψ η Yr hη0 hη1 hY s hs Yn le_rfl
      have hmid : ‖iwPart1122 ψ s Yn Zn‖ ≤ ((D : ℝ) ^ η - 1) * η⁻¹ + K := by
        by_cases hDY : D + 1 ≤ Yn
        · have := hblk Yn le_rfl (by omega) hYZ.le
          linarith
        · by_cases hDZ : D + 1 ≤ Zn
          · rw [lpz8_part_add ψ s (show Yn ≤ D + 1 by omega) hDZ]
            have h1 := iwaniec_lemma8_low1122 ψ η hη0 hη1 s hs D Yn (D + 1) hD hY2 le_rfl
            have h2 := hblk (D + 1) (by omega) (by omega) hDZ
            exact (norm_add_le _ _).trans (by linarith)
          · have h1 := iwaniec_lemma8_low1122 ψ η hη0 hη1 s hs D Yn Zn hD hY2 (by omega)
            linarith
      exact (norm_add_le _ _).trans (by linarith)
    · have hh := iwaniec_lemma8_head1122 ψ η Yr hη0 hη1 hY s hs Zn hYZ
      linarith
  calc ‖Lval‖ = ‖(Lval - iwPart1122 ψ s 1 Zn) + iwPart1122 ψ s 1 Zn‖ := by ring_nf
    _ ≤ ‖Lval - iwPart1122 ψ s 1 Zn‖ + ‖iwPart1122 ψ s 1 Zn‖ := norm_add_le _ _
    _ ≤ _ := by linarith

/-- Size facts for the parameters: `2 ≤ l`, `0 < η ≤ 2/3`, and `Y^η = exp (60 l^(1/4))`. -/
private lemma lpz8_params (q : ℕ) (hq : 3 ≤ q) (γ l η : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹) :
    2 ≤ l ∧ 0 < η ∧ η ≤ 2 / 3 ∧ 1 ≤ iwY1122 l ∧ 2 ≤ ⌈iwY1122 l⌉₊ ∧
      iwY1122 l ^ η = Real.exp (60 * l ^ (1 / 4 : ℝ)) := by
  have hq' : (9 : ℝ) ≤ (q : ℝ) * (|γ| + 3) := by
    have := abs_nonneg γ
    have h3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  have hexp2 : Real.exp 2 < 9 := by
    have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h1]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hl2 : 2 ≤ l := by
    rw [hl, Real.le_log_iff_exp_le (by linarith)]
    linarith
  have hl0 : 0 < l := by linarith
  have hlog4 : Real.log 4 ≤ Real.log (2 * l) := Real.log_le_log (by norm_num) (by linarith)
  have hlog4' : (1.38 : ℝ) ≤ Real.log 4 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]; linarith [Real.log_two_gt_d9]
  have hL : (1.38 : ℝ) ≤ Real.log (2 * l) := le_trans hlog4' hlog4
  have hLpos : 0 < Real.log (2 * l) := by linarith
  have hsq : (1.4 : ℝ) ≤ Real.sqrt l := (Real.le_sqrt (by norm_num) hl0.le).mpr (by nlinarith)
  have hp34 : Real.log (2 * l) ^ (1 / 2 : ℝ) ≤ Real.log (2 * l) ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hp12 : (1.1 : ℝ) ≤ Real.log (2 * l) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by norm_num) hLpos.le).mpr (by nlinarith)
  have hA : (3 / 2 : ℝ) ≤ Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ) := by
    have h1 : (1.1 : ℝ) ≤ Real.log (2 * l) ^ (3 / 4 : ℝ) := le_trans hp12 hp34
    nlinarith
  have hApos : 0 < Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ) := by linarith
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη23 : η ≤ 2 / 3 := by
    rw [hη]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 2) hA
    have h32 : ((3 : ℝ) / 2)⁻¹ = 2 / 3 := by norm_num
    linarith
  have hX : 0 ≤ (l * Real.log (2 * l)) ^ (3 / 4 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hY1 : 1 ≤ iwY1122 l := by
    unfold iwY1122; exact Real.one_le_exp (by positivity)
  have hY2r : (2 : ℝ) ≤ iwY1122 l := by
    have hX1 : 1 ≤ (l * Real.log (2 * l)) ^ (3 / 4 : ℝ) :=
      Real.one_le_rpow (by nlinarith) (by norm_num)
    unfold iwY1122
    have := Real.add_one_le_exp (60 * (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))
    linarith
  have hY2 : 2 ≤ ⌈iwY1122 l⌉₊ := by
    have := Nat.le_ceil (iwY1122 l)
    have h : (2 : ℝ) ≤ (⌈iwY1122 l⌉₊ : ℝ) := le_trans hY2r this
    exact_mod_cast h
  refine ⟨hl2, hη0, hη23, hY1, hY2, ?_⟩
  unfold iwY1122
  rw [← Real.exp_mul]
  congr 1
  have h1 : (l * Real.log (2 * l)) ^ (3 / 4 : ℝ) =
      l ^ (1 / 4 : ℝ) * l ^ (1 / 2 : ℝ) * Real.log (2 * l) ^ (3 / 4 : ℝ) := by
    rw [Real.mul_rpow hl0.le hLpos.le, ← Real.rpow_add hl0]; norm_num
  have hl12 : 0 < l ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hl0 _
  have hL34 : 0 < Real.log (2 * l) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hLpos _
  rw [h1, hη, Real.sqrt_eq_rpow]
  field_simp

/-- `((d^100 : ℕ) : ℝ)^η = d^(100η)`. -/
private lemma lpz8_d100 (d : ℕ) (η : ℝ) :
    (((d ^ 100 : ℕ) : ℝ)) ^ η = ((d : ℕ) : ℝ) ^ (100 * η) := by
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

/-- LEAF: Iwaniec 1974 page 101, proof of Lemma 8, the tail display
`|∑_{n>Z} χ(n) n^(-s)| < q(|t|+3) Z^(η-1) < 1`, `log Z = 2l`.
Class: MEDIUM.
It rests on `∑_{n>N} χ(n) n^(-s) = s ∫_N^∞ R(x) x^(-s-1) dx - R(N) N^(-s)` for `Re s > 0` and
`|R(x)| ≤ q/2`, printed on page 101. Applied to the primitive character `χ*` inducing `χ`, of
modulus `q* ∣ q`, with `|R| ≤ q*/2 ≤ q/2`, and with `l`, `η` of `q` at the height `γ`, in the
circle `|s - s₀| < η`, `s₀ = 1 + 5θ + iγ` used on page 103 for display (16). A floating point check
of `(q/2) Z^(-σ) (1 + |s|/σ)` over `q ≤ 10^39` and heights up to `10^20` gives at most `0.56`,
reached at `q = 3`, where `η > 1/2` and the printed middle bound `q(|t|+3) Z^(η-1) < 1` itself
fails; see the QUESTION in the notes. -/
theorem iwaniec_lemma8_tail16_1122 (q : ℕ) (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + (γ : ℂ) * Complex.I) η) :
    ‖Lfun481 χ.primitiveCharacter s -
      iwPart1122 χ.primitiveCharacter s 1 (⌊iwZ1122 l⌋₊ + 1)‖ ≤ 1 := by
  sorry

/-- LEAF: Iwaniec 1974 page 102, proof of Lemma 8, the dyadic blocks: "It follows from Lemmata 6
and 7 that if `d^100 < N < N' ≤ 2N`, `Y ≤ N ≤ Z` we have `|∑_N^{N'} χ(n) n^(-s)| <
γ_{200 z₁} Y^(η - ε_{600 z₁}) < 1/(3l)`", summed over at most `2l / log 2` blocks, which gives
the first term `(2l / log 2)(1/(3l)) < 1` of the display for `∑_Y^Z`.
Class: HARD.
It rests on Vinogradov's Lemmas 4 and 5, cited to [4], on Lemmas 6 and 7, and on the unprinted
"easy computation" `η < ε_{600 z₁}`, `3 l γ_{200 z₁} Y^(η - ε_{600 z₁}) < 1`, `z₁ = l / log Y`.
Applied to the primitive character `χ*` inducing `χ` with `d`, `l`, `η`, `Y`, `Z` of the modulus
`q` at the height `γ`, in the circle of display (16); see the QUESTION in the notes. The range is
`a ≤ n ≤ Z` with `a ≥ Y`, `a > d^100`. -/
theorem iwaniec_lemma8_blocks16_1122 (q : ℕ) (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + (γ : ℂ) * Complex.I) η)
    (a : ℕ) (haY : ⌈iwY1122 l⌉₊ ≤ a) (had : (∏ p ∈ q.primeFactors, p : ℕ) ^ 100 < a)
    (haZ : a ≤ ⌊iwZ1122 l⌋₊ + 1) :
    ‖iwPart1122 χ.primitiveCharacter s a (⌊iwZ1122 l⌋₊ + 1)‖ ≤ 1 := by
  sorry

/-- LEAF: Iwaniec 1974 page 101, proof of Lemma 8, the tail display
`|∑_{n>Z} χ(n) n^(-s)| < q(|t|+3) Z^(η-1) < 1`, as page 103 uses it for display (17).
Class: MEDIUM.
For the primitive character inducing a nonprincipal `ψ`, here `χ²`, in the circle
`|s - s₁| < η/2`, `s₁ = 1 + 5θ + 2iγ`, with `l`, `η`, `Z` of `q` at the height `γ`. At `t` near
`2γ` the printed middle term `q(|t|+3) Z^(η-1)` can reach about `2`, so the bound is stated with
the factor `2` that page 103 puts into `2M`. A floating point check of
`(q/2) Z^(-σ) (1 + |s|/σ)` gives at most `0.14` here. -/
theorem iwaniec_lemma8_tail17_1122 (q : ℕ) (hq : 3 ≤ q) (ψ : DirichletCharacter ℂ q)
    (hψ : ψ ≠ 1) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) (η / 2)) :
    ‖Lfun481 ψ.primitiveCharacter s -
      iwPart1122 ψ.primitiveCharacter s 1 (⌊iwZ1122 l⌋₊ + 1)‖ ≤ 2 := by
  sorry

/-- LEAF: Iwaniec 1974 page 102, proof of Lemma 8, the dyadic blocks
`|∑_N^{N'} χ(n) n^(-s)| < γ_{200 z₁} Y^(η - ε_{600 z₁}) < 1/(3l)` from Lemmata 6 and 7, summed
over at most `2l / log 2` blocks, as page 103 uses it for display (17).
Class: HARD.
For the primitive character inducing a nonprincipal `ψ`, here `χ²`, in the circle
`|s - s₁| < η/2`, `s₁ = 1 + 5θ + 2iγ`, with `d`, `l`, `η`, `Y`, `Z` of `q` at the height `γ`. At the
height `2γ` the exponent `z` of Lemma 6 can exceed `z₁` by `log 2 / log Y`, so the bound is
stated with the factor `2` that page 103 puts into `2M`. -/
theorem iwaniec_lemma8_blocks17_1122 (q : ℕ) (hq : 3 ≤ q) (ψ : DirichletCharacter ℂ q)
    (hψ : ψ ≠ 1) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) (η / 2))
    (a : ℕ) (haY : ⌈iwY1122 l⌉₊ ≤ a) (had : (∏ p ∈ q.primeFactors, p : ℕ) ^ 100 < a)
    (haZ : a ≤ ⌊iwZ1122 l⌋₊ + 1) :
    ‖iwPart1122 ψ.primitiveCharacter s a (⌊iwZ1122 l⌋₊ + 1)‖ ≤ 2 := by
  sorry

private lemma lpz8_prod_ge_one (q : ℕ) : 1 ≤ (∏ p ∈ q.primeFactors, p : ℕ) ^ 100 := by
  have hpos : 0 < ∏ p ∈ q.primeFactors, p :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  exact Nat.one_le_pow _ _ hpos

private lemma lpz8_prod_ge_one' (q : ℕ) : 1 ≤ (∏ p ∈ q.primeFactors, p : ℕ) :=
  Finset.prod_pos (fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos)

/-- The leaf `iwaniec_lemma8_circle16_1122` of `SPLIT_iwaniec_lemma9_circles1122`, exact
statement, from the tail and block LEAFs and the two proved trivial pieces. -/
theorem iwaniec_lemma8_circle16_1122_split (q : ℕ) (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + (γ : ℂ) * Complex.I) η) :
    η * ‖Lfun481 χ.primitiveCharacter s‖ ≤
      ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ (100 * η) + Real.exp (60 * l ^ (1 / 4 : ℝ)) := by
  obtain ⟨hθpos, _, _, _⟩ := iwaniec_params1122 q hq γ l η θ hl hη hθ
  obtain ⟨_, hη0, hη23, hY1, hY2, hYη⟩ := lpz8_params q hq γ l η hl hη
  have hre : 1 - η < s.re := by
    have h1 := Complex.re_le_norm ((((1 + 5 * θ : ℝ) : ℂ) + (γ : ℂ) * Complex.I) - s)
    have h0 : ((((1 + 5 * θ : ℝ) : ℂ) + (γ : ℂ) * Complex.I) - s).re = 1 + 5 * θ - s.re := by
      simp
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hs
    linarith
  have hA := lpz8_assemble χ.primitiveCharacter η (iwY1122 l) 1 1 hη0 (by linarith) hY1 hY2 s hre
    ((∏ p ∈ q.primeFactors, p : ℕ) ^ 100) (⌊iwZ1122 l⌋₊ + 1) (lpz8_prod_ge_one q) zero_le_one
    (Lfun481 χ.primitiveCharacter s)
    (iwaniec_lemma8_tail16_1122 q hq χ hχ γ l η θ hl hη hθ s hs)
    (fun a haY had haZ => iwaniec_lemma8_blocks16_1122 q hq χ hχ γ l η θ hl hη hθ s hs a haY had haZ)
  rw [lpz8_d100, hYη] at hA
  set Dη := ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ (100 * η)
  set E := Real.exp (60 * l ^ (1 / 4 : ℝ))
  have hηL := mul_le_mul_of_nonneg_left hA hη0.le
  have hexp : η * (1 + (η⁻¹ * (E - 1) + 1) + ((Dη - 1) * η⁻¹ + 1)) = 3 * η + E + Dη - 2 := by
    field_simp; ring
  rw [hexp] at hηL
  linarith

/-- The leaf `iwaniec_lemma8_circle17_1122` of `SPLIT_iwaniec_lemma9_circles1122`, exact
statement, from the tail and block LEAFs and the two proved trivial pieces. -/
theorem iwaniec_lemma8_circle17_1122_split (q : ℕ) (hq : 3 ≤ q) (ψ : DirichletCharacter ℂ q)
    (hψ : ψ ≠ 1) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) (η / 2)) :
    η * ‖Lfun481 ψ.primitiveCharacter s‖ ≤
      2 * (((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ (100 * η) +
        Real.exp (60 * l ^ (1 / 4 : ℝ))) := by
  obtain ⟨hθpos, _, _, _⟩ := iwaniec_params1122 q hq γ l η θ hl hη hθ
  obtain ⟨_, hη0, hη23, hY1, hY2, hYη⟩ := lpz8_params q hq γ l η hl hη
  have hre : 1 - η < s.re := by
    have h1 := Complex.re_le_norm ((((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) - s)
    have h0 : ((((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) - s).re =
        1 + 5 * θ - s.re := by
      simp
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hs
    linarith
  have hA := lpz8_assemble ψ.primitiveCharacter η (iwY1122 l) 2 2 hη0 (by linarith) hY1 hY2 s hre
    ((∏ p ∈ q.primeFactors, p : ℕ) ^ 100) (⌊iwZ1122 l⌋₊ + 1) (lpz8_prod_ge_one q) zero_le_two
    (Lfun481 ψ.primitiveCharacter s)
    (iwaniec_lemma8_tail17_1122 q hq ψ hψ γ l η θ hl hη hθ s hs)
    (fun a haY had haZ => iwaniec_lemma8_blocks17_1122 q hq ψ hψ γ l η θ hl hη hθ s hs a haY had haZ)
  rw [lpz8_d100, hYη] at hA
  set Dη := ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ (100 * η)
  set E := Real.exp (60 * l ^ (1 / 4 : ℝ))
  have hηL := mul_le_mul_of_nonneg_left hA hη0.le
  have hexp : η * (2 + (η⁻¹ * (E - 1) + 1) + ((Dη - 1) * η⁻¹ + 2)) = 5 * η + E + Dη - 2 := by
    field_simp; ring
  rw [hexp] at hηL
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have hD : 1 ≤ Dη := Real.one_le_rpow (by exact_mod_cast lpz8_prod_ge_one' q) (by positivity)
  linarith

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.iwaniec_lemma8_circle16_1122_split
#print axioms LeanLab.LPZ2007.iwaniec_lemma8_circle17_1122_split
#print axioms LeanLab.LPZ2007.iwaniec_lemma8_head1122
#print axioms LeanLab.LPZ2007.iwaniec_lemma8_low1122

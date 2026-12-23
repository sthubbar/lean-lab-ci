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

private lemma lpzT_sum_range_eq {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) :
    ∑ k ∈ Finset.range N, ψ (k : ZMod N) = ∑ x : ZMod N, ψ x := by
  refine Finset.sum_nbij' (fun k => (k : ZMod N)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · intro k _; exact Finset.mem_univ _
  · intro x _; exact Finset.mem_range.mpr (ZMod.val_lt x)
  · intro k hk; exact ZMod.val_cast_of_lt (Finset.mem_range.mp hk)
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro k _; rfl

private lemma lpzT_period {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) (hψ : ψ ≠ 1)
    (a : ℕ) : ∑ k ∈ Finset.Ico a (a + N), ψ (k : ZMod N) = 0 := by
  induction a with
  | zero =>
    rw [zero_add, ← Finset.range_eq_Ico, lpzT_sum_range_eq]
    exact MulChar.sum_eq_zero_of_ne_one hψ
  | succ a ih =>
    have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)] at ih
    rw [show a + 1 + N = (a + N) + 1 by ring, Finset.sum_Ico_succ_top (by omega)]
    have hp : ((a + N : ℕ) : ZMod N) = (a : ZMod N) := by
      push_cast; rw [ZMod.natCast_self, add_zero]
    rw [hp]
    linear_combination ih

private lemma lpzT_norm_sum_le {N : ℕ} (ψ : DirichletCharacter ℂ N) (a b : ℕ) :
    ‖∑ k ∈ Finset.Ico a b, ψ (k : ZMod N)‖ ≤ (b - a : ℕ) := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ Finset.Ico a b, ‖ψ (k : ZMod N)‖ ≤ ∑ k ∈ Finset.Ico a b, (1 : ℝ) :=
        Finset.sum_le_sum (fun k _ => DirichletCharacter.norm_le_one ψ _)
    _ = (b - a : ℕ) := by simp

/-- `|R(x)| ≤ N/2` for a nonprincipal character mod `N`, as on page 101. -/
private lemma lpzT_A_bound {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) (hψ : ψ ≠ 1)
    (n : ℕ) : ‖∑ k ∈ Finset.Ico 1 (n + 1), ψ (k : ZMod N)‖ ≤ (N : ℝ) / 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n N with hn | hn
    · have h1 := lpzT_norm_sum_le ψ 1 (n + 1)
      have hsplit := Finset.sum_Ico_consecutive (fun k : ℕ => ψ (k : ZMod N))
        (show 1 ≤ n + 1 by omega) (show n + 1 ≤ 1 + N by omega)
      rw [lpzT_period ψ hψ 1] at hsplit
      have heq : ∑ k ∈ Finset.Ico 1 (n + 1), ψ (k : ZMod N) =
          -∑ k ∈ Finset.Ico (n + 1) (1 + N), ψ (k : ZMod N) := by
        linear_combination hsplit
      have h2 := lpzT_norm_sum_le ψ (n + 1) (1 + N)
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
        have := lpzT_period ψ hψ (n - N + 1)
        rwa [show n - N + 1 + N = n + 1 by omega] at this
      rw [hz, add_zero] at hsplit
      rw [← hsplit]
      have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
      exact ih (n - N) (by omega)

/-- `|a^(-s) - b^(-s)| ≤ (|s|/δ)(a^(-δ) - b^(-δ))` for `1 ≤ a ≤ b`, `0 < δ ≤ Re s`. -/
private lemma lpzT_cpow_diff (s : ℂ) (δ : ℝ) (hδ : 0 < δ) (hs : δ ≤ s.re) (a b : ℝ)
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
private lemma lpzT_abel {N : ℕ} (ψ : DirichletCharacter ℂ N) (s : ℂ) (m K : ℕ) :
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

private lemma lpzT_diff_cpow (n : ℕ) (hn : n ≠ 0) :
    Differentiable ℂ (fun w : ℂ => (n : ℂ) ^ (-w)) := fun w =>
  (differentiableAt_id.neg).const_cpow (Or.inl (by exact_mod_cast hn))

private lemma lpzT_part_diff {N : ℕ} (ψ : DirichletCharacter ℂ N) (a b : ℕ) (ha : 1 ≤ a) :
    Differentiable ℂ (fun w => iwPart1122 ψ w a b) := by
  unfold iwPart1122
  refine Differentiable.fun_sum (fun n hn => ?_)
  have hn0 : n ≠ 0 := by have := (Finset.mem_Ico.mp hn).1; omega
  exact (lpzT_diff_cpow n hn0).const_mul _

private lemma lpzT_part_eq_term {N : ℕ} (ψ : DirichletCharacter ℂ N) (w : ℂ) (n : ℕ) :
    ∑ i ∈ Finset.range n, LSeries.term (fun k => ψ (k : ZMod N)) w i = iwPart1122 ψ w 1 n := by
  unfold iwPart1122
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot h]
  rw [LSeries.term_zero, zero_add]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk0 : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
  rw [LSeries.term_of_ne_zero hk0, Complex.cpow_neg, div_eq_mul_inv]

/-- The tail of `L(s, ψ)` beyond `m`, page 101: for a nonprincipal `ψ` mod `N` and `Re s > 0`,
`|L(s, ψ) - ∑_{n ≤ m} ψ(n) n^(-s)| ≤ (N/2) (m+1)^(-σ) (1 + |s|/σ)`. -/
private lemma lpzT_main {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) (hψ : ψ ≠ 1) (m : ℕ)
    (s : ℂ) (hs : 0 < s.re) :
    ‖DirichletCharacter.LFunction ψ s - iwPart1122 ψ s 1 (m + 1)‖ ≤
      (N : ℝ) / 2 * ((m + 1 : ℕ) : ℝ) ^ (-s.re) * (1 + ‖s‖ / s.re) := by
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℂ, A = fun n : ℕ => ∑ k ∈ Finset.Ico 1 (n + 1), ψ ((k : ℕ) : ZMod N) :=
    ⟨_, rfl⟩
  have hAb : ∀ n, ‖A n‖ ≤ (N : ℝ) / 2 := fun n => by rw [hA]; exact lpzT_A_bound ψ hψ n
  have hN0 : (0 : ℝ) ≤ (N : ℝ) / 2 := by positivity
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℂ → ℂ, F = fun j w => A (m + 1 + j) *
      (((m + 1 + j : ℕ) : ℂ) ^ (-w) - ((m + 1 + (j + 1) : ℕ) : ℂ) ^ (-w)) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℕ → ℝ, f = fun δ j => ((m + 1 + j : ℕ) : ℝ) ^ (-δ) := ⟨_, rfl⟩
  have hfnn : ∀ δ, 0 < δ → ∀ j, 0 ≤ f δ j - f δ (j + 1) := by
    intro δ hδ j
    rw [hf]
    have : ((m + 1 + (j + 1) : ℕ) : ℝ) ^ (-δ) ≤ ((m + 1 + j : ℕ) : ℝ) ^ (-δ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast (by omega)) (by linarith)
    simp only; linarith
  have hf0 : ∀ δ j, 0 ≤ f δ j := fun δ j => by rw [hf]; positivity
  have htel : ∀ δ, ∀ n, ∑ j ∈ Finset.range n, (f δ j - f δ (j + 1)) ≤ f δ 0 := by
    intro δ n
    rw [Finset.sum_range_sub']
    linarith [hf0 δ n]
  have hFb : ∀ δ, 0 < δ → ∀ w : ℂ, δ ≤ w.re → ∀ j,
      ‖F j w‖ ≤ (N : ℝ) / 2 * (‖w‖ / δ * (f δ j - f δ (j + 1))) := by
    intro δ hδ w hw j
    rw [hF, hf]
    simp only
    rw [norm_mul]
    have hd := lpzT_cpow_diff w δ hδ hw ((m + 1 + j : ℕ) : ℝ) ((m + 1 + (j + 1) : ℕ) : ℝ)
      (by exact_mod_cast (by omega)) (by exact_mod_cast (by omega))
    simp only [Complex.ofReal_natCast] at hd
    exact mul_le_mul (hAb _) hd (norm_nonneg _) hN0
  have hgsum : ∀ δ, 0 < δ → ∀ c : ℝ, 0 ≤ c →
      Summable (fun j => (N : ℝ) / 2 * (c * (f δ j - f δ (j + 1)))) := by
    intro δ hδ c hc
    refine summable_of_sum_range_le (c := (N : ℝ) / 2 * (c * f δ 0))
      (fun j => mul_nonneg hN0 (mul_nonneg hc (hfnn δ hδ j))) (fun n => ?_)
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (htel δ n) hc) hN0
  have hsumm : ∀ w : ℂ, 0 < w.re → Summable (fun j => F j w) := by
    intro w hw
    exact Summable.of_norm_bounded (hgsum w.re hw (‖w‖ / w.re) (by positivity))
      (fun j => hFb w.re hw w le_rfl j)
  obtain ⟨T, hT⟩ : ∃ T : ℂ → ℂ, T = fun w => -(A m * ((m + 1 : ℕ) : ℂ) ^ (-w)) + ∑' j, F j w :=
    ⟨_, rfl⟩
  have hmono : Filter.Tendsto (fun K : ℕ => m + 1 + K) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun K => Nat.le_add_left K (m + 1)) Filter.tendsto_id
  have hconv : ∀ w : ℂ, 0 < w.re → Filter.Tendsto (fun K => iwPart1122 ψ w 1 (m + 1 + K))
      Filter.atTop (nhds (iwPart1122 ψ w 1 (m + 1) + T w)) := by
    intro w hw
    have heq : ∀ K, iwPart1122 ψ w 1 (m + 1 + K) =
        (iwPart1122 ψ w 1 (m + 1) - A m * ((m + 1 : ℕ) : ℂ) ^ (-w)) +
          A (m + K) * ((m + 1 + K : ℕ) : ℂ) ^ (-w) + ∑ j ∈ Finset.range K, F j w := by
      intro K
      have h1 : iwPart1122 ψ w 1 (m + 1 + K) = iwPart1122 ψ w 1 (m + 1) +
          ∑ n ∈ Finset.Ico (m + 1) (m + 1 + K), ψ (n : ZMod N) * (n : ℂ) ^ (-w) := by
        unfold iwPart1122
        rw [Finset.sum_Ico_consecutive _ (by omega) (by omega)]
      rw [h1, lpzT_abel, hF, hA]
      simp only
      ring
    simp_rw [heq]
    have hb : Filter.Tendsto (fun K => A (m + K) * ((m + 1 + K : ℕ) : ℂ) ^ (-w))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm (a := fun K : ℕ => (N : ℝ) / 2 * ((m + 1 + K : ℕ) : ℝ) ^ (-w.re))
        (fun K => ?_) ?_
      · rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
        exact mul_le_mul_of_nonneg_right (hAb _) (by positivity)
      · have := ((tendsto_rpow_neg_atTop hw).comp
          (tendsto_natCast_atTop_atTop.comp hmono)).const_mul ((N : ℝ) / 2)
        rw [mul_zero] at this
        exact this
    have ht := (hsumm w hw).hasSum.tendsto_sum_nat
    have := (tendsto_const_nhds (x := iwPart1122 ψ w 1 (m + 1) -
      A m * ((m + 1 : ℕ) : ℂ) ^ (-w))).add hb |>.add ht
    rw [add_zero] at this
    convert this using 2
    rw [hT]; simp only; ring
  have hLS : ∀ w : ℂ, 1 < w.re →
      DirichletCharacter.LFunction ψ w = iwPart1122 ψ w 1 (m + 1) + T w := by
    intro w hw
    rw [DirichletCharacter.LFunction_eq_LSeries ψ hw]
    have h1 := (DirichletCharacter.LSeriesSummable_of_one_lt_re ψ hw).hasSum.tendsto_sum_nat
    simp_rw [lpzT_part_eq_term] at h1
    exact tendsto_nhds_unique (h1.comp hmono) (hconv w (by linarith))
  -- analyticity of the right side on `Re w > 0`
  have hdiffT : DifferentiableOn ℂ (fun w => iwPart1122 ψ w 1 (m + 1) + T w)
      {c : ℂ | 0 < c.re} := by
    intro w0 hw0
    simp only [Set.mem_ofPred_eq] at hw0
    set δ := w0.re / 2 with hδ
    have hδ0 : 0 < δ := by positivity
    set R := ‖w0‖ + 1 with hR
    set U := {c : ℂ | δ < c.re} ∩ Metric.ball 0 R with hU
    have hUo : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
    have hw0U : w0 ∈ U := by
      refine ⟨?_, ?_⟩
      · simp only [Set.mem_ofPred_eq]; linarith
      · rw [Metric.mem_ball, dist_zero_right]; linarith
    have hts : DifferentiableOn ℂ (fun w => ∑' j, F j w) U := by
      refine Complex.differentiableOn_tsum_of_summable_norm (hgsum δ hδ0 (R / δ) (by positivity))
        (fun j => ?_) hUo (fun j w hw => ?_)
      · rw [hF]
        exact (((lpzT_diff_cpow _ (by omega)).sub (lpzT_diff_cpow _ (by omega))).const_mul
          _).differentiableOn
      · have hwre : δ ≤ w.re := le_of_lt hw.1
        have hwR : ‖w‖ ≤ R := by
          have := hw.2; rw [Metric.mem_ball, dist_zero_right] at this; exact this.le
        refine (hFb δ hδ0 w hwre j).trans ?_
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (hfnn δ hδ0 j)) hN0
        exact div_le_div_of_nonneg_right hwR hδ0.le
    have hfull : DifferentiableOn ℂ (fun w => iwPart1122 ψ w 1 (m + 1) + T w) U := by
      rw [hT]
      refine ((lpzT_part_diff ψ 1 (m + 1) le_rfl).differentiableOn).add ?_
      refine DifferentiableOn.add ?_ hts
      exact ((lpzT_diff_cpow _ (by omega)).const_mul _).neg.differentiableOn
    exact (hfull.differentiableAt (hUo.mem_nhds hw0U)).differentiableWithinAt
  have hopen : IsOpen {c : ℂ | 0 < c.re} := isOpen_lt continuous_const Complex.continuous_re
  have hanG := hdiffT.analyticOnNhd hopen
  have hanL := ((DirichletCharacter.differentiable_LFunction hψ).differentiableOn
    (s := {c : ℂ | 0 < c.re})).analyticOnNhd hopen
  have hev : DirichletCharacter.LFunction ψ =ᶠ[nhds (2 : ℂ)]
      (fun w => iwPart1122 ψ w 1 (m + 1) + T w) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with w hw
    exact hLS w hw
  have hEq := hanL.eqOn_of_preconnected_of_eventuallyEq hanG
    (convex_halfSpace_re_gt 0).isPreconnected (show (2 : ℂ) ∈ {c : ℂ | 0 < c.re} by
      simp) hev
  rw [hEq (show s ∈ {c : ℂ | 0 < c.re} from hs), add_sub_cancel_left, hT]
  simp only
  set X := ((m + 1 : ℕ) : ℝ) ^ (-s.re) with hX
  have h1 : ‖A m * ((m + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ (N : ℝ) / 2 * X := by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
    exact mul_le_mul_of_nonneg_right (hAb _) (by positivity)
  have h2 : ‖∑' j, F j s‖ ≤ (N : ℝ) / 2 * (‖s‖ / s.re * X) := by
    have hg := hgsum s.re hs (‖s‖ / s.re) (by positivity)
    refine (tsum_of_norm_bounded hg.hasSum (fun j => hFb s.re hs s le_rfl j)).trans ?_
    refine Real.tsum_le_of_sum_range_le
      (fun j => mul_nonneg hN0 (mul_nonneg (by positivity) (hfnn _ hs j))) (fun n => ?_)
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have h0 : f s.re 0 = X := by rw [hf, hX]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hN0
    rw [← h0]; exact htel _ n
  calc ‖-(A m * ((m + 1 : ℕ) : ℂ) ^ (-s)) + ∑' j, F j s‖
      ≤ ‖A m * ((m + 1 : ℕ) : ℂ) ^ (-s)‖ + ‖∑' j, F j s‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_neg]
    _ ≤ (N : ℝ) / 2 * X + (N : ℝ) / 2 * (‖s‖ / s.re * X) := add_le_add h1 h2
    _ = (N : ℝ) / 2 * X * (1 + ‖s‖ / s.re) := by ring


private lemma lpzT_rpow34_ge (x b : ℝ) (hb : 0 ≤ b) (hx : 0 ≤ x) (h : b ^ 4 ≤ x ^ 3) :
    b ≤ x ^ (3 / 4 : ℝ) := by
  by_contra hlt
  push_neg at hlt
  have h1 : (x ^ (3 / 4 : ℝ)) ^ 4 < b ^ 4 :=
    pow_lt_pow_left₀ hlt (Real.rpow_nonneg hx _) (by norm_num)
  have h2 : (x ^ (3 / 4 : ℝ)) ^ 4 = x ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  linarith

private lemma lpzT_log2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9

private lemma lpzT_log_mul2 (k : ℕ) (x : ℝ) (hx : 0 < x) :
    Real.log (2 ^ k * x) = k * Real.log 2 + Real.log x := by
  rw [Real.log_mul (by positivity) hx.ne', Real.log_pow]

/-- `log 9 ≥ 2.19`. -/
private lemma lpzT_log9 : (2.19 : ℝ) ≤ Real.log 9 := by
  have h := lpzT_log_mul2 3 (9 / 8) (by norm_num)
  have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 9 / 8 by norm_num)
  norm_num at h h2 ⊢
  linarith [lpzT_log2]

private lemma lpzT_log10 : (2.25 : ℝ) ≤ Real.log 10 := by
  have h := lpzT_log_mul2 3 (5 / 4) (by norm_num)
  have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
  norm_num at h h2 ⊢
  linarith [lpzT_log2]

/-- Size of `η` for the tail: `η ≤ 0.51`, and `η ≤ 1/2` once `l ≥ 2.25`. -/
private lemma lpzT_eta (l η : ℝ) (hl : 2.19 ≤ l)
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹) :
    η ≤ 0.51 ∧ (2.25 ≤ l → η ≤ 1 / 2) := by
  have hl0 : 0 < l := by linarith
  constructor
  · have hsq : (1.4798 : ℝ) ≤ Real.sqrt l :=
      (Real.le_sqrt (by norm_num) hl0.le).mpr (by nlinarith)
    have hlog : (1.47 : ℝ) ≤ Real.log (2 * l) := by
      have h1 : Real.log (2 ^ 2 * (1.095 : ℝ)) ≤ Real.log (2 * l) :=
        Real.log_le_log (by norm_num) (by nlinarith)
      have h := lpzT_log_mul2 2 1.095 (by norm_num)
      have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1.095 by norm_num)
      norm_num at h h2 h1
      linarith [lpzT_log2]
    have hp := lpzT_rpow34_ge (Real.log (2 * l)) 1.33 (by norm_num) (by linarith)
      (by nlinarith [pow_le_pow_left₀ (by norm_num) hlog 3])
    have hP : (1 / 0.51 : ℝ) ≤ Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ) := by
      nlinarith
    rw [hη]
    have := inv_anti₀ (by norm_num) hP
    norm_num at this ⊢
    linarith
  · intro hl2
    have hsq : (1.5 : ℝ) ≤ Real.sqrt l :=
      (Real.le_sqrt (by norm_num) hl0.le).mpr (by nlinarith)
    have hlog : (1.49 : ℝ) ≤ Real.log (2 * l) := by
      have h1 : Real.log (2 ^ 2 * (1.125 : ℝ)) ≤ Real.log (2 * l) :=
        Real.log_le_log (by norm_num) (by nlinarith)
      have h := lpzT_log_mul2 2 1.125 (by norm_num)
      have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1.125 by norm_num)
      norm_num at h h2 h1
      linarith [lpzT_log2]
    have hp := lpzT_rpow34_ge (Real.log (2 * l)) (4 / 3) (by norm_num) (by linarith)
      (by nlinarith [pow_le_pow_left₀ (by norm_num) hlog 3])
    have hP : (2 : ℝ) ≤ Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ) := by nlinarith
    rw [hη]
    have := inv_anti₀ (by norm_num) hP
    norm_num at this ⊢
    linarith

/-- `M^(-σ) ≤ exp (-2 l σ)` for `M ≥ exp (2l)`. -/
private lemma lpzT_Mpow (l σ : ℝ) (hσ : 0 ≤ σ) (M : ℕ) (hM : Real.exp (2 * l) ≤ M) :
    (M : ℝ) ^ (-σ) ≤ Real.exp (-(2 * l * σ)) := by
  have h := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hM (by linarith : -σ ≤ 0)
  rw [← Real.exp_mul] at h
  convert h using 2; ring

/-- `l ≥ 2.19` and `η ≤ 0.51` for the parameters of `q ≥ 3`. -/
private lemma lpzT_l219 (q : ℕ) (hq : 3 ≤ q) (γ l η : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹) :
    2.19 ≤ l ∧ 0 < η ∧ η ≤ 0.51 := by
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hX9 : (9 : ℝ) ≤ (q : ℝ) * (|γ| + 3) := by nlinarith [abs_nonneg γ]
  have hl219 : 2.19 ≤ l := by
    rw [hl]; exact le_trans lpzT_log9 (Real.log_le_log (by norm_num) hX9)
  have hη0 : 0 < η := by
    rw [hη]
    have : 0 < l := by linarith
    have : 0 < Real.log (2 * l) := Real.log_pos (by linarith)
    positivity
  exact ⟨hl219, hη0, (lpzT_eta l η hl219 hη).1⟩

/-- The numerical tail bound for display (16). -/
private lemma lpzT_num16 (q : ℕ) (hq : 3 ≤ q) (γ l η : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹) (s : ℂ)
    (hσ : 1 - η < s.re) (ht : |s.im| ≤ |γ| + η) (M : ℕ) (hM : Real.exp (2 * l) ≤ M) :
    (q : ℝ) / 2 * (M : ℝ) ^ (-s.re) * (1 + ‖s‖ / s.re) ≤ 1 := by
  set g := |γ| with hg
  have hg0 : 0 ≤ g := abs_nonneg γ
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  set X := (q : ℝ) * (g + 3) with hX
  have hX9 : 9 ≤ X := by nlinarith
  have hXl : Real.exp l = X := by rw [hl, Real.exp_log (by linarith)]
  have hl219 : 2.19 ≤ l := by
    rw [hl]; exact le_trans lpzT_log9 (Real.log_le_log (by norm_num) hX9)
  obtain ⟨hη51, hη12⟩ := lpzT_eta l η hl219 hη
  have hη0 : 0 < η := (lpzT_l219 q hq γ l η hl hη).2.1
  set σ := s.re with hσdef
  have hσ0 : 0 < 1 - η := by linarith
  have hσpos : 0 < σ := by linarith
  have hnorm : ‖s‖ ≤ σ + (g + η) := by
    have := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos hσpos] at this; linarith
  have hfac : 1 + ‖s‖ / σ ≤ (2 - η + g) / (1 - η) := by
    have h1 : 1 + ‖s‖ / σ ≤ 2 + (g + η) / σ := by
      have : ‖s‖ / σ ≤ (σ + (g + η)) / σ := div_le_div_of_nonneg_right hnorm hσpos.le
      rw [add_div, div_self hσpos.ne'] at this; linarith
    have h2 : (g + η) / σ ≤ (g + η) / (1 - η) :=
      div_le_div_of_nonneg_left (by linarith) hσ0 hσ.le
    have h3 : 2 + (g + η) / (1 - η) = (2 - η + g) / (1 - η) := by
      field_simp; ring
    linarith
  have hE : (M : ℝ) ^ (-σ) ≤ Real.exp (-(2 * l * (1 - η))) := by
    refine (lpzT_Mpow l σ hσpos.le M hM).trans (Real.exp_le_exp.mpr ?_)
    nlinarith
  set E := Real.exp (-(2 * l * (1 - η))) with hEdef
  have hE0 : 0 < E := Real.exp_pos _
  have hqg : (q : ℝ) * (2 - η + g) ≤ X - 3 := by
    have : (q : ℝ) * (1 + η) ≥ 3 := by nlinarith
    nlinarith
  -- key: `E (X - 3) ≤ 2 (1 - η)`
  have hkey : E * (X - 3) ≤ 2 * (1 - η) := by
    have hEX : E * X = Real.exp (l * (2 * η - 1)) := by
      rw [← hXl, hEdef, ← Real.exp_add]; congr 1; ring
    rcases le_or_gt η (1 / 2) with h | h
    · have h1 : Real.exp (l * (2 * η - 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      nlinarith
    · have hl225 : l < 2.25 := by
        by_contra hc; push_neg at hc; linarith [hη12 hc]
      have hX10 : X < 10 := by
        rw [← hXl]
        calc Real.exp l < Real.exp (Real.log 10) := Real.exp_lt_exp.mpr (by linarith [lpzT_log10])
          _ = 10 := Real.exp_log (by norm_num)
      have hx : l * (2 * η - 1) ≤ 0.045 := by nlinarith
      have hx0 : 0 ≤ l * (2 * η - 1) := by nlinarith
      have hexp : Real.exp (l * (2 * η - 1)) ≤ 1.05 := by
        have := Real.abs_exp_sub_one_sub_id_le (x := l * (2 * η - 1))
          (by rw [abs_of_nonneg hx0]; linarith)
        have := (abs_le.mp this).2
        nlinarith
      have hEX' : E * X ≤ 1.05 := by linarith
      -- `E (X - 3) = E X (1 - 3/X)` and `1 - 3/X ≤ 0.7`
      have h3 : E * (X - 3) * 10 ≤ E * X * 7 := by nlinarith
      nlinarith
  have hfin : (q : ℝ) / 2 * E * ((2 - η + g) / (1 - η)) ≤ 1 := by
    rw [show (q : ℝ) / 2 * E * ((2 - η + g) / (1 - η)) =
      E * ((q : ℝ) * (2 - η + g)) / (2 * (1 - η)) by field_simp]
    rw [div_le_one (by linarith)]
    calc E * ((q : ℝ) * (2 - η + g)) ≤ E * (X - 3) := mul_le_mul_of_nonneg_left hqg hE0.le
      _ ≤ 2 * (1 - η) := hkey
  have hfac0 : 0 ≤ 1 + ‖s‖ / σ := by positivity
  calc (q : ℝ) / 2 * (M : ℝ) ^ (-σ) * (1 + ‖s‖ / σ)
      ≤ (q : ℝ) / 2 * E * (1 + ‖s‖ / σ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by positivity)) hfac0
    _ ≤ (q : ℝ) / 2 * E * ((2 - η + g) / (1 - η)) :=
        mul_le_mul_of_nonneg_left hfac (by positivity)
    _ ≤ 1 := hfin

/-- The numerical tail bound for display (17). -/
private lemma lpzT_num17 (q : ℕ) (hq : 3 ≤ q) (γ l η : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3))) (hη0 : 0 < η) (hη23 : η ≤ 2 / 3) (s : ℂ)
    (hσ : 1 - η / 2 < s.re) (ht : |s.im| ≤ 2 * |γ| + η / 2) (M : ℕ)
    (hM : Real.exp (2 * l) ≤ M) :
    (q : ℝ) / 2 * (M : ℝ) ^ (-s.re) * (1 + ‖s‖ / s.re) ≤ 2 := by
  set g := |γ| with hg
  have hg0 : 0 ≤ g := abs_nonneg γ
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  set X := (q : ℝ) * (g + 3) with hX
  have hX9 : 9 ≤ X := by nlinarith
  have hXl : Real.exp l = X := by rw [hl, Real.exp_log (by linarith)]
  have hl0 : 0 ≤ l := by rw [hl]; exact Real.log_nonneg (by linarith)
  set σ := s.re with hσdef
  have hσ23 : 2 / 3 ≤ σ := by linarith
  have hσpos : 0 < σ := by linarith
  have hnorm : ‖s‖ ≤ σ + (2 * g + η / 2) := by
    have := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos hσpos] at this; linarith
  have hfac : 1 + ‖s‖ / σ ≤ 3 * (g + 3) := by
    have : ‖s‖ / σ ≤ (σ + (2 * g + η / 2)) / σ := div_le_div_of_nonneg_right hnorm hσpos.le
    rw [add_div, div_self hσpos.ne'] at this
    have h2 : (2 * g + η / 2) / σ ≤ (2 * g + η / 2) / (2 / 3) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hσ23
    have h3 : (2 * g + η / 2) / (2 / 3) = 3 * g + 3 / 4 * η := by ring
    nlinarith
  have hE : (M : ℝ) ^ (-σ) ≤ Real.exp (-l) := by
    refine (lpzT_Mpow l σ hσpos.le M hM).trans (Real.exp_le_exp.mpr ?_)
    nlinarith
  have hEX : Real.exp (-l) * X = 1 := by
    rw [← hXl, ← Real.exp_add]; simp
  have hfac0 : 0 ≤ 1 + ‖s‖ / σ := by positivity
  calc (q : ℝ) / 2 * (M : ℝ) ^ (-σ) * (1 + ‖s‖ / σ)
      ≤ (q : ℝ) / 2 * Real.exp (-l) * (3 * (g + 3)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hE (by positivity)) hfac hfac0
          (by positivity)
    _ = 3 / 2 * (Real.exp (-l) * X) := by rw [hX]; ring
    _ ≤ 2 := by rw [hEX]; norm_num

/-- The primitive character inducing a nonprincipal `χ` is nonprincipal, of nonzero modulus
at most `q`. -/
private lemma lpzT_prim {q : ℕ} (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    χ.conductor ≠ 0 ∧ χ.conductor ≤ q ∧ ∀ h : NeZero χ.conductor,
      χ.primitiveCharacter ≠ 1 := by
  have hdvd := DirichletCharacter.conductor_dvd_level χ
  have hpos : 0 < χ.conductor := Nat.pos_of_dvd_of_pos hdvd (by omega)
  refine ⟨hpos.ne', Nat.le_of_dvd (by omega) hdvd, fun _ h1 => hχ ?_⟩
  rw [← DirichletCharacter.changeLevel_primitiveCharacter χ, h1, map_one]

/-- The tail of `L(s, χ*)` beyond `m`, through `Lfun481`, for the primitive character inducing a
nonprincipal `χ` mod `q`, `q ≥ 3`, and `Re s > 0`. -/
private lemma lpzT_prim_tail {q : ℕ} (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (m : ℕ) (s : ℂ) (hs : 0 < s.re) :
    ‖Lfun481 χ.primitiveCharacter s - iwPart1122 χ.primitiveCharacter s 1 (m + 1)‖ ≤
      (q : ℝ) / 2 * ((m + 1 : ℕ) : ℝ) ^ (-s.re) * (1 + ‖s‖ / s.re) := by
  obtain ⟨h0, hle, hne⟩ := lpzT_prim hq χ hχ
  haveI : NeZero χ.conductor := ⟨h0⟩
  have hL : Lfun481 χ.primitiveCharacter s =
      DirichletCharacter.LFunction χ.primitiveCharacter s := by
    unfold Lfun481; rw [dif_neg h0]
  rw [hL]
  refine (lpzT_main χ.primitiveCharacter (hne this) m s hs).trans ?_
  have hc : (χ.conductor : ℝ) ≤ q := by exact_mod_cast hle
  have h1 : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ (-s.re) * (1 + ‖s‖ / s.re) := by positivity
  nlinarith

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
  obtain ⟨hθpos, _, _, _⟩ := iwaniec_params1122 q hq γ l η θ hl hη hθ
  obtain ⟨_, _, hη51⟩ := lpzT_l219 q hq γ l η hl hη
  rw [Metric.mem_ball, dist_eq_norm] at hs
  set c : ℂ := ((1 + 5 * θ : ℝ) : ℂ) + (γ : ℂ) * Complex.I with hc
  have hcre : c.re = 1 + 5 * θ := by simp [hc]
  have hcim : c.im = γ := by simp [hc]
  have hre := Complex.abs_re_le_norm (s - c)
  have him := Complex.abs_im_le_norm (s - c)
  rw [Complex.sub_re, hcre] at hre
  rw [Complex.sub_im, hcim] at him
  have hσ : 1 - η < s.re := by
    have := (abs_le.mp (hre.trans hs.le)).1; linarith
  have ht : |s.im| ≤ |γ| + η := by
    have h1 := abs_sub_abs_le_abs_sub s.im γ
    linarith
  have hs0 : 0 < s.re := by linarith
  refine (lpzT_prim_tail hq χ hχ _ s hs0).trans ?_
  refine lpzT_num16 q hq γ l η hl hη s hσ ht _ ?_
  have := (Nat.lt_floor_add_one (iwZ1122 l)).le
  unfold iwZ1122 at this; exact_mod_cast this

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
private lemma lpz8_part_empty_t11958 {N : ℕ} (ψ : DirichletCharacter ℂ N) (s : ℂ) {a b : ℕ}
    (h : b ≤ a) : iwPart1122 ψ s a b = 0 := by
  unfold iwPart1122
  rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty]

private lemma lpz8_dyadic_t11958 {N : ℕ} (ψ : DirichletCharacter ℂ N) (s : ℂ) (B : ℝ)
    (hB : 0 ≤ B) :
    ∀ (k a b : ℕ), 1 ≤ a → b ≤ a * 2 ^ k →
      (∀ n m : ℕ, a ≤ n → n < m → m ≤ 2 * n → m ≤ b → ‖iwPart1122 ψ s n m‖ ≤ B) →
      ‖iwPart1122 ψ s a b‖ ≤ k * B := by
  intro k
  induction k with
  | zero =>
    intro a b _ hb _
    rw [lpz8_part_empty_t11958 ψ s (by simpa using hb), norm_zero]
    simp
  | succ k ih =>
    intro a b ha hb hblk
    rcases le_or_gt b a with hba | hab
    · rw [lpz8_part_empty_t11958 ψ s hba, norm_zero]
      positivity
    · set c := min (2 * a) b with hc
      have hac : a < c := by omega
      have hcb : c ≤ b := min_le_right _ _
      have hc2 : c ≤ 2 * a := min_le_left _ _
      rw [lpz8_part_add ψ s hac.le hcb]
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

private lemma lpz8_l_ge_two_t11958 (q : ℕ) (hq : 3 ≤ q) (γ l : ℝ)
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

private lemma lpz8_l_large_t11958 (q : ℕ) (hq : 3 ≤ q) (γ l : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3))) (hYZ : iwY1122 l ≤ iwZ1122 l) : 30 ≤ l := by
  have hl2 := lpz8_l_ge_two_t11958 q hq γ l hl
  have hL : 1 ≤ Real.log (2 * l) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have h1 : 1 ≤ l * Real.log (2 * l) := by nlinarith
  have hX : 1 ≤ (l * Real.log (2 * l)) ^ (3 / 4 : ℝ) := Real.one_le_rpow h1 (by norm_num)
  unfold iwY1122 iwZ1122 at hYZ
  rw [Real.exp_le_exp] at hYZ
  linarith

private lemma lpz8_blk_count_t11958 (l : ℝ) (hl : 20 ≤ l) :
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

private lemma lpz8_blk_YZ_t11958 (l : ℝ) (a : ℕ) (haY : ⌈iwY1122 l⌉₊ ≤ a) (haZ : a ≤ ⌊iwZ1122 l⌋₊) :
    iwY1122 l ≤ iwZ1122 l := by
  have h1 := Nat.le_ceil (iwY1122 l)
  have h2 : (⌈iwY1122 l⌉₊ : ℝ) ≤ (⌊iwZ1122 l⌋₊ : ℝ) := by exact_mod_cast haY.trans haZ
  have h3 : (⌊iwZ1122 l⌋₊ : ℝ) ≤ iwZ1122 l :=
    Nat.floor_le (by unfold iwZ1122; exact (Real.exp_pos _).le)
  linarith

private lemma lpz8_blocksum_t11958 {N : ℕ} (ψ : DirichletCharacter ℂ N) (s : ℂ) (q : ℕ)
    (hq : 3 ≤ q) (γ l c : ℝ) (hl : l = Real.log ((q : ℝ) * (|γ| + 3))) (hc : 0 ≤ c)
    (a : ℕ) (haY : ⌈iwY1122 l⌉₊ ≤ a) (ha1 : 1 ≤ a) (haZ : a ≤ ⌊iwZ1122 l⌋₊ + 1)
    (hblk : ∀ n m : ℕ, a ≤ n → n < m → m ≤ 2 * n → m ≤ ⌊iwZ1122 l⌋₊ + 1 →
      ‖iwPart1122 ψ s n m‖ ≤ c / (3 * l)) :
    ‖iwPart1122 ψ s a (⌊iwZ1122 l⌋₊ + 1)‖ ≤ c := by
  rcases Nat.lt_or_ge a (⌊iwZ1122 l⌋₊ + 1) with haZ' | haZ'
  · have hYZ := lpz8_blk_YZ_t11958 l a haY (by omega)
    have hl30 := lpz8_l_large_t11958 q hq γ l hl hYZ
    have hk := lpz8_blk_count_t11958 l (by linarith)
    have hb : ⌊iwZ1122 l⌋₊ + 1 ≤ a * 2 ^ (Nat.clog 2 (⌊iwZ1122 l⌋₊ + 1)) :=
      le_trans (Nat.le_pow_clog (by norm_num) _) (Nat.le_mul_of_pos_left _ (by omega))
    have h := lpz8_dyadic_t11958 ψ s (c / (3 * l)) (by positivity)
      (Nat.clog 2 (⌊iwZ1122 l⌋₊ + 1)) a _ ha1 hb hblk
    refine h.trans ?_
    have hl0 : 0 < 3 * l := by linarith
    rw [mul_div_assoc', div_le_iff₀ hl0]
    nlinarith
  · have he : a = ⌊iwZ1122 l⌋₊ + 1 := le_antisymm haZ haZ'
    rw [he, lpz8_part_empty_t11958 _ _ le_rfl, norm_zero]
    exact hc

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
  refine lpz8_blocksum_t11958 χ.primitiveCharacter s q hq γ l 1 hl zero_le_one a haY
    (by omega) haZ (fun n m hn hnm hm hmb => ?_)
  -- BLOCKED: OUT OF REACH. Needs Iwaniec 1974 Lemmas 4-7 and Vinogradov 1951 character sum bounds.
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
  obtain ⟨hθpos, _, _, _⟩ := iwaniec_params1122 q hq γ l η θ hl hη hθ
  obtain ⟨_, hη0, hη51⟩ := lpzT_l219 q hq γ l η hl hη
  rw [Metric.mem_ball, dist_eq_norm] at hs
  set c : ℂ := ((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I with hc
  have hcre : c.re = 1 + 5 * θ := by simp [hc]
  have hcim : c.im = 2 * γ := by simp [hc]
  have hre := Complex.abs_re_le_norm (s - c)
  have him := Complex.abs_im_le_norm (s - c)
  rw [Complex.sub_re, hcre] at hre
  rw [Complex.sub_im, hcim] at him
  have hσ : 1 - η / 2 < s.re := by
    have := (abs_le.mp (hre.trans hs.le)).1; linarith
  have ht : |s.im| ≤ 2 * |γ| + η / 2 := by
    have h1 := abs_sub_abs_le_abs_sub s.im (2 * γ)
    rw [abs_mul, abs_two] at h1
    linarith
  have hs0 : 0 < s.re := by linarith
  refine (lpzT_prim_tail hq ψ hψ _ s hs0).trans ?_
  refine lpzT_num17 q hq γ l η hl hη0 (by linarith) s hσ ht _ ?_
  have := (Nat.lt_floor_add_one (iwZ1122 l)).le
  unfold iwZ1122 at this; exact_mod_cast this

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
  refine lpz8_blocksum_t11958 ψ.primitiveCharacter s q hq γ l 2 hl zero_le_two a haY
    (by omega) haZ (fun n m hn hnm hm hmb => ?_)
  -- BLOCKED: OUT OF REACH. Needs Iwaniec 1974 Lemmas 4-7 and Vinogradov 1951 character sum bounds.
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
#print axioms LeanLab.LPZ2007.iwaniec_lemma8_tail16_1122
#print axioms LeanLab.LPZ2007.iwaniec_lemma8_tail17_1122

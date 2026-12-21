/-
Split of the LEAF statement `leaf_signed_sum_localizes` of
`LeanLab.ExceptionalSet.SPLIT_leaf_gap_core`, unit U-1539, P0082 Bruedern and Perelli 1998.

The parent says that a value of the parity signed sum
`Σ_{N/2 < n ≤ N} (-1)^{ν_n} e(α F(n))` above `N ℰ^(-1/3)`, with `|α| ≤ F γ N ^ δ`, forces `α`
within `F γ N ^ (δ - 1)` of a half-integer.  The paper's argument is §7, p. 369 to 370, the
proof of Lemma 9: the parity condition is expanded in a smoothed Fourier series, display (41),
so that the sum becomes `Σ_h c_h Φ(α + h/2)` up to an error, with `Φ` the full sum and the
coefficients bounded by display (40); the terms with large `|h|` are dropped; and Theorem 2
bounds every remaining `Φ(α + h/2)` with `|α + h/2| > F γ N ^ (δ - 1)`.  The split follows
those two steps:

* `leaf_signed_fourier_large_translate`, displays (40) and (41) with the large `|h|` removed:
  a large signed sum forces a large full sum `‖Φ(α + h/2)‖ > N ℰ^(-1)` at some integer
  `|h| ≤ ℰ`.
* `leaf_full_sum_translate_range`, Theorem 2 in the range of the translates: the full sum is at
  most `N ℰ^(-1)` for `F γ N ^ (δ - 1) < |β| ≤ F γ N ^ δ + ℰ`.  This one is proved here from the
  lab's statement `theorem2` of `State1539` and the proved comparisons of
  `SPLIT_feed1122_leaf_full_sum_minor_arc`, up to the LEAF `leaf_translate_large_beta` for the
  translates beyond the range of Theorem 2, which is eventually empty when `δ < (γ - 1) / 2`.

The assembly then takes `-h` as the required integer.  The paper takes `Δ = ℰ^(-1/3)` and
`|h| ≤ ℰ^(2/3)`; with those choices the error of (41) and the tail beyond `ℰ^(2/3)` are both of
the size of the threshold `N ℰ^(-1/3)` itself, so the leaf allows `|h| ≤ ℰ`, which leaves room
for `Δ = ℰ^(-1/2)`.

AI wrote the Lean code.  Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.SPLIT_feed1122_leaf_full_sum_minor_arc
import LeanLab.ExceptionalSet.SquareWaveData722

namespace LeanLab.ExceptionalSet.U1539

open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)

private theorem s5_07_eC_add_local (a b : ℝ) : eC (a + b) = eC a * eC b := by
  unfold eC; rw [← Complex.exp_add]; congr 1; push_cast; ring

private theorem s5_07_norm_eC_local (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  have : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

/-- Display (31) and Lemma 4 of p. 359 with `α = 1`: the near integer count. Proved from the
named hypothesis `Lemma4`. -/
private theorem near_integer_count_of_lemma4_local (hL4 : Lemma4) (γ : ℝ) (hγ₁ : 1 < γ) (hγ₂ : γ < 3 / 2) :
    ∃ κ' B : ℝ, 0 < κ' ∧ ∀ N : ℕ, 2 ≤ N → ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 / 4 →
      (((Finset.Ioc (N / 2) N).filter (fun n : ℕ =>
          ¬ (Δ ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) ≤ 1 - Δ))).card : ℝ)
        ≤ Δ * N + 2 * (B * N * Real.exp (-κ' * Real.log N ^ (3 - 2 * γ))) := by
  obtain ⟨κ', B, hκ', hL⟩ := hL4 γ hγ₁ hγ₂
  refine ⟨κ', B, hκ', fun N hN Δ hΔ₀ hΔ₁ => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hF1 : 1 < F γ N := by
    unfold LeanLab.ExceptionalSet.BrudernPerelli1998.F
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (Real.rpow_pos_of_pos (Real.log_pos hNr) _)
  have hα : F γ N ^ (-(1 / 2 : ℝ)) < |(1 : ℝ)| := by
    rw [abs_one]
    exact Real.rpow_lt_one_of_one_lt_of_neg hF1 (by norm_num)
  have h1 := hL N hN1 1 hα (by simp) Δ 0 le_rfl hΔ₀ (by linarith)
  have h2 := hL N hN1 1 hα (by simp) 1 (1 - Δ) (by linarith) (by linarith) le_rfl
  simp only [one_mul] at h1 h2
  set S := Finset.Ioc (N / 2) N
  have hsub : S.filter (fun n : ℕ => ¬ (Δ ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) ≤ 1 - Δ))
      ⊆ S.filter (fun n : ℕ => 0 ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) < Δ) ∪
        S.filter (fun n : ℕ => 1 - Δ ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) < 1) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_union, not_and_or, not_le] at hn ⊢
    have h0 := Int.fract_nonneg (F γ n)
    have h1' := Int.fract_lt_one (F γ n)
    rcases hn with ⟨hS, h | h⟩
    · exact Or.inl ⟨hS, h0, h⟩
    · exact Or.inr ⟨hS, h.le, h1'⟩
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcardR : ((S.filter (fun n : ℕ =>
      ¬ (Δ ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) ≤ 1 - Δ))).card : ℝ)
      ≤ ((S.filter (fun n : ℕ => 0 ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) < Δ)).card : ℝ) +
        ((S.filter (fun n : ℕ => 1 - Δ ≤ Int.fract (F γ n) ∧
          Int.fract (F γ n) < 1)).card : ℝ) := by
    exact_mod_cast hcard
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have a1 := (abs_le.mp h1).2
  have a2 := (abs_le.mp h2).2
  linarith

/-- The numerical comparison of the assembly: `4 s⁻³ + 4 b s⁻⁶ ≤ s⁻² / 2` once
`s ≥ 20 + 24 b`, `b ≥ 0`. -/
private theorem s5_07_numeric_local (s b : ℝ) (hb : 0 ≤ b) (hs : 20 + 24 * b ≤ s) :
    4 * (s ^ 3)⁻¹ + 4 * b * (s ^ 6)⁻¹ ≤ (s ^ 2)⁻¹ / 2 := by
  have hs0 : 0 < s := by linarith
  have h2 : 0 < s ^ 2 := by positivity
  have h3 : 0 < s ^ 3 := by positivity
  have h6 : 0 < s ^ 6 := by positivity
  have e3 : (s ^ 3)⁻¹ = (s ^ 2)⁻¹ * s⁻¹ := by rw [← mul_inv]; ring
  have e6 : (s ^ 6)⁻¹ = (s ^ 2)⁻¹ * (s ^ 4)⁻¹ := by rw [← mul_inv]; ring
  rw [e3, e6]
  have hi : s⁻¹ ≤ 1 / 20 := by
    rw [inv_le_comm₀ hs0 (by norm_num)]; linarith
  have hs4 : s ≤ s ^ 4 := by
    calc s = s ^ 1 := (pow_one s).symm
      _ ≤ s ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hB' : b * (s ^ 4)⁻¹ ≤ 1 / 24 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
  have hp : 0 ≤ (s ^ 2)⁻¹ := by positivity
  have k1 : 4 * ((s ^ 2)⁻¹ * s⁻¹) ≤ (s ^ 2)⁻¹ * (4 / 20) := by
    have := mul_le_mul_of_nonneg_left hi hp; linarith
  have k2 : 4 * b * ((s ^ 2)⁻¹ * (s ^ 4)⁻¹) ≤ (s ^ 2)⁻¹ * (4 / 24) := by
    have := mul_le_mul_of_nonneg_left hB' hp
    calc 4 * b * ((s ^ 2)⁻¹ * (s ^ 4)⁻¹) = 4 * ((s ^ 2)⁻¹ * (b * (s ^ 4)⁻¹)) := by ring
      _ ≤ 4 * ((s ^ 2)⁻¹ * (1 / 24)) := by linarith
      _ = (s ^ 2)⁻¹ * (4 / 24) := by ring
  linarith

/-- LEAF: displays (40) and (41), p. 370, with the count of Lemma 4 and display (31), HARD.
For `1 < γ < 3/2` and `0 < δ < 1`, uniformly in every sufficiently small `κ`, eventually: for
`|α| ≤ F γ N ^ δ` there are coefficients `c_h` with `|c_h| ≤ 2 / (|h| + 1)`, the bound of the
smoothed square wave of display (40), such that the parity signed sum is at most
`N ℰ^(-1/3) / 2 + Σ_{|h| ≤ ⌊ℰ⌋} |c_h| ‖Σ_{N/2 < n ≤ N} e((α + h/2) F(n))‖`.  The term
`N ℰ^(-1/3) / 2` absorbs the smoothing error, bounded through Lemma 4 and display (31), and the
tail of the Fourier series beyond `|h| ≤ ℰ`, with smoothing width `Δ = ℰ^(-1/2)`. -/
private theorem leaf_signed_smoothed_expansion_local (γ δ : ℝ) (hγ₁ : 1 < γ) (hγ₂ : γ < 3 / 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ α : ℝ,
        |α| ≤ F γ N ^ δ →
        ∃ c : ℤ → ℝ, (∀ h : ℤ, |c h| ≤ 2 / (|(h : ℝ)| + 1)) ∧
          ‖∑ n ∈ Finset.Ioc (N / 2) N, (-1 : ℂ) ^ (nu γ n) * eC (α * F γ n)‖
            ≤ N * calE γ κ N ^ (-(1 / 3 : ℝ)) / 2 +
              ∑ h ∈ Finset.Icc (-⌊calE γ κ N⌋) ⌊calE γ κ N⌋,
                |c h| * ‖∑ n ∈ Finset.Ioc (N / 2) N, eC ((α + h / 2) * F γ n)‖ := by

  obtain ⟨κ', B, hκ', hcount⟩ := near_integer_count_of_lemma4_local lemma4 γ hγ₁ hγ₂
  refine ⟨κ', hκ', fun κ hκ hκle => ?_⟩
  set g : ℝ := 3 - 2 * γ with hg
  have hg0 : 0 < g := by linarith
  set T : ℝ := 20 + 24 * |B| with hT
  have hT1 : 1 ≤ T := by have := abs_nonneg B; linarith
  set A : ℝ := (6 * Real.log T / κ) ^ g⁻¹ with hA
  refine ⟨⌈Real.exp A⌉₊ + 2, fun N hN α _ => ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hNA : Real.exp A ≤ (N : ℝ) := by
    have := Nat.le_ceil (Real.exp A)
    have h' : (⌈Real.exp A⌉₊ : ℝ) ≤ N := by exact_mod_cast (by omega : _ ≤ N)
    linarith
  have hlogA : A ≤ Real.log N := by
    rw [← Real.log_exp A]; exact Real.log_le_log (Real.exp_pos _) hNA
  have hA0 : 0 ≤ A := Real.rpow_nonneg (div_nonneg (by
    have := Real.log_nonneg hT1; linarith) hκ.le) _
  set L := Real.log (N : ℝ) ^ g with hL
  have hL0 : 0 ≤ L := Real.rpow_nonneg (le_trans hA0 hlogA) _
  have hLT : 6 * Real.log T / κ ≤ L := by
    have h1 : ((6 * Real.log T / κ) ^ g⁻¹) ^ g ≤ L :=
      Real.rpow_le_rpow hA0 hlogA hg0.le
    rwa [Real.rpow_inv_rpow (div_nonneg (by have := Real.log_nonneg hT1; linarith) hκ.le)
      hg0.ne'] at h1
  have hx : 6 * Real.log T ≤ κ * L := by
    have := mul_le_mul_of_nonneg_left hLT hκ.le
    have h6 : κ * (6 * Real.log T / κ) = 6 * Real.log T := by field_simp
    linarith
  set s := Real.exp (κ * L / 6) with hs
  have hsT : T ≤ s := by
    rw [hs, ← Real.exp_log (by linarith : (0 : ℝ) < T)]
    exact Real.exp_le_exp.mpr (by linarith)
  have hs20 : 20 ≤ s := by have := abs_nonneg B; linarith
  have hspos : 0 < s := by linarith
  have hE : calE γ κ N = s ^ 6 := by
    unfold calE; rw [hs, ← Real.exp_nat_mul]; congr 1; rw [hL]; push_cast; ring
  have hE3 : calE γ κ N ^ (-(1 / 3 : ℝ)) = (s ^ 2)⁻¹ := by
    unfold calE
    rw [← Real.exp_mul, hs, ← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1; rw [hL]; push_cast; ring
  have hexpB : Real.exp (-κ' * Real.log N ^ (3 - 2 * γ)) ≤ (s ^ 6)⁻¹ := by
    rw [← hE]; unfold calE; rw [← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    rw [← hg, ← hL]
    nlinarith
  set E := calE γ κ N with hEdef
  set H : ℤ := ⌊E⌋ with hHdef
  have hEge : (20 : ℝ) ≤ E := by
    rw [hE]
    have : s ≤ s ^ 6 := by
      calc s = s ^ 1 := (pow_one s).symm
        _ ≤ s ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hH1 : 1 ≤ H := by
    rw [hHdef]; exact Int.le_floor.mpr (by push_cast; linarith)
  have hHR : E / 2 ≤ (H : ℝ) := by
    have := Int.lt_floor_add_one E
    rw [← hHdef] at this; linarith
  set Δ : ℝ := (s ^ 3)⁻¹ with hΔ
  have hs3 : (8000 : ℝ) ≤ s ^ 3 := by nlinarith
  have hΔ₀ : 0 < Δ := by positivity
  have hΔ₁ : Δ ≤ 1 / 4 := by
    rw [hΔ]; rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨b, hb, hbw⟩ := leaf_s5_07_square_wave_truncation_of_leaves Δ hΔ₀ hΔ₁ H hH1
  refine ⟨fun h => ‖b h‖, fun h => by rw [abs_of_nonneg (norm_nonneg _)]; exact hb h, ?_⟩
  simp only [abs_of_nonneg (norm_nonneg _)]
  -- the expansion
  set S := Finset.Ioc (N / 2) N with hSdef
  set I := Finset.Icc (-H) H with hIdef
  set err : ℕ → ℂ := fun n =>
    (-1 : ℂ) ^ (nu γ n) - ∑ h ∈ I, b h * eC (h / 2 * F γ n) with herr
  have hsplit : ∑ n ∈ S, (-1 : ℂ) ^ (nu γ n) * eC (α * F γ n)
      = ∑ h ∈ I, b h * ∑ n ∈ S, eC ((α + h / 2) * F γ n) +
        ∑ n ∈ S, err n * eC (α * F γ n) := by
    have : ∀ n ∈ S, (-1 : ℂ) ^ (nu γ n) * eC (α * F γ n)
        = ∑ h ∈ I, b h * eC ((α + h / 2) * F γ n) + err n * eC (α * F γ n) := by
      intro n _
      rw [herr]
      simp only
      have hh : ∀ h ∈ I, b h * eC ((α + h / 2) * F γ n)
          = b h * eC (h / 2 * F γ n) * eC (α * F γ n) := by
        intro h _
        rw [mul_assoc, ← s5_07_eC_add_local]; congr 2; ring
      rw [Finset.sum_congr rfl hh, ← Finset.sum_mul]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun h _ => (Finset.mul_sum _ _ _).symm)
  rw [hsplit]
  have hmain : ‖∑ h ∈ I, b h * ∑ n ∈ S, eC ((α + h / 2) * F γ n)‖
      ≤ ∑ h ∈ I, ‖b h‖ * ‖∑ n ∈ S, eC ((α + h / 2) * F γ n)‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl (fun h _ => norm_mul _ _)
  -- the error sum
  set near := S.filter (fun n : ℕ => ¬ (Δ ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) ≤ 1 - Δ))
    with hnear
  have herrn : ∀ n ∈ S, ‖err n * eC (α * F γ n)‖
      ≤ 1 / (H * Δ) + 2 * (if n ∈ near then 1 else 0) := by
    intro n hn
    rw [norm_mul, s5_07_norm_eC_local, mul_one]
    obtain ⟨hall, hfar⟩ := hbw (F γ n)
    have hnu : nu γ n = ⌊F γ n⌋ := rfl
    simp only [herr, hnu]
    by_cases hmem : n ∈ near
    · rw [if_pos hmem]; linarith
    · rw [if_neg hmem]
      have : Δ ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) ≤ 1 - Δ := by
        by_contra hc; exact hmem (Finset.mem_filter.mpr ⟨hn, hc⟩)
      linarith [hfar this.1 this.2]
  have hcnt : ∑ n ∈ S, (1 / (H * Δ) + 2 * (if n ∈ near then (1 : ℝ) else 0))
      = S.card * (1 / (H * Δ)) + 2 * near.card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
  have herrsum : ‖∑ n ∈ S, err n * eC (α * F γ n)‖
      ≤ S.card * (1 / (H * Δ)) + 2 * near.card := by
    rw [← hcnt]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum herrn)
  have hnearc := hcount N hN2 Δ hΔ₀ hΔ₁
  have hScard : (S.card : ℝ) ≤ N := by
    have : S.card ≤ N := by
      rw [hSdef, Nat.card_Ioc]; omega
    exact_mod_cast this
  -- numerics in `s`
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hHΔ : 1 / (H * Δ) ≤ 2 * (s ^ 3)⁻¹ := by
    have hHpos : (0 : ℝ) < H := by exact_mod_cast hH1
    rw [div_le_iff₀ (by positivity)]
    have h1 : s ^ 6 / 2 ≤ (H : ℝ) := by rw [← hE]; exact hHR
    have h2 : 2 * (s ^ 3)⁻¹ * (H * Δ) = 2 * H * ((s ^ 3)⁻¹ * (s ^ 3)⁻¹) := by rw [hΔ]; ring
    rw [h2]
    have h3 : (s ^ 3)⁻¹ * (s ^ 3)⁻¹ = (s ^ 6)⁻¹ := by
      rw [← mul_inv]; congr 1; ring
    rw [h3]
    have h4 : 2 * (s ^ 6 / 2) * (s ^ 6)⁻¹ = 1 := by field_simp
    have h5 : 0 ≤ (s ^ 6)⁻¹ := by positivity
    nlinarith
  have hBpart : 2 * (B * N * Real.exp (-κ' * Real.log N ^ (3 - 2 * γ)))
      ≤ 2 * (|B| * N * (s ^ 6)⁻¹) := by
    have he0 : 0 ≤ Real.exp (-κ' * Real.log N ^ (3 - 2 * γ)) := (Real.exp_pos _).le
    have : B * N * Real.exp (-κ' * Real.log N ^ (3 - 2 * γ))
        ≤ |B| * N * Real.exp (-κ' * Real.log N ^ (3 - 2 * γ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self B) hN0) he0
    have h2 : |B| * N * Real.exp (-κ' * Real.log N ^ (3 - 2 * γ)) ≤ |B| * N * (s ^ 6)⁻¹ :=
      mul_le_mul_of_nonneg_left hexpB (mul_nonneg (abs_nonneg B) hN0)
    linarith
  -- final comparison: 4 N s⁻³ + 4 |B| N s⁻⁶ ≤ N s⁻² / 2
  have hfin : (N : ℝ) * (2 * (s ^ 3)⁻¹) + 2 * (Δ * N + 2 * (|B| * N * (s ^ 6)⁻¹))
      ≤ N * (s ^ 2)⁻¹ / 2 := by
    have key := s5_07_numeric_local s |B| (abs_nonneg B) (by linarith)
    calc (N : ℝ) * (2 * (s ^ 3)⁻¹) + 2 * (Δ * N + 2 * (|B| * N * (s ^ 6)⁻¹))
        = N * (4 * (s ^ 3)⁻¹ + 4 * |B| * (s ^ 6)⁻¹) := by rw [hΔ]; ring
      _ ≤ N * ((s ^ 2)⁻¹ / 2) := mul_le_mul_of_nonneg_left key hN0
      _ = N * (s ^ 2)⁻¹ / 2 := by ring
  have hfull : ‖∑ n ∈ S, err n * eC (α * F γ n)‖ ≤ N * E ^ (-(1 / 3 : ℝ)) / 2 := by
    rw [hEdef, hE3]
    have hc1 : S.card * (1 / (H * Δ)) ≤ (N : ℝ) * (2 * (s ^ 3)⁻¹) := by
      apply mul_le_mul hScard hHΔ (by positivity) hN0
    have hc2 : (near.card : ℝ) ≤ Δ * N + 2 * (|B| * N * (s ^ 6)⁻¹) := by
      rw [hnear]; linarith
    linarith
  calc ‖∑ h ∈ I, b h * ∑ n ∈ S, eC ((α + h / 2) * F γ n) +
        ∑ n ∈ S, err n * eC (α * F γ n)‖
      ≤ ‖∑ h ∈ I, b h * ∑ n ∈ S, eC ((α + h / 2) * F γ n)‖ +
        ‖∑ n ∈ S, err n * eC (α * F γ n)‖ := norm_add_le _ _
    _ ≤ _ := by rw [add_comm (N * E ^ (-(1 / 3 : ℝ)) / 2)]; linarith

/-- LEAF: the coefficient sum of display (41), p. 370, MEDIUM.  For `1 < γ < 3/2` and every
`κ > 0`, eventually `Σ_{|h| ≤ ⌊ℰ⌋} 2 / (|h| + 1) ≤ ℰ^(2/3) / 2`: the left side is of size
`log ℰ` and `ℰ = exp(κ (log N)^(3 - 2γ))` tends to infinity. -/
private theorem leaf_square_wave_coeff_sum_local (γ : ℝ) (hγ₁ : 1 < γ) (hγ₂ : γ < 3 / 2)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∑ h ∈ Finset.Icc (-⌊calE γ κ N⌋) ⌊calE γ κ N⌋, (2 : ℝ) / (|(h : ℝ)| + 1)
        ≤ calE γ κ N ^ (2 / 3 : ℝ) / 2 := by
  -- partial sums bounded by `8 √(M+1)` by induction on `M`
  have hind : ∀ M : ℕ, ∑ h ∈ Finset.Icc (-(M : ℤ)) M, (2 : ℝ) / (|(h : ℝ)| + 1)
      ≤ 8 * Real.sqrt ((M : ℝ) + 1) := by
    intro M
    induction M with
    | zero =>
      simp
      have : (1 : ℝ) ≤ Real.sqrt 1 := by rw [Real.sqrt_one]
      linarith
    | succ M ih =>
      have hset : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ)
          = insert (-((M : ℤ) + 1)) (insert ((M : ℤ) + 1) (Finset.Icc (-(M : ℤ)) M)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
      rw [hset, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have e1 : |(((-((M : ℤ) + 1)) : ℤ) : ℝ)| = (M : ℝ) + 1 := by
        push_cast; rw [abs_neg]; exact abs_of_pos (by positivity)
      have e2 : |((((M : ℤ) + 1) : ℤ) : ℝ)| = (M : ℝ) + 1 := by
        push_cast; exact abs_of_pos (by positivity)
      rw [e1, e2]
      set a := Real.sqrt ((M : ℝ) + 1) with ha
      set b := Real.sqrt (((M + 1 : ℕ) : ℝ) + 1) with hb
      have ha2 : a ^ 2 = (M : ℝ) + 1 := Real.sq_sqrt (by positivity)
      have hb2 : b ^ 2 = (M : ℝ) + 2 := by
        rw [hb, Real.sq_sqrt (by positivity)]; push_cast; ring
      have ha0 : 0 ≤ a := Real.sqrt_nonneg _
      have hb0 : 0 ≤ b := Real.sqrt_nonneg _
      have hb1 : 1 ≤ b := by nlinarith
      have hab : a ≤ b := by nlinarith
      have hstep : (2 : ℝ) / ((M : ℝ) + 1 + 1) + 2 / ((M : ℝ) + 1 + 1) ≤ 8 * (b - a) := by
        have hpos : (0 : ℝ) < (M : ℝ) + 1 + 1 := by positivity
        rw [← add_div, div_le_iff₀ hpos]
        have hprod : (b - a) * (b + a) = 1 := by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hab) hb0, mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hb1)]
      linarith
  set g : ℝ := 3 - 2 * γ with hg
  have hg0 : 0 < g := by linarith
  set A : ℝ := (132 / κ) ^ g⁻¹ with hA
  refine ⟨⌈Real.exp A⌉₊ + 1, fun N hN => ?_⟩
  have hNA : Real.exp A ≤ (N : ℝ) := by
    have := Nat.le_ceil (Real.exp A)
    have h' : (⌈Real.exp A⌉₊ : ℝ) ≤ N := by exact_mod_cast (by omega : _ ≤ N)
    linarith
  have hlogA : A ≤ Real.log N := by
    rw [← Real.log_exp A]; exact Real.log_le_log (Real.exp_pos _) hNA
  have hA0 : 0 ≤ A := Real.rpow_nonneg (by positivity) _
  set L := Real.log (N : ℝ) ^ g with hL
  have hLT : 132 / κ ≤ L := by
    have h1 : ((132 / κ) ^ g⁻¹) ^ g ≤ L :=
      Real.rpow_le_rpow hA0 hlogA hg0.le
    rwa [Real.rpow_inv_rpow (by positivity) hg0.ne'] at h1
  have hx : 132 ≤ κ * L := by
    have := mul_le_mul_of_nonneg_left hLT hκ.le
    have h6 : κ * (132 / κ) = 132 := by field_simp
    linarith
  set s := Real.exp (κ * L / 6) with hs
  have hs23 : 23 ≤ s := by
    have := Real.add_one_le_exp (κ * L / 6); linarith
  have hE : calE γ κ N = s ^ 6 := by
    unfold calE; rw [hs, ← Real.exp_nat_mul]; congr 1; rw [hL]; push_cast; ring
  have hE23 : calE γ κ N ^ (2 / 3 : ℝ) = s ^ 4 := by
    unfold calE; rw [← Real.exp_mul, hs, ← Real.exp_nat_mul]; congr 1; rw [hL]; push_cast; ring
  rw [hE23]
  set E := calE γ κ N with hEdef
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hfl0 : 0 ≤ ⌊E⌋ := Int.floor_nonneg.mpr hE0
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ⌊E⌋ = (M : ℤ) := ⟨⌊E⌋.toNat, (Int.toNat_of_nonneg hfl0).symm⟩
  rw [hM]
  refine le_trans (hind M) ?_
  have hME : (M : ℝ) ≤ E := by
    have := Int.floor_le E; rw [hM] at this; exact_mod_cast this
  have hsq : Real.sqrt ((M : ℝ) + 1) ≤ s ^ 4 / 16 := by
    rw [Real.sqrt_le_left (by positivity)]
    have hs2 : (529 : ℝ) ≤ s ^ 2 := by nlinarith
    have h6 : (1 : ℝ) ≤ s ^ 6 := one_le_pow₀ (by linarith)
    have h8 : 529 * s ^ 6 ≤ s ^ 8 := by
      have : s ^ 8 = s ^ 2 * s ^ 6 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hs2 (by linarith)
    have hsq' : (s ^ 4 / 16) ^ 2 = s ^ 8 / 256 := by ring
    rw [hsq']
    rw [hE] at hME
    linarith
  linarith

/-- `leaf_signed_fourier_large_translate`, exact statement, from the two leaves. -/
private theorem leaf_signed_fourier_large_translate_of_leaves_local (γ δ : ℝ) (hγ₁ : 1 < γ) (hγ₂ : γ < 3 / 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ α : ℝ,
        |α| ≤ F γ N ^ δ →
          N * calE γ κ N ^ (-(1 / 3 : ℝ))
              < ‖∑ n ∈ Finset.Ioc (N / 2) N, (-1 : ℂ) ^ (nu γ n) * eC (α * F γ n)‖ →
        ∃ h : ℤ, |(h : ℝ)| ≤ calE γ κ N ∧
          N * calE γ κ N ^ (-1 : ℝ)
            < ‖∑ n ∈ Finset.Ioc (N / 2) N, eC ((α + h / 2) * F γ n)‖ := by
  obtain ⟨κ₀, hκ₀, hE⟩ := leaf_signed_smoothed_expansion_local γ δ hγ₁ hγ₂ hδ₀ hδ₁
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κ hκ hκle
  obtain ⟨N₁, hN₁⟩ := hE κ hκ hκle
  obtain ⟨N₂, hN₂⟩ := leaf_square_wave_coeff_sum_local γ hγ₁ hγ₂ κ hκ
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN α hα hlarge
  obtain ⟨c, hc, hexp⟩ := hN₁ N (le_trans (le_max_left _ _) hN) α hα
  have hW := hN₂ N (le_trans (le_max_right _ _) hN)
  set E := calE γ κ N with hEdef
  have hEpos : 0 < E := by rw [hEdef]; unfold calE; exact Real.exp_pos _
  by_contra hno
  push_neg at hno
  set S := Finset.Icc (-⌊E⌋) ⌊E⌋ with hS
  have hterm : ∀ h ∈ S,
      |c h| * ‖∑ n ∈ Finset.Ioc (N / 2) N, eC ((α + h / 2) * F γ n)‖
        ≤ (2 / (|(h : ℝ)| + 1)) * (N * E ^ (-1 : ℝ)) := by
    intro h hh
    rw [hS, Finset.mem_Icc] at hh
    have hhE : |(h : ℝ)| ≤ E := by
      rw [abs_le]
      have h1 : ((⌊E⌋ : ℤ) : ℝ) ≤ E := Int.floor_le E
      have h2 : (h : ℝ) ≤ ((⌊E⌋ : ℤ) : ℝ) := by exact_mod_cast hh.2
      have h3 : ((-⌊E⌋ : ℤ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh.1
      push_cast at h3
      constructor <;> linarith
    have hb := hno h hhE
    exact mul_le_mul (hc h) hb (norm_nonneg _)
      (div_nonneg (by norm_num) (by positivity))
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.sum_mul] at hsum
  have hNE : 0 ≤ (N : ℝ) * E ^ (-1 : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hEpos.le _)
  have hprod : (∑ h ∈ S, (2 : ℝ) / (|(h : ℝ)| + 1)) * (N * E ^ (-1 : ℝ))
      ≤ E ^ (2 / 3 : ℝ) / 2 * (N * E ^ (-1 : ℝ)) :=
    mul_le_mul_of_nonneg_right hW hNE
  have hpow : E ^ (2 / 3 : ℝ) * E ^ (-1 : ℝ) = E ^ (-(1 / 3 : ℝ)) := by
    rw [← Real.rpow_add hEpos]; norm_num
  have hkey : E ^ (2 / 3 : ℝ) / 2 * (N * E ^ (-1 : ℝ)) = N * E ^ (-(1 / 3 : ℝ)) / 2 := by
    rw [← hpow]; ring
  linarith

/-- LEAF: the truncated Fourier expansion step, displays (40) and (41), p. 370, applied to the
parity signed sum, together with the removal of the terms with large `|h|`.  For
`1 < γ < 3/2` and `0 < δ < 1`, uniformly in every sufficiently small `κ`, eventually: if
`|α| ≤ F γ N ^ δ` and the signed sum exceeds `N ℰ^(-1/3)` in modulus, then some integer `h`
with `|h| ≤ ℰ` has `‖Σ_{N/2 < n ≤ N} e((α + h/2) F(n))‖ > N ℰ^(-1)`.  HARD: it needs the
smoothed square wave of display (40) and the count of `n` with `F(n)` near an integer, which
is Lemma 4 and display (31) of the paper. -/
theorem leaf_signed_fourier_large_translate (γ δ : ℝ) (hγ₁ : 1 < γ) (hγ₂ : γ < 3 / 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ α : ℝ,
        |α| ≤ F γ N ^ δ →
          N * calE γ κ N ^ (-(1 / 3 : ℝ))
              < ‖∑ n ∈ Finset.Ioc (N / 2) N, (-1 : ℂ) ^ (nu γ n) * eC (α * F γ n)‖ →
        ∃ h : ℤ, |(h : ℝ)| ≤ calE γ κ N ∧
          N * calE γ κ N ^ (-1 : ℝ)
            < ‖∑ n ∈ Finset.Ioc (N / 2) N, eC ((α + h / 2) * F γ n)‖ := by
  exact leaf_signed_fourier_large_translate_of_leaves_local γ δ hγ₁ hγ₂ hδ₀ hδ₁

/-- The top of the translate range of Lemma 9, p. 370, lies eventually below a larger power of
`F(N)`: for `0 < δ < δ''` and `κ ≤ δ`, eventually `F γ N ^ δ + ℰ ≤ F γ N ^ δ''`, because
`log ℰ = κ (log N) ^ (3 - 2γ) ≤ δ (log N) ^ γ` and `2 F γ N ^ δ ≤ F γ N ^ δ''` once
`(δ'' - δ) (log N) ^ γ ≥ log 2`.  Proved. -/
private theorem translate_top_below_power (γ δ δ'' κ : ℝ) (hγ₁ : 1 < γ) (hγ₂ : γ < 3 / 2)
    (hδδ : δ < δ'') (hκ : 0 ≤ κ) (hκδ : κ ≤ δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → F γ N ^ δ + calE γ κ N ≤ F γ N ^ δ'' := by
  set T : ℝ := max 1 (Real.log 2 / (δ'' - δ)) with hT
  refine ⟨⌈Real.exp T⌉₊ + 1, ?_⟩
  intro N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNe : Real.exp T ≤ (N : ℝ) := by
    have := Nat.le_ceil (Real.exp T)
    have h' : (⌈Real.exp T⌉₊ : ℝ) ≤ N := by exact_mod_cast (by omega : _ ≤ N)
    linarith
  set L : ℝ := Real.log N with hL
  have hTL : T ≤ L := by
    rw [hL, ← Real.log_exp T]
    exact Real.log_le_log (Real.exp_pos _) hNe
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hTL
  have hL2 : Real.log 2 / (δ'' - δ) ≤ L := le_trans (le_max_right _ _) hTL
  have hdd : 0 < δ'' - δ := by linarith
  have hLP : L ≤ L ^ γ := by
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ γ := Real.rpow_le_rpow_of_exponent_le hL1 hγ₁.le
  have hQP : L ^ (3 - 2 * γ) ≤ L ^ γ :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hP0 : 0 ≤ L ^ γ := le_trans (by linarith) hLP
  have hF : ∀ t : ℝ, F γ N ^ t = Real.exp (L ^ γ * t) := by
    intro t
    unfold LeanLab.ExceptionalSet.BrudernPerelli1998.F
    rw [← Real.exp_mul]
  rw [hF δ, hF δ'']
  have hE : calE γ κ N ≤ Real.exp (L ^ γ * δ) := by
    unfold calE
    apply Real.exp_le_exp.mpr
    rw [← hL]
    have h1 : κ * L ^ (3 - 2 * γ) ≤ κ * L ^ γ := mul_le_mul_of_nonneg_left hQP hκ
    have h2 : κ * L ^ γ ≤ δ * L ^ γ := mul_le_mul_of_nonneg_right hκδ hP0
    linarith
  have hlog2 : Real.log 2 ≤ (δ'' - δ) * L ^ γ := by
    rw [div_le_iff₀ hdd] at hL2
    nlinarith
  have h2 : 2 * Real.exp (L ^ γ * δ) ≤ Real.exp (L ^ γ * δ'') := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  linarith

/-- LEAF: the full sum on the translates beyond the range of Theorem 2.  For `1 < γ < 3/2` and
`0 < δ < 1`, uniformly in every sufficiently small `κ`, eventually: if
`F γ N ^ ((γ - 1) / 2) < |β| ≤ F γ N ^ δ + ℰ` then `‖Σ_{N/2 < n ≤ N} e(β F(n))‖ ≤ N ℰ^(-1)`.
This is the part of the translate range of Lemma 9, p. 370, outside the range `C < γ - 1` of
Theorem 2, p. 354.  For `δ < (γ - 1) / 2` it is eventually empty, since `F γ N ^ δ + ℰ` is then
below `F γ N ^ ((γ - 1) / 2)`; the paper's `δ` is small.  HARD: an exponential sum estimate for
large `β`. -/
theorem leaf_translate_large_beta (γ δ : ℝ) (hγ₁ : 1 < γ) (hγ₂ : γ < 3 / 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ β : ℝ,
        F γ N ^ ((γ - 1) / 2) < |β| → |β| ≤ F γ N ^ δ + calE γ κ N →
        ‖∑ n ∈ Finset.Ioc (N / 2) N, eC (β * F γ n)‖ ≤ N * calE γ κ N ^ (-1 : ℝ) := by
  -- reduce to `leaf_fsm_large_alpha` at the larger exponent `(δ + 1) / 2` and at `3κ`
  set δ'' : ℝ := (δ + 1) / 2 with hδ''
  obtain ⟨κL, hκL, hL⟩ := leaf_fsm_large_alpha γ δ'' hγ₁ hγ₂ (by linarith) (by linarith)
  refine ⟨min (κL / 3) δ, lt_min (by linarith) hδ₀, ?_⟩
  intro κ hκ hκle
  have hκ1 : 3 * κ ≤ κL := by
    have := le_trans hκle (min_le_left _ _); linarith
  have hκ2 : κ ≤ δ := le_trans hκle (min_le_right _ _)
  obtain ⟨N₁, hN₁⟩ := hL (3 * κ) (by linarith) hκ1
  obtain ⟨N₂, hN₂⟩ := translate_top_below_power γ δ δ'' κ hγ₁ hγ₂ (by linarith) hκ.le hκ2
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN β hlow hhigh
  have hb := hN₁ N (le_trans (le_max_left _ _) hN) β hlow
    (le_trans hhigh (hN₂ N (le_trans (le_max_right _ _) hN)))
  have h3 : calE γ (3 * κ) N ^ (-(1 / 3 : ℝ)) = calE γ κ N ^ (-1 : ℝ) := by
    unfold calE
    rw [← Real.exp_mul, ← Real.exp_mul]
    congr 1
    ring
  rw [h3] at hb
  have hE : 0 ≤ (N : ℝ) * calE γ κ N ^ (-1 : ℝ) := by
    apply mul_nonneg (Nat.cast_nonneg _)
    apply Real.rpow_nonneg
    unfold calE
    exact (Real.exp_pos _).le
  linarith

/-- `ℰ` at `3κ` to the power `-1/3` is `ℰ` at `κ` to the power `-1`. -/
private theorem calE_three_mul (γ κ : ℝ) (N : ℕ) :
    calE γ (3 * κ) N ^ (-(1 / 3 : ℝ)) = calE γ κ N ^ (-1 : ℝ) := by
  unfold calE
  rw [← Real.exp_mul, ← Real.exp_mul]
  congr 1
  ring

/-- Theorem 2, p. 354, in the range of the translates `α + h/2` of Lemma 9, p. 370: for
`F γ N ^ (δ - 1) < |β| ≤ F γ N ^ δ + ℰ` the full sum is at most `N ℰ^(-1)`, uniformly in every
sufficiently small `κ`.  Proved from the lab's statement `theorem2` of `State1539` through the
proved transport and comparisons of `SPLIT_feed1122_leaf_full_sum_minor_arc`, and from
`leaf_translate_large_beta` beyond the range of Theorem 2. -/
theorem leaf_full_sum_translate_range (γ δ : ℝ) (hγ₁ : 1 < γ) (hγ₂ : γ < 3 / 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ β : ℝ,
        F γ N ^ (δ - 1) < |β| → |β| ≤ F γ N ^ δ + calE γ κ N →
        ‖∑ n ∈ Finset.Ioc (N / 2) N, eC (β * F γ n)‖ ≤ N * calE γ κ N ^ (-1 : ℝ) := by
  have hγ1 : 0 < γ - 1 := by linarith
  obtain ⟨κT, B, hκT, hT⟩ := theorem2 γ hγ₁ hγ₂ (1 - δ / 2) (3 * (γ - 1) / 4)
    (by linarith) (by linarith) (by linarith) (by linarith)
  set κ₁ : ℝ := min κT 1 with hκ₁
  have hκ₁pos : 0 < κ₁ := lt_min hκT one_pos
  obtain ⟨κ₂, hκ₂pos, hlarge⟩ := leaf_translate_large_beta γ δ hγ₁ hγ₂ hδ₀ hδ₁
  refine ⟨min (κ₁ / 3) κ₂, lt_min (by linarith) hκ₂pos, ?_⟩
  intro κ hκ hκle
  have hκ3 : 3 * κ ≤ κ₁ := by
    have := le_trans hκle (min_le_left _ _); linarith
  obtain ⟨N₁, hN₁⟩ := hlarge κ hκ (le_trans hκle (min_le_right _ _))
  obtain ⟨N₂, hN₂⟩ := leaf_fsm_low_end γ δ (1 - δ / 2) hγ₁ hδ₀ hδ₁ (by linarith)
  obtain ⟨N₃, hN₃⟩ := leaf_fsm_high_end γ ((γ - 1) / 2) (3 * (γ - 1) / 4) hγ₁ (by linarith)
    (by linarith)
  obtain ⟨N₄, hN₄⟩ := leaf_fsm_saving γ κ₁ (max B 0) hγ₁ hγ₂ hκ₁pos (min_le_right _ _)
  refine ⟨N₁ + N₂ + N₃ + N₄ + 2, ?_⟩
  intro N hN β hlow hhigh
  by_cases hcase : |β| ≤ F γ N ^ ((γ - 1) / 2)
  · have hM1 : 1 ≤ N / 2 := by omega
    have hβ1 : F γ (2 * ((N / 2 : ℕ) : ℝ)) ^ (-(1 - δ / 2)) ≤ |β| :=
      le_trans (hN₂ N (by omega)) hlow.le
    have hβ2 : |β| ≤ F γ ((N / 2 : ℕ) : ℝ) ^ (3 * (γ - 1) / 4) :=
      le_trans hcase (hN₃ N (by omega))
    have hTb := hT (N / 2) hM1 β hβ1 hβ2
    have hL : 0 ≤ Real.log ((N / 2 : ℕ) : ℝ) ^ (3 - 2 * γ) := by
      apply Real.rpow_nonneg
      apply Real.log_nonneg
      exact_mod_cast hM1
    have hM0 : (0 : ℝ) ≤ ((N / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hexp : Real.exp (-κT * Real.log ((N / 2 : ℕ) : ℝ) ^ (3 - 2 * γ))
        ≤ Real.exp (-κ₁ * Real.log ((N / 2 : ℕ) : ℝ) ^ (3 - 2 * γ)) := by
      apply Real.exp_le_exp.mpr
      have : κ₁ ≤ κT := min_le_left _ _
      nlinarith
    have hB : B * ((N / 2 : ℕ) : ℝ) * Real.exp (-κT * Real.log ((N / 2 : ℕ) : ℝ) ^ (3 - 2 * γ))
        ≤ max B 0 * ((N / 2 : ℕ) : ℝ) *
            Real.exp (-κ₁ * Real.log ((N / 2 : ℕ) : ℝ) ^ (3 - 2 * γ)) := by
      have h1 : B * ((N / 2 : ℕ) : ℝ) ≤ max B 0 * ((N / 2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hM0
      have h2 : 0 ≤ max B 0 * ((N / 2 : ℕ) : ℝ) := mul_nonneg (le_max_right _ _) hM0
      calc B * ((N / 2 : ℕ) : ℝ) * Real.exp (-κT * Real.log ((N / 2 : ℕ) : ℝ) ^ (3 - 2 * γ))
          ≤ max B 0 * ((N / 2 : ℕ) : ℝ) *
              Real.exp (-κT * Real.log ((N / 2 : ℕ) : ℝ) ^ (3 - 2 * γ)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ ≤ _ := mul_le_mul_of_nonneg_left hexp h2
    have hS := hN₄ N (by omega) (3 * κ) (by linarith) hκ3
    rw [calE_three_mul] at hS
    have hD := leaf_fsm_dyadic_transport γ β N
    have hTb' : ‖expSumF γ β (N / 2)‖ ≤ B * ((N / 2 : ℕ) : ℝ) *
        Real.exp (-κT * Real.log ((N / 2 : ℕ) : ℝ) ^ (3 - 2 * γ)) := by
      simpa using hTb
    have hE : 0 ≤ (N : ℝ) * calE γ κ N ^ (-1 : ℝ) := by
      apply mul_nonneg (Nat.cast_nonneg _)
      apply Real.rpow_nonneg
      unfold calE
      exact (Real.exp_pos _).le
    linarith
  · push_neg at hcase
    exact hN₁ N (by omega) β hcase hhigh

/-- `leaf_signed_sum_localizes` from the two leaves. -/
theorem leaf_signed_sum_localizes_split (γ δ : ℝ) (hγ₁ : 1 < γ) (hγ₂ : γ < 3 / 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ α : ℝ,
        |α| ≤ F γ N ^ δ →
          N * calE γ κ N ^ (-(1 / 3 : ℝ))
              < ‖∑ n ∈ Finset.Ioc (N / 2) N, (-1 : ℂ) ^ (nu γ n) * eC (α * F γ n)‖ →
        ∃ h : ℤ, |α - h / 2| ≤ F γ N ^ (δ - 1) := by
  obtain ⟨κ₁, hκ₁, hF⟩ := leaf_signed_fourier_large_translate γ δ hγ₁ hγ₂ hδ₀ hδ₁
  obtain ⟨κ₂, hκ₂, hT⟩ := leaf_full_sum_translate_range γ δ hγ₁ hγ₂ hδ₀ hδ₁
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, ?_⟩
  intro κ hκ hκle
  obtain ⟨N₁, hN₁⟩ := hF κ hκ (le_trans hκle (min_le_left _ _))
  obtain ⟨N₂, hN₂⟩ := hT κ hκ (le_trans hκle (min_le_right _ _))
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN α hα hlarge
  obtain ⟨h, hh, hbig⟩ := hN₁ N (le_trans (le_max_left _ _) hN) α hα hlarge
  refine ⟨-h, ?_⟩
  have hrw : α - ((-h : ℤ) : ℝ) / 2 = α + (h : ℝ) / 2 := by push_cast; ring
  rw [hrw]
  by_contra hfar
  push_neg at hfar
  have hE : 0 < calE γ κ N := by
    unfold calE
    exact Real.exp_pos _
  have hβ : |α + (h : ℝ) / 2| ≤ F γ N ^ δ + calE γ κ N := by
    have h1 : |α + (h : ℝ) / 2| ≤ |α| + |(h : ℝ) / 2| := abs_add_le _ _
    have h2 : |(h : ℝ) / 2| = |(h : ℝ)| / 2 := by
      rw [abs_div, abs_two]
    linarith
  have hsmall := hN₂ N (le_trans (le_max_right _ _) hN) (α + (h : ℝ) / 2) hfar hβ
  linarith

end LeanLab.ExceptionalSet.U1539

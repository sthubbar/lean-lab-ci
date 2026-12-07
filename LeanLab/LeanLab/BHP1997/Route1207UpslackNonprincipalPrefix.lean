/-
Burst burst-20261207, session S2, unit S2-01 KEEP GOING, BHP1997, route step
`Prep1121UpslackRoute.upslack_nonprincipal_prefix`, a leaf under
`UpperShortC165Leaves.upper_normalized_raw_conditions_slack`.
P0069 Baker Harman Pintz 1997, page 3 display 1.8 for a non-principal character, page 53 for b1.

The leaf `upslack_nonprincipal_prefix` asks, for the coefficient `(v / D) b1`, that the twisted
prefix sums over J are `O(Y L^-A)` for every character modulo `q <= L^A` other than the principal
one. Its docstring says: by partial summation against the bounded slowly varying factor `v / D`
it reduces to the twisted prefix sums of b1, and those come from the prime number theorem
applied to g, h, j and the kept part of k.

This file does both steps.
* PROVED, `route1207_np_prefix_of_raw`: the partial summation. The complex twisted prefix sums of
  `(v / D) b1` are at most `2 M` times a bound for those of the raw weight, with
  `M = |v| / c + 2 |v| |K| / c^2`. It reuses `upslack_abel_lipschitz` for the real and imaginary
  parts and `upslack_inv_lipschitz`, `upslack_lam_bound` of Prep1121UpslackPrincipal.
* PROVED, `route1207_raw_np_prefix_of_pieces`: the raw weight is `g - h + j - kept`, so its
  twisted prefix sums follow from those of the four pieces by the triangle inequality.
* LEAF, four of them, one per piece: the twisted prefix sums of g, h, j and the kept part of k,
  each `O(Y L^-A)` for a non-principal character modulo `q <= L^A`. Cited: the prime number
  theorem in arithmetic progressions with the Siegel Walfisz bound, as page 53 says "from the
  prime number theorem", with the Buchstab type decomposition of the pieces.
* PROVED, `route1207_nonprincipal_prefix_wired`, with the statement of
  `upslack_nonprincipal_prefix` by `type_of%`, from the four leaves.

New file, no new definition, no existing statement changed.
AI wrote the Lean code. Binary Goldbach is open; nothing here changes that.
-/
import LeanLab.BHP1997.Prep1121UpslackRoute
import LeanLab.BHP1997.Prep1121UpslackPrincipal

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF: P0069 page 53 and page 3 display 1.8. HARD. For a non-principal character modulo
`q <= L^A`, the twisted prefix sums over J of g_m = psi(m, Y^c1) are `O(Y L^-A)` for every `A`.
Siegel Walfisz with the Buchstab identity for the sifted indicator. -/
theorem route1207_np_prefix_g
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: P0069 page 53 and page 3 display 1.8. HARD. The same for h_m, the sum over primes
`Y^c1 <= p1 < Y^c4` dividing m of psi(m / p1, Y^c1). Siegel Walfisz for the primes p1 and the
twisted sifted sums over the cofactor. -/
theorem route1207_np_prefix_h
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperH ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: P0069 page 53 and page 3 display 1.8. HARD. The same for j_m, the sum over two primes
`Y^c1 <= p2 < p1 < Y^c4` of psi(m / (p1 p2), Y^c1). -/
theorem route1207_np_prefix_j
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperJ ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: P0069 page 53 and page 3 display 1.8. HARD. The same for the kept part of k_m, the sum
over three primes in the Lemma 33 region of psi(m / (p1 p2 p3), p3). -/
theorem route1207_np_prefix_kept
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperKept ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- P0069 page 53: b1 = g - h + j - kept, so the twisted prefix sums of the raw weight follow
from those of the four pieces. PROVED from the four leaves. -/
theorem route1207_raw_np_prefix_of_pieces
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨Cg, hg⟩ := route1207_np_prefix_g hε hε8 hA
  obtain ⟨Ch, hh⟩ := route1207_np_prefix_h hε hε8 hA
  obtain ⟨Cj, hj⟩ := route1207_np_prefix_j hε hε8 hA
  obtain ⟨Ck, hk⟩ := route1207_np_prefix_kept hε hε8 hA
  refine ⟨max (max (max Cg Ch) (max Cj Ck)) (max (Cg + Ch + Cj + Ck) 4), ?_⟩
  intro x hx q hq hqx χ hχ t ht
  have hx4 : 4 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hxg : Cg ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) hx
  have hxh : Ch ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_left _ _)) hx
  have hxj : Cj ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_left _ _)) hx
  have hxk : Ck ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_left _ _)) hx
  have hxs : Cg + Ch + Cj + Ck ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hY0 : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
  have hR : 0 ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
    mul_nonneg hY0 (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  have e : ∀ m : ℕ, ((upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q) =
      (((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q) -
        ((upperH ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)) +
      ((upperJ ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q) -
        ((upperKept ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q) := by
    intro m; unfold upperRawWeight; push_cast; ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 := hg x hxg q hq hqx χ hχ t ht
  have h2 := hh x hxh q hq hqx χ hχ t ht
  have h3 := hj x hxj q hq hqx χ hχ t ht
  have h4' := hk x hxk q hq hqx χ hχ t ht
  have hle : ∀ a b c d : ℂ, ‖a - b + c - d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
    intro a b c d
    calc ‖a - b + c - d‖ ≤ ‖a - b + c‖ + ‖d‖ := norm_sub_le _ _
      _ ≤ ‖a - b‖ + ‖c‖ + ‖d‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by gcongr; exact norm_sub_le _ _
  refine le_trans (hle _ _ _ _) ?_
  have hsum : Cg * x ^ (11 / 20 + ε) * Real.log x ^ (-A) +
      Ch * x ^ (11 / 20 + ε) * Real.log x ^ (-A) +
      Cj * x ^ (11 / 20 + ε) * Real.log x ^ (-A) +
      Ck * x ^ (11 / 20 + ε) * Real.log x ^ (-A) ≤
      (max (max (max Cg Ch) (max Cj Ck)) (max (Cg + Ch + Cj + Ck) 4)) *
        x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    have hm : Cg + Ch + Cj + Ck ≤ max (max (max Cg Ch) (max Cj Ck)) (max (Cg + Ch + Cj + Ck) 4) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have := mul_le_mul_of_nonneg_right hm hR
    nlinarith [this]
  linarith

/-- P0069 page 53: partial summation. If the twisted prefix sums of the raw weight over J are at
most `C Y L^-A`, then those of `(v / D) b1` are at most `2 M C Y L^-A` with
`M = |v| / c + 2 |v| |K| / c^2`, for `D >= c > 0` Lipschitz on J. PROVED, real and imaginary
parts through `upslack_abel_lipschitz`. -/
theorem route1207_np_prefix_of_raw
    {ε : ℝ} (hε : 0 < ε) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    {A : ℝ} (hA : 0 < A)
    (hraw : ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q))‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨Cp, hp⟩ := hraw
  set M := |v| / c + 2 * |v| * |K| / c ^ 2 with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨max (max Cp 4) (2 * M * Cp), ?_⟩
  intro x hx q hq hqx χ hχ t ht
  have hx4 : 4 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxp : Cp ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxM : 2 * M * Cp ≤ x := le_trans (le_max_right _ _) hx
  have hY2 := upper_Y_ge_two hε hx4
  set Y := x ^ (11 / 20 + ε) with hYdef
  have hY0 : 0 < Y := by linarith
  have hB : ∀ t' : ℝ, t' ≤ 2 * Y → ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t'),
      ((upperRawWeight ε Y m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤ Cp * Y * Real.log x ^ (-A) :=
    fun t' ht' => hp x hxp q hq hqx χ hχ t' ht'
  have hB0 : 0 ≤ Cp * Y * Real.log x ^ (-A) := le_trans (norm_nonneg _) (hB (2 * Y) le_rfl)
  have hG0 : 0 ≤ |v| * |K| / (c ^ 2 * Y) := by positivity
  have hterm : ∀ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
      ((upperNormCoeff ε (fun x m => v / D x m) x m : ℝ) : ℂ) * χ (m : ZMod q) =
        ((v / D x m : ℝ) : ℂ) * (((upperRawWeight ε Y m : ℝ) : ℂ) * χ (m : ZMod q)) := by
    intro m hm
    have hmJ := (Finset.mem_filter.mp hm).1
    have hY2' : 2 ≤ x ^ (11 / 20 + ε) := hY2
    unfold upperNormCoeff
    rw [if_pos ⟨hY2', hmJ⟩]
    push_cast; ring
  rw [Finset.sum_congr rfl hterm]
  set a : ℕ → ℂ := fun m => ((upperRawWeight ε Y m : ℝ) : ℂ) * χ (m : ZMod q) with ha
  set f : ℕ → ℝ := fun m => v / D x m with hf
  have hlen : ((⌊2 * Y⌋₊ : ℕ) : ℝ) - (⌊Y⌋₊ : ℕ) ≤ 2 * Y := by
    have h1 : ((⌊2 * Y⌋₊ : ℕ) : ℝ) ≤ 2 * Y := Nat.floor_le (by linarith)
    have h2 : Y - 1 < ((⌊Y⌋₊ : ℕ) : ℝ) := Nat.sub_one_lt_floor Y
    linarith
  have hGlen : |v| * |K| / (c ^ 2 * Y) * (((⌊2 * Y⌋₊ : ℕ) : ℝ) - (⌊Y⌋₊ : ℕ)) ≤
      2 * |v| * |K| / c ^ 2 := by
    calc |v| * |K| / (c ^ 2 * Y) * (((⌊2 * Y⌋₊ : ℕ) : ℝ) - (⌊Y⌋₊ : ℕ))
        ≤ |v| * |K| / (c ^ 2 * Y) * (2 * Y) := mul_le_mul_of_nonneg_left hlen hG0
      _ = 2 * |v| * |K| / c ^ 2 := by field_simp
  have hFG : |v| / c + |v| * |K| / (c ^ 2 * Y) * (((⌊2 * Y⌋₊ : ℕ) : ℝ) - (⌊Y⌋₊ : ℕ)) ≤ M := by
    rw [hM]; linarith
  have habel : ∀ (b : ℕ → ℝ), (∀ t' : ℝ, t' ≤ 2 * Y →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t'), b m| ≤
        Cp * Y * Real.log x ^ (-A)) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t), f m * b m| ≤
        M * (Cp * Y * Real.log x ^ (-A)) := by
    intro b hb
    have := upslack_abel_lipschitz (s := rightInterval ε x)
      (u := ⌊Y⌋₊) (w := ⌊2 * Y⌋₊) (Nat.floor_mono (by linarith))
      (by unfold rightInterval; exact Finset.Subset.refl _)
      b f (F := |v| / c) (G := |v| * |K| / (c ^ 2 * Y)) (B := Cp * Y * Real.log x ^ (-A))
      (T := 2 * Y) (by positivity) hG0
      (fun m _ => upslack_lam_bound hc hDc x m)
      (fun m hm m' hm' => upslack_inv_lipschitz hc hDc hY0 (hDLip x) hm hm') hb t ht
    exact le_trans this (mul_le_mul_of_nonneg_right hFG hB0)
  have hre : (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t), ((f m : ℝ) : ℂ) * a m).re =
      ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t), f m * (a m).re := by
    simp [Complex.re_sum, Complex.re_ofReal_mul]
  have him : (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t), ((f m : ℝ) : ℂ) * a m).im =
      ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t), f m * (a m).im := by
    simp [Complex.im_sum, Complex.im_ofReal_mul]
  have hbre := habel (fun m => (a m).re) (fun t' ht' => by
    have := hB t' ht'
    refine le_trans ?_ this
    have h2 : (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t'), a m).re =
        ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t'), (a m).re := by
      simp [Complex.re_sum]
    rw [← h2]; exact Complex.abs_re_le_norm _)
  have hbim := habel (fun m => (a m).im) (fun t' ht' => by
    have := hB t' ht'
    refine le_trans ?_ this
    have h2 : (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t'), a m).im =
        ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t'), (a m).im := by
      simp [Complex.im_sum]
    rw [← h2]; exact Complex.abs_im_le_norm _)
  have hR0 : 0 ≤ Y * Real.log x ^ (-A) :=
    mul_nonneg hY0.le (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  calc _ ≤ |(∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((f m : ℝ) : ℂ) * a m).re| +
        |(∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((f m : ℝ) : ℂ) * a m).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ M * (Cp * Y * Real.log x ^ (-A)) + M * (Cp * Y * Real.log x ^ (-A)) := by
        rw [hre, him]; exact add_le_add hbre hbim
    _ = (2 * M * Cp) * (Y * Real.log x ^ (-A)) := by ring
    _ ≤ max (max Cp 4) (2 * M * Cp) * (Y * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hR0
    _ = _ := by ring

/-- The statement of `upslack_nonprincipal_prefix`, fed by the partial summation and the four
piece leaves. CONDITIONAL on `route1207_np_prefix_g`, `_h`, `_j` and `_kept`. -/
theorem route1207_nonprincipal_prefix_wired : type_of% @upslack_nonprincipal_prefix := by
  intro ε hε hε8 v D c K hc hDc hDLip A hA
  exact route1207_np_prefix_of_raw hε v hc hDc hDLip hA (route1207_raw_np_prefix_of_pieces hε hε8 hA)

end LeanLab.BHP1997.DecompC165d

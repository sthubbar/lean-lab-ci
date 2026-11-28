import LeanLab.ExceptionalSet.SPLIT_feed1122_leaf_signed_fourier_large_translate

/-!
Split of `U1539.leaf_square_wave_trig_approx`, burst-20261124 unit S6-10b,
P0082 Bruedern and Perelli 1998, section 7, page 370, display (40).

The leaf is split into its two analytic ingredients:

* `leaf_smoothed_square_wave_series`, MEDIUM: the square wave `(-1) ^ ⌊x⌋` smoothed at scale
  `Δ` has an absolutely convergent Fourier series in the frequencies `h / 2` with
  `c_h ≪ min(|h| ^ (-1), Δ ^ (-1) h ^ (-2))`, and equals `(-1) ^ ⌊x⌋` at distance at least `Δ`
  from the integers.
* `leaf_square_wave_weight_sums`, EASY: the weight `min(|h| ^ (-1), Δ ^ (-1) h ^ (-2))` sums to
  `≪ 1 + log (1 / Δ)` over `|h| ≤ H` and to `≪ Δ ^ (-1) H ^ (-1)` over any finite set of `|h| > H`.

`leaf_square_wave_trig_approx_of_split` proves the parent statement verbatim from them.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.U1539

/-- The coefficient weight of display (40) for the square wave: `1` at `h = 0`, else
`min(|h| ^ (-1), Δ ^ (-1) h ^ (-2))`. -/
noncomputable def sqW (Δ : ℝ) (h : ℤ) : ℝ :=
  if h = 0 then 1 else min (1 / |(h : ℝ)|) (1 / (Δ * (h : ℝ) ^ 2))

/-- LEAF: P0082 page 370 display (40), the Fourier series of the smoothed square wave. Class
MEDIUM. For `0 < Δ ≤ 1 / 4` the square wave `(-1) ^ ⌊x⌋` convolved with a kernel of width `Δ`,
for example the trapezoid with ramps of width `2 Δ` around the integers, has coefficients `c_h`
in the frequencies `h / 2` with `|c_h| ≤ C min(|h| ^ (-1), Δ ^ (-1) h ^ (-2))`, its Fourier
series converges to it at every `x`, and it equals `(-1) ^ ⌊x⌋` when `Δ ≤ {x} ≤ 1 - Δ`. -/
theorem leaf_smoothed_square_wave_series :
    ∃ C : ℝ, 0 < C ∧ ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 / 4 →
      ∃ c : ℤ → ℂ, (∀ h : ℤ, ‖c h‖ ≤ C * sqW Δ h) ∧
        ∀ x : ℝ, ∃ T : ℂ,
          (Δ ≤ Int.fract x → Int.fract x ≤ 1 - Δ → T = (-1 : ℂ) ^ ⌊x⌋) ∧
          HasSum (fun h : ℤ => c h * eC ((h : ℝ) / 2 * x)) T := by
  sorry

/-- `sqW` is even. -/
private theorem sqW_neg (Δ : ℝ) (h : ℤ) : sqW Δ (-h) = sqW Δ h := by
  unfold sqW
  rcases eq_or_ne h 0 with h0 | h0
  · rw [h0, neg_zero]
  · rw [if_neg (neg_ne_zero.mpr h0), if_neg h0]
    have hc : ((-h : ℤ) : ℝ) = -(h : ℝ) := by push_cast; ring
    rw [hc, abs_neg, neg_sq]

/-- `sqW` is nonnegative for `Δ > 0`. -/
private theorem sqW_nonneg {Δ : ℝ} (hΔ : 0 < Δ) (h : ℤ) : 0 ≤ sqW Δ h := by
  unfold sqW
  split_ifs with h0
  · norm_num
  · exact le_min (div_nonneg zero_le_one (abs_nonneg _))
      (div_nonneg zero_le_one (mul_nonneg hΔ.le (sq_nonneg _)))

/-- The first half of the coefficient weight: `sqW Δ h ≤ 1 / |h|`. -/
private theorem sqW_le_inv_abs {Δ : ℝ} {h : ℤ} (h0 : h ≠ 0) :
    sqW Δ h ≤ 1 / |(h : ℝ)| := by
  unfold sqW
  rw [if_neg h0]
  exact min_le_left _ _

/-- The second half of the coefficient weight: `sqW Δ h ≤ 1 / (Δ h ^ 2)`. -/
private theorem sqW_le_inv_sq {Δ : ℝ} {h : ℤ} (h0 : h ≠ 0) :
    sqW Δ h ≤ 1 / (Δ * (h : ℝ) ^ 2) := by
  unfold sqW
  rw [if_neg h0]
  exact min_le_right _ _

/-- Reindex a nonnegative integer interval of `ℤ` by the natural numbers. -/
private theorem sum_Icc_intCast_eq (f : ℤ → ℝ) (a b : ℕ) (_hab : a ≤ b) :
    ∑ k ∈ Finset.Icc (a : ℤ) (b : ℤ), f k = ∑ n ∈ Finset.Icc a b, f (n : ℤ) := by
  refine Finset.sum_bij (fun k _ => k.toNat) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    constructor
    · rw [Int.le_toNat (le_trans (by exact_mod_cast Nat.zero_le a : (0 : ℤ) ≤ (a : ℤ)) hk.1)]
      exact_mod_cast hk.1
    · rw [Int.toNat_le]; exact_mod_cast hk.2
  · intro k1 hk1 k2 hk2 heq
    simp only [Finset.mem_Icc] at hk1 hk2
    have h1 : (0 : ℤ) ≤ k1 := le_trans (by exact_mod_cast Nat.zero_le a) hk1.1
    have h2 : (0 : ℤ) ≤ k2 := le_trans (by exact_mod_cast Nat.zero_le a) hk2.1
    calc k1 = ((k1.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg h1).symm
      _ = ((k2.toNat : ℕ) : ℤ) := by rw [heq]
      _ = k2 := Int.toNat_of_nonneg h2
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    exact ⟨(n : ℤ), by simp only [Finset.mem_Icc]; exact_mod_cast hn, Int.toNat_natCast n⟩
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    have h1 : (0 : ℤ) ≤ k := le_trans (by exact_mod_cast Nat.zero_le a) hk.1
    show f k = f ((k.toNat : ℕ) : ℤ)
    rw [Int.toNat_of_nonneg h1]

/-- Reindex a nonpositive integer interval of `ℤ` by the natural numbers. -/
private theorem sum_Icc_intNeg_eq (f : ℤ → ℝ) (a b : ℕ) (_hab : a ≤ b) :
    ∑ k ∈ Finset.Icc (-(b : ℤ)) (-(a : ℤ)), f k = ∑ n ∈ Finset.Icc a b, f (-(n : ℤ)) := by
  refine Finset.sum_bij (fun k _ => (-k).toNat) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    have h0 : (0 : ℤ) ≤ -k := by omega
    constructor
    · rw [Int.le_toNat h0]; exact_mod_cast (show ((a : ℤ)) ≤ -k by omega)
    · rw [Int.toNat_le]; exact_mod_cast (show -k ≤ ((b : ℤ)) by omega)
  · intro k1 hk1 k2 hk2 heq
    simp only [Finset.mem_Icc] at hk1 hk2
    have h1 : (0 : ℤ) ≤ -k1 := by omega
    have h2 : (0 : ℤ) ≤ -k2 := by omega
    have e1 := Int.toNat_of_nonneg h1
    have e2 := Int.toNat_of_nonneg h2
    calc k1 = -(-k1) := by ring
      _ = -(((-k1).toNat : ℕ) : ℤ) := by rw [e1]
      _ = -(((-k2).toNat : ℕ) : ℤ) := by rw [heq]
      _ = -(-k2) := by rw [e2]
      _ = k2 := by ring
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    refine ⟨-(n : ℤ), ?_, ?_⟩
    · simp only [Finset.mem_Icc]; omega
    · show ((-(-(n : ℤ))).toNat) = n
      rw [neg_neg, Int.toNat_natCast]
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    have h0 : (0 : ℤ) ≤ -k := by omega
    show f k = f (-(((-k).toNat : ℕ) : ℤ))
    rw [Int.toNat_of_nonneg h0, neg_neg]

/-- `∑_{n < K} f (n + 1) = ∑_{1 ≤ j ≤ K} f j`. -/
private theorem sum_range_succ_eq (f : ℕ → ℝ) (K : ℕ) :
    (∑ n ∈ Finset.range K, f (n + 1)) = ∑ j ∈ Finset.Icc 1 K, f j := by
  rw [Finset.range_eq_Ico, ← Finset.Ico_add_one_right_eq_Icc (a := 1) (b := K),
    Finset.sum_Ico_add' f 0 K 1]

/-- `∑_{n < K} 1 / (n + 1) = H_K`, the `K`-th harmonic number. -/
private theorem sum_range_inv_succ (K : ℕ) :
    (∑ n ∈ Finset.range K, ((n : ℝ) + 1)⁻¹) = ∑ j ∈ Finset.Icc 1 K, (j : ℝ)⁻¹ := by
  rw [← sum_range_succ_eq (fun j : ℕ => (j : ℝ)⁻¹) K]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  push_cast
  ring

/-- The finite harmonic sum is at most `1 + log (1 / Δ)`. -/
private theorem sum_Icc_one_inv_le (hΔ : 0 < Δ) (hΔ4 : Δ ≤ 1 / 4) :
    (∑ j ∈ Finset.Icc 1 ⌊1 / Δ⌋₊, (j : ℝ)⁻¹) ≤ 1 + Real.log (1 / Δ) := by
  have hy1 : (1 : ℝ) ≤ 1 / Δ := by
    rw [one_le_div hΔ]; linarith
  have h := harmonic_floor_le_one_add_log (1 / Δ) hy1
  have heq : (harmonic ⌊1 / Δ⌋₊ : ℝ) = ∑ j ∈ Finset.Icc 1 ⌊1 / Δ⌋₊, (j : ℝ)⁻¹ := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  rw [← heq]
  exact h

/-- The coefficient weight summed over the first `H` positive frequencies: at most
`1 + log (1 / Δ)` from the harmonic part and at most `2` from the tail beyond `|h| = 1 / Δ`. -/
private theorem sqW_range_sum_le (Δ : ℝ) (hΔ : 0 < Δ) (hΔ4 : Δ ≤ 1 / 4) (H : ℕ) :
    (∑ n ∈ Finset.range H, sqW Δ ((n : ℤ) + 1)) ≤ 3 * (1 + Real.log (1 / Δ)) := by
  have hy0 : (0 : ℝ) < 1 / Δ := by positivity
  have hy4 : (4 : ℝ) ≤ 1 / Δ := by
    rw [le_div_iff₀ hΔ]; linarith
  have hlog1 : (1 : ℝ) ≤ Real.log (1 / Δ) := by
    have hexp : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log 4 := Real.log_le_log (Real.exp_pos 1) hexp.le
      _ ≤ Real.log (1 / Δ) := Real.log_le_log (by norm_num) hy4
  set m : ℕ := ⌊1 / Δ⌋₊ with hm
  have hm1 : 1 ≤ m := by
    have h1 : (1 : ℝ) ≤ 1 / Δ := by rw [one_le_div hΔ]; linarith
    rw [hm]
    exact Nat.le_floor (by exact_mod_cast h1)
  have hmy : (m : ℝ) ≤ 1 / Δ := by rw [hm]; exact Nat.floor_le hy0.le
  have hmy' : 1 / Δ < (m : ℝ) + 1 := by rw [hm]; exact Nat.lt_floor_add_one _
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hne : ∀ n : ℕ, ((n : ℤ) + 1) ≠ 0 := by
    intro n h
    have hc : ((((n : ℤ) + 1 : ℤ)) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [h] at hc
    push_cast at hc
    linarith
  have hcast : ∀ n : ℕ, ((((n : ℤ) + 1 : ℤ)) : ℝ) = (n : ℝ) + 1 := by
    intro n; push_cast; ring
  have hsmall : ∀ n : ℕ, (n : ℝ) + 1 ≤ 1 / Δ →
      sqW Δ ((n : ℤ) + 1) ≤ ((n : ℝ) + 1)⁻¹ := by
    intro n _
    refine le_trans (sqW_le_inv_abs (hne n)) ?_
    rw [hcast, abs_of_nonneg (by positivity)]
    exact le_of_eq (one_div _)
  have hbig : ∀ n : ℕ, 1 / Δ ≤ (n : ℝ) + 1 →
      sqW Δ ((n : ℤ) + 1) ≤ (Δ * ((n : ℝ) + 1) ^ 2)⁻¹ := by
    intro n _
    refine le_trans (sqW_le_inv_sq (hne n)) ?_
    rw [hcast]
    exact le_of_eq (one_div _)
  rcases le_total H m with hHm | hmH
  · calc (∑ n ∈ Finset.range H, sqW Δ ((n : ℤ) + 1))
        ≤ ∑ n ∈ Finset.range H, ((n : ℝ) + 1)⁻¹ := by
          refine Finset.sum_le_sum (fun n hn => hsmall n ?_)
          rw [Finset.mem_range] at hn
          have h1 : (n : ℝ) + 1 ≤ (m : ℝ) := by
            have : n + 1 ≤ m := by omega
            exact_mod_cast this
          linarith
      _ = ∑ j ∈ Finset.Icc 1 H, (j : ℝ)⁻¹ := sum_range_inv_succ H
      _ ≤ ∑ j ∈ Finset.Icc 1 m, (j : ℝ)⁻¹ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => by positivity)
          exact Finset.Icc_subset_Icc_right hHm
      _ ≤ 1 + Real.log (1 / Δ) := by
          rw [hm]; exact sum_Icc_one_inv_le hΔ hΔ4
      _ ≤ 3 * (1 + Real.log (1 / Δ)) := by linarith
  · have hsplit : Finset.range H = Finset.range m ∪ Finset.Ico m H := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
        Finset.Ico_union_Ico_eq_Ico (Nat.zero_le m) hmH]
    have hdisj : Disjoint (Finset.range m) (Finset.Ico m H) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      rw [Finset.mem_range] at hx
      rw [Finset.mem_Ico] at hx'
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hpart1 : (∑ n ∈ Finset.range m, sqW Δ ((n : ℤ) + 1)) ≤ 1 + Real.log (1 / Δ) := by
      calc (∑ n ∈ Finset.range m, sqW Δ ((n : ℤ) + 1))
          ≤ ∑ n ∈ Finset.range m, ((n : ℝ) + 1)⁻¹ := by
            refine Finset.sum_le_sum (fun n hn => hsmall n ?_)
            rw [Finset.mem_range] at hn
            have h1 : (n : ℝ) + 1 ≤ (m : ℝ) := by
              have : n + 1 ≤ m := by omega
              exact_mod_cast this
            linarith
        _ = ∑ j ∈ Finset.Icc 1 m, (j : ℝ)⁻¹ := sum_range_inv_succ m
        _ ≤ 1 + Real.log (1 / Δ) := by rw [hm]; exact sum_Icc_one_inv_le hΔ hΔ4
    have hpart2 : (∑ n ∈ Finset.Ico m H, sqW Δ ((n : ℤ) + 1)) ≤ 2 := by
      have h1 : (∑ n ∈ Finset.Ico m H, sqW Δ ((n : ℤ) + 1))
          ≤ ∑ n ∈ Finset.Ico m H, (Δ * ((n : ℝ) + 1) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum (fun n hn => hbig n ?_)
        rw [Finset.mem_Ico] at hn
        have h2 : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
        linarith
      have h2 : (∑ n ∈ Finset.Ico m H, (Δ * ((n : ℝ) + 1) ^ 2)⁻¹)
          = (1 / Δ) * ∑ n ∈ Finset.Ico m H, ((((n : ℤ) + 1 : ℤ)) : ℝ)⁻¹ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        rw [hcast, mul_inv, ← inv_pow, one_div]
      have h3 : (∑ n ∈ Finset.Ico m H, ((((n : ℤ) + 1 : ℤ)) : ℝ)⁻¹ ^ 2)
          = ∑ j ∈ Finset.Icc (m + 1) H, ((j : ℝ) ^ 2)⁻¹ := by
        have hstep : ∀ n : ℕ, ((((n : ℤ) + 1 : ℤ)) : ℝ)⁻¹ ^ 2
            = (((((n + 1 : ℕ)) : ℤ) : ℝ))⁻¹ ^ 2 := by
          intro n; push_cast; ring_nf
        simp only [hstep]
        rw [Finset.sum_Ico_add' (fun x : ℕ => ((((x : ℤ)) : ℝ))⁻¹ ^ 2) m H 1,
          Finset.Ico_add_one_right_eq_Icc]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [inv_pow]
        push_cast
        rfl
      have h4 : (∑ j ∈ Finset.Icc (m + 1) H, ((j : ℝ) ^ 2)⁻¹) ≤ (m : ℝ)⁻¹ := by
        rw [Finset.Icc_add_one_left_eq_Ioc]
        refine le_trans (sum_Ioc_inv_sq_le_sub (k := m) (n := H) (by omega) hmH) ?_
        exact sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg H))
      have h5 : (1 / Δ) * (m : ℝ)⁻¹ ≤ 2 := by
        have h6 : (1 / 2) * (1 / Δ) ≤ (m : ℝ) := by linarith
        calc (1 / Δ) * (m : ℝ)⁻¹ ≤ (1 / Δ) * ((1 / 2) * (1 / Δ))⁻¹ := by gcongr
          _ = 2 := by
              rw [mul_inv]
              field_simp
      rw [h2, h3] at h1
      have h7 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 1 / Δ by positivity)
      have h8 : (∑ n ∈ Finset.Ico m H, sqW Δ ((n : ℤ) + 1)) ≤ 2 := by linarith
      linarith
    linarith

/-- The coefficient weight summed over `[-H, H]`: at most `8 (1 + log (1 / Δ))`. -/
private theorem sqW_Icc_sum_le (Δ : ℝ) (hΔ : 0 < Δ) (hΔ4 : Δ ≤ 1 / 4) (H : ℕ) (hH : 1 ≤ H) :
    (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), sqW Δ h) ≤ 8 * (1 + Real.log (1 / Δ)) := by
  have hpos : (∑ h ∈ Finset.Icc (1 : ℤ) (H : ℤ), sqW Δ h)
      = ∑ n ∈ Finset.Icc 1 H, sqW Δ (n : ℤ) :=
    sum_Icc_intCast_eq (fun h => sqW Δ h) 1 H hH
  have hneg : (∑ h ∈ Finset.Icc (-(H : ℤ)) (-((1 : ℕ) : ℤ)), sqW Δ h)
      = ∑ n ∈ Finset.Icc 1 H, sqW Δ (n : ℤ) := by
    rw [sum_Icc_intNeg_eq (fun h => sqW Δ h) 1 H hH]
    exact Finset.sum_congr rfl (fun n _ => sqW_neg Δ (n : ℤ))
  have hrange : (∑ n ∈ Finset.Icc 1 H, sqW Δ (n : ℤ))
      = ∑ n ∈ Finset.range H, sqW Δ ((n : ℤ) + 1) := by
    rw [← sum_range_succ_eq (fun j : ℕ => sqW Δ (j : ℤ)) H]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    congr 1
  have hsplit : Finset.Icc (-(H : ℤ)) (H : ℤ)
      = insert 0 (Finset.Icc (-(H : ℤ)) (-((1 : ℕ) : ℤ)) ∪ Finset.Icc (1 : ℤ) (H : ℤ)) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc (-(H : ℤ)) (-((1 : ℕ) : ℤ)))
      (Finset.Icc (1 : ℤ) (H : ℤ)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_Icc] at hx hx'
    omega
  have h0 : (0 : ℤ) ∉ Finset.Icc (-(H : ℤ)) (-((1 : ℕ) : ℤ)) ∪ Finset.Icc (1 : ℤ) (H : ℤ) := by
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hsq0 : sqW Δ 0 = 1 := by simp [sqW]
  have hlog0 : (0 : ℝ) ≤ Real.log (1 / Δ) := by
    refine Real.log_nonneg ?_
    rw [one_le_div hΔ]; linarith
  have hr := sqW_range_sum_le Δ hΔ hΔ4 H
  rw [hsplit, Finset.sum_insert h0, Finset.sum_union hdisj, hneg, hpos, hrange, hsq0]
  linarith

/-- The tail of the coefficient weight beyond `[-H, H]`: at most `2 / (Δ H)`. -/
private theorem sqW_tail_sum_le (Δ : ℝ) (hΔ : 0 < Δ) (H : ℕ) (hH : 1 ≤ H) (S : Finset ℤ)
    (hS : Disjoint S (Finset.Icc (-(H : ℤ)) (H : ℤ))) :
    (∑ h ∈ S, sqW Δ h) ≤ 8 / (Δ * H) := by
  have hH0 : (0 : ℕ) < H := hH
  have hHr : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH0
  have hcent : (0 : ℤ) ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) := by
    simp only [Finset.mem_Icc]; omega
  have h0S : ∀ h ∈ S, h ≠ 0 := by
    intro h hh h0
    rw [h0] at hh
    exact Finset.disjoint_left.mp hS hh hcent
  set M : ℕ := max (S.sup (fun h : ℤ => h.natAbs)) (H + 1) with hM
  have hHM : H + 1 ≤ M := le_max_right _ _
  have hle : ∀ h ∈ S, h.natAbs ≤ M := fun h hh =>
    le_trans (Finset.le_sup hh) (le_max_left _ _)
  have hmem : ∀ h ∈ S,
      h ∈ Finset.Icc ((H + 1 : ℕ) : ℤ) (M : ℤ) ∪ Finset.Icc (-(M : ℤ)) (-((H + 1 : ℕ) : ℤ)) := by
    intro h hh
    have hnot : h ∉ Finset.Icc (-(H : ℤ)) (H : ℤ) := fun hc =>
      Finset.disjoint_left.mp hS hh hc
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
    have habs : (h.natAbs : ℤ) = |h| := Int.natCast_natAbs h
    have hup : |h| ≤ (M : ℤ) := by rw [← habs]; exact_mod_cast hle h hh
    have hb := abs_le.mp hup
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
    rcases hnot with h1 | h1
    · right
      constructor
      · omega
      · omega
    · left
      constructor
      · omega
      · omega
  have hsumdiff : (∑ h ∈ S, (Δ * (h : ℝ) ^ 2)⁻¹)
      = (1 / Δ) * ∑ h ∈ S, (((h : ℝ) ^ 2))⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [mul_inv]
    ring
  have hnonneg : ∀ h ∈ (Finset.Icc ((H + 1 : ℕ) : ℤ) (M : ℤ) ∪
      Finset.Icc (-(M : ℤ)) (-((H + 1 : ℕ) : ℤ))), h ∉ S → 0 ≤ (((h : ℝ) ^ 2))⁻¹ :=
    fun h _ _ => by positivity
  have hsubset : S ⊆ Finset.Icc ((H + 1 : ℕ) : ℤ) (M : ℤ) ∪
      Finset.Icc (-(M : ℤ)) (-((H + 1 : ℕ) : ℤ)) := fun h hh => hmem h hh
  have hpos_eq : (∑ h ∈ Finset.Icc ((H + 1 : ℕ) : ℤ) (M : ℤ), (((h : ℝ) ^ 2))⁻¹)
      = ∑ n ∈ Finset.Icc (H + 1) M, (((n : ℝ) ^ 2))⁻¹ :=
    sum_Icc_intCast_eq (fun h => (((h : ℝ) ^ 2))⁻¹) (H + 1) M hHM
  have hneg_eq : (∑ h ∈ Finset.Icc (-(M : ℤ)) (-((H + 1 : ℕ) : ℤ)), (((h : ℝ) ^ 2))⁻¹)
      = ∑ n ∈ Finset.Icc (H + 1) M, (((n : ℝ) ^ 2))⁻¹ := by
    rw [sum_Icc_intNeg_eq (fun h => (((h : ℝ) ^ 2))⁻¹) (H + 1) M hHM]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    push_cast
    ring
  have htail : (∑ n ∈ Finset.Icc (H + 1) M, (((n : ℝ) ^ 2))⁻¹) ≤ (H : ℝ)⁻¹ := by
    rw [Finset.Icc_add_one_left_eq_Ioc]
    refine le_trans (sum_Ioc_inv_sq_le_sub (k := H) (n := M) (by omega) (by omega)) ?_
    exact sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg M))
  calc (∑ h ∈ S, sqW Δ h)
      ≤ ∑ h ∈ S, (Δ * (h : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum (fun h hh => by
          simpa only [one_div] using sqW_le_inv_sq (Δ := Δ) (h0S h hh))
    _ = (1 / Δ) * ∑ h ∈ S, (((h : ℝ) ^ 2))⁻¹ := hsumdiff
    _ ≤ (1 / Δ) * ∑ h ∈ (Finset.Icc ((H + 1 : ℕ) : ℤ) (M : ℤ) ∪
          Finset.Icc (-(M : ℤ)) (-((H + 1 : ℕ) : ℤ))), (((h : ℝ) ^ 2))⁻¹ := by
        have h6 := Finset.sum_le_sum_of_subset_of_nonneg hsubset hnonneg
        exact mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = (1 / Δ) * ((∑ h ∈ Finset.Icc ((H + 1 : ℕ) : ℤ) (M : ℤ), (((h : ℝ) ^ 2))⁻¹)
          + ∑ h ∈ Finset.Icc (-(M : ℤ)) (-((H + 1 : ℕ) : ℤ)), (((h : ℝ) ^ 2))⁻¹) := by
        rw [Finset.sum_union (show Disjoint (Finset.Icc ((H + 1 : ℕ) : ℤ) (M : ℤ))
          (Finset.Icc (-(M : ℤ)) (-((H + 1 : ℕ) : ℤ))) from by
            rw [Finset.disjoint_left]
            intro x hx hx'
            simp only [Finset.mem_Icc] at hx hx'
            omega)]
    _ = (1 / Δ) * (2 * ∑ n ∈ Finset.Icc (H + 1) M, (((n : ℝ) ^ 2))⁻¹) := by
        rw [hpos_eq, hneg_eq]; ring
    _ ≤ (1 / Δ) * (2 * (H : ℝ)⁻¹) := by gcongr
    _ = 2 / (Δ * (H : ℝ)) := by field_simp
    _ ≤ 8 / (Δ * (H : ℝ)) := by gcongr; norm_num

/-- LEAF: the two elementary sums of the weight `sqW`. Class EASY. For `0 < Δ ≤ 1 / 4` and
`H ≥ 1`, the sum over `|h| ≤ H` is at most `C (1 + log (1 / Δ))`, splitting at `|h| = 1 / Δ`,
and the sum over any finite set of integers disjoint from `[-H, H]` is at most `C / (Δ H)`. -/
theorem leaf_square_wave_weight_sums :
    ∃ C : ℝ, 0 < C ∧ ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 / 4 → ∀ H : ℕ, 1 ≤ H →
      (∑ h ∈ Finset.Icc (-(H : ℤ)) H, sqW Δ h) ≤ C * (1 + Real.log (1 / Δ)) ∧
      ∀ S : Finset ℤ, Disjoint S (Finset.Icc (-(H : ℤ)) H) →
        (∑ h ∈ S, sqW Δ h) ≤ C / (Δ * H) := by
  refine ⟨8, by norm_num, fun Δ hΔ hΔ4 H hH => ⟨?_, ?_⟩⟩
  · exact sqW_Icc_sum_le Δ hΔ hΔ4 H hH
  · exact sqW_tail_sum_le Δ hΔ H hH

private theorem eC_norm_sw (t : ℝ) : ‖eC t‖ = 1 := by
  unfold eC
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Proved: the tail of a convergent series past a finite set `I` is bounded by any bound on
the norms over finite sets disjoint from `I`. -/
theorem norm_sub_partial_le_of_hasSum_sw {g : ℤ → ℂ} {T : ℂ} (hg : HasSum g T) (I : Finset ℤ)
    (B : ℝ) (hB : ∀ S : Finset ℤ, Disjoint S I → (∑ h ∈ S, ‖g h‖) ≤ B) :
    ‖T - ∑ h ∈ I, g h‖ ≤ B := by
  have ht : Filter.Tendsto (fun s : Finset ℤ => ‖(∑ h ∈ s, g h) - ∑ h ∈ I, g h‖)
      Filter.atTop (nhds ‖T - ∑ h ∈ I, g h‖) :=
    ((hg.sub_const (∑ h ∈ I, g h))).norm
  refine le_of_tendsto ht ?_
  filter_upwards [Filter.eventually_ge_atTop I] with s hs
  rw [← Finset.sum_sdiff hs, add_sub_cancel_right]
  exact (norm_sum_le _ _).trans (hB _ Finset.sdiff_disjoint)

/-- Proved: `leaf_square_wave_trig_approx` verbatim, CONDITIONAL ON
`leaf_smoothed_square_wave_series` and `leaf_square_wave_weight_sums`. -/
theorem leaf_square_wave_trig_approx_of_split :
    ∃ A : ℝ, 0 < A ∧ ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 / 4 → ∀ H : ℕ, 1 ≤ H →
      ∃ c : ℤ → ℂ, (∑ h ∈ Finset.Icc (-(H : ℤ)) H, ‖c h‖) ≤ A * (1 + Real.log (1 / Δ)) ∧
        ∀ x : ℝ, Δ ≤ Int.fract x → Int.fract x ≤ 1 - Δ →
          ‖(-1 : ℂ) ^ ⌊x⌋ - ∑ h ∈ Finset.Icc (-(H : ℤ)) H, c h * eC ((h : ℝ) / 2 * x)‖
            ≤ A / (Δ * H) := by
  obtain ⟨C1, hC1, hser⟩ := leaf_smoothed_square_wave_series
  obtain ⟨C2, hC2, hsum⟩ := leaf_square_wave_weight_sums
  refine ⟨C1 * C2, mul_pos hC1 hC2, fun Δ hΔ hΔ4 H hH => ?_⟩
  obtain ⟨c, hc, hx⟩ := hser Δ hΔ hΔ4
  obtain ⟨hs1, hs2⟩ := hsum Δ hΔ hΔ4 H hH
  refine ⟨c, ?_, fun x hx1 hx2 => ?_⟩
  · calc (∑ h ∈ Finset.Icc (-(H : ℤ)) H, ‖c h‖)
        ≤ ∑ h ∈ Finset.Icc (-(H : ℤ)) H, C1 * sqW Δ h := Finset.sum_le_sum (fun h _ => hc h)
      _ = C1 * ∑ h ∈ Finset.Icc (-(H : ℤ)) H, sqW Δ h := by rw [Finset.mul_sum]
      _ ≤ C1 * (C2 * (1 + Real.log (1 / Δ))) := mul_le_mul_of_nonneg_left hs1 hC1.le
      _ = C1 * C2 * (1 + Real.log (1 / Δ)) := by ring
  obtain ⟨T, hTeq, hTs⟩ := hx x
  rw [← hTeq hx1 hx2]
  refine norm_sub_partial_le_of_hasSum_sw hTs _ _ (fun S hS => ?_)
  calc (∑ h ∈ S, ‖c h * eC ((h : ℝ) / 2 * x)‖)
      = ∑ h ∈ S, ‖c h‖ := by
        refine Finset.sum_congr rfl (fun h _ => ?_)
        rw [norm_mul, eC_norm_sw, mul_one]
    _ ≤ ∑ h ∈ S, C1 * sqW Δ h := Finset.sum_le_sum (fun h _ => hc h)
    _ = C1 * ∑ h ∈ S, sqW Δ h := by rw [Finset.mul_sum]
    _ ≤ C1 * (C2 / (Δ * H)) := mul_le_mul_of_nonneg_left (hs2 S hS) hC1.le
    _ = C1 * C2 / (Δ * H) := by ring

end LeanLab.ExceptionalSet.U1539

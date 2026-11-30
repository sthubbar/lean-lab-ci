import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_jutila_zeta_near_one1129

/-!
One level below `leaf_montgomery_cor12_5_zeta1129`: Montgomery, Topics in Multiplicative Number
Theory, LNM 227, printed page 112, "To deduce Corollary 12.5 we take `α = 4σ - 3`, and use
Richert's bound (11.6)", applied to Montgomery's Theorem 12.3, printed page 100, display 12.16.

What the printed route gives, machine checked here as `montgomery_cor12_5_printed_route1129`:
for `7/8 ≤ σ` and `T ≥ 2`, `N(σ, T) ≪ T^(1334 (1 - σ)^(3/2)) (log T)^18`.

It does NOT give the printed display 12.21, `T^(167 (1 - σ)^(3/2)) (log T)^17`. With
`α = 4σ - 3` the exponent of display 12.16 is exactly `5/3`, and Richert's bound at real part
`α` has exponent `100 (1 - α)^(3/2) = 800 (1 - σ)^(3/2)`, so the power of `T` is
`(5/3) 800 (1 - σ)^(3/2) = 1333.33 (1 - σ)^(3/2)`. The printed `167` is `(5/3) 100`, the value
one gets by writing `(1 - σ)^(3/2)` where `(1 - α)^(3/2)` belongs. The power of the logarithm
is `(2/3 + 5)(5/3) + 8 = 157/9`, about `17.44`, above the printed `17`. See the QUESTION in the
notes. For this reason there is no statement here with the text of the parent leaf; the parent
leaf stays a cited HARD leaf, true by later work but not by the printed deduction.

`leaf_jutila_zeta_near_one1129_split2` redoes the deduction of the Jutila modulus one leaf from
the printed route, so that Corollary 12.5 is no longer needed as a leaf on that route.

Readings fixed in the two leaves.
* Display 11.6 as printed is false in every neighbourhood of the pole `s = 1`, so the points with
  `|s - 1| < 1` are left out, the same exclusion as in Montgomery's display 12.15. For real part
  above one `(1 - σ)^(3/2)` is written `(max (1 - σ) 0)^(3/2)`, so that the bound there is
  `2 C (log T)^(2/3)` whatever convention is used for real powers of negative numbers.
* In display 12.16 `M` is any upper bound for `|ζ|` on the region of display 12.15 with `T`
  replaced by `8T`. The exponent is nonnegative for `σ ≤ 1` and there are no zeros for `σ ≥ 1`,
  so this is the printed statement, and no maximum over an unbounded region has to be defined.
  The print has `σ ≥ (1 + α)/2`; at equality the printed exponent has denominator zero, so the
  strict inequality is used.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- LEAF: Richert 1967, as quoted by Montgomery, LNM 227, printed page 87, display 11.6:
`ζ(s) ≪ (1 + T^(100 (1 - σ)^(3/2))) (log T)^(2/3)` where `0 ≤ σ ≤ 2`, `T = |t| + 2`.
Readings fixed, see the module text: the points with `|s - 1| < 1` are left out, as in display
12.15, and `(1 - σ)^(3/2)` is read as `(max (1 - σ) 0)^(3/2)`. Class HARD. CITED, Montgomery
gives no proof. WAITING COPY: H.-E. Richert, Zur Abschaetzung der Riemannschen Zetafunktion in
der Naehe der Vertikalen sigma = 1, Math. Ann. 169, 1967, pages 97 to 101. -/
theorem leaf_richert_11_6_zeta1129 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 2 → 1 ≤ ‖s - 1‖ →
      ‖riemannZeta s‖ ≤
        C * (1 + (|s.im| + 2) ^ (100 * (max (1 - s.re) 0) ^ ((3 : ℝ) / 2))) *
          Real.log (|s.im| + 2) ^ ((2 : ℝ) / 3) := by
  sorry

/-- LEAF: Montgomery, LNM 227, printed page 100, Montgomery's Theorem 12.3, displays 12.15 and
12.16: for `T ≥ 2`, `1/2 ≤ α ≤ 1`, `σ > (1 + α)/2`,
`N(σ, T) ≪ (A M(α, 8T) (log T)^5)^(2(1-σ)(3σ-1-2α)/((2σ-1-α)(σ-α))) (log T)^8`, `A` a large
absolute constant, `M(α, T)` the maximum of `|ζ(s)|` over `Re s ≥ α`, `|Im s| ≤ T`,
`|s - 1| ≥ 1`. Here `M` is any upper bound on that region with `8T`; see the module text for
this and for the strict inequality. Count with multiplicity over any finite set of zeros.
Class HARD. CITED: Montgomery 1971 chapter 12, pages 105 to 112. -/
theorem leaf_montgomery_thm12_3_zeta1129 :
    ∃ A C : ℝ, 1 ≤ A ∧ 0 ≤ C ∧ ∀ α σ T M : ℝ, 1 / 2 ≤ α → α ≤ 1 → (1 + α) / 2 < σ → 2 ≤ T →
      (∀ s : ℂ, α ≤ s.re → |s.im| ≤ 8 * T → 1 ≤ ‖s - 1‖ → ‖riemannZeta s‖ ≤ M) →
      ∀ S : Finset ℂ, (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T) →
        (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
          C * (A * M * Real.log T ^ (5 : ℕ)) ^
              (2 * (1 - σ) * (3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α))) *
            Real.log T ^ (8 : ℕ) := by
  sorry

/-- Zeta is bounded on the half plane of real part at least two, by its Dirichlet series. This
covers the part of the region of display 12.15 that Richert's display 11.6 does not reach. -/
theorem zeta_norm_le_of_two_le_re1129 :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ s : ℂ, 2 ≤ s.re → ‖riemannZeta s‖ ≤ Z := by
  have hsum2 : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (2 : ℝ)) := by
    have h := (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
    refine h.congr fun n => ?_
    rw [abs_of_nonneg (by positivity)]
  refine ⟨∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (2 : ℝ), tsum_nonneg fun n => by positivity,
    fun s hs => ?_⟩
  have h1 : 1 < s.re := by linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow h1]
  refine tsum_of_norm_bounded hsum2.hasSum fun n => ?_
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hc : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [norm_div, norm_one, hc, Complex.norm_cpow_eq_rpow_re_of_pos hn0]
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn0 _)
    (Real.rpow_le_rpow_of_exponent_le (by linarith [n.cast_nonneg (α := ℝ)]) hs)

/-- `(4u)^(3/2) = 8 u^(3/2)`: the factor eight that separates `1334` from `167`. -/
theorem rpow_three_halves_four_mul1129 (u : ℝ) (hu : 0 ≤ u) :
    (4 * u) ^ ((3 : ℝ) / 2) = 8 * u ^ ((3 : ℝ) / 2) := by
  rw [Real.mul_rpow (by norm_num) hu]
  congr 1
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    show (((2 : ℕ) : ℝ) * ((3 : ℝ) / 2)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

/-- Montgomery, LNM 227, printed page 112: "To deduce Corollary 12.5 we take `α = 4σ - 3`, and
use Richert's bound (11.6)". What that deduction yields from display 12.16 and display 11.6 for
`7/8 ≤ σ`, the range where `α = 4σ - 3 ≥ 1/2`: the exponent `1334` and the log power `18`, not
the printed `167` and `17`. CONDITIONAL ON the two leaves of this file. No `sorry` in this
proof. -/
theorem montgomery_cor12_5_printed_route1129 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ T : ℝ, 7 / 8 ≤ σ → 2 ≤ T →
      ∀ S : Finset ℂ, (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T) →
        (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
          C * T ^ (1334 * (1 - σ) ^ ((3 : ℝ) / 2)) * Real.log T ^ (18 : ℕ) := by
  obtain ⟨CR, hCR, hR⟩ := leaf_richert_11_6_zeta1129
  obtain ⟨A, C3, hA, hC3, h3⟩ := leaf_montgomery_thm12_3_zeta1129
  obtain ⟨Z, hZ, hZb⟩ := zeta_norm_le_of_two_le_re1129
  have hA0 : 0 ≤ A := by linarith
  obtain ⟨K1, hK1def⟩ : ∃ K1 : ℝ, K1 = 2 * CR + Z := ⟨_, rfl⟩
  have hK1 : 0 ≤ K1 := by rw [hK1def]; linarith
  have h9 : (0 : ℝ) ≤ 9 ^ (100 : ℝ) := Real.rpow_nonneg (by norm_num) _
  obtain ⟨K2, hK2def⟩ : ∃ K2 : ℝ, K2 = A * K1 * 9 ^ (100 : ℝ) * 5 := ⟨_, rfl⟩
  have hK2 : 0 ≤ K2 := by
    rw [hK2def]
    exact mul_nonneg (mul_nonneg (mul_nonneg hA0 hK1) h9) (by norm_num)
  have hK2p : 0 ≤ K2 ^ ((5 : ℝ) / 3) := Real.rpow_nonneg hK2 _
  have hCfin : 0 ≤ C3 * K2 ^ ((5 : ℝ) / 3) * 2 ^ (18 : ℕ) :=
    mul_nonneg (mul_nonneg hC3 hK2p) (by norm_num)
  refine ⟨C3 * K2 ^ ((5 : ℝ) / 3) * 2 ^ (18 : ℕ), hCfin, ?_⟩
  intro σ T hσ hT S hS
  have hT0 : 0 < T := by linarith
  have hl2 : 1 / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlT : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hl0 : 0 < Real.log T := by linarith
  have hTT0 : 0 ≤ T ^ (1334 * (1 - σ) ^ ((3 : ℝ) / 2)) := Real.rpow_nonneg hT0.le _
  by_cases h1 : 1 ≤ σ
  · rw [Finset.sum_eq_zero fun ρ hρ =>
      absurd (hS ρ hρ).1 (riemannZeta_ne_zero_of_one_le_re (le_trans h1 (hS ρ hρ).2.1))]
    exact mul_nonneg (mul_nonneg hCfin hTT0) (pow_nonneg hl0.le 18)
  rw [not_le] at h1
  have hu0 : 0 < 1 - σ := by linarith
  have hr0 : 0 ≤ (1 - σ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hu0.le _
  have hp8 : 100 * (4 * (1 - σ)) ^ ((3 : ℝ) / 2) = 800 * (1 - σ) ^ ((3 : ℝ) / 2) := by
    rw [rpow_three_halves_four_mul1129 _ hu0.le]
    ring
  have hq1 : (4 * (1 - σ)) ^ ((3 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one (by linarith) (by linarith) (by norm_num)
  have hq0 : 0 ≤ (4 * (1 - σ)) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
  obtain ⟨p, hpdef⟩ : ∃ p : ℝ, p = 100 * (4 * (1 - σ)) ^ ((3 : ℝ) / 2) := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by rw [hpdef]; linarith
  have hp100 : p ≤ 100 := by rw [hpdef]; linarith
  have hp8' : p = 800 * (1 - σ) ^ ((3 : ℝ) / 2) := by rw [hpdef, hp8]
  -- the logarithm of 9 T
  have h9T1 : 1 ≤ 9 * T := by linarith
  have h9T0 : 0 < 9 * T := by linarith
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hL1 : 1 ≤ Real.log (9 * T) := by
    have : Real.log 4 ≤ Real.log (9 * T) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hT4 : 16 ≤ T ^ (4 : ℕ) := by
    have : (2 : ℝ) ^ (4 : ℕ) ≤ T ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) hT 4
    norm_num at this
    exact this
  have hL5 : Real.log (9 * T) ≤ 5 * Real.log T := by
    have h : 9 * T ≤ T ^ (5 : ℕ) := by
      have : 9 * T ≤ T ^ (4 : ℕ) * T := mul_le_mul_of_nonneg_right (by linarith) hT0.le
      calc 9 * T ≤ T ^ (4 : ℕ) * T := this
        _ = T ^ (5 : ℕ) := by ring
    have := Real.log_le_log h9T0 h
    rw [Real.log_pow] at this
    norm_num at this
    exact this
  obtain ⟨L9, hL9def⟩ : ∃ L9 : ℝ, L9 = Real.log (9 * T) := ⟨_, rfl⟩
  rw [← hL9def] at hL1 hL5
  have hL90 : 0 ≤ L9 := by linarith
  have hLp1 : 1 ≤ L9 ^ ((2 : ℝ) / 3) := Real.one_le_rpow hL1 (by norm_num)
  have hLp0 : 0 ≤ L9 ^ ((2 : ℝ) / 3) := by linarith
  have hB1 : 1 ≤ (9 * T) ^ p := Real.one_le_rpow h9T1 hp0
  have hB0 : 0 ≤ (9 * T) ^ p := by linarith
  -- the bound for zeta on the region of display 12.15
  have hM : ∀ s : ℂ, 4 * σ - 3 ≤ s.re → |s.im| ≤ 8 * T → 1 ≤ ‖s - 1‖ →
      ‖riemannZeta s‖ ≤ K1 * (9 * T) ^ p * L9 ^ ((2 : ℝ) / 3) := by
    intro s hre him hpole
    have hBL : 0 ≤ (9 * T) ^ p * L9 ^ ((2 : ℝ) / 3) := mul_nonneg hB0 hLp0
    have hBL1 : 1 ≤ (9 * T) ^ p * L9 ^ ((2 : ℝ) / 3) := one_le_mul_of_one_le_of_one_le hB1 hLp1
    have hexp : K1 * (9 * T) ^ p * L9 ^ ((2 : ℝ) / 3) =
        2 * CR * ((9 * T) ^ p * L9 ^ ((2 : ℝ) / 3)) + Z * ((9 * T) ^ p * L9 ^ ((2 : ℝ) / 3)) := by
      rw [hK1def]; ring
    have hCRBL : 0 ≤ 2 * CR * ((9 * T) ^ p * L9 ^ ((2 : ℝ) / 3)) :=
      mul_nonneg (by linarith) hBL
    have hZBL : 0 ≤ Z * ((9 * T) ^ p * L9 ^ ((2 : ℝ) / 3)) := mul_nonneg hZ hBL
    by_cases h2 : s.re ≤ 2
    · have a := hR s (by linarith) h2 hpole
      have hτ2 : 2 ≤ |s.im| + 2 := by linarith [abs_nonneg s.im]
      have hτ9 : |s.im| + 2 ≤ 9 * T := by linarith
      have hm0 : 0 ≤ max (1 - s.re) 0 := le_max_right _ _
      have hm4 : max (1 - s.re) 0 ≤ 4 * (1 - σ) := max_le (by linarith) (by linarith)
      have he : 100 * (max (1 - s.re) 0) ^ ((3 : ℝ) / 2) ≤ p := by
        rw [hpdef]
        have := Real.rpow_le_rpow hm0 hm4 (show (0 : ℝ) ≤ 3 / 2 by norm_num)
        linarith
      have hx : (|s.im| + 2) ^ (100 * (max (1 - s.re) 0) ^ ((3 : ℝ) / 2)) ≤ (9 * T) ^ p :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith) he).trans
          (Real.rpow_le_rpow (by linarith) hτ9 hp0)
      have hlτ0 : 0 ≤ Real.log (|s.im| + 2) := Real.log_nonneg (by linarith)
      have hlτ : Real.log (|s.im| + 2) ≤ L9 := by
        rw [hL9def]; exact Real.log_le_log (by linarith) hτ9
      have hy : Real.log (|s.im| + 2) ^ ((2 : ℝ) / 3) ≤ L9 ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow hlτ0 hlτ (by norm_num)
      have hy0 : 0 ≤ Real.log (|s.im| + 2) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hlτ0 _
      have b : CR * (1 + (|s.im| + 2) ^ (100 * (max (1 - s.re) 0) ^ ((3 : ℝ) / 2))) *
            Real.log (|s.im| + 2) ^ ((2 : ℝ) / 3) ≤
          CR * (2 * (9 * T) ^ p) * L9 ^ ((2 : ℝ) / 3) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hCR) hy hy0
          (mul_nonneg hCR (by linarith))
      have e : CR * (2 * (9 * T) ^ p) * L9 ^ ((2 : ℝ) / 3) =
          2 * CR * ((9 * T) ^ p * L9 ^ ((2 : ℝ) / 3)) := by ring
      linarith
    · rw [not_le] at h2
      have a := hZb s h2.le
      have : Z ≤ Z * ((9 * T) ^ p * L9 ^ ((2 : ℝ) / 3)) := le_mul_of_one_le_right hZ hBL1
      linarith
  have d1 : 2 * σ - 1 - (4 * σ - 3) ≠ 0 := ne_of_gt (by linarith)
  have d2 : σ - (4 * σ - 3) ≠ 0 := ne_of_gt (by linarith)
  have hE : 2 * (1 - σ) * (3 * σ - 1 - 2 * (4 * σ - 3)) /
      ((2 * σ - 1 - (4 * σ - 3)) * (σ - (4 * σ - 3))) = (5 : ℝ) / 3 := by
    rw [div_eq_iff (mul_ne_zero d1 d2)]
    ring
  have a := h3 (4 * σ - 3) σ T (K1 * (9 * T) ^ p * L9 ^ ((2 : ℝ) / 3)) (by linarith)
    (by linarith) (by linarith) hT hM S hS
  rw [hE] at a
  -- sizes
  have hm1 : 1 ≤ 2 * Real.log T := by linarith
  have hm0 : 0 ≤ 2 * Real.log T := by linarith
  have hTp0 : 0 ≤ T ^ p := Real.rpow_nonneg hT0.le _
  have hBsplit : (9 * T) ^ p ≤ 9 ^ (100 : ℝ) * T ^ p := by
    rw [Real.mul_rpow (by norm_num) hT0.le]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp100) hTp0
  have hLp5 : L9 ^ ((2 : ℝ) / 3) ≤ 5 * (2 * Real.log T) := by
    have : L9 ^ ((2 : ℝ) / 3) ≤ L9 ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    rw [Real.rpow_one] at this
    linarith
  have hM' : K1 * (9 * T) ^ p * L9 ^ ((2 : ℝ) / 3) ≤
      K1 * (9 ^ (100 : ℝ) * T ^ p) * (5 * (2 * Real.log T)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hBsplit hK1) hLp5 hLp0
      (mul_nonneg hK1 (mul_nonneg h9 hTp0))
  have hM0 : 0 ≤ K1 * (9 * T) ^ p * L9 ^ ((2 : ℝ) / 3) :=
    mul_nonneg (mul_nonneg hK1 hB0) hLp0
  have hpow5 : Real.log T ^ (5 : ℕ) ≤ (2 * Real.log T) ^ (5 : ℕ) :=
    pow_le_pow_left₀ hl0.le (by linarith) 5
  have hX0 : 0 ≤ A * (K1 * (9 * T) ^ p * L9 ^ ((2 : ℝ) / 3)) * Real.log T ^ (5 : ℕ) :=
    mul_nonneg (mul_nonneg hA0 hM0) (pow_nonneg hl0.le 5)
  have hX : A * (K1 * (9 * T) ^ p * L9 ^ ((2 : ℝ) / 3)) * Real.log T ^ (5 : ℕ) ≤
      K2 * T ^ p * (2 * Real.log T) ^ (6 : ℕ) := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hM' hA0) hpow5 (pow_nonneg hl0.le 5)
      (mul_nonneg hA0 (mul_nonneg (mul_nonneg hK1 (mul_nonneg h9 hTp0))
        (mul_nonneg (by norm_num) hm0)))
    have e : A * (K1 * (9 ^ (100 : ℝ) * T ^ p) * (5 * (2 * Real.log T))) *
        (2 * Real.log T) ^ (5 : ℕ) = K2 * T ^ p * (2 * Real.log T) ^ (6 : ℕ) := by
      rw [hK2def]; ring
    linarith
  have hm6 : ((2 * Real.log T) ^ (6 : ℕ)) ^ ((5 : ℝ) / 3) = (2 * Real.log T) ^ (10 : ℕ) := by
    rw [← Real.rpow_natCast (2 * Real.log T) 6, ← Real.rpow_mul hm0,
      show (((6 : ℕ) : ℝ) * ((5 : ℝ) / 3)) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hTT : (T ^ p) ^ ((5 : ℝ) / 3) ≤ T ^ (1334 * (1 - σ) ^ ((3 : ℝ) / 2)) := by
    rw [← Real.rpow_mul hT0.le]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    rw [hp8']
    linarith
  have hsplit : (K2 * T ^ p * (2 * Real.log T) ^ (6 : ℕ)) ^ ((5 : ℝ) / 3) =
      K2 ^ ((5 : ℝ) / 3) * (T ^ p) ^ ((5 : ℝ) / 3) * (2 * Real.log T) ^ (10 : ℕ) := by
    rw [Real.mul_rpow (mul_nonneg hK2 hTp0) (pow_nonneg hm0 6), Real.mul_rpow hK2 hTp0, hm6]
  have hX53 : (A * (K1 * (9 * T) ^ p * L9 ^ ((2 : ℝ) / 3)) * Real.log T ^ (5 : ℕ)) ^
        ((5 : ℝ) / 3) ≤
      K2 ^ ((5 : ℝ) / 3) * T ^ (1334 * (1 - σ) ^ ((3 : ℝ) / 2)) * (2 * Real.log T) ^ (10 : ℕ) := by
    refine (Real.rpow_le_rpow hX0 hX (by norm_num)).trans ?_
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTT hK2p) (pow_nonneg hm0 10)
  have hpow8 : Real.log T ^ (8 : ℕ) ≤ (2 * Real.log T) ^ (8 : ℕ) :=
    pow_le_pow_left₀ hl0.le (by linarith) 8
  calc (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ))
      ≤ C3 * (A * (K1 * (9 * T) ^ p * L9 ^ ((2 : ℝ) / 3)) * Real.log T ^ (5 : ℕ)) ^
          ((5 : ℝ) / 3) * Real.log T ^ (8 : ℕ) := a
    _ ≤ C3 * (K2 ^ ((5 : ℝ) / 3) * T ^ (1334 * (1 - σ) ^ ((3 : ℝ) / 2)) *
          (2 * Real.log T) ^ (10 : ℕ)) * (2 * Real.log T) ^ (8 : ℕ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hX53 hC3) hpow8 (pow_nonneg hl0.le 8)
          (mul_nonneg hC3 (mul_nonneg (mul_nonneg hK2p hTT0) (pow_nonneg hm0 10)))
    _ = C3 * K2 ^ ((5 : ℝ) / 3) * 2 ^ (18 : ℕ) * T ^ (1334 * (1 - σ) ^ ((3 : ℝ) / 2)) *
          Real.log T ^ (18 : ℕ) := by ring

/-- A fixed power of `L` is absorbed by `exp (b L^(1/6))`: from `x^108 / 108! ≤ exp x`. The
power 18 version of `logpow_absorb1129`. -/
theorem logpow_absorb18_1129 (b : ℝ) (hb : 0 < b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 1 ≤ L →
      L ^ (18 : ℕ) ≤ K * Real.exp (b * L ^ ((1 : ℝ) / 6)) := by
  have hf : (0 : ℝ) < (Nat.factorial 108 : ℝ) := by positivity
  have hb' : 0 < b ^ (108 : ℕ) := by positivity
  refine ⟨(Nat.factorial 108 : ℝ) / b ^ (108 : ℕ), by positivity, fun L hL => ?_⟩
  have hL0 : 0 ≤ L := by linarith
  have hx : 0 ≤ b * L ^ ((1 : ℝ) / 6) := by positivity
  have h := Real.pow_div_factorial_le_exp _ hx 108
  have e18 : ((1 : ℝ) / 6) * ((108 : ℕ) : ℝ) = ((18 : ℕ) : ℝ) := by norm_num
  have e : (b * L ^ ((1 : ℝ) / 6)) ^ (108 : ℕ) = b ^ (108 : ℕ) * L ^ (18 : ℕ) := by
    rw [mul_pow, ← Real.rpow_natCast (L ^ ((1 : ℝ) / 6)) 108, ← Real.rpow_mul hL0, e18,
      Real.rpow_natCast]
  rw [e, div_le_iff₀ hf] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hb']
  linarith

/-- Jutila 1977 page 51, section 3, second sentence, the modulus one part of display 1.8 near
the line one, with the same statement as `leaf_jutila_zeta_near_one1129`, deduced this time from
the printed route `montgomery_cor12_5_printed_route1129` in place of the cited Corollary 12.5:
the exponent `1334` and the log power `18` are enough, with the threshold `1/1000000` in place
of `1/10000`. CONDITIONAL ON Montgomery's Theorem 12.3 leaf, the Richert leaf, the Corollary 11.4
leaf and the far range leaf. No `sorry` in this proof. -/
theorem leaf_jutila_zeta_near_one1129_split2 :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ α T Q : ℝ, 4 / 5 ≤ α → 1 - ε ≤ α → α ≤ 1 → 1 ≤ T →
      ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ F, z ∈ jutilaRect481 α T Q ∧ z.1 = 1) →
        (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := by
  intro ε hε
  have hε'0 : 0 < min ε (1 / 1000000) := lt_min hε (by norm_num)
  have hε'1 : min ε (1 / 1000000) ≤ ε := min_le_left _ _
  have hε'2 : min ε (1 / 1000000) ≤ 1 / 1000000 := min_le_right _ _
  obtain ⟨C0, hC0, h0⟩ := leaf_jutila_far_range1129 (min ε (1 / 1000000)) hε'0
  generalize min ε (1 / 1000000) = ε' at hε'0 hε'1 hε'2 h0
  obtain ⟨C1, hC1, h1⟩ := montgomery_cor12_5_printed_route1129
  obtain ⟨c, hc, hzf⟩ := leaf_montgomery_cor11_4_zeta1129
  obtain ⟨σ₁, hσ₁, hbox⟩ := ZetaNoZerosInBox 1
  have p2 : (0 : ℝ) < 2 ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  have hc2 : 0 < min (1 - σ₁) (c * 2 ^ (-(1 : ℝ) / 3)) :=
    lt_min (by linarith) (mul_pos hc p2)
  have hc2a : min (1 - σ₁) (c * 2 ^ (-(1 : ℝ) / 3)) ≤ 1 - σ₁ := min_le_left _ _
  have hc2b : min (1 - σ₁) (c * 2 ^ (-(1 : ℝ) / 3)) ≤ c * 2 ^ (-(1 : ℝ) / 3) := min_le_right _ _
  generalize min (1 - σ₁) (c * 2 ^ (-(1 : ℝ) / 3)) = c2 at hc2 hc2a hc2b
  obtain ⟨K, hK, hKb⟩ := logpow_absorb18_1129 (ε * c2 / 2) (by positivity)
  have p1334 : (0 : ℝ) < 2 ^ (1334 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hCa : 0 ≤ C1 * 2 ^ (1334 : ℝ) := mul_nonneg hC1 p1334.le
  have hCb : 0 ≤ C1 * K := mul_nonneg hC1 hK
  refine ⟨C0 + (C1 * 2 ^ (1334 : ℝ) + C1 * K), add_nonneg hC0 (add_nonneg hCa hCb), ?_⟩
  intro α T Q hα hαε hα1 hT F hF
  have hu0 : 0 ≤ 1 - α := by linarith
  have hT0 : 0 < T := by linarith
  have hB : 0 ≤ (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := Real.rpow_nonneg (by positivity) _
  rcases F.eq_empty_or_nonempty with hFe | ⟨z0, hz0⟩
  · subst hFe
    rw [Finset.sum_empty]
    exact mul_nonneg (add_nonneg hC0 (add_nonneg hCa hCb)) hB
  obtain ⟨⟨hz1, hzQ, -, hzero0, hre0, hre0', him0⟩, hmod0⟩ := hF z0 hz0
  have hQ1 : (1 : ℝ) ≤ Q := by
    rw [hmod0, Nat.cast_one] at hzQ
    exact hzQ
  have hQ2 : 1 ≤ Q ^ 2 := by nlinarith
  have hTB : T ≤ Q ^ 2 * T := by nlinarith
  have hB1 : 1 ≤ Q ^ 2 * T := by linarith
  have hexp0 : 0 ≤ (2 + ε) * (1 - α) := mul_nonneg (by linarith) hu0
  have hBge : 1 ≤ (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := Real.one_le_rpow hB1 hexp0
  by_cases hfar : α < 1 - ε'
  · have a := h0 α T Q hα hfar hT F (fun z hz => (hF z hz).1)
    have m : (Q ^ 2 * T) ^ ((2 + ε') * (1 - α)) ≤ (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) :=
      Real.rpow_le_rpow_of_exponent_le hB1 (mul_le_mul_of_nonneg_right (by linarith) hu0)
    calc (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ))
        ≤ C0 * (Q ^ 2 * T) ^ ((2 + ε') * (1 - α)) := a
      _ ≤ C0 * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := mul_le_mul_of_nonneg_left m hC0
      _ ≤ (C0 + (C1 * 2 ^ (1334 : ℝ) + C1 * K)) * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (add_nonneg hCa hCb)) hB
  · rw [not_lt] at hfar
    have hu1 : 1 - α ≤ 1 / 1000000 := by linarith
    have hz0zeta : riemannZeta z0.2.2 = 0 := by
      rw [← Lfun481_modOne1129 z0 hmod0]; exact hzero0
    obtain ⟨S, hS, hsum⟩ := sum_modOne_eq1129 F (fun z hz => (hF z hz).2)
    have hSprop : ∀ ρ ∈ S, riemannZeta ρ = 0 ∧ α ≤ ρ.re ∧ |ρ.im| ≤ T := by
      intro ρ hρ
      obtain ⟨z, hz, rfl⟩ := hS ρ hρ
      obtain ⟨⟨-, -, -, hzz, hr, -, hi⟩, hm⟩ := hF z hz
      exact ⟨by rw [← Lfun481_modOne1129 z hm]; exact hzz, hr, hi⟩
    rw [hsum]
    have hL1 : 1 ≤ Real.log (T + 2) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      linarith
    generalize hLdef : Real.log (T + 2) = L at hL1
    have hL0 : 0 < L := by linarith
    have hLpow : L ^ (-(5 : ℝ) / 6) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
    have hLpos : 0 < L ^ (-(5 : ℝ) / 6) := Real.rpow_pos_of_pos hL0 _
    have hulow : c2 * L ^ (-(5 : ℝ) / 6) ≤ 1 - α := by
      by_cases hsmall : |z0.2.2.im| ≤ 1
      · have hlt : z0.2.2.re < σ₁ := by
          by_contra hcon
          rw [not_lt] at hcon
          apply hbox z0.2.2.im hsmall z0.2.2.re hcon
          rw [Complex.re_add_im]
          exact hz0zeta
        have := mul_le_mul_of_nonneg_left hLpow hc2.le
        linarith
      · rw [not_le] at hsmall
        have a := hzf z0.2.2 hz0zeta hsmall.le
        have b := zf_lower1129 c hc |z0.2.2.im| T hsmall.le him0
        rw [hLdef] at b
        have := mul_le_mul_of_nonneg_right hc2b hLpos.le
        linarith
    have hupos : 0 < 1 - α := lt_of_lt_of_le (mul_pos hc2 hLpos) hulow
    by_cases hT2 : T < 2
    · have a := h1 α 2 (by linarith) le_rfl S
        (fun ρ hρ => ⟨(hSprop ρ hρ).1, (hSprop ρ hρ).2.1, (hSprop ρ hρ).2.2.trans hT2.le⟩)
      have e1 : (1 - α) ^ ((3 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hu0 (by linarith) (by norm_num)
      have e2 : (2 : ℝ) ^ (1334 * (1 - α) ^ ((3 : ℝ) / 2)) ≤ 2 ^ (1334 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have e3 : Real.log 2 ^ (18 : ℕ) ≤ 1 :=
        pow_le_one₀ (Real.log_nonneg (by norm_num))
          (by have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num); linarith)
      have e5 : (0 : ℝ) < 2 ^ (1334 * (1 - α) ^ ((3 : ℝ) / 2)) :=
        Real.rpow_pos_of_pos (by norm_num) _
      have e6 : C1 * 2 ^ (1334 * (1 - α) ^ ((3 : ℝ) / 2)) * Real.log 2 ^ (18 : ℕ) ≤
          C1 * 2 ^ (1334 : ℝ) := by
        calc C1 * 2 ^ (1334 * (1 - α) ^ ((3 : ℝ) / 2)) * Real.log 2 ^ (18 : ℕ)
            ≤ C1 * 2 ^ (1334 * (1 - α) ^ ((3 : ℝ) / 2)) * 1 :=
              mul_le_mul_of_nonneg_left e3 (mul_nonneg hC1 e5.le)
          _ ≤ C1 * 2 ^ (1334 : ℝ) := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left e2 hC1
      calc (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ))
          ≤ C1 * 2 ^ (1334 : ℝ) := a.trans e6
        _ ≤ C1 * 2 ^ (1334 : ℝ) * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) :=
            le_mul_of_one_le_right hCa hBge
        _ ≤ (C0 + (C1 * 2 ^ (1334 : ℝ) + C1 * K)) * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le hC0 (le_add_of_nonneg_right hCb)) hB
    · rw [not_lt] at hT2
      have a := h1 α T (by linarith) hT2 S hSprop
      have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT
      have hs : Real.sqrt (1 - α) ≤ 1 / 1000 := by
        rw [Real.sqrt_le_iff]
        exact ⟨by norm_num, by norm_num; linarith⟩
      have e1 : (1 - α) ^ ((3 : ℝ) / 2) = (1 - α) * Real.sqrt (1 - α) := by
        rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hupos,
          Real.rpow_one]
      have e2 : 1334 * (1 - α) ^ ((3 : ℝ) / 2) ≤ 2 * (1 - α) := by
        rw [e1]
        have := mul_le_mul_of_nonneg_left hs hu0
        linarith
      have e3 : T ^ (1334 * (1 - α) ^ ((3 : ℝ) / 2)) ≤ T ^ (2 * (1 - α)) :=
        Real.rpow_le_rpow_of_exponent_le hT e2
      have hlT : Real.log T ≤ L := by
        rw [← hLdef]; exact Real.log_le_log hT0 (by linarith)
      have e4 : Real.log T ^ (18 : ℕ) ≤ L ^ (18 : ℕ) := pow_le_pow_left₀ hlogT hlT 18
      have e5 := hKb L hL1
      have hL2 : L ≤ 2 * Real.log T := by
        have : Real.log (T + 2) ≤ Real.log (T * T) :=
          Real.log_le_log (by linarith) (by nlinarith)
        rw [Real.log_mul hT0.ne' hT0.ne', hLdef] at this
        linarith
      have e6 : L ^ ((1 : ℝ) / 6) = L ^ (-(5 : ℝ) / 6) * L := by
        have := Real.rpow_add hL0 (-(5 : ℝ) / 6) 1
        rw [Real.rpow_one] at this
        rw [← this]
        congr 1
        norm_num
      have e7 : ε * c2 / 2 * L ^ ((1 : ℝ) / 6) ≤ Real.log T * (ε * (1 - α)) := by
        rw [e6]
        have h1' : c2 * L ^ (-(5 : ℝ) / 6) * L ≤ (1 - α) * (2 * Real.log T) :=
          mul_le_mul hulow hL2 hL0.le hu0
        have := mul_le_mul_of_nonneg_left h1' (half_pos hε).le
        linarith
      have e8 : Real.exp (ε * c2 / 2 * L ^ ((1 : ℝ) / 6)) ≤ T ^ (ε * (1 - α)) := by
        rw [Real.rpow_def_of_pos hT0]
        exact Real.exp_le_exp.mpr e7
      have e9 : Real.log T ^ (18 : ℕ) ≤ K * T ^ (ε * (1 - α)) :=
        e4.trans (e5.trans (mul_le_mul_of_nonneg_left e8 hK))
      have e10 : T ^ (2 * (1 - α)) * T ^ (ε * (1 - α)) = T ^ ((2 + ε) * (1 - α)) := by
        rw [← Real.rpow_add hT0]
        congr 1
        ring
      have e11 : T ^ ((2 + ε) * (1 - α)) ≤ (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) :=
        Real.rpow_le_rpow hT0.le hTB hexp0
      have pT2 : 0 ≤ T ^ (2 * (1 - α)) := Real.rpow_nonneg hT0.le _
      have pT3 : 0 ≤ Real.log T ^ (18 : ℕ) := pow_nonneg hlogT 18
      calc (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ))
          ≤ C1 * T ^ (1334 * (1 - α) ^ ((3 : ℝ) / 2)) * Real.log T ^ (18 : ℕ) := a
        _ ≤ C1 * T ^ (2 * (1 - α)) * (K * T ^ (ε * (1 - α))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left e3 hC1) e9 pT3 (mul_nonneg hC1 pT2)
        _ = C1 * K * T ^ ((2 + ε) * (1 - α)) := by rw [← e10]; ring
        _ ≤ C1 * K * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := mul_le_mul_of_nonneg_left e11 hCb
        _ ≤ (C0 + (C1 * 2 ^ (1334 : ℝ) + C1 * K)) * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le hC0 (le_add_of_nonneg_left hCa)) hB

/-- Jutila 1977 page 46, display 1.8, assembled as in `jutilaTheorem18_split_zeta1129` with the
modulus one part taken from `leaf_jutila_zeta_near_one1129_split2`. CONDITIONAL ON the far range
leaf, the non principal leaf, Montgomery's Theorem 12.3 leaf, the Richert leaf and the
Corollary 11.4 leaf. No `sorry` in this proof. -/
theorem jutilaTheorem18_split_zeta2_1129 : JutilaTheorem18_481 := by
  intro ε hε
  obtain ⟨C1, hC1, h1⟩ := leaf_jutila_far_range1129 ε hε
  obtain ⟨C2, hC2, h2⟩ := leaf_jutila_zeta_near_one1129_split2 ε hε
  obtain ⟨C3, hC3, h3⟩ := leaf_jutila_nonprincipal_near_one1129 ε hε
  refine ⟨C1 + (C2 + C3), by positivity, ?_⟩
  intro α T Q hα hα1 hT F hF
  have hB : 0 ≤ (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) :=
    Real.rpow_nonneg (by positivity) _
  by_cases hfar : α < 1 - ε
  · have a := h1 α T Q hα hfar hT F hF
    nlinarith
  · rw [not_lt] at hfar
    rw [← Finset.sum_filter_add_sum_filter_not F (fun z => z.1 = 1)]
    have a := h2 α T Q hα hfar hα1 hT (F.filter (fun z => z.1 = 1))
      (by
        intro z hz
        rw [Finset.mem_filter] at hz
        exact ⟨hF z hz.1, hz.2⟩)
    have b := h3 α T Q hα hfar hα1 hT (F.filter (fun z => ¬ z.1 = 1))
      (by
        intro z hz
        rw [Finset.mem_filter] at hz
        exact ⟨hF z hz.1, hz.2⟩)
    nlinarith

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.montgomery_cor12_5_printed_route1129
#print axioms LeanLab.LPZ2007.zeta_norm_le_of_two_le_re1129
#print axioms LeanLab.LPZ2007.rpow_three_halves_four_mul1129
#print axioms LeanLab.LPZ2007.logpow_absorb18_1129
#print axioms LeanLab.LPZ2007.leaf_jutila_zeta_near_one1129_split2
#print axioms LeanLab.LPZ2007.jutilaTheorem18_split_zeta2_1129

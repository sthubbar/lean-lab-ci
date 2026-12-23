/-
Burst burst-20261207, session S2, unit S2-01 KEEP GOING, BHP1997, route step
`Prep1121UpslackRoute.upslack_nonprincipal_prefix`, second pass, after the split of
`Route1207UpslackNonprincipalPrefix`.
P0069 Baker Harman Pintz 1997, page 53 and page 3 display 1.8, with display 5.17 on page 51.

The four LEAFs `route1207_np_prefix_g`, `_h`, `_j`, `_kept` of the first pass say that the twisted
prefix sums over J of the four pieces of the raw weight `b1 = g - h + j - kept` are `O(Y L^-A)` for a
non-principal character modulo `q <= L^A`. The lab already proves the Siegel Walfisz estimate
inside one rough variable, `Rough514.rough_character_interval`, and its summed form over a
family of outer products, `Rough514.rough_family_character_sum`; this is the step the paper uses
for display 5.17 on page 51. This file shows that each piece is an instance of that statement, so
all four LEAFs are CLOSED, not only split, and the statement of `upslack_nonprincipal_prefix` is
proved with no admitted step.

* PROVED helpers: `route1207_upperRough_eq_rough` (the sifting indicator is the rough indicator at
  the ceiling of the cutoff), `route1207_inv_sum_le` (reciprocal sums over integers in `[1, N]`
  are at most `1 + log N`, from Mathlib `harmonic_le_one_add_log`), and `route1207_sum_three`
  (a sum over triples as a three level sum).
* PROVED, by `type_of%` twins of the four LEAFs: `route1207_np_prefix_g_closed`,
  `route1207_np_prefix_h_closed`, `route1207_np_prefix_j_closed`,
  `route1207_np_prefix_kept_closed`. Each takes the rough estimate at scale `X = 2 Y`, exponent
  `c1 / 2`, error exponent `A + 1`, `A + 2`, `A + 3`, `A + 4` for g, h, j, kept. The sum of
  `1 / (outer product)` is bounded crudely by a power of `1 + log Y`; the lost powers of `log` are
  absorbed by the larger exponent, since `A` is arbitrary. For the kept piece the roughness
  level is `z = p3`, which the family lemma allows, and the covering condition only restricts the
  index set.
* PROVED, `route1207_raw_np_prefix_closed`, the triangle inequality for `g - h + j - kept`, and
  `route1207_nonprincipal_prefix_closed`, the statement of `upslack_nonprincipal_prefix` by
  `type_of%`, with no admitted step and only the three standard axioms.

New file, no new definition, no existing statement changed, no admitted step.
AI wrote the Lean code. Binary Goldbach is open; nothing here changes that.
-/
import LeanLab.BHP1997.Route1207UpslackNonprincipalPrefix
import LeanLab.BHP1997.Rough514
import LeanLab.BHP1997.RoughFamily514

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- P0069 page 53: the sifting indicator `psi(n, w)` is the rough indicator at the integer
cutoff `⌈w⌉`. PROVED. -/
theorem route1207_upperRough_eq_rough (n : ℕ) (hn : 1 ≤ n) (w : ℝ) :
    upperRough n w = Task308.roughIndicator n ⌈w⌉₊ := by
  unfold upperRough Task308.roughIndicator
  by_cases h : n = 1
  · subst h; simp
  · have hn0 : n ≠ 0 := by omega
    have key : (∀ p ∈ n.primeFactors, w ≤ (p : ℝ)) ↔ ⌈w⌉₊ ≤ n.minFac := by
      constructor
      · intro h'
        have hmf : n.minFac ∈ n.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime h, Nat.minFac_dvd n, hn0⟩
        exact Nat.ceil_le.mpr (h' _ hmf)
      · intro h' p hp
        have hp' := Nat.mem_primeFactors.mp hp
        have hle : n.minFac ≤ p := Nat.minFac_le_of_dvd hp'.1.two_le hp'.2.1
        exact (Nat.ceil_le.mp h').trans (by exact_mod_cast hle)
    by_cases h2 : ⌈w⌉₊ ≤ n.minFac
    · rw [if_pos (key.mpr h2), if_pos (Or.inr h2)]
    · rw [if_neg (fun hh => h2 (key.mp hh)), if_neg (fun hh => hh.elim h h2)]

/-- Harmonic type bound for a set of integers in `[1, N]`: the sum of reciprocals is at most
`1 + log N`. PROVED from Mathlib `harmonic_le_one_add_log`. Used with a crude bound on the sum of
`1 / p` over primes, which loses only a factor `log Y`, absorbed by the arbitrary log power. -/
theorem route1207_inv_sum_le (I : Finset ℕ) (N : ℕ) (hI : ∀ p ∈ I, 1 ≤ p ∧ p ≤ N) :
    ∑ p ∈ I, (1 : ℝ) / p ≤ 1 + Real.log N := by
  have h1 : ∑ p ∈ I, (1 : ℝ) / p ≤ ∑ p ∈ Finset.Icc 1 N, (1 : ℝ) / p := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      have := hI p hp
      exact Finset.mem_Icc.mpr this
    · intro p _ _; positivity
  have h2 : ((harmonic N : ℚ) : ℝ) = ∑ p ∈ Finset.Icc 1 N, (1 : ℝ) / p := by
    rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
  have h3 := harmonic_le_one_add_log N
  linarith

/-- Three level sums over a finset of triples, from `Finset.sum_finset_product'` used twice.
PROVED. -/
theorem route1207_sum_three (S1 : Finset ℕ) (S2 : ℕ → Finset ℕ) (S3 : ℕ → ℕ → Finset ℕ)
    (r : Finset (ℕ × ℕ × ℕ)) (F : ℕ → ℕ → ℕ → ℝ)
    (hmem : ∀ x : ℕ × ℕ × ℕ, x ∈ r ↔ x.1 ∈ S1 ∧ x.2.1 ∈ S2 x.1 ∧ x.2.2 ∈ S3 x.1 x.2.1) :
    ∑ x ∈ r, F x.1 x.2.1 x.2.2 = ∑ p1 ∈ S1, ∑ p2 ∈ S2 p1, ∑ p3 ∈ S3 p1 p2, F p1 p2 p3 := by
  have h1 := Finset.sum_finset_product' (f := fun p1 (pr : ℕ × ℕ) => F p1 pr.1 pr.2) r S1
    (fun p1 => (r.filter (fun x => x.1 = p1)).image Prod.snd) (by
      intro x
      rw [hmem x]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr
          ⟨(hmem x).mpr ⟨h1, h2, h3⟩, rfl⟩, rfl⟩⟩
      · rintro ⟨h1, hx⟩
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
        have hy' := Finset.mem_filter.mp hy
        have hyy := (hmem y).mp hy'.1
        have e : y = x := Prod.ext hy'.2 hyx
        subst e
        exact hyy)
  rw [h1]
  apply Finset.sum_congr rfl
  intro p1 hp1
  exact Finset.sum_finset_product' (f := fun p2 p3 => F p1 p2 p3)
    ((r.filter (fun x => x.1 = p1)).image Prod.snd) (S2 p1) (S3 p1) (by
      intro pr
      constructor
      · intro hpr
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hpr
        have hy' := Finset.mem_filter.mp hy
        have hyy := (hmem y).mp hy'.1
        subst hyx
        have e1 := hy'.2
        obtain ⟨_, a, b⟩ := hyy
        rw [e1] at a b
        exact ⟨a, b⟩
      · rintro ⟨h2, h3⟩
        exact Finset.mem_image.mpr ⟨(p1, pr), Finset.mem_filter.mpr
          ⟨(hmem _).mpr ⟨hp1, h2, h3⟩, rfl⟩, rfl⟩)

/-- P0069 page 53 and page 3 display 1.8, g piece, with 5.17 on page 51. The statement of the
LEAF `route1207_np_prefix_g`, PROVED from `Rough514.rough_character_interval`, the Siegel
Walfisz estimate inside one rough variable, at scale `X = 2 Y`, exponent `c1 / 2`. -/
theorem route1207_np_prefix_g_closed : type_of% @route1207_np_prefix_g := by
  intro ε hε hε8 A hA
  have hc1 : 0 < upperC1 ε := by
    unfold upperC1
    have : ε ≤ 1 / 10 ^ 8 := hε8
    norm_num at this ⊢
    linarith
  obtain ⟨C0, hC0, hmain⟩ :=
    Rough514.rough_character_interval (c := upperC1 ε / 2) (half_pos hc1) (A + 1) (by linarith)
  set θ : ℝ := 11 / 20 + ε with hθ
  have hθ1 : (11 / 20 : ℝ) ≤ θ := by rw [hθ]; linarith
  have hA1 : (0 : ℝ) ≤ A := hA.le
  set K0 : ℝ := (20 / 11 : ℝ) ^ A with hK0
  -- thresholds
  refine ⟨max (max 16 (C0 ^ 2)) (max (Real.exp (20 / 11 * max 1 K0))
    (2 * C0 * (20 / 11 : ℝ) ^ A)), ?_⟩
  intro x hx q hq hqx χ hχ t ht
  have hx16 : (16 : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxC : C0 ^ 2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp (20 / 11 * max 1 K0) ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxK : 2 * C0 * (20 / 11 : ℝ) ^ A ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx0 : 0 < x := by linarith
  set Y : ℝ := x ^ θ with hY
  have hθpos : 0 < θ := by linarith
  have hY2 : (2 : ℝ) ≤ Y := by
    have h1 : x ^ (1 / 2 : ℝ) ≤ x ^ θ :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : (4 : ℝ) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
    have h3 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hY0 : 0 < Y := by linarith
  have hYC : C0 ≤ Y := by
    have h1 : x ^ (1 / 2 : ℝ) ≤ x ^ θ :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : (C0 ^ 2) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hxC (by norm_num)
    have h3 : (C0 ^ 2) ^ (1 / 2 : ℝ) = C0 := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_sq hC0.le
    linarith
  -- logarithms
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogY : Real.log Y = θ * Real.log x := by
    rw [hY, Real.log_rpow hx0]
  have hlogX : (11 / 20 : ℝ) * Real.log x ≤ Real.log (2 * Y) := by
    rw [Real.log_mul (by norm_num) hY0.ne', hlogY]
    have : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith
  have hlogx_ge : 20 / 11 * max 1 K0 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; exact hxe
  have hLX1 : 1 ≤ Real.log (2 * Y) := by
    have : (1 : ℝ) ≤ max 1 K0 := le_max_left _ _
    nlinarith
  have hLXK : K0 ≤ Real.log (2 * Y) := by
    have : K0 ≤ max 1 K0 := le_max_right _ _
    nlinarith
  have hLX0 : 0 < Real.log (2 * Y) := by linarith
  -- the modulus hypothesis at scale X
  have hqX : (q : ℝ) ≤ Real.log (2 * Y) ^ (A + 1) := by
    have h1 : Real.log x ≤ 20 / 11 * Real.log (2 * Y) := by linarith
    have h2 : Real.log x ^ A ≤ (20 / 11 * Real.log (2 * Y)) ^ A :=
      Real.rpow_le_rpow hlogx.le h1 hA1
    rw [Real.mul_rpow (by norm_num) hLX0.le] at h2
    have h3 : (20 / 11 : ℝ) ^ A * Real.log (2 * Y) ^ A ≤
        Real.log (2 * Y) * Real.log (2 * Y) ^ A :=
      mul_le_mul_of_nonneg_right hLXK (Real.rpow_nonneg hLX0.le _)
    have h4 : Real.log (2 * Y) ^ (A + 1) = Real.log (2 * Y) ^ A * Real.log (2 * Y) :=
      Real.rpow_add_one hLX0.ne' A
    rw [h4]
    linarith
  -- the roughness cutoff
  have hzX : (2 * Y) ^ (upperC1 ε / 2) ≤ ((⌈Y ^ upperC1 ε⌉₊ : ℕ) : ℝ) := by
    have hc2 : 0 < upperC1 ε / 2 := half_pos hc1
    have h1 : (2 * Y) ^ (upperC1 ε / 2) = 2 ^ (upperC1 ε / 2) * Y ^ (upperC1 ε / 2) :=
      Real.mul_rpow (by norm_num) hY0.le
    have h2 : (2 : ℝ) ^ (upperC1 ε / 2) ≤ Y ^ (upperC1 ε / 2) :=
      Real.rpow_le_rpow (by norm_num) hY2 hc2.le
    have h3 : Y ^ (upperC1 ε / 2) * Y ^ (upperC1 ε / 2) = Y ^ upperC1 ε := by
      rw [← Real.rpow_add hY0]; congr 1; ring
    have h4 : Y ^ upperC1 ε ≤ ((⌈Y ^ upperC1 ε⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h5 : 0 ≤ Y ^ (upperC1 ε / 2) := Real.rpow_nonneg hY0.le _
    rw [h1]
    nlinarith
  -- the sum
  have hRHS : 0 ≤ max (max 16 (C0 ^ 2)) (max (Real.exp (20 / 11 * max 1 K0))
      (2 * C0 * (20 / 11 : ℝ) ^ A)) * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    have : 0 ≤ max (max (16 : ℝ) (C0 ^ 2)) (max (Real.exp (20 / 11 * max 1 K0))
      (2 * C0 * (20 / 11 : ℝ) ^ A)) := le_trans (by norm_num) (le_trans (le_max_left _ _)
        (le_max_left _ _))
    have h2 : 0 ≤ x ^ (11 / 20 + ε) := by positivity
    have h3 : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlogx.le _
    positivity
  by_cases ht0 : 0 ≤ t
  · have hfilt : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) =
        Finset.Ioc ⌊Y⌋₊ (min ⌊2 * Y⌋₊ ⌊t⌋₊) := by
      ext m
      simp only [rightInterval, Finset.mem_filter, Finset.mem_Ioc, Nat.le_min,
        Nat.le_floor_iff ht0]
      rw [← hθ, ← hY]
      tauto
    have hY1 : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hterm : ∀ m ∈ Finset.Ioc ⌊Y⌋₊ (min ⌊2 * Y⌋₊ ⌊t⌋₊),
        ((upperG ε Y m : ℝ) : ℂ) * χ (m : ZMod q) =
          ((Task308.roughIndicator m ⌈Y ^ upperC1 ε⌉₊ : ℝ) : ℂ) * χ (m : ZMod q) := by
      intro m hm
      have hm1 : 1 ≤ m := by
        have := (Finset.mem_Ioc.mp hm).1
        omega
      unfold upperG
      rw [route1207_upperRough_eq_rough m hm1]
    rw [hfilt, Finset.sum_congr rfl hterm]
    have hb : (((min ⌊2 * Y⌋₊ ⌊t⌋₊ : ℕ)) : ℝ) ≤ 2 * Y :=
      (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by linarith))
    have hmain' := hmain (2 * Y) (le_trans hYC (by linarith)) q hq hqX χ hχ ⌈Y ^ upperC1 ε⌉₊ hzX
      ⌊Y⌋₊ (min ⌊2 * Y⌋₊ ⌊t⌋₊) hY1 hb
    refine hmain'.trans ?_
    have hbnn : (0 : ℝ) ≤ ((min ⌊2 * Y⌋₊ ⌊t⌋₊ : ℕ) : ℝ) := Nat.cast_nonneg _
    have hL1 : Real.log (2 * Y) ^ (-(A + 1)) ≤ Real.log (2 * Y) ^ (-A) :=
      Real.rpow_le_rpow_of_exponent_le hLX1 (by linarith)
    have hL2 : Real.log (2 * Y) ^ (-A) ≤ ((11 / 20 : ℝ) * Real.log x) ^ (-A) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlogX (by linarith)
    have hL3 : ((11 / 20 : ℝ) * Real.log x) ^ (-A) =
        (11 / 20 : ℝ) ^ (-A) * Real.log x ^ (-A) := Real.mul_rpow (by norm_num) hlogx.le
    have hL4 : (11 / 20 : ℝ) ^ (-A) = (20 / 11 : ℝ) ^ A := by
      rw [show (11 / 20 : ℝ) = (20 / 11 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num), neg_neg]
    have hLx : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlogx.le _
    have hK00 : 0 ≤ (20 / 11 : ℝ) ^ A := Real.rpow_nonneg (by norm_num) _
    have hLXn : 0 ≤ Real.log (2 * Y) ^ (-(A + 1)) := Real.rpow_nonneg hLX0.le _
    calc C0 * ((min ⌊2 * Y⌋₊ ⌊t⌋₊ : ℕ) : ℝ) * Real.log (2 * Y) ^ (-(A + 1))
        ≤ C0 * (2 * Y) * ((20 / 11 : ℝ) ^ A * Real.log x ^ (-A)) := by
          rw [← hL4, ← hL3]
          have h1 : Real.log (2 * Y) ^ (-(A + 1)) ≤ ((11 / 20 : ℝ) * Real.log x) ^ (-A) :=
            hL1.trans hL2
          have h2 : C0 * ((min ⌊2 * Y⌋₊ ⌊t⌋₊ : ℕ) : ℝ) ≤ C0 * (2 * Y) :=
            mul_le_mul_of_nonneg_left hb hC0.le
          exact mul_le_mul h2 h1 hLXn (by positivity)
      _ = (2 * C0 * (20 / 11 : ℝ) ^ A) * Y * Real.log x ^ (-A) := by ring
      _ ≤ _ := by
          have hK : 2 * C0 * (20 / 11 : ℝ) ^ A ≤ max (max 16 (C0 ^ 2))
              (max (Real.exp (20 / 11 * max 1 K0)) (2 * C0 * (20 / 11 : ℝ) ^ A)) :=
            le_trans (le_max_right _ _) (le_max_right _ _)
          have hYnn : 0 ≤ Y := hY0.le
          have : (2 * C0 * (20 / 11 : ℝ) ^ A) * Y ≤ max (max 16 (C0 ^ 2))
              (max (Real.exp (20 / 11 * max 1 K0)) (2 * C0 * (20 / 11 : ℝ) ^ A)) * Y :=
            mul_le_mul_of_nonneg_right hK hYnn
          exact mul_le_mul_of_nonneg_right this hLx
  · push_neg at ht0
    have hempty : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro m _
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    rw [hempty, Finset.sum_empty, norm_zero]
    exact hRHS

set_option maxHeartbeats 1600000 in
/-- P0069 page 53 and page 3 display 1.8, h piece, with 5.17 on page 51. The statement of the
LEAF `route1207_np_prefix_h`, PROVED from `Rough514.rough_family_character_sum`, the Siegel
Walfisz estimate summed over the outer primes `p1`, at scale `X = 2 Y`, exponent `c1 / 2`, error
exponent `A + 2`. The sum of `1 / p1` is bounded crudely by `1 + log Y`, and the lost power of
`log` is absorbed by the extra `+ 1` in the exponent. -/
theorem route1207_np_prefix_h_closed : type_of% @route1207_np_prefix_h := by
  intro ε hε hε8 A hA
  have hc1 : 0 < upperC1 ε := by
    unfold upperC1
    have : ε ≤ 1 / 10 ^ 8 := hε8
    norm_num at this ⊢
    linarith
  have hc41 : upperC4 ε ≤ 1 := by
    unfold upperC4
    have : 0 < ε := hε
    norm_num
    linarith
  obtain ⟨C0, hC0, hmain⟩ :=
    Rough514.rough_family_character_sum (c := upperC1 ε / 2) (half_pos hc1) (A + 2)
      (by linarith)
  set θ : ℝ := 11 / 20 + ε with hθ
  have hθ1 : (11 / 20 : ℝ) ≤ θ := by rw [hθ]; linarith
  have hA1 : (0 : ℝ) ≤ A := hA.le
  set K0 : ℝ := (20 / 11 : ℝ) ^ A with hK0
  refine ⟨max (max 16 (C0 ^ 2)) (max (Real.exp (20 / 11 * max 1 K0))
    (4 * C0 * (20 / 11 : ℝ) ^ A)), ?_⟩
  intro x hx q hq hqx χ hχ t ht
  have hx16 : (16 : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxC : C0 ^ 2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp (20 / 11 * max 1 K0) ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx0 : 0 < x := by linarith
  set Y : ℝ := x ^ θ with hY
  have hθpos : 0 < θ := by linarith
  have hY2 : (2 : ℝ) ≤ Y := by
    have h1 : x ^ (1 / 2 : ℝ) ≤ x ^ θ :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : (4 : ℝ) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
    have h3 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hY0 : 0 < Y := by linarith
  have hYC : C0 ≤ Y := by
    have h1 : x ^ (1 / 2 : ℝ) ≤ x ^ θ :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : (C0 ^ 2) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hxC (by norm_num)
    have h3 : (C0 ^ 2) ^ (1 / 2 : ℝ) = C0 := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_sq hC0.le
    linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogY : Real.log Y = θ * Real.log x := by
    rw [hY, Real.log_rpow hx0]
  have hlogX : (11 / 20 : ℝ) * Real.log x ≤ Real.log (2 * Y) := by
    rw [Real.log_mul (by norm_num) hY0.ne', hlogY]
    have : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith
  have hlogx_ge : 20 / 11 * max 1 K0 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; exact hxe
  have hLX1 : 1 ≤ Real.log (2 * Y) := by
    have : (1 : ℝ) ≤ max 1 K0 := le_max_left _ _
    nlinarith
  have hLXK : K0 ≤ Real.log (2 * Y) := by
    have : K0 ≤ max 1 K0 := le_max_right _ _
    nlinarith
  have hLX0 : 0 < Real.log (2 * Y) := by linarith
  have hlogYX : Real.log Y ≤ Real.log (2 * Y) :=
    Real.log_le_log hY0 (by linarith)
  have hqX : (q : ℝ) ≤ Real.log (2 * Y) ^ (A + 2) := by
    have h1 : Real.log x ≤ 20 / 11 * Real.log (2 * Y) := by linarith
    have h2 : Real.log x ^ A ≤ (20 / 11 * Real.log (2 * Y)) ^ A :=
      Real.rpow_le_rpow hlogx.le h1 hA1
    rw [Real.mul_rpow (by norm_num) hLX0.le] at h2
    have h3 : (20 / 11 : ℝ) ^ A * Real.log (2 * Y) ^ A ≤
        (Real.log (2 * Y) * Real.log (2 * Y)) * Real.log (2 * Y) ^ A := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hLX0.le _)
      nlinarith
    have h4 : Real.log (2 * Y) ^ (A + 2) = Real.log (2 * Y) ^ A * (Real.log (2 * Y) *
        Real.log (2 * Y)) := by
      rw [Real.rpow_add hLX0]; norm_num [sq]
    rw [h4]
    nlinarith [Real.rpow_nonneg hLX0.le A]
  have hzX : (2 * Y) ^ (upperC1 ε / 2) ≤ ((⌈Y ^ upperC1 ε⌉₊ : ℕ) : ℝ) := by
    have hc2 : 0 < upperC1 ε / 2 := half_pos hc1
    have h1 : (2 * Y) ^ (upperC1 ε / 2) = 2 ^ (upperC1 ε / 2) * Y ^ (upperC1 ε / 2) :=
      Real.mul_rpow (by norm_num) hY0.le
    have h2 : (2 : ℝ) ^ (upperC1 ε / 2) ≤ Y ^ (upperC1 ε / 2) :=
      Real.rpow_le_rpow (by norm_num) hY2 hc2.le
    have h3 : Y ^ (upperC1 ε / 2) * Y ^ (upperC1 ε / 2) = Y ^ upperC1 ε := by
      rw [← Real.rpow_add hY0]; congr 1; ring
    have h4 : Y ^ upperC1 ε ≤ ((⌈Y ^ upperC1 ε⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h5 : 0 ≤ Y ^ (upperC1 ε / 2) := Real.rpow_nonneg hY0.le _
    rw [h1]
    nlinarith
  have hRHS : 0 ≤ max (max 16 (C0 ^ 2)) (max (Real.exp (20 / 11 * max 1 K0))
      (4 * C0 * (20 / 11 : ℝ) ^ A)) * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    have : 0 ≤ max (max (16 : ℝ) (C0 ^ 2)) (max (Real.exp (20 / 11 * max 1 K0))
      (4 * C0 * (20 / 11 : ℝ) ^ A)) := le_trans (by norm_num) (le_trans (le_max_left _ _)
        (le_max_left _ _))
    have h2 : 0 ≤ x ^ (11 / 20 + ε) := by positivity
    have h3 : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlogx.le _
    positivity
  by_cases ht0 : 0 ≤ t
  · have hfilt : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) =
        Finset.Ioc ⌊Y⌋₊ (min ⌊2 * Y⌋₊ ⌊t⌋₊) := by
      ext m
      simp only [rightInterval, Finset.mem_filter, Finset.mem_Ioc, Nat.le_min,
        Nat.le_floor_iff ht0]
      rw [← hθ, ← hY]
      tauto
    have hY1 : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by norm_num; linarith)
    -- the outer prime family
    set I : Finset ℕ := (Finset.range (⌊Y⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε) with hI
    have hY4 : Y ^ upperC4 ε ≤ Y :=
      Real.rpow_le_self_of_one_le (by linarith) hc41
    have hterm : ∀ m ∈ Finset.Ioc ⌊Y⌋₊ (min ⌊2 * Y⌋₊ ⌊t⌋₊),
        ((upperH ε Y m : ℝ) : ℂ) * χ (m : ZMod q) =
          (((∑ i ∈ I, if i ∣ m then Task308.roughIndicator (m / i) ⌈Y ^ upperC1 ε⌉₊ else 0 : ℝ)
            : ℝ) : ℂ) * χ (m : ZMod q) := by
      intro m hm
      have hm1 : 1 ≤ m := by
        have := (Finset.mem_Ioc.mp hm).1
        omega
      congr 2
      unfold upperH
      rw [← Finset.sum_filter]
      have hset : I.filter (fun i => i ∣ m) = m.primeFactors.filter
          (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε) := by
        ext i
        simp only [hI, Finset.mem_filter, Finset.mem_range, Nat.mem_primeFactors]
        constructor
        · rintro ⟨⟨_, hp, h1, h2⟩, hdvd⟩
          exact ⟨⟨hp, hdvd, by omega⟩, h1, h2⟩
        · rintro ⟨⟨hp, hdvd, _⟩, h1, h2⟩
          refine ⟨⟨?_, hp, h1, h2⟩, hdvd⟩
          have : (i : ℝ) ≤ Y := (le_of_lt h2).trans hY4
          have : i ≤ ⌊Y⌋₊ := Nat.le_floor this
          omega
      rw [hset]
      apply Finset.sum_congr rfl
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).1
      have hpm := Nat.mem_primeFactors.mp hp'
      have hdiv : 1 ≤ m / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpm.2.1) hpm.1.pos
      exact route1207_upperRough_eq_rough (m / p) hdiv _
    rw [hfilt, Finset.sum_congr rfl hterm]
    have hb : (((min ⌊2 * Y⌋₊ ⌊t⌋₊ : ℕ)) : ℝ) ≤ 2 * Y :=
      (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by linarith))
    have hIb : ∀ i ∈ I, 1 ≤ (fun j : ℕ => j) i ∧ (fun j : ℕ => j) i ≤ ⌊Y⌋₊ ∧
        (2 * Y) ^ (upperC1 ε / 2) ≤ (((fun _ : ℕ => ⌈Y ^ upperC1 ε⌉₊) i : ℕ) : ℝ) := by
      intro i hi
      simp only [hI, Finset.mem_filter, Finset.mem_range] at hi
      exact ⟨hi.2.1.one_lt.le, by show i ≤ ⌊Y⌋₊; omega, hzX⟩
    have hM : ∑ i ∈ I, (1 : ℝ) / ((fun j : ℕ => j) i : ℕ) ≤ 1 + Real.log Y := by
      have h1 := route1207_inv_sum_le I ⌊Y⌋₊ (fun p hp => by
        simp only [hI, Finset.mem_filter, Finset.mem_range] at hp
        exact ⟨hp.2.1.one_lt.le, by omega⟩)
      have h2 : Real.log (⌊Y⌋₊ : ℝ) ≤ Real.log Y :=
        Real.log_le_log (by exact_mod_cast hY1) (Nat.floor_le hY0.le)
      simpa using h1.trans (by linarith)
    have hmain' := hmain (2 * Y) (le_trans hYC (by linarith)) q hq hqX χ hχ I
      (fun j : ℕ => j) (fun _ : ℕ => ⌈Y ^ upperC1 ε⌉₊) ⌊Y⌋₊ (min ⌊2 * Y⌋₊ ⌊t⌋₊)
      (1 + Real.log Y) hIb hb hM
    refine hmain'.trans ?_
    have hL1 : Real.log (2 * Y) ^ (-(A + 1)) ≤ Real.log (2 * Y) ^ (-A) :=
      Real.rpow_le_rpow_of_exponent_le hLX1 (by linarith)
    have hL2 : Real.log (2 * Y) ^ (-A) ≤ ((11 / 20 : ℝ) * Real.log x) ^ (-A) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlogX (by linarith)
    have hL3 : ((11 / 20 : ℝ) * Real.log x) ^ (-A) =
        (11 / 20 : ℝ) ^ (-A) * Real.log x ^ (-A) := Real.mul_rpow (by norm_num) hlogx.le
    have hL4 : (11 / 20 : ℝ) ^ (-A) = (20 / 11 : ℝ) ^ A := by
      rw [show (11 / 20 : ℝ) = (20 / 11 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num), neg_neg]
    have hLx : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlogx.le _
    have hK00 : 0 ≤ (20 / 11 : ℝ) ^ A := Real.rpow_nonneg (by norm_num) _
    have hLXn : 0 ≤ Real.log (2 * Y) ^ (-(A + 1)) := Real.rpow_nonneg hLX0.le _
    -- (1 + log Y) * logX^(-(A+2)) <= 2 * logX^(-(A+1))
    have hpow : Real.log (2 * Y) ^ (-(A + 2)) * Real.log (2 * Y) =
        Real.log (2 * Y) ^ (-(A + 1)) := by
      rw [← Real.rpow_add_one hLX0.ne']; congr 1; ring
    have hpowpos : 0 ≤ Real.log (2 * Y) ^ (-(A + 2)) := Real.rpow_nonneg hLX0.le _
    have hMl : (1 + Real.log Y) * Real.log (2 * Y) ^ (-(A + 2)) ≤
        2 * Real.log (2 * Y) ^ (-(A + 1)) := by
      rw [← hpow]
      have : 1 + Real.log Y ≤ 2 * Real.log (2 * Y) := by linarith
      calc (1 + Real.log Y) * Real.log (2 * Y) ^ (-(A + 2))
          ≤ (2 * Real.log (2 * Y)) * Real.log (2 * Y) ^ (-(A + 2)) :=
            mul_le_mul_of_nonneg_right this hpowpos
        _ = 2 * (Real.log (2 * Y) ^ (-(A + 2)) * Real.log (2 * Y)) := by ring
        _ ≤ _ := by rw [hpow]
    have hLpow : Real.log (2 * Y) ^ (-(A + 1)) ≤ (20 / 11 : ℝ) ^ A * Real.log x ^ (-A) := by
      rw [← hL4, ← hL3]; exact hL1.trans hL2
    have hbnn : (0 : ℝ) ≤ ((min ⌊2 * Y⌋₊ ⌊t⌋₊ : ℕ) : ℝ) := Nat.cast_nonneg _
    calc C0 * (1 + Real.log Y) * ((min ⌊2 * Y⌋₊ ⌊t⌋₊ : ℕ) : ℝ) *
          Real.log (2 * Y) ^ (-(A + 2))
        = C0 * ((min ⌊2 * Y⌋₊ ⌊t⌋₊ : ℕ) : ℝ) *
            ((1 + Real.log Y) * Real.log (2 * Y) ^ (-(A + 2))) := by ring
      _ ≤ C0 * (2 * Y) * (2 * ((20 / 11 : ℝ) ^ A * Real.log x ^ (-A))) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hb hC0.le
          · linarith
          · exact mul_nonneg (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ Y by linarith)])
              hpowpos
          · exact mul_nonneg hC0.le (by linarith)
      _ = (4 * C0 * (20 / 11 : ℝ) ^ A) * Y * Real.log x ^ (-A) := by ring
      _ ≤ _ := by
          have hK : 4 * C0 * (20 / 11 : ℝ) ^ A ≤ max (max 16 (C0 ^ 2))
              (max (Real.exp (20 / 11 * max 1 K0)) (4 * C0 * (20 / 11 : ℝ) ^ A)) :=
            le_trans (le_max_right _ _) (le_max_right _ _)
          have : (4 * C0 * (20 / 11 : ℝ) ^ A) * Y ≤ max (max 16 (C0 ^ 2))
              (max (Real.exp (20 / 11 * max 1 K0)) (4 * C0 * (20 / 11 : ℝ) ^ A)) * Y :=
            mul_le_mul_of_nonneg_right hK hY0.le
          exact mul_le_mul_of_nonneg_right this hLx
  · push_neg at ht0
    have hempty : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro m _
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    rw [hempty, Finset.sum_empty, norm_zero]
    exact hRHS

set_option maxHeartbeats 1600000 in
/-- P0069 page 53 and page 3 display 1.8, j piece, with 5.17 on page 51. The statement of the
LEAF `route1207_np_prefix_j`, PROVED from `Rough514.rough_family_character_sum`, the Siegel
Walfisz estimate summed over the outer prime pairs `p2 < p1`, at scale `X = 2 Y`, exponent `c1 / 2`, error
exponent `A + 3`. The sum of `1 / (p1 p2)` is bounded crudely by `(1 + log Y)^2`, and the lost
powers of `log` are absorbed by the extra `+ 2` in the exponent. -/
theorem route1207_np_prefix_j_closed : type_of% @route1207_np_prefix_j := by
  intro ε hε hε8 A hA
  have hc1 : 0 < upperC1 ε := by
    unfold upperC1
    have : ε ≤ 1 / 10 ^ 8 := hε8
    norm_num at this ⊢
    linarith
  have hc41 : upperC4 ε ≤ 1 := by
    unfold upperC4
    have : 0 < ε := hε
    norm_num
    linarith
  obtain ⟨C0, hC0, hmain⟩ :=
    Rough514.rough_family_character_sum (c := upperC1 ε / 2) (half_pos hc1) (A + 3)
      (by linarith)
  set θ : ℝ := 11 / 20 + ε with hθ
  have hθ1 : (11 / 20 : ℝ) ≤ θ := by rw [hθ]; linarith
  have hA1 : (0 : ℝ) ≤ A := hA.le
  set K0 : ℝ := (20 / 11 : ℝ) ^ A with hK0
  refine ⟨max (max 16 (C0 ^ 2)) (max (Real.exp (20 / 11 * max 1 K0))
    (8 * C0 * (20 / 11 : ℝ) ^ A)), ?_⟩
  intro x hx q hq hqx χ hχ t ht
  have hx16 : (16 : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxC : C0 ^ 2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp (20 / 11 * max 1 K0) ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx0 : 0 < x := by linarith
  set Y : ℝ := x ^ θ with hY
  have hθpos : 0 < θ := by linarith
  have hY2 : (2 : ℝ) ≤ Y := by
    have h1 : x ^ (1 / 2 : ℝ) ≤ x ^ θ :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : (4 : ℝ) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
    have h3 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hY0 : 0 < Y := by linarith
  have hYC : C0 ≤ Y := by
    have h1 : x ^ (1 / 2 : ℝ) ≤ x ^ θ :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : (C0 ^ 2) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hxC (by norm_num)
    have h3 : (C0 ^ 2) ^ (1 / 2 : ℝ) = C0 := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_sq hC0.le
    linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogY : Real.log Y = θ * Real.log x := by
    rw [hY, Real.log_rpow hx0]
  have hlogX : (11 / 20 : ℝ) * Real.log x ≤ Real.log (2 * Y) := by
    rw [Real.log_mul (by norm_num) hY0.ne', hlogY]
    have : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith
  have hlogx_ge : 20 / 11 * max 1 K0 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; exact hxe
  have hLX1 : 1 ≤ Real.log (2 * Y) := by
    have : (1 : ℝ) ≤ max 1 K0 := le_max_left _ _
    nlinarith
  have hLXK : K0 ≤ Real.log (2 * Y) := by
    have : K0 ≤ max 1 K0 := le_max_right _ _
    nlinarith
  have hLX0 : 0 < Real.log (2 * Y) := by linarith
  have hlogYX : Real.log Y ≤ Real.log (2 * Y) :=
    Real.log_le_log hY0 (by linarith)
  have hqX : (q : ℝ) ≤ Real.log (2 * Y) ^ (A + 3) := by
    have h1 : Real.log x ≤ 20 / 11 * Real.log (2 * Y) := by linarith
    have h2 : Real.log x ^ A ≤ (20 / 11 * Real.log (2 * Y)) ^ A :=
      Real.rpow_le_rpow hlogx.le h1 hA1
    rw [Real.mul_rpow (by norm_num) hLX0.le] at h2
    have h3 : (20 / 11 : ℝ) ^ A * Real.log (2 * Y) ^ A ≤
        (Real.log (2 * Y) * Real.log (2 * Y) * Real.log (2 * Y)) * Real.log (2 * Y) ^ A := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hLX0.le _)
      nlinarith
    have h4 : Real.log (2 * Y) ^ (A + 3) = Real.log (2 * Y) ^ A * (Real.log (2 * Y) *
        Real.log (2 * Y) * Real.log (2 * Y)) := by
      rw [Real.rpow_add hLX0]; norm_num [pow_succ]
    rw [h4]
    nlinarith [Real.rpow_nonneg hLX0.le A]
  have hzX : (2 * Y) ^ (upperC1 ε / 2) ≤ ((⌈Y ^ upperC1 ε⌉₊ : ℕ) : ℝ) := by
    have hc2 : 0 < upperC1 ε / 2 := half_pos hc1
    have h1 : (2 * Y) ^ (upperC1 ε / 2) = 2 ^ (upperC1 ε / 2) * Y ^ (upperC1 ε / 2) :=
      Real.mul_rpow (by norm_num) hY0.le
    have h2 : (2 : ℝ) ^ (upperC1 ε / 2) ≤ Y ^ (upperC1 ε / 2) :=
      Real.rpow_le_rpow (by norm_num) hY2 hc2.le
    have h3 : Y ^ (upperC1 ε / 2) * Y ^ (upperC1 ε / 2) = Y ^ upperC1 ε := by
      rw [← Real.rpow_add hY0]; congr 1; ring
    have h4 : Y ^ upperC1 ε ≤ ((⌈Y ^ upperC1 ε⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h5 : 0 ≤ Y ^ (upperC1 ε / 2) := Real.rpow_nonneg hY0.le _
    rw [h1]
    nlinarith
  have hRHS : 0 ≤ max (max 16 (C0 ^ 2)) (max (Real.exp (20 / 11 * max 1 K0))
      (8 * C0 * (20 / 11 : ℝ) ^ A)) * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    have : 0 ≤ max (max (16 : ℝ) (C0 ^ 2)) (max (Real.exp (20 / 11 * max 1 K0))
      (8 * C0 * (20 / 11 : ℝ) ^ A)) := le_trans (by norm_num) (le_trans (le_max_left _ _)
        (le_max_left _ _))
    have h2 : 0 ≤ x ^ (11 / 20 + ε) := by positivity
    have h3 : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlogx.le _
    positivity
  by_cases ht0 : 0 ≤ t
  · have hfilt : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) =
        Finset.Ioc ⌊Y⌋₊ (min ⌊2 * Y⌋₊ ⌊t⌋₊) := by
      ext m
      simp only [rightInterval, Finset.mem_filter, Finset.mem_Ioc, Nat.le_min,
        Nat.le_floor_iff ht0]
      rw [← hθ, ← hY]
      tauto
    have hY1 : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by norm_num; linarith)
    -- the outer prime pair family
    set N : ℕ := ⌊Y⌋₊ with hN
    set I : Finset (ℕ × ℕ) := ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter
      (fun pr : ℕ × ℕ => pr.1.Prime ∧ pr.2.Prime ∧ Y ^ upperC1 ε ≤ (pr.2 : ℝ) ∧
        pr.2 < pr.1 ∧ (pr.1 : ℝ) < Y ^ upperC4 ε) with hI
    have hY4 : Y ^ upperC4 ε ≤ Y :=
      Real.rpow_le_self_of_one_le (by linarith) hc41
    have hc4h : upperC4 ε ≤ 1 / 2 := by
      unfold upperC4
      have : 0 < ε := hε
      norm_num
      linarith
    have hY44 : Y ^ upperC4 ε * Y ^ upperC4 ε ≤ Y := by
      rw [← Real.rpow_add hY0]
      calc Y ^ (upperC4 ε + upperC4 ε) ≤ Y ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hc4h])
        _ = Y := Real.rpow_one Y
    have hterm : ∀ m ∈ Finset.Ioc ⌊Y⌋₊ (min ⌊2 * Y⌋₊ ⌊t⌋₊),
        ((upperJ ε Y m : ℝ) : ℂ) * χ (m : ZMod q) =
          (((∑ i ∈ I, if i.1 * i.2 ∣ m then
              Task308.roughIndicator (m / (i.1 * i.2)) ⌈Y ^ upperC1 ε⌉₊ else 0 : ℝ)
            : ℝ) : ℂ) * χ (m : ZMod q) := by
      intro m hm
      have hm1 : 1 ≤ m := by
        have := (Finset.mem_Ioc.mp hm).1
        omega
      congr 2
      unfold upperJ
      rw [← Finset.sum_filter]
      have hmem : ∀ pr : ℕ × ℕ, pr ∈ I.filter (fun i => i.1 * i.2 ∣ m) ↔
          pr.1 ∈ m.primeFactors.filter
            (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε) ∧
          pr.2 ∈ (m / pr.1 : ℕ).primeFactors.filter
            (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (pr.1 : ℝ)) := by
        rintro ⟨p1, p2⟩
        simp only [hI, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Nat.mem_primeFactors]
        constructor
        · rintro ⟨⟨_, hp1, hp2, h1, h12, h2⟩, hdvd⟩
          have hd1 : p1 ∣ m := Dvd.dvd.trans (Dvd.intro _ rfl) hdvd
          have hdiv : p2 ∣ m / p1 := Nat.dvd_div_of_mul_dvd hdvd
          have hdpos : m / p1 ≠ 0 := by
            have : 1 ≤ m / p1 := Nat.div_pos (Nat.le_of_dvd (by omega) hd1) hp1.pos
            omega
          exact ⟨⟨⟨hp1, hd1, by omega⟩, (by
            have : (p1 : ℝ) ≥ 0 := Nat.cast_nonneg _
            exact ⟨le_trans h1 (by exact_mod_cast h12.le), h2⟩ : _ ∧ _)⟩,
            ⟨⟨hp2, hdiv, hdpos⟩, h1, by exact_mod_cast h12⟩⟩
        · rintro ⟨⟨⟨hp1, hd1, _⟩, hc1', hc2'⟩, ⟨hp2, hdiv, _⟩, h1, h12⟩
          have hdvd : p1 * p2 ∣ m := Nat.mul_dvd_of_dvd_div hd1 hdiv
          have h12' : p2 < p1 := by exact_mod_cast h12
          have hp1N : p1 ≤ N := by
            have : (p1 : ℝ) ≤ Y := (le_of_lt hc2').trans hY4
            exact Nat.le_floor this
          exact ⟨⟨⟨by omega, by omega⟩, hp1, hp2, h1, h12', hc2'⟩, hdvd⟩
      rw [← Finset.sum_finset_product' (I.filter (fun i => i.1 * i.2 ∣ m))
        (m.primeFactors.filter
          (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε))
        (fun p1 => (m / p1 : ℕ).primeFactors.filter
          (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ))) hmem
        (f := fun p1 p2 => upperRough (m / p1 / p2 : ℕ) (Y ^ upperC1 ε))]
      apply Finset.sum_congr rfl
      intro pr hpr
      have hpr' := (Finset.mem_filter.mp hpr).2
      have hdv : 1 ≤ m / (pr.1 * pr.2) :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hpr') (by
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp hpr).1).2
          obtain ⟨hp1', hp2', _⟩ := this
          exact Nat.mul_pos hp1'.pos hp2'.pos)
      rw [Nat.div_div_eq_div_mul]
      exact route1207_upperRough_eq_rough _ hdv _
    rw [hfilt, Finset.sum_congr rfl hterm]
    have hb : (((min ⌊2 * Y⌋₊ ⌊t⌋₊ : ℕ)) : ℝ) ≤ 2 * Y :=
      (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by linarith))
    have hIb : ∀ i ∈ I, 1 ≤ (fun pr : ℕ × ℕ => pr.1 * pr.2) i ∧
        (fun pr : ℕ × ℕ => pr.1 * pr.2) i ≤ ⌊Y⌋₊ ∧
        (2 * Y) ^ (upperC1 ε / 2) ≤ (((fun _ : ℕ × ℕ => ⌈Y ^ upperC1 ε⌉₊) i : ℕ) : ℝ) := by
      intro i hi
      simp only [hI, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hi
      obtain ⟨_, hp1, hp2, h1, h12, h2⟩ := hi
      refine ⟨Nat.mul_pos hp1.pos hp2.pos, ?_, hzX⟩
      show i.1 * i.2 ≤ ⌊Y⌋₊
      apply Nat.le_floor
      push_cast
      have h2' : (i.2 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast h12.le
      have hi1 : (i.1 : ℝ) ≤ Y ^ upperC4 ε := h2.le
      have hi2 : (i.2 : ℝ) ≤ Y ^ upperC4 ε := h2'.trans hi1
      calc (i.1 : ℝ) * i.2 ≤ Y ^ upperC4 ε * Y ^ upperC4 ε :=
            mul_le_mul hi1 hi2 (Nat.cast_nonneg _) (Real.rpow_nonneg hY0.le _)
        _ ≤ Y := hY44
    have hM : ∑ i ∈ I, (1 : ℝ) / (((fun pr : ℕ × ℕ => pr.1 * pr.2) i : ℕ) : ℝ) ≤
        (1 + Real.log Y) ^ 2 := by
      have hJ : ∀ p ∈ Finset.Icc 1 N, 1 ≤ p ∧ p ≤ N := fun p hp => Finset.mem_Icc.mp hp
      have h1 := route1207_inv_sum_le (Finset.Icc 1 N) N hJ
      have h2 : Real.log (N : ℝ) ≤ Real.log Y :=
        Real.log_le_log (by exact_mod_cast hY1) (Nat.floor_le hY0.le)
      have h3 : ∑ i ∈ I, (1 : ℝ) / (((fun pr : ℕ × ℕ => pr.1 * pr.2) i : ℕ) : ℝ) ≤
          ∑ i ∈ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N), (1 : ℝ) / ((i.1 * i.2 : ℕ) : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          simp only [hI, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hi
          simp only [Finset.mem_product, Finset.mem_Icc]
          obtain ⟨⟨h1, h2⟩, hp1, hp2, _, _, _⟩ := hi
          exact ⟨⟨hp1.one_lt.le, by omega⟩, ⟨hp2.one_lt.le, by omega⟩⟩
        · intro i _ _; positivity
      have h4 : ∑ i ∈ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N), (1 : ℝ) / ((i.1 * i.2 : ℕ) : ℝ) =
          (∑ p ∈ Finset.Icc 1 N, (1 : ℝ) / p) * (∑ p ∈ Finset.Icc 1 N, (1 : ℝ) / p) := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        apply Finset.sum_congr rfl
        intro i _
        push_cast
        rw [one_div_mul_one_div]
      have h5 : 0 ≤ ∑ p ∈ Finset.Icc 1 N, (1 : ℝ) / p := Finset.sum_nonneg (fun p _ => by positivity)
      have h6 : ∑ p ∈ Finset.Icc 1 N, (1 : ℝ) / p ≤ 1 + Real.log Y := by
        have := route1207_inv_sum_le (Finset.Icc 1 N) N hJ
        linarith
      calc _ ≤ _ := h3
        _ = _ := h4
        _ ≤ (1 + Real.log Y) * (1 + Real.log Y) := mul_le_mul h6 h6 h5 (by linarith [Real.log_nonneg (show (1:ℝ) ≤ Y by linarith)])
        _ = (1 + Real.log Y) ^ 2 := by ring
    have hmain' := hmain (2 * Y) (le_trans hYC (by linarith)) q hq hqX χ hχ I
      (fun pr : ℕ × ℕ => pr.1 * pr.2) (fun _ : ℕ × ℕ => ⌈Y ^ upperC1 ε⌉₊) ⌊Y⌋₊
      (min ⌊2 * Y⌋₊ ⌊t⌋₊) ((1 + Real.log Y) ^ 2) hIb hb hM
    refine hmain'.trans ?_
    have hL1 : Real.log (2 * Y) ^ (-(A + 1)) ≤ Real.log (2 * Y) ^ (-A) :=
      Real.rpow_le_rpow_of_exponent_le hLX1 (by linarith)
    have hL2 : Real.log (2 * Y) ^ (-A) ≤ ((11 / 20 : ℝ) * Real.log x) ^ (-A) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlogX (by linarith)
    have hL3 : ((11 / 20 : ℝ) * Real.log x) ^ (-A) =
        (11 / 20 : ℝ) ^ (-A) * Real.log x ^ (-A) := Real.mul_rpow (by norm_num) hlogx.le
    have hL4 : (11 / 20 : ℝ) ^ (-A) = (20 / 11 : ℝ) ^ A := by
      rw [show (11 / 20 : ℝ) = (20 / 11 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num), neg_neg]
    have hLx : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlogx.le _
    have hK00 : 0 ≤ (20 / 11 : ℝ) ^ A := Real.rpow_nonneg (by norm_num) _
    have hLXn : 0 ≤ Real.log (2 * Y) ^ (-(A + 1)) := Real.rpow_nonneg hLX0.le _
    have hpow : Real.log (2 * Y) ^ (-(A + 3)) * (Real.log (2 * Y) * Real.log (2 * Y)) =
        Real.log (2 * Y) ^ (-(A + 1)) := by
      have e : Real.log (2 * Y) * Real.log (2 * Y) = Real.log (2 * Y) ^ (2 : ℝ) := by
        rw [Real.rpow_two]; ring
      rw [e, ← Real.rpow_add hLX0]; congr 1; ring
    have hpowpos : 0 ≤ Real.log (2 * Y) ^ (-(A + 3)) := Real.rpow_nonneg hLX0.le _
    have hMl : (1 + Real.log Y) ^ 2 * Real.log (2 * Y) ^ (-(A + 3)) ≤
        4 * Real.log (2 * Y) ^ (-(A + 1)) := by
      rw [← hpow]
      have h1 : 1 + Real.log Y ≤ 2 * Real.log (2 * Y) := by linarith
      have h0 : 0 ≤ 1 + Real.log Y := by
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ Y by linarith)]
      have : (1 + Real.log Y) ^ 2 ≤ 4 * (Real.log (2 * Y) * Real.log (2 * Y)) := by
        nlinarith
      calc (1 + Real.log Y) ^ 2 * Real.log (2 * Y) ^ (-(A + 3))
          ≤ (4 * (Real.log (2 * Y) * Real.log (2 * Y))) * Real.log (2 * Y) ^ (-(A + 3)) :=
            mul_le_mul_of_nonneg_right this hpowpos
        _ = _ := by ring
    have hLpow : Real.log (2 * Y) ^ (-(A + 1)) ≤ (20 / 11 : ℝ) ^ A * Real.log x ^ (-A) := by
      rw [← hL4, ← hL3]; exact hL1.trans hL2
    calc C0 * (1 + Real.log Y) ^ 2 * ((min ⌊2 * Y⌋₊ ⌊t⌋₊ : ℕ) : ℝ) *
          Real.log (2 * Y) ^ (-(A + 3))
        = C0 * ((min ⌊2 * Y⌋₊ ⌊t⌋₊ : ℕ) : ℝ) *
            ((1 + Real.log Y) ^ 2 * Real.log (2 * Y) ^ (-(A + 3))) := by ring
      _ ≤ C0 * (2 * Y) * (4 * ((20 / 11 : ℝ) ^ A * Real.log x ^ (-A))) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hb hC0.le
          · linarith
          · exact mul_nonneg (sq_nonneg _) hpowpos
          · exact mul_nonneg hC0.le (by linarith)
      _ = (8 * C0 * (20 / 11 : ℝ) ^ A) * Y * Real.log x ^ (-A) := by ring
      _ ≤ _ := by
          have hK : 8 * C0 * (20 / 11 : ℝ) ^ A ≤ max (max 16 (C0 ^ 2))
              (max (Real.exp (20 / 11 * max 1 K0)) (8 * C0 * (20 / 11 : ℝ) ^ A)) :=
            le_trans (le_max_right _ _) (le_max_right _ _)
          have : (8 * C0 * (20 / 11 : ℝ) ^ A) * Y ≤ max (max 16 (C0 ^ 2))
              (max (Real.exp (20 / 11 * max 1 K0)) (8 * C0 * (20 / 11 : ℝ) ^ A)) * Y :=
            mul_le_mul_of_nonneg_right hK hY0.le
          exact mul_le_mul_of_nonneg_right this hLx
  · push_neg at ht0
    have hempty : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro m _
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    rw [hempty, Finset.sum_empty, norm_zero]
    exact hRHS

set_option maxHeartbeats 1600000 in
/-- P0069 page 53 and page 3 display 1.8, kept piece, with 5.17 on page 51. The statement of the
LEAF `route1207_np_prefix_kept`, PROVED from `Rough514.rough_family_character_sum`, the Siegel
Walfisz estimate summed over the outer prime triples `p3 < p2 < p1` in the covered region, with the roughness
level `z = p3`, at scale `X = 2 Y`, exponent `c1 / 2`, error exponent `A + 4`. The sum of
`1 / (p1 p2 p3)` is bounded crudely by `(1 + log Y)^3`, and the lost powers of `log` are
absorbed by the extra `+ 3` in the exponent. -/
theorem route1207_np_prefix_kept_closed : type_of% @route1207_np_prefix_kept := by
  intro ε hε hε8 A hA
  have hc1 : 0 < upperC1 ε := by
    unfold upperC1
    have : ε ≤ 1 / 10 ^ 8 := hε8
    norm_num at this ⊢
    linarith
  have hc43 : upperC4 ε ≤ 1 / 3 := by
    unfold upperC4
    have : 0 < ε := hε
    norm_num
    linarith
  have hc41 : upperC4 ε ≤ 1 := by
    unfold upperC4
    have : 0 < ε := hε
    norm_num
    linarith
  obtain ⟨C0, hC0, hmain⟩ :=
    Rough514.rough_family_character_sum (c := upperC1 ε / 2) (half_pos hc1) (A + 4)
      (by linarith)
  set θ : ℝ := 11 / 20 + ε with hθ
  have hθ1 : (11 / 20 : ℝ) ≤ θ := by rw [hθ]; linarith
  have hA1 : (0 : ℝ) ≤ A := hA.le
  set K0 : ℝ := (20 / 11 : ℝ) ^ A with hK0
  refine ⟨max (max 16 (C0 ^ 2)) (max (Real.exp (20 / 11 * max 1 K0))
    (16 * C0 * (20 / 11 : ℝ) ^ A)), ?_⟩
  intro x hx q hq hqx χ hχ t ht
  have hx16 : (16 : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxC : C0 ^ 2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp (20 / 11 * max 1 K0) ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx0 : 0 < x := by linarith
  set Y : ℝ := x ^ θ with hY
  have hθpos : 0 < θ := by linarith
  have hY2 : (2 : ℝ) ≤ Y := by
    have h1 : x ^ (1 / 2 : ℝ) ≤ x ^ θ :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : (4 : ℝ) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
    have h3 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hY0 : 0 < Y := by linarith
  have hYC : C0 ≤ Y := by
    have h1 : x ^ (1 / 2 : ℝ) ≤ x ^ θ :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : (C0 ^ 2) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hxC (by norm_num)
    have h3 : (C0 ^ 2) ^ (1 / 2 : ℝ) = C0 := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_sq hC0.le
    linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogY : Real.log Y = θ * Real.log x := by
    rw [hY, Real.log_rpow hx0]
  have hlogX : (11 / 20 : ℝ) * Real.log x ≤ Real.log (2 * Y) := by
    rw [Real.log_mul (by norm_num) hY0.ne', hlogY]
    have : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith
  have hlogx_ge : 20 / 11 * max 1 K0 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; exact hxe
  have hLX1 : 1 ≤ Real.log (2 * Y) := by
    have : (1 : ℝ) ≤ max 1 K0 := le_max_left _ _
    nlinarith
  have hLXK : K0 ≤ Real.log (2 * Y) := by
    have : K0 ≤ max 1 K0 := le_max_right _ _
    nlinarith
  have hLX0 : 0 < Real.log (2 * Y) := by linarith
  have hlogYX : Real.log Y ≤ Real.log (2 * Y) :=
    Real.log_le_log hY0 (by linarith)
  have hqX : (q : ℝ) ≤ Real.log (2 * Y) ^ (A + 4) := by
    have h1 : Real.log x ≤ 20 / 11 * Real.log (2 * Y) := by linarith
    have h2 : Real.log x ^ A ≤ (20 / 11 * Real.log (2 * Y)) ^ A :=
      Real.rpow_le_rpow hlogx.le h1 hA1
    rw [Real.mul_rpow (by norm_num) hLX0.le] at h2
    have h3 : (20 / 11 : ℝ) ^ A * Real.log (2 * Y) ^ A ≤
        (Real.log (2 * Y) * Real.log (2 * Y) * Real.log (2 * Y) * Real.log (2 * Y)) *
          Real.log (2 * Y) ^ A := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hLX0.le _)
      nlinarith [mul_nonneg hLX0.le hLX0.le, mul_nonneg (mul_nonneg hLX0.le hLX0.le) hLX0.le]
    have h4 : Real.log (2 * Y) ^ (A + 4) = Real.log (2 * Y) ^ A * (Real.log (2 * Y) *
        Real.log (2 * Y) * Real.log (2 * Y) * Real.log (2 * Y)) := by
      rw [Real.rpow_add hLX0]; norm_num [pow_succ]
    rw [h4]
    nlinarith [Real.rpow_nonneg hLX0.le A]
  have hzY : (2 * Y) ^ (upperC1 ε / 2) ≤ Y ^ upperC1 ε := by
    have hc2 : 0 < upperC1 ε / 2 := half_pos hc1
    have h1 : (2 * Y) ^ (upperC1 ε / 2) = 2 ^ (upperC1 ε / 2) * Y ^ (upperC1 ε / 2) :=
      Real.mul_rpow (by norm_num) hY0.le
    have h2 : (2 : ℝ) ^ (upperC1 ε / 2) ≤ Y ^ (upperC1 ε / 2) :=
      Real.rpow_le_rpow (by norm_num) hY2 hc2.le
    have h3 : Y ^ (upperC1 ε / 2) * Y ^ (upperC1 ε / 2) = Y ^ upperC1 ε := by
      rw [← Real.rpow_add hY0]; congr 1; ring
    have h5 : 0 ≤ Y ^ (upperC1 ε / 2) := Real.rpow_nonneg hY0.le _
    rw [h1]
    nlinarith
  have hRHS : 0 ≤ max (max 16 (C0 ^ 2)) (max (Real.exp (20 / 11 * max 1 K0))
      (16 * C0 * (20 / 11 : ℝ) ^ A)) * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    have : 0 ≤ max (max (16 : ℝ) (C0 ^ 2)) (max (Real.exp (20 / 11 * max 1 K0))
      (16 * C0 * (20 / 11 : ℝ) ^ A)) := le_trans (by norm_num) (le_trans (le_max_left _ _)
        (le_max_left _ _))
    have h2 : 0 ≤ x ^ (11 / 20 + ε) := by positivity
    have h3 : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlogx.le _
    positivity
  by_cases ht0 : 0 ≤ t
  · have hfilt : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) =
        Finset.Ioc ⌊Y⌋₊ (min ⌊2 * Y⌋₊ ⌊t⌋₊) := by
      ext m
      simp only [rightInterval, Finset.mem_filter, Finset.mem_Ioc, Nat.le_min,
        Nat.le_floor_iff ht0]
      rw [← hθ, ← hY]
      tauto
    have hY1 : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by norm_num; linarith)
    -- the outer prime triple family
    set N : ℕ := ⌊Y⌋₊ with hN
    set I : Finset (ℕ × ℕ × ℕ) := ((Finset.range (N + 1)) ×ˢ
        ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1)))).filter
      (fun x : ℕ × ℕ × ℕ => x.1.Prime ∧ x.2.1.Prime ∧ x.2.2.Prime ∧ Y ^ upperC1 ε ≤ (x.2.2 : ℝ) ∧
        x.2.2 < x.2.1 ∧ x.2.1 < x.1 ∧ (x.1 : ℝ) < Y ^ upperC4 ε ∧
        upperPrimeCovered ε (Real.log x.1 / Real.log Y) (Real.log x.2.1 / Real.log Y)
          (Real.log x.2.2 / Real.log Y)) with hI
    have hY4 : Y ^ upperC4 ε ≤ Y :=
      Real.rpow_le_self_of_one_le (by linarith) hc41
    have hY444 : Y ^ upperC4 ε * (Y ^ upperC4 ε * Y ^ upperC4 ε) ≤ Y := by
      rw [← Real.rpow_add hY0, ← Real.rpow_add hY0]
      calc Y ^ (upperC4 ε + (upperC4 ε + upperC4 ε)) ≤ Y ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hc43])
        _ = Y := Real.rpow_one Y
    have hterm : ∀ m ∈ Finset.Ioc ⌊Y⌋₊ (min ⌊2 * Y⌋₊ ⌊t⌋₊),
        ((upperKept ε Y m : ℝ) : ℂ) * χ (m : ZMod q) =
          (((∑ i ∈ I, if i.1 * (i.2.1 * i.2.2) ∣ m then
              Task308.roughIndicator (m / (i.1 * (i.2.1 * i.2.2))) i.2.2 else 0 : ℝ)
            : ℝ) : ℂ) * χ (m : ZMod q) := by
      intro m hm
      have hm1 : 1 ≤ m := by
        have := (Finset.mem_Ioc.mp hm).1
        omega
      congr 2
      unfold upperKept
      rw [← Finset.sum_filter]
      simp_rw [← Finset.sum_filter]
      have hmem : ∀ x : ℕ × ℕ × ℕ, x ∈ I.filter (fun i => i.1 * (i.2.1 * i.2.2) ∣ m) ↔
          x.1 ∈ m.primeFactors.filter
            (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε) ∧
          x.2.1 ∈ (m / x.1 : ℕ).primeFactors.filter
            (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (x.1 : ℝ)) ∧
          x.2.2 ∈ ((m / x.1 / x.2.1 : ℕ).primeFactors.filter
            (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (x.2.1 : ℝ))).filter
            (fun p3 : ℕ => upperPrimeCovered ε (Real.log x.1 / Real.log Y)
              (Real.log x.2.1 / Real.log Y) (Real.log p3 / Real.log Y)) := by
        rintro ⟨p1, p2, p3⟩
        simp only [hI, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Nat.mem_primeFactors]
        constructor
        · rintro ⟨⟨_, hp1, hp2, hp3, h1, h32, h21, h2, hcov⟩, hdvd⟩
          have hd23 : p2 * p3 ∣ m / p1 := Nat.dvd_div_of_mul_dvd hdvd
          have hd1 : p1 ∣ m := Dvd.dvd.trans (Dvd.intro _ rfl) hdvd
          have hd2 : p2 ∣ m / p1 := Dvd.dvd.trans (Dvd.intro _ rfl) hd23
          have hd3 : p3 ∣ m / p1 / p2 := Nat.dvd_div_of_mul_dvd hd23
          have hpos1 : m / p1 ≠ 0 := by
            have : 1 ≤ m / p1 := Nat.div_pos (Nat.le_of_dvd (by omega) hd1) hp1.pos
            omega
          have hpos2 : m / p1 / p2 ≠ 0 := by
            have : 1 ≤ m / p1 / p2 :=
              Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hpos1) hd2) hp2.pos
            omega
          exact ⟨⟨⟨hp1, hd1, by omega⟩, le_trans h1 (by exact_mod_cast (h32.trans h21).le), h2⟩,
            ⟨⟨hp2, hd2, hpos1⟩, le_trans h1 (by exact_mod_cast h32.le), by exact_mod_cast h21⟩,
            ⟨⟨hp3, hd3, hpos2⟩, h1, by exact_mod_cast h32⟩, hcov⟩
        · rintro ⟨⟨⟨hp1, hd1, _⟩, hc1', hc2'⟩, ⟨⟨hp2, hd2, _⟩, h2l, h21⟩,
            ⟨⟨hp3, hd3, _⟩, h3l, h32⟩, hcov⟩
          have hd23 : p2 * p3 ∣ m / p1 := Nat.mul_dvd_of_dvd_div hd2 hd3
          have hdvd : p1 * (p2 * p3) ∣ m := Nat.mul_dvd_of_dvd_div hd1 hd23
          have h21' : p2 < p1 := by exact_mod_cast h21
          have h32' : p3 < p2 := by exact_mod_cast h32
          have hp1N : p1 ≤ N := by
            have : (p1 : ℝ) ≤ Y := (le_of_lt hc2').trans hY4
            exact Nat.le_floor this
          exact ⟨⟨⟨by omega, by omega, by omega⟩, hp1, hp2, hp3, h3l, h32', h21', hc2', hcov⟩,
            hdvd⟩
      refine Eq.trans (route1207_sum_three
        (m.primeFactors.filter
          (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε))
        (fun p1 => (m / p1 : ℕ).primeFactors.filter
          (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)))
        (fun p1 p2 => ((m / p1 / p2 : ℕ).primeFactors.filter
          (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ))).filter
          (fun p3 : ℕ => upperPrimeCovered ε (Real.log p1 / Real.log Y)
            (Real.log p2 / Real.log Y) (Real.log p3 / Real.log Y)))
        (I.filter (fun i => i.1 * (i.2.1 * i.2.2) ∣ m))
        (fun p1 p2 p3 => upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ)) hmem).symm ?_
      apply Finset.sum_congr rfl
      intro x hx
      have hx' := (Finset.mem_filter.mp hx).2
      have hxI := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      obtain ⟨hp1', hp2', hp3', _⟩ := hxI
      have hdv : 1 ≤ m / (x.1 * (x.2.1 * x.2.2)) :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hx')
          (Nat.mul_pos hp1'.pos (Nat.mul_pos hp2'.pos hp3'.pos))
      have e : m / x.1 / x.2.1 / x.2.2 = m / (x.1 * (x.2.1 * x.2.2)) := by
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
      rw [e, route1207_upperRough_eq_rough _ hdv, Nat.ceil_natCast]
    rw [hfilt, Finset.sum_congr rfl hterm]
    have hb : (((min ⌊2 * Y⌋₊ ⌊t⌋₊ : ℕ)) : ℝ) ≤ 2 * Y :=
      (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by linarith))
    have hIb : ∀ i ∈ I, 1 ≤ (fun x : ℕ × ℕ × ℕ => x.1 * (x.2.1 * x.2.2)) i ∧
        (fun x : ℕ × ℕ × ℕ => x.1 * (x.2.1 * x.2.2)) i ≤ ⌊Y⌋₊ ∧
        (2 * Y) ^ (upperC1 ε / 2) ≤ (((fun x : ℕ × ℕ × ℕ => x.2.2) i : ℕ) : ℝ) := by
      intro i hi
      simp only [hI, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hi
      obtain ⟨_, hp1, hp2, hp3, h1, h32, h21, h2, _⟩ := hi
      refine ⟨Nat.mul_pos hp1.pos (Nat.mul_pos hp2.pos hp3.pos), ?_, hzY.trans h1⟩
      show i.1 * (i.2.1 * i.2.2) ≤ ⌊Y⌋₊
      apply Nat.le_floor
      push_cast
      have h2' : (i.2.1 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast h21.le
      have h3' : (i.2.2 : ℝ) ≤ (i.2.1 : ℝ) := by exact_mod_cast h32.le
      have hi1 : (i.1 : ℝ) ≤ Y ^ upperC4 ε := h2.le
      have hi2 : (i.2.1 : ℝ) ≤ Y ^ upperC4 ε := h2'.trans hi1
      have hi3 : (i.2.2 : ℝ) ≤ Y ^ upperC4 ε := h3'.trans hi2
      have hpp : 0 ≤ Y ^ upperC4 ε := Real.rpow_nonneg hY0.le _
      calc (i.1 : ℝ) * ((i.2.1 : ℝ) * i.2.2)
          ≤ Y ^ upperC4 ε * (Y ^ upperC4 ε * Y ^ upperC4 ε) :=
            mul_le_mul hi1 (mul_le_mul hi2 hi3 (Nat.cast_nonneg _) hpp) (by positivity) hpp
        _ ≤ Y := hY444
    have hM : ∑ i ∈ I, (1 : ℝ) / (((fun x : ℕ × ℕ × ℕ => x.1 * (x.2.1 * x.2.2)) i : ℕ) : ℝ) ≤
        (1 + Real.log Y) ^ 3 := by
      have hJ : ∀ p ∈ Finset.Icc 1 N, 1 ≤ p ∧ p ≤ N := fun p hp => Finset.mem_Icc.mp hp
      have h6 : ∑ p ∈ Finset.Icc 1 N, (1 : ℝ) / p ≤ 1 + Real.log Y := by
        have h1 := route1207_inv_sum_le (Finset.Icc 1 N) N hJ
        have h2 : Real.log (N : ℝ) ≤ Real.log Y :=
          Real.log_le_log (by exact_mod_cast hY1) (Nat.floor_le hY0.le)
        linarith
      have h5 : 0 ≤ ∑ p ∈ Finset.Icc 1 N, (1 : ℝ) / p :=
        Finset.sum_nonneg (fun p _ => by positivity)
      have h3 : ∑ i ∈ I, (1 : ℝ) / (((fun x : ℕ × ℕ × ℕ => x.1 * (x.2.1 * x.2.2)) i : ℕ) : ℝ) ≤
          ∑ i ∈ (Finset.Icc 1 N) ×ˢ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)),
            (1 : ℝ) / ((i.1 * (i.2.1 * i.2.2) : ℕ) : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          simp only [hI, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hi
          simp only [Finset.mem_product, Finset.mem_Icc]
          obtain ⟨⟨h1, h2, h3⟩, hp1, hp2, hp3, _⟩ := hi
          exact ⟨⟨hp1.one_lt.le, by omega⟩, ⟨hp2.one_lt.le, by omega⟩,
            ⟨hp3.one_lt.le, by omega⟩⟩
        · intro i _ _; positivity
      have h4 : ∑ i ∈ (Finset.Icc 1 N) ×ˢ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)),
            (1 : ℝ) / ((i.1 * (i.2.1 * i.2.2) : ℕ) : ℝ) =
          (∑ p ∈ Finset.Icc 1 N, (1 : ℝ) / p) *
            ((∑ p ∈ Finset.Icc 1 N, (1 : ℝ) / p) * (∑ p ∈ Finset.Icc 1 N, (1 : ℝ) / p)) := by
        simp only [Finset.sum_product, Nat.cast_mul, one_div, mul_inv, ← Finset.mul_sum,
          ← Finset.sum_mul]
      have h7 : 0 ≤ 1 + Real.log Y := by
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ Y by linarith)]
      calc _ ≤ _ := h3
        _ = _ := h4
        _ ≤ (1 + Real.log Y) * ((1 + Real.log Y) * (1 + Real.log Y)) :=
            mul_le_mul h6 (mul_le_mul h6 h6 h5 h7) (mul_nonneg h5 h5) h7
        _ = (1 + Real.log Y) ^ 3 := by ring
    have hmain' := hmain (2 * Y) (le_trans hYC (by linarith)) q hq hqX χ hχ I
      (fun x : ℕ × ℕ × ℕ => x.1 * (x.2.1 * x.2.2)) (fun x : ℕ × ℕ × ℕ => x.2.2) ⌊Y⌋₊
      (min ⌊2 * Y⌋₊ ⌊t⌋₊) ((1 + Real.log Y) ^ 3) hIb hb hM
    refine hmain'.trans ?_
    have hL1 : Real.log (2 * Y) ^ (-(A + 1)) ≤ Real.log (2 * Y) ^ (-A) :=
      Real.rpow_le_rpow_of_exponent_le hLX1 (by linarith)
    have hL2 : Real.log (2 * Y) ^ (-A) ≤ ((11 / 20 : ℝ) * Real.log x) ^ (-A) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlogX (by linarith)
    have hL3 : ((11 / 20 : ℝ) * Real.log x) ^ (-A) =
        (11 / 20 : ℝ) ^ (-A) * Real.log x ^ (-A) := Real.mul_rpow (by norm_num) hlogx.le
    have hL4 : (11 / 20 : ℝ) ^ (-A) = (20 / 11 : ℝ) ^ A := by
      rw [show (11 / 20 : ℝ) = (20 / 11 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num), neg_neg]
    have hLx : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlogx.le _
    have hK00 : 0 ≤ (20 / 11 : ℝ) ^ A := Real.rpow_nonneg (by norm_num) _
    have hLXn : 0 ≤ Real.log (2 * Y) ^ (-(A + 1)) := Real.rpow_nonneg hLX0.le _
    have hpow : Real.log (2 * Y) ^ (-(A + 4)) *
        (Real.log (2 * Y) * (Real.log (2 * Y) * Real.log (2 * Y))) =
        Real.log (2 * Y) ^ (-(A + 1)) := by
      have e : Real.log (2 * Y) * (Real.log (2 * Y) * Real.log (2 * Y)) =
          Real.log (2 * Y) ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [e, ← Real.rpow_add hLX0]; congr 1; ring
    have hpowpos : 0 ≤ Real.log (2 * Y) ^ (-(A + 4)) := Real.rpow_nonneg hLX0.le _
    have hMl : (1 + Real.log Y) ^ 3 * Real.log (2 * Y) ^ (-(A + 4)) ≤
        8 * Real.log (2 * Y) ^ (-(A + 1)) := by
      rw [← hpow]
      have h1 : 1 + Real.log Y ≤ 2 * Real.log (2 * Y) := by linarith
      have h0 : 0 ≤ 1 + Real.log Y := by
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ Y by linarith)]
      have : (1 + Real.log Y) ^ 3 ≤
          8 * (Real.log (2 * Y) * (Real.log (2 * Y) * Real.log (2 * Y))) := by
        have := pow_le_pow_left₀ h0 h1 3
        nlinarith
      calc (1 + Real.log Y) ^ 3 * Real.log (2 * Y) ^ (-(A + 4))
          ≤ (8 * (Real.log (2 * Y) * (Real.log (2 * Y) * Real.log (2 * Y)))) *
              Real.log (2 * Y) ^ (-(A + 4)) :=
            mul_le_mul_of_nonneg_right this hpowpos
        _ = _ := by ring
    have hLpow : Real.log (2 * Y) ^ (-(A + 1)) ≤ (20 / 11 : ℝ) ^ A * Real.log x ^ (-A) := by
      rw [← hL4, ← hL3]; exact hL1.trans hL2
    have hl0 : 0 ≤ 1 + Real.log Y := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ Y by linarith)]
    calc C0 * (1 + Real.log Y) ^ 3 * ((min ⌊2 * Y⌋₊ ⌊t⌋₊ : ℕ) : ℝ) *
          Real.log (2 * Y) ^ (-(A + 4))
        = C0 * ((min ⌊2 * Y⌋₊ ⌊t⌋₊ : ℕ) : ℝ) *
            ((1 + Real.log Y) ^ 3 * Real.log (2 * Y) ^ (-(A + 4))) := by ring
      _ ≤ C0 * (2 * Y) * (8 * ((20 / 11 : ℝ) ^ A * Real.log x ^ (-A))) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hb hC0.le
          · linarith
          · exact mul_nonneg (pow_nonneg hl0 3) hpowpos
          · exact mul_nonneg hC0.le (by linarith)
      _ = (16 * C0 * (20 / 11 : ℝ) ^ A) * Y * Real.log x ^ (-A) := by ring
      _ ≤ _ := by
          have hK : 16 * C0 * (20 / 11 : ℝ) ^ A ≤ max (max 16 (C0 ^ 2))
              (max (Real.exp (20 / 11 * max 1 K0)) (16 * C0 * (20 / 11 : ℝ) ^ A)) :=
            le_trans (le_max_right _ _) (le_max_right _ _)
          have : (16 * C0 * (20 / 11 : ℝ) ^ A) * Y ≤ max (max 16 (C0 ^ 2))
              (max (Real.exp (20 / 11 * max 1 K0)) (16 * C0 * (20 / 11 : ℝ) ^ A)) * Y :=
            mul_le_mul_of_nonneg_right hK hY0.le
          exact mul_le_mul_of_nonneg_right this hLx
  · push_neg at ht0
    have hempty : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro m _
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    rw [hempty, Finset.sum_empty, norm_zero]
    exact hRHS

/-- P0069 page 53: b1 = g - h + j - kept, so the twisted prefix sums of the raw weight follow
from those of the four pieces by the triangle inequality, now with all four pieces PROVED. -/
theorem route1207_raw_np_prefix_closed
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨Cg, hg⟩ := route1207_np_prefix_g_closed hε hε8 hA
  obtain ⟨Ch, hh⟩ := route1207_np_prefix_h_closed hε hε8 hA
  obtain ⟨Cj, hj⟩ := route1207_np_prefix_j_closed hε hε8 hA
  obtain ⟨Ck, hk⟩ := route1207_np_prefix_kept_closed hε hε8 hA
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

/-- The statement of `upslack_nonprincipal_prefix`, P0069 page 3 display 1.8 for a non-principal
character and the coefficient `(v / D) b1` of page 53, PROVED outright: the partial summation
`route1207_np_prefix_of_raw` fed by the raw bound from the four closed pieces. -/
theorem route1207_nonprincipal_prefix_closed : type_of% @upslack_nonprincipal_prefix := by
  intro ε hε hε8 v D c K hc hDc hDLip A hA
  exact route1207_np_prefix_of_raw hε v hc hDc hDLip hA
    (route1207_raw_np_prefix_closed hε hε8 hA)

end LeanLab.BHP1997.DecompC165d

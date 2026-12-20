import LeanLab.ExceptionalSet.REPAIR_s5_16c_long_block_partition
import LeanLab.ExceptionalSet.SmallCaseRepair1122
import LeanLab.ExceptionalSet.SPLIT_leaf_small_block_sum_bound

/-!
Corrected split of the sealed statement `leaf_small_case` of
`LeanLab.ExceptionalSet.KaracubaSplit`, the case `2 ≤ n < n0` of Karacuba's Theorem 1,
chapter I section 2, p. 244, proved on p. 248, by CLOUD S5 burst-20261127, unit S5-16d.

The LEAF `leaf_small_block_sum_bound` of `SPLIT_leaf_small_case` is false, see
`FALSE_s5_16b_small_block_sum_bound.lean` and `FALSE_s5_16_polynomial_block_sum.lean`: it
asks for the saving on blocks of every length `m ≤ [P^(c1 - c4/2)]`, and a quadratic phase
does not move on a short block. The saving of p. 248 needs the denominator bound
`q_s ≤ P^(c2 s) < m^s`, which holds only for `m` near `P^(c1 - c4/2)`. The LEAF here asks for
the bound on blocks of the full length `L = [P^(c1 - c4/2)]` only, which is what the partition
of p. 248 uses, and the leftover block is bounded trivially by
`REPAIR_s5_16c_long_block_partition.block_partition_bound_full`.

The counterexample of S5-16b does not apply: there `L = t^7` and the phase is `t^(-2) y^2`, a
quadratic Weyl sum with `q = t^2 < L^2` that does oscillate on the full block.

`sorry` sits on `leaf_full_block_sum_bound` alone. The assembly `leaf_small_case_of_leaves`
has the statement of `leaf_small_case` verbatim.

AI wrote the Lean code. Binary Goldbach is OPEN.
-/
namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

open LeanLab.ExceptionalSet.U1539

/-! ### Imported kernel checked inputs for the full block bound
The two proved block inputs of `SPLIT_leaf_small_block_sum_bound` and the whole proved
body of `SmallCaseRepair1122` are imported above and not restated here, so their names
are not declared twice when both modules are in scope. No statement of this file is changed. -/

/-- `e(t) = exp(2πit)`: its real and imaginary parts and its Lipschitz constant `4π`. -/
private theorem eC_re (t : ℝ) : (eC t).re = Real.cos (2 * Real.pi * t) := by
  rw [eC, show (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.exp_ofReal_mul_I_re _

private theorem eC_im (t : ℝ) : (eC t).im = Real.sin (2 * Real.pi * t) := by
  rw [eC, show (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.exp_ofReal_mul_I_im _

/-- `e(t) = exp(2πit)` is Lipschitz with constant `4π`. -/
private theorem norm_eC_sub_le (u v : ℝ) : ‖eC u - eC v‖ ≤ 4 * Real.pi * |u - v| := by
  have h1 : ‖eC u - eC v‖ ≤ |(eC u - eC v).re| + |(eC u - eC v).im| :=
    Complex.norm_le_abs_re_add_abs_im _
  have h2 : |(eC u - eC v).re| = |Real.cos (2 * Real.pi * u) - Real.cos (2 * Real.pi * v)| := by
    rw [Complex.sub_re, eC_re, eC_re]
  have h3 : |(eC u - eC v).im| = |Real.sin (2 * Real.pi * u) - Real.sin (2 * Real.pi * v)| := by
    rw [Complex.sub_im, eC_im, eC_im]
  have h4 : |Real.cos (2 * Real.pi * u) - Real.cos (2 * Real.pi * v)| ≤ 2 * Real.pi * |u - v| := by
    have := Real.abs_cos_sub_cos_le (2 * Real.pi * u) (2 * Real.pi * v)
    rw [show 2 * Real.pi * u - 2 * Real.pi * v = 2 * Real.pi * (u - v) by ring, abs_mul,
      abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)] at this
    exact this
  have h5 : |Real.sin (2 * Real.pi * u) - Real.sin (2 * Real.pi * v)| ≤ 2 * Real.pi * |u - v| := by
    have := Real.abs_sin_sub_sin_le (2 * Real.pi * u) (2 * Real.pi * v)
    rw [show 2 * Real.pi * u - 2 * Real.pi * v = 2 * Real.pi * (u - v) by ring, abs_mul,
      abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)] at this
    exact this
  rw [h2, h3] at h1
  linarith

/-- The block Taylor remainder: on a block `[a, a+m)` inside `[N, N+P]`, the `n`-th Taylor
polynomial at the left end misses `f` by at most `(n+1) P^{-c1(n+1)} m^{n+1}`. -/
private theorem taylor_remainder_block
    {c0 c1 c2 c3 : ℝ} {N P n : ℕ} {f : ℝ → ℝ} {T : Finset ℕ}
    (hH : KarHyp c0 c1 c2 c3 N P n f T) (hP : 0 < P)
    {a m : ℕ} (ha : N ≤ a) (ham : a + m ≤ N + P) :
    ∀ y : ℕ, y ≤ m →
      |f ((a : ℝ) + (y : ℝ)) -
        taylorWithinEval f n (Set.Icc (a : ℝ) ((a : ℝ) + (m : ℝ))) (a : ℝ)
          ((a : ℝ) + (y : ℝ))|
        ≤ ((n : ℝ) + 1) * (P : ℝ) ^ (-(c1 * ((n + 1 : ℕ) : ℝ))) * (m : ℝ) ^ (n + 1) := by
  obtain ⟨U, hUopen, hUI, hCf⟩ := hH.1
  have hCn := hH.2.1
  have hPr : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have haR : (N : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hamR : (a : ℝ) + (m : ℝ) ≤ (N : ℝ) + (P : ℝ) := by
    have h : ((a + m : ℕ) : ℝ) ≤ ((N + P : ℕ) : ℝ) := by exact_mod_cast ham
    push_cast at h
    linarith
  have hsub : Set.Icc (a : ℝ) ((a : ℝ) + (m : ℝ)) ⊆ U := by
    intro z hz
    exact hUI ⟨by linarith [hz.1], by linarith [hz.2]⟩
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · subst hm0
    intro y hy
    have hy0 : y = 0 := by omega
    subst hy0
    rw [Nat.cast_zero, add_zero, taylorWithinEval_self, sub_self, abs_zero]
    positivity
  · have hab : (a : ℝ) < (a : ℝ) + (m : ℝ) := by
      have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
      linarith
    have hu : UniqueDiffOn ℝ (Set.Icc (a : ℝ) ((a : ℝ) + (m : ℝ))) := uniqueDiffOn_Icc hab
    have hCdiff : ContDiffOn ℝ (n + 1) f (Set.Icc (a : ℝ) ((a : ℝ) + (m : ℝ))) :=
      hCf.mono (fun z hz => hsub hz)
    have hCbd : ∀ z ∈ Set.Icc (a : ℝ) ((a : ℝ) + (m : ℝ)),
        ‖iteratedDerivWithin (n + 1) f (Set.Icc (a : ℝ) ((a : ℝ) + (m : ℝ))) z‖
          ≤ ((n + 1).factorial : ℝ) * (P : ℝ) ^ (-(c1 * ((n + 1 : ℕ) : ℝ))) := by
      intro z hz
      have hzU : z ∈ U := hsub hz
      have hcont : ContDiffAt ℝ (n + 1) f z := hCf.contDiffAt (hUopen.mem_nhds hzU)
      have heq : iteratedDerivWithin (n + 1) f (Set.Icc (a : ℝ) ((a : ℝ) + (m : ℝ))) z
          = iteratedDeriv (n + 1) f z := iteratedDerivWithin_eq_iteratedDeriv hu hcont hz
      have hzI : z ∈ Set.Icc (N : ℝ) ((N : ℝ) + (P : ℝ)) :=
        ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hb := hCn z hzI
      have hb' : ‖iteratedDeriv (n + 1) f z‖ / ((n + 1).factorial : ℝ)
          ≤ (P : ℝ) ^ (-(c1 * ((n + 1 : ℕ) : ℝ))) := by
        rw [← Real.norm_eq_abs, norm_div, Real.norm_natCast] at hb
        exact hb
      have hfac : (0 : ℝ) < ((n + 1).factorial : ℝ) := by positivity
      rw [div_le_iff₀ hfac] at hb'
      rw [heq, Real.norm_eq_abs]
      calc |iteratedDeriv (n + 1) f z| = ‖iteratedDeriv (n + 1) f z‖ := (Real.norm_eq_abs _).symm
        _ ≤ ((n + 1).factorial : ℝ) * (P : ℝ) ^ (-(c1 * ((n + 1 : ℕ) : ℝ))) := by
            rw [mul_comm]; exact hb'
    intro y hy
    have hym : (y : ℝ) ≤ (m : ℝ) := by exact_mod_cast hy
    have hy0 : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
    have hx : (a : ℝ) + (y : ℝ) ∈ Set.Icc (a : ℝ) ((a : ℝ) + (m : ℝ)) := by
      refine ⟨by linarith, by linarith⟩
    have hmain := taylor_mean_remainder_bound (f := f) (a := (a : ℝ)) (b := (a : ℝ) + (m : ℝ))
      (C := ((n + 1).factorial : ℝ) * (P : ℝ) ^ (-(c1 * ((n + 1 : ℕ) : ℝ))))
      (x := (a : ℝ) + (y : ℝ)) (n := n) hab.le hCdiff hx hCbd
    rw [Real.norm_eq_abs] at hmain
    refine hmain.trans ?_
    have hxa : (a : ℝ) + (y : ℝ) - (a : ℝ) = (y : ℝ) := by ring
    rw [hxa]
    have hpow : (y : ℝ) ^ (n + 1) ≤ (m : ℝ) ^ (n + 1) := pow_le_pow_left₀ hy0 hym _
    have hPnn : (0 : ℝ) ≤ (P : ℝ) ^ (-(c1 * ((n + 1 : ℕ) : ℝ))) := Real.rpow_nonneg hPr.le _
    have hfs : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hfac : (0 : ℝ) < ((n.factorial : ℕ) : ℝ) := by positivity
    rw [hfs]
    rw [show ((n : ℝ) + 1) * (n.factorial : ℝ) * (P : ℝ) ^ (-(c1 * ((n + 1 : ℕ) : ℝ))) *
        (y : ℝ) ^ (n + 1) / (n.factorial : ℝ)
        = ((n : ℝ) + 1) * (P : ℝ) ^ (-(c1 * ((n + 1 : ℕ) : ℝ))) * (y : ℝ) ^ (n + 1) by
      field_simp]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)


/-- Changing each term of a block sum by a remainder bounded by `ε` costs `m * 4π ε`. -/
private theorem sum_eC_le_add {g h : ℕ → ℝ} {m : ℕ} {ε : ℝ}
    (_hε : 0 ≤ ε) (hgh : ∀ y, y < m → |g y - h y| ≤ ε) :
    ‖∑ y ∈ Finset.range m, eC (g y)‖ ≤
      ‖∑ y ∈ Finset.range m, eC (h y)‖ + (m : ℝ) * (4 * Real.pi * ε) := by
  have hdecomp : ∑ y ∈ Finset.range m, eC (g y) =
      (∑ y ∈ Finset.range m, eC (h y)) + ∑ y ∈ Finset.range m, (eC (g y) - eC (h y)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun y _ => by ring)
  have hb : ‖∑ y ∈ Finset.range m, (eC (g y) - eC (h y))‖ ≤ (m : ℝ) * (4 * Real.pi * ε) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ y ∈ Finset.range m, ‖eC (g y) - eC (h y)‖
        ≤ ∑ y ∈ Finset.range m, (4 * Real.pi * ε) := by
          refine Finset.sum_le_sum (fun y hy => ?_)
          refine (norm_eC_sub_le _ _).trans ?_
          exact mul_le_mul_of_nonneg_left (hgh y (Finset.mem_range.1 hy))
            (by positivity)
      _ = (m : ℝ) * (4 * Real.pi * ε) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hdecomp]
  linarith [norm_add_le (∑ y ∈ Finset.range m, eC (h y))
    (∑ y ∈ Finset.range m, (eC (g y) - eC (h y)))]

/-- The p. 248 Taylor reduction: on a block `[a, a+m)` inside `[N, N+P]` the exponential sum
over `f` is that over the `n`-th Taylor polynomial at `a`, up to `m` times the remainder
`4π (n+1) P^{-c1(n+1)} m^{n+1}`. -/
private theorem block_sum_taylor_reduction
    {c0 c1 c2 c3 : ℝ} {N P n : ℕ} {f : ℝ → ℝ} {T : Finset ℕ}
    (hH : KarHyp c0 c1 c2 c3 N P n f T) (hP : 0 < P)
    {a m : ℕ} (ha : N ≤ a) (ham : a + m ≤ N + P) :
    ‖∑ x ∈ Finset.Ico a (a + m), eC (f x)‖ ≤
      ‖∑ y ∈ Finset.range m,
        eC (taylorWithinEval f n (Set.Icc (a : ℝ) ((a : ℝ) + (m : ℝ))) (a : ℝ)
          ((a : ℝ) + (y : ℝ)))‖ +
      (m : ℝ) * (4 * Real.pi * (((n : ℝ) + 1) *
        (P : ℝ) ^ (-(c1 * ((n + 1 : ℕ) : ℝ))) * (m : ℝ) ^ (n + 1))) := by
  have hrem := taylor_remainder_block hH hP ha ham
  have hε : (0 : ℝ) ≤ ((n : ℝ) + 1) * (P : ℝ) ^ (-(c1 * ((n + 1 : ℕ) : ℝ))) * (m : ℝ) ^ (n + 1) := by
    have hPr : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
    have := Real.rpow_nonneg hPr.le (-(c1 * ((n + 1 : ℕ) : ℝ)))
    positivity
  have hfun : ∀ y : ℕ, y < m →
      |f ((a : ℝ) + (y : ℝ)) - taylorWithinEval f n (Set.Icc (a : ℝ) ((a : ℝ) + (m : ℝ)))
        (a : ℝ) ((a : ℝ) + (y : ℝ))| ≤
        ((n : ℝ) + 1) * (P : ℝ) ^ (-(c1 * ((n + 1 : ℕ) : ℝ))) * (m : ℝ) ^ (n + 1) :=
    fun y hy => hrem y (le_of_lt hy)
  have h := sum_eC_le_add (g := fun y => f ((a : ℝ) + (y : ℝ)))
    (h := fun y => taylorWithinEval f n (Set.Icc (a : ℝ) ((a : ℝ) + (m : ℝ))) (a : ℝ)
      ((a : ℝ) + (y : ℝ))) (m := m) (ε := ((n : ℝ) + 1) *
        (P : ℝ) ^ (-(c1 * ((n + 1 : ℕ) : ℝ))) * (m : ℝ) ^ (n + 1)) hε hfun
  rw [Finset.sum_Ico_eq_sum_range, show a + m - a = m by omega]
  simpa using h

/-- The saving swallows the Taylor remainder: if the block length `m` is at least one and at
most `P^(c1 - c4/2)`, `rho > 0`, and `P` is past the threshold `8 pi D <= P^((c4/2)(D + rho)
- c1 rho)` with `D = n + 1`, then the whole remainder contribution
`m * 4 pi (D P^(-c1 D) m^D)` of a block is at most `(1/2) m^(1 - rho)`, half of the saving
that the block estimate spends. -/
private lemma saving_absorbs_remainder
    {c1 c4 ρ D P m : ℝ} (hP : 1 < P) (hm : 1 ≤ m) (hρ : 0 < ρ) (hD : 0 ≤ D)
    (hAm : m ≤ P ^ (c1 - c4 / 2))
    (hthr : 8 * Real.pi * D ≤ P ^ ((c4 / 2) * (D + ρ) - c1 * ρ)) :
    m * (4 * Real.pi * (D * P ^ (-(c1 * D)) * m ^ D)) ≤ 1 / 2 * m ^ (1 - ρ) := by
  have hP0 : (0 : ℝ) < P := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hDρ : 0 ≤ D + ρ := by linarith
  -- the block length against the block power
  have hpow : m ^ (D + ρ) ≤ P ^ ((c1 - c4 / 2) * (D + ρ)) := by
    calc m ^ (D + ρ) ≤ (P ^ (c1 - c4 / 2)) ^ (D + ρ) :=
          Real.rpow_le_rpow hm0.le hAm hDρ
      _ = P ^ ((c1 - c4 / 2) * (D + ρ)) := (Real.rpow_mul hP0.le _ _).symm
  -- the three exponents cancel
  have hcancel : (c4 / 2) * (D + ρ) - c1 * ρ + ((c1 - c4 / 2) * (D + ρ)) + -(c1 * D) = 0 := by
    ring
  have hprod : P ^ ((c4 / 2) * (D + ρ) - c1 * ρ) * P ^ ((c1 - c4 / 2) * (D + ρ)) *
      P ^ (-(c1 * D)) = 1 := by
    rw [← Real.rpow_add hP0, ← Real.rpow_add hP0, hcancel, Real.rpow_zero]
  -- so the whole bracket is at most one
  have hkey : 8 * Real.pi * D * P ^ (-(c1 * D)) * m ^ (D + ρ) ≤ 1 := by
    have hnn1 : (0 : ℝ) ≤ P ^ ((c4 / 2) * (D + ρ) - c1 * ρ) := Real.rpow_nonneg hP0.le _
    have hnn2 : (0 : ℝ) ≤ P ^ ((c1 - c4 / 2) * (D + ρ)) := Real.rpow_nonneg hP0.le _
    have hnn3 : (0 : ℝ) ≤ P ^ (-(c1 * D)) := Real.rpow_nonneg hP0.le _
    have hstep : 8 * Real.pi * D * m ^ (D + ρ) ≤
        P ^ ((c4 / 2) * (D + ρ) - c1 * ρ) * P ^ ((c1 - c4 / 2) * (D + ρ)) :=
      mul_le_mul hthr hpow (Real.rpow_nonneg hm0.le _) hnn1
    calc 8 * Real.pi * D * P ^ (-(c1 * D)) * m ^ (D + ρ)
        = (8 * Real.pi * D * m ^ (D + ρ)) * P ^ (-(c1 * D)) := by ring
      _ ≤ (P ^ ((c4 / 2) * (D + ρ) - c1 * ρ) * P ^ ((c1 - c4 / 2) * (D + ρ))) *
            P ^ (-(c1 * D)) := mul_le_mul_of_nonneg_right hstep hnn3
      _ = 1 := hprod
  -- the remainder is `(1/2) m^(1-rho)` times that bracket
  have hfac : m * (4 * Real.pi * (D * P ^ (-(c1 * D)) * m ^ D)) =
      1 / 2 * m ^ (1 - ρ) * (8 * Real.pi * D * P ^ (-(c1 * D)) * m ^ (D + ρ)) := by
    have hmD : m ^ (1 - ρ) * m ^ (D + ρ) = m ^ (D + 1) := by
      rw [← Real.rpow_add hm0]
      congr 1
      ring
    have hmD1 : m * m ^ D = m ^ (D + 1) := by
      have h := Real.rpow_add hm0 (1 : ℝ) D
      rw [Real.rpow_one] at h
      rw [← h]
      congr 1
      ring
    calc m * (4 * Real.pi * (D * P ^ (-(c1 * D)) * m ^ D))
        = 4 * Real.pi * D * P ^ (-(c1 * D)) * (m * m ^ D) := by ring
      _ = 4 * Real.pi * D * P ^ (-(c1 * D)) * m ^ (D + 1) := by rw [hmD1]
      _ = 4 * Real.pi * D * P ^ (-(c1 * D)) * (m ^ (1 - ρ) * m ^ (D + ρ)) := by rw [hmD]
      _ = 1 / 2 * m ^ (1 - ρ) * (8 * Real.pi * D * P ^ (-(c1 * D)) * m ^ (D + ρ)) := by ring
  rw [hfac]
  have hsave : (0 : ℝ) ≤ 1 / 2 * m ^ (1 - ρ) := by positivity
  calc 1 / 2 * m ^ (1 - ρ) * (8 * Real.pi * D * P ^ (-(c1 * D)) * m ^ (D + ρ))
      ≤ 1 / 2 * m ^ (1 - ρ) * 1 := mul_le_mul_of_nonneg_left hkey hsave
    _ = 1 / 2 * m ^ (1 - ρ) := by ring


/-- The p. 248 reduction with the remainder removed: on a block of length `m` inside `[N, N+P]`
the exponential sum over `f` is at most the exponential sum over the `n`-th Taylor polynomial at
the left end plus half of the saving `m^(1-rho)`. This is `block_sum_taylor_reduction` with its
remainder term absorbed by `saving_absorbs_remainder`, and it leaves nothing but the polynomial
sum. -/
private theorem block_sum_reduced_to_polynomial
    {c0 c1 c2 c3 c4 ρ : ℝ} {N P n : ℕ} {f : ℝ → ℝ} {T : Finset ℕ}
    (hH : KarHyp c0 c1 c2 c3 N P n f T) (hP : 1 < P) (hρ : 0 < ρ)
    {a m : ℕ} (ha : N ≤ a) (ham : a + m ≤ N + P) (hm : 1 ≤ m)
    (hAm : (m : ℝ) ≤ (P : ℝ) ^ (c1 - c4 / 2))
    (hthr : 8 * Real.pi * ((n : ℝ) + 1) ≤
      (P : ℝ) ^ ((c4 / 2) * ((n : ℝ) + 1 + ρ) - c1 * ρ)) :
    ‖∑ x ∈ Finset.Ico a (a + m), eC (f x)‖ ≤
      ‖∑ y ∈ Finset.range m,
        eC (taylorWithinEval f n (Set.Icc (a : ℝ) ((a : ℝ) + (m : ℝ))) (a : ℝ)
          ((a : ℝ) + (y : ℝ)))‖ + 1 / 2 * (m : ℝ) ^ (1 - ρ) := by
  have hP0 : 0 < P := Nat.zero_lt_of_lt hP
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt (lt_of_lt_of_le Nat.zero_lt_one hm))
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hD : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have hred := block_sum_taylor_reduction hH hP0 ha ham
  have habs := saving_absorbs_remainder (c1 := c1) (c4 := c4) (ρ := ρ) (D := (n : ℝ) + 1)
    (P := (P : ℝ)) (m := (m : ℝ)) (by exact_mod_cast hP) hm1 hρ hD hAm hthr
  -- the two power mismatches between the two statements
  have hDcast : (n : ℝ) + 1 = (((n + 1 : ℕ)) : ℝ) := by push_cast; ring
  have hmpow : (m : ℝ) ^ (n + 1) = (m : ℝ) ^ ((n : ℝ) + 1) := by
    rw [hDcast, Real.rpow_natCast]
  have hPpow : (P : ℝ) ^ (-(c1 * (((n + 1 : ℕ)) : ℝ))) =
      (P : ℝ) ^ (-(c1 * ((n : ℝ) + 1))) := by
    rw [hDcast]
  rw [hmpow, hPpow] at hred
  linarith [hred, habs]



open LeanLab.ExceptionalSet.U1539

/-! ### Elementary tools -/





/-! ### Taylor's formula at the left end of a block, p. 248 -/


/-! ### The Weyl sum input, Lemma 2 at one coefficient -/







/-! ### The block estimate at the one fixed length -/



end LeanLab.ExceptionalSet.U1539.KaracubaSplit


namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit.SplitS5d

open LeanLab.ExceptionalSet.U1539 LeanLab.ExceptionalSet.U1539.KaracubaSplit

private theorem norm_eC_s5d (x : ℝ) : ‖eC x‖ = 1 := by
  unfold LeanLab.ExceptionalSet.U1539.eC
  have : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

/-- LEAF: Karacuba ch. I section 2, p. 248, with Lemma 2 of p. 243-244, class HARD.
For a block `[a, a+L)` of the full length `L = [P^(c1 - c4/2)]` inside `[N, N+P]`,
`|Σ e(f x)| ≤ A0 L^(1-ρ)`, constants depending on `c0, ..., c4` only. Proof: Taylor to order
`n` at the left end, remainder `≤ P^(-(n+1)c4/2)`; Dirichlet for the `s`-th coefficient,
`s ∈ T`, with `P^(c3 s)/2 ≤ q ≤ P^(c2 s) < L^s`; Lemma 2; `n < n0` bounds `n² l`. Small `P` is
the trivial bound. Only the full length is asked, unlike the refuted short block leaf. -/
theorem leaf_full_block_sum_bound (h2 : KarLemma2) :
    ∀ c0 c1 c2 c3 c4 : ℝ, 0 < c0 → 0 < c1 → 0 < c2 → 0 < c3 → 0 < c4 →
      c0 < 1 → c1 < 1 → c2 + c4 < c1 →
      ∃ A0 ρ : ℝ, 0 < A0 ∧ 0 < ρ ∧ ρ < 1 ∧
        ∀ N P n : ℕ, 0 < P → 2 ≤ n → (n : ℝ) < karN0 c1 c2 c4 →
          ∀ (f : ℝ → ℝ) (T : Finset ℕ), KarHyp c0 c1 c2 c3 N P n f T →
            ∀ a : ℕ, N ≤ a → a + ⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊ ≤ N + P →
              ‖∑ x ∈ Finset.Ico a (a + ⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊), eC (f x)‖ ≤
                A0 * ((⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊ : ℕ) : ℝ) ^ (1 - ρ) := by
  intro c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 hc01 hc11 hgap
  obtain ⟨K, ρ, P₀, hK, hρ, hρ1, hP₀, hlarge⟩ :=
    fixed_block_bound_r1122 h2 c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 hc01 hc11 hgap
  refine ⟨max K P₀, ρ, hK.trans_le (le_max_left _ _), hρ, hρ1, ?_⟩
  intro N P n hP hn hn' f T hH a ha haL
  let L := ⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊
  change ‖∑ x ∈ Finset.Ico a (a + L), eC (f x)‖ ≤ max K P₀ * (L : ℝ) ^ (1 - ρ)
  by_cases hbig : P₀ ≤ (P : ℝ)
  · exact (hlarge N P n hn hn' hbig f T hH a ha haL).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
    have hA : 0 ≤ c1 - c4 / 2 := by linarith
    have hL1 : 1 ≤ L := Nat.le_floor
      (by simpa using Real.one_le_rpow hP1 hA)
    have hpow : 1 ≤ (L : ℝ) ^ (1 - ρ) :=
      Real.one_le_rpow (by exact_mod_cast hL1) (by linarith)
    have hLP : (L : ℝ) ≤ (P : ℝ) := by
      calc (L : ℝ) ≤ (P : ℝ) ^ (c1 - c4 / 2) := Nat.floor_le (by positivity)
        _ ≤ (P : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
        _ = (P : ℝ) := Real.rpow_one _
    have hLPn : L ≤ P := by exact_mod_cast hLP
    change a + L ≤ N + P at haL
    calc
      _ ≤ ∑ x ∈ Finset.Ico a (a + L), ‖eC (f x)‖ := norm_sum_le _ _
      _ = (L : ℝ) := by simp [norm_eC_s5d]
      _ ≤ (P : ℝ) := by exact_mod_cast hLPn
      _ ≤ max K P₀ := (le_of_not_ge hbig).trans (le_max_right _ _)
      _ ≤ _ := le_mul_of_one_le_right (hK.trans_le (le_max_left _ _)).le hpow

/-- The charged statement `leaf_small_case`, verbatim, from the full block LEAF, the full
block partition `block_partition_bound_full` and the proved bookkeeping leaves of
`SPLIT_leaf_small_case`. -/
theorem leaf_small_case_of_leaves (h2 : KarLemma2) :
    ∀ c0 c1 c2 c3 c4 : ℝ, 0 < c0 → 0 < c1 → 0 < c2 → 0 < c3 → 0 < c4 →
      c0 < 1 → c1 < 1 → c2 + c4 < c1 →
      KarCase c0 c1 c2 c3 (fun n => (n : ℝ) < karN0 c1 c2 c4) := by
  intro c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 hc01 hc11 h241
  obtain ⟨A0, ρ, hA0, hρ, hρ1, hblk⟩ :=
    leaf_full_block_sum_bound h2 c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 hc01 hc11 h241
  have hApos : 0 < c1 - c4 / 2 := by linarith
  have hAlt : c1 - c4 / 2 < 1 := by linarith
  have hl2 : 0 < Real.log 2 / (c1 - c4 / 2) :=
    div_pos (Real.log_pos (by norm_num)) hApos
  have hMpos : 0 < min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) :=
    lt_min (mul_pos hApos hρ) (by linarith)
  have hMle1 : min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) ≤ 1 :=
    (min_le_right _ _).trans (by linarith)
  have hγpos : 0 < min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) / 2 :=
    div_pos hMpos two_pos
  have hccpos : 0 < 8 * (Real.log 2 / (c1 - c4 / 2)) /
      min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) :=
    div_pos (mul_pos (by norm_num) hl2) hMpos
  refine ⟨A0 + 1, min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) / 2,
    8 * (Real.log 2 / (c1 - c4 / 2)) / min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)),
    by linarith, hγpos, hccpos, ?_⟩
  intro N P n hP hn hpred hbig f T hH P₁ hP₁ hP₁P
  have hPr : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hn2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  -- the threshold of the leaves is below the hypothesis on `P`
  have hcc_ge : Real.log 2 / (c1 - c4 / 2) ≤
      8 * (Real.log 2 / (c1 - c4 / 2)) /
        min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) * (n : ℝ) ^ 2 := by
    have hM1 : Real.log 2 / (c1 - c4 / 2) * min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2))
        ≤ Real.log 2 / (c1 - c4 / 2) := by nlinarith [hMle1, hl2.le]
    have hstep : Real.log 2 / (c1 - c4 / 2) ≤
        8 * (Real.log 2 / (c1 - c4 / 2)) * (n : ℝ) ^ 2 := by
      nlinarith [hn2, hl2.le]
    have hq : Real.log 2 / (c1 - c4 / 2) ≤
        (8 * (Real.log 2 / (c1 - c4 / 2)) * (n : ℝ) ^ 2) /
          min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) := by
      rw [le_div_iff₀ hMpos]
      nlinarith [hMle1, hl2.le, hstep]
    calc Real.log 2 / (c1 - c4 / 2)
        ≤ (8 * (Real.log 2 / (c1 - c4 / 2)) * (n : ℝ) ^ 2) /
            min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) := hq
      _ = 8 * (Real.log 2 / (c1 - c4 / 2)) /
            min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) * (n : ℝ) ^ 2 := by ring
  have hbig2 : Real.exp (Real.log 2 / (c1 - c4 / 2)) ≤ (P : ℝ) :=
    (Real.exp_le_exp.2 hcc_ge).trans hbig
  -- hence `P^(c1-c4/2) ≥ 2`
  have hPA2 : (2 : ℝ) ≤ (P : ℝ) ^ (c1 - c4 / 2) := by
    have hlog : Real.log 2 / (c1 - c4 / 2) ≤ Real.log (P : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos _) hbig2
      simpa using h
    have hmul : Real.log 2 ≤ (c1 - c4 / 2) * Real.log (P : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hlog hApos.le
      have h2 : (c1 - c4 / 2) * (Real.log 2 / (c1 - c4 / 2)) = Real.log 2 := by
        field_simp
        exact div_self (by linarith : c1 * 2 - c4 ≠ 0)
      rwa [h2] at h
    rw [Real.rpow_def_of_pos hPr]
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (Real.log (P : ℝ) * (c1 - c4 / 2)) := by
          apply Real.exp_le_exp.2
          linarith
  -- the block length
  set L : ℕ := ⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊ with hLdef
  have hLA : (L : ℝ) ≤ (P : ℝ) ^ (c1 - c4 / 2) :=
    Nat.floor_le (Real.rpow_nonneg hPr.le _)
  have hLA2 : (P : ℝ) ^ (c1 - c4 / 2) / 2 ≤ (L : ℝ) :=
    leaf_block_length_ge (c1 - c4 / 2) hApos hAlt.le P hbig2
  have hL1r : (1 : ℝ) ≤ (L : ℝ) := le_trans (by linarith) hLA2
  have hLpos : 0 < L := by exact_mod_cast hL1r
  have hL1 : 1 ≤ L := hLpos
  have hW0 : (0 : ℝ) ≤ A0 * (L : ℝ) ^ (1 - ρ) :=
    mul_nonneg hA0.le (Real.rpow_nonneg (by positivity) _)
  have hblk' : ∀ a : ℕ, N ≤ a → a + L ≤ N + P →
      ‖∑ x ∈ Finset.Ico a (a + L), eC (f x)‖ ≤ A0 * (L : ℝ) ^ (1 - ρ) := by
    intro a ha haL
    exact hblk N P n hP hn hpred f T hH a ha haL
  have hpart := RepairS5.block_partition_bound_full (fun x => eC (f x)) (A0 * (L : ℝ) ^ (1 - ρ))
    L hLpos hW0 N (N + P) (fun x => (norm_eC_s5d (f x)).le) hblk' P₁ N le_rfl (by omega)
  have hbook := leaf_small_bookkeeping (c1 - c4 / 2) ρ
    (min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) / 2) hApos hAlt hρ hρ1.le hγpos
    (le_refl _) n P L hn hP hbig hLA hLA2 hL1
  have hmono : (P₁ : ℝ) / (L : ℝ) ≤ ((P : ℝ) / (L : ℝ) + 1) := by
    have hle : (P₁ : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP₁P
    have hq : (P₁ : ℝ) / (L : ℝ) ≤ (P : ℝ) / (L : ℝ) :=
      div_le_div_of_nonneg_right hle (by positivity)
    linarith
  -- the leftover term `L ≤ P^A ≤ P^(1 - γ/n²)`
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hγn : min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) / 2 / (n : ℝ) ^ 2
      ≤ 1 - (c1 - c4 / 2) - min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) / 2 / (n : ℝ) ^ 2 + 
        min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) / 2 / (n : ℝ) ^ 2 := by
    have hm2 : min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) ≤ 1 - (c1 - c4 / 2) := min_le_right _ _
    have hdiv : min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) / 2 / (n : ℝ) ^ 2
        ≤ min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) / 2 := by
      apply div_le_self hγpos.le
      linarith
    linarith
  have hexp : c1 - c4 / 2 ≤ 1 - min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) / 2 / (n : ℝ) ^ 2 := by
    linarith
  have hLle : (L : ℝ) ≤ (P : ℝ) ^ (1 - min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) / 2 / (n : ℝ) ^ 2) :=
    hLA.trans (Real.rpow_le_rpow_of_exponent_le hP1 hexp)
  refine hpart.trans ?_
  calc (P₁ : ℝ) / (L : ℝ) * (A0 * (L : ℝ) ^ (1 - ρ)) + L
      ≤ ((P : ℝ) / (L : ℝ) + 1) * (A0 * (L : ℝ) ^ (1 - ρ)) + L := by
        have := mul_le_mul_of_nonneg_right hmono hW0
        linarith
    _ = A0 * (((P : ℝ) / (L : ℝ) + 1) * (L : ℝ) ^ (1 - ρ)) + L := by ring
    _ ≤ A0 * (P : ℝ) ^ (1 - min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) / 2 / (n : ℝ) ^ 2) +
          (P : ℝ) ^ (1 - min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) / 2 / (n : ℝ) ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hbook hA0.le) hLle
    _ = (A0 + 1) * (P : ℝ) ^ (1 - min ((c1 - c4 / 2) * ρ) (1 - (c1 - c4 / 2)) / 2 / (n : ℝ) ^ 2) := by
        ring

example : type_of% @LeanLab.ExceptionalSet.U1539.KaracubaSplit.leaf_small_case :=
  leaf_small_case_of_leaves

end LeanLab.ExceptionalSet.U1539.KaracubaSplit.SplitS5d

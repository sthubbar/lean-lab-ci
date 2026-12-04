import LeanLab.ExceptionalSet.REPAIR_s5_16c_long_block_partition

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

/-! ### Carried kernel checked inputs for the full block bound
The two proved block inputs of `SPLIT_leaf_small_block_sum_bound` and the whole proved
body of `SmallCaseRepair1122`, carried here because neither module is an import of this
file. No statement of this file is changed. -/

/-- PROVED input: the threshold of the saving. For `0 < c1`, `0 < c4` and `0 < rho <= 3 c4 / (4 c1)`
there is a single real `P0 >= 1` such that, for every `2 <= n < n0`, every real `P >= P0`
satisfies `8 pi (n+1) <= P^((c4/2)(n+1+rho) - c1 rho)`. The exponent is bounded below by
`(c4/2)(n+1) - c1 rho >= 3 c4/2 - 3 c4/4 = 3 c4/4 > 0` on `2 <= n`, and `n < n0` with
`n0 >= 12` leaves only the ten values `2, ..., 11`, so the supremum of `(8 pi (n+1))^(1/gamma)`
over them is attained and `P0` may be taken to be its maximum with `1`. -/
theorem leaf_block_threshold (c1 c2 c4 ρ : ℝ) (hc1 : 0 < c1) (hc4 : 0 < c4) (hρ : 0 < ρ)
    (hρc : ρ ≤ 3 * c4 / (4 * c1)) :
    ∃ P0 : ℝ, 1 ≤ P0 ∧ ∀ n : ℕ, 2 ≤ n → (n : ℝ) < karN0 c1 c2 c4 → ∀ P : ℝ, P0 ≤ P →
      8 * Real.pi * ((n : ℝ) + 1) ≤ P ^ ((c4 / 2) * ((n : ℝ) + 1 + ρ) - c1 * ρ) := by
  set g : ℝ := 3 * c4 / 4 with hg
  have hgpos : 0 < g := by rw [hg]; positivity
  set B : ℝ := 8 * Real.pi * (karN0 c1 c2 c4 + 1) with hB
  have hk : (12 : ℝ) ≤ karN0 c1 c2 c4 := le_max_left _ _
  have hBpos : 0 < B := by
    rw [hB]
    exact mul_pos (by positivity) (by linarith)
  refine ⟨max 1 (B ^ (1 / g)), le_max_left _ _, ?_⟩
  intro n hn hnk P hP
  have hP1 : 1 ≤ P := le_trans (le_max_left _ _) hP
  have hPB : B ^ (1 / g) ≤ P := le_trans (le_max_right _ _) hP
  have hc1ρ : c1 * ρ ≤ 3 * c4 / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hρc hc1.le
    have e : c1 * (3 * c4 / (4 * c1)) = 3 * c4 / 4 := by field_simp
    linarith
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hexp : g ≤ (c4 / 2) * ((n : ℝ) + 1 + ρ) - c1 * ρ := by
    have h1 : (c4 / 2) * 3 ≤ (c4 / 2) * ((n : ℝ) + 1 + ρ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [hg]
    linarith
  calc 8 * Real.pi * ((n : ℝ) + 1) ≤ B := by
        rw [hB]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (B ^ (1 / g)) ^ g := by
        rw [← Real.rpow_mul hBpos.le, one_div, inv_mul_cancel₀ hgpos.ne', Real.rpow_one]
    _ ≤ P ^ g := Real.rpow_le_rpow (Real.rpow_nonneg hBpos.le _) hPB hgpos.le
    _ ≤ P ^ ((c4 / 2) * ((n : ℝ) + 1 + ρ) - c1 * ρ) :=
        Real.rpow_le_rpow_of_exponent_le hP1 hexp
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


/-- PROVED input: the p. 248 Taylor step, with the remainder removed. On a block `[a, a+m)` inside
`[N, N+P]` of length `1 <= m <= P^(c1 - c4/2)`, with `0 < rho` and `P` above the threshold
`8 pi (n+1) <= P^((c4/2)(n+1+rho) - c1 rho)`, the block sum over `f` is at most the block sum
over the `n`-th Taylor polynomial of `f` at the left end plus half a saving
`(1/2) m^(1-rho)`. Taylor's formula bounds the remainder by `(n+1) P^(-c1(n+1)) m^(n+1)` term
by term, `m` terms of it cost `m 4 pi (n+1) P^(-c1(n+1)) m^(n+1)`, and the threshold exponent
`(c4/2)(n+1+rho) - c1 rho` is exactly what makes that at most `(1/2) m^(1-rho)`, using
`m^(n+1) <= P^((c1 - c4/2)(n+1))`. -/
theorem leaf_taylor_block_reduction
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
  exact block_sum_reduced_to_polynomial hH hP hρ ha ham hm hAm hthr

open LeanLab.ExceptionalSet.U1539

/-! ### Elementary tools -/

/-- `e(u + v) = e(u) e(v)`. -/
theorem eC_add_r1122 (u v : ℝ) : eC (u + v) = eC u * eC v := by
  unfold eC
  rw [show 2 * ↑Real.pi * Complex.I * ↑(u + v)
      = 2 * ↑Real.pi * Complex.I * ↑u + 2 * ↑Real.pi * Complex.I * ↑v by
    push_cast
    ring]
  rw [Complex.exp_add]

/-- `e(0) = 1`. -/
theorem eC_zero_r1122 : eC 0 = 1 := by
  unfold eC
  simp

/-- A sum over `range (n+1)` is its `0` term plus the sum over `Icc 1 n`. -/
theorem sum_range_succ_eq_zero_add_Icc_r1122 {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), g j = g 0 + ∑ j ∈ Finset.Icc 1 n, g j
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ, sum_range_succ_eq_zero_add_Icc_r1122 g n,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), add_assoc]

/-- PROVED. The partition of p. 248 with one fixed block length: if every block
`[a, a + L)` inside `[S, E]` has sum at most `C`, and every term has norm at most one, then
`[N, N + P₁)` inside `[S, E]` has sum at most `(P₁/L) C + L`; the last partial block, shorter
than `L`, is counted trivially. -/
theorem fixed_block_partition_r1122 (g : ℕ → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) (C : ℝ) (hC : 0 ≤ C)
    (L : ℕ) (hL : 0 < L) (S E : ℕ)
    (hblk : ∀ a : ℕ, S ≤ a → a + L ≤ E → ‖∑ x ∈ Finset.Ico a (a + L), g x‖ ≤ C) :
    ∀ P₁ N : ℕ, S ≤ N → N + P₁ ≤ E →
      ‖∑ x ∈ Finset.Ico N (N + P₁), g x‖ ≤ (P₁ : ℝ) / (L : ℝ) * C + L := by
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  intro P₁
  induction P₁ using Nat.strong_induction_on with
  | _ P₁ ih =>
    intro N hSN hNE
    rcases Nat.lt_or_ge P₁ L with hPL | hLP
    · have h1 : ‖∑ x ∈ Finset.Ico N (N + P₁), g x‖ ≤ P₁ := by
        calc ‖∑ x ∈ Finset.Ico N (N + P₁), g x‖ ≤ ∑ x ∈ Finset.Ico N (N + P₁), ‖g x‖ :=
              norm_sum_le _ _
          _ ≤ ∑ x ∈ Finset.Ico N (N + P₁), (1 : ℝ) := Finset.sum_le_sum (fun x _ => hg x)
          _ = P₁ := by simp
      have h2 : (P₁ : ℝ) ≤ L := by exact_mod_cast hPL.le
      have h3 : 0 ≤ (P₁ : ℝ) / (L : ℝ) * C := by positivity
      linarith
    · have hsplit : ∑ x ∈ Finset.Ico N (N + P₁), g x
          = ∑ x ∈ Finset.Ico N (N + L), g x + ∑ x ∈ Finset.Ico (N + L) (N + P₁), g x :=
        (Finset.sum_Ico_consecutive g (by omega : N ≤ N + L) (by omega : N + L ≤ N + P₁)).symm
      rw [hsplit]
      have hfirst := hblk N hSN (by omega)
      have htail := ih (P₁ - L) (by omega) (N + L) (by omega) (by omega)
      rw [show N + L + (P₁ - L) = N + P₁ by omega] at htail
      have hcast : ((P₁ - L : ℕ) : ℝ) = (P₁ : ℝ) - (L : ℝ) := by
        push_cast [Nat.cast_sub hLP]
        ring
      rw [hcast] at htail
      have harith : ((P₁ : ℝ) - L) / L * C + C = (P₁ : ℝ) / L * C := by
        field_simp
        ring
      calc ‖∑ x ∈ Finset.Ico N (N + L), g x + ∑ x ∈ Finset.Ico (N + L) (N + P₁), g x‖
          ≤ ‖∑ x ∈ Finset.Ico N (N + L), g x‖ + ‖∑ x ∈ Finset.Ico (N + L) (N + P₁), g x‖ :=
            norm_add_le _ _
        _ ≤ C + (((P₁ : ℝ) - L) / L * C + L) := add_le_add hfirst htail
        _ = (P₁ : ℝ) / (L : ℝ) * C + L := by rw [← harith]; ring

/-! ### Taylor's formula at the left end of a block, p. 248 -/

/-- PROVED. Karacuba p. 248, `f(x + y) = B_0 + B_1 y + ... + B_n y^n + R` with
`B_s = f^(s)(x)/s!`: the `n`-th Taylor polynomial of `f` at the left end `a` of a block
`[a, a + m]` inside `[N, N + P]`, written out with the ordinary derivatives of `f` at `a`. -/
theorem taylor_expand_r1122 {c0 c1 c2 c3 : ℝ} {N P n : ℕ} {f : ℝ → ℝ} {T : Finset ℕ}
    (hH : KarHyp c0 c1 c2 c3 N P n f T) {a m : ℕ} (ha : N ≤ a) (ham : a + m ≤ N + P)
    (hm : 1 ≤ m) (y : ℝ) :
    taylorWithinEval f n (Set.Icc (a : ℝ) ((a : ℝ) + (m : ℝ))) (a : ℝ) ((a : ℝ) + y) =
      ∑ j ∈ Finset.range (n + 1), iteratedDeriv j f a / (j.factorial : ℝ) * y ^ j := by
  obtain ⟨U, hUopen, hUI, hCf⟩ := hH.1
  have haR : (N : ℝ) ≤ a := by exact_mod_cast ha
  have hamR : (a : ℝ) + m ≤ N + P := by exact_mod_cast ham
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hu : UniqueDiffOn ℝ (Set.Icc (a : ℝ) ((a : ℝ) + (m : ℝ))) :=
    uniqueDiffOn_Icc (by linarith)
  have haI : (a : ℝ) ∈ Set.Icc (a : ℝ) ((a : ℝ) + (m : ℝ)) := ⟨le_rfl, by linarith⟩
  have haU : (a : ℝ) ∈ U := hUI ⟨haR, by linarith⟩
  rw [taylor_within_apply]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hjn : j ≤ n + 1 := by have := Finset.mem_range.1 hj; omega
  have hcont : ContDiffAt ℝ j f a :=
    (hCf.contDiffAt (hUopen.mem_nhds haU)).of_le (by exact_mod_cast hjn)
  rw [iteratedDerivWithin_eq_iteratedDeriv hu hcont haI, smul_eq_mul, add_sub_cancel_left,
    div_eq_mul_inv]
  ring

/-! ### The Weyl sum input, Lemma 2 at one coefficient -/

/-- Dirichlet approximation with a denominator bound, from Mathlib: for `Q > 0` and real `α`
there are `A` and `q` with `gcd A q = 1`, `1 ≤ q ≤ Q` and `|α - A/q| ≤ 1/(Q q)`. The same
statement as a private lemma of `SPLIT_leaf_small_case`, restated here since that one cannot
be imported. -/
theorem exists_rat_approx_r1122 (α : ℝ) (Q : ℕ) (hQ : 0 < Q) :
    ∃ (A : ℤ) (q : ℕ), Int.gcd A q = 1 ∧ 1 ≤ q ∧ q ≤ Q ∧
      |α - (A : ℝ) / (q : ℝ)| ≤ 1 / ((Q : ℝ) * (q : ℝ)) := by
  obtain ⟨r, h1, h2⟩ := Real.exists_rat_abs_sub_le_and_den_le α hQ
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hdpos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hle : (Q : ℝ) * (r.den : ℝ) ≤ ((Q : ℝ) + 1) * (r.den : ℝ) := by nlinarith
  have hmono : 1 / (((Q : ℝ) + 1) * (r.den : ℝ)) ≤ 1 / ((Q : ℝ) * (r.den : ℝ)) :=
    one_div_le_one_div_of_le (mul_pos hQpos hdpos) hle
  refine ⟨r.num, r.den, r.reduced, r.den_pos, h2, ?_⟩
  have hr : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
    rw [Rat.cast_def]
  rw [← hr]
  exact h1.trans hmono

/-- PROVED. Karacuba p. 248, display `B_s = a/Q_s + θ_s/Q_s², |Q_s| ≤ P^(c2 s)`, by
Dirichlet's theorem. The paper prints the numerator as `1`; it is an integer `a` coprime to
`Q_s`, as Lemma 2 asks. For `P` past a threshold depending on `c2, c3` only, every real `β`
with `P^(-c2 s) ≤ |β| ≤ P^(-c3 s)`, `s ≥ 1`, has `β = a/q + θ/q²` with `gcd(a, q) = 1`,
`|θ| ≤ 1`, `1 < q ≤ 2 P^(c2 s)`, and also `q ≥ P^(c3 s)/2`, the lower bound that makes `τ` of
Lemma 2 positive. Dirichlet at level `Q = ⌊P^(c2 s)⌋ + 1 > P^(c2 s)`; `q = 1` is excluded since
then `a = 0` by `|β| < 1/2` and `|β| ≤ 1/Q < P^(-c2 s)`; the lower bound follows from
`1/q ≤ |a/q| ≤ |β| + 1/(2q)`. -/
theorem dirichlet_coefficient_r1122 :
    ∀ c2 c3 : ℝ, 0 < c2 → 0 < c3 →
      ∃ P0 : ℝ, 1 ≤ P0 ∧ ∀ P : ℕ, P0 ≤ (P : ℝ) → ∀ s : ℕ, 1 ≤ s → ∀ β : ℝ,
        (P : ℝ) ^ (-(c2 * (s : ℝ))) ≤ |β| → |β| ≤ (P : ℝ) ^ (-(c3 * (s : ℝ))) →
        ∃ (a : ℤ) (q : ℕ) (θ : ℝ), Int.gcd a q = 1 ∧ 1 < q ∧
          (q : ℝ) ≤ 2 * (P : ℝ) ^ (c2 * (s : ℝ)) ∧ (P : ℝ) ^ (c3 * (s : ℝ)) / 2 ≤ (q : ℝ) ∧
          |θ| ≤ 1 ∧ β = (a : ℝ) / (q : ℝ) + θ / (q : ℝ) ^ 2 := by
  intro c2 c3 hc2 hc3
  refine ⟨max ((4 : ℝ) ^ (1 / c3)) 1, le_max_right _ _, ?_⟩
  intro P hP s hs β hlow hupp
  have hP1 : (1 : ℝ) ≤ P := le_trans (le_max_right _ _) hP
  have hP4 : (4 : ℝ) ^ (1 / c3) ≤ P := le_trans (le_max_left _ _) hP
  have hPpos : (0 : ℝ) < P := by linarith
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hPc3 : (4 : ℝ) ≤ (P : ℝ) ^ (c3 * (s : ℝ)) := by
    calc (4 : ℝ) = ((4 : ℝ) ^ (1 / c3)) ^ c3 := by
          rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hc3.ne', Real.rpow_one]
      _ ≤ (P : ℝ) ^ c3 := Real.rpow_le_rpow (by positivity) hP4 hc3.le
      _ ≤ (P : ℝ) ^ (c3 * (s : ℝ)) := Real.rpow_le_rpow_of_exponent_le hP1 (by nlinarith)
  set Y := (P : ℝ) ^ (c3 * (s : ℝ)) with hYdef
  have hYpos : 0 < Y := by linarith
  rw [Real.rpow_neg hPpos.le, ← hYdef] at hupp
  have hβ4 : |β| ≤ 1 / 4 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 4) hPc3
    rw [one_div]; linarith
  set X := (P : ℝ) ^ (c2 * (s : ℝ)) with hXdef
  have hX1 : 1 ≤ X := Real.one_le_rpow hP1 (by positivity)
  rw [Real.rpow_neg hPpos.le, ← hXdef] at hlow
  set Q := ⌊X⌋₊ + 1 with hQdef
  have hQX : X < (Q : ℝ) := by
    rw [hQdef]; push_cast; exact Nat.lt_floor_add_one X
  have hQle : (Q : ℝ) ≤ X + 1 := by
    rw [hQdef]; push_cast; linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ X)]
  have hQ2 : (2 : ℝ) ≤ (Q : ℝ) := by
    have : (1 : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by exact_mod_cast hX1)
    rw [hQdef]; push_cast; linarith
  have hQpos : (0 : ℝ) < (Q : ℝ) := by linarith
  have h1Q : 1 / (Q : ℝ) < X⁻¹ := by
    rw [one_div]; exact inv_strictAnti₀ (by linarith) hQX
  obtain ⟨a, q, hgcd, hq1, hqQ, herr⟩ := exists_rat_approx_r1122 β Q (Nat.succ_pos _)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hqQr : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
  -- `a ≠ 0`
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, zero_div, sub_zero] at herr
    have : 1 / ((Q : ℝ) * (q : ℝ)) ≤ 1 / (Q : ℝ) := by
      apply one_div_le_one_div_of_le hQpos
      nlinarith [(by exact_mod_cast hq1 : (1 : ℝ) ≤ (q : ℝ))]
    linarith
  have haabs : (1 : ℝ) ≤ |(a : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs ha0
  -- `q ≥ 2`
  have hq2 : 1 < q := by
    by_contra hcon
    have hq : q = 1 := by omega
    rw [hq, Nat.cast_one, div_one, mul_one] at herr
    have h12 : 1 / (Q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hQ2
    have : |(a : ℝ)| ≤ |β| + |β - (a : ℝ)| := by
      have := abs_sub_abs_le_abs_sub (a : ℝ) β
      rw [abs_sub_comm] at this
      linarith
    linarith
  refine ⟨a, q, (q : ℝ) ^ 2 * (β - (a : ℝ) / (q : ℝ)), hgcd, hq2, ?_, ?_, ?_, ?_⟩
  · linarith
  · -- the lower bound `q ≥ Y/2`
    have hfar : 1 / (q : ℝ) ≤ |(a : ℝ) / (q : ℝ)| := by
      rw [abs_div, abs_of_pos hqpos]
      exact div_le_div_of_nonneg_right haabs hqpos.le
    have hnear : |(a : ℝ) / (q : ℝ)| ≤ |β| + 1 / ((Q : ℝ) * (q : ℝ)) := by
      have := abs_sub_abs_le_abs_sub ((a : ℝ) / (q : ℝ)) β
      rw [abs_sub_comm] at this
      linarith
    have hQq : 1 / ((Q : ℝ) * (q : ℝ)) ≤ 1 / (2 * (q : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hhalf : 1 / (2 * (q : ℝ)) ≤ Y⁻¹ := by
      have e : 1 / (q : ℝ) = 1 / (2 * (q : ℝ)) + 1 / (2 * (q : ℝ)) := by field_simp; ring
      linarith
    rw [one_div] at hhalf
    have := (inv_le_inv₀ (by positivity) hYpos).1 hhalf
    linarith
  · -- `|θ| ≤ 1`
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (q : ℝ) ^ 2 * |β - (a : ℝ) / (q : ℝ)| ≤ (q : ℝ) ^ 2 * (1 / ((Q : ℝ) * (q : ℝ))) :=
          mul_le_mul_of_nonneg_left herr (by positivity)
      _ = (q : ℝ) / (Q : ℝ) := by field_simp
      _ ≤ 1 := (div_le_one hQpos).2 hqQr
  · field_simp
    ring

/-- A threshold `P ≥ 2^(k/e)` in logarithmic form: `k log 2 ≤ e log P`. -/
theorem log_ge_of_two_rpow_le_r1122 {k e P : ℝ} (he : 0 < e) (h : (2 : ℝ) ^ (k / e) ≤ P) :
    k * Real.log 2 ≤ e * Real.log P := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k / e) := Real.rpow_pos_of_pos (by norm_num) _
  have h1 := Real.log_le_log hpos h
  rw [Real.log_rpow (by norm_num)] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 he.le
  have e1 : e * (k / e * Real.log 2) = k * Real.log 2 := by field_simp
  linarith

/-- PROVED. Karacuba p. 248, `|Q_s| ≤ P^(c2 s) < P2^s` and "it is easy to see that `τ`
of this lemma is some positive constant". With the fixed block length `M`,
`P^(c1 - c4/2)/4 ≤ M ≤ P^(c1 - c4/2)`, and a denominator `P^(c3 s)/2 ≤ q ≤ 2 P^(c2 s)`,
`2 ≤ s ≤ n < n0`, for `P` past a threshold: `q < M^s`, because `c2 < c1 - c4/2`, and the
parameter `τ` of Lemma 2, p. 243, taken at `P := M`, `r := s`, lies in `[τ0, 1]` with `τ0 > 0`
depending on `c1, ..., c4` only. In the range `q ≤ M`, `τ = log q/log M ≥ c3 s/(2 (c1 - c4/2))`
roughly; in `M < q ≤ M^(s-1)`, `τ = 1`; in `M^(s-1) < q < M^s`,
`τ = s - log q/log M ≥ s (1 - c2/(c1 - c4/2))` roughly. -/
theorem tau_range_r1122 :
    ∀ c1 c2 c3 c4 : ℝ, 0 < c1 → 0 < c2 → 0 < c3 → 0 < c4 → c1 < 1 → c2 + c4 < c1 →
      ∃ τ0 P0 : ℝ, 0 < τ0 ∧ τ0 ≤ 1 ∧ 1 ≤ P0 ∧
        ∀ (P n s M q : ℕ), 2 ≤ s → s ≤ n → (n : ℝ) < karN0 c1 c2 c4 → P0 ≤ (P : ℝ) →
          (P : ℝ) ^ (c1 - c4 / 2) / 4 ≤ (M : ℝ) → (M : ℝ) ≤ (P : ℝ) ^ (c1 - c4 / 2) →
          (P : ℝ) ^ (c3 * (s : ℝ)) / 2 ≤ (q : ℝ) → (q : ℝ) ≤ 2 * (P : ℝ) ^ (c2 * (s : ℝ)) →
          (q : ℝ) < (M : ℝ) ^ s ∧ τ0 ≤ karTau (M : ℝ) (q : ℝ) s ∧ karTau (M : ℝ) (q : ℝ) s ≤ 1 := by
  intro c1 c2 c3 c4 hc1 hc2 hc3 hc4 hc11 h241
  set A := c1 - c4 / 2 with hAdef
  have hA : 0 < A := by linarith
  set d := A - c2 with hddef
  have hd : 0 < d := by linarith
  set τ0 := min (min (c3 / A) (d / A)) 1 with hτ0def
  have hτ0pos : 0 < τ0 := lt_min (lt_min (div_pos hc3 hA) (div_pos hd hA)) one_pos
  have hτ0c3 : τ0 * A ≤ c3 := by
    have : τ0 ≤ c3 / A := le_trans (min_le_left _ _) (min_le_left _ _)
    have := mul_le_mul_of_nonneg_right this hA.le
    rwa [div_mul_cancel₀ _ hA.ne'] at this
  have hτ0d : τ0 * A ≤ d := by
    have : τ0 ≤ d / A := le_trans (min_le_left _ _) (min_le_right _ _)
    have := mul_le_mul_of_nonneg_right this hA.le
    rwa [div_mul_cancel₀ _ hA.ne'] at this
  set P0 := max (max ((2 : ℝ) ^ (4 / A)) ((2 : ℝ) ^ (6 / d))) (max ((2 : ℝ) ^ (1 / c3)) 1)
    with hP0def
  refine ⟨τ0, P0, hτ0pos, min_le_right _ _, le_trans (le_max_right _ _) (le_max_right _ _), ?_⟩
  intro P n s M q hs2 hsn hn0 hP hM4 hMA hqlow hqup
  have hP1 : (1 : ℝ) ≤ P := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hP
  have hPpos : (0 : ℝ) < P := by linarith
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set lam := Real.log (P : ℝ) with hlamdef
  have hlam : 0 ≤ lam := Real.log_nonneg hP1
  have hAl : 4 * Real.log 2 ≤ A * lam := log_ge_of_two_rpow_le_r1122 hA
    (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hP)
  have hdl : 6 * Real.log 2 ≤ d * lam := log_ge_of_two_rpow_le_r1122 hd
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hP)
  have hcl : 1 * Real.log 2 ≤ c3 * lam := log_ge_of_two_rpow_le_r1122 hc3
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hP)
  have hsR : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
  -- logarithms of `M` and `q`
  have hPA : 0 < (P : ℝ) ^ A := Real.rpow_pos_of_pos hPpos _
  have hlogPA : Real.log ((P : ℝ) ^ A) = A * lam := Real.log_rpow hPpos _
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hMpos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM4
  have hlogMlo : A * lam - 2 * Real.log 2 ≤ Real.log (M : ℝ) := by
    have := Real.log_le_log (by positivity) hM4
    rw [Real.log_div hPA.ne' (by norm_num), hlogPA, hlog4] at this
    exact this
  have hlogMhi : Real.log (M : ℝ) ≤ A * lam := by
    have := Real.log_le_log hMpos hMA
    rwa [hlogPA] at this
  have hlogM : 0 < Real.log (M : ℝ) := by linarith
  have hY : 0 < (P : ℝ) ^ (c3 * (s : ℝ)) := Real.rpow_pos_of_pos hPpos _
  have hX : 0 < (P : ℝ) ^ (c2 * (s : ℝ)) := Real.rpow_pos_of_pos hPpos _
  have hqpos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (by positivity) hqlow
  have hlogqlo : c3 * (s : ℝ) * lam - Real.log 2 ≤ Real.log (q : ℝ) := by
    have := Real.log_le_log (by positivity) hqlow
    rwa [Real.log_div hY.ne' (by norm_num), Real.log_rpow hPpos] at this
  have hlogqhi : Real.log (q : ℝ) ≤ c2 * (s : ℝ) * lam + Real.log 2 := by
    have := Real.log_le_log hqpos hqup
    rwa [Real.log_mul (by norm_num) hX.ne', Real.log_rpow hPpos, add_comm] at this
  -- `q < M^s`
  have hlogMs : Real.log ((M : ℝ) ^ s) = (s : ℝ) * Real.log (M : ℝ) := Real.log_pow _ _
  have hqlt : Real.log (q : ℝ) < Real.log ((M : ℝ) ^ s) := by
    rw [hlogMs]
    have h1 : (s : ℝ) * (A * lam - 2 * Real.log 2) ≤ (s : ℝ) * Real.log (M : ℝ) :=
      mul_le_mul_of_nonneg_left hlogMlo (by linarith)
    have h2 : (s : ℝ) * (6 * Real.log 2) ≤ (s : ℝ) * (d * lam) :=
      mul_le_mul_of_nonneg_left hdl (by linarith)
    have e1 : (s : ℝ) * (A * lam - 2 * Real.log 2) =
        c2 * (s : ℝ) * lam + (s : ℝ) * (d * lam) - 2 * (s : ℝ) * Real.log 2 := by
      rw [hddef]; ring
    nlinarith
  have hqM : (q : ℝ) < (M : ℝ) ^ s := (Real.log_lt_log_iff hqpos (by positivity)).1 hqlt
  refine ⟨hqM, ?_⟩
  unfold karTau
  split_ifs with h1 h2
  · -- `q ≤ M`: `τ = log q / log M`
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hlogM]
      have k1 : τ0 * Real.log (M : ℝ) ≤ τ0 * (A * lam) :=
        mul_le_mul_of_nonneg_left hlogMhi hτ0pos.le
      have k2 : τ0 * (A * lam) ≤ c3 * lam := by
        have := mul_le_mul_of_nonneg_right hτ0c3 hlam
        linarith [this]
      have k3 : 2 * (c3 * lam) ≤ c3 * (s : ℝ) * lam := by
        have := mul_le_mul_of_nonneg_right hsR (by positivity : (0 : ℝ) ≤ c3 * lam)
        linarith
      linarith
    · rw [div_le_one hlogM]
      exact Real.log_le_log hqpos h1
  · exact ⟨min_le_right _ _, le_rfl⟩
  · -- `M^(s-1) < q < M^s`: `τ = s - log q / log M`
    push Not at h1 h2
    have hlogMs1 : Real.log ((M : ℝ) ^ (s - 1)) = ((s : ℝ) - 1) * Real.log (M : ℝ) := by
      rw [Real.log_pow]; push_cast [Nat.cast_sub (by omega : 1 ≤ s)]; ring
    have hgt : ((s : ℝ) - 1) * Real.log (M : ℝ) < Real.log (q : ℝ) := by
      rw [← hlogMs1]
      exact Real.log_lt_log (by positivity) h2
    refine ⟨?_, ?_⟩
    · have key : Real.log (q : ℝ) ≤ ((s : ℝ) - τ0) * Real.log (M : ℝ) := by
        have hsτ : 0 ≤ (s : ℝ) - τ0 := by linarith [min_le_right (min (c3 / A) (d / A)) 1]
        have k1 : ((s : ℝ) - τ0) * (A * lam - 2 * Real.log 2) ≤
            ((s : ℝ) - τ0) * Real.log (M : ℝ) := mul_le_mul_of_nonneg_left hlogMlo hsτ
        have k2 : τ0 * A * lam ≤ d * lam := mul_le_mul_of_nonneg_right hτ0d hlam
        have k3 : ((s : ℝ) - 1) * (6 * Real.log 2) ≤ ((s : ℝ) - 1) * (d * lam) :=
          mul_le_mul_of_nonneg_left hdl (by linarith)
        have e1 : ((s : ℝ) - τ0) * (A * lam - 2 * Real.log 2) =
            (s : ℝ) * (c2 * lam) + (s : ℝ) * (d * lam) - 2 * (s : ℝ) * Real.log 2
              - τ0 * A * lam + 2 * τ0 * Real.log 2 := by
          rw [hddef]; ring
        have k4 : 0 ≤ τ0 * Real.log 2 := by positivity
        have k5 : 2 * Real.log 2 ≤ (s : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hsR hL2.le
        linarith
      have : Real.log (q : ℝ) / Real.log (M : ℝ) ≤ (s : ℝ) - τ0 := by
        rw [div_le_iff₀ hlogM]; exact key
      linarith
    · have : (s : ℝ) - 1 < Real.log (q : ℝ) / Real.log (M : ℝ) := by
        rw [lt_div_iff₀ hlogM]; exact hgt
      linarith

/-- PROVED. Karacuba p. 248, "recalling that `n < n0`": the bound of Lemma 2, p. 243-244,
`(8n)^(0.5 n l) m^(2ρ/τ) P^(1-ρ)` with `m = 1`, `l = log (12 n (n+1)/τ)` and
`ρ = τ/(3 n² l)`, is at most `K M^(1 - ρ0)` with `K` and `ρ0 ∈ (0, 1)` depending on `τ0` and
`n0` only, uniformly over `2 ≤ n < n0` and `τ0 ≤ τ ≤ 1`, for every `M ≥ 1`: `l` is at most
`log (12 n0 (n0+1)/τ0)` and `ρ` at least `τ0/(3 n0² log (12 n0 (n0+1)/τ0))`. -/
theorem lemma2_constants_r1122 :
    ∀ τ0 n0 : ℝ, 0 < τ0 → τ0 ≤ 1 →
      ∃ K ρ : ℝ, 0 < K ∧ 0 < ρ ∧ ρ < 1 ∧
        ∀ (n : ℕ) (τ M : ℝ), 2 ≤ n → (n : ℝ) < n0 → τ0 ≤ τ → τ ≤ 1 → 1 ≤ M →
          (8 * (n : ℝ)) ^ (0.5 * (n : ℝ) * Real.log (12 * (n : ℝ) * ((n : ℝ) + 1) / τ)) *
              M ^ (1 - τ / (3 * (n : ℝ) ^ 2 * Real.log (12 * (n : ℝ) * ((n : ℝ) + 1) / τ)))
            ≤ K * M ^ (1 - ρ) := by
  intro τ0 n0 hτ0 hτ01
  set N0 : ℝ := max n0 2 with hN0def
  have hN02 : (2 : ℝ) ≤ N0 := le_max_right _ _
  set l0 := Real.log (12 * N0 * (N0 + 1) / τ0) with hl0def
  have hbig0 : (1 : ℝ) < 12 * N0 * (N0 + 1) / τ0 := by
    rw [lt_div_iff₀ hτ0]
    nlinarith
  have hl0 : 0 < l0 := Real.log_pos hbig0
  set ρ0 := min (τ0 / (3 * N0 ^ 2 * l0)) (1 / 2) with hρ0def
  have hρ0pos : 0 < ρ0 := lt_min (by positivity) (by norm_num)
  have hρ0le : ρ0 ≤ τ0 / (3 * N0 ^ 2 * l0) := min_le_left _ _
  have hρ0half : ρ0 ≤ 1 / 2 := min_le_right _ _
  refine ⟨(8 * N0) ^ (0.5 * N0 * l0), ρ0, by positivity, hρ0pos, by linarith, ?_⟩
  intro n τ M hn hnn0 hτ0τ hτ1 hM
  have hτ : 0 < τ := lt_of_lt_of_le hτ0 hτ0τ
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnN0 : (n : ℝ) ≤ N0 := le_trans hnn0.le (le_max_left _ _)
  have hx : (1 : ℝ) < 12 * (n : ℝ) * ((n : ℝ) + 1) / τ := by
    rw [lt_div_iff₀ hτ]
    nlinarith
  have hl : 0 < Real.log (12 * (n : ℝ) * ((n : ℝ) + 1) / τ) := Real.log_pos hx
  have hxle : 12 * (n : ℝ) * ((n : ℝ) + 1) / τ ≤ 12 * N0 * (N0 + 1) / τ0 := by
    have h1 : 12 * (n : ℝ) * ((n : ℝ) + 1) ≤ 12 * N0 * (N0 + 1) := by nlinarith
    calc 12 * (n : ℝ) * ((n : ℝ) + 1) / τ ≤ 12 * (n : ℝ) * ((n : ℝ) + 1) / τ0 :=
          div_le_div_of_nonneg_left (by positivity) hτ0 hτ0τ
      _ ≤ 12 * N0 * (N0 + 1) / τ0 := div_le_div_of_nonneg_right h1 hτ0.le
  have hll0 : Real.log (12 * (n : ℝ) * ((n : ℝ) + 1) / τ) ≤ l0 :=
    Real.log_le_log (by linarith) hxle
  set l := Real.log (12 * (n : ℝ) * ((n : ℝ) + 1) / τ) with hldef
  -- the constant
  have hexp : 0.5 * (n : ℝ) * l ≤ 0.5 * N0 * l0 := by
    have := mul_le_mul hnN0 hll0 hl.le (by linarith)
    nlinarith
  have hK1 : (8 * (n : ℝ)) ^ (0.5 * (n : ℝ) * l) ≤ (8 * N0) ^ (0.5 * N0 * l0) :=
    calc (8 * (n : ℝ)) ^ (0.5 * (n : ℝ) * l) ≤ (8 * (n : ℝ)) ^ (0.5 * N0 * l0) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
      _ ≤ (8 * N0) ^ (0.5 * N0 * l0) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  -- the saving
  have hden : 3 * (n : ℝ) ^ 2 * l ≤ 3 * N0 ^ 2 * l0 := by
    have h1 : (n : ℝ) ^ 2 ≤ N0 ^ 2 := by nlinarith
    have := mul_le_mul h1 hll0 hl.le (by positivity)
    nlinarith
  have hρle : ρ0 ≤ τ / (3 * (n : ℝ) ^ 2 * l) :=
    le_trans hρ0le (div_le_div₀ hτ.le hτ0τ (by positivity) hden)
  have hM2 : M ^ (1 - τ / (3 * (n : ℝ) ^ 2 * l)) ≤ M ^ (1 - ρ0) :=
    Real.rpow_le_rpow_of_exponent_le hM (by linarith)
  exact mul_le_mul hK1 hM2 (by positivity) (by positivity)

/-- PROVED from `KarLemma2` and the three pieces above. Karacuba p. 248, the application of
Lemma 2 to the last trigonometric sum `Σ_y e(B_1 y + ... + B_n y^n)` at one `s ∈ T`. The block
length is `M` with `P^(c1 - c4/2)/4 ≤ M ≤ P^(c1 - c4/2)`: the LOWER bound is what makes
`Q_s ≤ P^(c2 s) < M^s` hold. Stated for an arbitrary coefficient sequence `B` with one index
`2 ≤ s ≤ n` satisfying hypothesis b) of p. 244 at that index; `ρ`, `K` and `P0` depend on
`c0, ..., c4` only, uniformly over `2 ≤ n < n0`. Lemma 2 is used with its `n` equal to ours,
its top coefficient `α_{n+1} = 0`, `m = 1`, `P := M` and `r := s`. -/
theorem lemma2_block_core_r1122 (h2 : KarLemma2) :
    ∀ c0 c1 c2 c3 c4 : ℝ, 0 < c0 → 0 < c1 → 0 < c2 → 0 < c3 → 0 < c4 →
      c0 < 1 → c1 < 1 → c2 + c4 < c1 →
      ∃ ρ K P0 : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < K ∧ 1 ≤ P0 ∧
        ∀ P n : ℕ, 2 ≤ n → (n : ℝ) < karN0 c1 c2 c4 → P0 ≤ (P : ℝ) →
          ∀ (B : ℕ → ℝ) (s : ℕ), 2 ≤ s → s ≤ n →
            (P : ℝ) ^ (-(c2 * s)) ≤ |B s| → |B s| ≤ (P : ℝ) ^ (-(c3 * s)) →
            ∀ M : ℕ, (P : ℝ) ^ (c1 - c4 / 2) / 4 ≤ (M : ℝ) →
              (M : ℝ) ≤ (P : ℝ) ^ (c1 - c4 / 2) →
              ‖∑ y ∈ Finset.Icc 1 M, eC (∑ j ∈ Finset.Icc 1 n, B j * (y : ℝ) ^ j)‖ ≤
                K * (M : ℝ) ^ (1 - ρ) := by
  intro c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 hc01 hc11 h241
  obtain ⟨P0d, hP0d, hdir⟩ := dirichlet_coefficient_r1122 c2 c3 hc2 hc3
  obtain ⟨τ0, P0t, hτ0, hτ01, hP0t, htau⟩ :=
    tau_range_r1122 c1 c2 c3 c4 hc1 hc2 hc3 hc4 hc11 h241
  obtain ⟨K, ρ, hK, hρ, hρ1, hconst⟩ := lemma2_constants_r1122 τ0 (karN0 c1 c2 c4) hτ0 hτ01
  refine ⟨ρ, K, max P0d P0t, hρ, hρ1, hK, le_trans hP0d (le_max_left _ _), ?_⟩
  intro P n hn hn0 hP B s hs2 hsn hlow hupp M hM4 hMA
  obtain ⟨a, q, θ, hgcd, hq1, hqup, hqlow, hθ, hα⟩ :=
    hdir P (le_trans (le_max_left _ _) hP) s (by omega) (B s) hlow hupp
  obtain ⟨hqM, hτlo, hτhi⟩ :=
    htau P n s M q hs2 hsn hn0 (le_trans (le_max_right _ _) hP) hM4 hMA hqlow hqup
  have hq1r : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · exfalso
      rw [h, Nat.cast_zero, zero_pow (by omega)] at hqM
      linarith
    · exact h
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMpos
  set α : ℕ → ℝ := fun j => if j ≤ n then B j else 0 with hαdef
  have hαs : α s = (a : ℝ) / (q : ℝ) + θ / (q : ℝ) ^ 2 := by
    simp only [hαdef, if_pos hsn]
    exact hα
  have hL2 : ‖∑ x ∈ Finset.Icc 1 M,
        eC (((1 : ℕ) : ℝ) * ∑ j ∈ Finset.Icc 1 (n + 1), α j * (x : ℝ) ^ j)‖ <
      (8 * n : ℝ) ^ (0.5 * n * Real.log (12 * n * (n + 1) / karTau (M : ℝ) (q : ℝ) s)) *
        ((1 : ℕ) : ℝ) ^ (2 * (karTau (M : ℝ) (q : ℝ) s /
          (3 * (n : ℝ) ^ 2 * Real.log (12 * n * (n + 1) / karTau (M : ℝ) (q : ℝ) s))) /
          karTau (M : ℝ) (q : ℝ) s) *
        (M : ℝ) ^ (1 - karTau (M : ℝ) (q : ℝ) s /
          (3 * (n : ℝ) ^ 2 * Real.log (12 * n * (n + 1) / karTau (M : ℝ) (q : ℝ) s))) :=
    h2 n 1 M (by omega) one_pos hMpos α s hs2 (by omega) a q θ hgcd hq1 hqM hθ hαs
  have hsum : ∑ x ∈ Finset.Icc 1 M,
        eC (((1 : ℕ) : ℝ) * ∑ j ∈ Finset.Icc 1 (n + 1), α j * (x : ℝ) ^ j) =
      ∑ y ∈ Finset.Icc 1 M, eC (∑ j ∈ Finset.Icc 1 n, B j * (y : ℝ) ^ j) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    congr 1
    rw [Nat.cast_one, one_mul, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have htop : α (n + 1) = 0 := by
      simp only [hαdef]
      rw [if_neg (by omega)]
    rw [htop, zero_mul, add_zero]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjn : j ≤ n := (Finset.mem_Icc.1 hj).2
    simp only [hαdef, if_pos hjn]
  rw [hsum, Nat.cast_one, Real.one_rpow, mul_one] at hL2
  have hc := hconst n (karTau (M : ℝ) (q : ℝ) s) (M : ℝ) hn hn0 hτlo hτhi hM1
  exact le_trans hL2.le hc

/-! ### The block estimate at the one fixed length -/

/-- PROVED from `lemma2_block_core_r1122` and `taylor_expand_r1122`. The corrected form
of `leaf_polynomial_block_sum`: the same polynomial block sum, but only for the one fixed block
length `L = ⌊P^(c1 - c4/2)⌋₊` of p. 248 and `P` past a threshold. The `y = 0` term and the
unimodular factor `e(B_0)` are split off, and Lemma 2 runs over `y ∈ [1, L - 1]`. -/
theorem fixed_polynomial_block_sum_r1122 (h2 : KarLemma2) :
    ∀ c0 c1 c2 c3 c4 : ℝ, 0 < c0 → 0 < c1 → 0 < c2 → 0 < c3 → 0 < c4 →
      c0 < 1 → c1 < 1 → c2 + c4 < c1 →
      ∃ ρ K P0 : ℝ, 0 < ρ ∧ ρ < 1 ∧ ρ ≤ 3 * c4 / (4 * c1) ∧ 0 < K ∧ 1 ≤ P0 ∧
        ∀ N P n : ℕ, 2 ≤ n → (n : ℝ) < karN0 c1 c2 c4 → P0 ≤ (P : ℝ) →
          ∀ (f : ℝ → ℝ) (T : Finset ℕ), KarHyp c0 c1 c2 c3 N P n f T →
            ∀ a : ℕ, N ≤ a → a + ⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊ ≤ N + P →
              ‖∑ y ∈ Finset.range ⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊,
                eC (taylorWithinEval f n
                  (Set.Icc (a : ℝ) ((a : ℝ) + (⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊ : ℝ))) (a : ℝ)
                  ((a : ℝ) + (y : ℝ)))‖ ≤
                K * (⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊ : ℝ) ^ (1 - ρ) := by
  intro c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 hc01 hc11 h241
  obtain ⟨ρ, K, P0, hρ, hρ1, hK, hP0, hcore⟩ :=
    lemma2_block_core_r1122 h2 c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 hc01 hc11 h241
  set A := c1 - c4 / 2 with hAdef
  have hA : 0 < A := by linarith
  set ρ' := min ρ (3 * c4 / (4 * c1)) with hρ'def
  have hρ'pos : 0 < ρ' := lt_min hρ (by positivity)
  have hρ'ρ : ρ' ≤ ρ := min_le_left _ _
  refine ⟨ρ', K + 1, max P0 ((4 : ℝ) ^ (1 / A)), hρ'pos, lt_of_le_of_lt hρ'ρ hρ1,
    min_le_right _ _, by linarith, le_trans hP0 (le_max_left _ _), ?_⟩
  intro N P n hn hn0 hPbig f T hH a ha haL
  have hP0P : P0 ≤ (P : ℝ) := le_trans (le_max_left _ _) hPbig
  have hP4 : (4 : ℝ) ^ (1 / A) ≤ (P : ℝ) := le_trans (le_max_right _ _) hPbig
  have hPpos : (0 : ℝ) < P := by linarith
  -- `P^A ≥ 4`
  have hPA4 : (4 : ℝ) ≤ (P : ℝ) ^ A := by
    calc (4 : ℝ) = ((4 : ℝ) ^ (1 / A)) ^ A := by
          rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hA.ne', Real.rpow_one]
      _ ≤ (P : ℝ) ^ A := Real.rpow_le_rpow (by positivity) hP4 hA.le
  set L := ⌊(P : ℝ) ^ A⌋₊ with hLdef
  have hLA : (L : ℝ) ≤ (P : ℝ) ^ A := Nat.floor_le (by positivity)
  have hLgt : (P : ℝ) ^ A - 1 < (L : ℝ) := Nat.sub_one_lt_floor _
  have hL1 : 1 ≤ L := by
    have : (1 : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  -- the coefficient index
  have hsub := hH.2.2.1
  have hcard := hH.2.2.2.1
  have hbds := hH.2.2.2.2
  have hn0' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hTne : T.Nonempty := by
    have h1 : (0 : ℝ) < (T.card : ℝ) := lt_of_lt_of_le (mul_pos hc0 hn0') hcard
    exact Finset.card_pos.mp (by exact_mod_cast h1)
  obtain ⟨s, hsT⟩ := hTne
  have hs2n := Finset.mem_Icc.mp (hsub hsT)
  have haR : (N : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have haP : (a : ℝ) ≤ (N : ℝ) + (P : ℝ) := by
    have : a ≤ N + P := by omega
    exact_mod_cast this
  obtain ⟨hlow, hupp⟩ := hbds s hsT (a : ℝ) ⟨haR, haP⟩
  set B : ℕ → ℝ := fun j => iteratedDeriv j f a / (j.factorial : ℝ) with hBdef
  -- Lemma 2 on `[1, L - 1]`
  set M := L - 1 with hMdef
  have hML : (M : ℝ) = (L : ℝ) - 1 := by
    rw [hMdef]; push_cast [Nat.cast_sub hL1]; ring
  have hM4 : (P : ℝ) ^ A / 4 ≤ (M : ℝ) := by rw [hML]; linarith
  have hMA : (M : ℝ) ≤ (P : ℝ) ^ A := by rw [hML]; linarith
  have hcoreB := hcore P n hn hn0 hP0P B s hs2n.1 hs2n.2 hlow hupp M hM4 hMA
  -- rewrite the Taylor polynomial
  have hexp : ∀ y : ℕ, taylorWithinEval f n (Set.Icc (a : ℝ) ((a : ℝ) + (L : ℝ))) (a : ℝ)
      ((a : ℝ) + (y : ℝ)) = B 0 + ∑ j ∈ Finset.Icc 1 n, B j * (y : ℝ) ^ j := by
    intro y
    rw [taylor_expand_r1122 hH ha haL hL1 (y : ℝ), sum_range_succ_eq_zero_add_Icc_r1122]
    simp only [hBdef, pow_zero, mul_one]
  have hsum : ∑ y ∈ Finset.range L, eC (taylorWithinEval f n
      (Set.Icc (a : ℝ) ((a : ℝ) + (L : ℝ))) (a : ℝ) ((a : ℝ) + (y : ℝ))) =
      eC (B 0) * ∑ y ∈ Finset.range L, eC (∑ j ∈ Finset.Icc 1 n, B j * (y : ℝ) ^ j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [hexp y, eC_add_r1122]
  have hL' : L = M + 1 := by omega
  have hsplit : ∑ y ∈ Finset.range L, eC (∑ j ∈ Finset.Icc 1 n, B j * (y : ℝ) ^ j) =
      1 + ∑ y ∈ Finset.Icc 1 M, eC (∑ j ∈ Finset.Icc 1 n, B j * (y : ℝ) ^ j) := by
    rw [hL', sum_range_succ_eq_zero_add_Icc_r1122]
    congr 1
    rw [show ∑ j ∈ Finset.Icc 1 n, B j * (((0 : ℕ) : ℝ)) ^ j = 0 from
      Finset.sum_eq_zero (fun j hj => by
        have : j ≠ 0 := by have := (Finset.mem_Icc.1 hj).1; omega
        simp [this])]
    exact eC_zero_r1122
  rw [hsum, norm_mul, norm_eC, one_mul, hsplit]
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by linarith
  have hL1r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
  have hρ'1 : 0 ≤ 1 - ρ' := by linarith [lt_of_le_of_lt hρ'ρ hρ1]
  have hMpow : (M : ℝ) ^ (1 - ρ) ≤ (L : ℝ) ^ (1 - ρ') :=
    calc (M : ℝ) ^ (1 - ρ) ≤ (M : ℝ) ^ (1 - ρ') :=
          Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
      _ ≤ (L : ℝ) ^ (1 - ρ') :=
          Real.rpow_le_rpow (by linarith) (by rw [hML]; linarith) hρ'1
  have hone : (1 : ℝ) ≤ (L : ℝ) ^ (1 - ρ') := Real.one_le_rpow hL1r hρ'1
  calc ‖1 + ∑ y ∈ Finset.Icc 1 M, eC (∑ j ∈ Finset.Icc 1 n, B j * (y : ℝ) ^ j)‖
      ≤ ‖(1 : ℂ)‖ + ‖∑ y ∈ Finset.Icc 1 M, eC (∑ j ∈ Finset.Icc 1 n, B j * (y : ℝ) ^ j)‖ :=
        norm_add_le _ _
    _ ≤ 1 + K * (M : ℝ) ^ (1 - ρ) := by rw [norm_one]; linarith
    _ ≤ (K + 1) * (L : ℝ) ^ (1 - ρ') := by
        have := mul_le_mul_of_nonneg_left hMpow hK.le
        nlinarith

/-- PROVED from `fixed_polynomial_block_sum_r1122` and the PROVED theorems
`leaf_taylor_block_reduction` and `leaf_block_threshold`. Karacuba p. 248,
`T(x) = Σ_y e(B_0 + B_1 y + ... + B_n y^n) + 4πθ_1 (P2 + 1) P^(-γ2/n²)` and its estimate by
Lemma 2: one block `[a, a + L)` of the one fixed length `L = ⌊P^(c1 - c4/2)⌋₊` inside
`[N, N + P]` has sum at most `K L^(1-ρ)`, for `P` past a threshold. This is the corrected form
of the refuted `leaf_small_block_sum_bound`: it does not claim anything for shorter blocks. -/
theorem fixed_block_bound_r1122 (h2 : KarLemma2) :
    ∀ c0 c1 c2 c3 c4 : ℝ, 0 < c0 → 0 < c1 → 0 < c2 → 0 < c3 → 0 < c4 →
      c0 < 1 → c1 < 1 → c2 + c4 < c1 →
      ∃ K ρ P0 : ℝ, 0 < K ∧ 0 < ρ ∧ ρ < 1 ∧ 1 ≤ P0 ∧
        ∀ N P n : ℕ, 2 ≤ n → (n : ℝ) < karN0 c1 c2 c4 → P0 ≤ (P : ℝ) →
          ∀ (f : ℝ → ℝ) (T : Finset ℕ), KarHyp c0 c1 c2 c3 N P n f T →
            ∀ a : ℕ, N ≤ a → a + ⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊ ≤ N + P →
              ‖∑ x ∈ Finset.Ico a (a + ⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊), eC (f x)‖ ≤
                K * (⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊ : ℝ) ^ (1 - ρ) := by
  intro c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 hc01 hc11 h241
  obtain ⟨ρ, K, P0, hρ, hρ1, hρc, hK, hP0, hpoly⟩ :=
    fixed_polynomial_block_sum_r1122 h2 c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 hc01 hc11 h241
  obtain ⟨Pt, hPt, hthr⟩ := leaf_block_threshold c1 c2 c4 ρ hc1 hc4 hρ hρc
  refine ⟨K + 1 / 2, ρ, max (max P0 Pt) 2, by linarith, hρ, hρ1,
    le_trans hP0 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro N P n hn hn0 hPbig f T hH a ha haL
  have hP0P : P0 ≤ (P : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hPbig
  have hPtP : Pt ≤ (P : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hPbig
  have hP2 : (2 : ℝ) ≤ P := le_trans (le_max_right _ _) hPbig
  have hP1 : 1 < P := by exact_mod_cast (by linarith : (1 : ℝ) < P)
  have hPA1 : (1 : ℝ) ≤ (P : ℝ) ^ (c1 - c4 / 2) := Real.one_le_rpow (by linarith) (by linarith)
  have hL1 : 1 ≤ ⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊ := Nat.le_floor (by exact_mod_cast hPA1)
  have hLA : (⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊ : ℝ) ≤ (P : ℝ) ^ (c1 - c4 / 2) :=
    Nat.floor_le (by positivity)
  have hred := leaf_taylor_block_reduction hH hP1 hρ ha haL hL1 hLA (hthr n hn hn0 P hPtP)
  have hp := hpoly N P n hn hn0 hP0P f T hH a ha haL
  have e : (K + 1 / 2) * (⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊ : ℝ) ^ (1 - ρ) =
      K * (⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊ : ℝ) ^ (1 - ρ) +
        1 / 2 * (⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊ : ℝ) ^ (1 - ρ) := by ring
  rw [e]
  linarith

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

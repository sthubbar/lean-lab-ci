import LeanLab.KumchevLiu2007.SPLIT_leaf_P09_factor_fourth_offdiag_t372
import LeanLab.PNTPort.PsiChi.SiegelWalfisz

/-!
Split of the sealed OPEN leaf `leaf_P09_offdiag_middle_band_t372` of
KumchevLiu2007. The middle-band fourth-moment estimate is cut into the pointwise
expansion into the strictly off-diagonal exponential double sum, the eventual
comparison of the cutoff `P ^ 64` with the high cutoff `T'`, and the lower and
upper pieces of the frequency band split at `P ^ 64`, each carrying half of the
middle-band budget.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

private theorem logPoly_sq_pairs_m7q3 (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (c : ℕ → ℂ) (t : ℝ) :
    (logPolynomial S c t) ^ 2 =
      ∑ x ∈ S ×ˢ S,
        c x.1 * c x.2 * LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) := by
  unfold logPolynomial
  rw [sq, Finset.sum_mul_sum]
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun r hr => ?_
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hS p hp).ne_zero
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (hS r hr).ne_zero
  rw [Nat.cast_mul, Real.log_mul hp0 hr0, add_mul, LeanLab.PNTPort.LargeSieve.e_add]
  ring

private theorem logPoly_norm_fourth_expand_m7q3 (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (c : ℕ → ℂ) (t : ℝ) :
    ((‖logPolynomial S c t‖ ^ 4 : ℝ) : ℂ) =
      ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
        (c x.1 * c x.2) * star (c y.1 * c y.2) *
          LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
          star (LeanLab.PNTPort.LargeSieve.e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t)) := by
  let z := logPolynomial S c t
  have hz2 := logPoly_sq_pairs_m7q3 S hS c t
  have hkey : ((‖z‖ ^ 4 : ℝ) : ℂ) = z ^ 2 * star (z ^ 2) := by
    have hm := (Complex.mul_conj' (z ^ 2)).symm
    rw [norm_pow] at hm
    rw [show star (z ^ 2) = (starRingEnd ℂ) (z ^ 2) from rfl]
    rw [show ((‖z‖ ^ 4 : ℝ) : ℂ) = (((‖z‖ ^ 2 : ℝ) : ℂ) ^ 2) by push_cast; ring]
    rw [hm]
  rw [hkey, hz2]
  rw [star_sum]
  simp_rw [star_mul]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  ring

private lemma term_diag_eq_m7q3 (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (c : ℕ → ℂ) {x y : ℕ × ℕ} (hx : x ∈ S ×ˢ S) (hy : y ∈ S ×ˢ S)
    (heq : x.1 * x.2 = y.1 * y.2) (t : ℝ) :
    (c x.1 * c x.2) * star (c y.1 * c y.2) *
        LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
        star (LeanLab.PNTPort.LargeSieve.e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t)) =
      ((‖c x.1 * c x.2‖ ^ 2 : ℝ) : ℂ) := by
  have hxS := Finset.mem_product.mp hx
  have hyS := Finset.mem_product.mp hy
  have hpr := prime_mul_eq_prime_mul_x4f9 (hS x.1 hxS.1) (hS x.2 hxS.2)
    (hS y.1 hyS.1) (hS y.2 hyS.2) heq
  have huv : c y.1 * c y.2 = c x.1 * c x.2 := by
    rcases hpr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, mul_comm]
  have hey : LeanLab.PNTPort.LargeSieve.e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t) =
      LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) := by
    rw [heq]
  rw [huv, hey]
  have hu : (c x.1 * c x.2) * star (c x.1 * c x.2) =
      ((‖c x.1 * c x.2‖ ^ 2 : ℝ) : ℂ) := by
    rw [show star (c x.1 * c x.2) = (starRingEnd ℂ) (c x.1 * c x.2) from rfl,
      Complex.mul_conj']
    push_cast
    ring
  have he : LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
      star (LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t)) = 1 := by
    rw [show star (LeanLab.PNTPort.LargeSieve.e _) =
      (starRingEnd ℂ) (LeanLab.PNTPort.LargeSieve.e _) from rfl,
      Complex.mul_conj']
    rw [LeanLab.PNTPort.LargeSieve.norm_e]
    norm_num
  calc (c x.1 * c x.2) * star (c x.1 * c x.2) *
        LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
        star (LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t))
      = ((c x.1 * c x.2) * star (c x.1 * c x.2)) *
          (LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
            star (LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t))) := by
          ring
    _ = ((‖c x.1 * c x.2‖ ^ 2 : ℝ) : ℂ) * 1 := by rw [hu, he]
    _ = ((‖c x.1 * c x.2‖ ^ 2 : ℝ) : ℂ) := mul_one _

/-- LEAF. Pointwise algebraic expansion of the middle-band integrand: for a
finite set `S` of primes, a character `χ` and a frequency `t`, the difference
between the fourth power of `logPolynomial S (fun p => χ p) t` and the
equal-product diagonal norm-square sum is the real part of the strictly
off-diagonal double exponential sum. -/
theorem leaf_P09_middle_band_expansion_t372_m7q3 (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
      if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else
        (χ x.1 * χ x.2) * star (χ y.1 * χ y.2) *
          LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
          star (LeanLab.PNTPort.LargeSieve.e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t))).re =
    ‖logPolynomial S (fun p => χ p) t‖ ^ 4 -
      ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
        if x.1 * x.2 = y.1 * y.2 then ‖χ x.1 * χ x.2‖ ^ 2 else 0 := by
  let Q : Finset (ℕ × ℕ) := S ×ˢ S
  let F : ℕ × ℕ → ℕ × ℕ → ℂ := fun x y =>
    (χ x.1 * χ x.2) * star (χ y.1 * χ y.2) *
      LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
      star (LeanLab.PNTPort.LargeSieve.e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t))
  let offC : ℂ := ∑ x ∈ Q, ∑ y ∈ Q,
    if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else F x y
  let diagC : ℂ := ∑ x ∈ Q, ∑ y ∈ Q,
    if x.1 * x.2 = y.1 * y.2 then F x y else (0 : ℂ)
  let diagR : ℝ := ∑ x ∈ Q, ∑ y ∈ Q,
    if x.1 * x.2 = y.1 * y.2 then ‖χ x.1 * χ x.2‖ ^ 2 else (0 : ℝ)
  change offC.re = ‖logPolynomial S (fun p => χ p) t‖ ^ 4 - diagR
  have hexp := logPoly_norm_fourth_expand_m7q3 S hS (fun p => χ p) t
  have hsplit : (∑ x ∈ Q, ∑ y ∈ Q, F x y) = diagC + offC := by
    dsimp only [diagC, offC]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y hy
    by_cases h : x.1 * x.2 = y.1 * y.2 <;> simp [h]
  have hdiagC : diagC = (diagR : ℂ) := by
    dsimp only [diagC, diagR, Q, F]
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro y hy
    by_cases h : x.1 * x.2 = y.1 * y.2
    · simp only [if_pos h]
      exact term_diag_eq_m7q3 S hS (fun p => χ p) hx hy h t
    · simp [h]
  have hcomplex : ((‖logPolynomial S (fun p => χ p) t‖ ^ 4 : ℝ) : ℂ) =
      (diagR : ℂ) + offC := by
    rw [hexp]
    change (∑ x ∈ Q, ∑ y ∈ Q, F x y) = (diagR : ℂ) + offC
    rw [hsplit, hdiagC]
  have hre := congrArg Complex.re hcomplex
  simp only [Complex.add_re, Complex.ofReal_re] at hre
  rw [hre]
  ring

/-- LEAF. Eventual cutoff ordering for the middle band: the split frequency
`P ^ 64` eventually lies below the high cutoff `T' = highCutoff Y P * P ^ 2`.
This isolates the elementary growth comparison between the logarithmic cutoff
and the polynomial window cutoff. -/
theorem leaf_P09_middle_band_cutoff_le_t372_m7q3 (B ε : ℝ)
    (hB : 1 / 10 ≤ B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      P ^ (64 : ℕ) ≤ T' := by
  have hXbig : ∀ᶠ X : ℝ in atTop, (3 : ℝ) ≤ X := Filter.eventually_ge_atTop 3
  have hlittle := (isLittleO_log_rpow_rpow_atTop (64 * B)
    (by norm_num : (0 : ℝ) < 7 / 96)).bound one_pos
  filter_upwards [hlittle, hXbig] with X hX hXbigX
  dsimp only
  set Y : ℝ := windowY X ε with hY
  set P : ℝ := Real.log X ^ B with hP
  set T' : ℝ := highCutoff Y P * P ^ 2 with hT
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hlog1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hlog0 : 0 ≤ Real.log X := le_trans zero_le_one hlog1
  have hP1 : 1 ≤ P := Real.one_le_rpow hlog1 (by linarith : (0 : ℝ) ≤ B)
  have hY1 : 1 ≤ Y := by
    rw [hY]
    unfold windowY
    exact Real.one_le_rpow hX1 (by linarith : (0 : ℝ) ≤ 7 / 12 + ε / 2)
  have hYpos : 0 < Y := lt_of_lt_of_le zero_lt_one hY1
  have hP64eq : P ^ (64 : ℕ) = (Real.log X) ^ (64 * B : ℝ) := by
    rw [hP]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]
    congr 1
    push_cast
    ring
  have hval : (Real.log X) ^ (64 * B : ℝ) ≤ X ^ (7 / 96 : ℝ) := by
    have h := hX
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0 _),
      Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _), one_mul] at h
    exact h
  have hpow_le : X ^ (7 / 96 : ℝ) ≤ Y ^ (1 / 8 : ℝ) := by
    rw [hY]
    unfold windowY
    rw [← Real.rpow_mul hXpos.le]
    apply Real.rpow_le_rpow_of_exponent_le hX1
    nlinarith only [hε]
  have hP64Y : P ^ (64 : ℕ) ≤ Y ^ (1 / 8 : ℝ) := by
    rw [hP64eq]
    exact hval.trans hpow_le
  have hbase : highCutoff Y P = Y ^ (3 / 8 : ℝ) * P ^ 2 := by
    unfold highCutoff
    rw [Real.sqrt_eq_rpow]
    have hden : Y ^ (1 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hYpos _).ne'
    field_simp [hden]
    rw [← Real.rpow_add hYpos]
    norm_num
  have hTeq : T' = Y ^ (3 / 8 : ℝ) * P ^ 4 := by
    rw [hT, hbase]
    ring
  have hYpow : Y ^ (1 / 8 : ℝ) ≤ Y ^ (3 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  have hP4ge : 1 ≤ P ^ 4 := one_le_pow₀ hP1
  calc P ^ (64 : ℕ) ≤ Y ^ (1 / 8 : ℝ) := hP64Y
    _ ≤ Y ^ (3 / 8 : ℝ) := hYpow
    _ = Y ^ (3 / 8 : ℝ) * 1 := by ring
    _ ≤ Y ^ (3 / 8 : ℝ) * P ^ 4 :=
        mul_le_mul_of_nonneg_left hP4ge (Real.rpow_nonneg hYpos.le _)
    _ = T' := hTeq.symm

section
open Complex Finset

theorem logPhase_sum_le_of_prefix_c0266z4n {N : ℕ} {c : ℕ → ℂ} {R : ℝ} (t : ℝ)
    (hprefix : ∀ k ≤ N, ‖∑ m ∈ range k, c m‖ ≤ R) :
    ‖∑ m ∈ range N, c m * LeanLab.PNTPort.LargeSieve.e (Real.log m * t)‖ ≤
      R * (1 + 2 * Real.pi * |t| * Real.log (N - 1 : ℕ)) := by
  let g (m : ℕ) := LeanLab.PNTPort.LargeSieve.e (Real.log m * t)
  have hR : 0 ≤ R := by simpa using hprefix 0 (Nat.zero_le _)
  have hparts : (∑ m ∈ range N, c m * g m) =
      (∑ m ∈ range N, c m) * g (N - 1) -
        ∑ i ∈ range (N - 1),
          (∑ j ∈ range (i + 1), c j) * (g (i + 1) - g i) := by
    simpa only [smul_eq_mul] using sum_range_by_parts' (n := N) (f := c) (g := g)
  have hstep (i : ℕ) : ‖g (i + 1) - g i‖ ≤
      2 * Real.pi * |t| * (Real.log (i + 1 : ℕ) - Real.log i) := by
    let d := Real.log (i + 1 : ℕ) - Real.log i
    have hd : 0 ≤ d := by
      by_cases hi : i = 0
      · simp [d, hi]
      exact sub_nonneg.mpr
        (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hi) (by exact_mod_cast Nat.le_succ i))
    have hphase : g (i + 1) = LeanLab.PNTPort.LargeSieve.e (d * t) * g i := by
      dsimp [g]
      rw [← LeanLab.PNTPort.LargeSieve.e_add]
      congr 1
      dsimp [d]
      ring
    rw [hphase, ← sub_one_mul, norm_mul, LeanLab.PNTPort.LargeSieve.norm_e, mul_one, LeanLab.PNTPort.Gallagher.norm_e_sub_one]
    calc
      _ ≤ 2 * |Real.pi * (d * t)| :=
        mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
      _ = _ := by
        rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg hd]
        ring
  change ‖∑ m ∈ range N, c m * g m‖ ≤ _
  rw [hparts]
  calc
    _ ≤ ‖(∑ m ∈ range N, c m) * g (N - 1)‖ +
        ‖∑ i ∈ range (N - 1), (∑ j ∈ range (i + 1), c j) * (g (i + 1) - g i)‖ :=
      norm_sub_le _ _
    _ ≤ R + ∑ i ∈ range (N - 1),
        R * (2 * Real.pi * |t| * (Real.log (i + 1 : ℕ) - Real.log i)) := by
      apply add_le_add
      · rw [norm_mul, LeanLab.PNTPort.LargeSieve.norm_e, mul_one]
        exact hprefix _ le_rfl
      · apply norm_sum_le_of_le
        intro i hi
        rw [norm_mul]
        have hiN := mem_range.mp hi
        exact mul_le_mul (hprefix _ (by omega)) (hstep i) (norm_nonneg _) hR
    _ = _ := by
      simp_rw [← mul_assoc, ← mul_sum]
      rw [sum_range_sub (fun i : ℕ => Real.log i)]
      simp only [Nat.cast_zero, Real.log_zero, sub_zero]
      ring




theorem logSpectrum_low_integral_le_of_prefix_c0266z4n {Y P : ℝ} {N : ℕ} {S : Finset ℕ}
    {c : ℕ → ℂ} (hY : 0 < Y) (hP : 0 < P) (hS : S ⊆ Finset.range N)
    (hprefix : ∀ k ≤ N, ‖∑ m ∈ S.filter (fun m => m < k), c m‖ ≤
      Real.sqrt Y / (4 * P ^ (38 : ℕ) *
        (1 + 2 * Real.pi * P ^ (64 : ℕ) * Real.log (N - 1 : ℕ)))) :
    (∫ t in Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ)),
      ‖∑ m ∈ S, c m * LeanLab.PNTPort.LargeSieve.e (Real.log m * t)‖ ^ 2) ≤ Y * P ^ (-12 : ℤ) / 8 := by
  classical
  let T := P ^ (64 : ℕ)
  let K := 1 + 2 * Real.pi * T * Real.log (N - 1 : ℕ)
  let R := Real.sqrt Y / (4 * P ^ (38 : ℕ) * K)
  let d (m : ℕ) := if m ∈ S then c m else 0
  let f (t : ℝ) := ‖∑ m ∈ S, c m * LeanLab.PNTPort.LargeSieve.e (Real.log m * t)‖ ^ 2
  have hT : 0 < T := pow_pos hP _
  have hlog : 0 ≤ Real.log (N - 1 : ℕ) := by
    by_cases hzero : N - 1 = 0
    · simp [hzero]
    · exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hzero)
  have hK : 0 < K := by dsimp [K]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hprefix' (k : ℕ) (hk : k ≤ N) : ‖∑ m ∈ range k, d m‖ ≤ R := by
    have hset : (range k).filter (fun m => m ∈ S) = S.filter (fun m => m < k) := by
      ext m
      simp [and_comm]
    simpa only [d, ← Finset.sum_filter, hset, R, K, T] using
      (show ‖∑ m ∈ (range k).filter (fun m => m ∈ S), c m‖ ≤ R from
        hset.symm ▸ hprefix k hk)
  have hpoint (t : ℝ) (ht : t ∈ Icc (-T) T) :
      f t ≤ (Real.sqrt Y / (4 * P ^ (38 : ℕ))) ^ 2 := by
    have hsum : (∑ m ∈ range N, d m * LeanLab.PNTPort.LargeSieve.e (Real.log m * t)) =
        ∑ m ∈ S, c m * LeanLab.PNTPort.LargeSieve.e (Real.log m * t) := by
      rw [← Finset.sum_subset hS (f := fun m => d m * LeanLab.PNTPort.LargeSieve.e (Real.log m * t))
        (fun m _ hm => by simp [d, hm])]
      exact Finset.sum_congr rfl fun m hm => by simp [d, hm]
    have hnorm := logPhase_sum_le_of_prefix_c0266z4n t hprefix'
    rw [hsum] at hnorm
    have hweight : 1 + 2 * Real.pi * |t| * Real.log (N - 1 : ℕ) ≤ K := by
      dsimp [K]
      gcongr
      exact abs_le.mpr ht
    have hbound : ‖∑ m ∈ S, c m * LeanLab.PNTPort.LargeSieve.e (Real.log m * t)‖ ≤
        Real.sqrt Y / (4 * P ^ (38 : ℕ)) := calc
      _ ≤ R * (1 + 2 * Real.pi * |t| * Real.log (N - 1 : ℕ)) := hnorm
      _ ≤ R * K := mul_le_mul_of_nonneg_left hweight hR
      _ = _ := by dsimp [R]; field_simp
    exact pow_le_pow_left₀ (norm_nonneg _) hbound 2
  have hf : Continuous f := by
    unfold f LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hle : -T ≤ T := by linarith
  have hint : (∫ t in -T..T, f t) ≤
      ∫ _ in -T..T, (Real.sqrt Y / (4 * P ^ (38 : ℕ))) ^ 2 :=
    intervalIntegral.integral_mono_on hle (hf.intervalIntegrable _ _) intervalIntegrable_const hpoint
  change (∫ t in Icc (-T) T, f t) ≤ _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  refine hint.trans ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, zpow_neg, zpow_ofNat, ← div_eq_mul_inv]
  calc
    _ = Y / (8 * P ^ (12 : ℕ)) := by
      dsimp [T]
      rw [div_pow, Real.sq_sqrt hY.le]
      field_simp
      ring
    _ ≤ _ := by
      ring_nf
      exact le_rfl


private theorem square_logPolynomial_c0266z4n (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (c : ℕ → ℂ) (t : ℝ) :
    logPolynomial S c t ^ 2 =
      ∑ m ∈ (S ×ˢ S).image (fun x : ℕ × ℕ => x.1 * x.2),
        (∑ x ∈ (S ×ˢ S).filter (fun x => x.1 * x.2 = m), c x.1 * c x.2) *
          LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t) := by
  let Q : Finset (ℕ × ℕ) := S ×ˢ S
  let f : ℕ × ℕ → ℕ := fun x => x.1 * x.2
  let Mset : Finset ℕ := Q.image f
  let b : ℕ → ℂ := fun m => ∑ x ∈ Q.filter (fun x => f x = m), c x.1 * c x.2
  have hQ : ∀ x ∈ Q, x.1 ∈ S ∧ x.2 ∈ S := fun x hx => Finset.mem_product.mp hx
  have hmaps : ∀ x ∈ Q, f x ∈ Mset := fun x hx => Finset.mem_image_of_mem f hx
  have h1 : logPolynomial S c t ^ 2 =
      ∑ x ∈ Q, c x.1 * c x.2 * LeanLab.PNTPort.LargeSieve.e (Real.log (f x) * t) := by
    unfold logPolynomial
    rw [sq, Finset.sum_mul_sum]
    dsimp only [Q]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun r hr => ?_
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hS p hp).ne_zero
    have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (hS r hr).ne_zero
    dsimp only [f]
    rw [Nat.cast_mul, Real.log_mul hp0 hr0, add_mul, LeanLab.PNTPort.LargeSieve.e_add]
    ring
  change logPolynomial S c t ^ 2 = ∑ m ∈ Mset, b m * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t)
  rw [h1, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun m _ => ?_
  dsimp only [b]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [(Finset.mem_filter.mp hx).2]

private theorem factorSupport_mem_of_scale_c0266z4n
    (Y P U z : ℝ) (hY : 0 < Y) (hP : 0 < P)
    (hU : U = Y ^ (1 / 4 : ℝ) * P ^ 2)
    (hz : z = Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (r : ℕ) :
    r ∈ factorSupport (Real.sqrt Y) z ↔
      r.Prime ∧ z ≤ (r : ℝ) ∧ (r : ℝ) ≤ U := by
  have hsqrt : Real.sqrt Y / z = U := by
    rw [hU, hz, Real.sqrt_eq_rpow, zpow_neg, zpow_ofNat]
    rw [show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num, Real.rpow_add hY]
    field_simp [hP.ne', (Real.rpow_pos_of_pos hY _).ne']
  unfold factorSupport
  constructor
  · intro hr
    obtain ⟨hrange, hprime, hzr, hrU⟩ := Finset.mem_filter.mp hr
    exact ⟨hprime, hzr, by rwa [hsqrt] at hrU⟩
  · rintro ⟨hprime, hzr, hrU⟩
    apply Finset.mem_filter.mpr
    refine ⟨?_, hprime, hzr, ?_⟩
    · apply Finset.mem_range.mpr
      rw [hsqrt]
      exact Nat.lt_succ_of_le (Nat.le_floor hrU)
    · rwa [hsqrt]

private theorem logSpectrum_low_of_logSaving_general_c0266z4n
    {X B ε Θ : ℝ} {N : ℕ} (hX : Real.exp 1 < X) (hB : 0 < B) (hε : 0 < ε)
    (hΘ : 0 < Θ) (hlarge : 4 * (1 + 2 * Real.pi * Θ) ≤ Real.log X)
    {S : Finset ℕ} (c : ℕ → ℂ) (hS : S ⊆ Finset.range N)
    (hlog0 : 0 ≤ Real.log (N - 1 : ℕ))
    (hlog : Real.log (N - 1 : ℕ) ≤ Θ * Real.log X)
    (hprefix : ∀ k ≤ N, ‖∑ m ∈ S.filter (fun m => m < k), c m‖ ≤
      Real.sqrt (X ^ (7 / 12 + ε / 2 : ℝ)) * Real.log X ^ (-(102 * B + 2) : ℝ)) :
    let Y := X ^ (7 / 12 + ε / 2 : ℝ)
    let P := Real.log X ^ B
    (∫ t in Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ)),
      ‖∑ m ∈ S, c m * LeanLab.PNTPort.LargeSieve.e (Real.log m * t)‖ ^ 2) ≤
        Y * P ^ (-12 : ℤ) / 8 := by
  intro Y P
  let A : ℝ := 102 * B + 2
  let L := Real.log X
  let K := 1 + 2 * Real.pi * P ^ (64 : ℕ) * Real.log (N - 1 : ℕ)
  have hX0 : 0 < X := (Real.exp_pos _).trans hX
  have hX1 : 1 ≤ X := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hL1 : 1 ≤ L := by
    simpa [L, Real.log_exp] using (Real.log_lt_log (Real.exp_pos _) hX).le
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hP1 : 1 ≤ P := Real.one_le_rpow hL1 hB.le
  have hP : 0 < P := zero_lt_one.trans_le hP1
  have hY : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hK : 0 < K := by dsimp [K]; positivity [hlog0]
  have hKle : K ≤ (1 + 2 * Real.pi * Θ) * (P ^ (64 : ℕ) * L) := by
    calc
      K ≤ 1 + 2 * Real.pi * P ^ (64 : ℕ) * (Θ * L) := by
        dsimp only [K]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog (by positivity))
      _ ≤ P ^ (64 : ℕ) * L + 2 * Real.pi * P ^ (64 : ℕ) * (Θ * L) :=
        add_le_add (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP1) hL1) le_rfl
      _ = _ := by ring
  have hP102 : P ^ (102 : ℕ) = L ^ (102 * B : ℝ) := by
    change (L ^ B) ^ (102 : ℕ) = _
    rw [← Real.rpow_mul_natCast hL.le]
    congr 1
    push_cast
    ring
  have hden : 4 * P ^ (38 : ℕ) * K ≤ L ^ A := by
    calc
      4 * P ^ (38 : ℕ) * K ≤
          4 * P ^ (38 : ℕ) * ((1 + 2 * Real.pi * Θ) * (P ^ (64 : ℕ) * L)) :=
        mul_le_mul_of_nonneg_left hKle (by positivity)
      _ = (4 * (1 + 2 * Real.pi * Θ)) * (P ^ (102 : ℕ) * L) := by ring
      _ ≤ L * (P ^ (102 : ℕ) * L) := mul_le_mul_of_nonneg_right hlarge (by positivity)
      _ = L ^ A := by
        rw [hP102, show A = 1 + (102 * B + 1) by dsimp [A]; ring,
          Real.rpow_add hL, Real.rpow_add hL, Real.rpow_one]
  refine logSpectrum_low_integral_le_of_prefix_c0266z4n (c := c) hY hP hS (fun k hk => ?_)
  refine (hprefix k hk).trans ?_
  change Real.sqrt Y * L ^ (-A) ≤ Real.sqrt Y / (4 * P ^ (38 : ℕ) * K)
  rw [Real.rpow_neg hL.le, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden


private theorem t131_psiChi_split_c0266z4n (y : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    LeanLab.PNTPort.BV.psiChi y χ =
      (∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n => n.Prime),
        (Real.log n : ℂ) * χ (n : ZMod q)) +
      (∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n => ¬ n.Prime),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) := by
  unfold LeanLab.PNTPort.BV.psiChi
  have hI : Finset.Icc 1 ⌊y⌋₊ = Finset.Ioc 0 ⌊y⌋₊ := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hI, ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊y⌋₊) (fun n => n.Prime)
    (f := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))]
  congr 1
  exact Finset.sum_congr rfl (fun n hn => by
    rw [Finset.mem_filter] at hn
    rw [ArithmeticFunction.vonMangoldt_apply_prime hn.2])


private theorem t131_not_prime_part_le_c0266z4n (y : ℝ) (hy : 1 ≤ y) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    ‖∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n => ¬ n.Prime),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖ ≤
      2 * Real.sqrt y * Real.log y := by
  refine (norm_sum_le _ _).trans ?_
  have hstep : ∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n => ¬ n.Prime),
      ‖(ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖ ≤
      ∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n := by
    apply Finset.sum_le_sum
    intro n hn
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    calc ArithmeticFunction.vonMangoldt n * ‖χ (n : ZMod q)‖
        ≤ ArithmeticFunction.vonMangoldt n * 1 :=
          mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one _ _)
            ArithmeticFunction.vonMangoldt_nonneg
      _ = ArithmeticFunction.vonMangoldt n := mul_one _
  refine hstep.trans ?_
  rw [← Chebyshev.psi_sub_theta_eq_sum_not_prime y]
  exact Chebyshev.psi_sub_theta_le hy


/-- Nonprincipal character-twisted theta bound from `psiChi_nonprincipal_bound`. -/
private theorem thetaChi_nonprincipal_bound_c0266z4n (A : ℝ) (hA : 0 < A) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
      ∀ y : ℝ, 2 ≤ y → ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        χ ≠ 1 → (q : ℝ) ≤ Real.log y ^ A →
        ‖(∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n => n.Prime),
            (Real.log n : ℂ) * χ (n : ZMod q))‖ ≤
          K * y * Real.exp (-c * Real.sqrt (Real.log y)) + 2 * Real.sqrt y * Real.log y := by
  obtain ⟨c, K₁, hc, h₁⟩ := LeanLab.PNTPort.PsiChi.psiChi_nonprincipal_bound A hA
  have hK : (0 : ℝ) < max K₁ 0 + 1 := by
    have := le_max_right K₁ 0
    linarith
  refine ⟨c, max K₁ 0 + 1, hc, hK, ?_⟩
  intro y hy q hqN χ hχ hq
  set N := ∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n => ¬ n.Prime),
      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) with hN
  have hsplit : LeanLab.PNTPort.BV.psiChi y χ =
      (∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n => n.Prime),
        (Real.log n : ℂ) * χ (n : ZMod q)) + N := t131_psiChi_split_c0266z4n y q χ
  have hNle : ‖N‖ ≤ 2 * Real.sqrt y * Real.log y :=
    t131_not_prime_part_le_c0266z4n y (by linarith) q χ
  have hkey : (∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n => n.Prime),
        (Real.log n : ℂ) * χ (n : ZMod q)) =
      LeanLab.PNTPort.BV.psiChi y χ - N := by
    rw [hsplit]; ring
  rw [hkey]
  refine (norm_sub_le _ _).trans (add_le_add ?_ hNle)
  have hKle : K₁ ≤ max K₁ 0 + 1 := by
    have := le_max_left K₁ 0
    linarith
  refine (h₁ y hy q χ hχ hq).trans ?_
  have hy0 : 0 ≤ y := by linarith
  have hexp : 0 ≤ Real.exp (-c * Real.sqrt (Real.log y)) := (Real.exp_pos _).le
  calc K₁ * y * Real.exp (-c * Real.sqrt (Real.log y))
      ≤ (max K₁ 0 + 1) * y * Real.exp (-c * Real.sqrt (Real.log y)) := by
        gcongr
    _ = (max K₁ 0 + 1) * y * Real.exp (-c * Real.sqrt (Real.log y)) := rfl

/-- `Ioc m n` is `Ioo m n` together with `n`, for `m < n`. -/
private theorem t131_Ioc_eq_insert_Ioo_c0266z4n {m n : ℕ} (h : m < n) :
    Finset.Ioc m n = insert n (Finset.Ioo m n) := by
  ext k
  simp only [Finset.mem_Ioc, Finset.mem_Ioo, Finset.mem_insert]
  constructor
  · rintro ⟨h1, h2⟩
    rcases Nat.lt_or_eq_of_le h2 with h3 | h3
    · exact Or.inr ⟨h1, h3⟩
    · exact Or.inl h3
  · rintro (rfl | ⟨h1, h2⟩) <;> omega

/-- Summation by parts on `Ioc`, differencing the weight. -/
private theorem t131_abel_identity_c0266z4n (b : ℕ → ℂ) (w : ℕ → ℝ) :
    ∀ n : ℕ, ∀ m : ℕ, m ≤ n →
      ∑ k ∈ Finset.Ioc m n, b k * (w k : ℂ) =
        (∑ j ∈ Finset.Ioc m n, b j) * (w n : ℂ) +
          ∑ k ∈ Finset.Ioo m n,
            (∑ j ∈ Finset.Ioc m k, b j) * ((w k - w (k + 1) : ℝ) : ℂ) := by
  intro n
  induction n with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := Nat.le_zero.mp hm
    simp
  | succ n ih =>
    intro m hm
    rcases Nat.lt_or_ge m (n + 1) with hlt | hge
    · have hmn : m ≤ n := Nat.le_of_lt_succ hlt
      rw [Finset.sum_Ioc_succ_top hmn, ih m hmn, Finset.sum_Ioc_succ_top hmn,
        show Finset.Ioo m (n + 1) = Finset.Ioc m n from Finset.Ioo_succ_right_eq_Ioc m n]
      rcases Nat.lt_or_eq_of_le hmn with h2 | h2
      · have hnin : n ∉ Finset.Ioo m n := by simp
        rw [t131_Ioc_eq_insert_Ioo_c0266z4n h2]
        simp only [Finset.sum_insert hnin]
        push_cast
        have hS : (∑ j ∈ Finset.Ioc m n, b j) = b n + ∑ j ∈ Finset.Ioo m n, b j := by
          rw [t131_Ioc_eq_insert_Ioo_c0266z4n h2, Finset.sum_insert hnin]
        rw [hS]
        ring
      · subst h2
        simp
    · obtain rfl : m = n + 1 := le_antisymm hm hge
      simp

/-- The telescoping sum of the weight increments over `Ioo`. -/
private theorem t131_sum_Ioo_sub_eq_c0266z4n (w : ℕ → ℝ) :
    ∀ n : ℕ, ∀ m : ℕ, m < n → ∑ k ∈ Finset.Ioo m n, (w k - w (k + 1)) = w (m + 1) - w n := by
  intro n
  induction n with
  | zero => intro m hm; omega
  | succ n ih =>
    intro m hm
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | heq
    · rw [show Finset.Ioo m (n + 1) = Finset.Ioc m n from Finset.Ioo_succ_right_eq_Ioc m n,
        t131_Ioc_eq_insert_Ioo_c0266z4n hlt, Finset.sum_insert (by simp), ih m hlt]
      ring
    · subst heq
      rw [show Finset.Ioo m (m + 1) = Finset.Ioc m m from Finset.Ioo_succ_right_eq_Ioc m m]
      simp

/-- The summation-by-parts bound: if every partial sum of `b` over `Ioc m ·` is at most
`M`, and the positive decreasing weight `w` is bounded below by `0`, then the weighted sum
is at most `M * w (m+1)`. -/
private theorem t131_abel_bound_c0266z4n {b : ℕ → ℂ} {w : ℕ → ℝ} {m n : ℕ} {M : ℝ}
    (hmn : m ≤ n) (hM0 : 0 ≤ M)
    (hM : ∀ k, m ≤ k → k ≤ n → ‖∑ j ∈ Finset.Ioc m k, b j‖ ≤ M)
    (hwpos : ∀ k, m < k → k ≤ n + 1 → 0 < w k)
    (hwdec : ∀ k, m < k → k ≤ n → w (k + 1) ≤ w k) :
    ‖∑ k ∈ Finset.Ioc m n, b k * (w k : ℂ)‖ ≤ M * w (m + 1) := by
  have hwm1 : 0 < w (m + 1) := hwpos (m + 1) (by omega) (by omega)
  rcases Nat.lt_or_eq_of_le hmn with hlt | heq
  · rw [t131_abel_identity_c0266z4n b w n m hmn]
    have hwn : 0 < w n := hwpos n hlt (by omega)
    have hSn : ‖∑ j ∈ Finset.Ioc m n, b j‖ ≤ M := hM n hmn le_rfl
    have hp1 : ‖(∑ j ∈ Finset.Ioc m n, b j) * (w n : ℂ)‖ ≤ M * w n := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hwn]
      exact mul_le_mul_of_nonneg_right hSn hwn.le
    have hp2 : ‖∑ k ∈ Finset.Ioo m n,
        (∑ j ∈ Finset.Ioc m k, b j) * ((w k - w (k + 1) : ℝ) : ℂ)‖ ≤
        M * (w (m + 1) - w n) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ k ∈ Finset.Ioo m n,
          ‖(∑ j ∈ Finset.Ioc m k, b j) * ((w k - w (k + 1) : ℝ) : ℂ)‖ ≤
            M * (w k - w (k + 1)) := by
        intro k hk
        rw [Finset.mem_Ioo] at hk
        have hSk := hM k (le_of_lt hk.1) (le_of_lt hk.2)
        have hwk : 0 < w (k + 1) := hwpos (k + 1) (by omega) (by omega)
        have hmono := hwdec k hk.1 (le_of_lt hk.2)
        have hnn : 0 ≤ w k - w (k + 1) := by linarith
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_right hSk hnn
      calc ∑ k ∈ Finset.Ioo m n, ‖(∑ j ∈ Finset.Ioc m k, b j) * ((w k - w (k + 1) : ℝ) : ℂ)‖
          ≤ ∑ k ∈ Finset.Ioo m n, M * (w k - w (k + 1)) := Finset.sum_le_sum hterm
        _ = M * ∑ k ∈ Finset.Ioo m n, (w k - w (k + 1)) := by rw [Finset.mul_sum]
        _ = M * (w (m + 1) - w n) := by rw [t131_sum_Ioo_sub_eq_c0266z4n w n m hlt]
    calc ‖(∑ j ∈ Finset.Ioc m n, b j) * (w n : ℂ) +
          ∑ k ∈ Finset.Ioo m n,
            (∑ j ∈ Finset.Ioc m k, b j) * ((w k - w (k + 1) : ℝ) : ℂ)‖
        ≤ _ + _ := norm_add_le _ _
      _ ≤ M * w n + M * (w (m + 1) - w n) := add_le_add hp1 hp2
      _ = M * w (m + 1) := by ring
  · subst heq
    have h0 : ‖∑ k ∈ Finset.Ioc m m, b k * (w k : ℂ)‖ = 0 := by simp
    rw [h0]
    exact mul_nonneg hM0 hwm1.le


/-- P0069 pages 33 and 42. Siegel Walfisz for a prime interval, with the
prime power error and Abel denominator retained. -/
theorem nonprincipal_prime_window_siegel_walfisz_c0266z4n (A : ℝ) (hA : 0 < A) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ m n : ℕ, 2 ≤ m → m ≤ n →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        (q : ℝ) ≤ Real.log m ^ A →
        ‖∑ p ∈ (Finset.Ioc m n).filter Nat.Prime, χ (p : ZMod q)‖ ≤
          (2 * K * n * Real.exp (-c * Real.sqrt (Real.log m)) +
            4 * Real.sqrt n * Real.log n) / Real.log (m + 1) := by
  obtain ⟨c, K, hc, hK, htheta⟩ := thetaChi_nonprincipal_bound_c0266z4n A hA
  refine ⟨c, K, hc, hK, ?_⟩
  intro m n hm hmn q hq0 χ hχ hq
  let b (p : ℕ) : ℂ := if p.Prime then (Real.log p : ℂ) * χ (p : ZMod q) else 0
  let E : ℝ := K * n * Real.exp (-c * Real.sqrt (Real.log m)) + 2 * Real.sqrt n * Real.log n
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hm.trans hmn
  have hE : 0 ≤ E := by
    dsimp [E]
    positivity
  have hpre (k : ℕ) (hmk : m ≤ k) (hkn : k ≤ n) :
      ‖∑ p ∈ Finset.Ioc 0 k, b p‖ ≤ E := by
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hm.trans hmk
    have hmkR : (m : ℝ) ≤ k := by exact_mod_cast hmk
    have hknR : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < m) hmkR
    have hqk := hq.trans (Real.rpow_le_rpow (Real.log_nonneg (by linarith : (1 : ℝ) ≤ m)) hlog hA.le)
    have h := htheta (k : ℝ) hkR q χ hχ hqk
    rw [Nat.floor_natCast, Finset.sum_filter] at h
    refine h.trans (add_le_add ?_ ?_)
    · have he : Real.exp (-c * Real.sqrt (Real.log k)) ≤
          Real.exp (-c * Real.sqrt (Real.log m)) := by
        apply Real.exp_le_exp.mpr
        have hs := Real.sqrt_le_sqrt hlog
        nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr hs)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hknR hK.le) he (Real.exp_pos _).le (by positivity)
    · gcongr
  have hbound (k : ℕ) (hmk : m ≤ k) (hkn : k ≤ n) :
      ‖∑ p ∈ Finset.Ioc m k, b p‖ ≤ 2 * E := by
    rw [show (∑ p ∈ Finset.Ioc m k, b p) =
        (∑ p ∈ Finset.Ioc 0 k, b p) - ∑ p ∈ Finset.Ioc 0 m, b p by
      rw [eq_sub_iff_add_eq, add_comm]
      exact Finset.sum_Ioc_consecutive b (Nat.zero_le m) hmk]
    calc _ ≤ ‖∑ p ∈ Finset.Ioc 0 k, b p‖ + ‖∑ p ∈ Finset.Ioc 0 m, b p‖ := norm_sub_le _ _
         _ ≤ E + E := add_le_add (hpre k hmk hkn) (hpre m le_rfl hmn)
         _ = 2 * E := by ring
  have hlogpos (k : ℕ) (hk : m < k) : 0 < Real.log k := by
    apply Real.log_pos
    exact_mod_cast show 1 < k by omega
  have habel := t131_abel_bound_c0266z4n (b := b) (w := fun k => (Real.log k)⁻¹) hmn
    (by positivity : 0 ≤ 2 * E) hbound
    (fun k hk _ => inv_pos.mpr (hlogpos k hk)) (fun k hk _ => by
      apply inv_anti₀ (hlogpos k hk)
      exact Real.log_le_log (by exact_mod_cast show 0 < k by omega)
        (by exact_mod_cast Nat.le_succ k))
  have hsum : (∑ p ∈ Finset.Ioc m n, b p * ((Real.log p)⁻¹ : ℝ)) =
      ∑ p ∈ (Finset.Ioc m n).filter Nat.Prime, χ (p : ZMod q) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hpr : p.Prime
    · simp only [b, ite_eq_left hpr, Complex.ofReal_inv]
      have hlog : (Real.log p : ℂ) ≠ 0 := by
        exact_mod_cast (hlogpos p (Finset.mem_Ioc.mp hp).1).ne'
      rw [mul_comm (Real.log p : ℂ), mul_assoc, mul_inv_cancel₀ hlog, mul_one]
    · simp [b, hpr]
  rw [hsum] at habel
  push_cast at habel
  refine habel.trans_eq ?_
  simp only [E, div_eq_mul_inv]
  ring

/-- P0069 pages 33 and 42. The same error on windows with a power-size
lower endpoint saves any logarithmic power relative to the reference width. -/
theorem nonprincipal_prime_window_log_saving_c0266z4n {a A : ℝ} (ha : 0 < a) (hA : 0 < A)
    (M : ℝ) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ m n : ℕ,
      x ^ a ≤ (m : ℝ) → m ≤ n → (n : ℝ) ≤ x →
      ‖∑ p ∈ (Finset.Ioc m n).filter Nat.Prime, χ (p : ZMod q)‖ ≤
        C * n * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) * Real.log x ^ (-M) := by
  obtain ⟨c, K, hc, hK, hsw⟩ :=
    nonprincipal_prime_window_siegel_walfisz_c0266z4n (2 * A) (by positivity)
  let d := c * Real.sqrt a
  have hd : 0 < d := mul_pos hc (Real.sqrt_pos.mpr ha)
  let C := 2 * K + 4 * Real.exp (c ^ 2 / 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hroot : Tendsto (fun x : ℝ => Real.log x ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop
  have hsixth : Tendsto (fun x : ℝ => Real.log x ^ (1 / 6 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop
  have hexp : ∀ᶠ x : ℝ in atTop,
      Real.log x ^ (M + 1) * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤ 1 := by
    have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 * (M + 1)) 3
      (by norm_num)).comp hroot
    filter_upwards [he.eventually (ge_mem_nhds zero_lt_one), eventually_gt_atTop (1 : ℝ)]
      with x hx hx1
    change (Real.log x ^ (1 / 3 : ℝ)) ^ (3 * (M + 1)) *
      Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤ 1 at hx
    rwa [← Real.rpow_mul (Real.log_pos hx1).le,
      show (1 / 3 : ℝ) * (3 * (M + 1)) = M + 1 by ring] at hx
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hexp.and
    ((hsixth.eventually_ge_atTop (6 / d)).and
      ((Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (max (1 / a) (1 / a ^ 2)))).and
      (((tendsto_rpow_atTop ha).eventually_ge_atTop 2).and (eventually_gt_atTop (1 : ℝ))))))
  refine ⟨C, X, hC, fun x hx q hq hqA χ hχ m n hm hmn hn => ?_⟩
  obtain ⟨hex, hsix, hlog, hlarge, hx1⟩ := hX x hx
  let L := Real.log x
  let R := L ^ (1 / 3 : ℝ)
  let E := Real.exp (-d * Real.sqrt L)
  let η := Real.exp (-3 * R)
  have hL : 0 < L := Real.log_pos hx1
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hlog
  have hm2 : 2 ≤ m := by exact_mod_cast hlarge.trans hm
  have hn2 := hm2.trans hmn
  have hm0 : (0 : ℝ) < m := by positivity
  have hn0 : (0 : ℝ) < n := by positivity
  have hlm : a * L ≤ Real.log (m : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hx1) _) hm
    rw [Real.log_rpow (zero_lt_one.trans hx1)] at h
    exact h
  have hlm1 : 1 ≤ Real.log (m : ℝ) := by
    have h := (le_max_left _ _).trans ((le_max_right _ _).trans hlog)
    have hm' := (div_le_iff₀ ha).mp h
    exact (by simpa only [mul_comm] using hm' : 1 ≤ a * L).trans hlm
  have hqa : (q : ℝ) ≤ Real.log (m : ℝ) ^ (2 * A) := by
    have h := (le_max_right _ _).trans ((le_max_right _ _).trans hlog)
    have hsq : L ≤ (a * L) ^ (2 : ℕ) := by
      have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos ha)).mp h) hL.le
      nlinarith
    have hcomp : L ≤ Real.log (m : ℝ) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      exact hsq.trans (pow_le_pow_left₀ (mul_nonneg ha.le hL.le) hlm 2)
    rw [Real.rpow_mul (by linarith : 0 ≤ Real.log (m : ℝ))]
    exact hqA.trans (Real.rpow_le_rpow hL.le hcomp hA.le)
  have hEm : Real.exp (-c * Real.sqrt (Real.log (m : ℝ))) ≤ E := by
    have hs := Real.sqrt_le_sqrt hlm
    rw [Real.sqrt_mul ha.le] at hs
    apply Real.exp_le_exp.mpr
    dsimp [E, d]
    nlinarith [mul_le_mul_of_nonneg_left hs hc.le]
  have hEn : Real.exp (-c * Real.sqrt (Real.log (n : ℝ))) ≤ E := by
    refine (Real.exp_le_exp.mpr ?_).trans hEm
    have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have h := Real.sqrt_le_sqrt (Real.log_le_log hm0 hmnR)
    nlinarith [mul_le_mul_of_nonneg_left h hc.le]
  have hSn : Real.sqrt (n : ℝ) ≤ Real.exp (c ^ 2 / 2) * ((n : ℝ) * E) := by
    refine (LeanLab.PNTPort.PsiChi.sqrt_le_exp_sqrt_log (c := c) ?_).trans ?_
    · exact_mod_cast (by omega : 1 ≤ n)
    · gcongr
  have hlN : Real.log (n : ℝ) ≤ L := Real.log_le_log hn0 hn
  have hden : 1 ≤ Real.log ((m : ℝ) + 1) :=
    hlm1.trans (Real.log_le_log hm0 (by linarith))
  haveI : NeZero q := ⟨by omega⟩
  have hprime := hsw m n hm2 hmn q χ hχ hqa
  have hnum : 2 * K * (n : ℝ) * Real.exp (-c * Real.sqrt (Real.log (m : ℝ))) +
      4 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ C * n * (L * E) := by
    calc
      _ ≤ 2 * K * (n : ℝ) * E + 4 * (Real.exp (c ^ 2 / 2) * ((n : ℝ) * E)) * L := by gcongr
      _ ≤ 2 * K * (n : ℝ) * E * L + 4 * (Real.exp (c ^ 2 / 2) * ((n : ℝ) * E)) * L := by
        refine add_le_add ?_ le_rfl
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hL1
          (by positivity : 0 ≤ 2 * K * (n : ℝ) * E)
      _ = _ := by dsimp [C]; ring
  have hη2 : E ≤ η * η := by
    have hmul := mul_le_mul_of_nonneg_left ((div_le_iff₀ hd).mp hsix) (by positivity : 0 ≤ R)
    have heq : L ^ (1 / 6 : ℝ) * R = Real.sqrt L := by
      rw [show R = L ^ (1 / 3 : ℝ) by rfl, ← Real.rpow_add hL, Real.sqrt_eq_rpow]
      congr 1
      norm_num
    have hthreshold : 6 * R ≤ d * Real.sqrt L := by
      calc
        6 * R = R * 6 := by ring
        _ ≤ R * (L ^ (1 / 6 : ℝ) * d) := hmul
        _ = d * (L ^ (1 / 6 : ℝ) * R) := by ring
        _ = _ := by rw [heq]
    dsimp [E, η]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by change -d * Real.sqrt L ≤ -3 * R + -3 * R; linarith only [hthreshold])
  have hsmall : L * η ≤ L ^ (-M) := by
    calc
      _ = L ^ (-M) * (L ^ (M + 1) * η) := by
        rw [← mul_assoc, ← Real.rpow_add hL, show -M + (M + 1) = 1 by ring, Real.rpow_one]
      _ ≤ _ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hex (by positivity : 0 ≤ L ^ (-M))
  have hscale : L * E ≤ η * L ^ (-M) := by
    calc
      _ ≤ L * (η * η) := mul_le_mul_of_nonneg_left hη2 hL.le
      _ = η * (L * η) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsmall (by positivity)
  refine (hprime.trans ((div_le_self (by positivity) hden).trans hnum)).trans ?_
  change C * (n : ℝ) * (L * E) ≤ C * (n : ℝ) * η * L ^ (-M)
  calc
    _ ≤ (C * (n : ℝ)) * (η * L ^ (-M)) :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = _ := by ring


private theorem orderedPrimePairPrefix_eq_primeWindows_c0266z4n
    (S : Finset ℕ) (z U : ℝ) (hz : 0 < z) (hU : 0 < U)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ z ≤ (r : ℝ) ∧ (r : ℝ) ≤ U)
    {q : ℕ} (χ : DirichletCharacter ℂ q) {k : ℕ} (hk : 0 < k) :
    let Q := S ×ˢ S
    let f := fun x : ℕ × ℕ => x.1 * x.2
    let M := Q.image f
    let b := fun m => ∑ x ∈ Q.filter (fun x => f x = m), χ x.1 * χ x.2
    (∑ m ∈ M.filter (fun m => m < k), b m) =
      ∑ p ∈ S, χ p *
        (∑ r ∈ (Finset.Ioc (⌈z⌉₊ - 1) (min ⌊U⌋₊ ((k - 1) / p))).filter Nat.Prime, χ r) := by
  classical
  intro Q f M b
  let Qk := Q.filter (fun x => f x < k)
  let lo := ⌈z⌉₊ - 1
  let hi (p : ℕ) := min ⌊U⌋₊ ((k - 1) / p)
  let R (p : ℕ) := (Finset.Ioc lo (hi p)).filter Nat.Prime
  have hceil : 0 < ⌈z⌉₊ := Nat.ceil_pos.mpr hz
  have hR (p r : ℕ) (hp : p ∈ S) : r ∈ R p ↔ r ∈ S ∧ p * r < k := by
    have hp0 : 0 < p := ((hS p).mp hp).1.pos
    have hlo : lo < r ↔ z ≤ (r : ℝ) := by
      constructor
      · intro h
        have hc : ⌈z⌉₊ ≤ r := by dsimp [lo] at h; omega
        exact Nat.ceil_le.mp hc
      · intro h
        have hc : ⌈z⌉₊ ≤ r := Nat.ceil_le.mpr h
        dsimp [lo]
        omega
    have hhiU : r ≤ ⌊U⌋₊ ↔ (r : ℝ) ≤ U := by
      constructor
      · intro h
        have hr : (r : ℝ) ≤ (⌊U⌋₊ : ℝ) := by exact_mod_cast h
        exact hr.trans (Nat.floor_le hU.le)
      · intro h
        exact Nat.le_floor h
    have hdiv : r ≤ (k - 1) / p ↔ p * r < k := by
      rw [Nat.le_div_iff_mul_le hp0, mul_comm r p]
      omega
    change r ∈ (Finset.Ioc lo (hi p)).filter Nat.Prime ↔ _
    simp only [Finset.mem_filter, Finset.mem_Ioc, hlo, hi, le_min_iff, hhiU, hdiv]
    rw [hS]
    tauto
  have hgroup : (∑ m ∈ M.filter (fun m => m < k), b m) =
      ∑ x ∈ Qk, χ x.1 * χ x.2 := by
    dsimp only [b]
    rw [Finset.sum_fiberwise_eq_sum_filter]
    have hset : Q.filter (fun x => f x ∈ M.filter (fun m => m < k)) = Qk := by
      ext x
      constructor
      · intro hx
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hx).2).2⟩
      · intro hx
        have hxQ : x ∈ Q := (Finset.mem_filter.mp hx).1
        have hfx : f x ∈ M := Finset.mem_image_of_mem f hxQ
        exact Finset.mem_filter.mpr ⟨hxQ, Finset.mem_filter.mpr ⟨hfx,
          (Finset.mem_filter.mp hx).2⟩⟩
    rw [hset]
  have hdouble : (∑ x ∈ Qk, χ x.1 * χ x.2) =
      ∑ p ∈ S, χ p * ∑ r ∈ R p, χ r := by
    symm
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma' S R (fun p r => χ (p : ZMod q) * χ (r : ZMod q))]
    apply Finset.sum_bij (fun x _ => (x.1, x.2))
    · rintro ⟨p, r⟩ hx
      obtain ⟨hp, hr⟩ := Finset.mem_sigma.mp hx
      have hr' := (hR p r hp).mp hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hr'.1⟩, hr'.2⟩
    · rintro ⟨p, r⟩ hx ⟨p', r'⟩ hy heq
      obtain ⟨hp, hr⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hp', hr'⟩ := Finset.mem_sigma.mp hy
      injection heq with hpq hrq
      cases hpq
      cases hrq
      rfl
    · intro x hx
      obtain ⟨hxQ, hxk⟩ := Finset.mem_filter.mp hx
      obtain ⟨hp, hr⟩ := Finset.mem_product.mp hxQ
      refine ⟨⟨x.1, x.2⟩, Finset.mem_sigma.mpr ⟨hp,
        (hR x.1 x.2 hp).mpr ⟨hr, hxk⟩⟩, rfl⟩
    · rintro ⟨p, r⟩ _
      rfl
  exact hgroup.trans hdouble

set_option maxHeartbeats 800000 in
private theorem orderedPrimePairPrefix_bound_c0266z4n
    (A B ε : ℝ) (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let U := Y ^ (1 / 4 : ℝ) * P ^ 2
      let N := ⌊U ^ 2⌋₊ + 1
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      let Q := S ×ˢ S
      let f := fun x : ℕ × ℕ => x.1 * x.2
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ k, k ≤ N →
          ‖∑ m ∈ (Q.image f).filter (fun m => m < k),
            ∑ x ∈ Q.filter (fun x => f x = m), χ x.1 * χ x.2‖ ≤
            Real.sqrt Y * Real.log X ^ (-A) := by
  let c : ℝ := 7 / 12 + ε / 2
  let θ : ℝ := c / 4
  have hc : 0 < c := by dsimp [c]; linarith
  have hθ : 0 < θ := by dsimp [θ]; positivity
  let K : ℝ := A + 8 * B + 2
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨C, X₀, hC, href⟩ := nonprincipal_prime_window_log_saving_c0266z4n
    (a := 1 / 2) (A := 2 * B) (by norm_num) (by positivity) (2 * K)
  have hgrowth := (isLittleO_log_rpow_rpow_atTop (6 * B) hθ).bound
    (show (0 : ℝ) < 1 / 4 by norm_num)
  filter_upwards [hgrowth, (tendsto_rpow_atTop hθ).eventually_ge_atTop X₀,
    eventually_gt_atTop (Real.exp 1),
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (θ⁻¹ ^ 2)),
    Real.tendsto_log_atTop.eventually_ge_atTop (max 2 (2 * C)),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hg hXθ hX hθL hCL hL1
  intro Y P U N S Q f q hq hqP χ hχ k hk
  let L := Real.log X
  let z := Task506b.z0 X B ε
  have hX0 : 0 < X := (Real.exp_pos 1).trans hX
  have hX1 : 1 ≤ X := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hlog1 : 1 ≤ L := by
    have h := (Real.log_lt_log (Real.exp_pos 1) hX).le
    rwa [Real.log_exp 1] at h
  have hL0 : 0 ≤ L := zero_le_one.trans hlog1
  have hLpos : 0 < L := zero_lt_one.trans_le hlog1
  have hP1 : 1 ≤ P := Real.one_le_rpow hlog1 hB.le
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hY0 : 0 < Y := by dsimp [Y, windowY]; positivity
  have hUeq : U = X ^ θ * P ^ 2 := by
    dsimp [U, Y, windowY, θ, c]
    rw [← Real.rpow_mul hX0.le]
    congr 1
    ring
  have hXθU : X ^ θ ≤ U := by
    rw [hUeq]
    exact le_mul_of_one_le_right (Real.rpow_nonneg hX0.le _) (one_le_pow₀ hP1)
  have hU0 : 0 < U := by rw [hUeq]; positivity
  have hU1 : 1 ≤ U := (Real.one_le_rpow hX1 hθ.le).trans hXθU
  have hlogU : θ * L ≤ Real.log U := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hX0 _) hXθU
    rw [Real.log_rpow hX0] at h
    exact h
  have hθL' : 1 ≤ θ ^ 2 * L := by
    have h := mul_le_mul_of_nonneg_left (le_max_right 1 (θ⁻¹ ^ 2) |>.trans hθL) (sq_nonneg θ)
    rw [show θ ^ 2 * θ⁻¹ ^ 2 = 1 by field_simp [hθ.ne']] at h
    exact h
  have hsqL : L ≤ (θ * L) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hθL' hL0
    nlinarith
  have hlogL : L ^ (1 / 2 : ℝ) ≤ Real.log U := by
    calc
      L ^ (1 / 2 : ℝ) = Real.sqrt L := by rw [Real.sqrt_eq_rpow]
      _ ≤ θ * L := (Real.sqrt_le_left (by positivity)).mpr hsqL
      _ ≤ Real.log U := hlogU
  have hlogU0 : 0 < Real.log U :=
    (Real.rpow_pos_of_pos hLpos (1 / 2 : ℝ)).trans_le hlogL
  have hqU : (q : ℝ) ≤ Real.log U ^ (2 * B) := by
    calc
      (q : ℝ) ≤ P := hqP
      _ = (L ^ (1 / 2 : ℝ)) ^ (2 * B) := by
        dsimp [P, L]
        rw [← Real.rpow_mul hL0]
        congr 1
        ring
      _ ≤ Real.log U ^ (2 * B) :=
        Real.rpow_le_rpow (by positivity) hlogL (by positivity)
  have hdecay : Real.log U ^ (-(2 * K)) ≤ L ^ (-K) := by
    calc
      Real.log U ^ (-(2 * K)) ≤ (L ^ (1 / 2 : ℝ)) ^ (-(2 * K)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hlogL (by linarith)
      _ = L ^ (-K) := by
        rw [← Real.rpow_mul hL0]
        congr 1
        ring
  have hE : Real.exp (-3 * Real.log U ^ (1 / 3 : ℝ)) ≤ 1 := by
    have h : -3 * Real.log U ^ (1 / 3 : ℝ) ≤ 0 := by
      have hn := Real.rpow_nonneg hlogU0.le (1 / 3 : ℝ)
      linarith
    exact (Real.exp_le_exp.mpr h).trans_eq Real.exp_zero
  have hP6eq : P ^ (6 : ℕ) = L ^ (6 * B : ℝ) := by
    dsimp [P, L]
    rw [← Real.rpow_mul_natCast hL0]
    congr 1
    push_cast
    ring
  have hP6 : 4 * P ^ (6 : ℕ) ≤ X ^ θ := by
    have h := hg
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0 _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at h
    rw [hP6eq]
    linarith
  have hP8 : 4 * P ^ (8 : ℕ) ≤ U := by
    rw [hUeq]
    calc
      4 * P ^ (8 : ℕ) = (4 * P ^ (6 : ℕ)) * P ^ 2 := by ring_nf
      _ ≤ X ^ θ * P ^ 2 := mul_le_mul_of_nonneg_right hP6 (by positivity)
  have h2sqrt : 2 * P ^ (4 : ℕ) ≤ Real.sqrt U := by
    apply (Real.le_sqrt (by positivity) hU0.le).mpr
    calc
      (2 * P ^ (4 : ℕ)) ^ 2 = 4 * P ^ (8 : ℕ) := by ring
      _ ≤ U := hP8
  have hzU : z = U / P ^ (4 : ℕ) := by
    change Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) = (Y ^ (1 / 4 : ℝ) * P ^ 2) / P ^ (4 : ℕ)
    rw [zpow_neg, zpow_ofNat]
    field_simp [hP0.ne']
  have h2z : 2 * Real.sqrt U ≤ z := by
    rw [hzU]
    apply (le_div_iff₀ (pow_pos hP0 4)).mpr
    calc
      2 * Real.sqrt U * P ^ (4 : ℕ) = (2 * P ^ (4 : ℕ)) * Real.sqrt U := by ring
      _ ≤ Real.sqrt U * Real.sqrt U :=
        mul_le_mul_of_nonneg_right h2sqrt (Real.sqrt_nonneg _)
      _ = U := by rw [← pow_two, Real.sq_sqrt hU0.le]
  have hsqrt1 : 1 ≤ Real.sqrt U := Real.one_le_sqrt.mpr hU1
  have hzlo : Real.sqrt U + 1 ≤ z := by linarith
  have hceilz : z ≤ (⌈z⌉₊ : ℝ) := Nat.le_ceil z
  have hz0 : 0 < z := by
    dsimp [z, Task506b.z0, Task506b.Y]
    positivity
  have hceilpos : 0 < ⌈z⌉₊ := Nat.ceil_pos.mpr hz0
  have hloReal : Real.sqrt U ≤ ((⌈z⌉₊ - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hceilpos.ne'), Nat.cast_one]
    linarith
  have hSmem : ∀ r, r ∈ S ↔ r.Prime ∧ z ≤ (r : ℝ) ∧ (r : ℝ) ≤ U := by
    intro r
    dsimp [S]
    exact factorSupport_mem_of_scale_c0266z4n Y P U z hY0 hP0 rfl rfl r
  have hXY0 : X₀ ≤ U := hXθ.trans hXθU
  by_cases hk0 : k = 0
  · subst k
    simpa using (show (0 : ℝ) ≤ Real.sqrt Y * Real.log X ^ (-A) by positivity)
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
  let lo := ⌈z⌉₊ - 1
  let hi (p : ℕ) := min ⌊U⌋₊ ((k - 1) / p)
  let R (p : ℕ) := (Finset.Ioc lo (hi p)).filter Nat.Prime
  have hprefix := orderedPrimePairPrefix_eq_primeWindows_c0266z4n
    S z U hz0 hU0 hSmem χ hkpos
  rw [hprefix]
  change ‖∑ p ∈ S, χ p * ∑ r ∈ R p, χ r‖ ≤ _
  have hterm (p : ℕ) (hp : p ∈ S) :
      ‖χ p * (∑ r ∈ R p, χ r)‖ ≤ (C * L ^ (-K)) * (hi p : ℝ) := by
    have hp0 : 0 < p := ((hSmem p).mp hp).1.pos
    have hiU : (hi p : ℝ) ≤ U := by
      calc
        (hi p : ℝ) ≤ (⌊U⌋₊ : ℝ) := by exact_mod_cast min_le_left _ _
        _ ≤ U := Nat.floor_le hU0.le
    by_cases hlohi : lo ≤ hi p
    · have hlow : U ^ (1 / 2 : ℝ) ≤ (lo : ℝ) := by
        rw [Real.sqrt_eq_rpow] at hloReal
        exact hloReal
      have hsum := href U hXY0 q hq hqU χ hχ lo (hi p) hlow hlohi hiU
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _)
        (DirichletCharacter.norm_le_one χ _)).trans ?_
      calc
        ‖∑ r ∈ R p, χ r‖ ≤
            C * (hi p : ℝ) * Real.exp (-3 * Real.log U ^ (1 / 3 : ℝ)) *
              Real.log U ^ (-(2 * K)) := by simpa only [R] using hsum
        _ ≤ C * (hi p : ℝ) * 1 * L ^ (-K) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hE (by positivity)) hdecay
            (by positivity) (by positivity)
        _ = (C * L ^ (-K)) * (hi p : ℝ) := by ring
    · rw [show R p = ∅ by
        dsimp [R]
        rw [Finset.Ioc_eq_empty (by omega : ¬lo < hi p)]
        rfl]
      simp only [Finset.sum_empty, mul_zero, norm_zero]
      positivity
  have hhi (p : ℕ) : (hi p : ℝ) ≤ (k : ℝ) / (p : ℝ) := by
    calc
      (hi p : ℝ) ≤ (((k - 1) / p : ℕ) : ℝ) := by exact_mod_cast min_le_right _ _
      _ ≤ ((k - 1 : ℕ) : ℝ) / (p : ℝ) := Nat.cast_div_le
      _ ≤ (k : ℝ) / (p : ℝ) := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        exact_mod_cast Nat.sub_le k 1
  have hcard : (S.card : ℝ) ≤ 2 * U := by
    have hsub : S ⊆ Finset.range (⌊U⌋₊ + 1) := by
      intro r hr
      have hrU := ((hSmem r).mp hr).2.2
      apply Finset.mem_range.mpr
      exact Nat.lt_succ_of_le (Nat.le_floor hrU)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_range] at hc
    have hc' : (S.card : ℝ) ≤ (⌊U⌋₊ : ℝ) + 1 := by exact_mod_cast hc
    have hfloor : (⌊U⌋₊ : ℝ) ≤ U := Nat.floor_le hU0.le
    linarith
  have hrec : (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ≤ 2 * P ^ (4 : ℕ) := by
    calc
      (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ≤ ∑ _p ∈ S, (1 : ℝ) / z := by
        apply Finset.sum_le_sum
        intro p hp
        exact one_div_le_one_div_of_le hz0 ((hSmem p).mp hp).2.1
      _ = (S.card : ℝ) * (1 / z) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * U) * (1 / z) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * P ^ (4 : ℕ) := by
        rw [hzU]
        field_simp [hU0.ne', hP0.ne'] <;> ring
  have hmass : (∑ p ∈ S, (hi p : ℝ)) ≤ 2 * (k : ℝ) * P ^ (4 : ℕ) := by
    calc
      (∑ p ∈ S, (hi p : ℝ)) ≤ ∑ p ∈ S, (k : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum fun p _ => hhi p
      _ = (k : ℝ) * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        ring
      _ ≤ (k : ℝ) * (2 * P ^ (4 : ℕ)) :=
        mul_le_mul_of_nonneg_left hrec (Nat.cast_nonneg _)
      _ = 2 * (k : ℝ) * P ^ (4 : ℕ) := by ring
  have hkN : (k : ℝ) ≤ U ^ 2 + 1 := by
    have hk' : k ≤ ⌊U ^ 2⌋₊ + 1 := by simpa only [N] using hk
    have hcast : (k : ℝ) ≤ (⌊U ^ 2⌋₊ : ℝ) + 1 := by exact_mod_cast hk'
    exact hcast.trans (add_le_add (Nat.floor_le (by positivity)) le_rfl)
  have hU2 : 1 ≤ U ^ 2 := one_le_pow₀ hU1
  have hkU2 : (k : ℝ) ≤ 2 * U ^ 2 := by linarith
  have hUY : U ^ 2 * P ^ (4 : ℕ) = Real.sqrt Y * P ^ (8 : ℕ) := by
    dsimp [U]
    rw [mul_pow, ← Real.rpow_mul_natCast hY0.le]
    rw [show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    ring
  have hP8eq : P ^ (8 : ℕ) = L ^ (8 * B : ℝ) := by
    dsimp [P, L]
    rw [← Real.rpow_mul_natCast hL0]
    congr 1
    push_cast
    ring
  have hCL' : 4 * C ≤ L ^ 2 := by
    have h2 : 2 ≤ L := (le_max_left _ _).trans hCL
    have hC' : 2 * C ≤ L := (le_max_right _ _).trans hCL
    nlinarith [sq_nonneg (L - 2)]
  have hCpow : 4 * C * L ^ (-A - 2 : ℝ) ≤ L ^ (-A : ℝ) := by
    calc
      4 * C * L ^ (-A - 2 : ℝ) ≤ L ^ 2 * L ^ (-A - 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hCL' (Real.rpow_nonneg hL0 _)
      _ = L ^ (-A : ℝ) := by
        rw [← Real.rpow_two, ← Real.rpow_add hLpos,
          show (2 : ℝ) + (-A - 2) = -A by ring]
  calc
    ‖∑ p ∈ S, χ p * ∑ r ∈ R p, χ r‖ ≤
        ∑ p ∈ S, ‖χ p * (∑ r ∈ R p, χ r)‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ S, (C * L ^ (-K)) * (hi p : ℝ) :=
      Finset.sum_le_sum hterm
    _ = (C * L ^ (-K)) * ∑ p ∈ S, (hi p : ℝ) := by rw [Finset.mul_sum]
    _ ≤ (C * L ^ (-K)) * (2 * (k : ℝ) * P ^ (4 : ℕ)) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ ≤ (C * L ^ (-K)) * (2 * (2 * U ^ 2) * P ^ (4 : ℕ)) := by
      gcongr
    _ = Real.sqrt Y * ((4 * C) * P ^ (8 : ℕ) * L ^ (-K)) := by
      rw [show 2 * (2 * U ^ 2) * P ^ (4 : ℕ) = 4 * (U ^ 2 * P ^ (4 : ℕ)) by ring, hUY]
      ring
    _ = Real.sqrt Y * ((4 * C) * L ^ (8 * B : ℝ) * L ^ (-K)) := by rw [hP8eq]
    _ = Real.sqrt Y * ((4 * C) * L ^ (-A - 2 : ℝ)) := by
      have hExp : L ^ (8 * B : ℝ) * L ^ (-K) = L ^ (-A - 2 : ℝ) := by
        rw [← Real.rpow_add hLpos,
          show (8 * B : ℝ) + (-K) = -A - 2 by dsimp [K]; ring]
      rw [show 4 * C * L ^ (8 * B : ℝ) * L ^ (-K) =
        4 * C * (L ^ (8 * B : ℝ) * L ^ (-K)) by ring]
      rw [hExp]
    _ ≤ Real.sqrt Y * L ^ (-A : ℝ) :=
      mul_le_mul_of_nonneg_left hCpow (Real.sqrt_nonneg _)

private theorem lower_band_of_full_c0266z4n
    (S : Finset ℕ) (q : ℕ) (χ : DirichletCharacter ℂ q) (P Y : ℝ)
    (hfull : (∫ t in Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ)),
      ‖logPolynomial S (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) / 8) :
    (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ P ^ (64 : ℕ)},
      ‖logPolynomial S (fun p => χ p) t‖ ^ 4 -
        ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
          if x.1 * x.2 = y.1 * y.2 then ‖χ x.1 * χ x.2‖ ^ 2 else 0) ≤
      Y * P ^ (-12 : ℤ) / 8 := by
  let F : ℝ → ℝ := fun t =>
    ‖logPolynomial S (fun p => χ p) t‖ ^ 4 -
      ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
        if x.1 * x.2 = y.1 * y.2 then ‖χ x.1 * χ x.2‖ ^ 2 else 0
  let G : ℝ → ℝ := fun t => ‖logPolynomial S (fun p => χ p) t‖ ^ 4
  let band : Set ℝ := {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ P ^ (64 : ℕ)}
  have hband : band ⊆ Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ)) := by
    intro t ht
    exact abs_le.mp ht.2
  have hmeas : MeasurableSet band := by
    have hset : band = (fun t : ℝ => |t|) ⁻¹' Icc (P ^ (64 : ℕ) / 2) (P ^ (64 : ℕ)) := by
      ext t
      simp [band, Set.mem_Icc]
    rw [hset]
    exact measurableSet_Icc.preimage continuous_abs.measurable
  have hGcont : Continuous G := by
    dsimp [G]
    unfold logPolynomial LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hFcont : Continuous F := by
    dsimp [F]
    exact hGcont.sub continuous_const
  have hGint : IntegrableOn G (Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ))) :=
    hGcont.integrableOn_Icc
  have hGband : IntegrableOn G band := hGint.mono_set hband
  have hFband : IntegrableOn F band :=
    (hFcont.integrableOn_Icc (a := -(P ^ (64 : ℕ))) (b := P ^ (64 : ℕ))).mono_set hband
  have hpoint (t : ℝ) : F t ≤ G t := by
    dsimp [F, G]
    have hdiag : 0 ≤ ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
        if x.1 * x.2 = y.1 * y.2 then ‖χ x.1 * χ x.2‖ ^ 2 else 0 := by
      positivity
    linarith
  have h₁ : (∫ t in band, F t) ≤ ∫ t in band, G t :=
    setIntegral_mono_on hFband hGband hmeas (fun t _ => hpoint t)
  have h₂ : (∫ t in band, G t) ≤ ∫ t in Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ)), G t :=
    setIntegral_mono_set hGint (Eventually.of_forall fun t => by positivity)
      (Eventually.of_forall fun t ht => hband ht)
  exact h₁.trans (h₂.trans hfull)

set_option maxHeartbeats 800000 in
private theorem lower_fourth_integral_c0266z4n
    (B ε : ℝ) (hB : 1 / 10 ≤ B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let U := Y ^ (1 / 4 : ℝ) * P ^ 2
      let N := ⌊U ^ 2⌋₊ + 1
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      let Q := S ×ˢ S
      let f := fun x : ℕ × ℕ => x.1 * x.2
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ)),
            ‖logPolynomial S (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) / 8 := by
  have hBpos : 0 < B := by linarith
  let c : ℝ := 7 / 12 + ε / 2
  let θ : ℝ := c / 4
  let Θ : ℝ := c / 2 + 4 * B + 1
  have hc : 0 < c := by dsimp [c]; linarith
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hΘ : 0 < Θ := by dsimp [Θ]; positivity
  filter_upwards [orderedPrimePairPrefix_bound_c0266z4n (102 * B + 2) B ε
      (by positivity) hBpos hε,
    eventually_gt_atTop (Real.exp 1),
    Real.tendsto_log_atTop.eventually_ge_atTop (4 * (1 + 2 * Real.pi * Θ)),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hprefix hX hlarge hL1
  intro Y P S q hq hqP χ hχ
  let L := Real.log X
  let z := Task506b.z0 X B ε
  let U := Y ^ (1 / 4 : ℝ) * P ^ 2
  let N := ⌊U ^ 2⌋₊ + 1
  let Q := S ×ˢ S
  let f := fun x : ℕ × ℕ => x.1 * x.2
  let M := Q.image f
  let b := fun m => ∑ x ∈ Q.filter (fun x => f x = m), χ x.1 * χ x.2
  have hX0 : 0 < X := (Real.exp_pos 1).trans hX
  have hX1 : 1 ≤ X := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hlog1 : 1 ≤ L := by
    have h := (Real.log_lt_log (Real.exp_pos 1) hX).le
    rwa [Real.log_exp 1] at h
  have hL0 : 0 ≤ L := zero_le_one.trans hlog1
  have hLpos : 0 < L := zero_lt_one.trans_le hlog1
  have hP1 : 1 ≤ P := Real.one_le_rpow hlog1 hBpos.le
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hY0 : 0 < Y := by dsimp [Y, windowY]; positivity
  have hY1 : 1 ≤ Y := by
    dsimp [Y, windowY]
    exact Real.one_le_rpow hX1 (by linarith [hε])
  have hU0 : 0 < U := by
    dsimp [U]
    positivity
  have hU1 : 1 ≤ U := by
    dsimp [U]
    exact one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow hY1 (by norm_num)) (one_le_pow₀ hP1)
  have hU2 : 1 ≤ U ^ 2 := one_le_pow₀ hU1
  have hSmem : ∀ r, r ∈ S ↔ r.Prime ∧ z ≤ (r : ℝ) ∧ (r : ℝ) ≤ U := by
    intro r
    dsimp [S, z]
    exact factorSupport_mem_of_scale_c0266z4n Y P U _ hY0 hP0 rfl rfl r
  have hSprime : ∀ p ∈ S, p.Prime := fun p hp => ((hSmem p).mp hp).1
  have hχne : χ ≠ 1 := by
    intro h1
    haveI : NeZero q := ⟨by omega⟩
    have hcond := (DirichletCharacter.eq_one_iff_conductor_eq_one).mp h1
    have hprim := (DirichletCharacter.isPrimitive_def χ).mp hχ
    have hq1 : q = 1 := by linarith
    omega
  have hUeq : U = X ^ θ * P ^ 2 := by
    dsimp [U, Y, windowY, θ, c]
    rw [← Real.rpow_mul hX0.le]
    congr 1
    ring
  have hU2eq : U ^ 2 = X ^ (2 * θ) * P ^ (4 : ℕ) := by
    rw [hUeq, mul_pow]
    congr 1
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
      congr 1
      ring
    · ring
  have hlogP : Real.log P = B * Real.log L := by
    dsimp [P, L]
    exact Real.log_rpow hLpos B
  have hlogU2eq : Real.log (U ^ 2) = 2 * θ * L + 4 * (B * Real.log L) := by
    rw [hU2eq, Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hX0, Real.log_pow, hlogP]
    push_cast
    ring
  have hlogLle : Real.log L ≤ L := by
    have h := Real.log_le_sub_one_of_pos hLpos
    linarith
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hlog1
  have hlogU2 : Real.log (U ^ 2) ≤ (2 * θ + 4 * B) * L := by
    rw [hlogU2eq]
    have hblog : B * Real.log L ≤ B * L :=
      mul_le_mul_of_nonneg_left hlogLle hBpos.le
    nlinarith
  have hΘdef : Θ = 2 * θ + 4 * B + 1 := by dsimp [Θ, θ, c]; ring
  have hN : N - 1 = ⌊U ^ 2⌋₊ := Nat.add_sub_cancel _ _
  have hfloor1 : 1 ≤ ⌊U ^ 2⌋₊ := Nat.le_floor (by exact_mod_cast hU2)
  have hfloorReal : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
    rw [hN]
    exact_mod_cast hfloor1
  have hlogN0 : 0 ≤ Real.log (N - 1 : ℕ) := Real.log_nonneg hfloorReal
  have hlogN : Real.log (N - 1 : ℕ) ≤ Θ * L := by
    calc
      Real.log (N - 1 : ℕ) ≤ Real.log (U ^ 2) := by
        rw [hN]
        exact Real.log_le_log (by exact_mod_cast (zero_lt_one.trans_le hfloor1))
          (Nat.floor_le (by positivity))
      _ ≤ (2 * θ + 4 * B) * L := hlogU2
      _ ≤ Θ * L := by rw [hΘdef]; nlinarith
  have hSsub : M ⊆ Finset.range N := by
    intro m hm
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hp, hr⟩ := Finset.mem_product.mp hx
    have hpU := ((hSmem x.1).mp hp).2.2
    have hrU := ((hSmem x.2).mp hr).2.2
    have hmU : ((x.1 * x.2 : ℕ) : ℝ) ≤ U ^ 2 := by
      push_cast
      calc
        (x.1 : ℝ) * (x.2 : ℝ) ≤ U * U :=
          mul_le_mul hpU hrU (Nat.cast_nonneg _) (by positivity)
        _ = U ^ 2 := by ring
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.le_floor hmU)
  have hraw := logSpectrum_low_of_logSaving_general_c0266z4n
    (N := N) (Θ := Θ) hX hBpos hε hΘ hlarge (S := M) (c := b) hSsub hlogN0 hlogN
    (fun k hk => by
      simpa only [M, b, Q, f, S, Y, P, windowY] using hprefix q (by omega) hqP χ hχne k hk)
  have hfourth : (∫ t in Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ)),
      ‖logPolynomial S (fun p => χ p) t‖ ^ 4) =
      ∫ t in Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ)),
        ‖∑ m ∈ M, b m * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t)‖ ^ 2 := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    change ‖logPolynomial S (fun p => χ p) t‖ ^ 4 =
      ‖∑ m ∈ M, b m * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t)‖ ^ 2
    rw [← square_logPolynomial_c0266z4n S hSprime (fun p => χ p) t, norm_pow, ← pow_mul]
  rw [hfourth]
  simpa only [Y, P, windowY] using hraw

theorem lower_leaf_c0266z4n (B ε : ℝ)
    (hB : 1 / 10 ≤ B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ P ^ (64 : ℕ)},
            ‖logPolynomial S (fun p => χ p) t‖ ^ 4 -
              ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
                if x.1 * x.2 = y.1 * y.2 then ‖χ x.1 * χ x.2‖ ^ 2 else 0) ≤
            Y * P ^ (-12 : ℤ) / 8 := by
  filter_upwards [lower_fourth_integral_c0266z4n B ε hB hε hε'] with X hX
  intro Y P S q hq hqP χ hχ
  exact lower_band_of_full_c0266z4n S q χ P Y (hX q hq hqP χ hχ)

end
/-- LEAF. Lower piece of the middle-band estimate: eventually, for every
primitive character of conductor `q` with `2 ≤ q ≤ P`, the integral of the
fourth norm minus its equal-product diagonal over the lower frequency piece
`P ^ (64 : ℕ) / 2 ≤ |t| ≤ P ^ (64 : ℕ)` is at most one eighth of the target
budget `Y * P ^ (-12 : ℤ)`. -/
theorem leaf_P09_middle_band_lower_t372_m7q3 (B ε : ℝ)
    (hB : 1 / 10 ≤ B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ P ^ (64 : ℕ)},
            ‖logPolynomial S (fun p => χ p) t‖ ^ 4 -
              ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
                if x.1 * x.2 = y.1 * y.2 then ‖χ x.1 * χ x.2‖ ^ 2 else 0) ≤
            Y * P ^ (-12 : ℤ) / 8 := by
  exact lower_leaf_c0266z4n B ε hB hε hε'

/-- LEAF. Upper piece of the middle-band estimate: eventually, for every
primitive character of conductor `q` with `2 ≤ q ≤ P`, the integral of the
fourth norm minus its equal-product diagonal over the upper frequency piece
`P ^ (64 : ℕ) < |t| ≤ T'` is at most one eighth of the target budget
`Y * P ^ (-12 : ℤ)`. -/
theorem leaf_P09_middle_band_upper_t372_m7q3 (B ε : ℝ)
    (hB : 1 / 10 ≤ B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) < |t| ∧ |t| ≤ T'},
            ‖logPolynomial S (fun p => χ p) t‖ ^ 4 -
              ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
                if x.1 * x.2 = y.1 * y.2 then ‖χ x.1 * χ x.2‖ ^ 2 else 0) ≤
            Y * P ^ (-12 : ℤ) / 8 := by
  sorry

/-- Assembly of `leaf_P09_offdiag_middle_band_t372` from the pointwise
expansion, the cutoff ordering and the two frequency pieces. The middle band
splits at `P ^ 64` into the lower piece `P ^ 64 / 2 ≤ |t| ≤ P ^ 64` and the
upper piece `P ^ 64 < |t| ≤ T'`, and the two eighth budgets add to the quarter
budget. -/
theorem leaf_P09_offdiag_middle_band_t372_split (B ε : ℝ)
    (hB : 1 / 10 ≤ B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ T'},
            ‖logPolynomial S (fun p => χ p) t‖ ^ 4 -
              ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
                if x.1 * x.2 = y.1 * y.2 then ‖χ x.1 * χ x.2‖ ^ 2 else 0) ≤
            Y * P ^ (-12 : ℤ) / 4 := by
  obtain ⟨Xord, hord⟩ := Filter.eventually_atTop.mp
    (leaf_P09_middle_band_cutoff_le_t372_m7q3 B ε hB hε hε')
  obtain ⟨XL, hL⟩ := Filter.eventually_atTop.mp
    (leaf_P09_middle_band_lower_t372_m7q3 B ε hB hε hε')
  obtain ⟨XU, hU⟩ := Filter.eventually_atTop.mp
    (leaf_P09_middle_band_upper_t372_m7q3 B ε hB hε hε')
  refine Filter.eventually_atTop.mpr ⟨max (max Xord XL) XU, ?_⟩
  intro X hX
  have hXord : Xord ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hXL : XL ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hXU : XU ≤ X := (le_max_right _ _).trans hX
  dsimp only
  intro q hq hqP χ hχ
  let Y := windowY X ε
  let P := Real.log X ^ B
  let T' := highCutoff Y P * P ^ 2
  let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
  let F : ℝ → ℝ := fun t =>
    ‖logPolynomial S (fun p => χ p) t‖ ^ 4 -
      ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
        if x.1 * x.2 = y.1 * y.2 then ‖χ x.1 * χ x.2‖ ^ 2 else 0
  let inner : Set ℝ := {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ P ^ (64 : ℕ)}
  let outer : Set ℝ := {t : ℝ | P ^ (64 : ℕ) < |t| ∧ |t| ≤ T'}
  let band : Set ℝ := {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ T'}
  have hPord : P ^ (64 : ℕ) ≤ T' := by
    have h := hord X hXord
    dsimp only at h
    exact h
  have hnonneg : 0 ≤ P ^ (64 : ℕ) := by positivity
  have hTnonneg : 0 ≤ T' := le_trans hnonneg hPord
  have hinner_meas : MeasurableSet inner := by
    have hset : inner = (fun t : ℝ => |t|) ⁻¹' Icc (P ^ (64 : ℕ) / 2) (P ^ (64 : ℕ)) := by
      ext t; simp [inner, Set.mem_Icc]
    rw [hset]
    exact measurableSet_Icc.preimage continuous_abs.measurable
  have houter_meas : MeasurableSet outer := by
    have hset : outer = (fun t : ℝ => |t|) ⁻¹'
        (Ioi (P ^ (64 : ℕ)) ∩ Iic T') := by
      ext t; simp [outer]
    rw [hset]
    exact MeasurableSet.preimage
      (measurableSet_Ioi.inter measurableSet_Iic)
      continuous_abs.measurable
  have hdisj : Disjoint inner outer := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    have h1 : |t| ≤ P ^ (64 : ℕ) := ht1.2
    have h2 : P ^ (64 : ℕ) < |t| := ht2.1
    linarith
  have hband_union : band = inner ∪ outer := by
    ext t
    simp only [band, inner, outer, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hle : |t| ≤ P ^ (64 : ℕ)
      · exact Or.inl ⟨h1, hle⟩
      · exact Or.inr ⟨lt_of_not_ge hle, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, le_trans h2 hPord⟩
      · exact ⟨by linarith, h2⟩
  have hFcont : Continuous F := by
    have hpoly : Continuous (fun t : ℝ => logPolynomial S (fun p => χ p) t) := by
      unfold logPolynomial
      refine continuous_finsetSum _ ?_
      intro m hm
      refine continuous_const.mul ?_
      unfold LeanLab.PNTPort.LargeSieve.e
      fun_prop
    have hpow : Continuous (fun t : ℝ => ‖logPolynomial S (fun p => χ p) t‖ ^ 4) :=
      (hpoly.norm).pow 4
    dsimp only [F]
    exact hpow.sub continuous_const
  have hinnerInt : IntegrableOn F inner := by
    apply (hFcont.integrableOn_Icc (a := -(P ^ (64 : ℕ))) (b := P ^ (64 : ℕ))).mono_set ?_
    intro t ht
    exact abs_le.mp ht.2
  have houterInt : IntegrableOn F outer := by
    apply (hFcont.integrableOn_Icc (a := -T') (b := T')).mono_set ?_
    intro t ht
    exact abs_le.mp ht.2
  have hSplit : (∫ t in band, F t) =
      (∫ t in inner, F t) + (∫ t in outer, F t) := by
    rw [hband_union]
    exact setIntegral_union hdisj houter_meas hinnerInt houterInt
  change (∫ t in band, F t) ≤ Y * P ^ (-12 : ℤ) / 4
  rw [hSplit]
  have hi : (∫ t in inner, F t) ≤ Y * P ^ (-12 : ℤ) / 8 :=
    hL X hXL q hq hqP χ hχ
  have ho : (∫ t in outer, F t) ≤ Y * P ^ (-12 : ℤ) / 8 :=
    hU X hXU q hq hqP χ hχ
  calc (∫ t in inner, F t) + (∫ t in outer, F t)
      ≤ Y * P ^ (-12 : ℤ) / 8 + Y * P ^ (-12 : ℤ) / 8 := add_le_add hi ho
    _ = Y * P ^ (-12 : ℤ) / 4 := by ring

end

end LeanLab.KumchevLiu2007.BlockSplit628

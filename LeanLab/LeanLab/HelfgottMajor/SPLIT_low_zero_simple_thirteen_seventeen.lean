import LeanLab.HelfgottMajor.ZeroCount1623
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeGeneric_z4q7

/-!
# Split of the simplicity leaves at conductors `13` and `17`, burst 20261127 S2

The burst S2 split files `SPLIT_veryLow_level_thirteen_sum_le_one` and
`SPLIT_veryLow_level_seventeen_sum_le_one` each carry a simplicity LEAF,
`thirteen_low_zero_simple` and `seventeen_low_zero_simple`: a zero of `L(s, χ)`, `χ` primitive
modulo `13` or `17`, within `1/100` of `1/2 + 0.88396 i`, respectively `1/2 + 0.39131 i`, has
multiplicity at most one. Platt [Pla11], cited in Helfgott arXiv 1305.2897v4 Section 4.6 page 56,
certifies simplicity of an isolated zero through the nonvanishing of `L'`. This file splits off
that numerical input as one LEAF per conductor, `deriv L(·, χ) ρ ≠ 0`, and proves the passage
from a nonzero derivative to multiplicity one in Lean, `mult_le_one_of_deriv_ne_zero`, by
Mathlib's `AnalyticAt.analyticOrderAt_eq_one_of_zero_deriv_ne_zero`.

The twins `thirteen_low_zero_simple_of_leaves` and `seventeen_low_zero_simple_of_leaves` have
exactly the statements of the two leaves. AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.SPLIT_low_zero_simple_thirteen_seventeen
open Complex
open LeanLab.HelfgottMajor.ZeroCount1623

variable {q : ℕ} [NeZero q]

/-- A zero `ρ ≠ 1` of `L(s, χ)` at which the derivative does not vanish has multiplicity at most
one. Proved, by analyticity of `L(s, χ)` off `s = 1`. -/
theorem mult_le_one_of_deriv_ne_zero (χ : DirichletCharacter ℂ q) (ρ : ℂ) (hρ : ρ ≠ 1)
    (hL : DirichletCharacter.LFunction χ ρ = 0)
    (hd : deriv (DirichletCharacter.LFunction χ) ρ ≠ 0) : mult χ ρ ≤ 1 := by
  have hdiff : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) {s : ℂ | s ≠ 1} :=
    fun s hs => (DirichletCharacter.differentiableAt_LFunction χ s (Or.inl hs)).differentiableWithinAt
  have hopen : IsOpen {s : ℂ | s ≠ 1} := isOpen_ne
  have han : AnalyticAt ℂ (DirichletCharacter.LFunction χ) ρ :=
    hdiff.analyticAt (hopen.mem_nhds hρ)
  have h1 := han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hL hd
  simp [mult, analyticOrderNatAt, h1]

/-- A point within `1/100` of `1/2 + y i` is not `1`. -/
theorem ne_one_of_near_half {ρ c : ℂ} (hc : c.re = 1 / 2) (hd : ‖ρ - c‖ < 1 / 100) : ρ ≠ 1 := by
  rintro rfl
  have h := (Complex.abs_re_le_norm (1 - c)).trans_lt hd
  rw [sub_re, one_re, hc, abs_of_pos (by norm_num)] at h
  norm_num at h

/-- If `‖f'(c)‖ ≥ 1/2` and `‖f'(ρ) - f'(c)‖ ≤ 1/10`, then `f'(ρ) ≠ 0`. Proved. The burst
S2 numerics give `|L'(c)| ≈ 0.877` and `|L'(ρ) - L'(c)| ≤ 0.0095` on the conductor `13` disk,
and `0.837` with `≤ 0.0059` at conductor `17`. -/
theorem deriv_ne_zero_of_centre_osc_bound (f : ℂ → ℂ) (c ρ : ℂ)
    (hcentre : 1 / 2 ≤ ‖deriv f c‖) (hosc : ‖deriv f ρ - deriv f c‖ ≤ 1 / 10) :
    deriv f ρ ≠ 0 := by
  intro h0
  have hle : ‖deriv f c‖ ≤ 1 / 10 := by
    simpa [h0] using hosc
  linarith


/-! ### Private helpers for the two simplicity leaves (tag `m3v8`) -/

open LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux

private lemma pairC_norm_le_m3v8 (z : ℚ × ℚ) :
    ‖((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)‖ ≤ ((|z.1| + |z.2| : ℚ) : ℝ) :=
  TC_norm_le_gabs1_z4q7 z

private lemma cpow_half_auxN_m3v8 (q N a : ℕ) (hq : 0 < q) (hM : 0 < q*N+a) (s : ℂ) :
    (q:ℂ)^(-s) * ((((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s)) / 2) =
      (((q*N+a:ℕ):ℂ))^(-s) * (1 / 2) := by
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hbase : ((N:ℂ) + (a:ℂ) / (q:ℂ)) = ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) := by
    push_cast; field_simp [hqC]
  rw [hbase]
  have h := cpow_mul_div_base_nat_z4q7 q (q*N+a) hq hM s
  calc (q:ℂ)^(-s) * (((((q*N+a:ℕ):ℂ)) / (q:ℂ))^(-s) / 2)
      = ((q:ℂ)^(-s) * (((((q*N+a:ℕ):ℂ)) / (q:ℂ))^(-s))) / 2 := by ring
    _ = (((q*N+a:ℕ):ℂ))^(-s) / 2 := by rw [h]
    _ = (((q*N+a:ℕ):ℂ))^(-s) * (1 / 2) := by ring

private lemma cpow_pole_auxN_m3v8 (q N a : ℕ) (hq : 0 < q) (hM : 0 < q*N+a) (s : ℂ) :
    (q:ℂ)^(-s) * ((((N:ℂ) + (a:ℂ) / (q:ℂ))^(1 - s)) / (s - 1)) =
      (((q*N+a:ℕ):ℂ))^(-s) *
        (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((s - 1)⁻¹)) := by
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hbase : ((N:ℂ) + (a:ℂ) / (q:ℂ)) = ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) := by
    push_cast; field_simp [hqC]
  set M : ℕ := q*N + a
  have hMC : ((M:ℕ):ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [hbase, cpow_div_nat_z4q7 q M hq hM (1 - s)]
  rw [cpow_one_sub_nat_z4q7 M hM s, cpow_one_sub_nat_z4q7 q hq s]
  have hqpow : (q:ℂ)^(-s) ≠ 0 := by rw [Complex.cpow_ne_zero_iff]; exact Or.inl hqC
  have hMpow : ((M:ℕ):ℂ)^(-s) ≠ 0 := by rw [Complex.cpow_ne_zero_iff]; exact Or.inl hMC
  field_simp [hqC, hMC, hqpow, hMpow]

private lemma cpow_B2_auxN_m3v8 (q N a : ℕ) (hq : 0 < q) (hM : 0 < q*N+a) (s : ℂ) :
    (q:ℂ)^(-s) * (s * ((((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s - 1))) / 12) =
      (((q*N+a:ℕ):ℂ))^(-s) *
        (((q:ℂ) * s) / (12 * ((((q*N+a:ℕ):ℂ))))) := by
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hbase : ((N:ℂ) + (a:ℂ) / (q:ℂ)) = ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) := by
    push_cast; field_simp [hqC]
  set M : ℕ := q*N + a
  have hMC : ((M:ℕ):ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [hbase, cpow_div_nat_z4q7 q M hq hM (-s - 1)]
  rw [cpow_neg_sub_one_nat_z4q7 M hM s, cpow_neg_sub_one_nat_z4q7 q hq s]
  have hqpow : (q:ℂ)^(-s) ≠ 0 := by rw [Complex.cpow_ne_zero_iff]; exact Or.inl hqC
  have hMpow : ((M:ℕ):ℂ)^(-s) ≠ 0 := by rw [Complex.cpow_ne_zero_iff]; exact Or.inl hMC
  field_simp [hqC, hMC, hqpow, hMpow]

private lemma EM2_single_eq_gen_m3v8 (q N a : ℕ) (hq : 0 < q) (ha1 : 1 ≤ a) (s : ℂ)
    (hs1 : s ≠ 1) :
    (q:ℂ)^(-s) *
      ((∑ n ∈ Finset.range N, ((n:ℂ) + (a:ℂ) / (q:ℂ))^(-s)) +
        ((N:ℂ) + (a:ℂ) / (q:ℂ))^(1 - s) / (s - 1) +
        ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s) / 2 +
        s * ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s - 1) / 12) =
    (∑ n ∈ Finset.range N, (((q*n+a:ℕ):ℂ))^(-s)) +
      (((q*N+a:ℕ):ℂ))^(-s) *
        (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((s - 1)⁻¹) + 1 / 2 +
          (q:ℂ) * s / (12 * ((((q*N+a:ℕ):ℂ))))) := by
  have hMpos : 0 < q*N + a := by omega
  have hsum : (q:ℂ)^(-s) * (∑ n ∈ Finset.range N, ((n:ℂ) + (a:ℂ) / (q:ℂ))^(-s))
      = ∑ n ∈ Finset.range N, (((q*n+a:ℕ):ℂ))^(-s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro n hn
    have hna : 0 < q*n + a := by
      have : 0 ≤ q*n := by positivity
      omega
    exact cpow_frac_aux_z4q7 q n a hq hna s
  rw [mul_add, mul_add, mul_add, hsum, cpow_pole_auxN_m3v8 q N a hq hMpos s,
    cpow_half_auxN_m3v8 q N a hq hMpos s, cpow_B2_auxN_m3v8 q N a hq hMpos s]
  ring

private lemma hasDerivAt_nat_cpow_neg_m3v8 (m : ℕ) (hm : 0 < m) (s : ℂ) :
    HasDerivAt (fun z : ℂ => ((m:ℂ))^(-z)) (-(Real.log m : ℂ) * ((m:ℂ))^(-s)) s := by
  have hmc : ((m:ℂ)) ≠ 0 := by exact_mod_cast hm.ne'
  have h : HasDerivAt (fun z : ℂ => ((m:ℂ))^((-z))) (((m:ℂ))^(-s) * Complex.log ((m:ℂ)) * (-1)) s := by
    simpa using (hasDerivAt_neg' s).const_cpow (c := ((m:ℂ))) (Or.inl hmc)
  have hlog : Complex.log ((m:ℂ)) = (Real.log m : ℂ) := by
    rw [← Complex.ofReal_natCast m, ← Complex.ofReal_log (Nat.cast_nonneg m)]
  convert h using 1
  rw [hlog]
  ring

private lemma hasDerivAt_Pj_m3v8 (m j : ℕ) (hm : 0 < m) (s : ℂ) :
    HasDerivAt (fun z : ℂ => (-(Real.log m : ℂ))^j * ((m:ℂ))^(-z))
      ((-(Real.log m : ℂ))^(j+1) * ((m:ℂ))^(-s)) s := by
  have h := (hasDerivAt_nat_cpow_neg_m3v8 m hm s).const_mul ((-(Real.log m : ℂ))^j)
  convert h using 1
  ring

private lemma hasDerivAt_R0_m3v8 (q N a : ℕ) (s : ℂ) (hs1 : s ≠ 1) :
    HasDerivAt
      (fun z : ℂ => (((q*N+a:ℕ):ℂ)) / (q:ℂ) * (z - 1)⁻¹ + 1 / 2 +
        (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ)))))
      (-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((s - 1)^2)⁻¹ +
        (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ))))) s := by
  have hden : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hinv : HasDerivAt (fun z : ℂ => (z - 1)⁻¹) (-((s - 1)^2)⁻¹) s := by
    have h := ((hasDerivAt_id s).sub_const (1 : ℂ)).inv hden
    convert h using 1
    · ext z; rfl
    · simp only [id_eq]; ring
  have hlin : HasDerivAt (fun z : ℂ => (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ)))))
      ((q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ))))) s := by
    have h1 : HasDerivAt (fun z : ℂ => (q:ℂ) * z) (q:ℂ) s := by
      simpa using (hasDerivAt_id s).const_mul (q:ℂ)
    exact h1.div_const (12 * ((((q*N+a:ℕ):ℂ))))
  have h := ((hinv.const_mul ((((q*N+a:ℕ):ℂ)) / (q:ℂ))).add_const (1/2)).add hlin
  convert h using 1
  ring

private lemma hasDerivAt_R1_m3v8 (q N a : ℕ) (s : ℂ) (hs1 : s ≠ 1) :
    HasDerivAt
      (fun z : ℂ => -((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
        (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ)))))
      (2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((s - 1)^3)⁻¹) s := by
  have hden : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hbase : HasDerivAt (fun z : ℂ => (z - 1)^2) (2 * (s - 1)) s := by
    have h := ((hasDerivAt_id s).sub_const (1 : ℂ)).pow 2
    convert h using 1
    · ext z; rfl
    · simp only [id_eq]; ring
  have hp : (s - 1)^2 ≠ 0 := pow_ne_zero 2 hden
  have h2 : HasDerivAt (fun z : ℂ => ((z - 1)^2)⁻¹) (-2 * ((s - 1)^3)⁻¹) s := by
    have h := hbase.inv hp
    convert h using 1
    field_simp [hden]
  have h := (h2.const_mul (-((((q*N+a:ℕ):ℂ)) / (q:ℂ)))).add_const ((q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ)))))
  convert h using 1
  ring

private lemma hasDerivAt_R2_m3v8 (q N a : ℕ) (s : ℂ) (hs1 : s ≠ 1) :
    HasDerivAt
      (fun z : ℂ => 2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^3)⁻¹)
      (-6 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((s - 1)^4)⁻¹) s := by
  have hden : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hbase : HasDerivAt (fun z : ℂ => (z - 1)^3) (3 * (s - 1)^2) s := by
    have h := ((hasDerivAt_id s).sub_const (1 : ℂ)).pow 3
    convert h using 1
    · ext z; rfl
    · simp only [id_eq]; ring
  have hp : (s - 1)^3 ≠ 0 := pow_ne_zero 3 hden
  have h := hbase.inv hp
  have h' := h.const_mul (2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)))
  convert h' using 1
  field_simp [hden]
  ring

private lemma hasDerivAt_T0_m3v8 (q N a : ℕ) (hq : 0 < q) (ha : 1 ≤ a)
    (s : ℂ) (hs1 : s ≠ 1) :
    HasDerivAt
      (fun z : ℂ => (Finset.range N).sum (fun n => (((q*n+a:ℕ):ℂ))^(-z)) +
        (((q*N+a:ℕ):ℂ))^(-z) *
          (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
            (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ))))))
      ((Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ)) * (((q*n+a:ℕ):ℂ))^(-s)) +
        (-(Real.log (q*N+a) : ℂ) * (((q*N+a:ℕ):ℂ))^(-s)) *
          (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (s - 1)⁻¹ + 1 / 2 +
            (q:ℂ) * s / (12 * ((((q*N+a:ℕ):ℂ))))) +
        (((q*N+a:ℕ):ℂ))^(-s) *
          (-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((s - 1)^2)⁻¹ +
            (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ)))))) s := by
  have hsum : HasDerivAt (fun z : ℂ => (Finset.range N).sum (fun n => (((q*n+a:ℕ):ℂ))^(-z)))
      ((Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ)) * (((q*n+a:ℕ):ℂ))^(-s))) s := by
    refine HasDerivAt.fun_sum ?_
    intro n hn
    have hpos : 0 < q*n + a := by
      have : 0 ≤ q*n := by positivity
      omega
    have h := hasDerivAt_Pj_m3v8 (q*n+a) 0 hpos s
    simpa using h
  have hmbpos : 0 < q*N + a := by omega
  have hp := hasDerivAt_Pj_m3v8 (q*N+a) 0 hmbpos s
  have hR := hasDerivAt_R0_m3v8 q N a s hs1
  have hprod := hp.mul hR
  have htot := hsum.add hprod
  convert htot using 1
  · ext z; simp only [Pi.add_apply, Pi.mul_apply]; push_cast; ring_nf
  · simp only [show (0 + 1 : ℕ) = 1 by norm_num, pow_one, pow_zero, one_mul]
    push_cast; ring_nf

private lemma hasDerivAt_T1_m3v8 (q N a : ℕ) (hq : 0 < q) (ha : 1 ≤ a)
    (s : ℂ) (hs1 : s ≠ 1) :
    HasDerivAt
      (fun z : ℂ =>
        (Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ)) * (((q*n+a:ℕ):ℂ))^(-z)) +
        (-(Real.log (q*N+a) : ℂ) * (((q*N+a:ℕ):ℂ))^(-z)) *
          (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
            (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ))))) +
        (((q*N+a:ℕ):ℂ))^(-z) *
          (-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
            (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ))))))
      ((Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ))^2 * (((q*n+a:ℕ):ℂ))^(-s)) +
        ((-(Real.log (q*N+a) : ℂ))^2 * (((q*N+a:ℕ):ℂ))^(-s)) *
          (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (s - 1)⁻¹ + 1 / 2 +
            (q:ℂ) * s / (12 * ((((q*N+a:ℕ):ℂ))))) +
        2 * ((-(Real.log (q*N+a) : ℂ) * (((q*N+a:ℕ):ℂ))^(-s)) *
          (-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((s - 1)^2)⁻¹ +
            (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ)))))) +
        (((q*N+a:ℕ):ℂ))^(-s) *
          (2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((s - 1)^3)⁻¹)) s := by
  have hsum : HasDerivAt
      (fun z : ℂ => (Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ)) * (((q*n+a:ℕ):ℂ))^(-z)))
      ((Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ))^2 * (((q*n+a:ℕ):ℂ))^(-s))) s := by
    refine HasDerivAt.fun_sum ?_
    intro n hn
    have hpos : 0 < q*n + a := by
      have : 0 ≤ q*n := by positivity
      omega
    have h := hasDerivAt_Pj_m3v8 (q*n+a) 1 hpos s
    convert h using 1
    · push_cast; ring_nf
    · simp only [show (1 + 1 : ℕ) = 2 by norm_num, pow_one]
      push_cast; ring_nf
  have hmbpos : 0 < q*N + a := by omega
  have hp1 := hasDerivAt_Pj_m3v8 (q*N+a) 1 hmbpos s
  have hp0 := hasDerivAt_Pj_m3v8 (q*N+a) 0 hmbpos s
  have hR0 := hasDerivAt_R0_m3v8 q N a s hs1
  have hR1 := hasDerivAt_R1_m3v8 q N a s hs1
  have hterm1 := hp1.mul hR0
  have hterm2 := hp0.mul hR1
  have htot := (hsum.add hterm1).add hterm2
  convert htot using 1
  · ext z; simp only [Pi.add_apply, Pi.mul_apply]; push_cast; ring_nf
  · simp only [show (0 + 1 : ℕ) = 1 by norm_num, show (1 + 1 : ℕ) = 2 by norm_num,
      pow_one, pow_zero, one_mul]
    push_cast; ring_nf

private lemma hasDerivAt_T2_m3v8 (q N a : ℕ) (hq : 0 < q) (ha : 1 ≤ a)
    (s : ℂ) (hs1 : s ≠ 1) :
    HasDerivAt
      (fun z : ℂ =>
        (Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ))^2 * (((q*n+a:ℕ):ℂ))^(-z)) +
        ((-(Real.log (q*N+a) : ℂ))^2 * (((q*N+a:ℕ):ℂ))^(-z)) *
          (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
            (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ))))) +
        2 * ((-(Real.log (q*N+a) : ℂ) * (((q*N+a:ℕ):ℂ))^(-z)) *
          (-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
            (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ)))))) +
        (((q*N+a:ℕ):ℂ))^(-z) *
          (2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^3)⁻¹))
      ((Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ))^3 * (((q*n+a:ℕ):ℂ))^(-s)) +
        ((-(Real.log (q*N+a) : ℂ))^3 * (((q*N+a:ℕ):ℂ))^(-s)) *
          (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (s - 1)⁻¹ + 1 / 2 +
            (q:ℂ) * s / (12 * ((((q*N+a:ℕ):ℂ))))) +
        3 * (((-(Real.log (q*N+a) : ℂ))^2 * (((q*N+a:ℕ):ℂ))^(-s)) *
          (-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((s - 1)^2)⁻¹ +
            (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ)))))) +
        3 * ((-(Real.log (q*N+a) : ℂ) * (((q*N+a:ℕ):ℂ))^(-s)) *
          (2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((s - 1)^3)⁻¹)) +
        (((q*N+a:ℕ):ℂ))^(-s) *
          (-6 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((s - 1)^4)⁻¹)) s := by
  have hsum : HasDerivAt
      (fun z : ℂ => (Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ))^2 * (((q*n+a:ℕ):ℂ))^(-z)))
      ((Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ))^3 * (((q*n+a:ℕ):ℂ))^(-s))) s := by
    refine HasDerivAt.fun_sum ?_
    intro n hn
    have hpos : 0 < q*n + a := by
      have : 0 ≤ q*n := by positivity
      omega
    have h := hasDerivAt_Pj_m3v8 (q*n+a) 2 hpos s
    convert h using 1
    · push_cast; ring_nf
    · simp only [show (2 + 1 : ℕ) = 3 by norm_num]
      push_cast; ring_nf
  have hmbpos : 0 < q*N + a := by omega
  have hp2 := hasDerivAt_Pj_m3v8 (q*N+a) 2 hmbpos s
  have hp1 := hasDerivAt_Pj_m3v8 (q*N+a) 1 hmbpos s
  have hp0 := hasDerivAt_Pj_m3v8 (q*N+a) 0 hmbpos s
  have hR0 := hasDerivAt_R0_m3v8 q N a s hs1
  have hR1 := hasDerivAt_R1_m3v8 q N a s hs1
  have hR2 := hasDerivAt_R2_m3v8 q N a s hs1
  have ht1 := hp2.mul hR0
  have ht2 := (hp1.mul hR1).const_mul 2
  have ht3 := hp0.mul hR2
  have htot := ((hsum.add ht1).add ht2).add ht3
  convert htot using 1
  · ext z; simp only [Pi.add_apply, Pi.mul_apply]; push_cast; ring_nf
  · simp only [show (0 + 1 : ℕ) = 1 by norm_num, show (1 + 1 : ℕ) = 2 by norm_num,
      show (2 + 1 : ℕ) = 3 by norm_num, pow_one, pow_zero, one_mul]
    push_cast; ring_nf

open MeasureTheory Set Filter Topology HurwitzZeta

private lemma L_sub_P0_m3v8 (χ : DirichletCharacter ℂ q) (hq : 0 < q) {N : ℕ}
    {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    DirichletCharacter.LFunction χ s -
      (Finset.Icc 1 q).sum (fun a => χ a *
        ((Finset.range N).sum (fun n => (((q*n+a:ℕ):ℂ))^(-s)) +
          (((q*N+a:ℕ):ℂ))^(-s) *
            (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((s - 1)⁻¹) + 1 / 2 +
              (q:ℂ) * s / (12 * ((((q*N+a:ℕ):ℂ))))))) =
      (q:ℂ)^(-s) *
        (Finset.Icc 1 q).sum (fun a => χ a *
          (-(s * (s + 1) / 2) *
            ∫ u in Ioi (N:ℝ),
              ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
                ((((u : ℝ) + (a : ℝ) / q : ℝ)) : ℂ) ^ (-s - 2))) := by
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hP : (Finset.Icc 1 q).sum (fun a => χ a *
        ((Finset.range N).sum (fun n => (((q*n+a:ℕ):ℂ))^(-s)) +
          (((q*N+a:ℕ):ℂ))^(-s) *
            (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((s - 1)⁻¹) + 1 / 2 +
              (q:ℂ) * s / (12 * ((((q*N+a:ℕ):ℂ)))))))
      = (q:ℂ)^(-s) *
        (Finset.Icc 1 q).sum (fun a =>
          χ a * ((∑ n ∈ Finset.range N, (((n:ℂ) + (a:ℂ) / (q:ℂ))^(-s))) +
            ((N:ℂ) + (a:ℂ) / (q:ℂ))^(1 - s) / (s - 1) +
            ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s) / 2 +
            s * ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s - 1) / 12)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hsingle := EM2_single_eq_gen_m3v8 q N a hq ha1 s hs1
    rw [← hsingle]
    ring
  have hL := LFunction_eq_sum_Icc_z4q7 χ s
  have hsum : ∀ a ∈ Finset.Icc 1 q,
      (q:ℂ)^(-s) * (χ a * hurwitzZeta ((((a : ℝ) / q : ℝ)) : UnitAddCircle) s) -
        (q:ℂ)^(-s) * (χ a *
          ((∑ n ∈ Finset.range N, (((n:ℂ) + (a:ℂ) / (q:ℂ))^(-s))) +
            ((N:ℂ) + (a:ℂ) / (q:ℂ))^(1 - s) / (s - 1) +
            ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s) / 2 +
            s * ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s - 1) / 12))
      = (q:ℂ)^(-s) * (χ a *
          (-(s * (s + 1) / 2) *
            ∫ u in Ioi (N:ℝ),
              ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
                ((((u : ℝ) + (a : ℝ) / q : ℝ)) : ℂ) ^ (-s - 2))) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haq : a ≤ q := (Finset.mem_Icc.mp ha).2
    have hβ0 : 0 < (a : ℝ) / q := div_pos (by exact_mod_cast (show 0 < a by omega)) hqR
    have hβ1 : (a : ℝ) / q ≤ 1 := (div_le_one hqR).mpr (by exact_mod_cast haq)
    have hEM := hurwitzZeta_EM2_z4q7 hβ0 hβ1 hs hs1 N
    have hEM' : hurwitzZeta ((((a : ℝ) / q : ℝ)) : UnitAddCircle) s -
        (∑ n ∈ Finset.range N, (((n:ℂ) + (a:ℂ) / (q:ℂ))^(-s))) =
        ((N:ℂ) + (a:ℂ) / (q:ℂ))^(1 - s) / (s - 1) +
          ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s) / 2 +
          s * ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s - 1) / 12 -
          s * (s + 1) / 2 *
            ∫ u in Ioi (N:ℝ),
              ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
                ((((u : ℝ) + (a : ℝ) / q : ℝ)) : ℂ) ^ (-s - 2) := by
      convert hEM using 2 <;> push_cast <;> ring
    have hdel : hurwitzZeta ((((a : ℝ) / q : ℝ)) : UnitAddCircle) s -
        ((∑ n ∈ Finset.range N, (((n:ℂ) + (a:ℂ) / (q:ℂ))^(-s))) +
          ((N:ℂ) + (a:ℂ) / (q:ℂ))^(1 - s) / (s - 1) +
          ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s) / 2 +
          s * ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s - 1) / 12) =
        -(s * (s + 1) / 2 *
          ∫ u in Ioi (N:ℝ),
            ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
              ((((u : ℝ) + (a : ℝ) / q : ℝ)) : ℂ) ^ (-s - 2)) := by
      calc hurwitzZeta ((((a : ℝ) / q : ℝ)) : UnitAddCircle) s -
          ((∑ n ∈ Finset.range N, (((n:ℂ) + (a:ℂ) / (q:ℂ))^(-s))) +
            ((N:ℂ) + (a:ℂ) / (q:ℂ))^(1 - s) / (s - 1) +
            ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s) / 2 +
            s * ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s - 1) / 12) =
            (hurwitzZeta ((((a : ℝ) / q : ℝ)) : UnitAddCircle) s -
              (∑ n ∈ Finset.range N, (((n:ℂ) + (a:ℂ) / (q:ℂ))^(-s)))) -
            (((N:ℂ) + (a:ℂ) / (q:ℂ))^(1 - s) / (s - 1) +
              ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s) / 2 +
              s * ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s - 1) / 12) := by ring
        _ = - (s * (s + 1) / 2 *
          ∫ u in Ioi (N:ℝ),
            ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
              ((((u : ℝ) + (a : ℝ) / q : ℝ)) : ℂ) ^ (-s - 2)) := by
          rw [hEM']; ring
    have hfactor : (q:ℂ)^(-s) * (χ a * hurwitzZeta ((((a : ℝ) / q : ℝ)) : UnitAddCircle) s) -
        (q:ℂ)^(-s) * (χ a *
          ((∑ n ∈ Finset.range N, (((n:ℂ) + (a:ℂ) / (q:ℂ))^(-s))) +
            ((N:ℂ) + (a:ℂ) / (q:ℂ))^(1 - s) / (s - 1) +
            ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s) / 2 +
            s * ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s - 1) / 12)) =
        (q:ℂ)^(-s) * χ a *
          (hurwitzZeta ((((a : ℝ) / q : ℝ)) : UnitAddCircle) s -
            ((∑ n ∈ Finset.range N, (((n:ℂ) + (a:ℂ) / (q:ℂ))^(-s))) +
              ((N:ℂ) + (a:ℂ) / (q:ℂ))^(1 - s) / (s - 1) +
              ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s) / 2 +
              s * ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s - 1) / 12)) := by ring
    rw [hfactor, hdel]
    ring
  calc DirichletCharacter.LFunction χ s -
      (Finset.Icc 1 q).sum (fun a => χ a *
        ((Finset.range N).sum (fun n => (((q*n+a:ℕ):ℂ))^(-s)) +
          (((q*N+a:ℕ):ℂ))^(-s) *
            (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((s - 1)⁻¹) + 1 / 2 +
              (q:ℂ) * s / (12 * ((((q*N+a:ℕ):ℂ)))))))
      = (q:ℂ)^(-s) *
          (Finset.Icc 1 q).sum (fun a => χ a * hurwitzZeta ((((a : ℝ) / q : ℝ)) : UnitAddCircle) s) -
        (q:ℂ)^(-s) *
          (Finset.Icc 1 q).sum (fun a => χ a *
            ((∑ n ∈ Finset.range N, (((n:ℂ) + (a:ℂ) / (q:ℂ))^(-s))) +
              ((N:ℂ) + (a:ℂ) / (q:ℂ))^(1 - s) / (s - 1) +
              ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s) / 2 +
              s * ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s - 1) / 12)) := by
        rw [hL, hP]
    _ = (Finset.Icc 1 q).sum (fun a =>
          ((q:ℂ)^(-s) * (χ a * hurwitzZeta ((((a : ℝ) / q : ℝ)) : UnitAddCircle) s) -
            (q:ℂ)^(-s) * (χ a *
              ((∑ n ∈ Finset.range N, (((n:ℂ) + (a:ℂ) / (q:ℂ))^(-s))) +
                ((N:ℂ) + (a:ℂ) / (q:ℂ))^(1 - s) / (s - 1) +
                ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s) / 2 +
                s * ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s - 1) / 12)))) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_sub_distrib]
    _ = (Finset.Icc 1 q).sum (fun a => (q:ℂ)^(-s) * (χ a *
          (-(s * (s + 1) / 2) *
            ∫ u in Ioi (N:ℝ),
              ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
                ((((u : ℝ) + (a : ℝ) / q : ℝ)) : ℂ) ^ (-s - 2)))) :=
        Finset.sum_congr rfl hsum
    _ = (q:ℂ)^(-s) * (Finset.Icc 1 q).sum (fun a => χ a *
          (-(s * (s + 1) / 2) *
            ∫ u in Ioi (N:ℝ),
              ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
                ((((u : ℝ) + (a : ℝ) / q : ℝ)) : ℂ) ^ (-s - 2))) := by
        rw [Finset.mul_sum]


private lemma hasDerivAt_Eterm_m3v8 (q N a : ℕ) (hq : 0 < q) (ha : 1 ≤ a)
    {s : ℂ} (hs : -1 < s.re) :
    let β : ℝ := (a : ℝ) / q
    let J : ℂ → ℂ := fun z => ∫ u in Ioi (N:ℝ),
      ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
        ((((u : ℝ) + β : ℝ)) : ℂ) ^ (-z - 2)
    HasDerivAt (fun z : ℂ => -(z * (z + 1) / 2) * J z)
      (-((2 * s + 1) / 2) * J s +
        -(s * (s + 1) / 2) *
          (∫ u in Ioi (N:ℝ),
            ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
              (-(((Real.log (u + β) : ℝ) : ℂ))) *
              ((((u : ℝ) + β : ℝ)) : ℂ) ^ (-s - 2))) s := by
  intro β J
  have hβ0 : 0 < β := div_pos (by exact_mod_cast (show 0 < a by omega)) (by exact_mod_cast hq)
  have hJ := hasDerivAt_B2_integral_z4q7 (β := β) hβ0 N (s := s) hs
  have hpoly : HasDerivAt (fun z : ℂ => -(z * (z + 1) / 2)) (-((2 * s + 1) / 2)) s := by
    have h1 : HasDerivAt (fun z : ℂ => z * (z + 1)) (2 * s + 1) s := by
      have h := (hasDerivAt_id s).mul ((hasDerivAt_id s).add_const (1:ℂ))
      convert h using 1
      · ext z; simp only [Pi.mul_apply, id_eq]
      · simp [id_eq]; ring
    have h2 := h1.div_const 2
    have h2neg := h2.neg
    convert h2neg using 1
  have h := hpoly.mul hJ
  simpa only [J, Pi.mul_def] using h

private lemma integrableOn_log_rpow_shift_m3v8 {β : ℝ} (hβ : 0 < β) {N : ℕ}
    (hN : 1 ≤ N) {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun u : ℝ => Real.log (u + β) * (u + β) ^ (-p - 1)) (Ioi (N:ℝ)) := by
  have hN0 : (0:ℝ) ≤ (N:ℝ) := by positivity
  have hdom : IntegrableOn (fun u : ℝ => (2 / p) * (u + β) ^ (-(p / 2) - 1)) (Ioi (N:ℝ)) := by
    have ha : -(p / 2) - 1 < -1 := by linarith
    exact (integrableOn_shift_rpow_z4q7 hN0 hβ ha).const_mul (2 / p)
  refine hdom.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro u hu
    have huN : (N:ℝ) < u := mem_Ioi.mp hu
    have hup : 0 < u + β := by linarith
    have hcu : ContinuousAt (fun x : ℝ => x + β) u := continuousAt_id.add_const β
    have hc1 : ContinuousAt (fun x : ℝ => Real.log (x + β)) u := hcu.log hup.ne'
    have hc2 : ContinuousAt (fun x : ℝ => (x + β) ^ (-p - 1)) u :=
      hcu.rpow_const (p := -p - 1) (Or.inl hup.ne')
    exact (hc1.mul hc2).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have huN : (N:ℝ) < u := mem_Ioi.mp hu
    have hup : 0 < u + β := by linarith
    have hulog : 0 ≤ Real.log (u + β) := by
      apply Real.log_nonneg
      have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hpowpos : 0 ≤ (u + β) ^ (-p - 1) := Real.rpow_nonneg hup.le _
    have hfnn : 0 ≤ Real.log (u + β) * (u + β) ^ (-p - 1) := mul_nonneg hulog hpowpos
    rw [Real.norm_eq_abs, abs_of_nonneg hfnn]
    have hlog : Real.log (u + β) ≤ (u + β) ^ (p / 2) / (p / 2) :=
      Real.log_le_rpow_div hup.le (by positivity)
    calc Real.log (u + β) * (u + β) ^ (-p - 1)
        ≤ ((u + β) ^ (p / 2) / (p / 2)) * (u + β) ^ (-p - 1) :=
          mul_le_mul_of_nonneg_right hlog hpowpos
      _ = (2 / p) * (u + β) ^ (-(p / 2) - 1) := by
          have hpow : (u + β) ^ (p / 2) * (u + β) ^ (-p - 1) =
              (u + β) ^ (-(p / 2) - 1) := by
            rw [← Real.rpow_add hup (p / 2) (-p - 1)]
            congr 1
            ring
          calc ((u + β) ^ (p / 2) / (p / 2)) * (u + β) ^ (-p - 1)
              = (1 / (p / 2)) * ((u + β) ^ (p / 2) * (u + β) ^ (-p - 1)) := by ring
            _ = (2 / p) * (u + β) ^ (-(p / 2) - 1) := by rw [hpow]; ring

private lemma integral_Ioi_log_rpow_shift_m3v8 {β : ℝ} (hβ : 0 < β) {N : ℕ}
    (hN : 1 ≤ N) {p : ℝ} (hp : 0 < p) :
    ∫ u in Ioi (N:ℝ), Real.log (u + β) * (u + β) ^ (-p - 1) =
      (N + β) ^ (-p) * (Real.log ((N:ℝ) + β) / p + 1 / p ^ 2) := by
  have hN0 : (0:ℝ) ≤ (N:ℝ) := by positivity
  have hint := integrableOn_log_rpow_shift_m3v8 hβ hN hp
  let H : ℝ → ℝ := fun y => -(y ^ (-p) * (Real.log y / p + 1 / p ^ 2))
  have hderiv : ∀ y ∈ Set.Ioi (0:ℝ), HasDerivAt H (Real.log y * y ^ (-p - 1)) y := by
    intro y hy
    have hypos : 0 < y := hy
    have hpow := Real.hasDerivAt_rpow_const (x := y) (p := (-p)) (Or.inl hypos.ne')
    have hlog := (Real.hasDerivAt_log hypos.ne').div_const p
    have hsum := hlog.add_const (1 / p ^ 2)
    have hprod := hpow.mul hsum
    have hneg := hprod.neg
    convert hneg using 1
    have hsplit : y ^ (-p) = y ^ (-p - 1) * y := by
      rw [← Real.rpow_add_one hypos.ne' (-p - 1)]
      congr 1
      ring
    have hpow1 : y ^ (-p - 1) * y = y ^ (-p - 1) * y := rfl
    rw [show y ^ (-p) = y ^ (-p - 1) * y from hsplit]
    field_simp [hypos.ne', hp.ne']
    ring
  have hFin : ∀ M : ℕ,
      ∫ u in (N:ℝ)..(M:ℝ), Real.log (u + β) * (u + β) ^ (-p - 1) =
        ∫ y in ((N:ℝ) + β)..((M:ℝ) + β), Real.log y * y ^ (-p - 1) := by
    intro M
    have h := intervalIntegral.integral_comp_add_right
      (f := fun y : ℝ => Real.log y * y ^ (-p - 1))
      (a := (N:ℝ)) (b := (M:ℝ)) (d := β)
    simpa using h
  have hFTC : ∀ M : ℕ,
      ∫ y in ((N:ℝ) + β)..((M:ℝ) + β), Real.log y * y ^ (-p - 1) =
        H ((M:ℝ) + β) - H ((N:ℝ) + β) := by
    intro M
    have hcont : ContinuousOn (fun y : ℝ => Real.log y * y ^ (-p - 1))
        (Set.uIcc ((N:ℝ) + β) ((M:ℝ) + β)) := by
      intro y hy
      have hmin : (0:ℝ) < min ((N:ℝ) + β) ((M:ℝ) + β) := by
        apply lt_min
        · linarith
        · have : (0:ℝ) ≤ (M:ℝ) := by positivity
          linarith
      have hmem : y ∈ Set.Icc (min ((N:ℝ) + β) ((M:ℝ) + β))
          (max ((N:ℝ) + β) ((M:ℝ) + β)) := by
        simpa [Set.uIcc] using hy
      have hypos : 0 < y := lt_of_lt_of_le hmin hmem.1
      exact ((Real.continuousAt_log hypos.ne').mul
        (Real.continuousAt_rpow_const y (-p - 1) (Or.inl hypos.ne'))).continuousWithinAt
    have hder : ∀ y ∈ Set.uIcc ((N:ℝ) + β) ((M:ℝ) + β),
        HasDerivAt H (Real.log y * y ^ (-p - 1)) y := by
      intro y hy
      have hmin : (0:ℝ) < min ((N:ℝ) + β) ((M:ℝ) + β) := by
        apply lt_min
        · linarith
        · have : (0:ℝ) ≤ (M:ℝ) := by positivity
          linarith
      have hmem : y ∈ Set.Icc (min ((N:ℝ) + β) ((M:ℝ) + β))
          (max ((N:ℝ) + β) ((M:ℝ) + β)) := by simpa [Set.uIcc] using hy
      exact hderiv y (lt_of_lt_of_le hmin hmem.1)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable
  have hL : Tendsto (fun M : ℕ =>
      ∫ u in (N:ℝ)..(M:ℝ), Real.log (u + β) * (u + β) ^ (-p - 1)) atTop
      (𝓝 (∫ u in Ioi (N:ℝ), Real.log (u + β) * (u + β) ^ (-p - 1))) :=
    intervalIntegral_tendsto_integral_Ioi (N:ℝ) hint tendsto_natCast_atTop_atTop
  have hyT : Tendsto (fun M : ℕ => (M:ℝ) + β) atTop atTop :=
    tendsto_atTop_add_const_right atTop β tendsto_natCast_atTop_atTop
  have hpow0 : Tendsto (fun M : ℕ => ((M:ℝ) + β) ^ (-p)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hp).comp hyT
  have hlog0 : Tendsto (fun M : ℕ =>
      Real.log ((M:ℝ) + β) / ((M:ℝ) + β) ^ p) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero).comp hyT
  have hlogmul : Tendsto (fun M : ℕ =>
      Real.log ((M:ℝ) + β) * ((M:ℝ) + β) ^ (-p)) atTop (𝓝 0) := by
    refine hlog0.congr' ?_
    filter_upwards with M
    have hpos : (0:ℝ) < (M:ℝ) + β := by positivity
    rw [Real.rpow_neg hpos.le p, div_eq_mul_inv]
  have hH0 : Tendsto (fun M : ℕ => H ((M:ℝ) + β)) atTop (𝓝 0) := by
    have h1 := hlogmul.div_const p
    have h2 := hpow0.const_mul (1 / p ^ 2)
    have h3 := (h1.add h2).neg
    convert h3 using 1
    · ext M
      simp only [H]
      field_simp [hp.ne']
    · norm_num
  have hR : Tendsto (fun M : ℕ => H ((M:ℝ) + β) - H ((N:ℝ) + β)) atTop
      (𝓝 (0 - H ((N:ℝ) + β))) := hH0.sub_const _
  -- simpler: show limit equals 0 - H(N+β)
  have hR2 : Tendsto (fun M : ℕ =>
      ∫ u in (N:ℝ)..(M:ℝ), Real.log (u + β) * (u + β) ^ (-p - 1)) atTop
      (𝓝 (0 - H ((N:ℝ) + β))) := by
    refine hR.congr' ?_
    filter_upwards with M
    rw [hFin M, hFTC M]
  have heq := tendsto_nhds_unique hL hR2
  rw [heq]
  simp only [H]
  have hcpos : 0 < (N:ℝ) + β := by positivity
  field_simp [hcpos.ne', hp.ne']
  ring

private lemma norm_B2_integral_log_le_m3v8 {β : ℝ} (hβ : 0 < β) {N : ℕ} (hN : 1 ≤ N)
    {s : ℂ} (hs : -1 < s.re) :
    ‖∫ u in Ioi (N:ℝ),
        ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
          (-(((Real.log (u + β) : ℝ) : ℂ))) *
          ((((u : ℝ) + β : ℝ)) : ℂ) ^ (-s - 2)‖ ≤
      (1 / 6) * ((N + β) ^ (-s.re - 1) *
        (Real.log ((N:ℝ) + β) / (s.re + 1) + 1 / (s.re + 1) ^ 2)) := by
  have hN0 : (0:ℝ) ≤ (N:ℝ) := by positivity
  have hNβ : (0:ℝ) < (N:ℝ) + β := by linarith
  have hp : 0 < s.re + 1 := by linarith
  have hexp : -s.re - 2 < -1 := by linarith
  have hintlog := integrableOn_log_rpow_shift_m3v8 hβ hN hp
  have hdomInt : IntegrableOn (fun u : ℝ =>
      (1 / 6) * (Real.log (u + β) * (u + β) ^ (-(s.re + 1) - 1))) (Ioi (N:ℝ)) :=
    hintlog.const_mul (1 / 6)
  have hval : ∫ u in Ioi (N:ℝ),
      (1 / 6) * (Real.log (u + β) * (u + β) ^ (-(s.re + 1) - 1)) =
      (1 / 6) * ((N + β) ^ (-s.re - 1) *
        (Real.log ((N:ℝ) + β) / (s.re + 1) + 1 / (s.re + 1) ^ 2)) := by
    rw [integral_const_mul, integral_Ioi_log_rpow_shift_m3v8 hβ hN hp]
    have hexp' : -(s.re + 1) = -s.re - 1 := by ring
    rw [hexp']
  rw [← hval]
  set f : ℝ → ℂ := fun u => ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
      (-(((Real.log (u + β) : ℝ) : ℂ))) * ((((u : ℝ) + β : ℝ)) : ℂ) ^ (-s - 2) with hf
  have hnn : ∀ u ∈ Ioi (N:ℝ), ‖f u‖ =
      |(Int.fract u) ^ 2 - Int.fract u + 1 / 6| * Real.log (u + β) * (u + β) ^ (-s.re - 2) := by
    intro u hu
    have huN : (N:ℝ) < u := mem_Ioi.mp hu
    have hup : 0 < u + β := by linarith
    have hulog : 0 ≤ Real.log (u + β) := by
      apply Real.log_nonneg
      have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
      linarith
    rw [hf]
    simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg hulog]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hup]
    have hre : ((-s - 2 : ℂ)).re = -s.re - 2 := by simp
    rw [hre]
  have hmeasf : AEStronglyMeasurable (fun u : ℝ => ‖f u‖) (volume.restrict (Ioi (N:ℝ))) := by
    rw [hf]
    refine Measurable.aestronglyMeasurable ?_
    have hm1 : Measurable (fun u : ℝ =>
        ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ)) :=
      Complex.measurable_ofReal.comp
        (((measurable_fract_z4q7.pow_const 2).sub measurable_fract_z4q7).add_const _)
    have hm2 : Measurable (fun u : ℝ =>
        (-(((Real.log (u + β) : ℝ) : ℂ)))) :=
      (Complex.measurable_ofReal.comp
        (Real.measurable_log.comp (measurable_id.add_const β))).neg
    have hm3 : Measurable (fun u : ℝ =>
        ((((u : ℝ) + β : ℝ)) : ℂ) ^ (-s - 2)) :=
      (Complex.measurable_ofReal.comp (measurable_id.add_const β)).pow_const _
    exact ((hm1.mul hm2).mul hm3).norm
  have hle : ∀ᵐ u ∂(volume.restrict (Ioi (N:ℝ))),
      ‖f u‖ ≤ (1 / 6) * (Real.log (u + β) * (u + β) ^ (-(s.re + 1) - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have huN : (N:ℝ) < u := mem_Ioi.mp hu
    have hup : 0 < u + β := by linarith
    have hulog : 0 ≤ Real.log (u + β) := by
      apply Real.log_nonneg
      have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
      linarith
    rw [hnn u (mem_Ioi.mpr huN)]
    have hB := abs_B2_le_z4q7 u
    have hpowpos : 0 ≤ (u + β) ^ (-s.re - 2) := Real.rpow_nonneg hup.le _
    have h1 : |(Int.fract u) ^ 2 - Int.fract u + 1 / 6| * Real.log (u + β) * (u + β) ^ (-s.re - 2)
        ≤ (1 / 6) * (Real.log (u + β) * (u + β) ^ (-s.re - 2)) := by
      have hlogpow : 0 ≤ Real.log (u + β) * (u + β) ^ (-s.re - 2) := mul_nonneg hulog hpowpos
      calc _ = |(Int.fract u) ^ 2 - Int.fract u + 1 / 6| *
              (Real.log (u + β) * (u + β) ^ (-s.re - 2)) := by ring
        _ ≤ (1 / 6) * (Real.log (u + β) * (u + β) ^ (-s.re - 2)) :=
              mul_le_mul_of_nonneg_right hB hlogpow
        _ = _ := by ring
    have hexp' : -(s.re + 1) - 1 = -s.re - 2 := by ring
    have hpow_eq : (u + β) ^ (-(s.re + 1) - 1) = (u + β) ^ (-s.re - 2) := by rw [hexp']
    rw [hpow_eq]
    exact h1
  have hint : IntegrableOn (fun u : ℝ => ‖f u‖) (Ioi (N:ℝ)) := by
    refine hdomInt.mono' hmeasf ?_
    filter_upwards [hle] with u hu
    rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (f u))]
  calc ‖∫ u in Ioi (N:ℝ), f u‖ ≤ ∫ u in Ioi (N:ℝ), ‖f u‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ _ := integral_mono_ae hint hdomInt hle

private lemma hasDerivAt_Efun_m3v8 (q N : ℕ) (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : -1 < s.re) :
    let β : ℕ → ℝ := fun a => (a : ℝ) / q
    let J : ℕ → ℂ → ℂ := fun a z => ∫ u in Ioi (N:ℝ),
      ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
        ((((u : ℝ) + β a : ℝ)) : ℂ) ^ (-z - 2)
    let E : ℂ → ℂ := fun z => (q:ℂ)^(-z) *
      (Finset.Icc 1 q).sum (fun a => χ a * (-(z * (z + 1) / 2) * J a z))
    HasDerivAt E
      ((q:ℂ)^(-s) *
        ((Finset.Icc 1 q).sum (fun a => χ a *
            (-((2 * s + 1) / 2) * J a s +
              -(s * (s + 1) / 2) *
                (∫ u in Ioi (N:ℝ),
                  ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
                    (-(((Real.log (u + β a) : ℝ) : ℂ))) *
                    ((((u : ℝ) + β a : ℝ)) : ℂ) ^ (-s - 2))))
          - (Real.log q : ℂ) *
            (Finset.Icc 1 q).sum (fun a => χ a * (-(s * (s + 1) / 2) * J a s)))) s := by
  intro β J E
  have hsum : HasDerivAt
      (fun z : ℂ => (Finset.Icc 1 q).sum (fun a => χ a * (-(z * (z + 1) / 2) * J a z)))
      ((Finset.Icc 1 q).sum (fun a => χ a *
        (-((2 * s + 1) / 2) * J a s +
          -(s * (s + 1) / 2) *
            (∫ u in Ioi (N:ℝ),
              ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
                (-(((Real.log (u + β a) : ℝ) : ℂ))) *
                ((((u : ℝ) + β a : ℝ)) : ℂ) ^ (-s - 2))))) s := by
    refine HasDerivAt.fun_sum ?_
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have h' := hasDerivAt_Eterm_m3v8 q N a hq ha1 (s := s) hs
    convert h'.const_mul (χ a) using 1
  have hqpow := hasDerivAt_nat_cpow_neg_m3v8 q hq s
  have htot := hqpow.mul hsum
  convert htot using 1
  ring

private lemma sqrt_two_bounds_m3v8 :
    (141421356 / 100000000 : ℝ) ≤ Real.sqrt 2 ∧
      Real.sqrt 2 ≤ (141421357 / 100000000 : ℝ) := by
  constructor
  · nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  · nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

private lemma sqrt_three_bounds_m3v8 :
    (173205080 / 100000000 : ℝ) ≤ Real.sqrt 3 ∧
      Real.sqrt 3 ≤ (173205081 / 100000000 : ℝ) := by
  constructor
  · nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  · nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

private lemma sqrt_two_add_bounds_m3v8 :
    (184775906 / 100000000 : ℝ) ≤ Real.sqrt (2 + Real.sqrt 2) ∧
      Real.sqrt (2 + Real.sqrt 2) ≤ (184775907 / 100000000 : ℝ) := by
  have h2 := sqrt_two_bounds_m3v8
  constructor
  · have hpos : (0:ℝ) ≤ 2 + Real.sqrt 2 := by linarith [h2.1]
    nlinarith [Real.sqrt_nonneg (2 + Real.sqrt 2), Real.sq_sqrt hpos, h2.1]
  · have hpos : (0:ℝ) ≤ 2 + Real.sqrt 2 := by linarith [h2.1]
    nlinarith [Real.sqrt_nonneg (2 + Real.sqrt 2), Real.sq_sqrt hpos, h2.2]

private lemma sqrt_two_sub_bounds_m3v8 :
    (76536685 / 100000000 : ℝ) ≤ Real.sqrt (2 - Real.sqrt 2) ∧
      Real.sqrt (2 - Real.sqrt 2) ≤ (76536687 / 100000000 : ℝ) := by
  have h2 := sqrt_two_bounds_m3v8
  have h2lt : Real.sqrt 2 ≤ 142 / 100 := by linarith [h2.2]
  have hpos : (0:ℝ) ≤ 2 - Real.sqrt 2 := by linarith [h2lt]
  constructor
  · nlinarith [Real.sqrt_nonneg (2 - Real.sqrt 2), Real.sq_sqrt hpos, h2.2]
  · nlinarith [Real.sqrt_nonneg (2 - Real.sqrt 2), Real.sq_sqrt hpos, h2.1]

private lemma root12_error_m3v8 :
    ‖Complex.exp (2 * Real.pi * Complex.I / 12) -
      ((((173205080 : ℚ) / 200000000 : ℚ) : ℂ) +
        (((1 : ℚ) / 2 : ℚ) : ℂ) * Complex.I)‖ ≤ 1 / 10000000 := by
  have he : (2 * (Real.pi : ℂ) * Complex.I / 12) =
      ((Real.pi / 6 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hroot : Complex.exp (2 * Real.pi * Complex.I / 12) =
      ((Real.sqrt 3 / 2 : ℝ) : ℂ) + (1 / 2 : ℂ) * Complex.I := by
    rw [he, Complex.exp_ofReal_mul_I, Real.cos_pi_div_six, Real.sin_pi_div_six]
    push_cast; ring
  rw [hroot]
  have hsub : (((Real.sqrt 3 / 2 : ℝ) : ℂ) + (1 / 2 : ℂ) * Complex.I) -
      ((((173205080 : ℚ) / 200000000 : ℚ) : ℂ) +
        (((1 : ℚ) / 2 : ℚ) : ℂ) * Complex.I) =
      ((((Real.sqrt 3 / 2 - (173205080 / 200000000 : ℝ)) : ℝ)) : ℂ) := by
    apply Complex.ext <;> simp
  rw [hsub, Complex.norm_real, Real.norm_eq_abs]
  have hS := sqrt_three_bounds_m3v8
  rw [abs_le]
  constructor <;> nlinarith

private lemma root16_error_m3v8 :
    ‖Complex.exp (2 * Real.pi * Complex.I / 16) -
      ((((184775906 : ℚ) / 200000000 : ℚ) : ℂ) +
        (((76536685 : ℚ) / 200000000 : ℚ) : ℂ) * Complex.I)‖ ≤ 1 / 10000000 := by
  have he : (2 * (Real.pi : ℂ) * Complex.I / 16) =
      ((Real.pi / 8 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hroot : Complex.exp (2 * Real.pi * Complex.I / 16) =
      ((Real.sqrt (2 + Real.sqrt 2) / 2 : ℝ) : ℂ) +
        ((Real.sqrt (2 - Real.sqrt 2) / 2 : ℝ) : ℂ) * Complex.I := by
    rw [he, Complex.exp_ofReal_mul_I, Real.cos_pi_div_eight, Real.sin_pi_div_eight]
  rw [hroot]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have hre : (((Real.sqrt (2 + Real.sqrt 2) / 2 : ℝ) : ℂ) +
        ((Real.sqrt (2 - Real.sqrt 2) / 2 : ℝ) : ℂ) * Complex.I -
      ((((184775906 : ℚ) / 200000000 : ℚ) : ℂ) +
        (((76536685 : ℚ) / 200000000 : ℚ) : ℂ) * Complex.I)).re =
      Real.sqrt (2 + Real.sqrt 2) / 2 - (184775906 / 200000000 : ℝ) := by
    simp
  have him : (((Real.sqrt (2 + Real.sqrt 2) / 2 : ℝ) : ℂ) +
        ((Real.sqrt (2 - Real.sqrt 2) / 2 : ℝ) : ℂ) * Complex.I -
      ((((184775906 : ℚ) / 200000000 : ℚ) : ℂ) +
        (((76536685 : ℚ) / 200000000 : ℚ) : ℂ) * Complex.I)).im =
      Real.sqrt (2 - Real.sqrt 2) / 2 - (76536685 / 200000000 : ℝ) := by
    simp
  rw [hre, him]
  have hP := sqrt_two_add_bounds_m3v8
  have hM := sqrt_two_sub_bounds_m3v8
  have hre_le : |Real.sqrt (2 + Real.sqrt 2) / 2 - (184775906 / 200000000 : ℝ)| ≤
      1 / 20000000 := by
    rw [abs_le]; constructor <;> linarith [hP.1, hP.2]
  have him_le : |Real.sqrt (2 - Real.sqrt 2) / 2 - (76536685 / 200000000 : ℝ)| ≤
      1 / 20000000 := by
    rw [abs_le]; constructor <;> linarith [hM.1, hM.2]
  linarith

private lemma norm_pow_sub_pow_le_bound_m3v8 (z w : ℂ) (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hz : ‖z‖ ≤ 1 + δ) (hw : ‖w‖ ≤ 1 + δ) :
    ‖z ^ n - w ^ n‖ ≤ n * (1 + δ) ^ n * ‖z - w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hid : z ^ (n + 1) - w ^ (n + 1) = (z ^ n - w ^ n) * z + w ^ n * (z - w) := by ring
    rw [hid]
    refine (norm_add_le _ _).trans ?_
    have hwn : ‖w ^ n‖ ≤ (1 + δ) ^ n := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg w) hw n
    have hzn : ‖z ^ n - w ^ n‖ ≤ n * (1 + δ) ^ n * ‖z - w‖ := ih
    have h1δ : 0 ≤ 1 + δ := by linarith
    have hpow_nonneg : 0 ≤ (1 + δ) ^ n := pow_nonneg h1δ n
    have hmul1 : ‖(z ^ n - w ^ n) * z‖ ≤ (n * (1 + δ) ^ n * ‖z - w‖) * (1 + δ) := by
      rw [norm_mul]
      exact mul_le_mul hzn hz (norm_nonneg z) (by positivity)
    have hmul2 : ‖w ^ n * (z - w)‖ ≤ (1 + δ) ^ n * ‖z - w‖ := by
      rw [norm_mul]
      exact mul_le_mul hwn le_rfl (norm_nonneg (z - w)) (by positivity)
    calc ‖(z ^ n - w ^ n) * z‖ + ‖w ^ n * (z - w)‖
        ≤ (n * (1 + δ) ^ n * ‖z - w‖) * (1 + δ) +
            ((1 + δ) ^ n) * ‖z - w‖ := add_le_add hmul1 hmul2
      _ ≤ (n + 1 : ℕ) * (1 + δ) ^ (n + 1) * ‖z - w‖ := by
          rw [pow_succ]
          push_cast
          have hA : 0 ≤ (1 + δ) ^ n * ‖z - w‖ := by positivity
          nlinarith [mul_nonneg hδ hA]

private lemma pow_mod_order_m3v8 {z : ℂ} {n : ℕ} (hz : z ^ n = 1) (m : ℕ) :
    z ^ m = z ^ (m % n) := by
  have hdm : m = m % n + n * (m / n) := (Nat.mod_add_div m n).symm
  conv_lhs => rw [hdm]
  rw [pow_add, pow_mul, hz, one_pow, mul_one]

private lemma thirteen_units_powers_m3v8 (a : ZMod 13) (ha : a ≠ 0) :
    ∃ j : Fin 12, a = (2 : ZMod 13) ^ (j : ℕ) := by
  have h : ∀ a : ZMod 13, a ≠ 0 → ∃ j : Fin 12, a = (2 : ZMod 13) ^ (j : ℕ) := by decide
  exact h a ha

private lemma seventeen_units_powers_m3v8 (a : ZMod 17) (ha : a ≠ 0) :
    ∃ j : Fin 16, a = (3 : ZMod 17) ^ (j : ℕ) := by
  have h : ∀ a : ZMod 17, a ≠ 0 → ∃ j : Fin 16, a = (3 : ZMod 17) ^ (j : ℕ) := by decide
  exact h a ha

private lemma thirteen_primitive_ne_one_m3v8 (χ : DirichletCharacter ℂ 13)
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  have hc : χ.conductor = 1 := by rw [h, DirichletCharacter.conductor_one]
  have hp : χ.conductor = 13 := hχ
  omega

private lemma seventeen_primitive_ne_one_m3v8 (χ : DirichletCharacter ℂ 17)
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  have hc : χ.conductor = 1 := by rw [h, DirichletCharacter.conductor_one]
  have hp : χ.conductor = 17 := hχ
  omega

private lemma thirteen_primitive_gen_ne_one_m3v8 (χ : DirichletCharacter ℂ 13)
    (hχ : χ.IsPrimitive) : χ 2 ≠ 1 := by
  have : Nontrivial (ZMod 13) := ⟨⟨0, 1, by decide⟩⟩
  intro h
  apply thirteen_primitive_ne_one_m3v8 χ hχ
  ext a
  obtain ⟨j, hj⟩ := thirteen_units_powers_m3v8 (a : ZMod 13) (Units.ne_zero a)
  rw [hj, map_pow, map_pow, h, MulChar.one_apply (show IsUnit (2 : ZMod 13) from
      ⟨⟨2, 7, by decide, by decide⟩, rfl⟩)]

private lemma seventeen_primitive_gen_ne_one_m3v8 (χ : DirichletCharacter ℂ 17)
    (hχ : χ.IsPrimitive) : χ 3 ≠ 1 := by
  have : Nontrivial (ZMod 17) := ⟨⟨0, 1, by decide⟩⟩
  intro h
  apply seventeen_primitive_ne_one_m3v8 χ hχ
  ext a
  obtain ⟨j, hj⟩ := seventeen_units_powers_m3v8 (a : ZMod 17) (Units.ne_zero a)
  rw [hj, map_pow, map_pow, h, MulChar.one_apply (show IsUnit (3 : ZMod 17) from
      ⟨⟨3, 6, by decide, by decide⟩, rfl⟩)]

private lemma thirteen_primitive_gen_exp_m3v8 (χ : DirichletCharacter ℂ 13)
    (hχ : χ.IsPrimitive) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 11 ∧
      χ (2 : ZMod 13) = (Complex.exp (2 * Real.pi * Complex.I / 12)) ^ k := by
  have hroot : (χ (2 : ZMod 13)) ^ 12 = 1 := by
    rw [← map_pow, show (2 : ZMod 13) ^ 12 = 1 by decide, map_one]
  obtain ⟨j, hj, he⟩ := (Complex.isPrimitiveRoot_exp 12 (by decide)).eq_pow_of_pow_eq_one hroot
  have hj0 : j ≠ 0 := by
    intro hz
    rw [hz, pow_zero] at he
    exact thirteen_primitive_gen_ne_one_m3v8 χ hχ he.symm
  exact ⟨j, Nat.pos_of_ne_zero hj0, by omega, he.symm⟩

private lemma seventeen_primitive_gen_exp_m3v8 (χ : DirichletCharacter ℂ 17)
    (hχ : χ.IsPrimitive) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧
      χ (3 : ZMod 17) = (Complex.exp (2 * Real.pi * Complex.I / 16)) ^ k := by
  have hroot : (χ (3 : ZMod 17)) ^ 16 = 1 := by
    rw [← map_pow, show (3 : ZMod 17) ^ 16 = 1 by decide, map_one]
  obtain ⟨j, hj, he⟩ := (Complex.isPrimitiveRoot_exp 16 (by decide)).eq_pow_of_pow_eq_one hroot
  have hj0 : j ≠ 0 := by
    intro hz
    rw [hz, pow_zero] at he
    exact seventeen_primitive_gen_ne_one_m3v8 χ hχ he.symm
  exact ⟨j, Nat.pos_of_ne_zero hj0, by omega, he.symm⟩

private lemma thirteen_chi_value_m3v8 (χ : DirichletCharacter ℂ 13)
    (z : ℂ) (k : ℕ) (hk : χ (2 : ZMod 13) = z ^ k) (hzord : z ^ 12 = 1)
    (a : ℕ) (ha1 : 1 ≤ a) (ha12 : a ≤ 12) :
    let e : ℕ → ℕ := fun a => match a with
      | 1 => 0 | 2 => 1 | 3 => 4 | 4 => 2 | 5 => 9 | 6 => 5
      | 7 => 11 | 8 => 3 | 9 => 8 | 10 => 10 | 11 => 7 | _ => 6
    χ ((a : ℕ) : ZMod 13) = z ^ ((k * e a) % 12) := by
  intro e
  have hp : (2 : ZMod 13) ^ (e a) = ((a : ℕ) : ZMod 13) := by
    dsimp only [e]
    interval_cases a <;> decide
  rw [← hp, map_pow, hk, ← pow_mul, pow_mod_order_m3v8 hzord]

private lemma seventeen_chi_value_m3v8 (χ : DirichletCharacter ℂ 17)
    (z : ℂ) (k : ℕ) (hk : χ (3 : ZMod 17) = z ^ k) (hzord : z ^ 16 = 1)
    (a : ℕ) (ha1 : 1 ≤ a) (ha16 : a ≤ 16) :
    let e : ℕ → ℕ := fun a => match a with
      | 1 => 0 | 2 => 14 | 3 => 1 | 4 => 12 | 5 => 5 | 6 => 15
      | 7 => 11 | 8 => 10 | 9 => 2 | 10 => 3 | 11 => 7 | 12 => 13
      | 13 => 4 | 14 => 9 | 15 => 6 | _ => 8
    χ ((a : ℕ) : ZMod 17) = z ^ ((k * e a) % 16) := by
  intro e
  have hp : (3 : ZMod 17) ^ (e a) = ((a : ℕ) : ZMod 17) := by
    dsimp only [e]
    interval_cases a <;> decide
  rw [← hp, map_pow, hk, ← pow_mul, pow_mod_order_m3v8 hzord]


private lemma Rcoef_spec_N_m3v8 (q N : ℕ) (hq : 0 < q) (σ t : ℚ) (hx : ((σ : ℂ) + (t : ℂ) * Complex.I) - 1 ≠ 0) (a j : ℕ) :
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
    let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2)
    let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gscale := fun (r:ℚ) (z:ℚ × ℚ) => (r*z.1, r*z.2)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let ginv := fun z : ℚ × ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2))
    let gdiv := fun z w : ℚ × ℚ => gmul z (ginv w)
    let s : ℚ × ℚ := (σ,t)
    let Rcoef := fun a j => let M := q*N + a; let inv := gdiv (1,0) (gsub s (1,0));
      if j = 0 then gadd (gadd (gscale ((M : ℚ)/(q : ℚ)) inv) ((1/2,0) : ℚ×ℚ)) (gscale (((q : ℚ)/(12 * (M : ℚ)))) s)
      else if j = 1 then gadd (gscale (-((M : ℚ)/(q : ℚ))) (gmul inv inv)) ((((q : ℚ)/(12 * (M : ℚ))), 0) : ℚ×ℚ)
      else gscale ((if j % 2 = 0 then ((M : ℚ)/(q : ℚ)) else -((M : ℚ)/(q : ℚ)))) (gpow inv (j + 1))
    let s0 : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    let x : ℂ := s0 - 1
    let A : ℂ := ((q*N+a:ℕ):ℂ)/(q:ℂ)
    let B : ℂ := (q:ℂ)/(12*((q*N+a:ℕ):ℂ))
    TC (Rcoef a j) =
      if j = 0 then A*x⁻¹ + 1/2 + B*s0
      else if j = 1 then -(A)*(x^2)⁻¹ + B
      else ((-1:ℂ)^j) * A * ((x^(j+1))⁻¹) := by
  intro TC gadd gsub gmul gscale gpow ginv gdiv s Rcoef s0 x A B; have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hxC : x ≠ 0 := by simpa [x, s0] using hx
  have Hadd : ∀ z w : ℚ × ℚ, TC (gadd z w) = TC z + TC w := by intro z w; dsimp only [TC, gadd]; exact pair_add_toC_z4q7 z w
  have Hsub : ∀ z w : ℚ × ℚ, TC (gsub z w) = TC z - TC w := by intro z w; dsimp only [TC, gsub]; exact pair_sub_toC_z4q7 z w
  have Hmul : ∀ z w : ℚ × ℚ, TC (gmul z w) = TC z * TC w := by intro z w; dsimp only [TC, gmul]; exact pair_mul_toC_z4q7 z w
  have Hscale : ∀ (r : ℚ) (z : ℚ × ℚ), TC (gscale r z) = (r : ℂ) * TC z := by intro r z; dsimp only [TC, gscale]; exact pair_scale_toC_z4q7 r z
  have Hinv : ∀ z : ℚ × ℚ, TC z ≠ 0 → TC (ginv z) = (TC z)⁻¹ := by intro z hz; dsimp only [TC, ginv]; exact pair_inv_toC_z4q7 z hz
  have Hdiv : ∀ z w : ℚ × ℚ, TC w ≠ 0 → TC (gdiv z w) = TC z / TC w := by intro z w hw; dsimp only [gdiv]; rw [Hmul, Hinv w hw, div_eq_mul_inv]
  have Hpow : ∀ (z : ℚ × ℚ) (n : ℕ), TC (gpow z n) = (TC z)^n := by
    intro z n; induction n with
    | zero => dsimp only [gpow, TC]; norm_num
    | succ n ih =>
      have hstep : gpow z (n+1) = gmul z (gpow z n) := rfl; rw [hstep, Hmul, ih, pow_succ]; ring
  have hsubTC : TC (gsub s (1,0)) = x := by dsimp only [TC, gsub, s, s0, x]; push_cast; ring
  have hsubne : TC (gsub s (1,0)) ≠ 0 := by rw [hsubTC]; exact hxC
  have hdivTC : TC (gdiv (1,0) (gsub s (1,0))) = x⁻¹ := by
    rw [Hdiv (1,0) (gsub s (1,0)) hsubne, hsubTC]; have h1 : TC ((1:ℚ),(0:ℚ)) = 1 := by dsimp only [TC]; norm_num
    rw [h1, one_div]
  have hsTC : TC s = s0 := by dsimp only [TC, s, s0]
  have hhalf : TC ((1/2:ℚ),(0:ℚ)) = (1/2:ℂ) := by dsimp only [TC]; norm_num
  dsimp only [Rcoef]; by_cases hj0 : j = 0
  · subst hj0
    simp only [if_true]; rw [Hadd, Hadd, Hscale, Hscale, hhalf, hsTC, hdivTC]; have hA : ((((q*N+a:ℕ):ℚ)/(q:ℚ) : ℚ) : ℂ) = A := by dsimp only [A]; push_cast; ring
    have hB : ((((q:ℚ)/(12*((q*N+a:ℕ):ℚ)) : ℚ)) : ℂ) = B := by dsimp only [B]; push_cast; ring
    rw [hA, hB]
  · by_cases hj1 : j = 1
    · subst hj1
      simp only [Nat.one_ne_zero, if_false, if_true]; rw [Hadd, Hscale, Hmul, hdivTC]; have hA' : (↑(-((((q*N+a:ℕ):ℚ)/(q:ℚ)))) : ℂ) = -A := by dsimp only [A]; push_cast; ring
      have hB'' : TC ((((q:ℚ)/(12*((q*N+a:ℕ):ℚ))), (0:ℚ)) : ℚ × ℚ) = B := by dsimp only [TC, B]; push_cast; norm_num
      rw [hA', hB'']; field_simp [hxC]
    · simp only [if_neg hj0, if_neg hj1]
      rw [Hscale]; push_cast; have hp := Hpow (gdiv (1,0) (gsub s (1,0))) (j+1); rw [hp, hdivTC]; rw [show x⁻¹ ^ (j+1) = (x^(j+1))⁻¹ by rw [inv_pow]]; have hAeq : (((((q:ℚ) * (N:ℚ) + (a:ℚ)) / (q:ℚ)) : ℚ) : ℂ) = A := by dsimp only [A]; push_cast; ring
      by_cases hev : j % 2 = 0
      · rw [if_pos hev]
        have hj2 : Even j := Nat.even_iff.mpr hev; obtain ⟨m, rfl⟩ := hj2; rw [hAeq]; have hpow : (-1:ℂ)^(m+m) = 1 := by rw [show m + m = 2*m by ring, pow_mul]; norm_num
        rw [hpow]; ring
      · rw [if_neg hev]
        have hj2 : Odd j := Nat.odd_iff.mpr (by omega); obtain ⟨m, hm⟩ := hj2; rw [hm]; have hneg : ((-((((q:ℚ) * (N:ℚ) + (a:ℚ)) / (q:ℚ))) : ℚ) : ℂ) = -A := by dsimp only [A]; push_cast; ring
        rw [hneg]; have hpow : (-1:ℂ)^(2*m+1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        rw [hpow]; ring

private lemma Tcoef_spec_N_m3v8 (q N : ℕ) (hq : 0 < q) (B : ℕ → ℚ × ℚ) (σ t : ℚ) (lQ : ℕ → ℚ) (k a : ℕ) :
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
    let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2)
    let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gscale := fun (r:ℚ) (z:ℚ × ℚ) => (r*z.1, r*z.2)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let ginv := fun z : ℚ × ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2))
    let gdiv := fun z w : ℚ × ℚ => gmul z (ginv w)
    let s : ℚ × ℚ := (σ,t)
    let Rcoef := fun a j => let M := q*N + a; let inv := gdiv (1,0) (gsub s (1,0));
      if j = 0 then gadd (gadd (gscale ((M : ℚ)/(q : ℚ)) inv) ((1/2,0) : ℚ×ℚ)) (gscale (((q : ℚ)/(12 * (M : ℚ)))) s)
      else if j = 1 then gadd (gscale (-((M : ℚ)/(q : ℚ))) (gmul inv inv)) ((((q : ℚ)/(12 * (M : ℚ))), 0) : ℚ×ℚ)
      else gscale ((if j % 2 = 0 then ((M : ℚ)/(q : ℚ)) else -((M : ℚ)/(q : ℚ)))) (gpow inv (j + 1))
    let sumN : (ℕ → ℚ × ℚ) → ℚ × ℚ := fun f => (Finset.range N).sum f
    let Tcoef : ℕ → ℕ → ℚ × ℚ := fun k a =>
      gadd (if k ≤ 8 then sumN (fun n => gscale (((-1 : ℚ)^k) * (lQ (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a))) else (0,0))
        (gmul (B (q*N+a)) ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum
          fun j => gscale ((((-1 : ℚ)^(k-j)) * (lQ (q*N+a))^(k-j)) / ((Nat.factorial (k-j) : ℚ))) (Rcoef a j)))
    TC (Tcoef k a)
      = (if k ≤ 8 then ((Finset.range N).sum (fun n =>
          ((((-1:ℂ)^k) * (((lQ (q*n+a) : ℚ) : ℂ))^k) / ((k.factorial : ℕ) : ℂ))
            * TC (B (q*n+a)))) else 0)
        + TC (B (q*N+a)) *
          (Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum (fun j =>
            (((((-1:ℂ)^(k-j)) * (((lQ (q*N+a) : ℚ) : ℂ))^(k-j)) / (((k-j).factorial : ℕ) : ℂ))
              * TC (Rcoef a j))) := by
  intro TC gadd gsub gmul gscale gpow ginv gdiv s Rcoef sumN Tcoef; have Hadd : ∀ z w : ℚ × ℚ, TC (gadd z w) = TC z + TC w := by intro z w; dsimp only [TC, gadd]; exact pair_add_toC_z4q7 z w
  have Hmul : ∀ z w : ℚ × ℚ, TC (gmul z w) = TC z * TC w := by intro z w; dsimp only [TC, gmul]; exact pair_mul_toC_z4q7 z w
  have Hscale : ∀ (r : ℚ) (z : ℚ × ℚ), TC (gscale r z) = (r : ℂ) * TC z := by intro r z; dsimp only [TC, gscale]; exact pair_scale_toC_z4q7 r z
  have HsumN : ∀ f : ℕ → ℚ × ℚ, TC (sumN f) = (Finset.range N).sum (fun n => TC (f n)) := by intro f; simpa [TC, sumN] using pair_sum_toC_z4q7 (Finset.range N) f
  have HsumIcc : ∀ (sf : Finset ℕ) (f : ℕ → ℚ × ℚ), TC (sf.sum f) = sf.sum (fun j => TC (f j)) := by intro sf f; dsimp only [TC]; exact pair_sum_toC_z4q7 sf f
  dsimp only [Tcoef]; by_cases hk : k ≤ 8
  · simp only [if_pos hk]
    rw [Hadd, Hmul]; have hS : TC (sumN (fun n => gscale (((-1 : ℚ)^k) * (lQ (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a)))) =
        (Finset.range N).sum (fun n => ((((-1:ℂ)^k) * (((lQ (q*n+a) : ℚ) : ℂ))^k) / ((k.factorial : ℕ) : ℂ)) * TC (B (q*n+a))) := by
      rw [show TC (sumN (fun n => gscale (((-1 : ℚ)^k) * (lQ (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a)))) =
          (Finset.range N).sum (fun n => TC (gscale (((-1 : ℚ)^k) * (lQ (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a)))) from HsumN (fun n => gscale (((-1 : ℚ)^k) * (lQ (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a)))]
      refine Finset.sum_congr rfl ?_; intro n hn; rw [Hscale]; congr 1
      push_cast; ring
    rw [hS]; congr 1; rw [HsumIcc]; exact congrArg (fun z => TC (B (q*N+a)) * z) (Finset.sum_congr rfl (fun j hj => by
      rw [Hscale]; congr 1; push_cast; ring))
  · simp only [if_neg hk]
    rw [Hadd, Hmul]; have h0 : TC ((0:ℚ),(0:ℚ)) = 0 := by dsimp only [TC]; norm_num
    simp only [h0, zero_add]; rw [HsumIcc]; exact congrArg (fun z => TC (B (q*N+a)) * z) (Finset.sum_congr rfl (fun j hj => by
      rw [Hscale]; congr 1; push_cast; ring))

private lemma Rc_spec_m3v8 (q N a r : ℕ) (hq : 0 < q) (t : ℚ)
    (hx : (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1 ≠ 0) (hr : r ≤ 3) :
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
    let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2)
    let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gscale := fun (c : ℚ) (z : ℚ × ℚ) => (c*z.1, c*z.2)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let ginv := fun z : ℚ × ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2))
    let s : ℚ × ℚ := (1 / 2, t)
    let M := q*N + a
    let inv := ginv (gsub s (1, 0))
    let A : ℚ := (M : ℚ)/(q : ℚ)
    let Bc : ℚ := (q : ℚ)/(12 * (M : ℚ))
    let Rc : ℕ → ℚ × ℚ := fun r =>
      if r = 0 then gadd (gadd (gscale A inv) ((1/2, 0) : ℚ×ℚ)) (gscale Bc s)
      else if r = 1 then gadd (gscale (-A) (gmul inv inv)) ((Bc, 0) : ℚ×ℚ)
      else if r = 2 then gscale (2*A) (gpow inv 3)
      else gscale (-6*A) (gpow inv 4)
    let s0 : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
    let A_C : ℂ := ((M : ℕ) : ℂ) / (q : ℂ)
    let B_C : ℂ := (q : ℂ) / (12 * ((M : ℕ) : ℂ))
    TC (Rc r) =
      if r = 0 then A_C * (s0 - 1)⁻¹ + 1 / 2 + B_C * s0
      else if r = 1 then -(A_C) * ((s0 - 1)^2)⁻¹ + B_C
      else if r = 2 then 2 * A_C * ((s0 - 1)^3)⁻¹
      else -6 * A_C * ((s0 - 1)^4)⁻¹ := by
  intro TC gadd gsub gmul gscale gpow ginv s M inv A Bc Rc s0 A_C B_C
  have Hadd : ∀ z w : ℚ × ℚ, TC (gadd z w) = TC z + TC w := by
    intro z w; dsimp only [TC, gadd]; exact pair_add_toC_z4q7 z w
  have Hsub : ∀ z w : ℚ × ℚ, TC (gsub z w) = TC z - TC w := by
    intro z w; dsimp only [TC, gsub]; exact pair_sub_toC_z4q7 z w
  have Hmul : ∀ z w : ℚ × ℚ, TC (gmul z w) = TC z * TC w := by
    intro z w; dsimp only [TC, gmul]; exact pair_mul_toC_z4q7 z w
  have Hscale : ∀ (c : ℚ) (z : ℚ × ℚ), TC (gscale c z) = (c : ℂ) * TC z := by
    intro c z; dsimp only [TC, gscale]; exact pair_scale_toC_z4q7 c z
  have Hpow : ∀ (z : ℚ × ℚ) (n : ℕ), TC (gpow z n) = (TC z)^n := by
    intro z n; induction n with
    | zero => dsimp only [gpow, TC]; norm_num
    | succ n ih =>
      have hstep : gpow z (n+1) = gmul z (gpow z n) := rfl
      rw [hstep, Hmul, ih, pow_succ]; ring
  have Hinv : ∀ z : ℚ × ℚ, TC z ≠ 0 → TC (ginv z) = (TC z)⁻¹ := by
    intro z hz; dsimp only [TC, ginv]; exact pair_inv_toC_z4q7 z hz
  have hsTC : TC s = s0 := by dsimp only [TC, s, s0]; norm_num
  have hsubTC : TC (gsub s (1, 0)) = s0 - 1 := by
    rw [Hsub, hsTC]; dsimp only [TC]; norm_num
  have hsubne : TC (gsub s (1,0)) ≠ 0 := by rw [hsubTC]; exact hx
  have hinvTC : TC inv = (s0 - 1)⁻¹ := by
    dsimp only [inv]; rw [Hinv _ hsubne, hsubTC]
  have hATC : TC ((A, (0:ℚ)) : ℚ×ℚ) = A_C := by dsimp only [TC, A, A_C]; push_cast; ring
  have hBcTC : TC ((Bc, (0:ℚ)) : ℚ×ℚ) = B_C := by dsimp only [TC, Bc, B_C]; push_cast; ring
  have hhalf : TC (((1/2:ℚ), (0:ℚ)) : ℚ×ℚ) = (1/2 : ℂ) := by dsimp only [TC]; norm_num
  have hscaleA : ∀ z, TC (gscale A z) = A_C * TC z := by
    intro z; rw [Hscale]; have : (A:ℂ)=A_C := by dsimp only [A,A_C]; push_cast; ring
    rw [this]
  have hscaleBc : ∀ z, TC (gscale Bc z) = B_C * TC z := by
    intro z; rw [Hscale]; have : (Bc:ℂ)=B_C := by dsimp only [Bc,B_C]; push_cast; ring
    rw [this]
  have hscaleneg : ∀ (c:ℚ) z, TC (gscale (-c) z) = -((c:ℂ) * TC z) := by
    intro c z; rw [Hscale]; push_cast; ring
  have hpowinv : ∀ r : ℕ, TC (gpow inv r) = ((s0 - 1)^r)⁻¹ := by
    intro r; rw [Hpow, hinvTC, inv_pow]
  interval_cases r
  · simp only [if_true, Rc]
    rw [Hadd, Hadd, hscaleA, hinvTC, hhalf, Hscale, hsTC]
    have hBcast : (Bc : ℂ) * s0 = B_C * s0 := by
      have hbc : (Bc : ℂ) = B_C := by dsimp only [Bc, B_C]; push_cast; ring
      rw [hbc]
    rw [hBcast]
  · simp only [Nat.one_ne_zero, if_false, if_true, Rc]
    rw [Hadd, hscaleneg, Hmul, hinvTC]
    have hAcast : (A : ℂ) = A_C := by dsimp only [A, A_C]; push_cast; ring
    rw [hAcast, hBcTC]
    have hx' : s0 - 1 ≠ 0 := by simpa [s0] using hx
    field_simp [hx']
  · simp only [show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 0 by decide,
      if_false, if_true, Rc]
    rw [Hscale, hpowinv]
    have h2A : ((2 * A : ℚ) : ℂ) = 2 * A_C := by dsimp only [A, A_C]; push_cast; ring
    rw [h2A]
  · simp only [show (3 : ℕ) ≠ 2 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 0 by decide, if_false, Rc]
    rw [Hscale, hpowinv]
    have h6A : ((-6 * A : ℚ) : ℂ) = -6 * A_C := by
      dsimp only [A, A_C]; push_cast; ring
    rw [h6A]

private lemma Tpair_spec_m3v8 (q N a j : ℕ) (hq : 0 < q) (t : ℚ) (B : ℕ → ℚ × ℚ)
    (LC : ℕ → ℚ) (hj : j ≤ 3) :
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
    let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2)
    let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gscale := fun (c : ℚ) (z : ℚ × ℚ) => (c*z.1, c*z.2)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let ginv := fun z : ℚ × ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2))
    let s : ℚ × ℚ := (1 / 2, t)
    let M := q*N + a
    let inv := ginv (gsub s (1, 0))
    let A : ℚ := (M : ℚ)/(q : ℚ)
    let Bc : ℚ := (q : ℚ)/(12 * (M : ℚ))
    let Rc : ℕ → ℚ × ℚ := fun r =>
      match r with
      | 0 => gadd (gadd (gscale A inv) ((1/2, 0) : ℚ×ℚ)) (gscale Bc s)
      | 1 => gadd (gscale (-A) (gmul inv inv)) ((Bc, 0) : ℚ×ℚ)
      | 2 => gscale (2*A) (gpow inv 3)
      | _ => gscale (-6*A) (gpow inv 4)
    let Tpair : ℚ × ℚ :=
      gadd ((Finset.range N).sum (fun n => gscale ((-(LC (q*n+a)))^j) (B (q*n+a))))
        (gmul (B M) ((Finset.range (j+1)).sum
          (fun r => gscale ((Nat.choose j r : ℚ) * ((-(LC M))^(j-r))) (Rc r))))
    TC Tpair =
      (Finset.range N).sum (fun n =>
          (((-(LC (q*n+a)) : ℚ) : ℂ)^j) * TC (B (q*n+a))) +
        TC (B M) * (Finset.range (j+1)).sum (fun r =>
          (((Nat.choose j r : ℚ) : ℂ) * (((-(LC M) : ℚ) : ℂ)^(j-r))) * TC (Rc r)) := by
  intro TC gadd gsub gmul gscale gpow ginv s M inv A Bc Rc Tpair
  have Hadd : ∀ z w : ℚ × ℚ, TC (gadd z w) = TC z + TC w := by
    intro z w; dsimp only [TC, gadd]; exact pair_add_toC_z4q7 z w
  have Hmul : ∀ z w : ℚ × ℚ, TC (gmul z w) = TC z * TC w := by
    intro z w; dsimp only [TC, gmul]; exact pair_mul_toC_z4q7 z w
  have Hscale : ∀ (c : ℚ) (z : ℚ × ℚ), TC (gscale c z) = (c : ℂ) * TC z := by
    intro c z; dsimp only [TC, gscale]; exact pair_scale_toC_z4q7 c z
  have Hsum : ∀ (sf : Finset ℕ) (f : ℕ → ℚ × ℚ), TC (sf.sum f) =
      sf.sum (fun n => TC (f n)) := by
    intro sf f; dsimp only [TC]; exact pair_sum_toC_z4q7 sf f
  dsimp only [Tpair]
  rw [Hadd, Hmul, Hsum, Hsum]
  congr 1
  · refine Finset.sum_congr rfl ?_
    intro n hn; rw [Hscale]
    congr 1
    push_cast; ring
  · congr 1
    refine Finset.sum_congr rfl ?_
    intro r hr; rw [Hscale]
    congr 1
    push_cast; ring

private lemma log_le_six_nat_m3v8 {m : ℕ} (hm1 : 1 ≤ m) (hm64 : m ≤ 64) :
    |Real.log m| ≤ 6 := by
  have hmpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hnonneg : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm1)
  rw [abs_of_nonneg hnonneg]
  have hm64R : (m:ℝ) ≤ 64 := by exact_mod_cast hm64
  have hlog64 : Real.log 64 = 6 * Real.log 2 := by
    have h64 : (64:ℝ) = (2:ℝ)^6 := by norm_num
    rw [h64, Real.log_pow]
    norm_num
  have hlog2 : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hlogle : Real.log (m:ℝ) ≤ Real.log 64 := Real.log_le_log hmpos hm64R
  rw [hlog64] at hlogle
  linarith

private lemma Pj_err_m3v8 (m : ℕ) (hm1 : 1 ≤ m) (t : ℚ) (Bm : ℚ × ℚ) (lm : ℚ)
    (hB : ‖((m:ℂ))^(-(((1/2:ℝ):ℂ) + (t:ℂ) * Complex.I)) -
      ((Bm.1 : ℂ) + (Bm.2 : ℂ) * Complex.I)‖ ≤ 1 / 50000)
    (hlog : |Real.log m - (lm:ℝ)| ≤ 1 / 100000)
    (hlogabs : |Real.log m| ≤ 7) (hlmabs : |(lm:ℝ)| ≤ 7) :
    (‖((m:ℂ))^(-(((1/2:ℝ):ℂ) + (t:ℂ) * Complex.I)) -
      ((Bm.1 : ℂ) + (Bm.2 : ℂ) * Complex.I)‖ ≤ 1 / 50000) ∧
    (‖ (-(Real.log m : ℂ)) * ((m:ℂ))^(-(((1/2:ℝ):ℂ) + (t:ℂ) * Complex.I)) -
      (((-(lm:ℚ) : ℚ) : ℂ) * ((Bm.1 : ℂ) + (Bm.2 : ℂ) * Complex.I))‖ ≤ 3 / 20000) ∧
    (‖ (-(Real.log m : ℂ))^2 * ((m:ℂ))^(-(((1/2:ℝ):ℂ) + (t:ℂ) * Complex.I)) -
      ((((-(lm:ℚ))^2 : ℚ) : ℂ) * ((Bm.1 : ℂ) + (Bm.2 : ℂ) * Complex.I))‖ ≤ 7 / 6250) ∧
    (‖ (-(Real.log m : ℂ))^3 * ((m:ℂ))^(-(((1/2:ℝ):ℂ) + (t:ℂ) * Complex.I)) -
      ((((-(lm:ℚ))^3 : ℚ) : ℂ) * ((Bm.1 : ℂ) + (Bm.2 : ℂ) * Complex.I))‖ ≤ 833 / 100000) := by
  have hmpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hxnorm : ‖((m:ℂ))^(-(((1/2:ℝ):ℂ) + (t:ℂ) * Complex.I))‖ ≤ 1 := by
    have hbase : ((m:ℂ)) = ((m:ℝ):ℂ) := by push_cast; ring
    rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos hmpos]
    have hre : ((-(((1/2:ℝ):ℂ) + (t:ℂ) * Complex.I))).re = -(1/2:ℝ) := by simp
    rw [hre]
    rw [Real.rpow_neg hmpos.le]
    rw [show (m : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (m : ℝ) from (Real.sqrt_eq_rpow (m : ℝ)).symm]
    have hsqrt : (1:ℝ) ≤ Real.sqrt (m:ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      norm_num
      exact_mod_cast hm1
    have hle := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hsqrt
    simpa [one_div] using hle
  let x := ((m:ℂ))^(-(((1/2:ℝ):ℂ) + (t:ℂ) * Complex.I))
  let y := ((Bm.1 : ℂ) + (Bm.2 : ℂ) * Complex.I)
  let a := -(Real.log m : ℂ)
  let b := (((-(lm:ℚ)) : ℚ) : ℂ)
  have hx : ‖x‖ ≤ 1 := hxnorm
  have hxy : ‖x - y‖ ≤ 1/50000 := hB
  have hab : ‖a - b‖ ≤ 1/100000 := by
    have h : a - b = -(((Real.log m - (lm:ℝ)) : ℝ) : ℂ) := by
      dsimp only [a, b]; apply Complex.ext <;> simp; ring
    rw [h, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact hlog
  have habs : ‖a‖ ≤ 7 := by
    dsimp only [a]; rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]; exact hlogabs
  have hbabs : ‖b‖ ≤ 7 := by
    have hcast : b = (((-(lm : ℝ)) : ℝ) : ℂ) := by dsimp only [b]; push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_neg]
    exact hlmabs
  refine ⟨hB, ?_, ?_, ?_⟩
  · have hdecomp : a * x - b * y = (a - b) * x + b * (x - y) := by ring
    have hbx : ‖b * (x - y)‖ ≤ 7 * (1/50000) := by
      rw [norm_mul]; exact mul_le_mul hbabs hxy (norm_nonneg _) (by norm_num)
    have hax : ‖(a - b) * x‖ ≤ (1/100000) * 1 := by
      rw [norm_mul]; exact mul_le_mul hab hx (norm_nonneg _) (by norm_num)
    calc ‖a * x - b * y‖ = ‖(a - b) * x + b * (x - y)‖ := by rw [hdecomp]
      _ ≤ ‖(a - b) * x‖ + ‖b * (x - y)‖ := norm_add_le _ _
      _ ≤ (1/100000) * 1 + 7 * (1/50000) := add_le_add hax hbx
      _ = 3 / 20000 := by norm_num
  · have hb2 : ((((-(lm : ℚ)) ^ 2 : ℚ) : ℂ)) = b ^ 2 := by
      dsimp only [b]; push_cast; ring
    rw [hb2]
    change ‖a^2 * x - b^2 * y‖ ≤ 7 / 6250
    have hdecomp : a^2 * x - b^2 * y = (a^2 - b^2) * x + b^2 * (x - y) := by ring
    have hfac : a^2 - b^2 = (a - b) * (a + b) := by ring
    have hsum : ‖a + b‖ ≤ 14 := by
      calc ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le _ _
        _ ≤ 7 + 7 := add_le_add habs hbabs
        _ = 14 := by norm_num
    have hdiff2 : ‖a^2 - b^2‖ ≤ 14 * (1/100000) := by
      rw [hfac, norm_mul]
      simpa [mul_comm] using mul_le_mul hab hsum (norm_nonneg _) (by norm_num)
    have hb2 : ‖b^2‖ ≤ 49 := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hbabs 2 |>.trans (by norm_num)
    have hterm1 : ‖(a^2 - b^2) * x‖ ≤ (14 * (1/100000)) * 1 := by
      rw [norm_mul]; exact mul_le_mul hdiff2 hx (norm_nonneg _) (by norm_num)
    have hterm2 : ‖b^2 * (x - y)‖ ≤ 49 * (1/50000) := by
      rw [norm_mul]; exact mul_le_mul hb2 hxy (norm_nonneg _) (by norm_num)
    calc ‖a^2 * x - b^2 * y‖ = ‖(a^2 - b^2) * x + b^2 * (x - y)‖ := by rw [hdecomp]
      _ ≤ ‖(a^2 - b^2) * x‖ + ‖b^2 * (x - y)‖ := norm_add_le _ _
      _ ≤ (14 * (1/100000)) * 1 + 49 * (1/50000) := add_le_add hterm1 hterm2
      _ = 7 / 6250 := by norm_num
  · have hb3 : ((((-(lm : ℚ)) ^ 3 : ℚ) : ℂ)) = b ^ 3 := by
      dsimp only [b]; push_cast; ring
    rw [hb3]
    change ‖a^3 * x - b^3 * y‖ ≤ 833 / 100000
    have hdecomp : a^3 * x - b^3 * y = (a^3 - b^3) * x + b^3 * (x - y) := by ring
    have hfac : a^3 - b^3 = (a - b) * (a^2 + a * b + b^2) := by ring
    have hpoly : ‖a^2 + a * b + b^2‖ ≤ 147 := by
      have h1 : ‖a^2‖ ≤ 49 := by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) habs 2 |>.trans (by norm_num)
      have h2 : ‖a * b‖ ≤ 49 := by
        rw [norm_mul]; exact (mul_le_mul habs hbabs (norm_nonneg _) (by norm_num)).trans (by norm_num)
      have h3 : ‖b^2‖ ≤ 49 := by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hbabs 2 |>.trans (by norm_num)
      calc ‖a^2 + a * b + b^2‖ ≤ ‖a^2 + a * b‖ + ‖b^2‖ := norm_add_le _ _
        _ ≤ (‖a^2‖ + ‖a * b‖) + ‖b^2‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ (49 + 49) + 49 := by linarith
        _ = 147 := by norm_num
    have hdiff3 : ‖a^3 - b^3‖ ≤ 147 * (1/100000) := by
      rw [hfac, norm_mul]
      simpa [mul_comm] using mul_le_mul hab hpoly (norm_nonneg _) (by norm_num)
    have hb3 : ‖b^3‖ ≤ 343 := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hbabs 3 |>.trans (by norm_num)
    have hterm1 : ‖(a^3 - b^3) * x‖ ≤ (147 * (1/100000)) * 1 := by
      rw [norm_mul]; exact mul_le_mul hdiff3 hx (norm_nonneg _) (by norm_num)
    have hterm2 : ‖b^3 * (x - y)‖ ≤ 343 * (1/50000) := by
      rw [norm_mul]; exact mul_le_mul hb3 hxy (norm_nonneg _) (by norm_num)
    calc ‖a^3 * x - b^3 * y‖ = ‖(a^3 - b^3) * x + b^3 * (x - y)‖ := by rw [hdecomp]
      _ ≤ ‖(a^3 - b^3) * x‖ + ‖b^3 * (x - y)‖ := norm_add_le _ _
      _ ≤ (147 * (1/100000)) * 1 + 343 * (1/50000) := add_le_add hterm1 hterm2
      _ = 833 / 100000 := by norm_num

private lemma norm_add4_le_m3v8 (a b c d : ℂ) :
    ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  have h1 : ‖a + b + c + d‖ ≤ ‖a + b + c‖ + ‖d‖ := norm_add_le _ _
  have h2 : ‖a + b + c‖ ≤ ‖a + b‖ + ‖c‖ := norm_add_le _ _
  have h3 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le _ _
  linarith [norm_nonneg a, norm_nonneg b, norm_nonneg c, norm_nonneg d]

private lemma Terr_all_m3v8 (q N a : ℕ) (hq : 0 < q) (hN : N ≤ 3) (ha1 : 1 ≤ a)
    (haq : a ≤ q - 1) (t : ℚ) (B : ℕ → ℚ × ℚ) (LC : ℕ → ℚ) :
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
    let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2)
    let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gscale := fun (c : ℚ) (z : ℚ × ℚ) => (c*z.1, c*z.2)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let ginv := fun z : ℚ × ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2))
    let s : ℚ × ℚ := (1 / 2, t)
    let M := q*N + a
    let inv := ginv (gsub s (1, 0))
    let A : ℚ := (M : ℚ)/(q : ℚ)
    let Bc : ℚ := (q : ℚ)/(12 * (M : ℚ))
    let Rc : ℕ → ℚ × ℚ := fun r =>
      match r with
      | 0 => gadd (gadd (gscale A inv) ((1/2, 0) : ℚ×ℚ)) (gscale Bc s)
      | 1 => gadd (gscale (-A) (gmul inv inv)) ((Bc, 0) : ℚ×ℚ)
      | 2 => gscale (2*A) (gpow inv 3)
      | _ => gscale (-6*A) (gpow inv 4)
    let Tpair : ℕ → ℚ × ℚ := fun j =>
      gadd ((Finset.range N).sum (fun n => gscale ((-(LC (q*n+a)))^j) (B (q*n+a))))
        (gmul (B M) ((Finset.range (j+1)).sum
          (fun r => gscale ((Nat.choose j r : ℚ) * ((-(LC M))^(j-r))) (Rc r))))
    let c : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
    let P : ℕ → ℕ → ℂ := fun m j => (-(Real.log m : ℂ))^j * ((m:ℂ))^(-c)
    (∀ m, 1 ≤ m → m ≤ q*N+a → ‖((m:ℂ))^(-c) - TC (B m)‖ ≤ 1 / 50000) →
    (∀ m, 1 ≤ m → m ≤ q*N+a → |Real.log m - (LC m:ℝ)| ≤ 1 / 100000) →
    (∀ m, 1 ≤ m → m ≤ q*N+a → |Real.log m| ≤ 6) →
    (‖TC (Rc 0)‖ ≤ 10) → (‖TC (Rc 1)‖ ≤ 17) →
    (‖TC (Rc 2)‖ ≤ 64) → (‖TC (Rc 3)‖ ≤ 400) →
    (‖ (Finset.range N).sum (fun n => P (q*n+a) 0) + P M 0 * TC (Rc 0) -
        TC (Tpair 0)‖ ≤ 1 / 1000) ∧
    (‖ (Finset.range N).sum (fun n => P (q*n+a) 1) + P M 1 * TC (Rc 0) +
        P M 0 * TC (Rc 1) - TC (Tpair 1)‖ ≤ 3 / 1000) ∧
    (‖ (Finset.range N).sum (fun n => P (q*n+a) 2) + P M 2 * TC (Rc 0) +
        2 * (P M 1 * TC (Rc 1)) + P M 0 * TC (Rc 2) - TC (Tpair 2)‖ ≤ 1 / 40) ∧
    (‖ (Finset.range N).sum (fun n => P (q*n+a) 3) + P M 3 * TC (Rc 0) +
        3 * (P M 2 * TC (Rc 1)) + 3 * (P M 1 * TC (Rc 2)) +
        P M 0 * TC (Rc 3) - TC (Tpair 3)‖ ≤ 1 / 4) := by
  intro TC gadd gsub gmul gscale gpow ginv s M inv A Bc Rc Tpair c P
    hB hlog hlogabs hR0 hR1 hR2 hR3
  have hx : c - 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [c] at hre
    norm_num at hre
  have hP_at : ∀ m, 1 ≤ m → m ≤ q*N+a →
      (‖((m:ℂ))^(-c) - TC (B m)‖ ≤ 1 / 50000) ∧
      (‖P m 1 - ((((-(LC m) : ℚ) : ℂ)^1)) * TC (B m)‖ ≤ 3 / 20000) ∧
      (‖P m 2 - ((((-(LC m) : ℚ) : ℂ)^2)) * TC (B m)‖ ≤ 7 / 6250) ∧
      (‖P m 3 - ((((-(LC m) : ℚ) : ℂ)^3)) * TC (B m)‖ ≤ 833 / 100000) := by
    intro m hm1 hmM
    have hlmabs : |(LC m : ℝ)| ≤ 7 := by
      have h1 := hlog m hm1 hmM
      have h2 := hlogabs m hm1 hmM
      have htri : |(LC m : ℝ)| ≤ |(LC m : ℝ) - Real.log m| + |Real.log m| := by
        simpa [sub_eq_add_neg] using abs_add_le ((LC m : ℝ) - Real.log m) (Real.log m)
      have h3 : |(LC m : ℝ) - Real.log m| = |Real.log m - (LC m : ℝ)| := abs_sub_comm _ _
      linarith
    have hlog7 : |Real.log m| ≤ 7 := by linarith [hlogabs m hm1 hmM]
    have hres := Pj_err_m3v8 m hm1 t (B m) (LC m) (hB m hm1 hmM)
      (hlog m hm1 hmM) hlog7 hlmabs
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [P, TC, c] using hres.1
    · simpa [P, TC, c, Rat.cast_pow, pow_one] using hres.2.1
    · simpa [P, TC, c, Rat.cast_pow, pow_one] using hres.2.2.1
    · simpa [P, TC, c, Rat.cast_pow, pow_one] using hres.2.2.2
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  have hMle : M ≤ q*N+a := by dsimp [M]; exact le_rfl
  have hTe : ∀ j, j ≤ 3 → TC (Tpair j) =
      (Finset.range N).sum (fun n => ((((-(LC (q*n+a)) : ℚ) : ℂ)^j)) * TC (B (q*n+a))) +
      TC (B M) * (Finset.range (j+1)).sum (fun r =>
        (((Nat.choose j r : ℚ) : ℂ) * (((-(LC M) : ℚ) : ℂ)^(j-r))) * TC (Rc r)) := by
    intro j hj
    have h := Tpair_spec_m3v8 q N a j hq t B LC hj
    simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv, s, M, inv, A, Bc, Rc, Tpair] using h
  -- j = 0
  have hTe0 : TC (Tpair 0) =
      (Finset.range N).sum (fun n => TC (B (q*n+a))) + TC (B M) * TC (Rc 0) := by
    rw [hTe 0 (by norm_num)]
    simp only [Rat.cast_one, Nat.choose_zero_right, Nat.sub_zero, pow_zero, one_mul,
      Finset.range_one, Finset.sum_singleton, Nat.zero_add]
    ring
  have hsum0 : ‖(Finset.range N).sum (fun n => P (q*n+a) 0 - TC (B (q*n+a)))‖ ≤
      (N:ℝ) * (1/50000) := by
    refine (norm_sum_le _ _).trans ?_
    calc (Finset.range N).sum (fun n => ‖P (q*n+a) 0 - TC (B (q*n+a))‖)
        ≤ (Finset.range N).sum (fun _ => (1/50000 : ℝ)) := by
          refine Finset.sum_le_sum ?_
          intro n hn
          have hnN : n < N := Finset.mem_range.mp hn
          have hm1 : 1 ≤ q*n + a := by
            have : 0 ≤ q*n := by positivity
            omega
          have hmle : q*n + a ≤ q*N + a := by
            have : q*n ≤ q*N := Nat.mul_le_mul_left q (Nat.le_of_lt hnN)
            omega
          have hp := (hP_at (q*n+a) hm1 hmle).1
          have hP0 : P (q*n+a) 0 = ((q*n+a:ℕ):ℂ)^(-c) := by simp [P]
          rw [hP0]; exact hp
      _ = (N:ℝ) * (1/50000) := by simp
  have hbd0 : ‖P M 0 * TC (Rc 0) - TC (B M) * TC (Rc 0)‖ ≤ (1/50000) * 10 := by
    have hM := hP_at M hM1 hMle
    have hP0 : P M 0 = ((M:ℕ):ℂ)^(-c) := by simp [P]
    have hdiff : P M 0 * TC (Rc 0) - TC (B M) * TC (Rc 0) =
        (P M 0 - TC (B M)) * TC (Rc 0) := by ring
    rw [hdiff, norm_mul]
    have h1 : ‖P M 0 - TC (B M)‖ ≤ 1 / 50000 := by rw [hP0]; exact hM.1
    exact mul_le_mul h1 hR0 (norm_nonneg _) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc ‖(Finset.range N).sum (fun n => P (q*n+a) 0) + P M 0 * TC (Rc 0) -
        TC (Tpair 0)‖
        = ‖((Finset.range N).sum (fun n => P (q*n+a) 0) -
            (Finset.range N).sum (fun n => TC (B (q*n+a)))) +
            (P M 0 * TC (Rc 0) - TC (B M) * TC (Rc 0))‖ := by
          rw [hTe0]; congr 1; ring
      _ ≤ ‖(Finset.range N).sum (fun n => P (q*n+a) 0) -
            (Finset.range N).sum (fun n => TC (B (q*n+a)))‖ +
          ‖P M 0 * TC (Rc 0) - TC (B M) * TC (Rc 0)‖ := norm_add_le _ _
      _ ≤ (N:ℝ) * (1/50000) + (1/50000) * 10 := by
          have h1 : (Finset.range N).sum (fun n => P (q*n+a) 0) -
              (Finset.range N).sum (fun n => TC (B (q*n+a))) =
              (Finset.range N).sum (fun n => P (q*n+a) 0 - TC (B (q*n+a))) := by
            rw [Finset.sum_sub_distrib]
          rw [h1]; exact add_le_add hsum0 hbd0
      _ ≤ 1 / 1000 := by
          have hNle : (N:ℝ) ≤ 3 := by exact_mod_cast hN
          norm_num; nlinarith
  -- j = 1
  have hTe1 : TC (Tpair 1) =
      (Finset.range N).sum (fun n => (((-(LC (q*n+a)) : ℚ) : ℂ)^1) * TC (B (q*n+a))) +
      TC (B M) * ((((-(LC M) : ℚ) : ℂ)^1) * TC (Rc 0) + TC (Rc 1)) := by
    rw [hTe 1 (by norm_num)]
    simp only [Nat.choose_one_right, Nat.choose_zero_right, Nat.sub_zero, pow_zero, pow_one,
      Rat.cast_one, Complex.ofReal_one, one_mul, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.one_add, Nat.zero_add, add_zero]
    ring
  have hsum1 : ‖(Finset.range N).sum (fun n =>
        P (q*n+a) 1 - (((-(LC (q*n+a)) : ℚ) : ℂ)^1) * TC (B (q*n+a)))‖ ≤
      (N:ℝ) * (3/20000) := by
    refine (norm_sum_le _ _).trans ?_
    calc (Finset.range N).sum (fun n =>
          ‖P (q*n+a) 1 - (((-(LC (q*n+a)) : ℚ) : ℂ)^1) * TC (B (q*n+a))‖)
        ≤ (Finset.range N).sum (fun _ => (3/20000 : ℝ)) := by
          refine Finset.sum_le_sum ?_
          intro n hn
          have hnN : n < N := Finset.mem_range.mp hn
          have hm1 : 1 ≤ q*n + a := by
            have hqn : 0 ≤ q*n := by positivity
            omega
          have hmle : q*n + a ≤ q*N + a := by
            have : q*n ≤ q*N := Nat.mul_le_mul_left q (Nat.le_of_lt hnN); omega
          have hp := (hP_at (q*n+a) hm1 hmle).2.1
          exact hp
      _ = (N:ℝ) * (3/20000) := by simp
  have hbd1 : ‖P M 1 * TC (Rc 0) + P M 0 * TC (Rc 1) -
        TC (B M) * ((((-(LC M) : ℚ) : ℂ)^1) * TC (Rc 0) + TC (Rc 1))‖ ≤
      (3/20000) * 10 + (1/50000) * 17 := by
    have hM := hP_at M hM1 hMle
    have hP0 : P M 0 = ((M:ℕ):ℂ)^(-c) := by simp [P]
    have hdiff : P M 1 * TC (Rc 0) + P M 0 * TC (Rc 1) -
        TC (B M) * ((((-(LC M) : ℚ) : ℂ)^1) * TC (Rc 0) + TC (Rc 1)) =
        (P M 1 - (((-(LC M) : ℚ) : ℂ)^1) * TC (B M)) * TC (Rc 0) +
          (P M 0 - TC (B M)) * TC (Rc 1) := by ring
    rw [hdiff]
    have he1 : ‖P M 1 - (((-(LC M) : ℚ) : ℂ)^1) * TC (B M)‖ ≤ 3/20000 := hM.2.1
    have he0 : ‖P M 0 - TC (B M)‖ ≤ 1/50000 := by rw [hP0]; exact hM.1
    calc ‖(P M 1 - (((-(LC M) : ℚ) : ℂ)^1) * TC (B M)) * TC (Rc 0) +
            (P M 0 - TC (B M)) * TC (Rc 1)‖
        ≤ ‖(P M 1 - (((-(LC M) : ℚ) : ℂ)^1) * TC (B M)) * TC (Rc 0)‖ +
            ‖(P M 0 - TC (B M)) * TC (Rc 1)‖ := norm_add_le _ _
      _ = ‖P M 1 - (((-(LC M) : ℚ) : ℂ)^1) * TC (B M)‖ * ‖TC (Rc 0)‖ +
            ‖P M 0 - TC (B M)‖ * ‖TC (Rc 1)‖ := by simp [norm_mul]
      _ ≤ (3/20000) * 10 + (1/50000) * 17 := by
          have he1' : ‖P M 1 - (((-(LC M) : ℚ) : ℂ)^1) * TC (B M)‖ ≤ 3/20000 := hM.2.1
          exact add_le_add
            (mul_le_mul he1' hR0 (norm_nonneg _) (by norm_num))
            (mul_le_mul he0 hR1 (norm_nonneg _) (by norm_num))
  · calc ‖(Finset.range N).sum (fun n => P (q*n+a) 1) + P M 1 * TC (Rc 0) +
        P M 0 * TC (Rc 1) - TC (Tpair 1)‖
        = ‖((Finset.range N).sum (fun n => P (q*n+a) 1) -
            (Finset.range N).sum (fun n => (((-(LC (q*n+a)) : ℚ) : ℂ)^1) * TC (B (q*n+a)))) +
            (P M 1 * TC (Rc 0) + P M 0 * TC (Rc 1) -
              TC (B M) * ((((-(LC M) : ℚ) : ℂ)^1) * TC (Rc 0) + TC (Rc 1)))‖ := by
          rw [hTe1]; congr 1; ring
      _ ≤ ‖(Finset.range N).sum (fun n => P (q*n+a) 1) -
            (Finset.range N).sum (fun n => (((-(LC (q*n+a)) : ℚ) : ℂ)^1) * TC (B (q*n+a)))‖ +
          ‖P M 1 * TC (Rc 0) + P M 0 * TC (Rc 1) -
              TC (B M) * ((((-(LC M) : ℚ) : ℂ)^1) * TC (Rc 0) + TC (Rc 1))‖ := norm_add_le _ _
      _ ≤ (N:ℝ) * (3/20000) + ((3/20000) * 10 + (1/50000) * 17) := by
          have h1 : (Finset.range N).sum (fun n => P (q*n+a) 1) -
              (Finset.range N).sum (fun n => (((-(LC (q*n+a)) : ℚ) : ℂ)^1) * TC (B (q*n+a))) =
              (Finset.range N).sum (fun n =>
                P (q*n+a) 1 - (((-(LC (q*n+a)) : ℚ) : ℂ)^1) * TC (B (q*n+a))) := by
            rw [Finset.sum_sub_distrib]
          rw [h1]; exact add_le_add hsum1 hbd1
      _ ≤ 3 / 1000 := by
          have hNle : (N:ℝ) ≤ 3 := by exact_mod_cast hN
          norm_num; nlinarith
  -- j = 2
  have hTe2 : TC (Tpair 2) =
      (Finset.range N).sum (fun n => (((-(LC (q*n+a)) : ℚ) : ℂ)^2) * TC (B (q*n+a))) +
      TC (B M) * ((((-(LC M) : ℚ) : ℂ)^2) * TC (Rc 0) +
        2 * (((-(LC M) : ℚ) : ℂ)^1) * TC (Rc 1) + TC (Rc 2)) := by
    rw [hTe 2 (by norm_num)]
    simp only [Nat.choose_two_right, Nat.choose_one_right, Nat.choose_zero_right,
      Nat.sub_zero, pow_zero, pow_one, show (2-1:ℕ)=1 by norm_num, show (2-2:ℕ)=0 by norm_num,
      Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, add_zero, mul_zero, zero_add,
      Rat.cast_ofNat, Rat.cast_one]
    ring
  have hsum2 : ‖(Finset.range N).sum (fun n =>
        P (q*n+a) 2 - (((-(LC (q*n+a)) : ℚ) : ℂ)^2) * TC (B (q*n+a)))‖ ≤
      (N:ℝ) * (7/6250) := by
    refine (norm_sum_le _ _).trans ?_
    calc (Finset.range N).sum (fun n =>
          ‖P (q*n+a) 2 - (((-(LC (q*n+a)) : ℚ) : ℂ)^2) * TC (B (q*n+a))‖)
        ≤ (Finset.range N).sum (fun _ => (7/6250 : ℝ)) := by
          refine Finset.sum_le_sum ?_
          intro n hn
          have hnN : n < N := Finset.mem_range.mp hn
          have hm1 : 1 ≤ q*n + a := by
            have hqn : 0 ≤ q*n := by positivity
            omega
          have hmle : q*n + a ≤ q*N + a := by
            have : q*n ≤ q*N := Nat.mul_le_mul_left q (Nat.le_of_lt hnN); omega
          exact (hP_at (q*n+a) hm1 hmle).2.2.1
      _ = (N:ℝ) * (7/6250) := by simp
  have hbd2 : ‖P M 2 * TC (Rc 0) + 2 * (P M 1 * TC (Rc 1)) + P M 0 * TC (Rc 2) -
        TC (B M) * ((((-(LC M) : ℚ) : ℂ)^2) * TC (Rc 0) +
          2 * (((-(LC M) : ℚ) : ℂ)^1) * TC (Rc 1) + TC (Rc 2))‖ ≤
      (7/6250) * 10 + 2 * (3/20000) * 17 + (1/50000) * 64 := by
    have hM := hP_at M hM1 hMle
    have hP0 : P M 0 = ((M:ℕ):ℂ)^(-c) := by simp [P]
    have hdiff : P M 2 * TC (Rc 0) + 2 * (P M 1 * TC (Rc 1)) + P M 0 * TC (Rc 2) -
        TC (B M) * ((((-(LC M) : ℚ) : ℂ)^2) * TC (Rc 0) +
          2 * (((-(LC M) : ℚ) : ℂ)^1) * TC (Rc 1) + TC (Rc 2)) =
        (P M 2 - (((-(LC M) : ℚ) : ℂ)^2) * TC (B M)) * TC (Rc 0) +
          2 * ((P M 1 - (((-(LC M) : ℚ) : ℂ)^1) * TC (B M)) * TC (Rc 1)) +
          (P M 0 - TC (B M)) * TC (Rc 2) := by ring
    rw [hdiff]
    have he2 : ‖P M 2 - (((-(LC M) : ℚ) : ℂ)^2) * TC (B M)‖ ≤ 7/6250 := hM.2.2.1
    have he1' : ‖P M 1 - (((-(LC M) : ℚ) : ℂ)^1) * TC (B M)‖ ≤ 3/20000 := hM.2.1
    have he0 : ‖P M 0 - TC (B M)‖ ≤ 1/50000 := by rw [hP0]; exact hM.1
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    have ht1 : ‖(P M 2 - (((-(LC M) : ℚ) : ℂ)^2) * TC (B M)) * TC (Rc 0)‖ ≤
        (7/6250) * 10 := by
      rw [norm_mul]; exact mul_le_mul he2 hR0 (norm_nonneg _) (by norm_num)
    have ht2 : ‖2 * ((P M 1 - (((-(LC M) : ℚ) : ℂ)^1) * TC (B M)) * TC (Rc 1))‖ ≤
        2 * (3/20000) * 17 := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      have hinner : ‖P M 1 - (((-(LC M) : ℚ) : ℂ)^1) * TC (B M)‖ * ‖TC (Rc 1)‖ ≤
          (3/20000) * 17 := mul_le_mul he1' hR1 (norm_nonneg _) (by norm_num)
      nlinarith [norm_nonneg (P M 1 - (((-(LC M) : ℚ) : ℂ)^1) * TC (B M)), norm_nonneg (TC (Rc 1))]
    have ht3 : ‖(P M 0 - TC (B M)) * TC (Rc 2)‖ ≤ (1/50000) * 64 := by
      rw [norm_mul]; exact mul_le_mul he0 hR2 (norm_nonneg _) (by norm_num)
    linarith
  · calc ‖(Finset.range N).sum (fun n => P (q*n+a) 2) + P M 2 * TC (Rc 0) +
        2 * (P M 1 * TC (Rc 1)) + P M 0 * TC (Rc 2) - TC (Tpair 2)‖
        = ‖((Finset.range N).sum (fun n => P (q*n+a) 2) -
            (Finset.range N).sum (fun n =>
              ((((-(LC (q*n+a)) : ℚ) : ℂ)^2)) * TC (B (q*n+a)))) +
            (P M 2 * TC (Rc 0) + 2 * (P M 1 * TC (Rc 1)) + P M 0 * TC (Rc 2) -
              TC (B M) * ((((-(LC M) : ℚ) : ℂ)^2) * TC (Rc 0) +
                2 * (((-(LC M) : ℚ) : ℂ)^1) * TC (Rc 1) + TC (Rc 2)))‖ := by
          rw [hTe2]; congr 1; ring
      _ ≤ (N:ℝ)*(7/6250) + ((7/6250) * 10 + 2 * (3/20000) * 17 + (1/50000) * 64) := by
          refine (norm_add_le _ _).trans ?_
          have h1 : (Finset.range N).sum (fun n => P (q*n+a) 2) -
              (Finset.range N).sum (fun n =>
                ((((-(LC (q*n+a)) : ℚ) : ℂ)^2)) * TC (B (q*n+a))) =
              (Finset.range N).sum (fun n =>
                P (q*n+a) 2 - (((-(LC (q*n+a)) : ℚ) : ℂ)^2) * TC (B (q*n+a))) := by
            rw [Finset.sum_sub_distrib]
          have hsum2' : ‖(Finset.range N).sum (fun n =>
                P (q*n+a) 2 - (((-(LC (q*n+a)) : ℚ) : ℂ)^2) * TC (B (q*n+a)))‖ ≤
                (N:ℝ)*(7/6250) := hsum2
          rw [← h1] at hsum2'
          exact add_le_add hsum2' hbd2
      _ ≤ 1 / 40 := by
          have hNle : (N:ℝ) ≤ 3 := by exact_mod_cast hN
          norm_num; nlinarith
  -- j = 3
  have hTe3 : TC (Tpair 3) =
      (Finset.range N).sum (fun n => (((-(LC (q*n+a)) : ℚ) : ℂ)^3) * TC (B (q*n+a))) +
      TC (B M) * ((((-(LC M) : ℚ) : ℂ)^3) * TC (Rc 0) +
        3 * ((((-(LC M) : ℚ) : ℂ)^2)) * TC (Rc 1) +
        3 * (((-(LC M) : ℚ) : ℂ)^1) * TC (Rc 2) + TC (Rc 3)) := by
    rw [hTe 3 (by norm_num)]
    simp only [Nat.choose_self, Nat.choose_one_right, Nat.choose_zero_right,
      show Nat.choose 3 2 = 3 by norm_num,
      show (3:ℕ) = 2+1 by norm_num, Nat.sub_zero, pow_zero, pow_one,
      show (3-1:ℕ)=2 by norm_num, show (3-2:ℕ)=1 by norm_num, show (3-3:ℕ)=0 by norm_num,
      Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, add_zero, mul_zero, zero_add,
      Rat.cast_ofNat, Rat.cast_one]
    ring
  have hsum3 : ‖(Finset.range N).sum (fun n =>
        P (q*n+a) 3 - (((-(LC (q*n+a)) : ℚ) : ℂ)^3) * TC (B (q*n+a)))‖ ≤
      (N:ℝ) * (833/100000) := by
    refine (norm_sum_le _ _).trans ?_
    calc (Finset.range N).sum (fun n =>
          ‖P (q*n+a) 3 - (((-(LC (q*n+a)) : ℚ) : ℂ)^3) * TC (B (q*n+a))‖)
        ≤ (Finset.range N).sum (fun _ => (833/100000 : ℝ)) := by
          refine Finset.sum_le_sum ?_
          intro n hn
          have hnN : n < N := Finset.mem_range.mp hn
          have hm1 : 1 ≤ q*n + a := by
            have hqn : 0 ≤ q*n := by positivity
            omega
          have hmle : q*n + a ≤ q*N + a := by
            have : q*n ≤ q*N := Nat.mul_le_mul_left q (Nat.le_of_lt hnN); omega
          exact (hP_at (q*n+a) hm1 hmle).2.2.2
      _ = (N:ℝ) * (833/100000) := by simp
  have hbd3 : ‖P M 3 * TC (Rc 0) + 3 * (P M 2 * TC (Rc 1)) +
        3 * (P M 1 * TC (Rc 2)) + P M 0 * TC (Rc 3) -
        TC (B M) * ((((-(LC M) : ℚ) : ℂ)^3) * TC (Rc 0) +
          3 * ((((-(LC M) : ℚ) : ℂ)^2)) * TC (Rc 1) +
          3 * (((-(LC M) : ℚ) : ℂ)^1) * TC (Rc 2) + TC (Rc 3))‖ ≤
      (833/100000) * 10 + 3 * (7/6250) * 17 + 3 * (3/20000) * 64 + (1/50000) * 400 := by
    have hM := hP_at M hM1 hMle
    have hP0 : P M 0 = ((M:ℕ):ℂ)^(-c) := by simp [P]
    have hdiff : P M 3 * TC (Rc 0) + 3 * (P M 2 * TC (Rc 1)) +
        3 * (P M 1 * TC (Rc 2)) + P M 0 * TC (Rc 3) -
        TC (B M) * ((((-(LC M) : ℚ) : ℂ)^3) * TC (Rc 0) +
          3 * ((((-(LC M) : ℚ) : ℂ)^2)) * TC (Rc 1) +
          3 * (((-(LC M) : ℚ) : ℂ)^1) * TC (Rc 2) + TC (Rc 3)) =
        (P M 3 - (((-(LC M) : ℚ) : ℂ)^3) * TC (B M)) * TC (Rc 0) +
          3 * ((P M 2 - (((-(LC M) : ℚ) : ℂ)^2) * TC (B M)) * TC (Rc 1)) +
          3 * ((P M 1 - (((-(LC M) : ℚ) : ℂ)^1) * TC (B M)) * TC (Rc 2)) +
          (P M 0 - TC (B M)) * TC (Rc 3) := by ring
    rw [hdiff]
    have he3 : ‖P M 3 - (((-(LC M) : ℚ) : ℂ)^3) * TC (B M)‖ ≤ 833/100000 := hM.2.2.2
    have he2 : ‖P M 2 - (((-(LC M) : ℚ) : ℂ)^2) * TC (B M)‖ ≤ 7/6250 := hM.2.2.1
    have he1' : ‖P M 1 - (((-(LC M) : ℚ) : ℂ)^1) * TC (B M)‖ ≤ 3/20000 := hM.2.1
    have he0 : ‖P M 0 - TC (B M)‖ ≤ 1/50000 := by rw [hP0]; exact hM.1
    refine (norm_add4_le_m3v8 _ _ _ _).trans ?_
    have ht1 : ‖(P M 3 - (((-(LC M) : ℚ) : ℂ)^3) * TC (B M)) * TC (Rc 0)‖ ≤
        (833/100000) * 10 := by
      rw [norm_mul]; exact mul_le_mul he3 hR0 (norm_nonneg _) (by norm_num)
    have ht2 : ‖3 * ((P M 2 - (((-(LC M) : ℚ) : ℂ)^2) * TC (B M)) * TC (Rc 1))‖ ≤
        3 * (7/6250) * 17 := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      have hinner : ‖P M 2 - (((-(LC M) : ℚ) : ℂ)^2) * TC (B M)‖ * ‖TC (Rc 1)‖ ≤
          (7/6250) * 17 := mul_le_mul he2 hR1 (norm_nonneg _) (by norm_num)
      nlinarith [norm_nonneg (P M 2 - (((-(LC M) : ℚ) : ℂ)^2) * TC (B M)), norm_nonneg (TC (Rc 1))]
    have ht3 : ‖3 * ((P M 1 - (((-(LC M) : ℚ) : ℂ)^1) * TC (B M)) * TC (Rc 2))‖ ≤
        3 * (3/20000) * 64 := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      have hinner : ‖P M 1 - (((-(LC M) : ℚ) : ℂ)^1) * TC (B M)‖ * ‖TC (Rc 2)‖ ≤
          (3/20000) * 64 := mul_le_mul he1' hR2 (norm_nonneg _) (by norm_num)
      nlinarith [norm_nonneg (P M 1 - (((-(LC M) : ℚ) : ℂ)^1) * TC (B M)), norm_nonneg (TC (Rc 2))]
    have ht4 : ‖(P M 0 - TC (B M)) * TC (Rc 3)‖ ≤ (1/50000) * 400 := by
      rw [norm_mul]; exact mul_le_mul he0 hR3 (norm_nonneg _) (by norm_num)
    linarith [ht1, ht2, ht3, ht4]
  · calc ‖(Finset.range N).sum (fun n => P (q*n+a) 3) + P M 3 * TC (Rc 0) +
        3 * (P M 2 * TC (Rc 1)) + 3 * (P M 1 * TC (Rc 2)) +
        P M 0 * TC (Rc 3) - TC (Tpair 3)‖
        = ‖((Finset.range N).sum (fun n => P (q*n+a) 3) -
            (Finset.range N).sum (fun n =>
              ((((-(LC (q*n+a)) : ℚ) : ℂ)^3)) * TC (B (q*n+a)))) +
            (P M 3 * TC (Rc 0) + 3 * (P M 2 * TC (Rc 1)) +
              3 * (P M 1 * TC (Rc 2)) + P M 0 * TC (Rc 3) -
              TC (B M) * ((((-(LC M) : ℚ) : ℂ)^3) * TC (Rc 0) +
                3 * ((((-(LC M) : ℚ) : ℂ)^2)) * TC (Rc 1) +
                3 * (((-(LC M) : ℚ) : ℂ)^1) * TC (Rc 2) + TC (Rc 3)))‖ := by
          rw [hTe3]; congr 1; ring
      _ ≤ (N:ℝ)*(833/100000) + ((833/100000) * 10 + 3 * (7/6250) * 17 + 3 * (3/20000) * 64 + (1/50000) * 400) := by
          refine (norm_add_le _ _).trans ?_
          have h1 : (Finset.range N).sum (fun n => P (q*n+a) 3) -
              (Finset.range N).sum (fun n =>
                ((((-(LC (q*n+a)) : ℚ) : ℂ)^3)) * TC (B (q*n+a))) =
              (Finset.range N).sum (fun n =>
                P (q*n+a) 3 - (((-(LC (q*n+a)) : ℚ) : ℂ)^3) * TC (B (q*n+a))) := by
            rw [Finset.sum_sub_distrib]
          have hsum3' : ‖(Finset.range N).sum (fun n =>
                P (q*n+a) 3 - (((-(LC (q*n+a)) : ℚ) : ℂ)^3) * TC (B (q*n+a)))‖ ≤
                (N:ℝ)*(833/100000) := hsum3
          rw [← h1] at hsum3'
          exact add_le_add hsum3' hbd3
      _ ≤ 1 / 4 := by
          have hNle : (N:ℝ) ≤ 3 := by exact_mod_cast hN
          norm_num; nlinarith

private lemma deriv_ne_zero_on_ball_m3v8 {f : ℂ → ℂ} {c : ℂ} {r L D : ℝ} (hr : 0 < r)
    (hf : ∀ z ∈ Metric.closedBall c r, DifferentiableAt ℂ (deriv f) z)
    (hD : ∀ z ∈ Metric.closedBall c r, ‖deriv (deriv f) z‖ ≤ D)
    (hL : L ≤ ‖deriv f c‖) (hLD : r * D < L) :
    ∀ z, ‖z - c‖ < r → deriv f z ≠ 0 := by
  intro z hz hzero
  have hmem : ∀ x, x ∈ Metric.closedBall c r ↔ ‖x - c‖ ≤ r := by
    intro x; simp [Metric.mem_closedBall, dist_eq_norm]
  have hkey := (convex_closedBall c r).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => hf x hx) (fun x hx => hD x hx)
    ((hmem c).mpr (by simpa using hr.le)) ((hmem z).mpr hz.le)
  rw [hzero, zero_sub, norm_neg] at hkey
  have hDnn : 0 ≤ D := (norm_nonneg (deriv (deriv f) c)).trans (hD c ((hmem c).mpr (by simpa using hr.le)))
  have hle : ‖deriv f c‖ ≤ r * D := by
    calc ‖deriv f c‖ ≤ D * ‖z - c‖ := hkey
      _ ≤ D * r := mul_le_mul_of_nonneg_left hz.le hDnn
      _ = r * D := by ring
  linarith

private lemma zero_free_on_ball_m3v8 {f : ℂ → ℂ} {c : ℂ} {r L D : ℝ} (hr : 0 < r)
    (hf : ∀ z, ‖z - c‖ ≤ r → DifferentiableAt ℂ f z)
    (hD : ∀ z, ‖z - c‖ ≤ r → ‖deriv f z‖ ≤ D)
    (hL : r * D < ‖f c‖) :
    ∀ z, ‖z - c‖ < r → f z ≠ 0 := by
  intro z hz hzero
  have hmem : ∀ x, x ∈ Metric.closedBall c r ↔ ‖x - c‖ ≤ r := by
    intro x; simp [Metric.mem_closedBall, dist_eq_norm]
  have hkey := (convex_closedBall c r).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => hf x ((hmem x).mp hx)) (fun x hx => hD x ((hmem x).mp hx))
    ((hmem c).mpr (by simpa using hr.le)) ((hmem z).mpr hz.le)
  have hDnn : 0 ≤ D := (norm_nonneg (deriv f c)).trans (hD c (by simpa using hr.le))
  have hle : ‖f c‖ ≤ r * D := by
    have h1 : ‖f c‖ = ‖f z - f c‖ := by rw [hzero, zero_sub, norm_neg]
    calc ‖f c‖ = ‖f z - f c‖ := h1
      _ ≤ D * ‖z - c‖ := hkey
      _ ≤ D * r := mul_le_mul_of_nonneg_left hz.le hDnn
      _ = r * D := by ring
  linarith

private lemma norm_ge_of_rat_sq_m3v8 (z : ℚ × ℚ) {L : ℚ} (hL : 0 ≤ L)
    (h : L^2 ≤ z.1^2 + z.2^2) :
    (L : ℝ) ≤ ‖((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)‖ := by
  have hsq := TC_norm_sq_z4q7 z
  have hLr : (0:ℝ) ≤ (L:ℝ) := by exact_mod_cast hL
  have h2 : ((L:ℝ))^2 ≤ ‖((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)‖^2 := by
    rw [hsq]
    exact_mod_cast h
  nlinarith [norm_nonneg ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)]

private lemma norm_le_of_rat_sq_m3v8 (z : ℚ × ℚ) {U : ℚ} (hU : 0 ≤ U)
    (h : z.1^2 + z.2^2 ≤ U^2) :
    ‖((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)‖ ≤ (U : ℝ) := by
  have hsq := TC_norm_sq_z4q7 z
  have hUr : (0:ℝ) ≤ (U:ℝ) := by exact_mod_cast hU
  have h2 : ‖((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)‖^2 ≤ ((U:ℝ))^2 := by
    rw [hsq]
    exact_mod_cast h
  nlinarith [norm_nonneg ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)]


private theorem table_data_13_m3v8 :
  ∃ (B : ℕ → ℚ × ℚ) (LC : ℕ → ℚ),
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
    let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2)
    let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gscale := fun (c : ℚ) (z : ℚ × ℚ) => (c*z.1, c*z.2)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let ginv := fun z : ℚ × ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2))
    let t : ℚ := 88396 / 100000
    let s : ℚ × ℚ := (1 / 2, t)
    let rootBox : ℚ × ℚ := (4330127 / 5000000, 1 / 2)
    let powBox : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let e : ℕ → ℕ := fun a => match a with
      | 1 => 0
      | 2 => 1
      | 3 => 4
      | 4 => 2
      | 5 => 9
      | 6 => 5
      | 7 => 11
      | 8 => 3
      | 9 => 8
      | 10 => 10
      | 11 => 7
      | _ => 6
    let chiBox : ℕ → ℕ → ℚ × ℚ := fun k a => powBox rootBox ((k * e a) % 12)
    let M : ℕ → ℕ := fun a => 13*3 + a
    let inv : ℚ × ℚ := ginv (gsub s (1, 0))
    let Rc : ℕ → ℕ → ℚ × ℚ := fun a r =>
      let A : ℚ := (M a : ℚ)/(13 : ℚ)
      let Bc : ℚ := (13 : ℚ)/(12 * (M a : ℚ))
      match r with
      | 0 => gadd (gadd (gscale A inv) ((1/2, 0) : ℚ×ℚ)) (gscale Bc s)
      | 1 => gadd (gscale (-A) (gmul inv inv)) ((Bc, 0) : ℚ×ℚ)
      | 2 => gscale (2*A) (gpow inv 3)
      | _ => gscale (-6*A) (gpow inv 4)
    let Tpair : ℕ → ℕ → ℚ × ℚ := fun j a =>
      gadd ((Finset.range 3).sum (fun n => gscale ((-(LC (13*n+a)))^j) (B (13*n+a))))
        (gmul (B (M a)) ((Finset.range (j+1)).sum
          (fun r => gscale ((Nat.choose j r : ℚ) * ((-(LC (M a)))^(j-r))) (Rc a r))))
    let Pbox : ℕ → ℕ → ℚ × ℚ := fun k j =>
      (Finset.Icc 1 12).sum (fun a => gmul (chiBox k a) (Tpair j a))
    (∀ m : ℕ, 1 ≤ m → m ≤ 64 →
      ‖((m:ℂ))^(-(((1/2:ℝ):ℂ) + (t:ℂ) * Complex.I)) - TC (B m)‖ ≤ 1 / 50000) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ 64 → |Real.log m - (LC m:ℝ)| ≤ 1 / 100000) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ 64 → |Real.log m| ≤ 6) ∧
    (∀ k, 1 ≤ k → k ≤ 11 → k ≠ 5 → (9/20 : ℝ) ≤ ‖TC (Pbox k 0)‖) ∧
    (∀ k, 1 ≤ k → k ≤ 11 → ‖TC (Pbox k 1)‖ ≤ 2) ∧
    (5/6 : ℝ) ≤ ‖TC (Pbox 5 1)‖ ∧
    ‖TC (Pbox 5 2)‖ ≤ 1 ∧
    ‖TC (Pbox 5 3)‖ ≤ 2 := by
  let B : ℕ → ℚ × ℚ := fun n => match n with
      | 1 => ((1 : ℚ), (0 : ℚ))
      | 2 => ((144619197 : ℚ) / 250000000, (-8133001 : ℚ) / 20000000)
      | 3 => ((10182427 : ℚ) / 31250000, (-476616119 : ℚ) / 1000000000)
      | 4 => ((84635603 : ℚ) / 500000000, (-235237689 : ℚ) / 500000000)
      | 5 => ((16499557 : ℚ) / 250000000, (-110579183 : ℚ) / 250000000)
      | 6 => ((-2663213 : ℚ) / 500000000, (-12756669 : ℚ) / 31250000)
      | 7 => ((-878509 : ℚ) / 15625000, (-373759073 : ℚ) / 1000000000)
      | 8 => ((-93399397 : ℚ) / 1000000000, (-42624169 : ℚ) / 125000000)
      | 9 => ((-60496381 : ℚ) / 500000000, (-155299539 : ℚ) / 500000000)
      | 10 => ((-141689727 : ℚ) / 1000000000, (-8834633 : ℚ) / 31250000)
      | 11 => ((-39324913 : ℚ) / 250000000, (-64306809 : ℚ) / 250000000)
      | 12 => ((-10567579 : ℚ) / 62500000, (-116988037 : ℚ) / 500000000)
      | 13 => ((-11120857 : ℚ) / 62500000, (-212750133 : ℚ) / 1000000000)
      | 14 => ((-184513807 : ℚ) / 1000000000, (-38669459 : ℚ) / 200000000)
      | 15 => ((-189310637 : ℚ) / 1000000000, (-87789667 : ℚ) / 500000000)
      | 16 => ((-192694407 : ℚ) / 1000000000, (-79637967 : ℚ) / 500000000)
      | 17 => ((-38989881 : ℚ) / 200000000, (-18035649 : ℚ) / 125000000)
      | 18 => ((-1962967 : ℚ) / 10000000, (-8154543 : ℚ) / 62500000)
      | 19 => ((-98455049 : ℚ) / 500000000, (-117719821 : ℚ) / 1000000000)
      | 20 => ((-98463803 : ℚ) / 500000000, (-52961033 : ℚ) / 500000000)
      | 21 => ((-39291949 : ℚ) / 200000000, (-11873411 : ℚ) / 125000000)
      | 22 => ((-19559573 : ℚ) / 100000000, (-42417053 : ℚ) / 500000000)
      | 23 => ((-1518813 : ℚ) / 7812500, (-18847641 : ℚ) / 250000000)
      | 24 => ((-192956033 : ℚ) / 1000000000, (-16648213 : ℚ) / 250000000)
      | 25 => ((-95644199 : ℚ) / 500000000, (-29192131 : ℚ) / 500000000)
      | 26 => ((-37889087 : ℚ) / 200000000, (-50714283 : ℚ) / 1000000000)
      | 27 => ((-18746059 : ℚ) / 100000000, (-43537797 : ℚ) / 1000000000)
      | 28 => ((-185361707 : ℚ) / 1000000000, (-4601799 : ℚ) / 125000000)
      | 29 => ((-183172073 : ℚ) / 1000000000, (-30507809 : ℚ) / 1000000000)
      | 30 => ((-11306951 : ℚ) / 62500000, (-24585407 : ℚ) / 1000000000)
      | 31 => ((-178595543 : ℚ) / 1000000000, (-9508877 : ℚ) / 500000000)
      | 32 => ((-44059717 : ℚ) / 250000000, (-13778249 : ℚ) / 1000000000)
      | 33 => ((-86926427 : ℚ) / 500000000, (-4421389 : ℚ) / 500000000)
      | 34 => ((-42861837 : ℚ) / 250000000, (-837891 : ℚ) / 200000000)
      | 35 => ((-6761227 : ℚ) / 40000000, (201631 : ℚ) / 1000000000)
      | 36 => ((-41652467 : ℚ) / 250000000, (2174317 : ℚ) / 500000000)
      | 37 => ((-20523861 : ℚ) / 125000000, (8268141 : ℚ) / 1000000000)
      | 38 => ((-40444687 : ℚ) / 250000000, (5987657 : ℚ) / 500000000)
      | 39 => ((-19922213 : ℚ) / 125000000, (483877 : ℚ) / 31250000)
      | 40 => ((-3924783 : ℚ) / 25000000, (3761433 : ℚ) / 200000000)
      | 41 => ((-1207989 : ℚ) / 7812500, (1097817 : ℚ) / 50000000)
      | 42 => ((-152274039 : ℚ) / 1000000000, (6235607 : ℚ) / 250000000)
      | 43 => ((-74973873 : ℚ) / 500000000, (13887697 : ℚ) / 500000000)
      | 44 => ((-29529087 : ℚ) / 200000000, (3808057 : ℚ) / 125000000)
      | 45 => ((-145368527 : ℚ) / 1000000000, (6603629 : ℚ) / 200000000)
      | 46 => ((-5724727 : ℚ) / 40000000, (8861091 : ℚ) / 250000000)
      | 47 => ((-70447651 : ℚ) / 500000000, (37750437 : ℚ) / 1000000000)
      | 48 => ((-69350311 : ℚ) / 500000000, (9985793 : ℚ) / 250000000)
      | 49 => ((-136534691 : ℚ) / 1000000000, (42028899 : ℚ) / 1000000000)
      | 50 => ((-33599477 : ℚ) / 250000000, (22006753 : ℚ) / 500000000)
      | 51 => ((-132290553 : ℚ) / 1000000000, (45902489 : ℚ) / 1000000000)
      | 52 => ((-130212803 : ℚ) / 1000000000, (47700973 : ℚ) / 1000000000)
      | 53 => ((-128164717 : ℚ) / 1000000000, (24706869 : ℚ) / 500000000)
      | 54 => ((-126146289 : ℚ) / 1000000000, (51045269 : ℚ) / 1000000000)
      | 55 => ((-31039363 : ℚ) / 250000000, (26299873 : ℚ) / 500000000)
      | 56 => ((-122198063 : ℚ) / 1000000000, (27040547 : ℚ) / 500000000)
      | 57 => ((-120267933 : ℚ) / 1000000000, (5549299 : ℚ) / 100000000)
      | 58 => ((-23673367 : ℚ) / 200000000, (56838891 : ℚ) / 1000000000)
      | 59 => ((-23298901 : ℚ) / 200000000, (1453051 : ℚ) / 25000000)
      | 60 => ((-28662659 : ℚ) / 250000000, (59345487 : ℚ) / 1000000000)
      | 61 => ((-28208729 : ℚ) / 250000000, (30256049 : ℚ) / 500000000)
      | 62 => ((-55523493 : ℚ) / 500000000, (2464983 : ℚ) / 40000000)
      | 63 => ((-21857299 : ℚ) / 200000000, (12537093 : ℚ) / 200000000)
      | 64 => ((-107553059 : ℚ) / 1000000000, (63697163 : ℚ) / 1000000000)
      | _ => (0, 0)
  let LC : ℕ → ℚ := fun n => match n with
      | 1 => (0 : ℚ) / 1
      | 2 => (34657359 : ℚ) / 50000000
      | 3 => (1098612287 : ℚ) / 1000000000
      | 4 => (34657359 : ℚ) / 25000000
      | 5 => (160943791 : ℚ) / 100000000
      | 6 => (1791759467 : ℚ) / 1000000000
      | 7 => (1945910147 : ℚ) / 1000000000
      | 8 => (103972077 : ℚ) / 50000000
      | 9 => (87888983 : ℚ) / 40000000
      | 10 => (230258509 : ℚ) / 100000000
      | 11 => (239789527 : ℚ) / 100000000
      | 12 => (2484906647 : ℚ) / 1000000000
      | 13 => (512989871 : ℚ) / 200000000
      | 14 => (2639057327 : ℚ) / 1000000000
      | 15 => (1354025099 : ℚ) / 500000000
      | 16 => (34657359 : ℚ) / 12500000
      | 17 => (2833213341 : ℚ) / 1000000000
      | 18 => (578074351 : ℚ) / 200000000
      | 19 => (46006859 : ℚ) / 15625000
      | 20 => (299573227 : ℚ) / 100000000
      | 21 => (1522261217 : ℚ) / 500000000
      | 22 => (61820849 : ℚ) / 20000000
      | 23 => (3135494213 : ℚ) / 1000000000
      | 24 => (3178053827 : ℚ) / 1000000000
      | 25 => (1609437911 : ℚ) / 500000000
      | 26 => (651619307 : ℚ) / 200000000
      | 27 => (3295836863 : ℚ) / 1000000000
      | 28 => (3332204507 : ℚ) / 1000000000
      | 29 => (3367295827 : ℚ) / 1000000000
      | 30 => (1700598689 : ℚ) / 500000000
      | 31 => (3433987201 : ℚ) / 1000000000
      | 32 => (34657359 : ℚ) / 10000000
      | 33 => (1748253779 : ℚ) / 500000000
      | 34 => (3526360521 : ℚ) / 1000000000
      | 35 => (1777674029 : ℚ) / 500000000
      | 36 => (716703787 : ℚ) / 200000000
      | 37 => (3610917909 : ℚ) / 1000000000
      | 38 => (909396539 : ℚ) / 250000000
      | 39 => (1831780821 : ℚ) / 500000000
      | 40 => (73777589 : ℚ) / 20000000
      | 41 => (3713572063 : ℚ) / 1000000000
      | 42 => (1868834807 : ℚ) / 500000000
      | 43 => (235075007 : ℚ) / 62500000
      | 44 => (378418963 : ℚ) / 100000000
      | 45 => (1903331243 : ℚ) / 500000000
      | 46 => (3828641393 : ℚ) / 1000000000
      | 47 => (1925073799 : ℚ) / 500000000
      | 48 => (3871201007 : ℚ) / 1000000000
      | 49 => (1945910147 : ℚ) / 500000000
      | 50 => (1956011501 : ℚ) / 500000000
      | 51 => (3931825629 : ℚ) / 1000000000
      | 52 => (790248743 : ℚ) / 200000000
      | 53 => (397029191 : ℚ) / 100000000
      | 54 => (3988984043 : ℚ) / 1000000000
      | 55 => (4007333181 : ℚ) / 1000000000
      | 56 => (4025351687 : ℚ) / 1000000000
      | 57 => (15793169 : ℚ) / 3906250
      | 58 => (4060443007 : ℚ) / 1000000000
      | 59 => (25484609 : ℚ) / 6250000
      | 60 => (2047172279 : ℚ) / 500000000
      | 61 => (205543693 : ℚ) / 50000000
      | 62 => (4127134381 : ℚ) / 1000000000
      | 63 => (4143134723 : ℚ) / 1000000000
      | 64 => (103972077 : ℚ) / 25000000
      | _ => 0
  refine ⟨B, LC, ?_⟩
  intro TC gadd gsub gmul gscale gpow ginv t s rootBox powBox e chiBox M inv Rc Tpair Pbox
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm1 hm64
    rcases eq_or_lt_of_le hm1 with rfl | hmgt
    · simp [TC, B]
    · have hm2 : 2 ≤ m := by omega
      have h := base_chain_approx32_z4q7 m hm2 hm64 (1/2) (88396/100000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (B m)
        (by interval_cases m <;> decide +kernel)
      simpa [TC, t] using h
  · intro m hm1 hm64
    rcases eq_or_lt_of_le hm1 with rfl | hmgt
    · simp [LC]
    · have hm2 : 2 ≤ m := by omega
      have h := log_series_error_z4q7 (n := m) (by omega) (by omega)
      have heq : (let b := Nat.clog 2 m
        let x : ℚ := 1 - (m : ℚ) / 2^b
        let u : ℚ := b * (69314718 / 100000000 : ℚ) -
          ∑ j ∈ Finset.range 30, x ^ (j + 1) / (j + 1)
        let l : ℚ := (⌊(10:ℚ)^9 * u⌋ : ℚ) / 10^9
        l) = LC m := by
        interval_cases m <;> decide +kernel
      dsimp only at h
      dsimp only at heq
      rw [heq] at h
      linarith
  · intro m hm1 hm64
    exact log_le_six_nat_m3v8 hm1 hm64
  · intro k hk1 hk11 hk5
    have h := norm_ge_of_rat_sq_m3v8 (Pbox k 0) (L := (9 / 20 : ℚ)) (by norm_num)
      (by interval_cases k <;> first | (exfalso; exact hk5 rfl) | decide +kernel)
    dsimp only [TC]
    norm_num at h ⊢
    exact h
  · intro k hk1 hk11
    have h := norm_le_of_rat_sq_m3v8 (Pbox k 1) (U := (2 : ℚ)) (by norm_num)
      (by interval_cases k <;> decide +kernel)
    dsimp only [TC]
    norm_num at h ⊢
    exact h
  · have h := norm_ge_of_rat_sq_m3v8 (Pbox 5 1) (L := (5 / 6 : ℚ)) (by norm_num)
      (by decide +kernel)
    dsimp only [TC]
    norm_num at h ⊢
    exact h
  · have h := norm_le_of_rat_sq_m3v8 (Pbox 5 2) (U := (1 : ℚ)) (by norm_num)
      (by decide +kernel)
    dsimp only [TC]
    norm_num at h ⊢
    exact h
  · have h := norm_le_of_rat_sq_m3v8 (Pbox 5 3) (U := (2 : ℚ)) (by norm_num)
      (by decide +kernel)
    dsimp only [TC]
    norm_num at h ⊢
    exact h


private theorem table_data_17_m3v8 :
  ∃ (B : ℕ → ℚ × ℚ) (LC : ℕ → ℚ),
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
    let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2)
    let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gscale := fun (c : ℚ) (z : ℚ × ℚ) => (c*z.1, c*z.2)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let ginv := fun z : ℚ × ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2))
    let t : ℚ := 39131 / 100000
    let s : ℚ × ℚ := (1 / 2, t)
    let rootBox : ℚ × ℚ := (92387953 / 100000000, 15307337 / 40000000)
    let powBox : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let e : ℕ → ℕ := fun a => match a with
      | 1 => 0
      | 2 => 14
      | 3 => 1
      | 4 => 12
      | 5 => 5
      | 6 => 15
      | 7 => 11
      | 8 => 10
      | 9 => 2
      | 10 => 3
      | 11 => 7
      | 12 => 13
      | 13 => 4
      | 14 => 9
      | 15 => 6
      | _ => 8
    let chiBox : ℕ → ℕ → ℚ × ℚ := fun k a => powBox rootBox ((k * e a) % 16)
    let M : ℕ → ℕ := fun a => 17*2 + a
    let inv : ℚ × ℚ := ginv (gsub s (1, 0))
    let Rc : ℕ → ℕ → ℚ × ℚ := fun a r =>
      let A : ℚ := (M a : ℚ)/(17 : ℚ)
      let Bc : ℚ := (17 : ℚ)/(12 * (M a : ℚ))
      match r with
      | 0 => gadd (gadd (gscale A inv) ((1/2, 0) : ℚ×ℚ)) (gscale Bc s)
      | 1 => gadd (gscale (-A) (gmul inv inv)) ((Bc, 0) : ℚ×ℚ)
      | 2 => gscale (2*A) (gpow inv 3)
      | _ => gscale (-6*A) (gpow inv 4)
    let Tpair : ℕ → ℕ → ℚ × ℚ := fun j a =>
      gadd ((Finset.range 2).sum (fun n => gscale ((-(LC (17*n+a)))^j) (B (17*n+a))))
        (gmul (B (M a)) ((Finset.range (j+1)).sum
          (fun r => gscale ((Nat.choose j r : ℚ) * ((-(LC (M a)))^(j-r))) (Rc a r))))
    let Pbox : ℕ → ℕ → ℚ × ℚ := fun k j =>
      (Finset.Icc 1 16).sum (fun a => gmul (chiBox k a) (Tpair j a))
    (∀ m : ℕ, 1 ≤ m → m ≤ 64 →
      ‖((m:ℂ))^(-(((1/2:ℝ):ℂ) + (t:ℂ) * Complex.I)) - TC (B m)‖ ≤ 1 / 50000) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ 64 → |Real.log m - (LC m:ℝ)| ≤ 1 / 100000) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ 64 → |Real.log m| ≤ 6) ∧
    (∀ k, 1 ≤ k → k ≤ 15 → k ≠ 11 → (9/20 : ℝ) ≤ ‖TC (Pbox k 0)‖) ∧
    (∀ k, 1 ≤ k → k ≤ 15 → ‖TC (Pbox k 1)‖ ≤ 2) ∧
    (5/6 : ℝ) ≤ ‖TC (Pbox 11 1)‖ ∧
    ‖TC (Pbox 11 2)‖ ≤ 1 ∧
    ‖TC (Pbox 11 3)‖ ≤ 2 := by
  let B : ℕ → ℚ × ℚ := fun n => match n with
      | 1 => ((1 : ℚ), (0 : ℚ))
      | 2 => ((681255167 : ℚ) / 1000000000, (-189449339 : ℚ) / 1000000000)
      | 3 => ((104963197 : ℚ) / 200000000, (-120313431 : ℚ) / 500000000)
      | 4 => ((42821769 : ℚ) / 100000000, (-258126771 : ℚ) / 1000000000)
      | 5 => ((72283261 : ℚ) / 200000000, (-263397267 : ℚ) / 1000000000)
      | 6 => ((31194711 : ℚ) / 100000000, (-16459651 : ℚ) / 62500000)
      | 7 => ((6839581 : ℚ) / 25000000, (-3259823 : ℚ) / 12500000)
      | 8 => ((12141183 : ℚ) / 50000000, (-128487919 : ℚ) / 500000000)
      | 9 => ((217530611 : ℚ) / 1000000000, (-63142431 : ℚ) / 250000000)
      | 10 => ((196316357 : ℚ) / 1000000000, (-61977729 : ℚ) / 250000000)
      | 11 => ((178236421 : ℚ) / 1000000000, (-243188827 : ℚ) / 1000000000)
      | 12 => ((40655831 : ℚ) / 250000000, (-11925491 : ℚ) / 50000000)
      | 13 => ((148990559 : ℚ) / 1000000000, (-233933399 : ℚ) / 1000000000)
      | 14 => ((136974337 : ℚ) / 1000000000, (-229491943 : ℚ) / 1000000000)
      | 15 => ((126296637 : ℚ) / 1000000000, (-225201639 : ℚ) / 1000000000)
      | 16 => ((116741013 : ℚ) / 1000000000, (-8842759 : ℚ) / 40000000)
      | 17 => ((108136191 : ℚ) / 1000000000, (-217094571 : ℚ) / 1000000000)
      | 18 => ((10034473 : ℚ) / 100000000, (-13329721 : ℚ) / 62500000)
      | 19 => ((93254919 : ℚ) / 1000000000, (-52401731 : ℚ) / 250000000)
      | 20 => ((43387503 : ℚ) / 500000000, (-25760333 : ℚ) / 125000000)
      | 21 => ((8082881 : ℚ) / 100000000, (-5067403 : ℚ) / 25000000)
      | 22 => ((75352551 : ℚ) / 1000000000, (-199440487 : ℚ) / 1000000000)
      | 23 => ((35146189 : ℚ) / 500000000, (-7852359 : ℚ) / 40000000)
      | 24 => ((65602479 : ℚ) / 1000000000, (-193294993 : ℚ) / 1000000000)
      | 25 => ((30621823 : ℚ) / 500000000, (-95196099 : ℚ) / 500000000)
      | 26 => ((28591043 : ℚ) / 500000000, (-187594567 : ℚ) / 1000000000)
      | 27 => ((13347127 : ℚ) / 250000000, (-184896399 : ℚ) / 1000000000)
      | 28 => ((24918699 : ℚ) / 500000000, (-11393271 : ℚ) / 62500000)
      | 29 => ((11626607 : ℚ) / 250000000, (-44944331 : ℚ) / 250000000)
      | 30 => ((21687979 : ℚ) / 500000000, (-35469331 : ℚ) / 200000000)
      | 31 => ((4042863 : ℚ) / 100000000, (-174995913 : ℚ) / 1000000000)
      | 32 => ((4706133 : ℚ) / 125000000, (-21590119 : ℚ) / 125000000)
      | 33 => ((17511787 : ℚ) / 500000000, (-170517911 : ℚ) / 1000000000)
      | 34 => ((3253993 : ℚ) / 100000000, (-168383189 : ℚ) / 1000000000)
      | 35 => ((1207487 : ℚ) / 40000000, (-16631339 : ℚ) / 100000000)
      | 36 => ((13977731 : ℚ) / 500000000, (-32861071 : ℚ) / 200000000)
      | 37 => ((25835917 : ℚ) / 1000000000, (-32471227 : ℚ) / 200000000)
      | 38 => ((4764103 : ℚ) / 200000000, (-20057867 : ℚ) / 125000000)
      | 39 => ((1095099 : ℚ) / 50000000, (-79311587 : ℚ) / 500000000)
      | 40 => ((20073707 : ℚ) / 1000000000, (-156834401 : ℚ) / 1000000000)
      | 41 => ((9164841 : ℚ) / 500000000, (-77547163 : ℚ) / 500000000)
      | 42 => ((2083051 : ℚ) / 125000000, (-38350199 : ℚ) / 250000000)
      | 43 => ((15072863 : ℚ) / 1000000000, (-75875897 : ℚ) / 500000000)
      | 44 => ((3387613 : ℚ) / 250000000, (-75072701 : ℚ) / 500000000)
      | 45 => ((755809 : ℚ) / 62500000, (-74289917 : ℚ) / 500000000)
      | 46 => ((5348223 : ℚ) / 500000000, (-735267 : ℚ) / 5000000)
      | 47 => ((4678687 : ℚ) / 500000000, (-18195561 : ℚ) / 125000000)
      | 48 => ((1009053 : ℚ) / 125000000, (-36027901 : ℚ) / 250000000)
      | 49 => ((6838539 : ℚ) / 1000000000, (-142693319 : ℚ) / 1000000000)
      | 50 => ((70661 : ℚ) / 12500000, (-35327071 : ℚ) / 250000000)
      | 51 => ((2256411 : ℚ) / 500000000, (-139955223 : ℚ) / 1000000000)
      | 52 => ((3415929 : ℚ) / 1000000000, (-69316463 : ℚ) / 500000000)
      | 53 => ((589981 : ℚ) / 250000000, (-68670121 : ℚ) / 500000000)
      | 54 => ((13427 : ℚ) / 10000000, (-27215219 : ℚ) / 200000000)
      | 55 => ((362279 : ℚ) / 1000000000, (-134839437 : ℚ) / 1000000000)
      | 56 => ((-583173 : ℚ) / 1000000000, (-16703663 : ℚ) / 125000000)
      | 57 => ((-1495381 : ℚ) / 1000000000, (-33111187 : ℚ) / 250000000)
      | 58 => ((-2375949 : ℚ) / 1000000000, (-13128489 : ℚ) / 100000000)
      | 59 => ((-1613193 : ℚ) / 500000000, (-130148879 : ℚ) / 1000000000)
      | 60 => ((-2024057 : ℚ) / 500000000, (-129035919 : ℚ) / 1000000000)
      | 61 => ((-4842449 : ℚ) / 1000000000, (-7996577 : ℚ) / 62500000)
      | 62 => ((-2805323 : ℚ) / 500000000, (-12687609 : ℚ) / 100000000)
      | 63 => ((-6353877 : ℚ) / 1000000000, (-125827793 : ℚ) / 1000000000)
      | 64 => ((-7073247 : ℚ) / 1000000000, (-4991987 : ℚ) / 40000000)
      | _ => (0, 0)
  let LC : ℕ → ℚ := fun n => match n with
      | 1 => (0 : ℚ) / 1
      | 2 => (34657359 : ℚ) / 50000000
      | 3 => (1098612287 : ℚ) / 1000000000
      | 4 => (34657359 : ℚ) / 25000000
      | 5 => (160943791 : ℚ) / 100000000
      | 6 => (1791759467 : ℚ) / 1000000000
      | 7 => (1945910147 : ℚ) / 1000000000
      | 8 => (103972077 : ℚ) / 50000000
      | 9 => (87888983 : ℚ) / 40000000
      | 10 => (230258509 : ℚ) / 100000000
      | 11 => (239789527 : ℚ) / 100000000
      | 12 => (2484906647 : ℚ) / 1000000000
      | 13 => (512989871 : ℚ) / 200000000
      | 14 => (2639057327 : ℚ) / 1000000000
      | 15 => (1354025099 : ℚ) / 500000000
      | 16 => (34657359 : ℚ) / 12500000
      | 17 => (2833213341 : ℚ) / 1000000000
      | 18 => (578074351 : ℚ) / 200000000
      | 19 => (46006859 : ℚ) / 15625000
      | 20 => (299573227 : ℚ) / 100000000
      | 21 => (1522261217 : ℚ) / 500000000
      | 22 => (61820849 : ℚ) / 20000000
      | 23 => (3135494213 : ℚ) / 1000000000
      | 24 => (3178053827 : ℚ) / 1000000000
      | 25 => (1609437911 : ℚ) / 500000000
      | 26 => (651619307 : ℚ) / 200000000
      | 27 => (3295836863 : ℚ) / 1000000000
      | 28 => (3332204507 : ℚ) / 1000000000
      | 29 => (3367295827 : ℚ) / 1000000000
      | 30 => (1700598689 : ℚ) / 500000000
      | 31 => (3433987201 : ℚ) / 1000000000
      | 32 => (34657359 : ℚ) / 10000000
      | 33 => (1748253779 : ℚ) / 500000000
      | 34 => (3526360521 : ℚ) / 1000000000
      | 35 => (1777674029 : ℚ) / 500000000
      | 36 => (716703787 : ℚ) / 200000000
      | 37 => (3610917909 : ℚ) / 1000000000
      | 38 => (909396539 : ℚ) / 250000000
      | 39 => (1831780821 : ℚ) / 500000000
      | 40 => (73777589 : ℚ) / 20000000
      | 41 => (3713572063 : ℚ) / 1000000000
      | 42 => (1868834807 : ℚ) / 500000000
      | 43 => (235075007 : ℚ) / 62500000
      | 44 => (378418963 : ℚ) / 100000000
      | 45 => (1903331243 : ℚ) / 500000000
      | 46 => (3828641393 : ℚ) / 1000000000
      | 47 => (1925073799 : ℚ) / 500000000
      | 48 => (3871201007 : ℚ) / 1000000000
      | 49 => (1945910147 : ℚ) / 500000000
      | 50 => (1956011501 : ℚ) / 500000000
      | 51 => (3931825629 : ℚ) / 1000000000
      | 52 => (790248743 : ℚ) / 200000000
      | 53 => (397029191 : ℚ) / 100000000
      | 54 => (3988984043 : ℚ) / 1000000000
      | 55 => (4007333181 : ℚ) / 1000000000
      | 56 => (4025351687 : ℚ) / 1000000000
      | 57 => (15793169 : ℚ) / 3906250
      | 58 => (4060443007 : ℚ) / 1000000000
      | 59 => (25484609 : ℚ) / 6250000
      | 60 => (2047172279 : ℚ) / 500000000
      | 61 => (205543693 : ℚ) / 50000000
      | 62 => (4127134381 : ℚ) / 1000000000
      | 63 => (4143134723 : ℚ) / 1000000000
      | 64 => (103972077 : ℚ) / 25000000
      | _ => 0
  refine ⟨B, LC, ?_⟩
  intro TC gadd gsub gmul gscale gpow ginv t s rootBox powBox e chiBox M inv Rc Tpair Pbox
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm1 hm64
    rcases eq_or_lt_of_le hm1 with rfl | hmgt
    · simp [TC, B]
    · have hm2 : 2 ≤ m := by omega
      have h := base_chain_approx32_z4q7 m hm2 hm64 (1/2) (39131/100000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (B m)
        (by interval_cases m <;> decide +kernel)
      simpa [TC, t] using h
  · intro m hm1 hm64
    rcases eq_or_lt_of_le hm1 with rfl | hmgt
    · simp [LC]
    · have hm2 : 2 ≤ m := by omega
      have h := log_series_error_z4q7 (n := m) (by omega) (by omega)
      have heq : (let b := Nat.clog 2 m
        let x : ℚ := 1 - (m : ℚ) / 2^b
        let u : ℚ := b * (69314718 / 100000000 : ℚ) -
          ∑ j ∈ Finset.range 30, x ^ (j + 1) / (j + 1)
        let l : ℚ := (⌊(10:ℚ)^9 * u⌋ : ℚ) / 10^9
        l) = LC m := by
        interval_cases m <;> decide +kernel
      dsimp only at h
      dsimp only at heq
      rw [heq] at h
      linarith
  · intro m hm1 hm64
    exact log_le_six_nat_m3v8 hm1 hm64
  · intro k hk1 hk11 hk5
    have h := norm_ge_of_rat_sq_m3v8 (Pbox k 0) (L := (9 / 20 : ℚ)) (by norm_num)
      (by interval_cases k <;> first | (exfalso; exact hk5 rfl) | decide +kernel)
    dsimp only [TC]
    norm_num at h ⊢
    exact h
  · intro k hk1 hk11
    have h := norm_le_of_rat_sq_m3v8 (Pbox k 1) (U := (2 : ℚ)) (by norm_num)
      (by interval_cases k <;> decide +kernel)
    dsimp only [TC]
    norm_num at h ⊢
    exact h
  · have h := norm_ge_of_rat_sq_m3v8 (Pbox 11 1) (L := (5 / 6 : ℚ)) (by norm_num)
      (by decide +kernel)
    dsimp only [TC]
    norm_num at h ⊢
    exact h
  · have h := norm_le_of_rat_sq_m3v8 (Pbox 11 2) (U := (1 : ℚ)) (by norm_num)
      (by decide +kernel)
    dsimp only [TC]
    norm_num at h ⊢
    exact h
  · have h := norm_le_of_rat_sq_m3v8 (Pbox 11 3) (U := (2 : ℚ)) (by norm_num)
      (by decide +kernel)
    dsimp only [TC]
    norm_num at h ⊢
    exact h


/-! ### Assembly helpers for the two simplicity leaves (tag `m3v8`) -/

private lemma q_log_lower_m3v8 {q : ℕ} (hq : q = 13 ∨ q = 17) :
    (248 / 100 : ℝ) ≤ Real.log q := by
  have hq12 : (12 : ℝ) ≤ q := by
    rcases hq with h | h <;> rw [h] <;> norm_num
  have hlog12 : Real.log (12 : ℝ) = Real.log 3 + 2 * Real.log 2 := by
    have h12 : (12 : ℝ) = 3 * (2 ^ 2) := by norm_num
    rw [h12, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hlog12ge : (248 / 100 : ℝ) ≤ Real.log 12 := by
    nlinarith [Real.log_three_gt_d9, Real.log_two_gt_d9]
  have hmono := Real.log_le_log (by norm_num : (0 : ℝ) < 12) hq12
  linarith

private lemma three_le_rpow_q_m3v8 {q : ℕ} (hq : q = 13 ∨ q = 17) :
    (3 : ℝ) ≤ (q : ℝ) ^ (49 / 100 : ℝ) := by
  have hlogq := q_log_lower_m3v8 hq
  have hqpos : (0 : ℝ) < q := by
    rcases hq with h | h <;> rw [h] <;> norm_num
  have hlog3 : Real.log 3 ≤ (49 / 100) * Real.log q := by
    have hu : Real.log 3 < 11 / 10 := by linarith [Real.log_three_lt_d9]
    nlinarith
  exact (Real.le_rpow_iff_log_le (by norm_num : (0 : ℝ) < 3) hqpos).2 hlog3

private lemma two_le_rpow_q_m3v8 {q : ℕ} (hq : q = 13 ∨ q = 17) :
    (2 : ℝ) ≤ (q : ℝ) ^ (3 / 10 : ℝ) := by
  have hlogq := q_log_lower_m3v8 hq
  have hqpos : (0 : ℝ) < q := by
    rcases hq with h | h <;> rw [h] <;> norm_num
  have hlog2 : Real.log 2 ≤ (3 / 10) * Real.log q := by
    have hu : Real.log 2 < 694 / 1000 := by linarith [Real.log_two_lt_d9]
    nlinarith
  exact (Real.le_rpow_iff_log_le (by norm_num : (0 : ℝ) < 2) hqpos).2 hlog2

private lemma rpow_neg_le_third_m3v8 {q : ℕ} (hq : q = 13 ∨ q = 17) {σ : ℝ}
    (hσ : 49 / 100 ≤ σ) : (q : ℝ) ^ (-σ) ≤ 1 / 3 := by
  have hqpos : (0 : ℝ) < q := by
    rcases hq with h | h <;> rw [h] <;> norm_num
  have hq1 : (1 : ℝ) ≤ q := by
    have hq1n : (1 : ℕ) ≤ q := by rcases hq with h | h <;> omega
    exact_mod_cast hq1n
  have hbase : (3 : ℝ) ≤ (q : ℝ) ^ σ :=
    (three_le_rpow_q_m3v8 hq).trans (Real.rpow_le_rpow_of_exponent_le hq1 hσ)
  have hposσ : 0 < (q : ℝ) ^ σ := Real.rpow_pos_of_pos hqpos σ
  have hinv := (inv_le_inv₀ hposσ (by norm_num : (0 : ℝ) < 3)).2 hbase
  rw [Real.rpow_neg hqpos.le σ, one_div]
  simpa using hinv

private lemma rpow_neg_le_half_m3v8 {q : ℕ} (hq : q = 13 ∨ q = 17) {σ : ℝ}
    (hσ : 3 / 10 ≤ σ) : (q : ℝ) ^ (-σ) ≤ 1 / 2 := by
  have hqpos : (0 : ℝ) < q := by
    rcases hq with h | h <;> rw [h] <;> norm_num
  have hq1 : (1 : ℝ) ≤ q := by
    have hq1n : (1 : ℕ) ≤ q := by rcases hq with h | h <;> omega
    exact_mod_cast hq1n
  have hbase : (2 : ℝ) ≤ (q : ℝ) ^ σ :=
    (two_le_rpow_q_m3v8 hq).trans (Real.rpow_le_rpow_of_exponent_le hq1 hσ)
  have hposσ : 0 < (q : ℝ) ^ σ := Real.rpow_pos_of_pos hqpos σ
  have hinv := (inv_le_inv₀ hposσ (by norm_num : (0 : ℝ) < 2)).2 hbase
  rw [Real.rpow_neg hqpos.le σ, one_div]
  simpa using hinv

private lemma rpow_neg_le_quarter_seventeen_m3v8 : (17 : ℝ) ^ (-((1 / 2 : ℝ))) ≤ 1 / 4 := by
  have h17pos : (0 : ℝ) < 17 := by norm_num
  rw [Real.rpow_neg h17pos.le]
  rw [show (17 : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt 17 from (Real.sqrt_eq_rpow 17).symm]
  have hsq : (4 : ℝ) ≤ Real.sqrt 17 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hpos : 0 < Real.sqrt 17 := Real.sqrt_pos.mpr h17pos
  have hinv := (inv_le_inv₀ hpos (by norm_num : (0 : ℝ) < 4)).2 hsq
  simpa [one_div] using hinv

private lemma TC_powBox_m3v8 (z : ℚ × ℚ) (n : ℕ) :
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let powBox : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    TC (powBox z n) = (TC z)^n := by
  intro TC gmul powBox
  induction n with
  | zero => dsimp only [powBox, TC]; norm_num
  | succ n ih =>
      have hstep : powBox z (n + 1) = gmul z (powBox z n) := rfl
      have hmul : TC (gmul z (powBox z n)) = TC z * TC (powBox z n) := by
        simpa only [TC, gmul] using pair_mul_toC_z4q7 z (powBox z n)
      rw [hstep, hmul, ih, pow_succ]
      ring

private lemma chi_pow_box_error_m3v8 {z w : ℂ} {n : ℕ} (hn : n ≤ 16)
    (hz : ‖z‖ = 1) (hw : ‖w‖ ≤ 1 + 1 / 100000)
    (hδ : ‖z - w‖ ≤ 1 / 10000000) :
    ‖z ^ n - w ^ n‖ ≤ 1 / 500000 := by
  have h := norm_pow_sub_pow_le_bound_m3v8 z w n (by norm_num : (0 : ℝ) ≤ 1 / 100000)
    (by rw [hz]; norm_num) hw
  have hprod : (n : ℝ) * (1 + 1 / 100000) ^ n * ‖z - w‖ ≤
      (16 : ℝ) * (1 + 1 / 100000) ^ 16 * (1 / 10000000) := by
    have hnR : (n : ℝ) ≤ 16 := by exact_mod_cast hn
    have hpow_le : (1 + 1 / 100000 : ℝ) ^ n ≤ (1 + 1 / 100000) ^ 16 := by
      exact pow_le_pow_right₀ (by norm_num) hn
    have hb1 : (0 : ℝ) ≤ (1 + 1 / 100000 : ℝ) ^ 16 := by positivity
    have h1 : (n : ℝ) * (1 + 1 / 100000) ^ n ≤
        (16 : ℝ) * (1 + 1 / 100000) ^ 16 := by
      exact mul_le_mul hnR hpow_le (by positivity) (by positivity)
    exact mul_le_mul h1 hδ (norm_nonneg _) (by positivity)
  refine h.trans ?_
  refine hprod.trans ?_
  norm_num

private lemma complex_R_bounds_m3v8 (A B s : ℂ) (hA : ‖A‖ ≤ 4) (hB : ‖B‖ ≤ 1 / 20)
    (hs : ‖s‖ ≤ 3 / 2) (hinv : ‖(s - 1)⁻¹‖ ≤ 2) :
    ‖A * (s - 1)⁻¹ + 1 / 2 + B * s‖ ≤ 10 ∧
      ‖-A * ((s - 1) ^ 2)⁻¹ + B‖ ≤ 17 ∧
      ‖2 * A * ((s - 1) ^ 3)⁻¹‖ ≤ 64 ∧
      ‖-6 * A * ((s - 1) ^ 4)⁻¹‖ ≤ 400 := by
  have hinv2 : ‖((s - 1) ^ 2)⁻¹‖ ≤ 4 := by
    rw [← inv_pow, norm_pow]
    have h2 : ‖(s - 1)⁻¹‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg (s - 1)⁻¹, hinv]
    simpa using h2
  have hinv3 : ‖((s - 1) ^ 3)⁻¹‖ ≤ 8 := by
    rw [← inv_pow, norm_pow]
    have h2 : ‖(s - 1)⁻¹‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg (s - 1)⁻¹, hinv]
    have h3 : ‖(s - 1)⁻¹‖ ^ 3 = ‖(s - 1)⁻¹‖ ^ 2 * ‖(s - 1)⁻¹‖ := by ring
    rw [h3]; nlinarith [norm_nonneg (s - 1)⁻¹, hinv]
  have hinv4 : ‖((s - 1) ^ 4)⁻¹‖ ≤ 16 := by
    rw [← inv_pow, norm_pow]
    have h2 : ‖(s - 1)⁻¹‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg (s - 1)⁻¹, hinv]
    have h4 : ‖(s - 1)⁻¹‖ ^ 4 = ‖(s - 1)⁻¹‖ ^ 2 * ‖(s - 1)⁻¹‖ ^ 2 := by ring
    rw [h4]; nlinarith [pow_nonneg (norm_nonneg (s - 1)⁻¹) 2]
  have hinv' : ‖(s - 1)⁻¹‖ ≤ 2 := hinv
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : ‖A * (s - 1)⁻¹‖ ≤ 8 := by
      rw [norm_mul]; nlinarith [norm_nonneg A, norm_nonneg (s - 1)⁻¹, hA, hinv']
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have h3 : ‖B * s‖ ≤ (1 / 20) * (3 / 2) := by
      rw [norm_mul]; nlinarith [norm_nonneg B, norm_nonneg s, hB, hs]
    have htri1 : ‖A * (s - 1)⁻¹ + 1 / 2‖ ≤ ‖A * (s - 1)⁻¹‖ + ‖(1 / 2 : ℂ)‖ :=
      norm_add_le _ _
    have htri2 : ‖A * (s - 1)⁻¹ + 1 / 2 + B * s‖ ≤
        ‖A * (s - 1)⁻¹ + 1 / 2‖ + ‖B * s‖ := norm_add_le _ _
    nlinarith
  · have h1 : ‖A * ((s - 1) ^ 2)⁻¹‖ ≤ 16 := by
      rw [norm_mul]; nlinarith [norm_nonneg A, norm_nonneg (((s - 1) ^ 2)⁻¹), hA, hinv2]
    have htri : ‖-A * ((s - 1) ^ 2)⁻¹ + B‖ = ‖-(A * ((s - 1) ^ 2)⁻¹) + B‖ := by ring_nf
    rw [htri]
    calc ‖-(A * ((s - 1) ^ 2)⁻¹) + B‖ ≤ ‖-(A * ((s - 1) ^ 2)⁻¹)‖ + ‖B‖ := norm_add_le _ _
      _ = ‖A * ((s - 1) ^ 2)⁻¹‖ + ‖B‖ := by rw [norm_neg]
      _ ≤ 16 + 1 / 20 := by nlinarith
      _ ≤ 17 := by norm_num
  · calc ‖2 * A * ((s - 1) ^ 3)⁻¹‖ = ‖2 * (A * ((s - 1) ^ 3)⁻¹)‖ := by ring_nf
      _ = ‖(2 : ℂ)‖ * ‖A * ((s - 1) ^ 3)⁻¹‖ := norm_mul _ _
      _ = 2 * ‖A * ((s - 1) ^ 3)⁻¹‖ := by norm_num
      _ ≤ 2 * (4 * 8) := by
        have h1 : ‖A * ((s - 1) ^ 3)⁻¹‖ ≤ 32 := by
          rw [norm_mul]; nlinarith [norm_nonneg A, norm_nonneg (((s - 1) ^ 3)⁻¹), hA, hinv3]
        nlinarith
      _ ≤ 64 := by norm_num
  · calc ‖-6 * A * ((s - 1) ^ 4)⁻¹‖ = ‖-6 * (A * ((s - 1) ^ 4)⁻¹)‖ := by ring_nf
      _ = ‖(-6 : ℂ)‖ * ‖A * ((s - 1) ^ 4)⁻¹‖ := norm_mul _ _
      _ = 6 * ‖A * ((s - 1) ^ 4)⁻¹‖ := by norm_num
      _ ≤ 6 * (4 * 16) := by
        have h1 : ‖A * ((s - 1) ^ 4)⁻¹‖ ≤ 64 := by
          rw [norm_mul]; nlinarith [norm_nonneg A, norm_nonneg (((s - 1) ^ 4)⁻¹), hA, hinv4]
        nlinarith
      _ ≤ 400 := by norm_num

private lemma Rc_norm_bounds_m3v8 (q N a : ℕ) (hq : 0 < q) (t : ℚ)
    (hqlo : 13 ≤ q) (hqhi : q ≤ 17) (hMlo : 35 ≤ q*N+a) (hA4 : q*N+a ≤ 4*q)
    (ht : |(t : ℝ)| ≤ 1) :
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
    let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2)
    let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gscale := fun (c : ℚ) (z : ℚ × ℚ) => (c*z.1, c*z.2)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let ginv := fun z : ℚ × ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2))
    let s : ℚ × ℚ := (1 / 2, t)
    let M := q*N + a
    let inv := ginv (gsub s (1, 0))
    let A : ℚ := (M : ℚ)/(q : ℚ)
    let Bc : ℚ := (q : ℚ)/(12 * (M : ℚ))
    let Rc : ℕ → ℚ × ℚ := fun r =>
      match r with
      | 0 => gadd (gadd (gscale A inv) ((1/2, 0) : ℚ×ℚ)) (gscale Bc s)
      | 1 => gadd (gscale (-A) (gmul inv inv)) ((Bc, 0) : ℚ×ℚ)
      | 2 => gscale (2*A) (gpow inv 3)
      | _ => gscale (-6*A) (gpow inv 4)
    ‖TC (Rc 0)‖ ≤ 10 ∧ ‖TC (Rc 1)‖ ≤ 17 ∧ ‖TC (Rc 2)‖ ≤ 64 ∧ ‖TC (Rc 3)‖ ≤ 400 := by
  intro TC gadd gsub gmul gscale gpow ginv s M inv A Bc Rc
  let s0 : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  let A_C : ℂ := ((M : ℕ) : ℂ) / (q : ℂ)
  let B_C : ℂ := (q : ℂ) / (12 * ((M : ℕ) : ℂ))
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hs0norm : ‖s0‖ ≤ 3 / 2 := by
    have h := Complex.norm_le_abs_re_add_abs_im s0
    have hre : s0.re = 1 / 2 := by simp [s0]
    have him : s0.im = (t : ℝ) := by simp [s0]
    rw [hre, him] at h
    have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rw [hhalf] at h
    linarith
  have hs0sub : (1 / 2 : ℝ) ≤ ‖s0 - 1‖ := by
    have h := Complex.abs_re_le_norm (s0 - 1)
    have hre : (s0 - 1).re = -(1 / 2 : ℝ) := by simp [s0] <;> norm_num
    rw [hre] at h
    have habs : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rw [habs] at h
    exact h
  have hs0pos : 0 < ‖s0 - 1‖ := by linarith
  have hinv : ‖(s0 - 1)⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    have hinvle := (inv_le_inv₀ hs0pos (by norm_num : (0 : ℝ) < 1 / 2)).2 hs0sub
    norm_num at hinvle ⊢
    exact hinvle
  have hA : ‖A_C‖ ≤ 4 := by
    have hval : ‖A_C‖ = ((M : ℕ) : ℝ) / (q : ℝ) := by
      dsimp only [A_C]
      rw [norm_div]
      simp
    rw [hval]
    rw [div_le_iff₀ hqR]
    have hM4 : ((M : ℕ) : ℝ) ≤ 4 * (q : ℝ) := by exact_mod_cast hA4
    linarith
  have hB : ‖B_C‖ ≤ 1 / 20 := by
    have hval : ‖B_C‖ = (q : ℝ) / (12 * ((M : ℕ) : ℝ)) := by
      dsimp only [B_C]
      rw [norm_div]
      have h1 : ‖(q : ℂ)‖ = (q : ℝ) := by simp
      have h2 : ‖(12 : ℂ) * ((M : ℕ) : ℂ)‖ = 12 * ((M : ℕ) : ℝ) := by
        rw [norm_mul]
        have hMnorm : ‖((M : ℕ) : ℂ)‖ = (M : ℝ) := by simp
        have h12norm : ‖(12 : ℂ)‖ = (12 : ℝ) := by norm_num
        rw [hMnorm, h12norm]
      rw [h1, h2]
    rw [hval, div_le_iff₀ (by positivity)]
    have hM35 : (35 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMlo
    have hq17 : (q : ℝ) ≤ 17 := by exact_mod_cast hqhi
    nlinarith
  have hx : ((((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [s0] at hre <;> norm_num at hre
  have hspec0 := Rc_spec_m3v8 q N a 0 hq t (by simpa [s0] using hx) (by norm_num)
  have hspec1 := Rc_spec_m3v8 q N a 1 hq t (by simpa [s0] using hx) (by norm_num)
  have hspec2 := Rc_spec_m3v8 q N a 2 hq t (by simpa [s0] using hx) (by norm_num)
  have hspec3 := Rc_spec_m3v8 q N a 3 hq t (by simpa [s0] using hx) (by norm_num)
  have heq0 : TC (Rc 0) = A_C * (s0 - 1)⁻¹ + 1 / 2 + B_C * s0 := by
    simpa [TC, gadd, gsub, gmul, gscale, gpow, ginv, s, M, inv, A, Bc, Rc, s0, A_C, B_C]
      using hspec0
  have heq1 : TC (Rc 1) = -A_C * ((s0 - 1) ^ 2)⁻¹ + B_C := by
    simpa [TC, gadd, gsub, gmul, gscale, gpow, ginv, s, M, inv, A, Bc, Rc, s0, A_C, B_C]
      using hspec1
  have heq2 : TC (Rc 2) = 2 * A_C * ((s0 - 1) ^ 3)⁻¹ := by
    simpa [TC, gadd, gsub, gmul, gscale, gpow, ginv, s, M, inv, A, Bc, Rc, s0, A_C, B_C]
      using hspec2
  have heq3 : TC (Rc 3) = -6 * A_C * ((s0 - 1) ^ 4)⁻¹ := by
    simpa [TC, gadd, gsub, gmul, gscale, gpow, ginv, s, M, inv, A, Bc, Rc, s0, A_C, B_C]
      using hspec3
  have hc := complex_R_bounds_m3v8 A_C B_C s0 hA hB hs0norm hinv
  rw [heq0, heq1, heq2, heq3]
  exact hc


private lemma rpow_neg_three_half_le_m3v8 {x C : ℝ} (hx : 0 < x) (hC : 0 < C)
    (h : 1 ≤ C ^ 2 * x ^ 3) : x ^ (-(3 / 2 : ℝ)) ≤ C := by
  have hLR : 0 ≤ x ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hx.le _
  have hL2 : (x ^ (-(3 / 2 : ℝ))) ^ 2 = ((x ^ 3)⁻¹) := by
    rw [← Real.rpow_mul_natCast hx.le (-(3 / 2 : ℝ)) 2]
    have hexp : (-(3 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -(3 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg hx.le]
    have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [h3, Real.rpow_natCast]
  have hx3pos : 0 < x ^ 3 := by positivity
  have hinv : ((x ^ 3)⁻¹) ≤ C ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ hx3pos]
    nlinarith
  have hsq : (x ^ (-(3 / 2 : ℝ))) ^ 2 ≤ C ^ 2 := by rw [hL2]; exact hinv
  have hs := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq hLR, Real.sqrt_sq hC.le] at hs
  exact hs

private lemma sum_S13_m3v8 :
    (∑ a ∈ Finset.Icc 1 12, ((3:ℝ) + ((a:ℕ):ℝ)/13) ^ (-(3 / 2 : ℝ))) ≤ (1854 / 1000 : ℝ) := by
  let c : ℕ → ℚ := fun a => match a with
    | 1 => (1853 : ℚ) / 10000
    | 2 => (1786 : ℚ) / 10000
    | 3 => (1723 : ℚ) / 10000
    | 4 => (1663 : ℚ) / 10000
    | 5 => (1606 : ℚ) / 10000
    | 6 => (1553 : ℚ) / 10000
    | 7 => (1503 : ℚ) / 10000
    | 8 => (1455 : ℚ) / 10000
    | 9 => (1410 : ℚ) / 10000
    | 10 => (1367 : ℚ) / 10000
    | 11 => (1326 : ℚ) / 10000
    | _ => (1287 : ℚ) / 10000
  have hterm : ∀ a ∈ Finset.Icc 1 12,
      ((3:ℝ) + ((a:ℕ):ℝ)/13) ^ (-(3 / 2 : ℝ)) ≤ (c a : ℝ) := by
    intro a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have ha2 := (Finset.mem_Icc.mp ha).2
    interval_cases a <;> dsimp only [c] <;>
      (apply rpow_neg_three_half_le_m3v8 <;> norm_num)
  calc (∑ a ∈ Finset.Icc 1 12, ((3:ℝ) + ((a:ℕ):ℝ)/13) ^ (-(3 / 2 : ℝ)))
      ≤ ∑ a ∈ Finset.Icc 1 12, (c a : ℝ) := Finset.sum_le_sum hterm
    _ ≤ (1854 / 1000 : ℝ) := by
        push_cast
        norm_num [Finset.sum_Icc_succ_top, c]

private lemma sum_S17_m3v8 :
    (∑ a ∈ Finset.Icc 1 16, ((2:ℝ) + ((a:ℕ):ℝ)/17) ^ (-(3 / 2 : ℝ))) ≤ (4141 / 1000 : ℝ) := by
  let c : ℕ → ℚ := fun a => match a with
    | 1 => (3386 : ℚ) / 10000
    | 2 => (3246 : ℚ) / 10000
    | 3 => (3115 : ℚ) / 10000
    | 4 => (2993 : ℚ) / 10000
    | 5 => (2878 : ℚ) / 10000
    | 6 => (2771 : ℚ) / 10000
    | 7 => (2670 : ℚ) / 10000
    | 8 => (2576 : ℚ) / 10000
    | 9 => (2486 : ℚ) / 10000
    | 10 => (2402 : ℚ) / 10000
    | 11 => (2322 : ℚ) / 10000
    | 12 => (2247 : ℚ) / 10000
    | 13 => (2176 : ℚ) / 10000
    | 14 => (2108 : ℚ) / 10000
    | 15 => (2044 : ℚ) / 10000
    | _ => (1983 : ℚ) / 10000
  have hterm : ∀ a ∈ Finset.Icc 1 16,
      ((2:ℝ) + ((a:ℕ):ℝ)/17) ^ (-(3 / 2 : ℝ)) ≤ (c a : ℝ) := by
    intro a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have ha2 := (Finset.mem_Icc.mp ha).2
    interval_cases a <;> dsimp only [c] <;>
      (apply rpow_neg_three_half_le_m3v8 <;> norm_num)
  calc (∑ a ∈ Finset.Icc 1 16, ((2:ℝ) + ((a:ℕ):ℝ)/17) ^ (-(3 / 2 : ℝ)))
      ≤ ∑ a ∈ Finset.Icc 1 16, (c a : ℝ) := Finset.sum_le_sum hterm
    _ ≤ (4141 / 1000 : ℝ) := by
        push_cast
        norm_num [Finset.sum_Icc_succ_top, c]


private lemma rpow_neg_13_10_le_m3v8 {x C : ℝ} (hx : 0 < x) (hC : 0 < C)
    (h : 1 ≤ C ^ 10 * x ^ 13) : x ^ (-(13 / 10 : ℝ)) ≤ C := by
  have hLR : 0 ≤ x ^ (-(13 / 10 : ℝ)) := Real.rpow_nonneg hx.le _
  have hL10 : (x ^ (-(13 / 10 : ℝ))) ^ 10 = ((x ^ 13)⁻¹) := by
    rw [← Real.rpow_mul_natCast hx.le (-(13 / 10 : ℝ)) 10]
    have hexp : (-(13 / 10 : ℝ)) * ((10 : ℕ) : ℝ) = -(13 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg hx.le]
    have h13 : (13 : ℝ) = ((13 : ℕ) : ℝ) := by norm_num
    rw [h13, Real.rpow_natCast]
  have hx13pos : 0 < x ^ 13 := by positivity
  have hinv : ((x ^ 13)⁻¹) ≤ C ^ 10 := by
    rw [inv_le_iff_one_le_mul₀ hx13pos]
    nlinarith
  have hsq : (x ^ (-(13 / 10 : ℝ))) ^ 10 ≤ C ^ 10 := by rw [hL10]; exact hinv
  exact le_of_pow_le_pow_left₀ (by norm_num) hC.le hsq

private lemma sum_S13_13_m3v8 :
    (∑ a ∈ Finset.Icc 1 12, ((3:ℝ) + ((a:ℕ):ℝ)/13) ^ (-(13 / 10 : ℝ))) ≤ (2376 / 1000 : ℝ) := by
  let c : ℕ → ℚ := fun a => match a with
    | 1 => (2320 : ℚ) / 10000
    | 2 => (2247 : ℚ) / 10000
    | 3 => (2178 : ℚ) / 10000
    | 4 => (2112 : ℚ) / 10000
    | 5 => (2050 : ℚ) / 10000
    | 6 => (1991 : ℚ) / 10000
    | 7 => (1935 : ℚ) / 10000
    | 8 => (1882 : ℚ) / 10000
    | 9 => (1831 : ℚ) / 10000
    | 10 => (1782 : ℚ) / 10000
    | 11 => (1736 : ℚ) / 10000
    | _ => (1692 : ℚ) / 10000
  have hterm : ∀ a ∈ Finset.Icc 1 12,
      ((3:ℝ) + ((a:ℕ):ℝ)/13) ^ (-(13 / 10 : ℝ)) ≤ (c a : ℝ) := by
    intro a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have ha2 := (Finset.mem_Icc.mp ha).2
    interval_cases a <;> dsimp only [c] <;>
      (apply rpow_neg_13_10_le_m3v8 <;> norm_num)
  calc (∑ a ∈ Finset.Icc 1 12, ((3:ℝ) + ((a:ℕ):ℝ)/13) ^ (-(13 / 10 : ℝ)))
      ≤ ∑ a ∈ Finset.Icc 1 12, (c a : ℝ) := Finset.sum_le_sum hterm
    _ ≤ (2376 / 1000 : ℝ) := by
        push_cast
        norm_num [Finset.sum_Icc_succ_top, c]

private lemma sum_S17_13_m3v8 :
    (∑ a ∈ Finset.Icc 1 16, ((2:ℝ) + ((a:ℕ):ℝ)/17) ^ (-(13 / 10 : ℝ))) ≤ (4951 / 1000 : ℝ) := by
  let c : ℕ → ℚ := fun a => match a with
    | 1 => (3912 : ℚ) / 10000
    | 2 => (3771 : ℚ) / 10000
    | 3 => (3639 : ℚ) / 10000
    | 4 => (3515 : ℚ) / 10000
    | 5 => (3398 : ℚ) / 10000
    | 6 => (3288 : ℚ) / 10000
    | 7 => (3184 : ℚ) / 10000
    | 8 => (3086 : ℚ) / 10000
    | 9 => (2993 : ℚ) / 10000
    | 10 => (2905 : ℚ) / 10000
    | 11 => (2822 : ℚ) / 10000
    | 12 => (2742 : ℚ) / 10000
    | 13 => (2666 : ℚ) / 10000
    | 14 => (2595 : ℚ) / 10000
    | 15 => (2526 : ℚ) / 10000
    | _ => (2460 : ℚ) / 10000
  have hterm : ∀ a ∈ Finset.Icc 1 16,
      ((2:ℝ) + ((a:ℕ):ℝ)/17) ^ (-(13 / 10 : ℝ)) ≤ (c a : ℝ) := by
    intro a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have ha2 := (Finset.mem_Icc.mp ha).2
    interval_cases a <;> dsimp only [c] <;>
      (apply rpow_neg_13_10_le_m3v8 <;> norm_num)
  calc (∑ a ∈ Finset.Icc 1 16, ((2:ℝ) + ((a:ℕ):ℝ)/17) ^ (-(13 / 10 : ℝ)))
      ≤ ∑ a ∈ Finset.Icc 1 16, (c a : ℝ) := Finset.sum_le_sum hterm
    _ ≤ (4951 / 1000 : ℝ) := by
        push_cast
        norm_num [Finset.sum_Icc_succ_top, c]

private lemma sum_elim_last_m3v8 {q : ℕ} (hq : 1 ≤ q) (f : ℕ → ℂ)
    (hlast : f q = 0) :
    (∑ a ∈ Finset.Icc 1 q, f a) = ∑ a ∈ Finset.Icc 1 (q - 1), f a := by
  have hset : Finset.Icc 1 q = insert q (Finset.Icc 1 (q - 1)) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hset, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hlast, zero_add]

private lemma sum_elim_last_real_m3v8 {q : ℕ} (hq : 1 ≤ q) (f : ℕ → ℝ)
    (hlast : f q = 0) :
    (∑ a ∈ Finset.Icc 1 q, f a) = ∑ a ∈ Finset.Icc 1 (q - 1), f a := by
  have hset : Finset.Icc 1 q = insert q (Finset.Icc 1 (q - 1)) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hset, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hlast, zero_add]

private lemma E_value_bound_m3v8 (q N : ℕ) (hq : 0 < q) (hN : 1 ≤ N)
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re)
    (hchiq : χ ((q : ℕ) : ZMod q) = 0)
    {σmin rhoS qneg pb S : ℝ}
    (hσmin0 : 0 < σmin) (hσ : σmin ≤ s.re) (hrhoS : rhoS ≤ σmin + 1)
    (hqneg0 : 0 ≤ qneg) (hqpow : (q : ℝ) ^ (-s.re) ≤ qneg)
    (hpb0 : 0 ≤ pb) (hpb : ‖s * (s + 1) / 2‖ ≤ pb)
    (hS0 : 0 ≤ S)
    (hS : (∑ a ∈ Finset.Icc 1 (q - 1),
      ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-rhoS : ℝ)) ≤ S) :
    let β : ℕ → ℝ := fun a => (a : ℝ) / q
    let J : ℕ → ℂ → ℂ := fun a z => ∫ u in Ioi (N:ℝ),
      ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
        ((((u : ℝ) + β a : ℝ)) : ℂ) ^ (-z - 2)
    let E : ℂ → ℂ := fun z => (q:ℂ)^(-z) *
      (Finset.Icc 1 q).sum (fun a => χ a * (-(z * (z + 1) / 2) * J a z))
    ‖E s‖ ≤ qneg * (pb * ((1 / (6 * (σmin + 1))) * S)) := by
  intro β J E
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by
    have : (1 : ℕ) ≤ q := by omega
    exact_mod_cast this
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hqNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hsneg : -1 < s.re := by linarith
  -- norm of q^{-s}
  have hqpow_norm : ‖(q : ℂ) ^ (-s)‖ = (q : ℝ) ^ (-s.re) := by
    have hbase : ((q : ℕ) : ℂ) = ((q : ℝ) : ℂ) := by push_cast; ring
    rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos hqR]
    simp
  have hterm : ∀ a ∈ Finset.Icc 1 q,
      ‖χ a * (-(s * (s + 1) / 2) * J a s)‖ ≤
        pb * ((1 / (6 * (σmin + 1))) *
          ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-rhoS : ℝ)) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haq : a ≤ q := (Finset.mem_Icc.mp ha).2
    have hapos : 0 < a := by omega
    have hβ0 : 0 < β a := div_pos (by exact_mod_cast hapos) hqR
    have hβ1 : β a ≤ 1 := by
      dsimp only [β]
      rw [div_le_one hqR]
      exact_mod_cast haq
    have hJle := norm_B2_integral_le_z4q7 (β := β a) hβ0 N (s := s) hsneg
    have hχle : ‖χ a‖ ≤ 1 := χ.norm_le_one a
    have hJle' : ‖J a s‖ ≤ (1 / (6 * (σmin + 1))) *
        ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-rhoS : ℝ) := by
      have hβeq : (N : ℝ) + β a = (N : ℝ) + (a : ℝ) / (q : ℝ) := by
        dsimp only [β]
      refine hJle.trans ?_
      rw [hβeq]
      have hbase1 : (1 : ℝ) ≤ (N : ℝ) + (a : ℝ) / (q : ℝ) := by
        have hnonneg : (0 : ℝ) ≤ (a : ℝ) / (q : ℝ) := by positivity
        linarith
      have hexp : -(s.re) - 1 ≤ -rhoS := by linarith
      have hpowle := Real.rpow_le_rpow_of_exponent_le hbase1 hexp
      have hden1 : (1 : ℝ) / (s.re + 1) ≤ 1 / (σmin + 1) := by
        apply one_div_le_one_div_of_le ?_ ?_
        · linarith
        · linarith
      have hnonneg_pow : 0 ≤ ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-s.re - 1) :=
        Real.rpow_nonneg (by linarith) _
      calc (1 / 6) * ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-s.re - 1) / (s.re + 1)
          = (1 / (s.re + 1)) * ((1 / 6) * ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-s.re - 1)) := by ring
        _ ≤ (1 / (σmin + 1)) * ((1 / 6) * ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-s.re - 1)) := by
            gcongr
        _ ≤ (1 / (σmin + 1)) * ((1 / 6) * ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-rhoS)) := by
            gcongr
        _ = (1 / (6 * (σmin + 1))) * ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-rhoS) := by
            have hpos : σmin + 1 ≠ 0 := by linarith
            field_simp [hpos] <;> ring
    have hnormJ : ‖-(s * (s + 1) / 2) * J a s‖ ≤
        pb * ((1 / (6 * (σmin + 1))) *
          ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-rhoS : ℝ)) := by
      rw [norm_mul, norm_neg]
      exact mul_le_mul hpb hJle' (norm_nonneg _) hpb0
    calc ‖χ a * (-(s * (s + 1) / 2) * J a s)‖
        = ‖χ a‖ * ‖-(s * (s + 1) / 2) * J a s‖ := norm_mul _ _
      _ ≤ 1 * (pb * ((1 / (6 * (σmin + 1))) *
          ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-rhoS : ℝ))) := by
          exact mul_le_mul hχle hnormJ (norm_nonneg _) (by linarith)
      _ = _ := by ring
  -- factor out q^{-s}
  have hEdef : E s = (q : ℂ) ^ (-s) *
      (Finset.Icc 1 q).sum (fun a => χ a * (-(s * (s + 1) / 2) * J a s)) := rfl
  rw [hEdef, norm_mul, hqpow_norm]
  refine mul_le_mul hqpow ?_ (norm_nonneg _) hqneg0
  refine (norm_sum_le _ _).trans ?_
  have hsum_eq : (∑ a ∈ Finset.Icc 1 q,
      ‖χ a * (-(s * (s + 1) / 2) * J a s)‖) =
      ∑ a ∈ Finset.Icc 1 (q - 1),
        ‖χ a * (-(s * (s + 1) / 2) * J a s)‖ := by
    apply sum_elim_last_real_m3v8 (by omega)
    rw [hchiq, zero_mul, norm_zero]
  rw [hsum_eq]
  calc (∑ a ∈ Finset.Icc 1 (q - 1),
        ‖χ a * (-(s * (s + 1) / 2) * J a s)‖)
      ≤ ∑ a ∈ Finset.Icc 1 (q - 1),
          pb * ((1 / (6 * (σmin + 1))) *
            ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-rhoS : ℝ)) :=
        Finset.sum_le_sum (fun a ha => hterm a (Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp ha).1, by have := (Finset.mem_Icc.mp ha).2; omega⟩))
    _ = pb * ((1 / (6 * (σmin + 1))) *
          ∑ a ∈ Finset.Icc 1 (q - 1),
            ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-rhoS : ℝ)) := by
        rw [← Finset.mul_sum]
        congr 1
        rw [← Finset.mul_sum]
    _ ≤ pb * ((1 / (6 * (σmin + 1))) * S) := by
        have hdenpos : 0 < σmin + 1 := by linarith
        have hfacnn : 0 ≤ 1 / (6 * (σmin + 1)) := by
          rw [one_div]
          exact inv_nonneg.mpr (by linarith)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hfacnn) hpb0

set_option maxHeartbeats 800000 in
private lemma E_deriv_bound_m3v8 (q N : ℕ) (hq : 0 < q) (hN : 1 ≤ N) (hN3 : N ≤ 3)
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re)
    (hchiq : χ ((q : ℕ) : ZMod q) = 0)
    {σmin rhoS qneg pb dpb logqb S : ℝ}
    (hσmin0 : 0 < σmin) (hσ : σmin ≤ s.re) (hrhoS : rhoS ≤ σmin + 1)
    (hqneg0 : 0 ≤ qneg) (hqpow : (q : ℝ) ^ (-s.re) ≤ qneg)
    (hpb0 : 0 ≤ pb) (hpb : ‖s * (s + 1) / 2‖ ≤ pb)
    (hdpb0 : 0 ≤ dpb) (hdpb : ‖s + 1 / 2‖ ≤ dpb)
    (hlogq0 : 0 ≤ logqb) (hlogq : Real.log q ≤ logqb)
    (hS0 : 0 ≤ S)
    (hS : (∑ a ∈ Finset.Icc 1 (q - 1),
      ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-rhoS : ℝ)) ≤ S) :
    let β : ℕ → ℝ := fun a => (a : ℝ) / q
    let J : ℕ → ℂ → ℂ := fun a z => ∫ u in Ioi (N:ℝ),
      ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
        ((((u : ℝ) + β a : ℝ)) : ℂ) ^ (-z - 2)
    let Jlog : ℕ → ℂ → ℂ := fun a z => ∫ u in Ioi (N:ℝ),
      ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
        (-(((Real.log (u + β a) : ℝ) : ℂ))) *
        ((((u : ℝ) + β a : ℝ)) : ℂ) ^ (-z - 2)
    let E : ℂ → ℂ := fun z => (q:ℂ)^(-z) *
      (Finset.Icc 1 q).sum (fun a => χ a * (-(z * (z + 1) / 2) * J a z))
    ‖(q:ℂ)^(-s) *
      ((Finset.Icc 1 q).sum (fun a => χ a *
          (-((2 * s + 1) / 2) * J a s + -(s * (s + 1) / 2) * Jlog a s)) -
        (Real.log q : ℂ) * (Finset.Icc 1 q).sum (fun a =>
          χ a * (-(s * (s + 1) / 2) * J a s)))‖
      ≤ qneg * ((dpb + pb * (2 + 1 / (σmin + 1)) +
        logqb * pb) * ((1 / (6 * (σmin + 1))) * S)) := by
  intro β J Jlog E
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by
    have : (1 : ℕ) ≤ q := by omega
    exact_mod_cast this
  have hqNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsneg : -1 < s.re := by linarith
  have hqpow_norm : ‖(q : ℂ) ^ (-s)‖ = (q : ℝ) ^ (-s.re) := by
    have hbase : ((q : ℕ) : ℂ) = ((q : ℝ) : ℂ) := by push_cast; ring
    rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos hqR]
    simp
  let T0 : ℕ → ℂ := fun a => J a s
  let T1 : ℕ → ℂ := fun a => Jlog a s
  have hbase_le : ∀ a ∈ Finset.Icc 1 q,
      (0 : ℝ) < (N : ℝ) + (a : ℝ) / (q : ℝ) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have : (0 : ℝ) ≤ (a : ℝ)/(q:ℝ) := by positivity
    linarith
  have hpow_single : ∀ a ∈ Finset.Icc 1 (q - 1),
      ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-s.re - 1) ≤
        ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-rhoS : ℝ) := by
    intro a ha
    have hbase1 : (1 : ℝ) ≤ (N : ℝ) + (a : ℝ)/(q : ℝ) := by
      have hnonneg : (0 : ℝ) ≤ (a : ℝ) / (q : ℝ) := by positivity
      have := (Finset.mem_Icc.mp ha).1
      have hN1 : 1 ≤ N := hN
      have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
      have hpos : (0:ℝ) ≤ (a:ℝ)/(q:ℝ) := by positivity
      linarith
    exact Real.rpow_le_rpow_of_exponent_le hbase1 (by linarith)
  have hlog_le : ∀ a ∈ Finset.Icc 1 q,
      Real.log ((N : ℝ) + (a : ℝ) / (q : ℝ)) ≤ 2 := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haq : a ≤ q := (Finset.mem_Icc.mp ha).2
    have hβle : (a : ℝ) / (q : ℝ) ≤ 1 := by
      rw [div_le_one hqR]
      have : a ≤ q := by omega
      exact_mod_cast this
    have hposr : (0 : ℝ) < (N : ℝ) + (a : ℝ)/(q : ℝ) := hbase_le a ha
    have hle4 : (N : ℝ) + (a : ℝ)/(q : ℝ) ≤ 4 := by
      have hNR : (N : ℝ) ≤ 3 := by exact_mod_cast hN3
      linarith
    have hmono := Real.log_le_log hposr hle4
    have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
      have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      rw [h4]
      have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith
    linarith
  have hdenpos : 0 < σmin + 1 := by linarith
  -- term bounds for both sums on Icc 1 q
  have hAterm : ∀ a ∈ Finset.Icc 1 q,
      ‖χ a * (-((2 * s + 1) / 2) * J a s + -(s * (s + 1) / 2) * Jlog a s)‖ ≤
        (dpb + pb * (2 + 1 / (σmin + 1))) *
          ((1 / (6 * (σmin + 1))) *
            ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS : ℝ)) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haq : a ≤ q := (Finset.mem_Icc.mp ha).2
    have hapos : 0 < a := by omega
    have hβ0 : 0 < β a := div_pos (by exact_mod_cast hapos) hqR
    have hβ1 : β a ≤ 1 := by
      dsimp only [β]
      rw [div_le_one hqR]
      exact_mod_cast haq
    have hβeq : (N : ℝ) + β a = (N : ℝ) + (a : ℝ) / (q : ℝ) := by dsimp only [β]
    have hχle : ‖χ a‖ ≤ 1 := χ.norm_le_one a
    have hJle := norm_B2_integral_le_z4q7 (β := β a) hβ0 N (s := s) hsneg
    have hJlogle := norm_B2_integral_log_le_m3v8 (β := β a) hβ0 hN hsneg
    -- derive bounds with rhoS
    have hbase1 : (1 : ℝ) ≤ (N : ℝ) + (a : ℝ)/(q : ℝ) := by
      have hnonneg : (0 : ℝ) ≤ (a : ℝ)/(q : ℝ) := by positivity
      linarith
    have hpowle : ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-s.re - 1) ≤
        ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hbase1 (by linarith)
    have hden1 : (1 : ℝ) / (s.re + 1) ≤ 1 / (σmin + 1) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have hden2 : (1 : ℝ) / (s.re + 1) ^ 2 ≤ 1 / (σmin + 1) ^ 2 := by
      apply one_div_le_one_div_of_le <;> nlinarith
    have hlog2le : Real.log ((N : ℝ) + β a) ≤ 2 := by
      have := hlog_le a ha
      simpa [hβeq] using this
    have hbasepos : 0 < (N : ℝ) + (a : ℝ)/(q : ℝ) := by linarith
    have hnonnegpow : 0 ≤ ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-s.re - 1) :=
      Real.rpow_nonneg hbasepos.le _
    have hJle' : ‖J a s‖ ≤ (1 / (6 * (σmin + 1))) *
        ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS : ℝ) := by
      refine hJle.trans ?_
      rw [hβeq]
      calc (1 / 6) * ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-s.re - 1) / (s.re + 1)
          = (1 / (s.re + 1)) * ((1 / 6) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-s.re - 1)) := by ring
        _ ≤ (1 / (σmin + 1)) * ((1 / 6) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-s.re - 1)) := by
            gcongr
        _ ≤ (1 / (σmin + 1)) * ((1 / 6) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS)) := by
            gcongr
        _ = (1 / (6 * (σmin + 1))) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS) := by
            have hpos : σmin + 1 ≠ 0 := by linarith
            field_simp [hpos] <;> ring
    have hJlogle' : ‖Jlog a s‖ ≤
        (1 / (6 * (σmin + 1))) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS : ℝ) *
          (2 + 1 / (σmin + 1)) := by
      refine hJlogle.trans ?_
      rw [hβeq]
      have hfac : Real.log ((N : ℝ) + (a : ℝ)/(q : ℝ)) / (s.re + 1) +
          1 / (s.re + 1) ^ 2 ≤
          2 / (σmin + 1) + 1 / (σmin + 1) ^ 2 := by
        have hlst : Real.log ((N : ℝ) + (a : ℝ)/(q : ℝ)) * (1 / (s.re + 1)) ≤
            2 / (σmin + 1) := by
          have := hlog_le a ha
          have hlog_nonneg : 0 ≤ Real.log ((N : ℝ) + (a : ℝ)/(q : ℝ)) :=
            Real.log_nonneg hbase1
          calc Real.log ((N : ℝ) + (a : ℝ)/(q : ℝ)) * (1 / (s.re + 1))
              ≤ 2 * (1 / (σmin + 1)) := by
                gcongr
          _ = 2 / (σmin + 1) := by ring
        have hdiv : Real.log ((N : ℝ) + (a : ℝ)/(q : ℝ)) / (s.re + 1) =
            Real.log ((N : ℝ) + (a : ℝ)/(q : ℝ)) * (1 / (s.re + 1)) := by ring
        rw [hdiv]
        have h2 : 1 / (s.re + 1) ^ 2 ≤ 1 / (σmin + 1) ^ 2 := hden2
        linarith
      have hnonneg' : 0 ≤ (1 / 6) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-s.re - 1) :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg hbasepos.le _)
      have hfacpos : 0 ≤ 2 / (σmin + 1) + 1 / (σmin + 1) ^ 2 := by
        have hpos : 0 < σmin + 1 := by linarith
        have h1 : 0 ≤ 2 / (σmin + 1) := div_nonneg (by norm_num) hpos.le
        have h2 : 0 ≤ 1 / (σmin + 1) ^ 2 := by
          rw [one_div]
          exact inv_nonneg.mpr (sq_nonneg _)
        linarith
      calc (1 / 6) * (((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-s.re - 1) *
            (Real.log ((N : ℝ) + (a : ℝ) / (q : ℝ)) / (s.re + 1) + 1 / (s.re + 1) ^ 2))
          = (Real.log ((N : ℝ) + (a : ℝ)/(q : ℝ)) / (s.re + 1) + 1 / (s.re + 1) ^ 2) *
              ((1 / 6) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-s.re - 1)) := by ring
        _ ≤ ((2 / (σmin + 1) + 1 / (σmin + 1) ^ 2) *
              ((1 / 6) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-s.re - 1))) := by
            exact mul_le_mul_of_nonneg_right hfac hnonneg'
        _ ≤ ((2 / (σmin + 1) + 1 / (σmin + 1) ^ 2) *
              ((1 / 6) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS))) := by
            have h1 : ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-s.re - 1) ≤
                ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS) := hpowle
            have h2 := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1/6 by norm_num)
            exact mul_le_mul_of_nonneg_left h2 hfacpos
        _ = (1 / (6 * (σmin + 1))) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS) *
              (2 + 1 / (σmin + 1)) := by
            have hpos : σmin + 1 ≠ 0 := by linarith
            field_simp [hpos] <;> ring
    have hterm1 : ‖χ a * (-((2 * s + 1) / 2) * J a s)‖ ≤
        dpb * ((1 / (6 * (σmin + 1))) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS)) := by
      have hcoef : -((2 * s + 1) / 2) = -(s + 1 / 2) := by ring
      rw [norm_mul, hcoef]
      calc ‖χ a‖ * ‖-(s + 1 / 2) * J a s‖
          = ‖χ a‖ * (‖s + 1 / 2‖ * ‖J a s‖) := by rw [norm_mul, norm_neg]
        _ ≤ 1 * (dpb * ((1 / (6 * (σmin + 1))) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS))) := by
            gcongr
        _ = _ := by ring
    have hterm2 : ‖χ a * (-(s * (s + 1) / 2) * Jlog a s)‖ ≤
        pb * ((1 / (6 * (σmin + 1))) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS) *
          (2 + 1 / (σmin + 1))) := by
      rw [norm_mul]
      calc ‖χ a‖ * ‖-(s * (s + 1) / 2) * Jlog a s‖
          = ‖χ a‖ * (‖s * (s + 1) / 2‖ * ‖Jlog a s‖) := by rw [norm_mul, norm_neg]
        _ ≤ 1 * (pb * ((1 / (6 * (σmin + 1))) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS) *
              (2 + 1 / (σmin + 1)))) := by
            gcongr
        _ = _ := by ring
    have htri : ‖χ a * (-((2 * s + 1) / 2) * J a s + -(s * (s + 1) / 2) * Jlog a s)‖
        ≤ ‖χ a * (-((2 * s + 1) / 2) * J a s)‖ +
          ‖χ a * (-(s * (s + 1) / 2) * Jlog a s)‖ := by
      have heq : χ a * (-((2 * s + 1) / 2) * J a s + -(s * (s + 1) / 2) * Jlog a s) =
          χ a * (-((2 * s + 1) / 2) * J a s) + χ a * (-(s * (s + 1) / 2) * Jlog a s) := by ring
      rw [heq]
      exact norm_add_le _ _
    calc ‖χ a * (-((2 * s + 1) / 2) * J a s + -(s * (s + 1) / 2) * Jlog a s)‖
        ≤ ‖χ a * (-((2 * s + 1) / 2) * J a s)‖ +
          ‖χ a * (-(s * (s + 1) / 2) * Jlog a s)‖ := htri
      _ ≤ (dpb + pb * (2 + 1 / (σmin + 1))) *
          ((1 / (6 * (σmin + 1))) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS)) := by
          have := add_le_add hterm1 hterm2
          nlinarith
  have hBterm : ∀ a ∈ Finset.Icc 1 q,
      ‖χ a * (-(s * (s + 1) / 2) * J a s)‖ ≤
        pb * ((1 / (6 * (σmin + 1))) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS : ℝ)) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haq : a ≤ q := (Finset.mem_Icc.mp ha).2
    have hapos : 0 < a := by omega
    have hβ0 : 0 < β a := div_pos (by exact_mod_cast hapos) hqR
    have hβ1 : β a ≤ 1 := by
      dsimp only [β]; rw [div_le_one hqR]; exact_mod_cast haq
    have hβeq : (N : ℝ) + β a = (N : ℝ) + (a : ℝ) / (q : ℝ) := by dsimp only [β]
    have hχle : ‖χ a‖ ≤ 1 := χ.norm_le_one a
    have hJle := norm_B2_integral_le_z4q7 (β := β a) hβ0 N (s := s) hsneg
    have hbase1 : (1 : ℝ) ≤ (N : ℝ) + (a : ℝ)/(q : ℝ) := by
      have hnonneg : (0 : ℝ) ≤ (a : ℝ)/(q : ℝ) := by positivity
      linarith
    have hpowle : ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-s.re - 1) ≤
        ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hbase1 (by linarith)
    have hden1 : (1 : ℝ) / (s.re + 1) ≤ 1 / (σmin + 1) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have hJle' : ‖J a s‖ ≤ (1 / (6 * (σmin + 1))) *
        ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS : ℝ) := by
      refine hJle.trans ?_
      rw [hβeq]
      calc (1 / 6) * ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-s.re - 1) / (s.re + 1)
          = (1 / (s.re + 1)) * ((1 / 6) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-s.re - 1)) := by ring
        _ ≤ (1 / (σmin + 1)) * ((1 / 6) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-s.re - 1)) := by gcongr
        _ ≤ (1 / (σmin + 1)) * ((1 / 6) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS)) := by gcongr
        _ = (1 / (6 * (σmin + 1))) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS) := by
            have hpos : σmin + 1 ≠ 0 := by linarith
            field_simp [hpos] <;> ring
    rw [norm_mul]
    calc ‖χ a‖ * ‖-(s * (s + 1) / 2) * J a s‖
        = ‖χ a‖ * (‖s * (s + 1) / 2‖ * ‖J a s‖) := by rw [norm_mul, norm_neg]
      _ ≤ 1 * (pb * ((1 / (6 * (σmin + 1))) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS))) := by
          gcongr
      _ = _ := by ring
  -- sums over Icc q reduce to Icc (q-1)
  have hsumAeq : (∑ a ∈ Finset.Icc 1 q,
      χ a * (-((2 * s + 1) / 2) * J a s + -(s * (s + 1) / 2) * Jlog a s)) =
      ∑ a ∈ Finset.Icc 1 (q - 1),
      χ a * (-((2 * s + 1) / 2) * J a s + -(s * (s + 1) / 2) * Jlog a s) := by
    apply sum_elim_last_m3v8 (by omega)
    rw [hchiq, zero_mul]
  have hsumBeq : (∑ a ∈ Finset.Icc 1 q,
      χ a * (-(s * (s + 1) / 2) * J a s)) =
      ∑ a ∈ Finset.Icc 1 (q - 1),
      χ a * (-(s * (s + 1) / 2) * J a s) := by
    apply sum_elim_last_m3v8 (by omega)
    rw [hchiq, zero_mul]
  have hA_sum : ‖∑ a ∈ Finset.Icc 1 q,
      χ a * (-((2 * s + 1) / 2) * J a s + -(s * (s + 1) / 2) * Jlog a s)‖ ≤
      (dpb + pb * (2 + 1 / (σmin + 1))) *
        ((1 / (6 * (σmin + 1))) * S) := by
    rw [hsumAeq]
    refine (norm_sum_le _ _).trans ?_
    calc (∑ a ∈ Finset.Icc 1 (q - 1),
          ‖χ a * (-((2 * s + 1) / 2) * J a s + -(s * (s + 1) / 2) * Jlog a s)‖)
        ≤ ∑ a ∈ Finset.Icc 1 (q - 1),
          (dpb + pb * (2 + 1 / (σmin + 1))) *
            ((1 / (6 * (σmin + 1))) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS : ℝ)) :=
          Finset.sum_le_sum (fun a ha => hAterm a (Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp ha).1, by have := (Finset.mem_Icc.mp ha).2; omega⟩))
      _ ≤ (dpb + pb * (2 + 1 / (σmin + 1))) *
            ((1 / (6 * (σmin + 1))) * S) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          have hsumS : (∑ a ∈ Finset.Icc 1 (q - 1),
              ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS : ℝ)) ≤ S := hS
          have : (0 : ℝ) ≤ 1 / (6 * (σmin + 1)) := by
            rw [one_div]
            exact inv_nonneg.mpr (by linarith)
          calc (dpb + pb * (2 + 1 / (σmin + 1))) *
                ((1 / (6 * (σmin + 1))) * ∑ a ∈ Finset.Icc 1 (q - 1),
                  ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS : ℝ))
              = (dpb + pb * (2 + 1 / (σmin + 1))) *
                ((1 / (6 * (σmin + 1))) * ∑ a ∈ Finset.Icc 1 (q - 1),
                  ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS : ℝ)) := rfl
            _ ≤ _ := by
              have hCnn : 0 ≤ dpb + pb * (2 + 1 / (σmin + 1)) := by
                have h1 : 0 ≤ 2 / (σmin + 1) := div_nonneg (by norm_num) hdenpos.le
                have h2 : 0 ≤ 1 / (σmin + 1) ^ 2 := by
                  rw [one_div]
                  exact inv_nonneg.mpr (sq_nonneg _)
                have h12 : 0 ≤ 2 + 1 / (σmin + 1) := by
                  have hone : 0 ≤ 1 / (σmin + 1) := by
                    rw [one_div]
                    exact inv_nonneg.mpr hdenpos.le
                  linarith
                nlinarith [hpb0, hdpb0]
              have hfacnn : 0 ≤ 1 / (6 * (σmin + 1)) := by
                rw [one_div]
                exact inv_nonneg.mpr (by linarith)
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsumS hfacnn) hCnn
  have hB_sum : ‖∑ a ∈ Finset.Icc 1 q, χ a * (-(s * (s + 1) / 2) * J a s)‖ ≤
      pb * ((1 / (6 * (σmin + 1))) * S) := by
    rw [hsumBeq]
    refine (norm_sum_le _ _).trans ?_
    calc (∑ a ∈ Finset.Icc 1 (q - 1), ‖χ a * (-(s * (s + 1) / 2) * J a s)‖)
        ≤ ∑ a ∈ Finset.Icc 1 (q - 1),
          pb * ((1 / (6 * (σmin + 1))) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS : ℝ)) :=
          Finset.sum_le_sum (fun a ha => hBterm a (Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp ha).1, by have := (Finset.mem_Icc.mp ha).2; omega⟩))
      _ = pb * ((1 / (6 * (σmin + 1))) *
            ∑ a ∈ Finset.Icc 1 (q - 1), ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS : ℝ)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ pb * ((1 / (6 * (σmin + 1))) * S) := by
          have hdenpos : 0 < σmin + 1 := by linarith
          have hfacnn : 0 ≤ 1 / (6 * (σmin + 1)) := by
            rw [one_div]
            exact inv_nonneg.mpr (by linarith)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hfacnn) hpb0
  have hlogq_norm : ‖(Real.log q : ℂ)‖ = Real.log q := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (Real.log_nonneg hq1)
  have hinner : ‖(∑ a ∈ Finset.Icc 1 q,
      χ a * (-((2 * s + 1) / 2) * J a s + -(s * (s + 1) / 2) * Jlog a s)) -
      (Real.log q : ℂ) * (∑ a ∈ Finset.Icc 1 q,
        χ a * (-(s * (s + 1) / 2) * J a s))‖ ≤
      (dpb + pb * (2 + 1 / (σmin + 1))) *
        ((1 / (6 * (σmin + 1))) * S) +
      logqb * (pb * ((1 / (6 * (σmin + 1))) * S)) := by
    refine (norm_sub_le _ _).trans ?_
    have hlogmul : ‖(Real.log q : ℂ) * (∑ a ∈ Finset.Icc 1 q,
        χ a * (-(s * (s + 1) / 2) * J a s))‖ ≤
        logqb * (pb * ((1 / (6 * (σmin + 1))) * S)) := by
      rw [norm_mul, hlogq_norm]
      exact mul_le_mul hlogq hB_sum (norm_nonneg _) hlogq0
    exact add_le_add hA_sum hlogmul
  have hEb : ‖(q : ℂ) ^ (-s) *
      ((∑ a ∈ Finset.Icc 1 q,
        χ a * (-((2 * s + 1) / 2) * J a s + -(s * (s + 1) / 2) * Jlog a s)) -
        (Real.log q : ℂ) * (∑ a ∈ Finset.Icc 1 q,
          χ a * (-(s * (s + 1) / 2) * J a s)))‖ ≤
      qneg * ((dpb + pb * (2 + 1 / (σmin + 1))) *
        ((1 / (6 * (σmin + 1))) * S) +
      logqb * (pb * ((1 / (6 * (σmin + 1))) * S))) := by
    rw [norm_mul, hqpow_norm]
    exact mul_le_mul hqpow hinner (norm_nonneg _) hqneg0
  refine hEb.trans ?_
  have h0 : 0 ≤ (1 / (6 * (σmin + 1))) * S := by
    have hden : 0 < σmin + 1 := by linarith
    exact mul_nonneg (by rw [one_div]; exact inv_nonneg.mpr (by linarith)) hS0
  nlinarith

private lemma sum_compare_m3v8 {ι : Type*} (S : Finset ι) (χ : ι → ℂ)
    (A b c : ι → ℂ) {ε δ M : ℝ} (hε0 : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hM0 : 0 ≤ M)
    (hχn : ∀ i ∈ S, ‖χ i‖ ≤ 1)
    (hA : ∀ i ∈ S, ‖A i - c i‖ ≤ ε)
    (hB : ∀ i ∈ S, ‖χ i - b i‖ ≤ δ)
    (hC : ∀ i ∈ S, ‖c i‖ ≤ M) :
    ‖(∑ i ∈ S, χ i * A i) - (∑ i ∈ S, b i * c i)‖ ≤
      (S.card : ℝ) * ε + (S.card : ℝ) * δ * M := by
  have hsplit : (∑ i ∈ S, χ i * A i) - (∑ i ∈ S, b i * c i) =
      ∑ i ∈ S, (χ i * (A i - c i) + (χ i - b i) * c i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i hi; ring
  rw [hsplit]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i ∈ S, ‖χ i * (A i - c i) + (χ i - b i) * c i‖ ≤ ε + δ * M := by
    intro i hi
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖χ i * (A i - c i)‖ ≤ 1 * ε := by
      rw [norm_mul]
      exact mul_le_mul (hχn i hi) (hA i hi) (norm_nonneg _) (by linarith)
    have h2 : ‖(χ i - b i) * c i‖ ≤ δ * M := by
      rw [norm_mul]
      exact mul_le_mul (hB i hi) (hC i hi) (norm_nonneg _) hδ0
    linarith
  calc (∑ i ∈ S, ‖χ i * (A i - c i) + (χ i - b i) * c i‖)
      ≤ ∑ i ∈ S, (ε + δ * M) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (ε + δ * M) := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ = (S.card : ℝ) * ε + (S.card : ℝ) * δ * M := by ring

private lemma finite_approx_bounds_m3v8
    (q N mm : ℕ) (hq : 0 < q) (hN1 : 1 ≤ N) (hN : N ≤ 3)
    (hmm : mm = 12 ∨ mm = 16)
    (hqm : q = mm + 1) (t : ℚ) (B : ℕ → ℚ × ℚ) (LC : ℕ → ℚ)
    (e : ℕ → ℕ) (rootBox : ℚ × ℚ) (z : ℂ) (k : ℕ)
    (χ : DirichletCharacter ℂ q)
    (hchiq : χ ((q : ℕ) : ZMod q) = 0)
    (hχval : ∀ a ∈ Finset.Icc 1 (q - 1),
      χ ((a : ℕ) : ZMod q) = z ^ ((k * e a) % mm))
    (hznorm : ‖z‖ = 1)
    (hzboxerr : ‖z - (((rootBox.1 : ℂ) + (rootBox.2 : ℂ) * Complex.I))‖ ≤ 1 / 10000000)
    (hboxnorm : ‖(((rootBox.1 : ℂ) + (rootBox.2 : ℂ) * Complex.I))‖ ≤ 1 + 1 / 100000)
    (hB : ∀ m : ℕ, 1 ≤ m → m ≤ 64 →
      ‖((m : ℂ)) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) -
        (((B m).1 : ℂ) + ((B m).2 : ℂ) * Complex.I)‖ ≤ 1 / 50000)
    (hlog : ∀ m : ℕ, 1 ≤ m → m ≤ 64 → |Real.log m - ((LC m : ℚ) : ℝ)| ≤ 1 / 100000)
    (hlogabs : ∀ m : ℕ, 1 ≤ m → m ≤ 64 → |Real.log m| ≤ 6)
    (hMle64 : q * N + (q - 1) ≤ 64) :
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
    let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2)
    let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gscale := fun (c : ℚ) (z : ℚ × ℚ) => (c*z.1, c*z.2)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let ginv := fun z : ℚ × ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2))
    let s : ℚ × ℚ := (1 / 2, t)
    let inv := ginv (gsub s (1, 0))
    let M : ℕ → ℕ := fun a => q*N + a
    let Rc : ℕ → ℕ → ℚ × ℚ := fun a r =>
      let A : ℚ := (M a : ℚ)/(q : ℚ)
      let Bc : ℚ := (q : ℚ)/(12 * (M a : ℚ))
      match r with
      | 0 => gadd (gadd (gscale A inv) ((1/2, 0) : ℚ×ℚ)) (gscale Bc s)
      | 1 => gadd (gscale (-A) (gmul inv inv)) ((Bc, 0) : ℚ×ℚ)
      | 2 => gscale (2*A) (gpow inv 3)
      | _ => gscale (-6*A) (gpow inv 4)
    let chiBox : ℕ → ℕ → ℚ × ℚ := fun k a => gpow rootBox ((k * e a) % mm)
    let Tpair : ℕ → ℕ → ℚ × ℚ := fun j a =>
      gadd ((Finset.range N).sum (fun n => gscale ((-(LC (q*n+a)))^j) (B (q*n+a))))
        (gmul (B (M a)) ((Finset.range (j+1)).sum
          (fun r => gscale ((Nat.choose j r : ℚ) * ((-(LC (M a)))^(j-r))) (Rc a r))))
    let Pbox : ℕ → ℕ → ℚ × ℚ := fun k j =>
      (Finset.Icc 1 (q - 1)).sum (fun a => gmul (chiBox k a) (Tpair j a))
    let c : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
    let P : ℕ → ℕ → ℂ := fun m j => (-(Real.log m : ℂ))^j * ((m:ℂ))^(-c)
    (∀ a ∈ Finset.Icc 1 (q - 1),
      ‖TC (Rc a 0)‖ ≤ 10 ∧ ‖TC (Rc a 1)‖ ≤ 17 ∧
      ‖TC (Rc a 2)‖ ≤ 64 ∧ ‖TC (Rc a 3)‖ ≤ 400) →
    (‖ (Finset.Icc 1 q).sum (fun a =>
          χ a * ((Finset.range N).sum (fun n => P (q*n+a) 0) +
            P (M a) 0 * TC (Rc a 0))) - TC (Pbox k 0)‖ ≤ 1 / 50) ∧
    (‖ (Finset.Icc 1 q).sum (fun a =>
          χ a * ((Finset.range N).sum (fun n => P (q*n+a) 1) +
            P (M a) 1 * TC (Rc a 0) + P (M a) 0 * TC (Rc a 1))) -
        TC (Pbox k 1)‖ ≤ 11 / 200) ∧
    (‖ (Finset.Icc 1 q).sum (fun a =>
          χ a * ((Finset.range N).sum (fun n => P (q*n+a) 2) +
            P (M a) 2 * TC (Rc a 0) + 2 * (P (M a) 1 * TC (Rc a 1)) +
            P (M a) 0 * TC (Rc a 2))) - TC (Pbox k 2)‖ ≤ 1 / 2) ∧
    (‖ (Finset.Icc 1 q).sum (fun a =>
          χ a * ((Finset.range N).sum (fun n => P (q*n+a) 3) +
            P (M a) 3 * TC (Rc a 0) + 3 * (P (M a) 2 * TC (Rc a 1)) +
            3 * (P (M a) 1 * TC (Rc a 2)) + P (M a) 0 * TC (Rc a 3))) -
        TC (Pbox k 3)‖ ≤ 5) := by
  intro TC gadd gsub gmul gscale gpow ginv s inv M Rc chiBox Tpair Pbox c P hR
  have hqGe : 13 ≤ q := by rcases hmm with h | h <;> omega
  have hqLe : q ≤ 17 := by rcases hmm with h | h <;> omega
  have hm16 : mm ≤ 16 := by rcases hmm with h | h <;> omega
  have hcpow_norm : ∀ m : ℕ, 1 ≤ m → ‖((m : ℂ)) ^ (-c)‖ ≤ 1 := by
    intro m hm1
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hbase : ((m : ℂ)) = ((m : ℝ) : ℂ) := by push_cast; ring
    rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos hmpos]
    have hre : (-c).re = -(1 / 2 : ℝ) := by simp [c]
    rw [hre, Real.rpow_neg hmpos.le]
    rw [show (m : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (m : ℝ) from
      (Real.sqrt_eq_rpow (m : ℝ)).symm]
    have hsqrt : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      norm_num
      exact_mod_cast hm1
    have hle := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hsqrt
    simpa [one_div] using hle
  have hPnorm : ∀ m j : ℕ, 1 ≤ m → m ≤ 64 → j ≤ 3 → ‖P m j‖ ≤ (6 : ℝ) ^ j := by
    intro m j hm1 hm64 hj
    dsimp only [P]
    rw [norm_mul, norm_pow]
    have hlog : ‖-(Real.log m : ℂ)‖ ≤ 6 := by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
      exact le_trans (hlogabs m hm1 hm64) (by norm_num)
    have h1 : ‖-(Real.log m : ℂ)‖ ^ j ≤ (6 : ℝ) ^ j :=
      pow_le_pow_left₀ (norm_nonneg _) hlog j
    have h2 : ‖((m : ℂ)) ^ (-c)‖ ≤ 1 := hcpow_norm m hm1
    calc ‖-(Real.log m : ℂ)‖ ^ j * ‖((m : ℂ)) ^ (-c)‖
        ≤ (6 : ℝ) ^ j * 1 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (6 : ℝ) ^ j := by ring
  have hMpos_le : ∀ a ∈ Finset.Icc 1 (q - 1), M a ≤ 64 := by
    intro a ha
    have haq : a ≤ q - 1 := (Finset.mem_Icc.mp ha).2
    dsimp only [M]
    omega
  have hm_le64 : ∀ m : ℕ, 1 ≤ m → m ≤ q * N + (q - 1) → m ≤ 64 := by
    intro m hm1 hmM; omega
  -- aligned Terr_all for each a
  have hTerr : ∀ a ∈ Finset.Icc 1 (q - 1),
      (‖((Finset.range N).sum (fun n => P (q*n+a) 0) +
          P (M a) 0 * TC (Rc a 0)) - TC (Tpair 0 a)‖ ≤ 1 / 1000) ∧
      (‖((Finset.range N).sum (fun n => P (q*n+a) 1) +
          P (M a) 1 * TC (Rc a 0) + P (M a) 0 * TC (Rc a 1)) -
        TC (Tpair 1 a)‖ ≤ 3 / 1000) ∧
      (‖((Finset.range N).sum (fun n => P (q*n+a) 2) +
          P (M a) 2 * TC (Rc a 0) + 2 * (P (M a) 1 * TC (Rc a 1)) +
          P (M a) 0 * TC (Rc a 2)) - TC (Tpair 2 a)‖ ≤ 1 / 40) ∧
      (‖((Finset.range N).sum (fun n => P (q*n+a) 3) +
          P (M a) 3 * TC (Rc a 0) + 3 * (P (M a) 2 * TC (Rc a 1)) +
          3 * (P (M a) 1 * TC (Rc a 2)) + P (M a) 0 * TC (Rc a 3)) -
        TC (Tpair 3 a)‖ ≤ 1 / 4) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haq : a ≤ q - 1 := (Finset.mem_Icc.mp ha).2
    have hMle : q * N + a ≤ 64 := by dsimp only [M] at *; omega
    have hRloc : ‖TC (Rc a 0)‖ ≤ 10 ∧ ‖TC (Rc a 1)‖ ≤ 17 ∧
        ‖TC (Rc a 2)‖ ≤ 64 ∧ ‖TC (Rc a 3)‖ ≤ 400 := hR a ha
    have hcall := Terr_all_m3v8 q N a hq hN ha1 haq t B LC
      (fun m hm1 hmM => hB m hm1 (by omega))
      (fun m hm1 hmM => hlog m hm1 (by omega))
      (fun m hm1 hmM => hlogabs m hm1 (by omega))
      (by simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv, s, M, inv, Rc] using hRloc.1)
      (by simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv, s, M, inv, Rc] using hRloc.2.1)
      (by simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv, s, M, inv, Rc] using hRloc.2.2.1)
      (by simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv, s, M, inv, Rc] using hRloc.2.2.2)
    simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv, s, M, inv, Rc, Tpair, c, P]
      using hcall
  -- Pbox expansion
  have hPbox : ∀ j, TC (Pbox k j) =
      (Finset.Icc 1 (q - 1)).sum (fun a =>
        TC (chiBox k a) * TC (Tpair j a)) := by
    intro j
    dsimp only [Pbox]
    have hsum := pair_sum_toC_z4q7 (Finset.Icc 1 (q - 1))
      (fun a => gmul (chiBox k a) (Tpair j a))
    have h1 : TC ((Finset.Icc 1 (q - 1)).sum
        (fun a => gmul (chiBox k a) (Tpair j a))) =
        (Finset.Icc 1 (q - 1)).sum (fun a => TC (gmul (chiBox k a) (Tpair j a))) := by
      simpa only [TC] using hsum
    rw [h1]
    refine Finset.sum_congr rfl ?_
    intro a ha
    have hmul := pair_mul_toC_z4q7 (chiBox k a) (Tpair j a)
    simpa only [TC, gmul] using hmul
  -- chi box errors
  have hchi_err : ∀ a ∈ Finset.Icc 1 (q - 1),
      ‖χ a - TC (chiBox k a)‖ ≤ 1 / 500000 := by
    intro a ha
    have hpow : ‖z ^ ((k * e a) % mm) - (TC rootBox) ^ ((k * e a) % mm)‖ ≤
        1 / 500000 := by
      apply chi_pow_box_error_m3v8 (n := (k * e a) % mm)
      · have hmpos : 0 < mm := by rcases hmm with h | h <;> omega
        have hlt := Nat.mod_lt (k * e a) hmpos
        omega
      · exact hznorm
      · exact hboxnorm
      · exact hzboxerr
    have hbox : TC (chiBox k a) = (TC rootBox) ^ ((k * e a) % mm) := by
      dsimp only [chiBox]
      have h := TC_powBox_m3v8 rootBox ((k * e a) % mm)
      simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv] using h
    have hχ := hχval a ha
    rw [hχ, hbox]
    exact hpow
  -- generic crude bound on Terr_all A_j
  have hAnorm : ∀ a ∈ Finset.Icc 1 (q - 1),
      (‖((Finset.range N).sum (fun n => P (q*n+a) 0) +
          P (M a) 0 * TC (Rc a 0))‖ ≤ 13) ∧
      (‖((Finset.range N).sum (fun n => P (q*n+a) 1) +
          P (M a) 1 * TC (Rc a 0) + P (M a) 0 * TC (Rc a 1))‖ ≤ 95) ∧
      (‖((Finset.range N).sum (fun n => P (q*n+a) 2) +
          P (M a) 2 * TC (Rc a 0) + 2 * (P (M a) 1 * TC (Rc a 1)) +
          P (M a) 0 * TC (Rc a 2))‖ ≤ 736) ∧
      (‖((Finset.range N).sum (fun n => P (q*n+a) 3) +
          P (M a) 3 * TC (Rc a 0) + 3 * (P (M a) 2 * TC (Rc a 1)) +
          3 * (P (M a) 1 * TC (Rc a 2)) + P (M a) 0 * TC (Rc a 3))‖ ≤ 6196) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haq : a ≤ q - 1 := (Finset.mem_Icc.mp ha).2
    have haM64 : M a ≤ 64 := hMpos_le a ha
    have hRloc := hR a ha
    have hP0 : ∀ m : ℕ, 1 ≤ m → m ≤ 64 → ‖P m 0‖ ≤ 1 := by
      intro m hm1 hm64
      simpa using hPnorm m 0 hm1 hm64 (by norm_num)
    have hP1 : ∀ m : ℕ, 1 ≤ m → m ≤ 64 → ‖P m 1‖ ≤ 6 := by
      intro m hm1 hm64
      simpa using hPnorm m 1 hm1 hm64 (by norm_num)
    have hP2 : ∀ m : ℕ, 1 ≤ m → m ≤ 64 → ‖P m 2‖ ≤ 36 := by
      intro m hm1 hm64
      have h := hPnorm m 2 hm1 hm64 (by norm_num)
      norm_num at h
      exact h
    have hP3 : ∀ m : ℕ, 1 ≤ m → m ≤ 64 → ‖P m 3‖ ≤ 216 := by
      intro m hm1 hm64
      have h := hPnorm m 3 hm1 hm64 (by norm_num)
      norm_num at h
      exact h
    have hsum0 : ‖(Finset.range N).sum (fun n => P (q*n+a) 0)‖ ≤ 3 := by
      refine (norm_sum_le _ _).trans ?_
      calc (∑ n ∈ Finset.range N, ‖P (q*n+a) 0‖)
          ≤ ∑ _n ∈ Finset.range N, (1 : ℝ) := by
            refine Finset.sum_le_sum ?_
            intro n hn
            have hnN := Finset.mem_range.mp hn
            have hm1 : 1 ≤ q*n + a := by
              have hqn0 : 0 ≤ q*n := Nat.zero_le _
              omega
            have hm64 : q*n + a ≤ 64 := by
              have : q*n ≤ q*N := Nat.mul_le_mul_left q (Nat.le_of_lt hnN)
              dsimp only [M] at haM64; omega
            exact hP0 (q*n+a) hm1 hm64
        _ = (N : ℝ) := by simp
        _ ≤ 3 := by exact_mod_cast hN
    have hsum1 : ‖(Finset.range N).sum (fun n => P (q*n+a) 1)‖ ≤ 18 := by
      refine (norm_sum_le _ _).trans ?_
      calc (∑ n ∈ Finset.range N, ‖P (q*n+a) 1‖)
          ≤ ∑ _n ∈ Finset.range N, (6 : ℝ) := by
            refine Finset.sum_le_sum ?_
            intro n hn
            have hnN := Finset.mem_range.mp hn
            have hm1 : 1 ≤ q*n + a := by
              have hqn0 : 0 ≤ q*n := Nat.zero_le _
              omega
            have hm64 : q*n + a ≤ 64 := by
              have : q*n ≤ q*N := Nat.mul_le_mul_left q (Nat.le_of_lt hnN)
              dsimp only [M] at haM64; omega
            exact hP1 (q*n+a) hm1 hm64
        _ = (N : ℝ) * 6 := by simp
        _ ≤ 18 := by
          have hNR : (N : ℝ) ≤ 3 := by exact_mod_cast hN
          linarith
    have hsum2 : ‖(Finset.range N).sum (fun n => P (q*n+a) 2)‖ ≤ 108 := by
      refine (norm_sum_le _ _).trans ?_
      calc (∑ n ∈ Finset.range N, ‖P (q*n+a) 2‖)
          ≤ ∑ _n ∈ Finset.range N, (36 : ℝ) := by
            refine Finset.sum_le_sum ?_
            intro n hn
            have hnN := Finset.mem_range.mp hn
            have hm1 : 1 ≤ q*n + a := by
              have hqn0 : 0 ≤ q*n := Nat.zero_le _
              omega
            have hm64 : q*n + a ≤ 64 := by
              have : q*n ≤ q*N := Nat.mul_le_mul_left q (Nat.le_of_lt hnN)
              dsimp only [M] at haM64; omega
            exact hP2 (q*n+a) hm1 hm64
        _ = (N : ℝ) * 36 := by simp
        _ ≤ 108 := by
          have hNR : (N : ℝ) ≤ 3 := by exact_mod_cast hN
          linarith
    have hsum3 : ‖(Finset.range N).sum (fun n => P (q*n+a) 3)‖ ≤ 648 := by
      refine (norm_sum_le _ _).trans ?_
      calc (∑ n ∈ Finset.range N, ‖P (q*n+a) 3‖)
          ≤ ∑ _n ∈ Finset.range N, (216 : ℝ) := by
            refine Finset.sum_le_sum ?_
            intro n hn
            have hnN := Finset.mem_range.mp hn
            have hm1 : 1 ≤ q*n + a := by
              have hqn0 : 0 ≤ q*n := Nat.zero_le _
              omega
            have hm64 : q*n + a ≤ 64 := by
              have : q*n ≤ q*N := Nat.mul_le_mul_left q (Nat.le_of_lt hnN)
              dsimp only [M] at haM64; omega
            exact hP3 (q*n+a) hm1 hm64
        _ = (N : ℝ) * 216 := by simp
        _ ≤ 648 := by
          have hNR : (N : ℝ) ≤ 3 := by exact_mod_cast hN
          linarith
    have haM1 : 1 ≤ M a := by dsimp only [M]; omega
    have hPM0 := hP0 (M a) haM1 haM64
    have hPM1 := hP1 (M a) haM1 haM64
    have hPM2 := hP2 (M a) haM1 haM64
    have hPM3 := hP3 (M a) haM1 haM64
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc ‖(Finset.range N).sum (fun n => P (q*n+a) 0) + P (M a) 0 * TC (Rc a 0)‖
          ≤ ‖(Finset.range N).sum (fun n => P (q*n+a) 0)‖ + ‖P (M a) 0 * TC (Rc a 0)‖ := norm_add_le _ _
        _ ≤ 3 + 1 * 10 := by
            gcongr
            rw [norm_mul]; exact mul_le_mul hPM0 hRloc.1 (norm_nonneg _) (by norm_num)
        _ ≤ 13 := by norm_num
    · calc ‖(Finset.range N).sum (fun n => P (q*n+a) 1) + P (M a) 1 * TC (Rc a 0) +
            P (M a) 0 * TC (Rc a 1)‖
          ≤ ‖(Finset.range N).sum (fun n => P (q*n+a) 1) + P (M a) 1 * TC (Rc a 0)‖ +
              ‖P (M a) 0 * TC (Rc a 1)‖ := norm_add_le _ _
        _ ≤ (‖(Finset.range N).sum (fun n => P (q*n+a) 1)‖ + ‖P (M a) 1 * TC (Rc a 0)‖) +
              ‖P (M a) 0 * TC (Rc a 1)‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ 18 + (6 * 10 + 1 * 17) := by
            have h1 : ‖P (M a) 1 * TC (Rc a 0)‖ ≤ 6 * 10 := by
              rw [norm_mul]; exact mul_le_mul hPM1 hRloc.1 (norm_nonneg _) (by norm_num)
            have h2 : ‖P (M a) 0 * TC (Rc a 1)‖ ≤ 1 * 17 := by
              rw [norm_mul]; exact mul_le_mul hPM0 hRloc.2.1 (norm_nonneg _) (by norm_num)
            linarith
        _ ≤ 95 := by norm_num
    · calc ‖(Finset.range N).sum (fun n => P (q*n+a) 2) + P (M a) 2 * TC (Rc a 0) +
            2 * (P (M a) 1 * TC (Rc a 1)) + P (M a) 0 * TC (Rc a 2)‖
          ≤ ‖(Finset.range N).sum (fun n => P (q*n+a) 2) + P (M a) 2 * TC (Rc a 0) +
              2 * (P (M a) 1 * TC (Rc a 1))‖ + ‖P (M a) 0 * TC (Rc a 2)‖ := norm_add_le _ _
        _ ≤ (‖(Finset.range N).sum (fun n => P (q*n+a) 2) + P (M a) 2 * TC (Rc a 0)‖ +
              ‖2 * (P (M a) 1 * TC (Rc a 1))‖) + ‖P (M a) 0 * TC (Rc a 2)‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ ((‖(Finset.range N).sum (fun n => P (q*n+a) 2)‖ +
              ‖P (M a) 2 * TC (Rc a 0)‖) +
              ‖2 * (P (M a) 1 * TC (Rc a 1))‖) + ‖P (M a) 0 * TC (Rc a 2)‖ := by
            have h := norm_add_le ((Finset.range N).sum (fun n => P (q*n+a) 2))
              (P (M a) 2 * TC (Rc a 0))
            linarith
        _ ≤ 108 + (36 * 10 + 2 * (6 * 17) + 1 * 64) := by
            have h1 : ‖P (M a) 2 * TC (Rc a 0)‖ ≤ 36 * 10 := by
              rw [norm_mul]; exact mul_le_mul hPM2 hRloc.1 (norm_nonneg _) (by norm_num)
            have h2 : ‖2 * (P (M a) 1 * TC (Rc a 1))‖ ≤ 2 * (6 * 17) := by
              rw [norm_mul, norm_mul, Complex.norm_ofNat]
              have := mul_le_mul hPM1 hRloc.2.1 (norm_nonneg _) (by norm_num)
              nlinarith [this]
            have h3 : ‖P (M a) 0 * TC (Rc a 2)‖ ≤ 1 * 64 := by
              rw [norm_mul]; exact mul_le_mul hPM0 hRloc.2.2.1 (norm_nonneg _) (by norm_num)
            linarith
        _ ≤ 736 := by norm_num
    · calc ‖(Finset.range N).sum (fun n => P (q*n+a) 3) + P (M a) 3 * TC (Rc a 0) +
            3 * (P (M a) 2 * TC (Rc a 1)) + 3 * (P (M a) 1 * TC (Rc a 2)) +
            P (M a) 0 * TC (Rc a 3)‖
          ≤ ‖(Finset.range N).sum (fun n => P (q*n+a) 3) + P (M a) 3 * TC (Rc a 0) +
              3 * (P (M a) 2 * TC (Rc a 1)) + 3 * (P (M a) 1 * TC (Rc a 2))‖ +
              ‖P (M a) 0 * TC (Rc a 3)‖ := norm_add_le _ _
        _ ≤ (‖(Finset.range N).sum (fun n => P (q*n+a) 3) + P (M a) 3 * TC (Rc a 0) +
              3 * (P (M a) 2 * TC (Rc a 1))‖ +
              ‖3 * (P (M a) 1 * TC (Rc a 2))‖) + ‖P (M a) 0 * TC (Rc a 3)‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ ((‖(Finset.range N).sum (fun n => P (q*n+a) 3) + P (M a) 3 * TC (Rc a 0)‖ +
              ‖3 * (P (M a) 2 * TC (Rc a 1))‖) +
              ‖3 * (P (M a) 1 * TC (Rc a 2))‖) + ‖P (M a) 0 * TC (Rc a 3)‖ := by
            have h := norm_add_le
              ((Finset.range N).sum (fun n => P (q*n+a) 3) + P (M a) 3 * TC (Rc a 0))
              (3 * (P (M a) 2 * TC (Rc a 1)))
            linarith
        _ ≤ (((‖(Finset.range N).sum (fun n => P (q*n+a) 3)‖ +
              ‖P (M a) 3 * TC (Rc a 0)‖) +
              ‖3 * (P (M a) 2 * TC (Rc a 1))‖) +
              ‖3 * (P (M a) 1 * TC (Rc a 2))‖) + ‖P (M a) 0 * TC (Rc a 3)‖ := by
            have h := norm_add_le ((Finset.range N).sum (fun n => P (q*n+a) 3))
              (P (M a) 3 * TC (Rc a 0))
            linarith
        _ ≤ 648 + (216 * 10 + 3 * (36 * 17) + 3 * (6 * 64) + 1 * 400) := by
            have h1 : ‖P (M a) 3 * TC (Rc a 0)‖ ≤ 216 * 10 := by
              rw [norm_mul]; exact mul_le_mul hPM3 hRloc.1 (norm_nonneg _) (by norm_num)
            have h2 : ‖3 * (P (M a) 2 * TC (Rc a 1))‖ ≤ 3 * (36 * 17) := by
              rw [norm_mul, norm_mul, Complex.norm_ofNat]
              have := mul_le_mul hPM2 hRloc.2.1 (norm_nonneg _) (by norm_num)
              nlinarith [this]
            have h3 : ‖3 * (P (M a) 1 * TC (Rc a 2))‖ ≤ 3 * (6 * 64) := by
              rw [norm_mul, norm_mul, Complex.norm_ofNat]
              have := mul_le_mul hPM1 hRloc.2.2.1 (norm_nonneg _) (by norm_num)
              nlinarith [this]
            have h4 : ‖P (M a) 0 * TC (Rc a 3)‖ ≤ 1 * 400 := by
              rw [norm_mul]; exact mul_le_mul hPM0 hRloc.2.2.2 (norm_nonneg _) (by norm_num)
            linarith
        _ ≤ 6196 := by norm_num
  -- TC(Tpair) bounds from A_j and Terr_all
  have hTp0 : ∀ a ∈ Finset.Icc 1 (q - 1), ‖TC (Tpair 0 a)‖ ≤ 30 := by
    intro a ha
    have hA := (hTerr a ha).1
    have hAn := (hAnorm a ha).1
    have hsub : TC (Tpair 0 a) =
        ((Finset.range N).sum (fun n => P (q*n+a) 0) + P (M a) 0 * TC (Rc a 0)) -
        (((Finset.range N).sum (fun n => P (q*n+a) 0) + P (M a) 0 * TC (Rc a 0)) -
          TC (Tpair 0 a)) := by ring
    rw [hsub]
    exact (norm_sub_le _ _).trans (by linarith)
  have hTp1 : ∀ a ∈ Finset.Icc 1 (q - 1), ‖TC (Tpair 1 a)‖ ≤ 100 := by
    intro a ha
    have hA := (hTerr a ha).2.1
    have hAn := (hAnorm a ha).2.1
    have hsub : TC (Tpair 1 a) =
        ((Finset.range N).sum (fun n => P (q*n+a) 1) + P (M a) 1 * TC (Rc a 0) +
          P (M a) 0 * TC (Rc a 1)) -
        (((Finset.range N).sum (fun n => P (q*n+a) 1) + P (M a) 1 * TC (Rc a 0) +
          P (M a) 0 * TC (Rc a 1)) - TC (Tpair 1 a)) := by ring
    rw [hsub]
    exact (norm_sub_le _ _).trans (by linarith)
  have hTp2 : ∀ a ∈ Finset.Icc 1 (q - 1), ‖TC (Tpair 2 a)‖ ≤ 800 := by
    intro a ha
    have hA := (hTerr a ha).2.2.1
    have hAn := (hAnorm a ha).2.2.1
    have hsub : TC (Tpair 2 a) =
        ((Finset.range N).sum (fun n => P (q*n+a) 2) + P (M a) 2 * TC (Rc a 0) +
          2 * (P (M a) 1 * TC (Rc a 1)) + P (M a) 0 * TC (Rc a 2)) -
        (((Finset.range N).sum (fun n => P (q*n+a) 2) + P (M a) 2 * TC (Rc a 0) +
          2 * (P (M a) 1 * TC (Rc a 1)) + P (M a) 0 * TC (Rc a 2)) -
          TC (Tpair 2 a)) := by ring
    rw [hsub]
    exact (norm_sub_le _ _).trans (by linarith)
  have hTp3 : ∀ a ∈ Finset.Icc 1 (q - 1), ‖TC (Tpair 3 a)‖ ≤ 7000 := by
    intro a ha
    have hA := (hTerr a ha).2.2.2
    have hAn := (hAnorm a ha).2.2.2
    have hsub : TC (Tpair 3 a) =
        ((Finset.range N).sum (fun n => P (q*n+a) 3) + P (M a) 3 * TC (Rc a 0) +
          3 * (P (M a) 2 * TC (Rc a 1)) + 3 * (P (M a) 1 * TC (Rc a 2)) +
          P (M a) 0 * TC (Rc a 3)) -
        (((Finset.range N).sum (fun n => P (q*n+a) 3) + P (M a) 3 * TC (Rc a 0) +
          3 * (P (M a) 2 * TC (Rc a 1)) + 3 * (P (M a) 1 * TC (Rc a 2)) +
          P (M a) 0 * TC (Rc a 3)) - TC (Tpair 3 a)) := by ring
    rw [hsub]
    exact (norm_sub_le _ _).trans (by linarith)
  -- reduce sums over Icc 1 q to Icc 1 (q-1)
  have hχnorm : ∀ a ∈ Finset.Icc 1 (q - 1), ‖χ a‖ ≤ 1 := by
    intro a ha
    exact χ.norm_le_one a
  have hsum0q : (Finset.Icc 1 q).sum (fun a =>
        χ a * ((Finset.range N).sum (fun n => P (q*n+a) 0) +
          P (M a) 0 * TC (Rc a 0))) =
      (Finset.Icc 1 (q - 1)).sum (fun a =>
        χ a * ((Finset.range N).sum (fun n => P (q*n+a) 0) +
          P (M a) 0 * TC (Rc a 0))) := by
    apply sum_elim_last_m3v8 (by omega)
    rw [hchiq, zero_mul]
  have hsum1q : (Finset.Icc 1 q).sum (fun a =>
        χ a * ((Finset.range N).sum (fun n => P (q*n+a) 1) +
          P (M a) 1 * TC (Rc a 0) + P (M a) 0 * TC (Rc a 1))) =
      (Finset.Icc 1 (q - 1)).sum (fun a =>
        χ a * ((Finset.range N).sum (fun n => P (q*n+a) 1) +
          P (M a) 1 * TC (Rc a 0) + P (M a) 0 * TC (Rc a 1))) := by
    apply sum_elim_last_m3v8 (by omega)
    rw [hchiq, zero_mul]
  have hsum2q : (Finset.Icc 1 q).sum (fun a =>
        χ a * ((Finset.range N).sum (fun n => P (q*n+a) 2) +
          P (M a) 2 * TC (Rc a 0) + 2 * (P (M a) 1 * TC (Rc a 1)) +
          P (M a) 0 * TC (Rc a 2))) =
      (Finset.Icc 1 (q - 1)).sum (fun a =>
        χ a * ((Finset.range N).sum (fun n => P (q*n+a) 2) +
          P (M a) 2 * TC (Rc a 0) + 2 * (P (M a) 1 * TC (Rc a 1)) +
          P (M a) 0 * TC (Rc a 2))) := by
    apply sum_elim_last_m3v8 (by omega)
    rw [hchiq, zero_mul]
  have hsum3q : (Finset.Icc 1 q).sum (fun a =>
        χ a * ((Finset.range N).sum (fun n => P (q*n+a) 3) +
          P (M a) 3 * TC (Rc a 0) + 3 * (P (M a) 2 * TC (Rc a 1)) +
          3 * (P (M a) 1 * TC (Rc a 2)) + P (M a) 0 * TC (Rc a 3))) =
      (Finset.Icc 1 (q - 1)).sum (fun a =>
        χ a * ((Finset.range N).sum (fun n => P (q*n+a) 3) +
          P (M a) 3 * TC (Rc a 0) + 3 * (P (M a) 2 * TC (Rc a 1)) +
          3 * (P (M a) 1 * TC (Rc a 2)) + P (M a) 0 * TC (Rc a 3))) := by
    apply sum_elim_last_m3v8 (by omega)
    rw [hchiq, zero_mul]
  have hcard : ((Finset.Icc 1 (q - 1)).card : ℝ) ≤ 16 := by
    have hc : (Finset.Icc 1 (q - 1)).card = q - 1 := by
      rw [Nat.card_Icc]; omega
    rw [hc]; have : q ≤ 17 := hqLe; exact_mod_cast (show q - 1 ≤ 16 by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsum0q, hPbox 0]
    have h := sum_compare_m3v8 (Finset.Icc 1 (q-1)) (fun a => χ a)
      (fun a => (Finset.range N).sum (fun n => P (q*n+a) 0) + P (M a) 0 * TC (Rc a 0))
      (fun a => TC (chiBox k a)) (fun a => TC (Tpair 0 a))
      (ε := 1 / 1000) (δ := 1 / 500000) (M := 30)
      (by norm_num) (by norm_num) (by norm_num) hχnorm
      (fun a ha => (hTerr a ha).1) hchi_err hTp0
    refine h.trans ?_
    have hc0 : ((Finset.Icc 1 (q-1)).card : ℝ) ≤ 16 := hcard
    nlinarith [hc0]
  · rw [hsum1q, hPbox 1]
    have h := sum_compare_m3v8 (Finset.Icc 1 (q-1)) (fun a => χ a)
      (fun a => (Finset.range N).sum (fun n => P (q*n+a) 1) + P (M a) 1 * TC (Rc a 0) + P (M a) 0 * TC (Rc a 1))
      (fun a => TC (chiBox k a)) (fun a => TC (Tpair 1 a))
      (ε := 3 / 1000) (δ := 1 / 500000) (M := 100)
      (by norm_num) (by norm_num) (by norm_num) hχnorm
      (fun a ha => (hTerr a ha).2.1) hchi_err hTp1
    refine h.trans ?_
    have hc0 : ((Finset.Icc 1 (q-1)).card : ℝ) ≤ 16 := hcard
    nlinarith [hc0]
  · rw [hsum2q, hPbox 2]
    have h := sum_compare_m3v8 (Finset.Icc 1 (q-1)) (fun a => χ a)
      (fun a => (Finset.range N).sum (fun n => P (q*n+a) 2) + P (M a) 2 * TC (Rc a 0) + 2 * (P (M a) 1 * TC (Rc a 1)) + P (M a) 0 * TC (Rc a 2))
      (fun a => TC (chiBox k a)) (fun a => TC (Tpair 2 a))
      (ε := 1 / 40) (δ := 1 / 500000) (M := 800)
      (by norm_num) (by norm_num) (by norm_num) hχnorm
      (fun a ha => (hTerr a ha).2.2.1) hchi_err hTp2
    refine h.trans ?_
    have hc0 : ((Finset.Icc 1 (q-1)).card : ℝ) ≤ 16 := hcard
    nlinarith [hc0]
  · rw [hsum3q, hPbox 3]
    have h := sum_compare_m3v8 (Finset.Icc 1 (q-1)) (fun a => χ a)
      (fun a => (Finset.range N).sum (fun n => P (q*n+a) 3) + P (M a) 3 * TC (Rc a 0) + 3 * (P (M a) 2 * TC (Rc a 1)) + 3 * (P (M a) 1 * TC (Rc a 2)) + P (M a) 0 * TC (Rc a 3))
      (fun a => TC (chiBox k a)) (fun a => TC (Tpair 3 a))
      (ε := 1 / 4) (δ := 1 / 500000) (M := 7000)
      (by norm_num) (by norm_num) (by norm_num) hχnorm
      (fun a ha => (hTerr a ha).2.2.2) hchi_err hTp3
    refine h.trans ?_
    have hc0 : ((Finset.Icc 1 (q-1)).card : ℝ) ≤ 16 := hcard
    nlinarith [hc0]

private lemma log_le_four_of_le51_m3v8 {m : ℕ} (hm1 : 1 ≤ m) (hm51 : m ≤ 51) :
    Real.log m ≤ 4 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmono : Real.log (m : ℝ) ≤ Real.log 51 :=
    Real.log_le_log hmR (by exact_mod_cast hm51)
  have hexp4 : (51 : ℝ) < Real.exp 4 := by
    have h1 : (2718281828 / 1000000000 : ℝ) < Real.exp 1 := by
      have h := Real.exp_one_gt_d9
      norm_num at h ⊢
      linarith
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      simpa using Real.exp_nat_mul (1 : ℝ) 4
    rw [h4]
    have hpow : (51 : ℝ) < (2718281828 / 1000000000 : ℝ) ^ 4 := by norm_num
    have hpos : (0 : ℝ) ≤ (2718281828 / 1000000000 : ℝ) := by norm_num
    have hpowmono : (2718281828 / 1000000000 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 :=
      pow_le_pow_left₀ hpos (le_of_lt h1) 4
    linarith
  have hlog51 : Real.log 51 < 4 := by
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 51) hexp4
    rwa [Real.log_exp] at h
  linarith

private lemma Ta2_norm_le_m3v8 (q N a : ℕ) (hq13 : 13 ≤ q) (hq17 : q ≤ 17)
    (hN1 : 1 ≤ N) (hN3 : N ≤ 3) (ha1 : 1 ≤ a) (haq : a ≤ q - 1)
    {z : ℂ} (hzre : 2 / 5 ≤ z.re) (hM51 : q*N + a ≤ 51)
    {r0 r1 r2 : ℝ} (hr0 : ‖(((q*N+a:ℕ):ℂ)) / (q:ℂ) * (z - 1)⁻¹ + 1 / 2 +
        (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ))))‖ ≤ r0)
    (hr1 : ‖-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
        (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ))))‖ ≤ r1)
    (hr2 : ‖2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^3)⁻¹‖ ≤ r2)
    (hMpow : ‖((q*N+a:ℕ):ℂ)^(-z)‖ ≤ 1 / 3)
    (hr0n : 0 ≤ r0) (hr1n : 0 ≤ r1) (hr2n : 0 ≤ r2) :
    ‖(Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ))^2 * (((q*n+a:ℕ):ℂ))^(-z)) +
        ((-(Real.log (q*N+a) : ℂ))^2 * (((q*N+a:ℕ):ℂ))^(-z)) *
          (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
            (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ))))) +
        2 * ((-(Real.log (q*N+a) : ℂ) * (((q*N+a:ℕ):ℂ))^(-z)) *
          (-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
            (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ)))))) +
        (((q*N+a:ℕ):ℂ))^(-z) *
          (2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^3)⁻¹)‖ ≤
      (N : ℝ) * 16 + (16 * r0 + 8 * r1 + r2) / 3 := by
  have hm_le51 : ∀ n ∈ Finset.range N, 1 ≤ q*n + a ∧ q*n + a ≤ 51 := by
    intro n hn
    have hnN := Finset.mem_range.mp hn
    have h1 : 1 ≤ q*n + a := by
      have hqn0 : 0 ≤ q*n := Nat.zero_le _
      omega
    have h2 : q*n + a ≤ 51 := by
      have hn1 : n ≤ N - 1 := by omega
      have hq1 : q*n ≤ q*(N-1) := Nat.mul_le_mul_left q hn1
      have hq2 : q*(N-1) ≤ q*2 := Nat.mul_le_mul_left q (by omega)
      have hq3 : q*2 ≤ 34 := by omega
      omega
    exact ⟨h1, h2⟩
  have hmlog : ∀ n ∈ Finset.range N,
      ‖((-(Real.log (q*n+a) : ℂ))^2 * (((q*n+a:ℕ):ℂ))^(-z))‖ ≤ 16 := by
    intro n hn
    obtain ⟨hm1, hm51⟩ := hm_le51 n hn
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hlog : |Real.log (q*n+a)| ≤ 4 := by
      rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hm1))]
      simpa only [Nat.cast_add, Nat.cast_mul] using log_le_four_of_le51_m3v8 (m := q*n+a) hm1 hm51
    have hpow : ‖((q*n+a:ℕ):ℂ)^(-z)‖ ≤ 1 :=
      nat_cpow_norm_le_one_z4q7 (q*n+a) hm1 z (by linarith)
    have hlog2 : |Real.log (q*n+a)| ^ 2 ≤ 16 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hlog 2
      norm_num at this ⊢
      exact this
    calc |Real.log (q*n+a)| ^ 2 * ‖((q*n+a:ℕ):ℂ)^(-z)‖
        ≤ 16 * 1 := mul_le_mul hlog2 hpow (norm_nonneg _) (by norm_num)
      _ = 16 := by ring
  have hsumb : ‖(Finset.range N).sum (fun n =>
        (-(Real.log (q*n+a) : ℂ))^2 * (((q*n+a:ℕ):ℂ))^(-z))‖ ≤ (N : ℝ) * 16 := by
    refine (norm_sum_le _ _).trans ?_
    calc (∑ n ∈ Finset.range N,
          ‖(-(Real.log (q*n+a) : ℂ))^2 * (((q*n+a:ℕ):ℂ))^(-z)‖)
        ≤ ∑ _n ∈ Finset.range N, (16 : ℝ) := Finset.sum_le_sum hmlog
      _ = (N : ℝ) * 16 := by simp
  have hlogM_le : Real.log (q*N+a) ≤ 4 := by
    have h1 : 1 ≤ q*N + a := by
      have hqNpos : 0 < q*N := Nat.mul_pos (by omega) (by omega)
      omega
    have h := log_le_four_of_le51_m3v8 (m := q*N+a) h1 hM51
    simpa only [Nat.cast_add, Nat.cast_mul] using h
  have hlogMabs : |Real.log (q*N+a)| ≤ 4 := by
    rw [abs_of_nonneg (Real.log_nonneg (by
      have hqNpos : 0 < q*N := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast (show 1 ≤ q*N+a by omega)))]
    exact hlogM_le
  have hMpow2 : ‖((-(Real.log (q*N+a) : ℂ))^2 * (((q*N+a:ℕ):ℂ))^(-z))‖ ≤
      16 * (1 / 3) := by
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hlog2 : |Real.log (q*N+a)| ^ 2 ≤ 16 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hlogMabs 2
      norm_num at this ⊢; exact this
    exact mul_le_mul hlog2 hMpow (norm_nonneg _) (by norm_num)
  have hterm1 : ‖((-(Real.log (q*N+a) : ℂ))^2 * (((q*N+a:ℕ):ℂ))^(-z)) *
        (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
          (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ)))))‖ ≤ 16 * r0 / 3 := by
    rw [norm_mul]
    calc ‖((-(Real.log (q*N+a) : ℂ))^2 * (((q*N+a:ℕ):ℂ))^(-z))‖ *
          ‖((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
            (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ))))‖
        ≤ (16 * (1 / 3)) * r0 := mul_le_mul hMpow2 hr0 (norm_nonneg _) (by norm_num)
      _ = 16 * r0 / 3 := by ring
  have hM1norm : ‖-(Real.log (q*N+a) : ℂ) * (((q*N+a:ℕ):ℂ))^(-z)‖ ≤ 4 * (1 / 3) := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hlogMabs hMpow (norm_nonneg _) (by norm_num)
  have hterm2 : ‖2 * ((-(Real.log (q*N+a) : ℂ) * (((q*N+a:ℕ):ℂ))^(-z)) *
        (-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
          (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ))))))‖ ≤ 8 * r1 / 3 := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    calc (2 : ℝ) * (‖-(Real.log (q*N+a) : ℂ) * (((q*N+a:ℕ):ℂ))^(-z)‖ *
          ‖-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
            (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ))))‖)
        ≤ 2 * ((4 * (1 / 3)) * r1) := by
          gcongr
      _ = 8 * r1 / 3 := by ring
  have hterm3 : ‖(((q*N+a:ℕ):ℂ))^(-z) *
        (2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^3)⁻¹)‖ ≤ r2 / 3 := by
    rw [norm_mul]
    calc ‖((q*N+a:ℕ):ℂ)^(-z)‖ *
          ‖2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^3)⁻¹‖
        ≤ (1 / 3) * r2 := mul_le_mul hMpow hr2 (norm_nonneg _) (by norm_num)
      _ = r2 / 3 := by ring
  have htri1 : ‖(Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ))^2 * (((q*n+a:ℕ):ℂ))^(-z)) +
      ((-(Real.log (q*N+a) : ℂ))^2 * (((q*N+a:ℕ):ℂ))^(-z)) *
        (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
          (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ))))) +
      2 * ((-(Real.log (q*N+a) : ℂ) * (((q*N+a:ℕ):ℂ))^(-z)) *
        (-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
          (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ)))))) +
      (((q*N+a:ℕ):ℂ))^(-z) *
        (2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^3)⁻¹)‖ ≤
      (N : ℝ) * 16 + 16 * r0 / 3 + 8 * r1 / 3 + r2 / 3 := by
    have h1 := norm_add_le
      ((Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ))^2 * (((q*n+a:ℕ):ℂ))^(-z)) +
        ((-(Real.log (q*N+a) : ℂ))^2 * (((q*N+a:ℕ):ℂ))^(-z)) *
          (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
            (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ))))))
      (2 * ((-(Real.log (q*N+a) : ℂ) * (((q*N+a:ℕ):ℂ))^(-z)) *
        (-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
          (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ)))))))
    have h2 := norm_add_le
      ((Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ))^2 * (((q*n+a:ℕ):ℂ))^(-z)))
      (((-(Real.log (q*N+a) : ℂ))^2 * (((q*N+a:ℕ):ℂ))^(-z)) *
        (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
          (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ))))))
    have h3 := norm_add_le
      (((Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ))^2 * (((q*n+a:ℕ):ℂ))^(-z)) +
        ((-(Real.log (q*N+a) : ℂ))^2 * (((q*N+a:ℕ):ℂ))^(-z)) *
          (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
            (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ)))))) +
        2 * ((-(Real.log (q*N+a) : ℂ) * (((q*N+a:ℕ):ℂ))^(-z)) *
          (-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
            (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ)))))))
      (((q*N+a:ℕ):ℂ)^(-z) * (2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^3)⁻¹))
    linarith [hsumb, hterm1, hterm2, hterm3, h1, h2, h3]
  refine htri1.trans ?_
  ring_nf
  exact le_rfl

private lemma Ta3_norm_le_m3v8 (q N a : ℕ) (hq13 : 13 ≤ q) (hq17 : q ≤ 17)
    (hN1 : 1 ≤ N) (hN3 : N ≤ 3) (ha1 : 1 ≤ a) (haq : a ≤ q - 1)
    {z : ℂ} (hzre : 2 / 5 ≤ z.re) (hM51 : q*N + a ≤ 51)
    {r0 r1 r2 r3 : ℝ}
    (hr0 : ‖(((q*N+a:ℕ):ℂ)) / (q:ℂ) * (z - 1)⁻¹ + 1 / 2 +
        (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ))))‖ ≤ r0)
    (hr1 : ‖-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
        (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ))))‖ ≤ r1)
    (hr2 : ‖2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^3)⁻¹‖ ≤ r2)
    (hr3 : ‖-6 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^4)⁻¹‖ ≤ r3)
    (hMpow : ‖((q*N+a:ℕ):ℂ)^(-z)‖ ≤ 1 / 4) :
    ‖(Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ))^3 * (((q*n+a:ℕ):ℂ))^(-z)) +
        ((-(Real.log (q*N+a) : ℂ))^3 * (((q*N+a:ℕ):ℂ))^(-z)) *
          (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
            (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ))))) +
        3 * (((-(Real.log (q*N+a) : ℂ))^2 * (((q*N+a:ℕ):ℂ))^(-z)) *
          (-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
            (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ)))))) +
        3 * ((-(Real.log (q*N+a) : ℂ) * (((q*N+a:ℕ):ℂ))^(-z)) *
          (2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^3)⁻¹)) +
        (((q*N+a:ℕ):ℂ))^(-z) *
          (-6 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^4)⁻¹)‖ ≤
      (N : ℝ) * 64 + (64 * r0 + 48 * r1 + 12 * r2 + r3) / 4 := by
  have hm_le51 : ∀ n ∈ Finset.range N, 1 ≤ q*n + a ∧ q*n + a ≤ 51 := by
    intro n hn
    have hnN := Finset.mem_range.mp hn
    have h1 : 1 ≤ q*n + a := by
      have hqn0 : 0 ≤ q*n := Nat.zero_le _
      omega
    have h2 : q*n + a ≤ 51 := by
      have hn1 : n ≤ N - 1 := by omega
      have hq1 : q*n ≤ q*(N-1) := Nat.mul_le_mul_left q hn1
      have hq2 : q*(N-1) ≤ q*2 := Nat.mul_le_mul_left q (by omega)
      have hq3 : q*2 ≤ 34 := by omega
      omega
    exact ⟨h1, h2⟩
  have hmlog : ∀ n ∈ Finset.range N,
      ‖((-(Real.log (q*n+a) : ℂ))^3 * (((q*n+a:ℕ):ℂ))^(-z))‖ ≤ 64 := by
    intro n hn
    obtain ⟨hm1, hm51⟩ := hm_le51 n hn
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hlog : |Real.log (q*n+a)| ≤ 4 := by
      rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hm1))]
      simpa only [Nat.cast_add, Nat.cast_mul] using log_le_four_of_le51_m3v8 (m := q*n+a) hm1 hm51
    have hpow : ‖((q*n+a:ℕ):ℂ)^(-z)‖ ≤ 1 :=
      nat_cpow_norm_le_one_z4q7 (q*n+a) hm1 z (by linarith)
    have hlog3 : |Real.log (q*n+a)| ^ 3 ≤ 64 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hlog 3
      norm_num at this ⊢; exact this
    calc |Real.log (q*n+a)| ^ 3 * ‖((q*n+a:ℕ):ℂ)^(-z)‖
        ≤ 64 * 1 := mul_le_mul hlog3 hpow (norm_nonneg _) (by norm_num)
      _ = 64 := by ring
  have hsumb : ‖(Finset.range N).sum (fun n =>
        (-(Real.log (q*n+a) : ℂ))^3 * (((q*n+a:ℕ):ℂ))^(-z))‖ ≤ (N : ℝ) * 64 := by
    refine (norm_sum_le _ _).trans ?_
    calc (∑ n ∈ Finset.range N,
          ‖(-(Real.log (q*n+a) : ℂ))^3 * (((q*n+a:ℕ):ℂ))^(-z)‖)
        ≤ ∑ _n ∈ Finset.range N, (64 : ℝ) := Finset.sum_le_sum hmlog
      _ = (N : ℝ) * 64 := by simp
  have hlogM_le : Real.log (q*N+a) ≤ 4 := by
    have h1 : 1 ≤ q*N + a := by
      have hqNpos : 0 < q*N := Nat.mul_pos (by omega) (by omega)
      omega
    have h := log_le_four_of_le51_m3v8 (m := q*N+a) h1 hM51
    simpa only [Nat.cast_add, Nat.cast_mul] using h
  have hlogMabs : |Real.log (q*N+a)| ≤ 4 := by
    rw [abs_of_nonneg (Real.log_nonneg (by
      have hqNpos : 0 < q*N := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast (show 1 ≤ q*N+a by omega)))]
    exact hlogM_le
  have hMpow3 : ‖(((-(Real.log (q*N+a) : ℂ))^3) * (((q*N+a:ℕ):ℂ))^(-z))‖ ≤
      64 * (1 / 4) := by
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hlog3 : |Real.log (q*N+a)| ^ 3 ≤ 64 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hlogMabs 3
      norm_num at this ⊢; exact this
    exact mul_le_mul hlog3 hMpow (norm_nonneg _) (by norm_num)
  have hMpow2 : ‖((-(Real.log (q*N+a) : ℂ))^2) * (((q*N+a:ℕ):ℂ))^(-z)‖ ≤
      16 * (1 / 4) := by
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hlog2 : |Real.log (q*N+a)| ^ 2 ≤ 16 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hlogMabs 2
      norm_num at this ⊢; exact this
    exact mul_le_mul hlog2 hMpow (norm_nonneg _) (by norm_num)
  have hMpow1 : ‖(-(Real.log (q*N+a) : ℂ)) * (((q*N+a:ℕ):ℂ))^(-z)‖ ≤
      4 * (1 / 4) := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hlogMabs hMpow (norm_nonneg _) (by norm_num)
  have ht1 : ‖(((-(Real.log (q*N+a) : ℂ))^3) * (((q*N+a:ℕ):ℂ))^(-z)) *
        (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
          (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ)))))‖ ≤ 64 * r0 / 4 := by
    rw [norm_mul]
    calc _ ≤ (64 * (1 / 4)) * r0 := mul_le_mul hMpow3 hr0 (norm_nonneg _) (by norm_num)
      _ = 64 * r0 / 4 := by ring
  have ht2 : ‖3 * (((-(Real.log (q*N+a) : ℂ))^2) * (((q*N+a:ℕ):ℂ))^(-z) *
        (-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
          (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ))))))‖ ≤ 48 * r1 / 4 := by
    rw [norm_mul, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]
    have hR1 := hr1
    have : ‖(((-(Real.log (q*N+a) : ℂ))^2) * (((q*N+a:ℕ):ℂ))^(-z))‖ *
        ‖-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
          (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ))))‖ ≤ (16 * (1 / 4)) * r1 :=
      mul_le_mul hMpow2 hr1 (norm_nonneg _) (by norm_num)
    calc 3 * (‖((-(Real.log (q*N+a) : ℂ))^2 * ((q*N+a:ℕ):ℂ)^(-z))‖ *
          ‖-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
            (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ))))‖)
        ≤ 3 * ((16 * (1 / 4)) * r1) := by gcongr
      _ = 48 * r1 / 4 := by ring
  have ht3 : ‖3 * ((-(Real.log (q*N+a) : ℂ) * (((q*N+a:ℕ):ℂ))^(-z)) *
        (2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^3)⁻¹))‖ ≤ 12 * r2 / 4 := by
    rw [norm_mul, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]
    have : ‖(-(Real.log (q*N+a) : ℂ) * (((q*N+a:ℕ):ℂ))^(-z))‖ *
        ‖2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^3)⁻¹‖ ≤ (4 * (1 / 4)) * r2 :=
      mul_le_mul hMpow1 hr2 (norm_nonneg _) (by norm_num)
    calc 3 * (‖-(Real.log (q*N+a) : ℂ) * ((q*N+a:ℕ):ℂ)^(-z)‖ *
          ‖2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^3)⁻¹‖)
        ≤ 3 * ((4 * (1 / 4)) * r2) := by gcongr
      _ = 12 * r2 / 4 := by ring
  have ht4 : ‖(((q*N+a:ℕ):ℂ))^(-z) *
        (-6 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^4)⁻¹)‖ ≤ r3 / 4 := by
    rw [norm_mul]
    calc _ ≤ (1 / 4) * r3 := mul_le_mul hMpow hr3 (norm_nonneg _) (by norm_num)
      _ = r3 / 4 := by ring
  have htri : ‖(Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ))^3 * (((q*n+a:ℕ):ℂ))^(-z)) +
        ((-(Real.log (q*N+a) : ℂ))^3 * (((q*N+a:ℕ):ℂ))^(-z)) *
          (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
            (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ))))) +
        3 * (((-(Real.log (q*N+a) : ℂ))^2 * (((q*N+a:ℕ):ℂ))^(-z)) *
          (-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
            (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ)))))) +
        3 * ((-(Real.log (q*N+a) : ℂ) * (((q*N+a:ℕ):ℂ))^(-z)) *
          (2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^3)⁻¹)) +
        (((q*N+a:ℕ):ℂ))^(-z) *
          (-6 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^4)⁻¹)‖ ≤
      (N : ℝ) * 64 + 64 * r0 / 4 + 48 * r1 / 4 + 12 * r2 / 4 + r3 / 4 := by
    have h1 := norm_add_le
      ((Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ))^3 * (((q*n+a:ℕ):ℂ))^(-z)) +
        ((-(Real.log (q*N+a) : ℂ))^3 * (((q*N+a:ℕ):ℂ))^(-z)) *
          (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
            (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ))))))
      (3 * (((-(Real.log (q*N+a) : ℂ))^2 * (((q*N+a:ℕ):ℂ))^(-z)) *
        (-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
          (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ)))))))
    have h2 := norm_add_le
      (((Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ))^3 * (((q*n+a:ℕ):ℂ))^(-z)) +
        ((-(Real.log (q*N+a) : ℂ))^3 * (((q*N+a:ℕ):ℂ))^(-z)) *
          (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
            (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ)))))) +
        3 * (((-(Real.log (q*N+a) : ℂ))^2 * (((q*N+a:ℕ):ℂ))^(-z)) *
          (-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
            (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ)))))))
      (3 * ((-(Real.log (q*N+a) : ℂ) * (((q*N+a:ℕ):ℂ))^(-z)) *
        (2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^3)⁻¹)))
    have h3 := norm_add_le
      ((((Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ))^3 * (((q*n+a:ℕ):ℂ))^(-z)) +
        ((-(Real.log (q*N+a) : ℂ))^3 * (((q*N+a:ℕ):ℂ))^(-z)) *
          (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
            (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ)))))) +
        3 * (((-(Real.log (q*N+a) : ℂ))^2 * (((q*N+a:ℕ):ℂ))^(-z)) *
          (-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
            (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ))))))) +
        3 * ((-(Real.log (q*N+a) : ℂ) * (((q*N+a:ℕ):ℂ))^(-z)) *
          (2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^3)⁻¹)))
      (((q*N+a:ℕ):ℂ)^(-z) * (-6 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^4)⁻¹))
    have hsplit := norm_add_le
      ((Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ))^3 * (((q*n+a:ℕ):ℂ))^(-z)))
      (((-(Real.log (q*N+a) : ℂ))^3 * (((q*N+a:ℕ):ℂ))^(-z)) *
        (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
          (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ))))))
    linarith [hsumb, ht1, ht2, ht3, ht4, h1, h2, h3]
  refine htri.trans ?_
  ring_nf
  exact le_rfl

private lemma nat_cpow_norm_le_third_m3v8 {m : ℕ} (hm : 27 ≤ m) {z : ℂ}
    (hz : 2 / 5 ≤ z.re) : ‖((m : ℕ) : ℂ) ^ (-z)‖ ≤ 1 / 3 := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hbase : ((m : ℕ) : ℂ) = ((m : ℝ) : ℂ) := by push_cast; ring
  rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos hmpos]
  have hpow3 : (3 : ℝ) ≤ (m : ℝ) ^ ((2 / 5 : ℝ)) := by
    rw [Real.le_rpow_iff_log_le (by norm_num : (0 : ℝ) < 3) hmpos]
    have hm27 : (27 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hlogm : Real.log 27 ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by norm_num : (0 : ℝ) < 27) hm27
    have h27 : Real.log (27 : ℝ) = 3 * Real.log 3 := by
      rw [show (27 : ℝ) = (3 : ℝ) ^ 3 by norm_num, Real.log_pow]
      norm_num
    have hlog3pos : 0 < Real.log 3 := by linarith [Real.log_three_gt_d9]
    have hlogmge : 3 * Real.log 3 ≤ Real.log (m : ℝ) := by linarith
    nlinarith
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hpow_sig : (m : ℝ) ^ ((2 / 5 : ℝ)) ≤ (m : ℝ) ^ z.re :=
    Real.rpow_le_rpow_of_exponent_le hm1 hz
  have hthree_le : (3 : ℝ) ≤ (m : ℝ) ^ z.re := hpow3.trans hpow_sig
  have hpossig : 0 < (m : ℝ) ^ z.re := Real.rpow_pos_of_pos hmpos z.re
  have hinv := (inv_le_inv₀ hpossig (by norm_num : (0 : ℝ) < 3)).2 hthree_le
  have hre : (-z).re = -z.re := by simp
  rw [hre, Real.rpow_neg hmpos.le z.re]
  simpa [one_div] using hinv


private lemma nat_cpow_norm_le_quarter_m3v8 {m : ℕ} (hm : 35 ≤ m) {z : ℂ}
    (hz : 2 / 5 ≤ z.re) : ‖((m : ℕ) : ℂ) ^ (-z)‖ ≤ 1 / 4 := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hbase : ((m : ℕ) : ℂ) = ((m : ℝ) : ℂ) := by push_cast; ring
  rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos hmpos]
  have hpow4 : (4 : ℝ) ≤ (m : ℝ) ^ ((2 / 5 : ℝ)) := by
    rw [Real.le_rpow_iff_log_le (by norm_num : (0 : ℝ) < 4) hmpos]
    have hm32 : (32 : ℝ) ≤ (m : ℝ) := by
      have : (32 : ℕ) ≤ m := by omega
      exact_mod_cast this
    have hlog32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
      rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, Real.log_pow]
      norm_num
    have hlogm : Real.log (32 : ℝ) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by norm_num : (0 : ℝ) < 32) hm32
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [hlog4]
    nlinarith
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hpow_sig : (m : ℝ) ^ ((2 / 5 : ℝ)) ≤ (m : ℝ) ^ z.re :=
    Real.rpow_le_rpow_of_exponent_le hm1 hz
  have hfour_le : (4 : ℝ) ≤ (m : ℝ) ^ z.re := hpow4.trans hpow_sig
  have hpossig : 0 < (m : ℝ) ^ z.re := Real.rpow_pos_of_pos hmpos z.re
  have hinv := (inv_le_inv₀ hpossig (by norm_num : (0 : ℝ) < 4)).2 hfour_le
  have hre : (-z).re = -z.re := by simp
  rw [hre, Real.rpow_neg hmpos.le z.re]
  simpa [one_div] using hinv


private lemma q_log_le_29_tenths_m3v8 {q : ℕ} (hq : q = 13 ∨ q = 17) :
    Real.log q ≤ 29 / 10 := by
  rcases hq with h | h
  · subst h
    have h13 : (13 : ℝ) ≤ 16 := by norm_num
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 13) h13
    have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]
      norm_num
    have h2 : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
    linarith
  · subst h
    have h17 : (17 : ℝ) ≤ 18 := by norm_num
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 17) h17
    have h18 : Real.log (18 : ℝ) = Real.log 2 + 2 * Real.log 3 := by
      rw [show (18 : ℝ) = 2 * (3 ^ 2) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      norm_num
    have h2 : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
    have h3 : Real.log 3 ≤ 11 / 10 := by linarith [Real.log_three_lt_d9]
    linarith

private lemma R_bounds_general_m3v8 (A B s : ℂ) {Ab Bb Zb : ℝ}
    (hAb0 : 0 ≤ Ab) (hBb0 : 0 ≤ Bb)
    (hA : ‖A‖ ≤ Ab) (hB : ‖B‖ ≤ Bb) (hZ : ‖s‖ ≤ Zb)
    (hinv : ‖(s - 1)⁻¹‖ ≤ 2) :
    ‖A * (s - 1)⁻¹ + 1 / 2 + B * s‖ ≤ 2 * Ab + 1 / 2 + Zb * Bb ∧
      ‖-A * ((s - 1) ^ 2)⁻¹ + B‖ ≤ 4 * Ab + Bb ∧
      ‖2 * A * ((s - 1) ^ 3)⁻¹‖ ≤ 16 * Ab ∧
      ‖-6 * A * ((s - 1) ^ 4)⁻¹‖ ≤ 96 * Ab := by
  have hinv2 : ‖((s - 1) ^ 2)⁻¹‖ ≤ 4 := by
    rw [← inv_pow, norm_pow]
    have h2 : ‖(s - 1)⁻¹‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (s - 1)⁻¹, hinv]
    simpa using h2
  have hinv3 : ‖((s - 1) ^ 3)⁻¹‖ ≤ 8 := by
    rw [← inv_pow, norm_pow]
    have h2 : ‖(s - 1)⁻¹‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (s - 1)⁻¹, hinv]
    have h3 : ‖(s - 1)⁻¹‖ ^ 3 = ‖(s - 1)⁻¹‖ ^ 2 * ‖(s - 1)⁻¹‖ := by ring
    rw [h3]; nlinarith [norm_nonneg (s - 1)⁻¹, hinv]
  have hinv4 : ‖((s - 1) ^ 4)⁻¹‖ ≤ 16 := by
    rw [← inv_pow, norm_pow]
    have h2 : ‖(s - 1)⁻¹‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (s - 1)⁻¹, hinv]
    have h4 : ‖(s - 1)⁻¹‖ ^ 4 = ‖(s - 1)⁻¹‖ ^ 2 * ‖(s - 1)⁻¹‖ ^ 2 := by ring
    rw [h4]; nlinarith [pow_nonneg (norm_nonneg (s - 1)⁻¹) 2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : ‖A * (s - 1)⁻¹‖ ≤ 2 * Ab := by
      rw [norm_mul]
      exact (mul_le_mul hA hinv (norm_nonneg _) hAb0).trans_eq (by ring)
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have h3 : ‖B * s‖ ≤ Zb * Bb := by
      rw [norm_mul]
      exact (mul_le_mul hB hZ (norm_nonneg _) hBb0).trans_eq (by ring)
    have htri1 : ‖A * (s - 1)⁻¹ + 1 / 2‖ ≤ ‖A * (s - 1)⁻¹‖ + ‖(1 / 2 : ℂ)‖ :=
      norm_add_le _ _
    have htri2 : ‖A * (s - 1)⁻¹ + 1 / 2 + B * s‖ ≤
        ‖A * (s - 1)⁻¹ + 1 / 2‖ + ‖B * s‖ := norm_add_le _ _
    linarith [h1, h2, h3, htri1, htri2]
  · have h1 : ‖A * ((s - 1) ^ 2)⁻¹‖ ≤ 4 * Ab := by
      rw [norm_mul]
      exact (mul_le_mul hA hinv2 (norm_nonneg _) hAb0).trans_eq (by ring)
    have htri : ‖-A * ((s - 1) ^ 2)⁻¹ + B‖ = ‖-(A * ((s - 1) ^ 2)⁻¹) + B‖ := by ring_nf
    rw [htri]
    calc ‖-(A * ((s - 1) ^ 2)⁻¹) + B‖ ≤ ‖-(A * ((s - 1) ^ 2)⁻¹)‖ + ‖B‖ := norm_add_le _ _
      _ = ‖A * ((s - 1) ^ 2)⁻¹‖ + ‖B‖ := by rw [norm_neg]
      _ ≤ 4 * Ab + Bb := add_le_add h1 hB
  · calc ‖2 * A * ((s - 1) ^ 3)⁻¹‖ = ‖(2 : ℂ)‖ * ‖A‖ * ‖((s - 1) ^ 3)⁻¹‖ := by
          have hrew : 2 * A * ((s - 1) ^ 3)⁻¹ = (2 : ℂ) * A * ((s - 1) ^ 3)⁻¹ := by ring
          rw [hrew, norm_mul, norm_mul]
      _ ≤ 2 * Ab * 8 := by
          have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
          rw [h2]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num)) hinv3 (norm_nonneg _)
            (by nlinarith [hAb0])
      _ = 16 * Ab := by ring
  · calc ‖-6 * A * ((s - 1) ^ 4)⁻¹‖ = ‖(-6 : ℂ)‖ * ‖A‖ * ‖((s - 1) ^ 4)⁻¹‖ := by
          have hrew : -6 * A * ((s - 1) ^ 4)⁻¹ = (-6 : ℂ) * A * ((s - 1) ^ 4)⁻¹ := by ring
          rw [hrew, norm_mul, norm_mul]
      _ ≤ 6 * Ab * 16 := by
          have h6 : ‖(-6 : ℂ)‖ = 6 := by norm_num
          rw [h6]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num)) hinv4 (norm_nonneg _)
            (by nlinarith [hAb0])
      _ = 96 * Ab := by ring

private lemma deriv_eq_ball_m3v8 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {c : ℂ}
    (F0 F1 E : ℂ → ℂ)
    (hLeq : ∀ z, ‖z - c‖ ≤ 1 / 5 → DirichletCharacter.LFunction χ z = F0 z + E z)
    (hFder0 : ∀ z, ‖z - c‖ ≤ 1 / 5 → HasDerivAt F0 (F1 z) z)
    (hEdiff : DifferentiableOn ℂ E (Metric.ball c (1 / 5)))
    {z : ℂ} (hz : ‖z - c‖ < 1 / 5) :
    deriv (DirichletCharacter.LFunction χ) z = F1 z + deriv E z := by
  have hzball : z ∈ Metric.ball c (1 / 5) := by
    simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hmem : Metric.ball c (1 / 5) ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hzball
  have heq_ev : (fun w => DirichletCharacter.LFunction χ w) =ᶠ[𝓝 z]
      fun w => F0 w + E w := by
    filter_upwards [hmem] with w hw
    have hwle : ‖w - c‖ ≤ 1 / 5 := by
      have := Metric.mem_ball.mp hw
      simpa [dist_eq_norm, norm_sub_rev] using this.le
    exact hLeq w hwle
  have hEderiv : HasDerivAt E (deriv E z) z :=
    (hEdiff.differentiableAt hmem).hasDerivAt
  have hsum : HasDerivAt (fun w => F0 w + E w) (F1 z + deriv E z) z :=
    (hFder0 z hz.le).add hEderiv
  rw [heq_ev.deriv_eq, hsum.deriv]

private lemma deriv2_eq_ball_m3v8 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {c : ℂ}
    (F0 F1 F2 E : ℂ → ℂ)
    (hLeq : ∀ z, ‖z - c‖ ≤ 1 / 5 → DirichletCharacter.LFunction χ z = F0 z + E z)
    (hFder0 : ∀ z, ‖z - c‖ ≤ 1 / 5 → HasDerivAt F0 (F1 z) z)
    (hFder1 : ∀ z, ‖z - c‖ ≤ 1 / 5 → HasDerivAt F1 (F2 z) z)
    (hEdiff : DifferentiableOn ℂ E (Metric.ball c (1 / 5)))
    {z : ℂ} (hz : ‖z - c‖ ≤ 1 / 100) :
    deriv (deriv (DirichletCharacter.LFunction χ)) z = F2 z + deriv (deriv E) z := by
  have hz2 : ‖z - c‖ < 1 / 5 := by linarith
  have hzball : z ∈ Metric.ball c (1 / 5) := by
    simpa [Metric.mem_ball, dist_eq_norm] using hz2
  have hmem : Metric.ball c (1 / 5) ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hzball
  have heq_ev : (fun w => deriv (DirichletCharacter.LFunction χ) w) =ᶠ[𝓝 z]
      fun w => F1 w + deriv E w := by
    filter_upwards [hmem] with w hw
    have hwlt : ‖w - c‖ < 1 / 5 := by
      have := Metric.mem_ball.mp hw
      simpa [dist_eq_norm, norm_sub_rev] using this
    exact deriv_eq_ball_m3v8 χ F0 F1 E hLeq hFder0 hEdiff hwlt
  have hEderivDiff : DifferentiableAt ℂ (deriv E) z :=
    (hEdiff.deriv Metric.isOpen_ball).differentiableAt hmem
  have hsum : HasDerivAt (fun w => F1 w + deriv E w) (F2 z + deriv (deriv E) z) z :=
    (hFder1 z hz2.le).add hEderivDiff.hasDerivAt
  rw [heq_ev.deriv_eq, hsum.deriv]

private lemma F3_cauchy_bound_m3v8 {c : ℂ} (F2 F3 : ℂ → ℂ)
    (hFder2 : ∀ z, ‖z - c‖ ≤ 1 / 5 → HasDerivAt F2 (F3 z) z)
    {C3 : ℝ} (hC3 : ∀ z, ‖z - c‖ ≤ 1 / 10 → ‖F3 z‖ ≤ C3)
    {z : ℂ} (hz : ‖z - c‖ ≤ 1 / 100) :
    ‖deriv F3 z‖ ≤ C3 * (1000 / 89) := by
  have hF2diff : DifferentiableOn ℂ F2 (Metric.ball c (1 / 5)) := by
    intro w hw
    have hwle : ‖w - c‖ < 1 / 5 := by
      have := Metric.mem_ball.mp hw
      simpa [dist_eq_norm, norm_sub_rev] using this
    exact (hFder2 w hwle.le).differentiableAt.differentiableWithinAt
  have hderF2diff : DifferentiableOn ℂ (deriv F2) (Metric.ball c (1 / 5)) :=
    hF2diff.deriv Metric.isOpen_ball
  have hF3_eq : ∀ w ∈ Metric.ball c (1 / 5), F3 w = deriv F2 w := by
    intro w hw
    have hwle : ‖w - c‖ < 1 / 5 := by
      have := Metric.mem_ball.mp hw
      simpa [dist_eq_norm, norm_sub_rev] using this
    exact (hFder2 w hwle.le).deriv.symm
  have hF3diff : DifferentiableOn ℂ F3 (Metric.ball c (1 / 5)) := by
    refine hderF2diff.congr ?_
    intro w hw
    exact hF3_eq w hw
  let R : ℝ := 89 / 1000
  have hRpos : 0 < R := by norm_num [R]
  have hsub : Metric.closedBall z R ⊆ Metric.ball c (1 / 10) := by
    intro w hw
    have hwz : ‖w - z‖ ≤ R := by
      have := Metric.mem_closedBall.mp hw
      simpa [dist_eq_norm, norm_sub_rev] using this
    have hwc : ‖w - c‖ ≤ ‖w - z‖ + ‖z - c‖ := by
      have hdecomp : w - c = (w - z) + (z - c) := by ring
      calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by rw [hdecomp]
        _ ≤ ‖w - z‖ + ‖z - c‖ := norm_add_le _ _
    have hlt : ‖w - c‖ < 1 / 10 := by
      dsimp only [R] at hwz; linarith
    simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hlt
  have hF3diff_closed : DifferentiableOn ℂ F3 (Metric.closedBall z R) := by
    refine hF3diff.mono ?_
    intro w hw
    have hwlt : ‖w - c‖ < 1 / 10 := by
      have := hsub hw
      simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using this
    have hwc : ‖w - c‖ < 1 / 5 := by linarith
    simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hwc
  have hF3diffCont : DiffContOnCl ℂ F3 (Metric.ball z R) := by
    refine DifferentiableOn.diffContOnCl ?_
    exact hF3diff_closed.mono Metric.closure_ball_subset_closedBall
  have hsphere : ∀ w ∈ Metric.sphere z R, ‖F3 w‖ ≤ C3 := by
    intro w hw
    apply hC3 w
    have hwz : ‖w - z‖ = R := by
      have := Metric.mem_sphere.mp hw
      simpa [dist_eq_norm, norm_sub_rev] using this
    have hwc : ‖w - c‖ ≤ ‖w - z‖ + ‖z - c‖ := by
      have hdecomp : w - c = (w - z) + (z - c) := by ring
      calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by rw [hdecomp]
        _ ≤ ‖w - z‖ + ‖z - c‖ := norm_add_le _ _
    have hle : ‖w - c‖ ≤ 1 / 10 := by dsimp only [R] at hwz; linarith
    exact hle
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (c := z) (R := R) (C := C3) (f := F3) hRpos hF3diffCont hsphere
  have hRdiv : C3 / R = C3 * (1000 / 89) := by dsimp only [R]; field_simp <;> ring
  rwa [hRdiv] at hcauchy

private lemma leaf_aux_m3v8 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (c : ℂ)
    (kspec k : ℕ) (F0 F1 F2 F3 E : ℂ → ℂ)
    (hχne1 : χ ≠ 1)
    (hLeq : ∀ z, ‖z - c‖ ≤ 1 / 5 → DirichletCharacter.LFunction χ z = F0 z + E z)
    (hEdiff : DifferentiableOn ℂ E (Metric.ball c (1 / 5)))
    (hFder0 : ∀ z, ‖z - c‖ ≤ 1 / 5 → HasDerivAt F0 (F1 z) z)
    (hFder1 : ∀ z, ‖z - c‖ ≤ 1 / 5 → HasDerivAt F1 (F2 z) z)
    (hFder2 : ∀ z, ‖z - c‖ ≤ 1 / 5 → HasDerivAt F2 (F3 z) z)
    (hF0low : k ≠ kspec → 43 / 100 ≤ ‖F0 c‖)
    (hF1up : ‖F1 c‖ ≤ 411 / 200)
    (hF1low : k = kspec → 233 / 300 ≤ ‖F1 c‖)
    (hF2up : k = kspec → ‖F2 c‖ ≤ 3 / 2)
    (hF3up : k = kspec → ‖F3 c‖ ≤ 7)
    (hEcenter : ‖deriv E c‖ ≤ 53 / 100)
    (hEdisk : ∀ z, ‖z - c‖ ≤ 1 / 5 → ‖deriv E z‖ ≤ 2)
    (hEvalue : ‖E c‖ ≤ 1 / 8)
    {C2 C3 : ℝ}
    (hC2 : ∀ z, ‖z - c‖ ≤ 1 / 100 → ‖F2 z‖ ≤ C2)
    (hC3 : ∀ z, ‖z - c‖ ≤ 1 / 10 → ‖F3 z‖ ≤ C3)
    (hC2cap : C2 ≤ 2500) (hC3cap : C3 ≤ 10000) :
    (k ≠ kspec → ∀ ρ, ‖ρ - c‖ < 1 / 100 → DirichletCharacter.LFunction χ ρ ≠ 0) ∧
    (k = kspec → ∀ ρ, ‖ρ - c‖ < 1 / 100 →
      deriv (DirichletCharacter.LFunction χ) ρ ≠ 0) := by
  have hLdiff : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
    DirichletCharacter.differentiable_LFunction hχne1
  have hderivL_c : deriv (DirichletCharacter.LFunction χ) c = F1 c + deriv E c :=
    deriv_eq_ball_m3v8 χ F0 F1 E hLeq hFder0 hEdiff (by rw [sub_self, norm_zero]; norm_num)
  have hnc_mem : c ∈ Metric.closedBall c (1 / 100) := Metric.mem_closedBall_self (by norm_num)
  -- mean value estimate for F1 on closedBall radius 1/100
  have hF1_taylor : ∀ z, ‖z - c‖ ≤ 1 / 100 → ‖F1 z - F1 c‖ ≤ C2 * ‖z - c‖ := by
    intro z hz
    have hzmem : z ∈ Metric.closedBall c (1 / 100) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hdiff1 : ∀ w ∈ Metric.closedBall c (1 / 100), DifferentiableAt ℂ F1 w := by
      intro w hw
      have hwle : ‖w - c‖ ≤ 1 / 5 := by
        have := Metric.mem_closedBall.mp hw
        have hwn : ‖w - c‖ ≤ 1 / 100 := by simpa [dist_eq_norm, norm_sub_rev] using this
        linarith
      exact (hFder1 w hwle).differentiableAt
    have hder1 : ∀ w ∈ Metric.closedBall c (1 / 100), ‖deriv F1 w‖ ≤ C2 := by
      intro w hw
      have hwn : ‖w - c‖ ≤ 1 / 100 := by
        have := Metric.mem_closedBall.mp hw
        simpa [dist_eq_norm, norm_sub_rev] using this
      have hwle : ‖w - c‖ ≤ 1 / 5 := by linarith
      rw [(hFder1 w hwle).deriv]
      exact hC2 w hwn
    exact (convex_closedBall c (1 / 100)).norm_image_sub_le_of_norm_deriv_le
      hdiff1 hder1 hnc_mem hzmem
  -- nonspecial branch
  have hnon : k ≠ kspec → ∀ ρ, ‖ρ - c‖ < 1 / 100 →
      DirichletCharacter.LFunction χ ρ ≠ 0 := by
    intro hkne ρ hρ
    have hL0low : 61 / 200 ≤ ‖DirichletCharacter.LFunction χ c‖ := by
      have hLeq_c : DirichletCharacter.LFunction χ c = F0 c + E c := hLeq c (by rw [sub_self, norm_zero]; norm_num)
      have hF0 := hF0low hkne
      have htri : ‖F0 c + E c‖ ≥ ‖F0 c‖ - ‖E c‖ := by
        have hsplit : F0 c = (F0 c + E c) - E c := by ring
        have h1 : ‖F0 c‖ ≤ ‖F0 c + E c‖ + ‖E c‖ := by
          calc ‖F0 c‖ = ‖(F0 c + E c) - E c‖ := congrArg (fun w : ℂ => ‖w‖) hsplit
            _ ≤ ‖F0 c + E c‖ + ‖E c‖ := norm_sub_le _ _
        linarith
      rw [hLeq_c]
      linarith [hF0, hEvalue, htri]
    have hD : ∀ z, ‖z - c‖ ≤ 1 / 100 → ‖deriv (DirichletCharacter.LFunction χ) z‖ ≤
        411 / 200 + C2 / 100 + 2 := by
      intro z hz
      have hlt : ‖z - c‖ < 1 / 5 := by linarith
      rw [deriv_eq_ball_m3v8 χ F0 F1 E hLeq hFder0 hEdiff hlt]
      have hF1z : ‖F1 z‖ ≤ 411 / 200 + C2 / 100 := by
        have htz := hF1_taylor z hz
        have hle : C2 * ‖z - c‖ ≤ C2 / 100 := by
          have hC2nn : 0 ≤ C2 := by
            have := hC2 c (by rw [sub_self, norm_zero]; norm_num); exact le_trans (norm_nonneg _) this
          nlinarith
        have htri : ‖F1 z‖ ≤ ‖F1 c‖ + ‖F1 z - F1 c‖ := by
          have hsplit : F1 z = F1 c + (F1 z - F1 c) := by ring
          calc ‖F1 z‖ = ‖F1 c + (F1 z - F1 c)‖ := congrArg (fun w : ℂ => ‖w‖) hsplit
            _ ≤ ‖F1 c‖ + ‖F1 z - F1 c‖ := norm_add_le _ _
        linarith
      have hEz : ‖deriv E z‖ ≤ 2 := hEdisk z (by linarith)
      exact (norm_add_le _ _).trans (by linarith)
    have hLD : (1 / 100 : ℝ) * (411 / 200 + C2 / 100 + 2) < 61 / 200 := by
      nlinarith [hC2cap]
    have hLDc : (1 / 100 : ℝ) * (411 / 200 + C2 / 100 + 2) <
        ‖DirichletCharacter.LFunction χ c‖ := by linarith
    exact zero_free_on_ball_m3v8 (f := DirichletCharacter.LFunction χ) (c := c)
      (r := 1 / 100) (L := 0) (D := 411 / 200 + C2 / 100 + 2)
      (by norm_num) (fun z hz => hLdiff.differentiableAt) hD hLDc ρ hρ
  -- special branch
  have hspec : k = kspec → ∀ ρ, ‖ρ - c‖ < 1 / 100 →
      deriv (DirichletCharacter.LFunction χ) ρ ≠ 0 := by
    intro hkeq ρ hρ
    have hF2diff : DifferentiableOn ℂ F2 (Metric.ball c (1 / 5)) := by
      intro w hw
      have hwle : ‖w - c‖ < 1 / 5 := by
        have := Metric.mem_ball.mp hw
        simpa [dist_eq_norm, norm_sub_rev] using this
      exact (hFder2 w hwle.le).differentiableAt.differentiableWithinAt
    have hderF2diff : DifferentiableOn ℂ (deriv F2) (Metric.ball c (1 / 5)) :=
      hF2diff.deriv Metric.isOpen_ball
    have hF3diff : DifferentiableOn ℂ F3 (Metric.ball c (1 / 5)) := by
      refine hderF2diff.congr ?_
      intro w hw
      have hwle : ‖w - c‖ < 1 / 5 := by
        have := Metric.mem_ball.mp hw
        simpa [dist_eq_norm, norm_sub_rev] using this
      exact (hFder2 w hwle.le).deriv.symm
    -- bound F4 = deriv F3 on closedBall radius 1/100
    have hF4bound : ∀ z, ‖z - c‖ ≤ 1 / 100 → ‖deriv F3 z‖ ≤ C3 * (1000 / 89) :=
      fun z hz => F3_cauchy_bound_m3v8 F2 F3 hFder2 hC3 hz
    -- mean value bound for F3 on closedBall radius 1/100
    have hF3_taylor : ∀ z, ‖z - c‖ ≤ 1 / 100 →
        ‖F3 z - F3 c‖ ≤ (C3 * (1000 / 89)) * ‖z - c‖ := by
      intro z hz
      have hzmem : z ∈ Metric.closedBall c (1 / 100) := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hdiff3 : ∀ w ∈ Metric.closedBall c (1 / 100), DifferentiableAt ℂ F3 w := by
        intro w hw
        have hwn : ‖w - c‖ ≤ 1 / 100 := by
          have := Metric.mem_closedBall.mp hw
          simpa [dist_eq_norm, norm_sub_rev] using this
        have hwball : w ∈ Metric.ball c (1 / 5) := by
          have : ‖w - c‖ < 1 / 5 := by linarith
          simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using this
        exact hF3diff.differentiableAt (Metric.isOpen_ball.mem_nhds hwball)
      have hder3 : ∀ w ∈ Metric.closedBall c (1 / 100), ‖deriv F3 w‖ ≤ C3 * (1000 / 89) := by
        intro w hw
        have hwn : ‖w - c‖ ≤ 1 / 100 := by
          have := Metric.mem_closedBall.mp hw
          simpa [dist_eq_norm, norm_sub_rev] using this
        exact hF4bound w hwn
      exact (convex_closedBall c (1 / 100)).norm_image_sub_le_of_norm_deriv_le
        hdiff3 hder3 hnc_mem hzmem
    have hF3ball : ∀ z, ‖z - c‖ ≤ 1 / 100 →
        ‖F3 z‖ ≤ 7 + C3 * (10 / 89) := by
      intro z hz
      have h1 := hF3_taylor z hz
      have hF3c : ‖F3 c‖ ≤ 7 := hF3up hkeq
      have hle : (C3 * (1000 / 89)) * ‖z - c‖ ≤ (C3 * (1000 / 89)) * (1 / 100) := by
        have hnn : 0 ≤ C3 * (1000 / 89) := by
          have hc0 : 0 ≤ C3 := by
            have := hC3 c (by rw [sub_self, norm_zero]; norm_num)
            exact le_trans (norm_nonneg _) this
          exact mul_nonneg hc0 (by norm_num)
        exact mul_le_mul_of_nonneg_left hz hnn
      have htri : ‖F3 z‖ ≤ ‖F3 c‖ + ‖F3 z - F3 c‖ := by
        have hsplit : F3 z = F3 c + (F3 z - F3 c) := by ring
        calc ‖F3 z‖ = ‖F3 c + (F3 z - F3 c)‖ := congrArg (fun w : ℂ => ‖w‖) hsplit
          _ ≤ ‖F3 c‖ + ‖F3 z - F3 c‖ := norm_add_le _ _
      have hconst : (C3 * (1000 / 89)) * (1 / 100) = C3 * (10 / 89) := by ring
      linarith
    -- mean value bound for F2
    have hF2_taylor : ∀ z, ‖z - c‖ ≤ 1 / 100 →
        ‖F2 z - F2 c‖ ≤ (7 + C3 * (10 / 89)) * ‖z - c‖ := by
      intro z hz
      have hzmem : z ∈ Metric.closedBall c (1 / 100) := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hdiff2 : ∀ w ∈ Metric.closedBall c (1 / 100), DifferentiableAt ℂ F2 w := by
        intro w hw
        have hwn : ‖w - c‖ ≤ 1 / 100 := by
          have := Metric.mem_closedBall.mp hw
          simpa [dist_eq_norm, norm_sub_rev] using this
        have hwle : ‖w - c‖ ≤ 1 / 5 := by linarith
        exact (hFder2 w hwle).differentiableAt
      have hder2 : ∀ w ∈ Metric.closedBall c (1 / 100), ‖deriv F2 w‖ ≤ 7 + C3 * (10 / 89) := by
        intro w hw
        have hwn : ‖w - c‖ ≤ 1 / 100 := by
          have := Metric.mem_closedBall.mp hw
          simpa [dist_eq_norm, norm_sub_rev] using this
        have hwle : ‖w - c‖ ≤ 1 / 5 := by linarith
        rw [(hFder2 w hwle).deriv]
        exact hF3ball w hwn
      exact (convex_closedBall c (1 / 100)).norm_image_sub_le_of_norm_deriv_le
        hdiff2 hder2 hnc_mem hzmem
    -- Cauchy bound on deriv (deriv E)
    have hE2bound : ∀ z, ‖z - c‖ ≤ 1 / 100 → ‖deriv (deriv E) z‖ ≤ 2000 / 189 := by
      intro z hz
      let R2 : ℝ := 189 / 1000
      have hR2pos : 0 < R2 := by norm_num [R2]
      have hEdiff2 : DifferentiableOn ℂ (deriv E) (Metric.ball c (1 / 5)) :=
        hEdiff.deriv Metric.isOpen_ball
      have hsub2 : Metric.closedBall z R2 ⊆ Metric.ball c (1 / 5) := by
        intro w hw
        have hwz : ‖w - z‖ ≤ R2 := by
          have := Metric.mem_closedBall.mp hw
          simpa [dist_eq_norm, norm_sub_rev] using this
        have hwc : ‖w - c‖ ≤ ‖w - z‖ + ‖z - c‖ := by
          have hdecomp : w - c = (w - z) + (z - c) := by ring
          calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by rw [hdecomp]
            _ ≤ ‖w - z‖ + ‖z - c‖ := norm_add_le _ _
        have hlt : ‖w - c‖ < 1 / 5 := by dsimp only [R2] at hwz; linarith
        simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hlt
      have hclosed : DifferentiableOn ℂ (deriv E) (Metric.closedBall z R2) :=
        hEdiff2.mono hsub2
      have hdiffCont : DiffContOnCl ℂ (deriv E) (Metric.ball z R2) := by
        refine DifferentiableOn.diffContOnCl ?_
        exact hclosed.mono Metric.closure_ball_subset_closedBall
      have hsphere : ∀ w ∈ Metric.sphere z R2, ‖deriv E w‖ ≤ 2 := by
        intro w hw
        apply hEdisk
        have hwz : ‖w - z‖ = R2 := by
          have := Metric.mem_sphere.mp hw
          simpa [dist_eq_norm, norm_sub_rev] using this
        have hwc : ‖w - c‖ ≤ ‖w - z‖ + ‖z - c‖ := by
          have hdecomp : w - c = (w - z) + (z - c) := by ring
          calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by rw [hdecomp]
            _ ≤ ‖w - z‖ + ‖z - c‖ := norm_add_le _ _
        have hle : ‖w - c‖ ≤ 1 / 5 := by dsimp only [R2] at hwz; linarith
        exact hle
      have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
        (c := z) (R := R2) (C := 2) (f := deriv E) hR2pos hdiffCont hsphere
      have hRdiv : (2) / R2 = 2000 / 189 := by dsimp only [R2]; field_simp <;> ring
      rwa [hRdiv] at hcauchy
    -- derivative bound on closedBall
    have hD : ∀ z, ‖z - c‖ ≤ 1 / 100 →
        ‖deriv (deriv (DirichletCharacter.LFunction χ)) z‖ ≤
          3 / 2 + (7 + C3 * (10 / 89)) / 100 + 2000 / 189 := by
      intro z hz
      rw [deriv2_eq_ball_m3v8 χ F0 F1 F2 E hLeq hFder0 hFder1 hEdiff hz]
      have hF2z : ‖F2 z‖ ≤ 3 / 2 + (7 + C3 * (10 / 89)) / 100 := by
        have htz := hF2_taylor z hz
        have hle : (7 + C3 * (10 / 89)) * ‖z - c‖ ≤ (7 + C3 * (10 / 89)) / 100 := by
          have hnn : 0 ≤ 7 + C3 * (10 / 89) := by
            have hc0 : 0 ≤ C3 := by
              have := hC3 c (by rw [sub_self, norm_zero]; norm_num)
              exact le_trans (norm_nonneg _) this
            exact add_nonneg (by norm_num) (mul_nonneg hc0 (by norm_num))
          nlinarith
        have htri : ‖F2 z‖ ≤ ‖F2 c‖ + ‖F2 z - F2 c‖ := by
          have hsplit : F2 z = F2 c + (F2 z - F2 c) := by ring
          calc ‖F2 z‖ = ‖F2 c + (F2 z - F2 c)‖ := congrArg (fun w : ℂ => ‖w‖) hsplit
            _ ≤ ‖F2 c‖ + ‖F2 z - F2 c‖ := norm_add_le _ _
        have hF2c := hF2up hkeq
        linarith
      have hE2 := hE2bound z hz
      exact (norm_add_le _ _).trans (by linarith)
    -- lower bound for deriv L at c
    have hLlow : 37 / 150 ≤ ‖deriv (DirichletCharacter.LFunction χ) c‖ := by
      have hLeq_c : DirichletCharacter.LFunction χ c = F0 c + E c := hLeq c (by rw [sub_self, norm_zero]; norm_num)
      have htri : ‖F1 c + deriv E c‖ ≥ ‖F1 c‖ - ‖deriv E c‖ := by
        have hsplit : F1 c = (F1 c + deriv E c) - deriv E c := by ring
        have h1 : ‖F1 c‖ ≤ ‖F1 c + deriv E c‖ + ‖deriv E c‖ := by
          calc ‖F1 c‖ = ‖(F1 c + deriv E c) - deriv E c‖ := congrArg (fun w : ℂ => ‖w‖) hsplit
            _ ≤ ‖F1 c + deriv E c‖ + ‖deriv E c‖ := norm_sub_le _ _
        linarith
      rw [hderivL_c]
      have hF1c := hF1low hkeq
      linarith [hF1c, hEcenter, htri]
    have hLD : (1 / 100 : ℝ) * (3 / 2 + (7 + C3 * (10 / 89)) / 100 + 2000 / 189) <
        37 / 150 := by
      nlinarith [hC3cap]
    have hf : ∀ z ∈ Metric.closedBall c (1 / 100),
        DifferentiableAt ℂ (deriv (DirichletCharacter.LFunction χ)) z := by
      intro z hz
      exact hLdiff.deriv.differentiableAt
    have hDclosed : ∀ z ∈ Metric.closedBall c (1 / 100),
        ‖deriv (deriv (DirichletCharacter.LFunction χ)) z‖ ≤
          3 / 2 + (7 + C3 * (10 / 89)) / 100 + 2000 / 189 := by
      intro z hz
      have hzle : ‖z - c‖ ≤ 1 / 100 := by
        have := Metric.mem_closedBall.mp hz
        simpa [dist_eq_norm, norm_sub_rev] using this
      exact hD z hzle
    exact deriv_ne_zero_on_ball_m3v8 (f := DirichletCharacter.LFunction χ) (c := c)
      (r := 1 / 100) (L := 37 / 150) (D := 3 / 2 + (7 + C3 * (10 / 89)) / 100 + 2000 / 189)
      (by norm_num) hf hDclosed hLlow hLD ρ hρ
  exact ⟨hnon, hspec⟩

set_option maxHeartbeats 4000000 in
private theorem thirteen_leaf_core_m3v8 (χ : DirichletCharacter ℂ 13) (hχ : χ.IsPrimitive) :
    ∀ ρ, ‖ρ - (((1 / 2 : ℝ) : ℂ) + ((88396/100000 : ℚ) : ℂ) * Complex.I)‖ < 1 / 100 →
      DirichletCharacter.LFunction χ ρ = 0 →
      deriv (DirichletCharacter.LFunction χ) ρ ≠ 0 := by
  intro ρ hρ hL
  let t : ℚ := (88396/100000 : ℚ)
  let e : ℕ → ℕ := fun a => match a with
    | 1 => 0
    | 2 => 1
    | 3 => 4
    | 4 => 2
    | 5 => 9
    | 6 => 5
    | 7 => 11
    | 8 => 3
    | 9 => 8
    | 10 => 10
    | 11 => 7
    | _ => 6
  let rootBox : ℚ × ℚ := (4330127 / 5000000, 1 / 2)
  let zroot : ℂ := Complex.exp (2 * Real.pi * Complex.I / 12)
  let kspec : ℕ := 5
  let c : ℂ := ((1 / 2 : ℝ) : ℂ) + ((t : ℚ) : ℂ) * Complex.I
  have hcdef : c = ((1 / 2 : ℝ) : ℂ) + ((88396/100000 : ℚ) : ℂ) * Complex.I := by
    simp [c, t]
  obtain ⟨k, hk1, hk11, hχgen⟩ := thirteen_primitive_gen_exp_m3v8 χ hχ
  have hzord : zroot ^ 12 = 1 := by
    dsimp only [zroot]
    rw [← Complex.exp_nat_mul (2 * Real.pi * Complex.I / (12 : ℂ)) 12]
    have harg : ((12 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (12 : ℂ)) = 2 * Real.pi * Complex.I := by
      have hMM : ((12 : ℕ) : ℂ) ≠ 0 := by norm_num
      field_simp <;> ring
    rw [harg, Complex.exp_two_pi_mul_I]
  have hχval : ∀ a ∈ Finset.Icc 1 (13 - 1),
      χ ((a : ℕ) : ZMod 13) = zroot ^ ((k * e a) % 12) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haQ : a ≤ 13 - 1 := (Finset.mem_Icc.mp ha).2
    have hup : a ≤ 12 := by omega
    have hv := thirteen_chi_value_m3v8 χ zroot k hχgen hzord a ha1 hup
    simpa only [e] using hv
  have hchiq : χ ((13 : ℕ) : ZMod 13) = 0 := by
    rw [ZMod.natCast_self]
    exact χ.map_zero' (by norm_num)
  have hboxnorm : ‖(((rootBox.1 : ℂ) + (rootBox.2 : ℂ) * Complex.I))‖ ≤ 1 + 1 / 100000 := by
    have h := norm_le_of_rat_sq_m3v8 rootBox (U := (100001 / 100000 : ℚ))
      (by norm_num) (by dsimp only [rootBox]; norm_num)
    norm_num at h ⊢
    exact h
  have hznorm : ‖zroot‖ = 1 := by
    dsimp only [zroot]
    have harg : (2 * Real.pi * Complex.I / (12:ℂ)) =
        (((2 * Real.pi / 12 : ℝ)) : ℂ) * Complex.I := by push_cast; ring
    rw [harg]
    exact Complex.norm_exp_ofReal_mul_I _
  have hroot_err_raw := root12_error_m3v8
  have hroot_err : ‖zroot - (((rootBox.1 : ℂ) + (rootBox.2 : ℂ) * Complex.I))‖ ≤ 1 / 10000000 := by
    have hrat : (((rootBox.1 : ℂ) + (rootBox.2 : ℂ) * Complex.I)) =
        ((((173205080 : ℚ) / (200000000 : ℚ) : ℚ) : ℂ) + (((1 : ℚ) / (2 : ℚ) : ℚ) : ℂ) * Complex.I) := by
      dsimp only [rootBox]
      apply Complex.ext <;> simp <;> norm_num
    rw [hrat]; simpa only [zroot] using hroot_err_raw
  obtain ⟨B, LC, hdata⟩ := table_data_13_m3v8
  dsimp only at hdata
  rcases hdata with ⟨hB, hlog, hlogabs, hP0raw, hP1upr, hP1lowr, hP2r, hP3r⟩
  let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
  let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
  let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2)
  let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
  let gscale := fun (c0 : ℚ) (z : ℚ × ℚ) => (c0*z.1, c0*z.2)
  let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
  let ginv := fun z : ℚ × ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2))
  let sQ : ℚ × ℚ := (1 / 2, t)
  let invQ := ginv (gsub sQ (1, 0))
  let Mfun : ℕ → ℕ := fun a => 13*3 + a
  let Rc : ℕ → ℕ → ℚ × ℚ := fun a r =>
    let A : ℚ := (Mfun a : ℚ)/(13 : ℚ)
    let Bc : ℚ := (13 : ℚ)/(12 * (Mfun a : ℚ))
    match r with
    | 0 => gadd (gadd (gscale A invQ) ((1/2, 0) : ℚ×ℚ)) (gscale Bc sQ)
    | 1 => gadd (gscale (-A) (gmul invQ invQ)) ((Bc, 0) : ℚ×ℚ)
    | 2 => gscale (2*A) (gpow invQ 3)
    | _ => gscale (-6*A) (gpow invQ 4)
  let chiBox : ℕ → ℕ → ℚ × ℚ := fun k0 a => gpow rootBox ((k0 * e a) % 12)
  let Tpair : ℕ → ℕ → ℚ × ℚ := fun j a =>
    gadd ((Finset.range 3).sum (fun n => gscale ((-(LC (13*n+a)))^j) (B (13*n+a))))
      (gmul (B (Mfun a)) ((Finset.range (j+1)).sum
        (fun r => gscale ((Nat.choose j r : ℚ) * ((-(LC (Mfun a)))^(j-r))) (Rc a r))))
  let Pbox : ℕ → ℕ → ℚ × ℚ := fun k0 j =>
    (Finset.Icc 1 (13 - 1)).sum (fun a => gmul (chiBox k0 a) (Tpair j a))
  let cQ : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  let P : ℕ → ℕ → ℂ := fun m j => (-(Real.log m : ℂ))^j * ((m:ℂ))^(-cQ)
  have hcQeqc : cQ = c := by simp [cQ, c]
  have hP0 : ∀ k0, 1 ≤ k0 → k0 ≤ 11 → k0 ≠ 5 →
      (9 / 20 : ℝ) ≤ ‖TC (Pbox k0 0)‖ := by
    intro k0 h1 h2 h3
    simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv, chiBox, Tpair, Pbox, sQ, invQ, Mfun, Rc, rootBox, e, t] using hP0raw k0 h1 h2 h3
  have hP1up : ‖TC (Pbox k 1)‖ ≤ 2 := by
    simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv, chiBox, Tpair, Pbox, sQ, invQ, Mfun, Rc, rootBox, e, t] using hP1upr k hk1 hk11
  have hP1low : k = 5 → (5 / 6 : ℝ) ≤ ‖TC (Pbox k 1)‖ := by
    intro hk; rw [hk]
    simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv, chiBox, Tpair, Pbox, sQ, invQ, Mfun, Rc, rootBox, e, t] using hP1lowr
  have hP2 : k = 5 → ‖TC (Pbox k 2)‖ ≤ 1 := by
    intro hk; rw [hk]
    simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv, chiBox, Tpair, Pbox, sQ, invQ, Mfun, Rc, rootBox, e, t] using hP2r
  have hP3 : k = 5 → ‖TC (Pbox k 3)‖ ≤ 2 := by
    intro hk; rw [hk]
    simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv, chiBox, Tpair, Pbox, sQ, invQ, Mfun, Rc, rootBox, e, t] using hP3r
  have hc1_ne : c - 1 ≠ 0 := by
    intro hzero; have hre := congrArg Complex.re hzero; simp [c] at hre <;> norm_num at hre
  have hcenter_ge : (3 / 5 : ℝ) ≤ ‖c - 1‖ := by
    have h := norm_ge_of_rat_sq_m3v8 (((-1 / 2 : ℚ), t) : ℚ × ℚ) (L := (3 / 5))
      (by norm_num) (by norm_num [t])
    have hc1 : (((-1 / 2 : ℚ) : ℂ) + ((t : ℚ) : ℂ) * Complex.I) = c - 1 := by
      simp only [c]; push_cast; ring
    rw [← hc1]
    norm_num at h ⊢
    exact h
  have hpc : ‖c * (c + 1) / 2‖ ≤ (9 / 10 : ℝ) := by
    have h := norm_le_of_rat_sq_m3v8 (((3 / 8 - t^2 / 2 : ℚ), t) : ℚ × ℚ) (U := (9/10 : ℚ))
      (by norm_num) (by norm_num [t])
    have heq : c * (c + 1) / 2 =
        (((3 / 8 - t^2 / 2 : ℚ) : ℂ) + ((t : ℚ) : ℂ) * Complex.I) := by
      have hcval : c = (((1 / 2 : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I) := by
        simp only [c]; push_cast; ring
      have hval : ((3 / 8 - t^2 / 2 : ℚ) : ℂ) =
          (((3 / 8 - (t : ℝ) ^ 2 / 2 : ℝ)) : ℂ) := by push_cast; ring
      have htval : ((t : ℚ) : ℂ) = ((t : ℝ) : ℂ) := by push_cast; ring
      rw [hcval, hval, htval]
      apply Complex.ext <;> simp [pow_two] <;> ring
    rw [heq]
    norm_num at h ⊢
    exact h
  have hdpc : ‖c + 1 / 2‖ ≤ (27 / 20 : ℝ) := by
    have h := norm_le_of_rat_sq_m3v8 (((1 : ℚ), t) : ℚ × ℚ) (U := (135/100 : ℚ))
      (by norm_num) (by norm_num [t])
    have heq : c + 1 / 2 = (((1 : ℚ) : ℂ) + ((t : ℚ) : ℂ) * Complex.I) := by
      simp only [c]; push_cast; ring
    rw [heq]
    norm_num at h ⊢
    exact h
  have hcnorm : ‖c‖ ≤ (11 / 10 : ℝ) := by
    have h := norm_le_of_rat_sq_m3v8 (((1 / 2 : ℚ), t) : ℚ × ℚ) (U := (11/10 : ℚ))
      (by norm_num) (by norm_num [t])
    have heq : c = (((1 / 2 : ℚ) : ℂ) + ((t : ℚ) : ℂ) * Complex.I) := by
      simp only [c]; push_cast; ring
    rw [heq]
    norm_num at h ⊢
    exact h
  have hqpow_c : (13 : ℝ) ^ (-((1 / 2 : ℝ))) ≤ (1 / 3 : ℝ) := by
    exact rpow_neg_le_third_m3v8 (by left; rfl) (by norm_num)
  have hqpow_half : ∀ σ : ℝ, 3 / 10 ≤ σ → (13 : ℝ) ^ (-σ) ≤ 1 / 2 := by
    intro σ hσ; exact rpow_neg_le_half_m3v8 (by left; rfl) (by linarith)
  have hlogq_le : Real.log 13 ≤ 29 / 10 := by
    exact q_log_le_29_tenths_m3v8 (by left; rfl)
  have hz_center_re : c.re = 1 / 2 := by simp [c]
  have hc_pos : 0 < c.re := by rw [hz_center_re]; norm_num
  have hz1_of : ∀ z : ℂ, ‖z - c‖ ≤ 1 / 5 → z ≠ 1 := by
    intro z hz hz1
    subst hz1
    have : ‖(1 : ℂ) - c‖ ≤ 1 / 5 := hz
    rw [norm_sub_rev] at this
    linarith [hcenter_ge]
  have hzre_of : ∀ z : ℂ, ‖z - c‖ ≤ 1 / 5 → 0 < z.re := by
    intro z hz
    have h1 := Complex.abs_re_le_norm (z - c)
    have hre : (z - c).re = z.re - 1 / 2 := by simp [c]
    rw [hre] at h1
    have := (abs_le.mp h1).1
    linarith
  have hzre_2_5 : ∀ z : ℂ, ‖z - c‖ ≤ 1 / 10 → (2 / 5 : ℝ) ≤ z.re := by
    intro z hz
    have h1 := Complex.abs_re_le_norm (z - c)
    have hre : (z - c).re = z.re - 1 / 2 := by simp [c]
    rw [hre] at h1
    have := (abs_le.mp h1).1
    linarith
  have hS0 : (∑ a ∈ Finset.Icc 1 (13 - 1),
      ((3 : ℝ) + ((a : ℕ) : ℝ) / (13 : ℝ)) ^ (-(3 / 2 : ℝ))) ≤ ((1854/1000 : ℝ)) := by
    simpa using sum_S13_m3v8
  have hS13 : (∑ a ∈ Finset.Icc 1 (13 - 1),
      ((3 : ℝ) + ((a : ℕ) : ℝ) / (13 : ℝ)) ^ (-(13 / 10 : ℝ))) ≤ ((2376/1000 : ℝ)) := by
    simpa using sum_S13_13_m3v8
  -- derivative functions
  let Ta0 : ℕ → ℂ → ℂ := fun a z =>
    (Finset.range 3).sum (fun n => (((13*n+a:ℕ):ℂ))^(-z)) +
      (((13*3+a:ℕ):ℂ))^(-z) *
        (((((13*3+a:ℕ):ℂ)) / (13:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
          (13:ℂ) * z / (12 * ((((13*3+a:ℕ):ℂ)))))
  let Ta1 : ℕ → ℂ → ℂ := fun a z =>
    (Finset.range 3).sum (fun n => (-(Real.log (((13*n+a : ℕ)) : ℝ) : ℂ)) * (((13*n+a:ℕ):ℂ))^(-z)) +
      (-(Real.log (((13*3+a : ℕ)) : ℝ) : ℂ) * (((13*3+a:ℕ):ℂ))^(-z)) *
        (((((13*3+a:ℕ):ℂ)) / (13:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
          (13:ℂ) * z / (12 * ((((13*3+a:ℕ):ℂ))))) +
      (((13*3+a:ℕ):ℂ))^(-z) *
        (-((((13*3+a:ℕ):ℂ)) / (13:ℂ)) * ((z - 1)^2)⁻¹ +
          (13:ℂ) / (12 * ((((13*3+a:ℕ):ℂ)))))
  let Ta2 : ℕ → ℂ → ℂ := fun a z =>
    (Finset.range 3).sum (fun n => (-(Real.log (((13*n+a : ℕ)) : ℝ) : ℂ))^2 * (((13*n+a:ℕ):ℂ))^(-z)) +
      ((-(Real.log (((13*3+a : ℕ)) : ℝ) : ℂ))^2 * (((13*3+a:ℕ):ℂ))^(-z)) *
        (((((13*3+a:ℕ):ℂ)) / (13:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
          (13:ℂ) * z / (12 * ((((13*3+a:ℕ):ℂ))))) +
      2 * ((-(Real.log (((13*3+a : ℕ)) : ℝ) : ℂ) * (((13*3+a:ℕ):ℂ))^(-z)) *
        (-((((13*3+a:ℕ):ℂ)) / (13:ℂ)) * ((z - 1)^2)⁻¹ +
          (13:ℂ) / (12 * ((((13*3+a:ℕ):ℂ)))))) +
      (((13*3+a:ℕ):ℂ))^(-z) *
        (2 * ((((13*3+a:ℕ):ℂ)) / (13:ℂ)) * ((z - 1)^3)⁻¹)
  let Ta3 : ℕ → ℂ → ℂ := fun a z =>
    (Finset.range 3).sum (fun n => (-(Real.log (((13*n+a : ℕ)) : ℝ) : ℂ))^3 * (((13*n+a:ℕ):ℂ))^(-z)) +
      ((-(Real.log (((13*3+a : ℕ)) : ℝ) : ℂ))^3 * (((13*3+a:ℕ):ℂ))^(-z)) *
        (((((13*3+a:ℕ):ℂ)) / (13:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
          (13:ℂ) * z / (12 * ((((13*3+a:ℕ):ℂ))))) +
      3 * (((-(Real.log (((13*3+a : ℕ)) : ℝ) : ℂ))^2 * (((13*3+a:ℕ):ℂ))^(-z)) *
        (-((((13*3+a:ℕ):ℂ)) / (13:ℂ)) * ((z - 1)^2)⁻¹ +
          (13:ℂ) / (12 * ((((13*3+a:ℕ):ℂ)))))) +
      3 * ((-(Real.log (((13*3+a : ℕ)) : ℝ) : ℂ) * (((13*3+a:ℕ):ℂ))^(-z)) *
        (2 * ((((13*3+a:ℕ):ℂ)) / (13:ℂ)) * ((z - 1)^3)⁻¹)) +
      (((13*3+a:ℕ):ℂ))^(-z) *
        (-6 * ((((13*3+a:ℕ):ℂ)) / (13:ℂ)) * ((z - 1)^4)⁻¹)
  let β : ℕ → ℝ := fun a => (a : ℝ) / 13
  let J : ℕ → ℂ → ℂ := fun a z => ∫ u in Ioi (3:ℝ),
    ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
      ((((u : ℝ) + β a : ℝ)) : ℂ) ^ (-z - 2)
  let Efun : ℂ → ℂ := fun z => (13:ℂ)^(-z) *
    (Finset.Icc 1 13).sum (fun a => χ ((a : ℕ) : ZMod 13) *
      (-(z * (z + 1) / 2) * J a z))
  let F0 : ℂ → ℂ := fun z => (Finset.Icc 1 13).sum (fun a =>
    χ ((a : ℕ) : ZMod 13) * Ta0 a z)
  let F1 : ℂ → ℂ := fun z => (Finset.Icc 1 13).sum (fun a =>
    χ ((a : ℕ) : ZMod 13) * Ta1 a z)
  let F2 : ℂ → ℂ := fun z => (Finset.Icc 1 13).sum (fun a =>
    χ ((a : ℕ) : ZMod 13) * Ta2 a z)
  let F3 : ℂ → ℂ := fun z => (Finset.Icc 1 13).sum (fun a =>
    χ ((a : ℕ) : ZMod 13) * Ta3 a z)
  -- Rc norms and finite approximation
  have hRc_norm : ∀ a ∈ Finset.Icc 1 (13 - 1),
      ‖TC (Rc a 0)‖ ≤ 10 ∧ ‖TC (Rc a 1)‖ ≤ 17 ∧
      ‖TC (Rc a 2)‖ ≤ 64 ∧ ‖TC (Rc a 3)‖ ≤ 400 := by
    intro a ha
    obtain ⟨ha1, haq⟩ := Finset.mem_Icc.mp ha
    have hMlo : 35 ≤ 13*3+a := by omega
    have hMhi : 13*3+a ≤ 4*13 := by omega
    have hr := Rc_norm_bounds_m3v8 13 3 a (by norm_num) t (by norm_num) (by norm_num)
      hMlo hMhi (by norm_num [t])
    dsimp only at hr
    simpa [TC, gadd, gsub, gmul, gscale, gpow, ginv, sQ, invQ, Mfun, Rc, t] using hr
  have hfin_raw := finite_approx_bounds_m3v8 13 3 12 (by norm_num) (by norm_num) (by norm_num)
    (by left; rfl) (by norm_num) t B LC e rootBox zroot k χ hchiq hχval
    hznorm hroot_err hboxnorm hB hlog hlogabs (by norm_num) hRc_norm
  dsimp only at hfin_raw
  have hfin0 : ‖(Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
      ((Finset.range 3).sum (fun n => P (13*n+a) 0) + P (Mfun a) 0 * TC (Rc a 0))) -
      TC (Pbox k 0)‖ ≤ 1 / 50 := by
    simpa [TC, gadd, gsub, gmul, gscale, gpow, ginv, chiBox, Tpair, Pbox, sQ, invQ, Mfun, Rc, cQ, P, rootBox, e, t] using hfin_raw.1
  have hfin1 : ‖(Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
      ((Finset.range 3).sum (fun n => P (13*n+a) 1) + P (Mfun a) 1 * TC (Rc a 0) +
        P (Mfun a) 0 * TC (Rc a 1))) - TC (Pbox k 1)‖ ≤ 11 / 200 := by
    simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv, chiBox, Tpair, Pbox, sQ, invQ, Mfun, Rc, cQ, P, rootBox, e, t, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_zero, pow_one, Nat.cast_one, mul_one, one_mul] using hfin_raw.2.1
  have hfin2 : ‖(Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
      ((Finset.range 3).sum (fun n => P (13*n+a) 2) + P (Mfun a) 2 * TC (Rc a 0) +
        2 * (P (Mfun a) 1 * TC (Rc a 1)) + P (Mfun a) 0 * TC (Rc a 2))) -
      TC (Pbox k 2)‖ ≤ 1 / 2 := by
    simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv, chiBox, Tpair, Pbox, sQ, invQ, Mfun, Rc, cQ, P, rootBox, e, t, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_zero, pow_one, Nat.cast_one, mul_one, one_mul] using hfin_raw.2.2.1
  have hfin3 : ‖(Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
      ((Finset.range 3).sum (fun n => P (13*n+a) 3) + P (Mfun a) 3 * TC (Rc a 0) +
        3 * (P (Mfun a) 2 * TC (Rc a 1)) + 3 * (P (Mfun a) 1 * TC (Rc a 2)) +
        P (Mfun a) 0 * TC (Rc a 3))) - TC (Pbox k 3)‖ ≤ 5 := by
    simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv, chiBox, Tpair, Pbox, sQ, invQ, Mfun, Rc, cQ, P, rootBox, e, t, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_zero, pow_one, Nat.cast_one, mul_one, one_mul] using hfin_raw.2.2.2
  -- Rc equalities at center
  have hRc0 : ∀ a ∈ Finset.Icc 1 13, TC (Rc a 0) =
      (((13*3+a:ℕ):ℂ) / (13:ℂ)) * (c - 1)⁻¹ + 1 / 2 +
        (13:ℂ) * c / (12 * (((13*3+a:ℕ):ℂ))) := by
    intro a ha
    have hs := Rc_spec_m3v8 13 3 a 0 (by norm_num) t (by simpa [c] using hc1_ne) (by norm_num)
    dsimp only at hs
    simpa [TC, gadd, gsub, gmul, gscale, gpow, ginv, sQ, invQ, Mfun, Rc, c, div_mul_eq_mul_div] using hs
  have hRc1 : ∀ a ∈ Finset.Icc 1 13, TC (Rc a 1) =
      -(((13*3+a:ℕ):ℂ) / (13:ℂ)) * ((c - 1)^2)⁻¹ +
        (13:ℂ) / (12 * (((13*3+a:ℕ):ℂ))) := by
    intro a ha
    have hs := Rc_spec_m3v8 13 3 a 1 (by norm_num) t (by simpa [c] using hc1_ne) (by norm_num)
    dsimp only at hs
    simpa [TC, gadd, gsub, gmul, gscale, gpow, ginv, sQ, invQ, Mfun, Rc, c] using hs
  have hRc2 : ∀ a ∈ Finset.Icc 1 13, TC (Rc a 2) =
      2 * (((13*3+a:ℕ):ℂ) / (13:ℂ)) * ((c - 1)^3)⁻¹ := by
    intro a ha
    have hs := Rc_spec_m3v8 13 3 a 2 (by norm_num) t (by simpa [c] using hc1_ne) (by norm_num)
    dsimp only at hs
    simpa [TC, gadd, gsub, gmul, gscale, gpow, ginv, sQ, invQ, Mfun, Rc, c] using hs
  have hRc3 : ∀ a ∈ Finset.Icc 1 13, TC (Rc a 3) =
      -6 * (((13*3+a:ℕ):ℂ) / (13:ℂ)) * ((c - 1)^4)⁻¹ := by
    intro a ha
    have hs := Rc_spec_m3v8 13 3 a 3 (by norm_num) t (by simpa [c] using hc1_ne) (by norm_num)
    dsimp only at hs
    simpa [TC, gadd, gsub, gmul, gscale, gpow, ginv, sQ, invQ, Mfun, Rc, c] using hs
  have hF0c : F0 c = (Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
      ((Finset.range 3).sum (fun n => P (13*n+a) 0) + P (Mfun a) 0 * TC (Rc a 0))) := by
    dsimp only [F0]
    refine Finset.sum_congr rfl ?_
    intro a ha
    dsimp only [Ta0, P, Mfun]
    rw [hRc0 a ha]
    simp only [hcQeqc, pow_zero, one_mul]
  have hF1c : F1 c = (Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
      ((Finset.range 3).sum (fun n => P (13*n+a) 1) + P (Mfun a) 1 * TC (Rc a 0) +
        P (Mfun a) 0 * TC (Rc a 1))) := by
    dsimp only [F1]
    refine Finset.sum_congr rfl ?_
    intro a ha
    dsimp only [Ta1, P, Mfun]
    rw [hRc0 a ha, hRc1 a ha]
    simp only [hcQeqc, Nat.cast_one, pow_zero, pow_one, mul_one, one_mul]
  have hF2c : F2 c = (Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
      ((Finset.range 3).sum (fun n => P (13*n+a) 2) + P (Mfun a) 2 * TC (Rc a 0) +
        2 * (P (Mfun a) 1 * TC (Rc a 1)) + P (Mfun a) 0 * TC (Rc a 2))) := by
    dsimp only [F2]
    refine Finset.sum_congr rfl ?_
    intro a ha
    dsimp only [Ta2, P, Mfun]
    rw [hRc0 a ha, hRc1 a ha, hRc2 a ha]
    simp only [hcQeqc, pow_zero, pow_one, mul_one, one_mul]
  have hF3c : F3 c = (Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
      ((Finset.range 3).sum (fun n => P (13*n+a) 3) + P (Mfun a) 3 * TC (Rc a 0) +
        3 * (P (Mfun a) 2 * TC (Rc a 1)) + 3 * (P (Mfun a) 1 * TC (Rc a 2)) +
        P (Mfun a) 0 * TC (Rc a 3))) := by
    dsimp only [F3]
    refine Finset.sum_congr rfl ?_
    intro a ha
    dsimp only [Ta3, P, Mfun]
    rw [hRc0 a ha, hRc1 a ha, hRc2 a ha, hRc3 a ha]
    simp only [hcQeqc, pow_zero, pow_one, mul_one, one_mul]
  have hF0low : k ≠ 5 → (43 / 100 : ℝ) ≤ ‖F0 c‖ := by
    intro hkne
    rw [hF0c]
    have hp := hP0 k hk1 hk11 hkne
    have htri : ‖TC (Pbox k 0)‖ ≤
        ‖(Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
          ((Finset.range 3).sum (fun n => P (13*n+a) 0) + P (Mfun a) 0 * TC (Rc a 0)))‖ +
        ‖(Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
          ((Finset.range 3).sum (fun n => P (13*n+a) 0) + P (Mfun a) 0 * TC (Rc a 0))) -
          TC (Pbox k 0)‖ := by
      have hsplit : TC (Pbox k 0) =
          (Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
            ((Finset.range 3).sum (fun n => P (13*n+a) 0) + P (Mfun a) 0 * TC (Rc a 0))) -
          ((Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
            ((Finset.range 3).sum (fun n => P (13*n+a) 0) + P (Mfun a) 0 * TC (Rc a 0))) -
            TC (Pbox k 0)) := by ring
      rw [congrArg (fun w : ℂ => ‖w‖) hsplit]; exact norm_sub_le _ _
    linarith
  have hF1up : ‖F1 c‖ ≤ 411 / 200 := by
    rw [hF1c]
    have h1 : ‖(Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
        ((Finset.range 3).sum (fun n => P (13*n+a) 1) + P (Mfun a) 1 * TC (Rc a 0) +
          P (Mfun a) 0 * TC (Rc a 1)))‖ ≤
        ‖TC (Pbox k 1)‖ +
        ‖(Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
          ((Finset.range 3).sum (fun n => P (13*n+a) 1) + P (Mfun a) 1 * TC (Rc a 0) +
            P (Mfun a) 0 * TC (Rc a 1))) - TC (Pbox k 1)‖ := by
      have hsplit : (Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
          ((Finset.range 3).sum (fun n => P (13*n+a) 1) + P (Mfun a) 1 * TC (Rc a 0) +
            P (Mfun a) 0 * TC (Rc a 1))) =
          TC (Pbox k 1) + ((Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
            ((Finset.range 3).sum (fun n => P (13*n+a) 1) + P (Mfun a) 1 * TC (Rc a 0) +
              P (Mfun a) 0 * TC (Rc a 1))) - TC (Pbox k 1)) := by ring
      rw [congrArg (fun w : ℂ => ‖w‖) hsplit]; exact norm_add_le _ _
    have hp := hP1up
    have hf := hfin1
    linarith
  have hF1low : k = 5 → (233 / 300 : ℝ) ≤ ‖F1 c‖ := by
    intro hkeq
    rw [hF1c]
    have hp := hP1low hkeq
    have htri : ‖TC (Pbox k 1)‖ ≤
        ‖(Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
          ((Finset.range 3).sum (fun n => P (13*n+a) 1) + P (Mfun a) 1 * TC (Rc a 0) +
            P (Mfun a) 0 * TC (Rc a 1)))‖ +
        ‖(Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
          ((Finset.range 3).sum (fun n => P (13*n+a) 1) + P (Mfun a) 1 * TC (Rc a 0) +
            P (Mfun a) 0 * TC (Rc a 1))) - TC (Pbox k 1)‖ := by
      have hsplit : TC (Pbox k 1) =
          (Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
            ((Finset.range 3).sum (fun n => P (13*n+a) 1) + P (Mfun a) 1 * TC (Rc a 0) +
              P (Mfun a) 0 * TC (Rc a 1))) -
          ((Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
            ((Finset.range 3).sum (fun n => P (13*n+a) 1) + P (Mfun a) 1 * TC (Rc a 0) +
              P (Mfun a) 0 * TC (Rc a 1))) - TC (Pbox k 1)) := by ring
      rw [congrArg (fun w : ℂ => ‖w‖) hsplit]; exact norm_sub_le _ _
    have hf := hfin1
    linarith
  have hF2up : k = 5 → ‖F2 c‖ ≤ 3 / 2 := by
    intro hkeq
    rw [hF2c]
    have h1 : ‖(Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
        ((Finset.range 3).sum (fun n => P (13*n+a) 2) + P (Mfun a) 2 * TC (Rc a 0) +
          2 * (P (Mfun a) 1 * TC (Rc a 1)) + P (Mfun a) 0 * TC (Rc a 2)))‖ ≤
        ‖TC (Pbox k 2)‖ + 1 / 2 := by
      have hsplit : (Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
          ((Finset.range 3).sum (fun n => P (13*n+a) 2) + P (Mfun a) 2 * TC (Rc a 0) +
            2 * (P (Mfun a) 1 * TC (Rc a 1)) + P (Mfun a) 0 * TC (Rc a 2))) =
          TC (Pbox k 2) + ((Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
            ((Finset.range 3).sum (fun n => P (13*n+a) 2) + P (Mfun a) 2 * TC (Rc a 0) +
              2 * (P (Mfun a) 1 * TC (Rc a 1)) + P (Mfun a) 0 * TC (Rc a 2))) - TC (Pbox k 2)) := by ring
      rw [congrArg (fun w : ℂ => ‖w‖) hsplit]
      have := norm_add_le (TC (Pbox k 2))
        ((Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
          ((Finset.range 3).sum (fun n => P (13*n+a) 2) + P (Mfun a) 2 * TC (Rc a 0) +
            2 * (P (Mfun a) 1 * TC (Rc a 1)) + P (Mfun a) 0 * TC (Rc a 2))) - TC (Pbox k 2))
      linarith [hfin2]
    have hp := hP2 hkeq
    linarith
  have hF3up : k = 5 → ‖F3 c‖ ≤ 7 := by
    intro hkeq
    rw [hF3c]
    have h1 : ‖(Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
        ((Finset.range 3).sum (fun n => P (13*n+a) 3) + P (Mfun a) 3 * TC (Rc a 0) +
          3 * (P (Mfun a) 2 * TC (Rc a 1)) + 3 * (P (Mfun a) 1 * TC (Rc a 2)) +
          P (Mfun a) 0 * TC (Rc a 3)))‖ ≤ ‖TC (Pbox k 3)‖ + 5 := by
      have hsplit : (Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
          ((Finset.range 3).sum (fun n => P (13*n+a) 3) + P (Mfun a) 3 * TC (Rc a 0) +
            3 * (P (Mfun a) 2 * TC (Rc a 1)) + 3 * (P (Mfun a) 1 * TC (Rc a 2)) +
            P (Mfun a) 0 * TC (Rc a 3))) =
          TC (Pbox k 3) + ((Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
            ((Finset.range 3).sum (fun n => P (13*n+a) 3) + P (Mfun a) 3 * TC (Rc a 0) +
              3 * (P (Mfun a) 2 * TC (Rc a 1)) + 3 * (P (Mfun a) 1 * TC (Rc a 2)) +
              P (Mfun a) 0 * TC (Rc a 3))) - TC (Pbox k 3)) := by ring
      rw [congrArg (fun w : ℂ => ‖w‖) hsplit]
      have := norm_add_le (TC (Pbox k 3))
        ((Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
          ((Finset.range 3).sum (fun n => P (13*n+a) 3) + P (Mfun a) 3 * TC (Rc a 0) +
            3 * (P (Mfun a) 2 * TC (Rc a 1)) + 3 * (P (Mfun a) 1 * TC (Rc a 2)) +
            P (Mfun a) 0 * TC (Rc a 3))) - TC (Pbox k 3))
      linarith [hfin3]
    have hp := hP3 hkeq
    linarith
  -- derivatives of the finite parts
  have hFder0 : ∀ z, ‖z - c‖ ≤ 1 / 5 → HasDerivAt F0 (F1 z) z := by
    intro z hz
    have hzne1 := hz1_of z hz
    change HasDerivAt (fun w => (Finset.Icc 1 13).sum (fun a =>
        χ ((a:ℕ):ZMod 13) * Ta0 a w))
      ((Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) * Ta1 a z)) z
    refine HasDerivAt.fun_sum ?_
    intro a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have hd := hasDerivAt_T0_m3v8 13 3 a (by norm_num) ha1 z hzne1
    simpa only [Ta0, Ta1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hd.const_mul (χ ((a:ℕ):ZMod 13))
  have hFder1 : ∀ z, ‖z - c‖ ≤ 1 / 5 → HasDerivAt F1 (F2 z) z := by
    intro z hz
    have hzne1 := hz1_of z hz
    change HasDerivAt (fun w => (Finset.Icc 1 13).sum (fun a =>
        χ ((a:ℕ):ZMod 13) * Ta1 a w))
      ((Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) * Ta2 a z)) z
    refine HasDerivAt.fun_sum ?_
    intro a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have hd := hasDerivAt_T1_m3v8 13 3 a (by norm_num) ha1 z hzne1
    simpa only [Ta1, Ta2, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hd.const_mul (χ ((a:ℕ):ZMod 13))
  have hFder2 : ∀ z, ‖z - c‖ ≤ 1 / 5 → HasDerivAt F2 (F3 z) z := by
    intro z hz
    have hzne1 := hz1_of z hz
    change HasDerivAt (fun w => (Finset.Icc 1 13).sum (fun a =>
        χ ((a:ℕ):ZMod 13) * Ta2 a w))
      ((Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) * Ta3 a z)) z
    refine HasDerivAt.fun_sum ?_
    intro a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have hd := hasDerivAt_T2_m3v8 13 3 a (by norm_num) ha1 z hzne1
    simpa only [Ta2, Ta3, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hd.const_mul (χ ((a:ℕ):ZMod 13))
  -- remainder identities
  have hLeq : ∀ z, ‖z - c‖ ≤ 1 / 5 → DirichletCharacter.LFunction χ z = F0 z + Efun z := by
    intro z hz
    have hzne1 := hz1_of z hz
    have hzre := hzre_of z hz
    have h := L_sub_P0_m3v8 χ (by norm_num) (N := 3) (s := z) hzre hzne1
    have hFinEq : (Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
        ((Finset.range 3).sum (fun n => (((13*n+a:ℕ):ℂ))^(-z)) +
          (((13*3+a:ℕ):ℂ))^(-z) *
            (((((13*3+a:ℕ):ℂ)) / (13:ℂ)) * ((z - 1)⁻¹) + 1 / 2 +
              (13:ℂ) * z / (12 * ((((13*3+a:ℕ):ℂ))))))) = F0 z := by
      simp only [F0, Ta0]
    have hEeq : (13:ℂ)^(-z) * (Finset.Icc 1 13).sum (fun a =>
        χ ((a:ℕ):ZMod 13) * (-(z * (z + 1) / 2) *
          ∫ u in Ioi (3:ℝ),
            ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
              ((((u : ℝ) + (a : ℝ) / 13 : ℝ)) : ℂ) ^ (-z - 2))) = Efun z := by
      dsimp only [Efun, β, J]
    simp only [Nat.cast_ofNat] at h
    rw [hFinEq, hEeq] at h
    have h2 := congrArg (fun w : ℂ => w + F0 z) h
    simpa [sub_add_cancel, add_comm] using h2
  have hEdiff : DifferentiableOn ℂ Efun (Metric.ball c (1 / 5)) := by
    intro z hzball
    have hzlt : ‖z - c‖ < 1 / 5 := by
      have := Metric.mem_ball.mp hzball
      simpa [dist_eq_norm, norm_sub_rev] using this
    have hzre : -1 < z.re := by
      have h1 := Complex.abs_re_le_norm (z - c)
      have hre : (z - c).re = z.re - 1 / 2 := by simp [c]
      rw [hre] at h1
      have := (abs_le.mp h1).1
      linarith
    have hd := hasDerivAt_Efun_m3v8 13 3 (by norm_num) χ hzre
    dsimp only at hd
    have hdd : DifferentiableAt ℂ Efun z := by
      simpa [Efun, β, J] using hd.differentiableAt
    exact hdd.differentiableWithinAt
  -- E bounds
  have hEvalue : ‖Efun c‖ ≤ 1 / 8 := by
    have hEv := E_value_bound_m3v8 13 3 (by norm_num) (by norm_num) χ hc_pos hchiq
      (σmin := 1 / 2) (rhoS := 3 / 2) (qneg := (1 / 3 : ℝ)) (pb := ((9 / 10 : ℝ) : ℝ))
      (S := (((1854/1000 : ℝ)) : ℝ))
      (by norm_num) (by rw [hz_center_re]) (by norm_num) (by norm_num)
      (by rw [hz_center_re]; exact hqpow_c) (by norm_num) hpc (by norm_num) hS0
    dsimp only at hEv
    have h2 : ‖Efun c‖ ≤ (1 / 3 : ℝ) * (((9 / 10 : ℝ) : ℝ) * ((1 / (6 * (1 / 2 + 1))) * (((1854/1000 : ℝ)) : ℝ))) := by
      simpa [Efun, β, J] using hEv
    exact h2.trans (by norm_num)
  have hp_disk : ∀ s : ℂ, ‖s - c‖ ≤ 1 / 5 → ‖s * (s + 1) / 2‖ ≤ (6 / 5 : ℝ) := by
    intro s hs
    have hsplit : s * (s + 1) / 2 = c * (c + 1) / 2 + (s - c) * (c + 1 / 2) + (s - c) * (s - c) / 2 := by ring
    have h1 : ‖(s - c) * (c + 1 / 2)‖ = ‖s - c‖ * ‖c + 1 / 2‖ := norm_mul _ _
    have h2 : ‖(s - c) * (s - c) / 2‖ = ‖s - c‖ ^ 2 / 2 := by
      rw [norm_div, norm_mul]
      have h2n : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
      rw [h2n]
      ring
    calc ‖s * (s + 1) / 2‖
        = ‖c * (c + 1) / 2 + (s - c) * (c + 1 / 2) + (s - c) * (s - c) / 2‖ := by rw [hsplit]
      _ ≤ ‖c * (c + 1) / 2 + (s - c) * (c + 1 / 2)‖ + ‖(s - c) * (s - c) / 2‖ := norm_add_le _ _
      _ ≤ (‖c * (c + 1) / 2‖ + ‖(s - c) * (c + 1 / 2)‖) + ‖(s - c) * (s - c) / 2‖ := by
            gcongr; exact norm_add_le _ _
      _ ≤ (9 / 10 : ℝ) + (1 / 5) * (27 / 20 : ℝ) + (1 / 5) ^ 2 / 2 := by
            rw [h1, h2]
            have hsc : ‖s - c‖ ≤ 1 / 5 := hs
            have hscn : 0 ≤ ‖s - c‖ := norm_nonneg _
            nlinarith [hpc, hdpc]
      _ ≤ (6 / 5 : ℝ) := by norm_num
  have hdp_disk : ∀ s : ℂ, ‖s - c‖ ≤ 1 / 5 → ‖s + 1 / 2‖ ≤ (31 / 20 : ℝ) := by
    intro s hs
    have hsplit : s + 1 / 2 = (c + 1 / 2) + (s - c) := by ring
    calc ‖s + 1 / 2‖ = ‖(c + 1 / 2) + (s - c)‖ := by rw [hsplit]
      _ ≤ ‖c + 1 / 2‖ + ‖s - c‖ := norm_add_le _ _
      _ ≤ (27 / 20 : ℝ) + 1 / 5 := by linarith [hdpc, hs]
      _ ≤ (31 / 20 : ℝ) := by norm_num
  have hEcenter : ‖deriv Efun c‖ ≤ 53 / 100 := by
    have hd0 := hasDerivAt_Efun_m3v8 13 3 (by norm_num) χ (by rw [hz_center_re]; norm_num : -1 < c.re)
    dsimp only at hd0
    have hEv := E_deriv_bound_m3v8 13 3 (by norm_num) (by norm_num) (by norm_num) χ hc_pos hchiq
      (σmin := 1 / 2) (rhoS := 3 / 2) (qneg := (1 / 3 : ℝ)) (pb := ((9 / 10 : ℝ) : ℝ)) (dpb := ((27 / 20 : ℝ) : ℝ))
      (logqb := (29 / 10 : ℝ)) (S := (((1854/1000 : ℝ)) : ℝ))
      (by norm_num) (by rw [hz_center_re]) (by norm_num) (by norm_num) (by rw [hz_center_re]; exact hqpow_c) (by norm_num) hpc (by norm_num) hdpc
      (by norm_num) (by simpa using hlogq_le) (by norm_num) hS0
    dsimp only at hEv
    have h2 : ‖(deriv Efun) c‖ ≤ (1 / 3 : ℝ) *
        ((((27 / 20 : ℝ) : ℝ) + ((9 / 10 : ℝ) : ℝ) * (2 + 1 / (1 / 2 + 1)) +
          (29 / 10 : ℝ) * ((9 / 10 : ℝ) : ℝ)) * ((1 / (6 * (1 / 2 + 1))) * (((1854/1000 : ℝ)) : ℝ))) := by
      have heq := hd0.deriv
      simp only [Nat.cast_ofNat] at heq
      simp only [Efun, β, J]
      rw [heq]
      simpa [β, J] using hEv
    exact h2.trans (by norm_num)
  have hEdisk : ∀ s : ℂ, ‖s - c‖ ≤ 1 / 5 → ‖deriv Efun s‖ ≤ 2 := by
    intro s hs
    have hre : (3 / 10 : ℝ) ≤ s.re := by
      have h1 := Complex.abs_re_le_norm (s - c)
      have hre : (s - c).re = s.re - 1 / 2 := by simp [c]
      rw [hre] at h1
      have := (abs_le.mp h1).1
      linarith
    have hs0 : 0 < s.re := by linarith
    have hqpow_s : (13 : ℝ) ^ (-s.re) ≤ 1 / 2 := hqpow_half s.re hre
    have hd0 := hasDerivAt_Efun_m3v8 13 3 (by norm_num) χ (by linarith : -1 < s.re)
    dsimp only at hd0
    have hEv := E_deriv_bound_m3v8 13 3 (by norm_num) (by norm_num) (by norm_num) χ hs0 hchiq
      (σmin := 3 / 10) (rhoS := 13 / 10) (qneg := 1 / 2) (pb := ((6 / 5 : ℝ) : ℝ)) (dpb := ((31 / 20 : ℝ) : ℝ))
      (logqb := (29 / 10 : ℝ)) (S := (((2376/1000 : ℝ)) : ℝ))
      (by norm_num) hre (by norm_num) (by norm_num) hqpow_s
      (by nlinarith [hp_disk s hs]) (by nlinarith [hp_disk s hs]) (by norm_num)
      (by nlinarith [hdp_disk s hs]) (by norm_num) (by simpa using hlogq_le) (by norm_num) hS13
    dsimp only at hEv
    have h2 : ‖deriv Efun s‖ ≤ (1 / 2 : ℝ) *
        ((((31 / 20 : ℝ) : ℝ) + ((6 / 5 : ℝ) : ℝ) * (2 + 1 / (3 / 10 + 1)) +
          (29 / 10 : ℝ) * ((6 / 5 : ℝ) : ℝ)) * ((1 / (6 * (3 / 10 + 1))) * (((2376/1000 : ℝ)) : ℝ))) := by
      have heq := hd0.deriv
      simp only [Nat.cast_ofNat] at heq
      simp only [Efun, β, J]
      rw [heq]
      simpa [β, J] using hEv
    exact h2.trans (by norm_num)
  -- R bounds on the small discs
  have hAb_all : ∀ a ∈ Finset.Icc 1 (13 - 1),
      ‖((13*3+a:ℕ):ℂ) / (13:ℂ)‖ ≤ (4 : ℝ) := by
    intro a ha
    obtain ⟨ha1, haq⟩ := Finset.mem_Icc.mp ha
    have hnat : 13*3+a ≤ 4*13 := by omega
    have hnorm : ‖(((13*3+a:ℕ)):ℂ) / (13:ℂ)‖ = (((13*3+a:ℕ)):ℝ) / (13:ℝ) := by
      rw [norm_div]
      have hqnorm : ‖(13:ℂ)‖ = (13:ℝ) := by norm_num
      have hEnorm : ‖(((13*3+a:ℕ)):ℂ)‖ = (((13*3+a:ℕ)):ℝ) := by
        rw [show ((13*3+a:ℕ):ℂ) = ((((13*3+a:ℕ):ℝ)) : ℂ) by push_cast; ring]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [hqnorm, hEnorm]
    rw [hnorm, div_le_iff₀ (by norm_num : (0:ℝ) < 13)]
    have hR : (((13*3+a:ℕ)):ℝ) ≤ (4:ℝ) * (13:ℝ) := by exact_mod_cast hnat
    linarith
  have hBb_all : ∀ a ∈ Finset.Icc 1 (13 - 1),
      ‖(13:ℂ) / (12 * (((13*3+a:ℕ)):ℂ))‖ ≤ 1 / 10 := by
    intro a ha
    obtain ⟨ha1, haq⟩ := Finset.mem_Icc.mp ha
    have hnat : 10*13 ≤ 12*(13*3+a) := by omega
    have hnorm : ‖(13:ℂ) / (12 * (((13*3+a:ℕ)):ℂ))‖ =
        (13:ℝ) / (12 * (((13*3+a:ℕ)):ℝ)) := by
      rw [norm_div, norm_mul]
      have hqnorm : ‖(13:ℂ)‖ = (13:ℝ) := by norm_num
      have h12norm : ‖(12:ℂ)‖ = (12:ℝ) := by norm_num
      have hEnorm : ‖(((13*3+a:ℕ)):ℂ)‖ = (((13*3+a:ℕ)):ℝ) := by
        rw [show ((13*3+a:ℕ):ℂ) = ((((13*3+a:ℕ):ℝ)) : ℂ) by push_cast; ring]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [hqnorm, h12norm, hEnorm]
    have hpos : (0 : ℝ) < 12 * (((13*3+a:ℕ)):ℝ) := by
      have hnatpos : (0 : ℝ) < (((13*3+a:ℕ)):ℝ) := by
        exact_mod_cast (show 0 < 13*3+a by omega)
      exact mul_pos (by norm_num) hnatpos
    rw [hnorm, div_le_iff₀ hpos]
    have hR : (10:ℝ)*(13:ℝ) ≤ 12*(((13*3+a:ℕ)):ℝ) := by exact_mod_cast hnat
    linarith
  have hInvBall : ∀ z : ℂ, ‖z - c‖ ≤ 1 / 10 → ‖(z - 1)⁻¹‖ ≤ 2 := by
    intro z hz
    have hzc : ‖c - 1‖ ≤ ‖z - 1‖ + ‖z - c‖ := by
      have hdecomp : c - 1 = (z - 1) - (z - c) := by ring
      calc ‖c - 1‖ = ‖(z - 1) - (z - c)‖ := by rw [hdecomp]
        _ ≤ ‖z - 1‖ + ‖z - c‖ := norm_sub_le _ _
    have hzg : (1 / 2 : ℝ) ≤ ‖z - 1‖ := by linarith [hcenter_ge, hz, hzc]
    have hpos : 0 < ‖z - 1‖ := by linarith
    rw [norm_inv]
    have hinv := (inv_le_inv₀ hpos (by norm_num : (0 : ℝ) < 1 / 2)).2 hzg
    norm_num at hinv ⊢
    exact hinv
  have hZBall : ∀ z : ℂ, ‖z - c‖ ≤ 1 / 10 → ‖z‖ ≤ (6 / 5 : ℝ) := by
    intro z hz
    have hsum : ‖z‖ ≤ ‖c‖ + ‖z - c‖ := by
      have hsplit : z = c + (z - c) := by ring
      calc ‖z‖ = ‖c + (z - c)‖ := congrArg (fun w : ℂ => ‖w‖) hsplit
        _ ≤ ‖c‖ + ‖z - c‖ := norm_add_le _ _
    have hnormc : ‖c‖ ≤ (11 / 10 : ℝ) := hcnorm
    have hzb : (11 / 10 : ℝ) + 1 / 10 ≤ (6 / 5 : ℝ) := by norm_num
    linarith
  have hC2 : ∀ z : ℂ, ‖z - c‖ ≤ 1 / 100 → ‖F2 z‖ ≤ 2500 := by
    intro z hz
    have hz10 : ‖z - c‖ ≤ 1 / 10 := by linarith
    have hzre : (2 / 5 : ℝ) ≤ z.re := hzre_2_5 z hz10
    change ‖(Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) * Ta2 a z)‖ ≤ 2500
    refine (norm_sum_le _ _).trans ?_
    have hdrop : (∑ a ∈ Finset.Icc 1 13, ‖χ ((a:ℕ):ZMod 13) * Ta2 a z‖)
        = ∑ a ∈ Finset.Icc 1 (13 - 1), ‖χ ((a:ℕ):ZMod 13) * Ta2 a z‖ := by
      apply sum_elim_last_real_m3v8 (by norm_num)
      rw [hchiq, zero_mul, norm_zero]
    rw [hdrop]
    calc (∑ a ∈ Finset.Icc 1 (13 - 1), ‖χ ((a:ℕ):ZMod 13) * Ta2 a z‖)
        ≤ ∑ _a ∈ Finset.Icc 1 (13 - 1), (3956/25 : ℝ) := by
          refine Finset.sum_le_sum ?_
          intro a ha
          have hmem := Finset.mem_Icc.mp ha
          have ha1 := hmem.1
          have haq := hmem.2
          have hA := hAb_all a ha
          have hB := hBb_all a ha
          have hRb := R_bounds_general_m3v8 (((13*3+a:ℕ):ℂ) / (13:ℂ))
            ((13:ℂ) / (12 * (((13*3+a:ℕ):ℂ)))) z (Ab := (4:ℝ)) (Bb := (1/10:ℝ)) (Zb := (6 / 5 : ℝ))
            (by norm_num) (by norm_num) hA hB (hZBall z hz10) (hInvBall z hz10)
          have h0 : ‖(((13*3+a:ℕ):ℂ) / (13:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
              (13:ℂ) * z / (12 * (((13*3+a:ℕ):ℂ)))‖ ≤ (431 / 50 : ℝ) := by
            have := hRb.1
            have heq : ((13:ℂ) / (12 * (((13*3+a:ℕ):ℂ)))) * z =
                (13:ℂ) * z / (12 * (((13*3+a:ℕ):ℂ))) := by
              rw [div_mul_eq_mul_div]
            rw [← heq]
            norm_num at this ⊢
            exact this
          have h1 : ‖-(((13*3+a:ℕ):ℂ) / (13:ℂ)) * ((z - 1)^2)⁻¹ +
              (13:ℂ) / (12 * (((13*3+a:ℕ):ℂ)))‖ ≤ (161 / 10 : ℝ) := by
            have := hRb.2.1; norm_num at this ⊢; exact this
          have h2 : ‖2 * (((13*3+a:ℕ):ℂ) / (13:ℂ)) * ((z - 1)^3)⁻¹‖ ≤ (64 / 1 : ℝ) := by
            have := hRb.2.2.1; norm_num at this ⊢; exact this
          have hM51 : 13*3+a ≤ 51 := by omega
          have hmp := nat_cpow_norm_le_third_m3v8 (m := 13*3+a) (by omega) hzre
          have hTa := Ta2_norm_le_m3v8 13 3 a (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            ha1 haq hzre hM51 h0 h1 h2 hmp (by norm_num) (by norm_num) (by norm_num)
          have hTa' : ‖Ta2 a z‖ ≤ (3956 / 25 : ℝ) := by
            have h := hTa
            simp only [Ta2]
            norm_num at h ⊢
            exact h
          rw [norm_mul]
          simpa using mul_le_mul (χ.norm_le_one _) hTa' (norm_nonneg _) (by norm_num)
      _ = ((13 - 1 : ℕ) : ℝ) * (3956/25 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
      _ ≤ 2500 := by norm_num
  have hC3 : ∀ z : ℂ, ‖z - c‖ ≤ 1 / 10 → ‖F3 z‖ ≤ 10000 := by
    intro z hz
    have hzre : (2 / 5 : ℝ) ≤ z.re := hzre_2_5 z hz
    change ‖(Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) * Ta3 a z)‖ ≤ 10000
    refine (norm_sum_le _ _).trans ?_
    have hdrop : (∑ a ∈ Finset.Icc 1 13, ‖χ ((a:ℕ):ZMod 13) * Ta3 a z‖)
        = ∑ a ∈ Finset.Icc 1 (13 - 1), ‖χ ((a:ℕ):ZMod 13) * Ta3 a z‖ := by
      apply sum_elim_last_real_m3v8 (by norm_num)
      rw [hchiq, zero_mul, norm_zero]
    rw [hdrop]
    calc (∑ a ∈ Finset.Icc 1 (13 - 1), ‖χ ((a:ℕ):ZMod 13) * Ta3 a z‖)
        ≤ ∑ _a ∈ Finset.Icc 1 (13 - 1), (20278/25 : ℝ) := by
          refine Finset.sum_le_sum ?_
          intro a ha
          have hmem := Finset.mem_Icc.mp ha
          have ha1 := hmem.1
          have haq := hmem.2
          have hM51 : 13*3+a ≤ 51 := by omega
          have hA := hAb_all a ha
          have hB := hBb_all a ha
          have hRb := R_bounds_general_m3v8 (((13*3+a:ℕ):ℂ) / (13:ℂ))
            ((13:ℂ) / (12 * (((13*3+a:ℕ):ℂ)))) z (Ab := (4:ℝ)) (Bb := (1/10:ℝ)) (Zb := (6 / 5 : ℝ))
            (by norm_num) (by norm_num) hA hB (hZBall z (by linarith)) (hInvBall z hz)
          have h0 : ‖(((13*3+a:ℕ):ℂ) / (13:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
              (13:ℂ) * z / (12 * (((13*3+a:ℕ):ℂ)))‖ ≤ (431 / 50 : ℝ) := by
            have := hRb.1
            have heq : ((13:ℂ) / (12 * (((13*3+a:ℕ):ℂ)))) * z =
                (13:ℂ) * z / (12 * (((13*3+a:ℕ):ℂ))) := by
              rw [div_mul_eq_mul_div]
            rw [← heq]
            norm_num at this ⊢
            exact this
          have h1 : ‖-(((13*3+a:ℕ):ℂ) / (13:ℂ)) * ((z - 1)^2)⁻¹ +
              (13:ℂ) / (12 * (((13*3+a:ℕ):ℂ)))‖ ≤ (161 / 10 : ℝ) := by
            have := hRb.2.1; norm_num at this ⊢; exact this
          have h2 : ‖2 * (((13*3+a:ℕ):ℂ) / (13:ℂ)) * ((z - 1)^3)⁻¹‖ ≤ (64 / 1 : ℝ) := by
            have := hRb.2.2.1; norm_num at this ⊢; exact this
          have h3 : ‖-6 * (((13*3+a:ℕ):ℂ) / (13:ℂ)) * ((z - 1)^4)⁻¹‖ ≤ (384 / 1 : ℝ) := by
            have := hRb.2.2.2; norm_num at this ⊢; exact this
          have hmp := nat_cpow_norm_le_quarter_m3v8 (m := 13*3+a) (by omega) hzre
          have hTa := Ta3_norm_le_m3v8 13 3 a (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            ha1 haq hzre hM51 h0 h1 h2 h3 hmp
          have hTa' : ‖Ta3 a z‖ ≤ (20278 / 25 : ℝ) := by
            have h := hTa
            simp only [Ta3]
            norm_num at h ⊢
            exact h
          rw [norm_mul]
          simpa using mul_le_mul (χ.norm_le_one _) hTa' (norm_nonneg _) (by norm_num)
      _ = ((13 - 1 : ℕ) : ℝ) * (20278/25 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
      _ ≤ 10000 := by norm_num
  have hχne1 : χ ≠ 1 := thirteen_primitive_ne_one_m3v8 χ hχ
  have hconcl := leaf_aux_m3v8 χ c 5 k F0 F1 F2 F3 Efun hχne1
    hLeq hEdiff hFder0 hFder1 hFder2 hF0low hF1up hF1low hF2up hF3up
    hEcenter hEdisk hEvalue hC2 hC3 (by norm_num : (2500:ℝ) ≤ 2500) (by norm_num : (10000:ℝ) ≤ 10000)
  by_cases hkeq : k = 5
  · exact (hconcl.2 hkeq) ρ hρ
  · exact absurd hL ((hconcl.1 hkeq) ρ hρ)


set_option maxHeartbeats 4000000 in
private theorem seventeen_leaf_core_m3v8 (χ : DirichletCharacter ℂ 17) (hχ : χ.IsPrimitive) :
    ∀ ρ, ‖ρ - (((1 / 2 : ℝ) : ℂ) + ((39131/100000 : ℚ) : ℂ) * Complex.I)‖ < 1 / 100 →
      DirichletCharacter.LFunction χ ρ = 0 →
      deriv (DirichletCharacter.LFunction χ) ρ ≠ 0 := by
  intro ρ hρ hL
  let t : ℚ := (39131/100000 : ℚ)
  let e : ℕ → ℕ := fun a => match a with
    | 1 => 0
    | 2 => 14
    | 3 => 1
    | 4 => 12
    | 5 => 5
    | 6 => 15
    | 7 => 11
    | 8 => 10
    | 9 => 2
    | 10 => 3
    | 11 => 7
    | 12 => 13
    | 13 => 4
    | 14 => 9
    | 15 => 6
    | _ => 8
  let rootBox : ℚ × ℚ := (92387953 / 100000000, 15307337 / 40000000)
  let zroot : ℂ := Complex.exp (2 * Real.pi * Complex.I / 16)
  let kspec : ℕ := 11
  let c : ℂ := ((1 / 2 : ℝ) : ℂ) + ((t : ℚ) : ℂ) * Complex.I
  have hcdef : c = ((1 / 2 : ℝ) : ℂ) + ((39131/100000 : ℚ) : ℂ) * Complex.I := by
    simp [c, t]
  obtain ⟨k, hk1, hk11, hχgen⟩ := seventeen_primitive_gen_exp_m3v8 χ hχ
  have hzord : zroot ^ 16 = 1 := by
    dsimp only [zroot]
    rw [← Complex.exp_nat_mul (2 * Real.pi * Complex.I / (16 : ℂ)) 16]
    have harg : ((16 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (16 : ℂ)) = 2 * Real.pi * Complex.I := by
      have hMM : ((16 : ℕ) : ℂ) ≠ 0 := by norm_num
      field_simp <;> ring
    rw [harg, Complex.exp_two_pi_mul_I]
  have hχval : ∀ a ∈ Finset.Icc 1 (17 - 1),
      χ ((a : ℕ) : ZMod 17) = zroot ^ ((k * e a) % 16) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haQ : a ≤ 17 - 1 := (Finset.mem_Icc.mp ha).2
    have hup : a ≤ 16 := by omega
    have hv := seventeen_chi_value_m3v8 χ zroot k hχgen hzord a ha1 hup
    simpa only [e] using hv
  have hchiq : χ ((17 : ℕ) : ZMod 17) = 0 := by
    rw [ZMod.natCast_self]
    exact χ.map_zero' (by norm_num)
  have hboxnorm : ‖(((rootBox.1 : ℂ) + (rootBox.2 : ℂ) * Complex.I))‖ ≤ 1 + 1 / 100000 := by
    have h := norm_le_of_rat_sq_m3v8 rootBox (U := (100001 / 100000 : ℚ))
      (by norm_num) (by dsimp only [rootBox]; norm_num)
    norm_num at h ⊢
    exact h
  have hznorm : ‖zroot‖ = 1 := by
    dsimp only [zroot]
    have harg : (2 * Real.pi * Complex.I / (16:ℂ)) =
        (((2 * Real.pi / 16 : ℝ)) : ℂ) * Complex.I := by push_cast; ring
    rw [harg]
    exact Complex.norm_exp_ofReal_mul_I _
  have hroot_err_raw := root16_error_m3v8
  have hroot_err : ‖zroot - (((rootBox.1 : ℂ) + (rootBox.2 : ℂ) * Complex.I))‖ ≤ 1 / 10000000 := by
    have hrat : (((rootBox.1 : ℂ) + (rootBox.2 : ℂ) * Complex.I)) =
        ((((184775906 : ℚ) / (200000000 : ℚ) : ℚ) : ℂ) + (((76536685 : ℚ) / (200000000 : ℚ) : ℚ) : ℂ) * Complex.I) := by
      dsimp only [rootBox]
      apply Complex.ext <;> simp <;> norm_num
    rw [hrat]; simpa only [zroot] using hroot_err_raw
  obtain ⟨B, LC, hdata⟩ := table_data_17_m3v8
  dsimp only at hdata
  rcases hdata with ⟨hB, hlog, hlogabs, hP0raw, hP1upr, hP1lowr, hP2r, hP3r⟩
  let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
  let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
  let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2)
  let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
  let gscale := fun (c0 : ℚ) (z : ℚ × ℚ) => (c0*z.1, c0*z.2)
  let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
  let ginv := fun z : ℚ × ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2))
  let sQ : ℚ × ℚ := (1 / 2, t)
  let invQ := ginv (gsub sQ (1, 0))
  let Mfun : ℕ → ℕ := fun a => 17*2 + a
  let Rc : ℕ → ℕ → ℚ × ℚ := fun a r =>
    let A : ℚ := (Mfun a : ℚ)/(17 : ℚ)
    let Bc : ℚ := (17 : ℚ)/(12 * (Mfun a : ℚ))
    match r with
    | 0 => gadd (gadd (gscale A invQ) ((1/2, 0) : ℚ×ℚ)) (gscale Bc sQ)
    | 1 => gadd (gscale (-A) (gmul invQ invQ)) ((Bc, 0) : ℚ×ℚ)
    | 2 => gscale (2*A) (gpow invQ 3)
    | _ => gscale (-6*A) (gpow invQ 4)
  let chiBox : ℕ → ℕ → ℚ × ℚ := fun k0 a => gpow rootBox ((k0 * e a) % 16)
  let Tpair : ℕ → ℕ → ℚ × ℚ := fun j a =>
    gadd ((Finset.range 2).sum (fun n => gscale ((-(LC (17*n+a)))^j) (B (17*n+a))))
      (gmul (B (Mfun a)) ((Finset.range (j+1)).sum
        (fun r => gscale ((Nat.choose j r : ℚ) * ((-(LC (Mfun a)))^(j-r))) (Rc a r))))
  let Pbox : ℕ → ℕ → ℚ × ℚ := fun k0 j =>
    (Finset.Icc 1 (17 - 1)).sum (fun a => gmul (chiBox k0 a) (Tpair j a))
  let cQ : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  let P : ℕ → ℕ → ℂ := fun m j => (-(Real.log m : ℂ))^j * ((m:ℂ))^(-cQ)
  have hcQeqc : cQ = c := by simp [cQ, c]
  have hP0 : ∀ k0, 1 ≤ k0 → k0 ≤ 15 → k0 ≠ 11 →
      (9 / 20 : ℝ) ≤ ‖TC (Pbox k0 0)‖ := by
    intro k0 h1 h2 h3
    simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv, chiBox, Tpair, Pbox, sQ, invQ, Mfun, Rc, rootBox, e, t] using hP0raw k0 h1 h2 h3
  have hP1up : ‖TC (Pbox k 1)‖ ≤ 2 := by
    simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv, chiBox, Tpair, Pbox, sQ, invQ, Mfun, Rc, rootBox, e, t] using hP1upr k hk1 hk11
  have hP1low : k = 11 → (5 / 6 : ℝ) ≤ ‖TC (Pbox k 1)‖ := by
    intro hk; rw [hk]
    simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv, chiBox, Tpair, Pbox, sQ, invQ, Mfun, Rc, rootBox, e, t] using hP1lowr
  have hP2 : k = 11 → ‖TC (Pbox k 2)‖ ≤ 1 := by
    intro hk; rw [hk]
    simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv, chiBox, Tpair, Pbox, sQ, invQ, Mfun, Rc, rootBox, e, t] using hP2r
  have hP3 : k = 11 → ‖TC (Pbox k 3)‖ ≤ 2 := by
    intro hk; rw [hk]
    simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv, chiBox, Tpair, Pbox, sQ, invQ, Mfun, Rc, rootBox, e, t] using hP3r
  have hc1_ne : c - 1 ≠ 0 := by
    intro hzero; have hre := congrArg Complex.re hzero; simp [c] at hre <;> norm_num at hre
  have hcenter_ge : (3 / 5 : ℝ) ≤ ‖c - 1‖ := by
    have h := norm_ge_of_rat_sq_m3v8 (((-1 / 2 : ℚ), t) : ℚ × ℚ) (L := (3 / 5))
      (by norm_num) (by norm_num [t])
    have hc1 : (((-1 / 2 : ℚ) : ℂ) + ((t : ℚ) : ℂ) * Complex.I) = c - 1 := by
      simp only [c]; push_cast; ring
    rw [← hc1]
    norm_num at h ⊢
    exact h
  have hpc : ‖c * (c + 1) / 2‖ ≤ (1 / 2 : ℝ) := by
    have h := norm_le_of_rat_sq_m3v8 (((3 / 8 - t^2 / 2 : ℚ), t) : ℚ × ℚ) (U := (1/2 : ℚ))
      (by norm_num) (by norm_num [t])
    have heq : c * (c + 1) / 2 =
        (((3 / 8 - t^2 / 2 : ℚ) : ℂ) + ((t : ℚ) : ℂ) * Complex.I) := by
      have hcval : c = (((1 / 2 : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I) := by
        simp only [c]; push_cast; ring
      have hval : ((3 / 8 - t^2 / 2 : ℚ) : ℂ) =
          (((3 / 8 - (t : ℝ) ^ 2 / 2 : ℝ)) : ℂ) := by push_cast; ring
      have htval : ((t : ℚ) : ℂ) = ((t : ℝ) : ℂ) := by push_cast; ring
      rw [hcval, hval, htval]
      apply Complex.ext <;> simp [pow_two] <;> ring
    rw [heq]
    norm_num at h ⊢
    exact h
  have hdpc : ‖c + 1 / 2‖ ≤ (11 / 10 : ℝ) := by
    have h := norm_le_of_rat_sq_m3v8 (((1 : ℚ), t) : ℚ × ℚ) (U := (11/10 : ℚ))
      (by norm_num) (by norm_num [t])
    have heq : c + 1 / 2 = (((1 : ℚ) : ℂ) + ((t : ℚ) : ℂ) * Complex.I) := by
      simp only [c]; push_cast; ring
    rw [heq]
    norm_num at h ⊢
    exact h
  have hcnorm : ‖c‖ ≤ (7 / 10 : ℝ) := by
    have h := norm_le_of_rat_sq_m3v8 (((1 / 2 : ℚ), t) : ℚ × ℚ) (U := (7/10 : ℚ))
      (by norm_num) (by norm_num [t])
    have heq : c = (((1 / 2 : ℚ) : ℂ) + ((t : ℚ) : ℂ) * Complex.I) := by
      simp only [c]; push_cast; ring
    rw [heq]
    norm_num at h ⊢
    exact h
  have hqpow_c : (17 : ℝ) ^ (-((1 / 2 : ℝ))) ≤ (1 / 4 : ℝ) := by
    exact rpow_neg_le_quarter_seventeen_m3v8
  have hqpow_half : ∀ σ : ℝ, 3 / 10 ≤ σ → (17 : ℝ) ^ (-σ) ≤ 1 / 2 := by
    intro σ hσ; exact rpow_neg_le_half_m3v8 (by right; rfl) (by linarith)
  have hlogq_le : Real.log 17 ≤ 29 / 10 := by
    exact q_log_le_29_tenths_m3v8 (by right; rfl)
  have hz_center_re : c.re = 1 / 2 := by simp [c]
  have hc_pos : 0 < c.re := by rw [hz_center_re]; norm_num
  have hz1_of : ∀ z : ℂ, ‖z - c‖ ≤ 1 / 5 → z ≠ 1 := by
    intro z hz hz1
    subst hz1
    have : ‖(1 : ℂ) - c‖ ≤ 1 / 5 := hz
    rw [norm_sub_rev] at this
    linarith [hcenter_ge]
  have hzre_of : ∀ z : ℂ, ‖z - c‖ ≤ 1 / 5 → 0 < z.re := by
    intro z hz
    have h1 := Complex.abs_re_le_norm (z - c)
    have hre : (z - c).re = z.re - 1 / 2 := by simp [c]
    rw [hre] at h1
    have := (abs_le.mp h1).1
    linarith
  have hzre_2_5 : ∀ z : ℂ, ‖z - c‖ ≤ 1 / 10 → (2 / 5 : ℝ) ≤ z.re := by
    intro z hz
    have h1 := Complex.abs_re_le_norm (z - c)
    have hre : (z - c).re = z.re - 1 / 2 := by simp [c]
    rw [hre] at h1
    have := (abs_le.mp h1).1
    linarith
  have hS0 : (∑ a ∈ Finset.Icc 1 (17 - 1),
      ((2 : ℝ) + ((a : ℕ) : ℝ) / (17 : ℝ)) ^ (-(3 / 2 : ℝ))) ≤ ((4141/1000 : ℝ)) := by
    simpa using sum_S17_m3v8
  have hS13 : (∑ a ∈ Finset.Icc 1 (17 - 1),
      ((2 : ℝ) + ((a : ℕ) : ℝ) / (17 : ℝ)) ^ (-(13 / 10 : ℝ))) ≤ ((4951/1000 : ℝ)) := by
    simpa using sum_S17_13_m3v8
  -- derivative functions
  let Ta0 : ℕ → ℂ → ℂ := fun a z =>
    (Finset.range 2).sum (fun n => (((17*n+a:ℕ):ℂ))^(-z)) +
      (((17*2+a:ℕ):ℂ))^(-z) *
        (((((17*2+a:ℕ):ℂ)) / (17:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
          (17:ℂ) * z / (12 * ((((17*2+a:ℕ):ℂ)))))
  let Ta1 : ℕ → ℂ → ℂ := fun a z =>
    (Finset.range 2).sum (fun n => (-(Real.log (((17*n+a : ℕ)) : ℝ) : ℂ)) * (((17*n+a:ℕ):ℂ))^(-z)) +
      (-(Real.log (((17*2+a : ℕ)) : ℝ) : ℂ) * (((17*2+a:ℕ):ℂ))^(-z)) *
        (((((17*2+a:ℕ):ℂ)) / (17:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
          (17:ℂ) * z / (12 * ((((17*2+a:ℕ):ℂ))))) +
      (((17*2+a:ℕ):ℂ))^(-z) *
        (-((((17*2+a:ℕ):ℂ)) / (17:ℂ)) * ((z - 1)^2)⁻¹ +
          (17:ℂ) / (12 * ((((17*2+a:ℕ):ℂ)))))
  let Ta2 : ℕ → ℂ → ℂ := fun a z =>
    (Finset.range 2).sum (fun n => (-(Real.log (((17*n+a : ℕ)) : ℝ) : ℂ))^2 * (((17*n+a:ℕ):ℂ))^(-z)) +
      ((-(Real.log (((17*2+a : ℕ)) : ℝ) : ℂ))^2 * (((17*2+a:ℕ):ℂ))^(-z)) *
        (((((17*2+a:ℕ):ℂ)) / (17:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
          (17:ℂ) * z / (12 * ((((17*2+a:ℕ):ℂ))))) +
      2 * ((-(Real.log (((17*2+a : ℕ)) : ℝ) : ℂ) * (((17*2+a:ℕ):ℂ))^(-z)) *
        (-((((17*2+a:ℕ):ℂ)) / (17:ℂ)) * ((z - 1)^2)⁻¹ +
          (17:ℂ) / (12 * ((((17*2+a:ℕ):ℂ)))))) +
      (((17*2+a:ℕ):ℂ))^(-z) *
        (2 * ((((17*2+a:ℕ):ℂ)) / (17:ℂ)) * ((z - 1)^3)⁻¹)
  let Ta3 : ℕ → ℂ → ℂ := fun a z =>
    (Finset.range 2).sum (fun n => (-(Real.log (((17*n+a : ℕ)) : ℝ) : ℂ))^3 * (((17*n+a:ℕ):ℂ))^(-z)) +
      ((-(Real.log (((17*2+a : ℕ)) : ℝ) : ℂ))^3 * (((17*2+a:ℕ):ℂ))^(-z)) *
        (((((17*2+a:ℕ):ℂ)) / (17:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
          (17:ℂ) * z / (12 * ((((17*2+a:ℕ):ℂ))))) +
      3 * (((-(Real.log (((17*2+a : ℕ)) : ℝ) : ℂ))^2 * (((17*2+a:ℕ):ℂ))^(-z)) *
        (-((((17*2+a:ℕ):ℂ)) / (17:ℂ)) * ((z - 1)^2)⁻¹ +
          (17:ℂ) / (12 * ((((17*2+a:ℕ):ℂ)))))) +
      3 * ((-(Real.log (((17*2+a : ℕ)) : ℝ) : ℂ) * (((17*2+a:ℕ):ℂ))^(-z)) *
        (2 * ((((17*2+a:ℕ):ℂ)) / (17:ℂ)) * ((z - 1)^3)⁻¹)) +
      (((17*2+a:ℕ):ℂ))^(-z) *
        (-6 * ((((17*2+a:ℕ):ℂ)) / (17:ℂ)) * ((z - 1)^4)⁻¹)
  let β : ℕ → ℝ := fun a => (a : ℝ) / 17
  let J : ℕ → ℂ → ℂ := fun a z => ∫ u in Ioi (2:ℝ),
    ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
      ((((u : ℝ) + β a : ℝ)) : ℂ) ^ (-z - 2)
  let Efun : ℂ → ℂ := fun z => (17:ℂ)^(-z) *
    (Finset.Icc 1 17).sum (fun a => χ ((a : ℕ) : ZMod 17) *
      (-(z * (z + 1) / 2) * J a z))
  let F0 : ℂ → ℂ := fun z => (Finset.Icc 1 17).sum (fun a =>
    χ ((a : ℕ) : ZMod 17) * Ta0 a z)
  let F1 : ℂ → ℂ := fun z => (Finset.Icc 1 17).sum (fun a =>
    χ ((a : ℕ) : ZMod 17) * Ta1 a z)
  let F2 : ℂ → ℂ := fun z => (Finset.Icc 1 17).sum (fun a =>
    χ ((a : ℕ) : ZMod 17) * Ta2 a z)
  let F3 : ℂ → ℂ := fun z => (Finset.Icc 1 17).sum (fun a =>
    χ ((a : ℕ) : ZMod 17) * Ta3 a z)
  -- Rc norms and finite approximation
  have hRc_norm : ∀ a ∈ Finset.Icc 1 (17 - 1),
      ‖TC (Rc a 0)‖ ≤ 10 ∧ ‖TC (Rc a 1)‖ ≤ 17 ∧
      ‖TC (Rc a 2)‖ ≤ 64 ∧ ‖TC (Rc a 3)‖ ≤ 400 := by
    intro a ha
    obtain ⟨ha1, haq⟩ := Finset.mem_Icc.mp ha
    have hMlo : 35 ≤ 17*2+a := by omega
    have hMhi : 17*2+a ≤ 4*17 := by omega
    have hr := Rc_norm_bounds_m3v8 17 2 a (by norm_num) t (by norm_num) (by norm_num)
      hMlo hMhi (by norm_num [t])
    dsimp only at hr
    simpa [TC, gadd, gsub, gmul, gscale, gpow, ginv, sQ, invQ, Mfun, Rc, t] using hr
  have hfin_raw := finite_approx_bounds_m3v8 17 2 16 (by norm_num) (by norm_num) (by norm_num)
    (by right; rfl) (by norm_num) t B LC e rootBox zroot k χ hchiq hχval
    hznorm hroot_err hboxnorm hB hlog hlogabs (by norm_num) hRc_norm
  dsimp only at hfin_raw
  have hfin0 : ‖(Finset.Icc 1 17).sum (fun a => χ ((a:ℕ):ZMod 17) *
      ((Finset.range 2).sum (fun n => P (17*n+a) 0) + P (Mfun a) 0 * TC (Rc a 0))) -
      TC (Pbox k 0)‖ ≤ 1 / 50 := by
    simpa [TC, gadd, gsub, gmul, gscale, gpow, ginv, chiBox, Tpair, Pbox, sQ, invQ, Mfun, Rc, cQ, P, rootBox, e, t] using hfin_raw.1
  have hfin1 : ‖(Finset.Icc 1 17).sum (fun a => χ ((a:ℕ):ZMod 17) *
      ((Finset.range 2).sum (fun n => P (17*n+a) 1) + P (Mfun a) 1 * TC (Rc a 0) +
        P (Mfun a) 0 * TC (Rc a 1))) - TC (Pbox k 1)‖ ≤ 11 / 200 := by
    simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv, chiBox, Tpair, Pbox, sQ, invQ, Mfun, Rc, cQ, P, rootBox, e, t, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_zero, pow_one, Nat.cast_one, mul_one, one_mul] using hfin_raw.2.1
  have hfin2 : ‖(Finset.Icc 1 17).sum (fun a => χ ((a:ℕ):ZMod 17) *
      ((Finset.range 2).sum (fun n => P (17*n+a) 2) + P (Mfun a) 2 * TC (Rc a 0) +
        2 * (P (Mfun a) 1 * TC (Rc a 1)) + P (Mfun a) 0 * TC (Rc a 2))) -
      TC (Pbox k 2)‖ ≤ 1 / 2 := by
    simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv, chiBox, Tpair, Pbox, sQ, invQ, Mfun, Rc, cQ, P, rootBox, e, t, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_zero, pow_one, Nat.cast_one, mul_one, one_mul] using hfin_raw.2.2.1
  have hfin3 : ‖(Finset.Icc 1 17).sum (fun a => χ ((a:ℕ):ZMod 17) *
      ((Finset.range 2).sum (fun n => P (17*n+a) 3) + P (Mfun a) 3 * TC (Rc a 0) +
        3 * (P (Mfun a) 2 * TC (Rc a 1)) + 3 * (P (Mfun a) 1 * TC (Rc a 2)) +
        P (Mfun a) 0 * TC (Rc a 3))) - TC (Pbox k 3)‖ ≤ 5 := by
    simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv, chiBox, Tpair, Pbox, sQ, invQ, Mfun, Rc, cQ, P, rootBox, e, t, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_zero, pow_one, Nat.cast_one, mul_one, one_mul] using hfin_raw.2.2.2
  -- Rc equalities at center
  have hRc0 : ∀ a ∈ Finset.Icc 1 17, TC (Rc a 0) =
      (((17*2+a:ℕ):ℂ) / (17:ℂ)) * (c - 1)⁻¹ + 1 / 2 +
        (17:ℂ) * c / (12 * (((17*2+a:ℕ):ℂ))) := by
    intro a ha
    have hs := Rc_spec_m3v8 17 2 a 0 (by norm_num) t (by simpa [c] using hc1_ne) (by norm_num)
    dsimp only at hs
    simpa [TC, gadd, gsub, gmul, gscale, gpow, ginv, sQ, invQ, Mfun, Rc, c, div_mul_eq_mul_div] using hs
  have hRc1 : ∀ a ∈ Finset.Icc 1 17, TC (Rc a 1) =
      -(((17*2+a:ℕ):ℂ) / (17:ℂ)) * ((c - 1)^2)⁻¹ +
        (17:ℂ) / (12 * (((17*2+a:ℕ):ℂ))) := by
    intro a ha
    have hs := Rc_spec_m3v8 17 2 a 1 (by norm_num) t (by simpa [c] using hc1_ne) (by norm_num)
    dsimp only at hs
    simpa [TC, gadd, gsub, gmul, gscale, gpow, ginv, sQ, invQ, Mfun, Rc, c] using hs
  have hRc2 : ∀ a ∈ Finset.Icc 1 17, TC (Rc a 2) =
      2 * (((17*2+a:ℕ):ℂ) / (17:ℂ)) * ((c - 1)^3)⁻¹ := by
    intro a ha
    have hs := Rc_spec_m3v8 17 2 a 2 (by norm_num) t (by simpa [c] using hc1_ne) (by norm_num)
    dsimp only at hs
    simpa [TC, gadd, gsub, gmul, gscale, gpow, ginv, sQ, invQ, Mfun, Rc, c] using hs
  have hRc3 : ∀ a ∈ Finset.Icc 1 17, TC (Rc a 3) =
      -6 * (((17*2+a:ℕ):ℂ) / (17:ℂ)) * ((c - 1)^4)⁻¹ := by
    intro a ha
    have hs := Rc_spec_m3v8 17 2 a 3 (by norm_num) t (by simpa [c] using hc1_ne) (by norm_num)
    dsimp only at hs
    simpa [TC, gadd, gsub, gmul, gscale, gpow, ginv, sQ, invQ, Mfun, Rc, c] using hs
  have hF0c : F0 c = (Finset.Icc 1 17).sum (fun a => χ ((a:ℕ):ZMod 17) *
      ((Finset.range 2).sum (fun n => P (17*n+a) 0) + P (Mfun a) 0 * TC (Rc a 0))) := by
    dsimp only [F0]
    refine Finset.sum_congr rfl ?_
    intro a ha
    dsimp only [Ta0, P, Mfun]
    rw [hRc0 a ha]
    simp only [hcQeqc, pow_zero, one_mul]
  have hF1c : F1 c = (Finset.Icc 1 17).sum (fun a => χ ((a:ℕ):ZMod 17) *
      ((Finset.range 2).sum (fun n => P (17*n+a) 1) + P (Mfun a) 1 * TC (Rc a 0) +
        P (Mfun a) 0 * TC (Rc a 1))) := by
    dsimp only [F1]
    refine Finset.sum_congr rfl ?_
    intro a ha
    dsimp only [Ta1, P, Mfun]
    rw [hRc0 a ha, hRc1 a ha]
    simp only [hcQeqc, Nat.cast_one, pow_zero, pow_one, mul_one, one_mul]
  have hF2c : F2 c = (Finset.Icc 1 17).sum (fun a => χ ((a:ℕ):ZMod 17) *
      ((Finset.range 2).sum (fun n => P (17*n+a) 2) + P (Mfun a) 2 * TC (Rc a 0) +
        2 * (P (Mfun a) 1 * TC (Rc a 1)) + P (Mfun a) 0 * TC (Rc a 2))) := by
    dsimp only [F2]
    refine Finset.sum_congr rfl ?_
    intro a ha
    dsimp only [Ta2, P, Mfun]
    rw [hRc0 a ha, hRc1 a ha, hRc2 a ha]
    simp only [hcQeqc, pow_zero, pow_one, mul_one, one_mul]
  have hF3c : F3 c = (Finset.Icc 1 17).sum (fun a => χ ((a:ℕ):ZMod 17) *
      ((Finset.range 2).sum (fun n => P (17*n+a) 3) + P (Mfun a) 3 * TC (Rc a 0) +
        3 * (P (Mfun a) 2 * TC (Rc a 1)) + 3 * (P (Mfun a) 1 * TC (Rc a 2)) +
        P (Mfun a) 0 * TC (Rc a 3))) := by
    dsimp only [F3]
    refine Finset.sum_congr rfl ?_
    intro a ha
    dsimp only [Ta3, P, Mfun]
    rw [hRc0 a ha, hRc1 a ha, hRc2 a ha, hRc3 a ha]
    simp only [hcQeqc, pow_zero, pow_one, mul_one, one_mul]
  have hF0low : k ≠ 11 → (43 / 100 : ℝ) ≤ ‖F0 c‖ := by
    intro hkne
    rw [hF0c]
    have hp := hP0 k hk1 hk11 hkne
    have htri : ‖TC (Pbox k 0)‖ ≤
        ‖(Finset.Icc 1 17).sum (fun a => χ ((a:ℕ):ZMod 17) *
          ((Finset.range 2).sum (fun n => P (17*n+a) 0) + P (Mfun a) 0 * TC (Rc a 0)))‖ +
        ‖(Finset.Icc 1 17).sum (fun a => χ ((a:ℕ):ZMod 17) *
          ((Finset.range 2).sum (fun n => P (17*n+a) 0) + P (Mfun a) 0 * TC (Rc a 0))) -
          TC (Pbox k 0)‖ := by
      have hsplit : TC (Pbox k 0) =
          (Finset.Icc 1 17).sum (fun a => χ ((a:ℕ):ZMod 17) *
            ((Finset.range 2).sum (fun n => P (17*n+a) 0) + P (Mfun a) 0 * TC (Rc a 0))) -
          ((Finset.Icc 1 17).sum (fun a => χ ((a:ℕ):ZMod 17) *
            ((Finset.range 2).sum (fun n => P (17*n+a) 0) + P (Mfun a) 0 * TC (Rc a 0))) -
            TC (Pbox k 0)) := by ring
      rw [congrArg (fun w : ℂ => ‖w‖) hsplit]; exact norm_sub_le _ _
    linarith
  have hF1up : ‖F1 c‖ ≤ 411 / 200 := by
    rw [hF1c]
    have h1 : ‖(Finset.Icc 1 17).sum (fun a => χ ((a:ℕ):ZMod 17) *
        ((Finset.range 2).sum (fun n => P (17*n+a) 1) + P (Mfun a) 1 * TC (Rc a 0) +
          P (Mfun a) 0 * TC (Rc a 1)))‖ ≤
        ‖TC (Pbox k 1)‖ +
        ‖(Finset.Icc 1 17).sum (fun a => χ ((a:ℕ):ZMod 17) *
          ((Finset.range 2).sum (fun n => P (17*n+a) 1) + P (Mfun a) 1 * TC (Rc a 0) +
            P (Mfun a) 0 * TC (Rc a 1))) - TC (Pbox k 1)‖ := by
      have hsplit : (Finset.Icc 1 17).sum (fun a => χ ((a:ℕ):ZMod 17) *
          ((Finset.range 2).sum (fun n => P (17*n+a) 1) + P (Mfun a) 1 * TC (Rc a 0) +
            P (Mfun a) 0 * TC (Rc a 1))) =
          TC (Pbox k 1) + ((Finset.Icc 1 17).sum (fun a => χ ((a:ℕ):ZMod 17) *
            ((Finset.range 2).sum (fun n => P (17*n+a) 1) + P (Mfun a) 1 * TC (Rc a 0) +
              P (Mfun a) 0 * TC (Rc a 1))) - TC (Pbox k 1)) := by ring
      rw [congrArg (fun w : ℂ => ‖w‖) hsplit]; exact norm_add_le _ _
    have hp := hP1up
    have hf := hfin1
    linarith
  have hF1low : k = 11 → (233 / 300 : ℝ) ≤ ‖F1 c‖ := by
    intro hkeq
    rw [hF1c]
    have hp := hP1low hkeq
    have htri : ‖TC (Pbox k 1)‖ ≤
        ‖(Finset.Icc 1 17).sum (fun a => χ ((a:ℕ):ZMod 17) *
          ((Finset.range 2).sum (fun n => P (17*n+a) 1) + P (Mfun a) 1 * TC (Rc a 0) +
            P (Mfun a) 0 * TC (Rc a 1)))‖ +
        ‖(Finset.Icc 1 17).sum (fun a => χ ((a:ℕ):ZMod 17) *
          ((Finset.range 2).sum (fun n => P (17*n+a) 1) + P (Mfun a) 1 * TC (Rc a 0) +
            P (Mfun a) 0 * TC (Rc a 1))) - TC (Pbox k 1)‖ := by
      have hsplit : TC (Pbox k 1) =
          (Finset.Icc 1 17).sum (fun a => χ ((a:ℕ):ZMod 17) *
            ((Finset.range 2).sum (fun n => P (17*n+a) 1) + P (Mfun a) 1 * TC (Rc a 0) +
              P (Mfun a) 0 * TC (Rc a 1))) -
          ((Finset.Icc 1 17).sum (fun a => χ ((a:ℕ):ZMod 17) *
            ((Finset.range 2).sum (fun n => P (17*n+a) 1) + P (Mfun a) 1 * TC (Rc a 0) +
              P (Mfun a) 0 * TC (Rc a 1))) - TC (Pbox k 1)) := by ring
      rw [congrArg (fun w : ℂ => ‖w‖) hsplit]; exact norm_sub_le _ _
    have hf := hfin1
    linarith
  have hF2up : k = 11 → ‖F2 c‖ ≤ 3 / 2 := by
    intro hkeq
    rw [hF2c]
    have h1 : ‖(Finset.Icc 1 17).sum (fun a => χ ((a:ℕ):ZMod 17) *
        ((Finset.range 2).sum (fun n => P (17*n+a) 2) + P (Mfun a) 2 * TC (Rc a 0) +
          2 * (P (Mfun a) 1 * TC (Rc a 1)) + P (Mfun a) 0 * TC (Rc a 2)))‖ ≤
        ‖TC (Pbox k 2)‖ + 1 / 2 := by
      have hsplit : (Finset.Icc 1 17).sum (fun a => χ ((a:ℕ):ZMod 17) *
          ((Finset.range 2).sum (fun n => P (17*n+a) 2) + P (Mfun a) 2 * TC (Rc a 0) +
            2 * (P (Mfun a) 1 * TC (Rc a 1)) + P (Mfun a) 0 * TC (Rc a 2))) =
          TC (Pbox k 2) + ((Finset.Icc 1 17).sum (fun a => χ ((a:ℕ):ZMod 17) *
            ((Finset.range 2).sum (fun n => P (17*n+a) 2) + P (Mfun a) 2 * TC (Rc a 0) +
              2 * (P (Mfun a) 1 * TC (Rc a 1)) + P (Mfun a) 0 * TC (Rc a 2))) - TC (Pbox k 2)) := by ring
      rw [congrArg (fun w : ℂ => ‖w‖) hsplit]
      have := norm_add_le (TC (Pbox k 2))
        ((Finset.Icc 1 17).sum (fun a => χ ((a:ℕ):ZMod 17) *
          ((Finset.range 2).sum (fun n => P (17*n+a) 2) + P (Mfun a) 2 * TC (Rc a 0) +
            2 * (P (Mfun a) 1 * TC (Rc a 1)) + P (Mfun a) 0 * TC (Rc a 2))) - TC (Pbox k 2))
      linarith [hfin2]
    have hp := hP2 hkeq
    linarith
  have hF3up : k = 11 → ‖F3 c‖ ≤ 7 := by
    intro hkeq
    rw [hF3c]
    have h1 : ‖(Finset.Icc 1 17).sum (fun a => χ ((a:ℕ):ZMod 17) *
        ((Finset.range 2).sum (fun n => P (17*n+a) 3) + P (Mfun a) 3 * TC (Rc a 0) +
          3 * (P (Mfun a) 2 * TC (Rc a 1)) + 3 * (P (Mfun a) 1 * TC (Rc a 2)) +
          P (Mfun a) 0 * TC (Rc a 3)))‖ ≤ ‖TC (Pbox k 3)‖ + 5 := by
      have hsplit : (Finset.Icc 1 17).sum (fun a => χ ((a:ℕ):ZMod 17) *
          ((Finset.range 2).sum (fun n => P (17*n+a) 3) + P (Mfun a) 3 * TC (Rc a 0) +
            3 * (P (Mfun a) 2 * TC (Rc a 1)) + 3 * (P (Mfun a) 1 * TC (Rc a 2)) +
            P (Mfun a) 0 * TC (Rc a 3))) =
          TC (Pbox k 3) + ((Finset.Icc 1 17).sum (fun a => χ ((a:ℕ):ZMod 17) *
            ((Finset.range 2).sum (fun n => P (17*n+a) 3) + P (Mfun a) 3 * TC (Rc a 0) +
              3 * (P (Mfun a) 2 * TC (Rc a 1)) + 3 * (P (Mfun a) 1 * TC (Rc a 2)) +
              P (Mfun a) 0 * TC (Rc a 3))) - TC (Pbox k 3)) := by ring
      rw [congrArg (fun w : ℂ => ‖w‖) hsplit]
      have := norm_add_le (TC (Pbox k 3))
        ((Finset.Icc 1 17).sum (fun a => χ ((a:ℕ):ZMod 17) *
          ((Finset.range 2).sum (fun n => P (17*n+a) 3) + P (Mfun a) 3 * TC (Rc a 0) +
            3 * (P (Mfun a) 2 * TC (Rc a 1)) + 3 * (P (Mfun a) 1 * TC (Rc a 2)) +
            P (Mfun a) 0 * TC (Rc a 3))) - TC (Pbox k 3))
      linarith [hfin3]
    have hp := hP3 hkeq
    linarith
  -- derivatives of the finite parts
  have hFder0 : ∀ z, ‖z - c‖ ≤ 1 / 5 → HasDerivAt F0 (F1 z) z := by
    intro z hz
    have hzne1 := hz1_of z hz
    change HasDerivAt (fun w => (Finset.Icc 1 17).sum (fun a =>
        χ ((a:ℕ):ZMod 17) * Ta0 a w))
      ((Finset.Icc 1 17).sum (fun a => χ ((a:ℕ):ZMod 17) * Ta1 a z)) z
    refine HasDerivAt.fun_sum ?_
    intro a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have hd := hasDerivAt_T0_m3v8 17 2 a (by norm_num) ha1 z hzne1
    simpa only [Ta0, Ta1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hd.const_mul (χ ((a:ℕ):ZMod 17))
  have hFder1 : ∀ z, ‖z - c‖ ≤ 1 / 5 → HasDerivAt F1 (F2 z) z := by
    intro z hz
    have hzne1 := hz1_of z hz
    change HasDerivAt (fun w => (Finset.Icc 1 17).sum (fun a =>
        χ ((a:ℕ):ZMod 17) * Ta1 a w))
      ((Finset.Icc 1 17).sum (fun a => χ ((a:ℕ):ZMod 17) * Ta2 a z)) z
    refine HasDerivAt.fun_sum ?_
    intro a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have hd := hasDerivAt_T1_m3v8 17 2 a (by norm_num) ha1 z hzne1
    simpa only [Ta1, Ta2, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hd.const_mul (χ ((a:ℕ):ZMod 17))
  have hFder2 : ∀ z, ‖z - c‖ ≤ 1 / 5 → HasDerivAt F2 (F3 z) z := by
    intro z hz
    have hzne1 := hz1_of z hz
    change HasDerivAt (fun w => (Finset.Icc 1 17).sum (fun a =>
        χ ((a:ℕ):ZMod 17) * Ta2 a w))
      ((Finset.Icc 1 17).sum (fun a => χ ((a:ℕ):ZMod 17) * Ta3 a z)) z
    refine HasDerivAt.fun_sum ?_
    intro a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have hd := hasDerivAt_T2_m3v8 17 2 a (by norm_num) ha1 z hzne1
    simpa only [Ta2, Ta3, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hd.const_mul (χ ((a:ℕ):ZMod 17))
  -- remainder identities
  have hLeq : ∀ z, ‖z - c‖ ≤ 1 / 5 → DirichletCharacter.LFunction χ z = F0 z + Efun z := by
    intro z hz
    have hzne1 := hz1_of z hz
    have hzre := hzre_of z hz
    have h := L_sub_P0_m3v8 χ (by norm_num) (N := 2) (s := z) hzre hzne1
    have hFinEq : (Finset.Icc 1 17).sum (fun a => χ ((a:ℕ):ZMod 17) *
        ((Finset.range 2).sum (fun n => (((17*n+a:ℕ):ℂ))^(-z)) +
          (((17*2+a:ℕ):ℂ))^(-z) *
            (((((17*2+a:ℕ):ℂ)) / (17:ℂ)) * ((z - 1)⁻¹) + 1 / 2 +
              (17:ℂ) * z / (12 * ((((17*2+a:ℕ):ℂ))))))) = F0 z := by
      simp only [F0, Ta0]
    have hEeq : (17:ℂ)^(-z) * (Finset.Icc 1 17).sum (fun a =>
        χ ((a:ℕ):ZMod 17) * (-(z * (z + 1) / 2) *
          ∫ u in Ioi (2:ℝ),
            ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
              ((((u : ℝ) + (a : ℝ) / 17 : ℝ)) : ℂ) ^ (-z - 2))) = Efun z := by
      dsimp only [Efun, β, J]
    simp only [Nat.cast_ofNat] at h
    rw [hFinEq, hEeq] at h
    have h2 := congrArg (fun w : ℂ => w + F0 z) h
    simpa [sub_add_cancel, add_comm] using h2
  have hEdiff : DifferentiableOn ℂ Efun (Metric.ball c (1 / 5)) := by
    intro z hzball
    have hzlt : ‖z - c‖ < 1 / 5 := by
      have := Metric.mem_ball.mp hzball
      simpa [dist_eq_norm, norm_sub_rev] using this
    have hzre : -1 < z.re := by
      have h1 := Complex.abs_re_le_norm (z - c)
      have hre : (z - c).re = z.re - 1 / 2 := by simp [c]
      rw [hre] at h1
      have := (abs_le.mp h1).1
      linarith
    have hd := hasDerivAt_Efun_m3v8 17 2 (by norm_num) χ hzre
    dsimp only at hd
    have hdd : DifferentiableAt ℂ Efun z := by
      simpa [Efun, β, J] using hd.differentiableAt
    exact hdd.differentiableWithinAt
  -- E bounds
  have hEvalue : ‖Efun c‖ ≤ 1 / 8 := by
    have hEv := E_value_bound_m3v8 17 2 (by norm_num) (by norm_num) χ hc_pos hchiq
      (σmin := 1 / 2) (rhoS := 3 / 2) (qneg := (1 / 4 : ℝ)) (pb := ((1 / 2 : ℝ) : ℝ))
      (S := (((4141/1000 : ℝ)) : ℝ))
      (by norm_num) (by rw [hz_center_re]) (by norm_num) (by norm_num)
      (by rw [hz_center_re]; exact hqpow_c) (by norm_num) hpc (by norm_num) hS0
    dsimp only at hEv
    have h2 : ‖Efun c‖ ≤ (1 / 4 : ℝ) * (((1 / 2 : ℝ) : ℝ) * ((1 / (6 * (1 / 2 + 1))) * (((4141/1000 : ℝ)) : ℝ))) := by
      simpa [Efun, β, J] using hEv
    exact h2.trans (by norm_num)
  have hp_disk : ∀ s : ℂ, ‖s - c‖ ≤ 1 / 5 → ‖s * (s + 1) / 2‖ ≤ (3 / 4 : ℝ) := by
    intro s hs
    have hsplit : s * (s + 1) / 2 = c * (c + 1) / 2 + (s - c) * (c + 1 / 2) + (s - c) * (s - c) / 2 := by ring
    have h1 : ‖(s - c) * (c + 1 / 2)‖ = ‖s - c‖ * ‖c + 1 / 2‖ := norm_mul _ _
    have h2 : ‖(s - c) * (s - c) / 2‖ = ‖s - c‖ ^ 2 / 2 := by
      rw [norm_div, norm_mul]
      have h2n : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
      rw [h2n]
      ring
    calc ‖s * (s + 1) / 2‖
        = ‖c * (c + 1) / 2 + (s - c) * (c + 1 / 2) + (s - c) * (s - c) / 2‖ := by rw [hsplit]
      _ ≤ ‖c * (c + 1) / 2 + (s - c) * (c + 1 / 2)‖ + ‖(s - c) * (s - c) / 2‖ := norm_add_le _ _
      _ ≤ (‖c * (c + 1) / 2‖ + ‖(s - c) * (c + 1 / 2)‖) + ‖(s - c) * (s - c) / 2‖ := by
            gcongr; exact norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) + (1 / 5) * (11 / 10 : ℝ) + (1 / 5) ^ 2 / 2 := by
            rw [h1, h2]
            have hsc : ‖s - c‖ ≤ 1 / 5 := hs
            have hscn : 0 ≤ ‖s - c‖ := norm_nonneg _
            nlinarith [hpc, hdpc]
      _ ≤ (3 / 4 : ℝ) := by norm_num
  have hdp_disk : ∀ s : ℂ, ‖s - c‖ ≤ 1 / 5 → ‖s + 1 / 2‖ ≤ (13 / 10 : ℝ) := by
    intro s hs
    have hsplit : s + 1 / 2 = (c + 1 / 2) + (s - c) := by ring
    calc ‖s + 1 / 2‖ = ‖(c + 1 / 2) + (s - c)‖ := by rw [hsplit]
      _ ≤ ‖c + 1 / 2‖ + ‖s - c‖ := norm_add_le _ _
      _ ≤ (11 / 10 : ℝ) + 1 / 5 := by linarith [hdpc, hs]
      _ ≤ (13 / 10 : ℝ) := by norm_num
  have hEcenter : ‖deriv Efun c‖ ≤ 53 / 100 := by
    have hd0 := hasDerivAt_Efun_m3v8 17 2 (by norm_num) χ (by rw [hz_center_re]; norm_num : -1 < c.re)
    dsimp only at hd0
    have hEv := E_deriv_bound_m3v8 17 2 (by norm_num) (by norm_num) (by norm_num) χ hc_pos hchiq
      (σmin := 1 / 2) (rhoS := 3 / 2) (qneg := (1 / 4 : ℝ)) (pb := ((1 / 2 : ℝ) : ℝ)) (dpb := ((11 / 10 : ℝ) : ℝ))
      (logqb := (29 / 10 : ℝ)) (S := (((4141/1000 : ℝ)) : ℝ))
      (by norm_num) (by rw [hz_center_re]) (by norm_num) (by norm_num) (by rw [hz_center_re]; exact hqpow_c) (by norm_num) hpc (by norm_num) hdpc
      (by norm_num) (by simpa using hlogq_le) (by norm_num) hS0
    dsimp only at hEv
    have h2 : ‖(deriv Efun) c‖ ≤ (1 / 4 : ℝ) *
        ((((11 / 10 : ℝ) : ℝ) + ((1 / 2 : ℝ) : ℝ) * (2 + 1 / (1 / 2 + 1)) +
          (29 / 10 : ℝ) * ((1 / 2 : ℝ) : ℝ)) * ((1 / (6 * (1 / 2 + 1))) * (((4141/1000 : ℝ)) : ℝ))) := by
      have heq := hd0.deriv
      simp only [Nat.cast_ofNat] at heq
      simp only [Efun, β, J]
      rw [heq]
      simpa [β, J] using hEv
    exact h2.trans (by norm_num)
  have hEdisk : ∀ s : ℂ, ‖s - c‖ ≤ 1 / 5 → ‖deriv Efun s‖ ≤ 2 := by
    intro s hs
    have hre : (3 / 10 : ℝ) ≤ s.re := by
      have h1 := Complex.abs_re_le_norm (s - c)
      have hre : (s - c).re = s.re - 1 / 2 := by simp [c]
      rw [hre] at h1
      have := (abs_le.mp h1).1
      linarith
    have hs0 : 0 < s.re := by linarith
    have hqpow_s : (17 : ℝ) ^ (-s.re) ≤ 1 / 2 := hqpow_half s.re hre
    have hd0 := hasDerivAt_Efun_m3v8 17 2 (by norm_num) χ (by linarith : -1 < s.re)
    dsimp only at hd0
    have hEv := E_deriv_bound_m3v8 17 2 (by norm_num) (by norm_num) (by norm_num) χ hs0 hchiq
      (σmin := 3 / 10) (rhoS := 13 / 10) (qneg := 1 / 2) (pb := ((3 / 4 : ℝ) : ℝ)) (dpb := ((13 / 10 : ℝ) : ℝ))
      (logqb := (29 / 10 : ℝ)) (S := (((4951/1000 : ℝ)) : ℝ))
      (by norm_num) hre (by norm_num) (by norm_num) hqpow_s
      (by nlinarith [hp_disk s hs]) (by nlinarith [hp_disk s hs]) (by norm_num)
      (by nlinarith [hdp_disk s hs]) (by norm_num) (by simpa using hlogq_le) (by norm_num) hS13
    dsimp only at hEv
    have h2 : ‖deriv Efun s‖ ≤ (1 / 2 : ℝ) *
        ((((13 / 10 : ℝ) : ℝ) + ((3 / 4 : ℝ) : ℝ) * (2 + 1 / (3 / 10 + 1)) +
          (29 / 10 : ℝ) * ((3 / 4 : ℝ) : ℝ)) * ((1 / (6 * (3 / 10 + 1))) * (((4951/1000 : ℝ)) : ℝ))) := by
      have heq := hd0.deriv
      simp only [Nat.cast_ofNat] at heq
      simp only [Efun, β, J]
      rw [heq]
      simpa [β, J] using hEv
    exact h2.trans (by norm_num)
  -- R bounds on the small discs
  have hAb_all : ∀ a ∈ Finset.Icc 1 (17 - 1),
      ‖((17*2+a:ℕ):ℂ) / (17:ℂ)‖ ≤ (3 : ℝ) := by
    intro a ha
    obtain ⟨ha1, haq⟩ := Finset.mem_Icc.mp ha
    have hnat : 17*2+a ≤ 3*17 := by omega
    have hnorm : ‖(((17*2+a:ℕ)):ℂ) / (17:ℂ)‖ = (((17*2+a:ℕ)):ℝ) / (17:ℝ) := by
      rw [norm_div]
      have hqnorm : ‖(17:ℂ)‖ = (17:ℝ) := by norm_num
      have hEnorm : ‖(((17*2+a:ℕ)):ℂ)‖ = (((17*2+a:ℕ)):ℝ) := by
        rw [show ((17*2+a:ℕ):ℂ) = ((((17*2+a:ℕ):ℝ)) : ℂ) by push_cast; ring]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [hqnorm, hEnorm]
    rw [hnorm, div_le_iff₀ (by norm_num : (0:ℝ) < 17)]
    have hR : (((17*2+a:ℕ)):ℝ) ≤ (3:ℝ) * (17:ℝ) := by exact_mod_cast hnat
    linarith
  have hBb_all : ∀ a ∈ Finset.Icc 1 (17 - 1),
      ‖(17:ℂ) / (12 * (((17*2+a:ℕ)):ℂ))‖ ≤ 1 / 10 := by
    intro a ha
    obtain ⟨ha1, haq⟩ := Finset.mem_Icc.mp ha
    have hnat : 10*17 ≤ 12*(17*2+a) := by omega
    have hnorm : ‖(17:ℂ) / (12 * (((17*2+a:ℕ)):ℂ))‖ =
        (17:ℝ) / (12 * (((17*2+a:ℕ)):ℝ)) := by
      rw [norm_div, norm_mul]
      have hqnorm : ‖(17:ℂ)‖ = (17:ℝ) := by norm_num
      have h12norm : ‖(12:ℂ)‖ = (12:ℝ) := by norm_num
      have hEnorm : ‖(((17*2+a:ℕ)):ℂ)‖ = (((17*2+a:ℕ)):ℝ) := by
        rw [show ((17*2+a:ℕ):ℂ) = ((((17*2+a:ℕ):ℝ)) : ℂ) by push_cast; ring]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [hqnorm, h12norm, hEnorm]
    have hpos : (0 : ℝ) < 12 * (((17*2+a:ℕ)):ℝ) := by
      have hnatpos : (0 : ℝ) < (((17*2+a:ℕ)):ℝ) := by
        exact_mod_cast (show 0 < 17*2+a by omega)
      exact mul_pos (by norm_num) hnatpos
    rw [hnorm, div_le_iff₀ hpos]
    have hR : (10:ℝ)*(17:ℝ) ≤ 12*(((17*2+a:ℕ)):ℝ) := by exact_mod_cast hnat
    linarith
  have hInvBall : ∀ z : ℂ, ‖z - c‖ ≤ 1 / 10 → ‖(z - 1)⁻¹‖ ≤ 2 := by
    intro z hz
    have hzc : ‖c - 1‖ ≤ ‖z - 1‖ + ‖z - c‖ := by
      have hdecomp : c - 1 = (z - 1) - (z - c) := by ring
      calc ‖c - 1‖ = ‖(z - 1) - (z - c)‖ := by rw [hdecomp]
        _ ≤ ‖z - 1‖ + ‖z - c‖ := norm_sub_le _ _
    have hzg : (1 / 2 : ℝ) ≤ ‖z - 1‖ := by linarith [hcenter_ge, hz, hzc]
    have hpos : 0 < ‖z - 1‖ := by linarith
    rw [norm_inv]
    have hinv := (inv_le_inv₀ hpos (by norm_num : (0 : ℝ) < 1 / 2)).2 hzg
    norm_num at hinv ⊢
    exact hinv
  have hZBall : ∀ z : ℂ, ‖z - c‖ ≤ 1 / 10 → ‖z‖ ≤ (4 / 5 : ℝ) := by
    intro z hz
    have hsum : ‖z‖ ≤ ‖c‖ + ‖z - c‖ := by
      have hsplit : z = c + (z - c) := by ring
      calc ‖z‖ = ‖c + (z - c)‖ := congrArg (fun w : ℂ => ‖w‖) hsplit
        _ ≤ ‖c‖ + ‖z - c‖ := norm_add_le _ _
    have hnormc : ‖c‖ ≤ (7 / 10 : ℝ) := hcnorm
    have hzb : (7 / 10 : ℝ) + 1 / 10 ≤ (4 / 5 : ℝ) := by norm_num
    linarith
  have hC2 : ∀ z : ℂ, ‖z - c‖ ≤ 1 / 100 → ‖F2 z‖ ≤ 2500 := by
    intro z hz
    have hz10 : ‖z - c‖ ≤ 1 / 10 := by linarith
    have hzre : (2 / 5 : ℝ) ≤ z.re := hzre_2_5 z hz10
    change ‖(Finset.Icc 1 17).sum (fun a => χ ((a:ℕ):ZMod 17) * Ta2 a z)‖ ≤ 2500
    refine (norm_sum_le _ _).trans ?_
    have hdrop : (∑ a ∈ Finset.Icc 1 17, ‖χ ((a:ℕ):ZMod 17) * Ta2 a z‖)
        = ∑ a ∈ Finset.Icc 1 (17 - 1), ‖χ ((a:ℕ):ZMod 17) * Ta2 a z‖ := by
      apply sum_elim_last_real_m3v8 (by norm_num)
      rw [hchiq, zero_mul, norm_zero]
    rw [hdrop]
    calc (∑ a ∈ Finset.Icc 1 (17 - 1), ‖χ ((a:ℕ):ZMod 17) * Ta2 a z‖)
        ≤ ∑ _a ∈ Finset.Icc 1 (17 - 1), (2884/25 : ℝ) := by
          refine Finset.sum_le_sum ?_
          intro a ha
          have hmem := Finset.mem_Icc.mp ha
          have ha1 := hmem.1
          have haq := hmem.2
          have hA := hAb_all a ha
          have hB := hBb_all a ha
          have hRb := R_bounds_general_m3v8 (((17*2+a:ℕ):ℂ) / (17:ℂ))
            ((17:ℂ) / (12 * (((17*2+a:ℕ):ℂ)))) z (Ab := (3:ℝ)) (Bb := (1/10:ℝ)) (Zb := (4 / 5 : ℝ))
            (by norm_num) (by norm_num) hA hB (hZBall z hz10) (hInvBall z hz10)
          have h0 : ‖(((17*2+a:ℕ):ℂ) / (17:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
              (17:ℂ) * z / (12 * (((17*2+a:ℕ):ℂ)))‖ ≤ (329 / 50 : ℝ) := by
            have := hRb.1
            have heq : ((17:ℂ) / (12 * (((17*2+a:ℕ):ℂ)))) * z =
                (17:ℂ) * z / (12 * (((17*2+a:ℕ):ℂ))) := by
              rw [div_mul_eq_mul_div]
            rw [← heq]
            norm_num at this ⊢
            exact this
          have h1 : ‖-(((17*2+a:ℕ):ℂ) / (17:ℂ)) * ((z - 1)^2)⁻¹ +
              (17:ℂ) / (12 * (((17*2+a:ℕ):ℂ)))‖ ≤ (121 / 10 : ℝ) := by
            have := hRb.2.1; norm_num at this ⊢; exact this
          have h2 : ‖2 * (((17*2+a:ℕ):ℂ) / (17:ℂ)) * ((z - 1)^3)⁻¹‖ ≤ (48 / 1 : ℝ) := by
            have := hRb.2.2.1; norm_num at this ⊢; exact this
          have hM51 : 17*2+a ≤ 51 := by omega
          have hmp := nat_cpow_norm_le_third_m3v8 (m := 17*2+a) (by omega) hzre
          have hTa := Ta2_norm_le_m3v8 17 2 a (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            ha1 haq hzre hM51 h0 h1 h2 hmp (by norm_num) (by norm_num) (by norm_num)
          have hTa' : ‖Ta2 a z‖ ≤ (2884 / 25 : ℝ) := by
            have h := hTa
            simp only [Ta2]
            norm_num at h ⊢
            exact h
          rw [norm_mul]
          simpa using mul_le_mul (χ.norm_le_one _) hTa' (norm_nonneg _) (by norm_num)
      _ = ((17 - 1 : ℕ) : ℝ) * (2884/25 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
      _ ≤ 2500 := by norm_num
  have hC3 : ∀ z : ℂ, ‖z - c‖ ≤ 1 / 10 → ‖F3 z‖ ≤ 10000 := by
    intro z hz
    have hzre : (2 / 5 : ℝ) ≤ z.re := hzre_2_5 z hz
    change ‖(Finset.Icc 1 17).sum (fun a => χ ((a:ℕ):ZMod 17) * Ta3 a z)‖ ≤ 10000
    refine (norm_sum_le _ _).trans ?_
    have hdrop : (∑ a ∈ Finset.Icc 1 17, ‖χ ((a:ℕ):ZMod 17) * Ta3 a z‖)
        = ∑ a ∈ Finset.Icc 1 (17 - 1), ‖χ ((a:ℕ):ZMod 17) * Ta3 a z‖ := by
      apply sum_elim_last_real_m3v8 (by norm_num)
      rw [hchiq, zero_mul, norm_zero]
    rw [hdrop]
    calc (∑ a ∈ Finset.Icc 1 (17 - 1), ‖χ ((a:ℕ):ZMod 17) * Ta3 a z‖)
        ≤ ∑ _a ∈ Finset.Icc 1 (17 - 1), (14862/25 : ℝ) := by
          refine Finset.sum_le_sum ?_
          intro a ha
          have hmem := Finset.mem_Icc.mp ha
          have ha1 := hmem.1
          have haq := hmem.2
          have hM51 : 17*2+a ≤ 51 := by omega
          have hA := hAb_all a ha
          have hB := hBb_all a ha
          have hRb := R_bounds_general_m3v8 (((17*2+a:ℕ):ℂ) / (17:ℂ))
            ((17:ℂ) / (12 * (((17*2+a:ℕ):ℂ)))) z (Ab := (3:ℝ)) (Bb := (1/10:ℝ)) (Zb := (4 / 5 : ℝ))
            (by norm_num) (by norm_num) hA hB (hZBall z (by linarith)) (hInvBall z hz)
          have h0 : ‖(((17*2+a:ℕ):ℂ) / (17:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
              (17:ℂ) * z / (12 * (((17*2+a:ℕ):ℂ)))‖ ≤ (329 / 50 : ℝ) := by
            have := hRb.1
            have heq : ((17:ℂ) / (12 * (((17*2+a:ℕ):ℂ)))) * z =
                (17:ℂ) * z / (12 * (((17*2+a:ℕ):ℂ))) := by
              rw [div_mul_eq_mul_div]
            rw [← heq]
            norm_num at this ⊢
            exact this
          have h1 : ‖-(((17*2+a:ℕ):ℂ) / (17:ℂ)) * ((z - 1)^2)⁻¹ +
              (17:ℂ) / (12 * (((17*2+a:ℕ):ℂ)))‖ ≤ (121 / 10 : ℝ) := by
            have := hRb.2.1; norm_num at this ⊢; exact this
          have h2 : ‖2 * (((17*2+a:ℕ):ℂ) / (17:ℂ)) * ((z - 1)^3)⁻¹‖ ≤ (48 / 1 : ℝ) := by
            have := hRb.2.2.1; norm_num at this ⊢; exact this
          have h3 : ‖-6 * (((17*2+a:ℕ):ℂ) / (17:ℂ)) * ((z - 1)^4)⁻¹‖ ≤ (288 / 1 : ℝ) := by
            have := hRb.2.2.2; norm_num at this ⊢; exact this
          have hmp := nat_cpow_norm_le_quarter_m3v8 (m := 17*2+a) (by omega) hzre
          have hTa := Ta3_norm_le_m3v8 17 2 a (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            ha1 haq hzre hM51 h0 h1 h2 h3 hmp
          have hTa' : ‖Ta3 a z‖ ≤ (14862 / 25 : ℝ) := by
            have h := hTa
            simp only [Ta3]
            norm_num at h ⊢
            exact h
          rw [norm_mul]
          simpa using mul_le_mul (χ.norm_le_one _) hTa' (norm_nonneg _) (by norm_num)
      _ = ((17 - 1 : ℕ) : ℝ) * (14862/25 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
      _ ≤ 10000 := by norm_num
  have hχne1 : χ ≠ 1 := seventeen_primitive_ne_one_m3v8 χ hχ
  have hconcl := leaf_aux_m3v8 χ c 11 k F0 F1 F2 F3 Efun hχne1
    hLeq hEdiff hFder0 hFder1 hFder2 hF0low hF1up hF1low hF2up hF3up
    hEcenter hEdisk hEvalue hC2 hC3 (by norm_num : (2500:ℝ) ≤ 2500) (by norm_num : (10000:ℝ) ≤ 10000)
  by_cases hkeq : k = 11
  · exact (hconcl.2 hkeq) ρ hρ
  · exact absurd hL ((hconcl.1 hkeq) ρ hρ)


/-- LEAF: Helfgott arXiv 1305.2897v4 Section 4.6 page 56, Platt's verification [Pla11],
simplicity step for conductor `13`: for `χ` primitive modulo `13`, `L'(ρ, χ) ≠ 0` at every zero
`ρ` of `L(s, χ)` within `1/100` of `1/2 + 0.88396 i`. Numerically, burst 20261127 S2 with
mpmath, the only such zero is `1/2 + 0.8839603095… i`, for the character with
`χ(2) = exp(5πi/6)`, and `|L'(ρ, χ)| ≈ 0.877` there.
Class MEDIUM: a certified lower bound for `|L'|` on an enclosure of the zero. -/
theorem thirteen_low_zero_deriv_ne_zero (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ : ℂ) (hL : DirichletCharacter.LFunction χ ρ = 0)
    (hd : ‖ρ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) :
    deriv (DirichletCharacter.LFunction χ) ρ ≠ 0 := by
  subst hq
  have hρ' : ‖ρ - (((1 / 2 : ℝ) : ℂ) + ((88396 / 100000 : ℚ) : ℂ) * Complex.I)‖ < 1 / 100 := by
    have hc : (⟨1 / 2, 88396 / 100000⟩ : ℂ) =
        (((1 / 2 : ℝ) : ℂ) + ((88396 / 100000 : ℚ) : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp <;> norm_num
    rw [← hc]
    exact hd
  exact thirteen_leaf_core_m3v8 χ hχ ρ hρ' hL

/-- LEAF: Helfgott arXiv 1305.2897v4 Section 4.6 page 56, Platt's verification [Pla11],
simplicity step for conductor `17`: for `χ` primitive modulo `17`, `L'(ρ, χ) ≠ 0` at every zero
`ρ` of `L(s, χ)` within `1/100` of `1/2 + 0.39131 i`. Numerically, burst 20261127 S2 with
mpmath, the only such zero is `1/2 + 0.3913146130… i`, for the character with
`χ(3) = exp(-5πi/8)`, and `|L'(ρ, χ)| ≈ 0.837` there.
Class MEDIUM: a certified lower bound for `|L'|` on an enclosure of the zero. -/
theorem seventeen_low_zero_deriv_ne_zero (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (ρ : ℂ) (hL : DirichletCharacter.LFunction χ ρ = 0)
    (hd : ‖ρ - ⟨1 / 2, 39131 / 100000⟩‖ < 1 / 100) :
    deriv (DirichletCharacter.LFunction χ) ρ ≠ 0 := by
  subst hq
  have hρ' : ‖ρ - (((1 / 2 : ℝ) : ℂ) + ((39131 / 100000 : ℚ) : ℂ) * Complex.I)‖ < 1 / 100 := by
    have hc : (⟨1 / 2, 39131 / 100000⟩ : ℂ) =
        (((1 / 2 : ℝ) : ℂ) + ((39131 / 100000 : ℚ) : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp <;> norm_num
    rw [← hc]
    exact hd
  exact seventeen_leaf_core_m3v8 χ hχ ρ hρ' hL

/-- Twin of `SPLIT_veryLow_level_thirteen_sum_le_one.thirteen_low_zero_simple`, exactly its
statement, from the derivative leaf and `mult_le_one_of_deriv_ne_zero`. -/
theorem thirteen_low_zero_simple_of_leaves (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ : ℂ) (hL : DirichletCharacter.LFunction χ ρ = 0)
    (hd : ‖ρ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) : mult χ ρ ≤ 1 :=
  mult_le_one_of_deriv_ne_zero χ ρ (ne_one_of_near_half rfl hd) hL
    (thirteen_low_zero_deriv_ne_zero χ hχ hq ρ hL hd)

/-- Twin of `SPLIT_veryLow_level_seventeen_sum_le_one.seventeen_low_zero_simple`, exactly its
statement, from the derivative leaf and `mult_le_one_of_deriv_ne_zero`. -/
theorem seventeen_low_zero_simple_of_leaves (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (ρ : ℂ) (hL : DirichletCharacter.LFunction χ ρ = 0)
    (hd : ‖ρ - ⟨1 / 2, 39131 / 100000⟩‖ < 1 / 100) : mult χ ρ ≤ 1 :=
  mult_le_one_of_deriv_ne_zero χ ρ (ne_one_of_near_half rfl hd) hL
    (seventeen_low_zero_deriv_ne_zero χ hχ hq ρ hL hd)

end LeanLab.HelfgottMajor.SPLIT_low_zero_simple_thirteen_seventeen

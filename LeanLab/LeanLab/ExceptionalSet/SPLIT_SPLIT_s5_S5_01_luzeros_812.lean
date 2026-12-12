/-
Recut of Lu 2010 displays 39, 84 and 85.
Sources are Lu 2010 pages 2365 to 2369, 2380 and 2390 to 2392, and Li 1999 pages 478 to 479.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.LuDensity741
import LeanLab.ExceptionalSet.LuZeroCount741
import LeanLab.ExceptionalSet.Lu2010Main63
import LeanLab.ExceptionalSet.SPLIT_leaf_selected_real_zero
import LeanLab.PNTPort.DirichletZF.ZeroFreeSiegel
import LeanLab.ExceptionalSet.U1432MVNoExc

namespace LeanLab.ExceptionalSet.SplitS5LuZeros

open LeanLab.ExceptionalSet
open LeanLab.ExceptionalSet.Lu2010Assembly
open LeanLab.ExceptionalSet.Lu2010Formula63
open LeanLab.ExceptionalSet.Lu2010ZeroIntegral
open Filter MeasureTheory Topology
open LeanLab.PNTPort.DirichletZF (Z Bt one_le_Z one_le_log_Bt zero_free_siegel riemannZeta_real_neg)

attribute [local instance] Classical.propDecidable

/-- Lu 2010, p. 2368, the zeros summed in `W₀(q, T, x) = Σ*_{χ mod q} Σ_{|γ| ≤ T} x^(β-1)` and in
(41) and (63): exponents whose modulus is at most `P = N^c`, whose `ρ` is a nontrivial zero of
`L(s, χ)`, `0 < Re ρ < 1`, with `|Im ρ| ≤ H q`, and whose label is below the multiplicity of the
zero, so that each zero is counted with multiplicity.  The analytic order is `0` where `L` does
not vanish. -/
def luZeroSet (H : ℕ → ℝ) (N : ℕ) : Set Exponent :=
  {x | (x.modulus : ℝ) ≤ PP N ∧ 0 < x.rho.re ∧ x.rho.re < 1 ∧ |x.rho.im| ≤ H x.modulus ∧
    ((x.label : ℕ∞) < analyticOrderAt (DirichletCharacter.LFunction x.character) x.rho)}

/-- The zero set of `luZeroSet` as a `Finset`.  It is finite: finitely many primitive characters
of modulus at most `P`, finitely many zeros of each `L(s, χ)` in a bounded box, each of finite
multiplicity.  The definition returns the empty finset if finiteness is unavailable.
The display 39 count below supplies finiteness at the heights used in the paper. -/
noncomputable def luFamilyH (H : ℕ → ℕ → ℝ) (N : ℕ) : Finset Exponent :=
  if h : (luZeroSet (H N) N).Finite then h.toFinset else ∅

/-- Lu's zero family with the constant height cutoff `M` of (40), (41), (63). -/
noncomputable def luFamily (M : ℝ) : ℕ → Finset Exponent := luFamilyH (fun _ _ => M)

/-- The heights of display (39): `T = 4πN/(qQ)` with `Q = N^(3/4)`, Lu 2010 p. 2363. -/
noncomputable def height39 (N q : ℕ) : ℝ :=
  4 * Real.pi * N / (q * (N : ℝ) ^ (3 / 4 : ℝ))

/-- The case predicate of Lu 2010, pp. 2391-2392: an exceptional zero `β̃ = 1 - λ̃ / log P` with
`λ̃ ≤ (log log log N)^-1`, written as a real zero `0 < β < 1` of `L(s, χ)` for a primitive `χ` of
modulus at most `P`.  For large `N` any such zero is the exceptional zero of Page's theorem,
because `λ̃ → 0` places it inside the classical zero free region. -/
def SmallExc (N : ℕ) : Prop :=
  ∃ x : Exponent, (x.modulus : ℝ) ≤ PP N ∧ x.rho.im = 0 ∧ 0 < x.rho.re ∧ x.rho.re < 1 ∧
    DirichletCharacter.LFunction x.character x.rho = 0 ∧
    (1 - x.rho.re) * Real.log (PP N) ≤ (Real.log (Real.log (Real.log N)))⁻¹

/-- LEAF. Class MEDIUM. Lu 2010 page 2369 display 39.
Uniformly bound the cardinalities of finite subsets of the labelled zeros in this display. -/
theorem leaf_mass39_finite_count :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ, 1 ≤ N → ∀ s : Finset Exponent,
      (∀ x ∈ s, x ∈ luZeroSet (height39 N) N) →
        (s.card : ℝ) ≤ B * (N : ℝ) ^ (1 / 2 : ℝ) := by
  classical
  obtain ⟨C, hC, hcount⟩ := LuZeroCount741.zero_count_modulus
  refine ⟨C * (18 * (2 * (18 : ℝ) ^ (1 / 2 : ℝ))), by positivity, ?_⟩
  intro N hN s hs
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hP0 : 0 ≤ PP N := by unfold PP; positivity
  have hP : PP N ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
    unfold PP c
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hmaps (x : Exponent) (hx : x ∈ s) : x.modulus ∈ Finset.Icc 1 ⌊PP N⌋₊ :=
    Finset.mem_Icc.mpr ⟨x.modulus_pos, Nat.le_floor (hs x hx).1⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  push_cast
  have hterm (q : ℕ) (hq : q ∈ Finset.Icc 1 ⌊PP N⌋₊) :
      ((s.filter (fun x => x.modulus = q)).card : ℝ) ≤
        (C * (18 * (2 * (18 : ℝ) ^ (1 / 2 : ℝ)))) * (N : ℝ) ^ (3 / 8 : ℝ) := by
    obtain ⟨hq1, hqB⟩ := Finset.mem_Icc.mp hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    have hqP : (q : ℝ) ≤ PP N := le_trans (by exact_mod_cast hqB) (Nat.floor_le hP0)
    have hqR : (q : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
      hqP.trans (hP.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)))
    have hT0 : 0 ≤ height39 N q := by unfold height39; positivity
    have hqt : (q : ℝ) * height39 N q ≤ 16 * (N : ℝ) ^ (1 / 4 : ℝ) := by
      have ht : height39 N q = Decomp1545a.KK N / q := Decomp1545a.TT_eq hN0 hq1
      rw [ht, mul_div_cancel₀ _ hq0.ne', Decomp1545a.KK]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (by positivity)
    have harg0 : 0 < (q : ℝ) * (height39 N q + 2) := by positivity
    have harg : (q : ℝ) * (height39 N q + 2) ≤ 18 * (N : ℝ) ^ (1 / 4 : ℝ) := by
      nlinarith only [hqR, hqt]
    have hf := hcount q hq1 (height39 N q) hT0 (s.filter (fun x => x.modulus = q)) (by
      intro x hx
      obtain ⟨hx, hqeq⟩ := Finset.mem_filter.mp hx
      have h := hs x hx
      exact ⟨hqeq, h.2.1, h.2.2.1, by simpa only [hqeq] using h.2.2.2.1, h.2.2.2.2⟩)
    have hlog : Real.log ((q : ℝ) * (height39 N q + 2)) ≤
        (2 * (18 : ℝ) ^ (1 / 2 : ℝ)) * (N : ℝ) ^ (1 / 8 : ℝ) := by
      calc
        _ ≤ ((q : ℝ) * (height39 N q + 2)) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) :=
          Real.log_le_rpow_div harg0.le (by norm_num)
        _ ≤ (18 * (N : ℝ) ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) := by gcongr
        _ = _ := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hN0.le]
          norm_num
          ring
    have hlog0 : 0 ≤ Real.log ((q : ℝ) * (height39 N q + 2)) := by
      apply Real.log_nonneg
      calc
        1 ≤ (q : ℝ) := by exact_mod_cast hq1
        _ ≤ _ := le_mul_of_one_le_right hq0.le (by linarith)
    have hqT : (q : ℝ) * (height39 N q + 1) ≤ 18 * (N : ℝ) ^ (1 / 4 : ℝ) :=
      (mul_le_mul_of_nonneg_left (by linarith) hq0.le).trans harg
    refine hf.trans ?_
    calc
      _ = C * ((q : ℝ) * (height39 N q + 1)) * Real.log ((q : ℝ) * (height39 N q + 2)) := by ring
      _ ≤ C * (18 * (N : ℝ) ^ (1 / 4 : ℝ)) *
          ((2 * (18 : ℝ) ^ (1 / 2 : ℝ)) * (N : ℝ) ^ (1 / 8 : ℝ)) := by gcongr
      _ = _ := by
        rw [show (3 / 8 : ℝ) = 1 / 4 + 1 / 8 by norm_num, Real.rpow_add hN0]
        ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  have hB : (⌊PP N⌋₊ : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := (Nat.floor_le hP0).trans hP
  calc
    _ ≤ (N : ℝ) ^ (1 / 8 : ℝ) *
        ((C * (18 * (2 * (18 : ℝ) ^ (1 / 2 : ℝ)))) * (N : ℝ) ^ (3 / 8 : ℝ)) := by
      gcongr
    _ = _ := by
      rw [show (1 / 2 : ℝ) = 1 / 8 + 3 / 8 by norm_num, Real.rpow_add hN0]
      ring

/-- LEAF. Class EASY. Lu 2010 page 2368 defines the sum used in display 39 on page 2369.
The labelled zero set at the display 39 heights is finite. -/
theorem leaf_mass39_finite {N : ℕ} (hN : 1 ≤ N) :
    (luZeroSet (height39 N) N).Finite := by
  obtain ⟨B, _, hB⟩ := leaf_mass39_finite_count
  by_contra h
  obtain ⟨n, hn⟩ := exists_nat_gt (B * (N : ℝ) ^ (1 / 2 : ℝ))
  have hinf : (luZeroSet (height39 N) N).Infinite := h
  obtain ⟨s, hs, hcard⟩ := hinf.exists_subset_card_eq n
  exact (not_lt_of_ge (hB N hN s (fun x hx => hs hx))) (by simpa only [hcard] using hn)

/-- LEAF. Class MEDIUM. Lu 2010 page 2369 displays 38 and 39.
Conditional on the cited display 38 for the chosen subfamily. The lower half uses
the count of all zeros. The upper half uses the two conductor ranges in LuDensity741. -/
theorem leaf_mass39_of_density38 (family : ℕ → Finset Exponent)
    (hfamily : ∀ N : ℕ, 1 ≤ N → ∀ x ∈ family N, x ∈ luZeroSet (height39 N) N)
    (h38 : ∃ A : ℝ, 0 ≤ A ∧ ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      Decomp1545a.Density38 (family N) Exponent.modulus
        (fun x => x.rho.re) (fun x => x.rho.im) A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (luZeroSet (height39 N) N).Finite ∧
      ∑ x ∈ family N, weight N x.rho ≤ C := by
  classical
  obtain ⟨A, hA, N₁, hdensity⟩ := h38
  obtain ⟨B, hB, hcount⟩ := leaf_mass39_finite_count
  obtain ⟨N₂, hupper⟩ := LuDensity741.upper_mass_of_density38 hA
  refine ⟨502 * A + B, by positivity, max (max 1 N₁) ⌈N₂⌉₊, ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := by linarith
  have hN₂ : N₂ ≤ (N : ℝ) :=
    (Nat.le_ceil N₂).trans (by exact_mod_cast (show ⌈N₂⌉₊ ≤ N by omega))
  let s := family N
  have hfin := leaf_mass39_finite hN1
  have hmem := hfamily N hN1
  refine ⟨hfin, ?_⟩
  have hgeo (x : Exponent) (hx : x ∈ s) :
      1 ≤ x.modulus ∧ (x.modulus : ℝ) ≤ Decomp1545a.PP N ∧
        (x.modulus : ℝ) * |x.rho.im| ≤ Decomp1545a.KK N ∧ x.rho.re ≤ 1 := by
    have h := hmem x hx
    have hq : (0 : ℝ) < x.modulus := by exact_mod_cast x.modulus_pos
    have ht : height39 N x.modulus = Decomp1545a.KK N / x.modulus :=
      Decomp1545a.TT_eq hN0 x.modulus_pos
    refine ⟨x.modulus_pos, h.1, ?_, h.2.2.1.le⟩
    exact (mul_comm _ _).trans_le ((le_div_iff₀ hq).mp (h.2.2.2.1.trans_eq ht))
  have hu := hupper N hN₂ s Exponent.modulus (fun x => x.rho.re) (fun x => x.rho.im)
    hgeo (hdensity N (by omega))
  have hl := Decomp1545a.low_sum_le s (fun x => x.rho.re) hNr
  have hc := mul_le_mul_of_nonneg_left (hcount N hN1 s hmem)
    (by positivity : 0 ≤ (N : ℝ) ^ (-(1 / 2) : ℝ))
  have hcancel : (N : ℝ) ^ (-(1 / 2) : ℝ) * (B * (N : ℝ) ^ (1 / 2 : ℝ)) = B := by
    rw [mul_left_comm, ← Real.rpow_add hN0]
    norm_num
  rw [hcancel] at hc
  change ∑ x ∈ s, (N : ℝ) ^ (x.rho.re - 1) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not s (fun x => x.rho.re < 1 / 2)]
  simp only [not_lt]
  linarith [hl.trans hc]

/-- LEAF. Class MEDIUM. Lu 2010 pages 2365 to 2366 displays 23 and 31.
At a point in the open strip, induction of a character preserves zero multiplicity. -/
theorem leaf_major_order_changeLevel {r q : ℕ} [NeZero r] [NeZero q] (hrq : r ∣ q)
    (χ : DirichletCharacter ℂ r) {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    analyticOrderAt (DirichletCharacter.LFunction (DirichletCharacter.changeLevel hrq χ)) ρ =
      analyticOrderAt (DirichletCharacter.LFunction χ) ρ := by
  let euler (s : ℂ) := ∏ p ∈ q.primeFactors, (1 - χ p * (p : ℂ) ^ (-s))
  have hρ : ρ ≠ 1 := by
    rintro rfl
    simp at h1
  have heq : DirichletCharacter.LFunction (DirichletCharacter.changeLevel hrq χ)
      =ᶠ[𝓝 ρ] DirichletCharacter.LFunction χ * euler := by
    filter_upwards [isOpen_ne.mem_nhds hρ] with s hs
    exact DirichletCharacter.LFunction_changeLevel hrq χ (Or.inr hs)
  have hχ : AnalyticAt ℂ (DirichletCharacter.LFunction χ) ρ := by
    have h : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) ({1}ᶜ : Set ℂ) := by
      refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) isOpen_compl_singleton
      exact (DirichletCharacter.differentiableAt_LFunction χ s (Or.inl hs)).differentiableWithinAt
    exact h ρ hρ
  have hdiff : Differentiable ℂ euler := by
    refine .fun_finsetProd fun p hp => ?_
    have : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩
    fun_prop
  have hE : AnalyticAt ℂ euler ρ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr hdiff ρ (Set.mem_univ _)
  have hE0 : euler ρ ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have hnorm : ‖(p : ℂ) ^ (-ρ)‖ < 1 := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
        Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
    have hprod : ‖χ (p : ZMod r) * (p : ℂ) ^ (-ρ)‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans_lt hnorm
    intro h
    rw [sub_eq_zero] at h
    rw [← h, norm_one] at hprod
    exact (lt_irrefl 1) hprod
  rw [analyticOrderAt_congr heq, analyticOrderAt_mul hχ hE,
    hE.analyticOrderAt_eq_zero.mpr hE0, add_zero]

/-- LEAF. Class EASY. Lu 2010 page 2365 display 23.
The filter in the zero kernel keeps exactly the zeros of the permitted conductors
at the height at modulus q. -/
theorem leaf_majorJ_filter {N q : ℕ} (hN : 1 ≤ N) (hq : 0 < q) (x : Exponent) :
    x ∈ (luFamilyH height39 N).filter (fun x => x.modulus ∣ q ∧ |x.rho.im| ≤ height39 N q) ↔
      x.modulus ∣ q ∧ x ∈ luZeroSet (fun _ => height39 N q) N := by
  have hfinite := leaf_mass39_finite hN
  simp only [Finset.mem_filter, luFamilyH, dite_eq_left hfinite, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨⟨hP, h0, h1, _, horder⟩, hd, ht⟩
    exact ⟨hd, hP, h0, h1, ht, horder⟩
  · rintro ⟨hd, hP, h0, h1, ht, horder⟩
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hx0 : (0 : ℝ) < x.modulus := by exact_mod_cast x.modulus_pos
    have hqle : (x.modulus : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hq hd
    have hheight : height39 N q ≤ height39 N x.modulus := by
      unfold height39
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right hqle (by positivity))
    exact ⟨⟨hP, h0, h1, ht.trans hheight, horder⟩, hd, ht⟩

/-- The common singular-series factor in the major arc estimates.
Lu 2010 page 2366 display 29 and pages 2391 to 2392 displays 84 and 85. -/
noncomputable def majorScale (N k : ℕ) : ℝ :=
  BG2026.Sing k * (bb N - aa N) * dd N

/-- Lu 2010 page 2365 display 23, with the zeros indexed by their primitive inducing characters.
Only conductors dividing q occur, and the height cutoff is taken at q. -/
noncomputable def majorJ (N q h : ℕ) (x y z : ℝ) : ℂ :=
  (∑ r ∈ (luFamilyH height39 N).filter
      (fun r => r.modulus ∣ q ∧ |r.rho.im| ≤ height39 N q),
    lift r q (h : ZMod q) * tau r q *
      (∫ u in (-1 : ℝ)..0, ∫ t in y..x,
        ((t + u : ℝ) : ℂ) ^ (r.rho - 1) * Lu2010Orth.ee (t * z))) / (q.totient : ℂ)

/-- Lu 2010 page 2365 display 24. The two finite sums carry no prime weights. -/
noncomputable def majorD3 (N k : ℕ) : ℂ :=
  ∑ q ∈ Finset.Icc 1 ⌊PP N⌋₊, ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
    ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
      ∫ t in aa N..bb N,
        (ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 *
          (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
          (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
            Lu2010Orth.ee (m * z)) *
          Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))

/-- Lu 2010 page 2365 display 25. Both interval sums are replaced by the zero contribution. -/
noncomputable def majorD4 (N k : ℕ) : ℂ :=
  ∑ q ∈ Finset.Icc 1 ⌊PP N⌋₊, ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
    ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
      ∫ t in aa N..bb N,
        majorJ N q h (t * dd N + dd N) (t * dd N) z *
          majorJ N q h (N - t * dd N) (N - t * dd N - dd N) z *
          Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))

/-- Lu 2010 page 2365 display 26, the remainder after the main and double zero terms. -/
noncomputable def majorD5 (N k : ℕ) : ℂ :=
  Lu2010Arcs.D1c N k - majorD3 N k - majorD4 N k

/-- LEAF. Class EASY. Lu 2010 page 2365 display 27.
The major arc integral is the sum of its three components. -/
theorem leaf_major_decomposition (N k : ℕ) :
    Lu2010Arcs.D1c N k = majorD3 N k + majorD4 N k + majorD5 N k := by
  unfold majorD5
  ring

/-- LEAF. Class EASY. Lu 2010 page 2391, the three bounds immediately before display 84.
An upper bound for the exceptional part in any of the three cases leaves the displayed margin. -/
theorem leaf_major84_case_margin {A E R D τ : ℝ} (hA : 0 ≤ A) (hτ : τ ≤ 0.002)
    (hD4 : D < A * (0.998 + E) + R ∨ D < A * (0.99 + E) + R ∨
      ∃ l : ℝ, τ < l ∧ l ≤ 0.001 ∧ D < A * (1 - l + E) + R) :
    D < A * (1 - τ + E) + R := by
  rcases hD4 with h | h | ⟨l, hl, _, h⟩
  · apply h.trans_le
    gcongr
    linarith
  · apply h.trans_le
    gcongr
    linarith
  · exact h.trans_le (by gcongr)

/-- LEAF. Class EASY. Lu 2010 page 2366 display 29 and page 2391 display 84.
The power error in the singular main term fits the logarithmic error in display 84. -/
theorem leaf_major84_d3_normalized :
    ∀ᶠ N : ℕ in atTop, ∀ (k : ℕ) (C : ℝ), 0 ≤ C →
      C * (N : ℝ) ^ (1 - 0.00005 : ℝ) ≤ majorScale N k * (3 * C) *
        (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ) := by
  have hlogBound := (isLittleO_log_rpow_atTop (r := 0.0001) (by norm_num)).bound
    (c := 1) one_pos
  have hNBound :
      ∀ᶠ x : ℝ in atTop, x ^ (1 - 0.00005 : ℝ) ≤
        x * (Real.log (Real.log x)) ^ (-(1 / 2) : ℝ) := by
    filter_upwards [hlogBound, eventually_ge_atTop 3] with x hlog hx
    have hx0 : 0 < x := by linarith
    have hlog1 : 1 < Real.log x :=
      (Real.lt_log_iff_exp_lt hx0).mpr (Real.exp_one_lt_three.trans_le hx)
    have hlog0 : 0 < Real.log (Real.log x) := Real.log_pos hlog1
    have hxpow : 0 < x ^ (0.0001 : ℝ) := Real.rpow_pos_of_pos hx0 _
    rw [Real.norm_of_nonneg (by linarith : 0 ≤ Real.log x),
      Real.norm_of_nonneg hxpow.le, one_mul] at hlog
    have hloglog := (Real.log_le_self (by linarith : 0 ≤ Real.log x)).trans hlog
    have hpow := Real.rpow_le_rpow_of_nonpos hlog0 hloglog (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    rw [← Real.rpow_mul hx0.le] at hpow
    calc
      _ = x * x ^ ((0.0001 : ℝ) * -(1 / 2)) := by
        conv_rhs => lhs; rw [← Real.rpow_one x]
        rw [← Real.rpow_add hx0]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow hx0.le
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hNBound, eventually_ge_atTop 3]
    with N hN hN3
  intro k C hC
  have hN3' : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hlog1 : 1 ≤ Real.log (N : ℝ) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hN3')
  have hR : 0 ≤ (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ) :=
    Real.rpow_nonneg (Real.log_nonneg hlog1) _
  have hscale : (N : ℝ) ≤ 3 * majorScale N k := by
    unfold majorScale
    rw [mul_assoc (BG2026.Sing k), bad_mul N (by omega)]
    nlinarith [Lu2010Singular.singular_product_ge_one k, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  calc
    _ ≤ C * ((N : ℝ) * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)) :=
      mul_le_mul_of_nonneg_left hN hC
    _ = C * (N : ℝ) * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ) := by ring
    _ ≤ (C * (3 * majorScale N k)) * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale hC) hR
    _ = _ := by ring

/-- LEAF. Class EASY. Lu 2010 page 2365 display 28 and page 2391 display 83.
The totient ratio is bounded by the even singular series divided by the twin-prime constant. -/
theorem leaf_major84_totient_le {k : ℕ} (he : Even k) :
    (k : ℝ) / (k.totient : ℝ) ≤ BG2026.Sing k / BG2026.C0 := by
  by_cases hk : k = 0
  · subst k
    simpa using div_nonneg (BG2026.Sing_pos 0).le BG2026.C0_pos.le
  classical
  have hfilter : k.primeFactors.erase 2 = k.primeFactors.filter (fun p => 2 < p) := by
    ext p
    simp only [Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨hne, hp⟩
      exact ⟨hp, lt_of_le_of_ne (Nat.prime_of_mem_primeFactors hp).two_le (Ne.symm hne)⟩
    · rintro ⟨hp, hlt⟩
      exact ⟨ne_of_gt hlt, hp⟩
  have hprod : MV75U1432.singProd k =
      ∏ p ∈ k.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2)) := by
    unfold MV75U1432.singProd
    rw [hfilter]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
    field_simp [show (p : ℝ) - 2 ≠ 0 by linarith]
    ring
  have hh : BG2026.Sing k / BG2026.C0 = 2 * MV75U1432.singProd k := by
    rw [BG2026.Sing, hprod]
    field_simp [BG2026.C0_pos.ne']
  rw [hh]
  exact MV75U1432.div_totient_le_singProd hk he

/-- LEAF. Class EASY. Lu 2010 page 2391 display 83 and the derivation of display 84.
Display 83 implies the normalized error bound used in the ordinary case. -/
theorem leaf_major84_d5_normalized {N k : ℕ} (hN : 3 ≤ N) (he : Even k) {C : ℝ} (hC : 0 ≤ C)
    {d5 : ℂ}
    (h83 : ‖d5‖ ≤ C * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ)) :
    ‖d5‖ ≤ majorScale N k * (3 * C / BG2026.C0) *
      (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ) := by
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 1 < Real.log (N : ℝ) :=
    (Real.lt_log_iff_exp_lt (by linarith)).mpr (Real.exp_one_lt_three.trans_le hNr)
  have hloglog : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hlog
  have hdec := Real.rpow_le_rpow_of_nonpos hloglog
    (Real.log_le_self (by linarith : 0 ≤ Real.log (N : ℝ))) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  refine h83.trans ?_
  calc
    _ ≤ C * (BG2026.Sing k / BG2026.C0) * N *
        (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ) := by
      have hratio := leaf_major84_totient_le he
      have : 0 ≤ BG2026.Sing k / BG2026.C0 :=
        div_nonneg (BG2026.Sing_pos k).le BG2026.C0_pos.le
      gcongr
    _ = _ := by
      unfold majorScale
      rw [mul_assoc (BG2026.Sing k), bad_mul N (by omega)]
      ring

/-- LEAF. Class EASY. Lu 2010 pages 2365 to 2366 displays 27 and 29 and page 2391
display 83 and the three bounds before display 84. Conditional on those component bounds.
Here C controls the normalized errors from the three components. -/
theorem leaf_major84_of_components (D1 D3 D4 D5 : ℕ → ℕ → ℂ) (D6 : ℝ → ℕ → ℕ → ℂ)
    (h27 : ∀ N k, D1 N k = D3 N k + D4 N k + D5 N k)
    (hcomponents : ∃ M0 : ℝ, ∀ M : ℝ, M0 ≤ M → ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ,
      ∀ N : ℕ, N0 ≤ N → ¬ SmallExc N → ∀ k ∈ Win N, Even k →
        let S := majorScale N k
        let E := C * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)
        let R := ‖D6 M N k‖
        S - C * (N : ℝ) ^ (1 - 0.00005 : ℝ) ≤ (D3 N k).re ∧
          ‖D5 N k‖ ≤ C * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ) ∧
          (‖D4 N k‖ < S * (0.998 + E) + R ∨ ‖D4 N k‖ < S * (0.99 + E) + R ∨
            ∃ l : ℝ, (Real.log (Real.log (Real.log N)))⁻¹ < l ∧ l ≤ 0.001 ∧
              ‖D4 N k‖ < S * (1 - l + E) + R)) :
    ∃ M0 : ℝ, ∀ M : ℝ, M0 ≤ M → ∃ Cerr0 : ℝ, ∀ Cerr : ℝ, Cerr0 ≤ Cerr → ∃ N0 : ℕ,
      ∀ N : ℕ, N0 ≤ N → ¬ SmallExc N → ∀ k ∈ Win N, Even k →
        majorScale N k *
          ((Real.log (Real.log (Real.log N)))⁻¹ - Cerr * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ))
          - ‖D6 M N k‖ < (D1 N k).re := by
  obtain ⟨M0, hM0⟩ := hcomponents
  refine ⟨M0, fun M hM => ?_⟩
  obtain ⟨C, hC, N0, hcomponents⟩ := hM0 M hM
  have hL : Tendsto (fun N : ℕ => Real.log (Real.log (Real.log N))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hL.eventually_ge_atTop 500)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp leaf_major84_d3_normalized
  refine ⟨4 * C + 3 * C / BG2026.C0,
    fun Cerr hCerr => ⟨max (max N0 N₁) (max N₂ 3), ?_⟩⟩
  intro N hN hexc k hk hke
  obtain ⟨h29, h83, h64⟩ := hcomponents N (by omega) hexc k hk hke
  have hS : 0 ≤ majorScale N k := by
    unfold majorScale
    rw [mul_assoc, bad_mul N (by omega)]
    exact mul_nonneg (BG2026.Sing_pos k).le (by positivity)
  have hτ : (Real.log (Real.log (Real.log N)))⁻¹ ≤ 0.002 := by
    have hx := inv_anti₀ (by norm_num : (0 : ℝ) < 500) (hN₁ N (by omega))
    exact hx.trans_eq (by norm_num)
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast (show 3 ≤ N by omega)
  have hlogN : 1 ≤ Real.log (N : ℝ) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hN3)
  have h29norm := hN₂ N (by omega) k C hC
  have h83norm := leaf_major84_d5_normalized (by omega) hke hC h83
  have h4 := leaf_major84_case_margin hS hτ h64
  have h4re := (neg_le_abs (D4 N k).re).trans (Complex.abs_re_le_norm (D4 N k))
  have h5re := (neg_le_abs (D5 N k).re).trans (Complex.abs_re_le_norm (D5 N k))
  have herr := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hCerr
      (Real.rpow_nonneg (Real.log_nonneg hlogN) (-(1 / 2) : ℝ))) hS
  simp only [h27 N k, Complex.add_re]
  nlinarith only [h29, h29norm, h83norm, h4, h4re, h5re, herr]

/-- LEAF. Class MEDIUM. Lu 2010 page 2380 display 64 and page 2392 display 85.
The leading exceptional zero power leaves a deficit with coefficient two over c. -/
theorem leaf_major85_power_deficit {N β : ℝ} (hN : 3 ≤ N) (hβ : β ≤ 1)
    (hL : 1 ≤ Real.log (Real.log (Real.log N)))
    (hsmall : (1 - β) * Real.log (N ^ c) ≤ (Real.log (Real.log (Real.log N)))⁻¹) :
    (1 - β) * Real.log (N ^ c) *
        (2 * c⁻¹ - (2 * c⁻¹ * Real.log 3 + (2 * c⁻¹) ^ 2) *
          (Real.log (Real.log (Real.log N))) ^ (-0.1 : ℝ))
      ≤ 1 - (N / 3) ^ (2 * β - 2) := by
  let u := Real.log N
  let L := Real.log (Real.log (Real.log N))
  let lambda := (1 - β) * Real.log (N ^ c)
  let a := 2 * c⁻¹
  let t := 2 * (1 - β) * Real.log (N / 3)
  have hc : 0 < c := by norm_num [c]
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hN0 : 0 < N := by linarith
  have hNu : 1 ≤ u := (Real.le_log_iff_exp_le hN0).mpr (Real.exp_one_lt_three.le.trans hN)
  have hu : 0 < u := by linarith
  have h3 : 0 ≤ Real.log 3 := by positivity
  have hLambda : 0 ≤ lambda := by
    unfold lambda
    rw [Real.log_rpow hN0]
    exact mul_nonneg (sub_nonneg.mpr hβ) (mul_nonneg hc.le hu.le)
  have ht : 0 ≤ t :=
    mul_nonneg (by linarith only [hβ]) (Real.log_nonneg (by linarith only [hN]))
  have hsplit : t = lambda * a - lambda * a * (Real.log 3 * u⁻¹) := by
    dsimp only [t, lambda, a, u]
    rw [Real.log_rpow hN0, Real.log_div hN0.ne' (by norm_num)]
    field_simp [hc.ne', show Real.log N ≠ 0 from hu.ne']
  have ht_le : t ≤ lambda * a :=
    hsplit.le.trans (sub_le_self _ (by positivity))
  have htsq : t ^ 2 ≤ (lambda * a) ^ 2 := by gcongr
  have hLv : L ≤ u := by
    exact (Real.log_le_self (Real.log_nonneg hNu)).trans (Real.log_le_self hu.le)
  have hinv : u⁻¹ ≤ L ^ (-0.1 : ℝ) := by
    refine (inv_anti₀ (show 0 < L by linarith) hLv).trans ?_
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hLambdaError : lambda ≤ L ^ (-0.1 : ℝ) :=
    hsmall.trans (by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
  have herr₁ : lambda * a * (Real.log 3 * u⁻¹) ≤
      lambda * (a * Real.log 3 * L ^ (-0.1 : ℝ)) := by
    calc
      _ = lambda * (a * Real.log 3 * u⁻¹) := by ring
      _ ≤ _ := by gcongr
  have herr₂ : (lambda * a) ^ 2 ≤ lambda * (a ^ 2 * L ^ (-0.1 : ℝ)) := by
    calc
      _ = lambda * (a ^ 2 * lambda) := by ring
      _ ≤ _ := by gcongr
  have hexp : (N / 3) ^ (2 * β - 2) = Real.exp (-t) := by
    rw [Real.rpow_def_of_pos (by positivity)]
    congr 1
    dsimp [t]
    ring
  have hrecip : (Real.exp t)⁻¹ ≤ (1 + t)⁻¹ :=
    inv_anti₀ (by linarith) (by linarith only [Real.add_one_le_exp t])
  have hquad : t - t ^ 2 ≤ 1 - Real.exp (-t) := by
    have hfrac : t - t ^ 2 ≤ t / (1 + t) := by
      apply (le_div_iff₀ (by linarith : 0 < 1 + t)).mpr
      nlinarith only [pow_nonneg ht 3]
    have hid : t / (1 + t) = 1 - (1 + t)⁻¹ := by
      field_simp [show (1 + t) ≠ 0 by linarith]
      ring
    rw [Real.exp_neg]
    exact hfrac.trans (hid.le.trans (sub_le_sub_left hrecip _))
  rw [hexp]
  change lambda * (a - (a * Real.log 3 + a ^ 2) * L ^ (-0.1 : ℝ)) ≤ _
  nlinarith only [hsplit, htsq, herr₁, herr₂, hquad]

/-- LEAF. Class MEDIUM. Lu 2010 page 2392 applies Siegel's theorem from reference 12 page 255.
The conductor bound yields the same lower bound for the gap with P in place of the conductor. -/
theorem leaf_major85_siegel_gap {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : ℝ) (x : Exponent), (x.modulus : ℝ) ≤ P →
      x.rho.im = 0 → 0 < x.rho.re → x.rho.re < 1 →
      DirichletCharacter.LFunction x.character x.rho = 0 →
      C * P ^ (-ε) ≤ 1 - x.rho.re := by
  obtain ⟨A, hA, hsiegel⟩ := zero_free_siegel ε hε
  let K : ℝ := (6 * Z) ^ ε
  have h6Z : 0 < 6 * Z := by linarith [one_le_Z]
  have hK : 0 < K := Real.rpow_pos_of_pos h6Z ε
  have hC : 0 < min (A * ε / K) A := lt_min (by positivity) hA
  refine ⟨min (A * ε / K) A, hC, ?_⟩
  intro P x hqP him hb0 hb1 hz
  have hreal : (x.rho.re : ℂ) = x.rho := by
    apply Complex.ext <;> simp [him]
  have hnonprincipal : x.character ≠ 1 := by
    obtain ⟨label, q, hq, χ, hprim, ρ, hlo, hhi⟩ := x
    have : NeZero q := ⟨hq.ne'⟩
    intro heq
    have hlevel := (DirichletCharacter.isPrimitive_def χ).mp hprim
    change χ = 1 at heq
    rw [heq, DirichletCharacter.conductor_one] at hlevel
    subst q
    change χ.LFunction ρ = 0 at hz
    change (ρ.re : ℂ) = ρ at hreal
    rw [← hreal, DirichletCharacter.LFunction_modOne_eq] at hz
    exact (ne_of_lt (riemannZeta_real_neg hb0 hb1).2) (by simpa using congrArg Complex.re hz)
  have hq0 : (0 : ℝ) < x.modulus := by exact_mod_cast x.modulus_pos
  have hB : Bt x.modulus 0 = 6 * Z * x.modulus := by simp [Bt]; ring
  have hB0 : 0 < Bt x.modulus 0 := by rw [hB]; positivity
  have hlog : 0 < Real.log (Bt x.modulus 0) := by
    linarith [one_le_log_Bt (N := x.modulus) 0]
  have hlog_le : Real.log (Bt x.modulus 0) ≤ K * (x.modulus : ℝ) ^ ε / ε := by
    calc
      _ ≤ (Bt x.modulus 0) ^ ε / ε := Real.log_le_rpow_div hB0.le hε
      _ = _ := by rw [hB, Real.mul_rpow h6Z.le hq0.le]
  have hcancel : (x.modulus : ℝ) ^ (-ε) * (x.modulus : ℝ) ^ ε = 1 := by
    rw [← Real.rpow_add hq0, neg_add_cancel, Real.rpow_zero]
  have hbranch : A * ε / K * (x.modulus : ℝ) ^ (-ε) ≤ A / Real.log (Bt x.modulus 0) := by
    apply (le_div_iff₀ hlog).mpr
    calc
      _ ≤ A * ε / K * (x.modulus : ℝ) ^ (-ε) * (K * (x.modulus : ℝ) ^ ε / ε) := by gcongr
      _ = A := by
        rw [show A * ε / K * (x.modulus : ℝ) ^ (-ε) * (K * (x.modulus : ℝ) ^ ε / ε) =
          (A * (ε / ε) * (K / K)) * ((x.modulus : ℝ) ^ (-ε) * (x.modulus : ℝ) ^ ε) by ring,
          hcancel, div_self hK.ne', div_self hε.ne']
        ring
  have hgap := hsiegel x.modulus x.character hnonprincipal x.rho hz
  rw [him] at hgap
  have hmin : min (A / Real.log (Bt x.modulus 0)) (A * (x.modulus : ℝ) ^ (-ε)) ≤ 1 - x.rho.re :=
    le_sub_comm.mp hgap
  refine le_trans ?_ hmin
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hq0 hqP (by linarith)) hC.le).trans ?_
  exact le_min
    ((mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hbranch)
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))

/-- LEAF. Class MEDIUM. Li 1999 page 478 Lemma 4.2 and page 479 display 4.10,
used by Lu 2010 on page 2392. Conditional on the numerical conclusion of Lemma 4.2.
The logarithmic repulsion inequality follows in the small parameter range. -/
theorem leaf_major85_li_repulsion_log {D δ δe ε : ℝ}
    (hD : 1 < D) (hδ : 0 < δ) (hδε : δ < ε) (hε : ε ≤ 0.00001)
    (hLi : (2 / 3 - ε) * (1 - 6 * δ) * D ^ (-(3 / 2 + ε) * δ / (1 - 6 * δ)) /
      Real.log D ≤ δe) :
    - Real.log (1.501 * δe * Real.log D) / (1.501 * Real.log D) ≤ δ := by
  have hD0 : 0 < D := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hden : 0 < 1 - 6 * δ := by linarith
  have hratio : (3 / 2 + ε) / (1 - 6 * δ) ≤ 1.501 := by
    apply (div_le_iff₀ hden).mpr
    linarith
  have hcoef : (1 / 1.501 : ℝ) ≤ (2 / 3 - ε) * (1 - 6 * δ) := by
    calc
      _ ≤ (2 / 3 - 0.00001 : ℝ) * (1 - 6 * 0.00001) := by norm_num
      _ ≤ _ := by gcongr <;> linarith
  have hpow :
      D ^ (-1.501 * δ : ℝ) ≤ D ^ (-(3 / 2 + ε) * δ / (1 - 6 * δ)) := by
    apply Real.rpow_le_rpow_of_exponent_le hD.le
    calc
      -1.501 * δ ≤ -((3 / 2 + ε) / (1 - 6 * δ) * δ) := by
        linarith only [mul_le_mul_of_nonneg_right hratio hδ.le]
      _ = _ := by simp [div_eq_mul_inv]; ring
  have hmult := (div_le_iff₀ hlogD).mp hLi
  have hDpow : 0 ≤ D ^ (-(3 / 2 + ε) * δ / (1 - 6 * δ)) := Real.rpow_nonneg hD0.le _
  have hexp : Real.exp (-1.501 * δ * Real.log D) ≤ 1.501 * δe * Real.log D := by
    calc
      _ = D ^ (-1.501 * δ : ℝ) := by rw [Real.rpow_def_of_pos hD0]; ring_nf
      _ ≤ _ := hpow
      _ ≤ (1.501 * ((2 / 3 - ε) * (1 - 6 * δ))) *
          D ^ (-(3 / 2 + ε) * δ / (1 - 6 * δ)) :=
        le_mul_of_one_le_left hDpow (by linarith)
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_left hmult (by norm_num : (0 : ℝ) ≤ 1.501)]
  have hp : 0 < 1.501 * δe * Real.log D := (Real.exp_pos _).trans_le hexp
  have hlog := (Real.le_log_iff_exp_le hp).mpr hexp
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [hlog]

/-- LEAF. Class MEDIUM. Lu 2010 page 2392 display 85.
Conditional on the component estimates from displays 27, 29 and 64, Lemma 35 and
Li 1999 page 479 display 4.10. The nonexceptional error is relative to the normalized
zero gap. The Siegel bound and the expansion of the exceptional power are supplied here. -/
theorem leaf_major85_of_components (D1 D3 D4 D5 : ℕ → ℕ → ℂ) (D6 : ℝ → ℕ → ℕ → ℂ)
    (h27 : ∀ N k, D1 N k = D3 N k + D4 N k + D5 N k)
    (hcomponents : ∃ M0 : ℝ, ∀ M : ℝ, M0 ≤ M → ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ,
      ∀ N : ℕ, N0 ≤ N → SmallExc N →
        ∃ x : Exponent, (x.modulus : ℝ) ≤ PP N ∧ x.rho.im = 0 ∧
          0 < x.rho.re ∧ x.rho.re < 1 ∧ DirichletCharacter.LFunction x.character x.rho = 0 ∧
          (1 - x.rho.re) * Real.log (PP N) ≤ (Real.log (Real.log (Real.log N)))⁻¹ ∧
          ∀ k ∈ Win N, Even k →
            let S := majorScale N k
            let E := (1 - x.rho.re) * Real.log (PP N) * C *
              (Real.log (Real.log (Real.log N))) ^ (-0.1 : ℝ)
            let R := ‖D6 M N k‖
            S - S * E ≤ (D3 N k + D5 N k).re ∧
              ‖D4 N k‖ ≤ S * ((N : ℝ) / 3) ^ (2 * x.rho.re - 2) + R + S * E) :
    ∃ M0 : ℝ, ∀ M : ℝ, M0 ≤ M → ∃ c1 : ℝ, 0 < c1 ∧ ∃ Cerr0 : ℝ, ∀ Cerr : ℝ, Cerr0 ≤ Cerr →
      ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → SmallExc N → ∀ k ∈ Win N, Even k →
        majorScale N k * c1 * PP N ^ (-0.00001 : ℝ) * Real.log (PP N) *
          (2 * c⁻¹ - Cerr * (Real.log (Real.log (Real.log N))) ^ (-0.1 : ℝ))
          - ‖D6 M N k‖ ≤ (D1 N k).re := by
  obtain ⟨c1, hc1, hsiegel⟩ := leaf_major85_siegel_gap (by norm_num : (0 : ℝ) < 0.00001)
  obtain ⟨M0, hM0⟩ := hcomponents
  refine ⟨M0, fun M hM => ⟨c1, hc1, ?_⟩⟩
  obtain ⟨C, _, N0, hcomponents⟩ := hM0 M hM
  let Cerr0 := 2 * C + (2 * c⁻¹ * Real.log 3 + (2 * c⁻¹) ^ 2)
  have hL : Tendsto (fun N : ℕ => Real.log (Real.log (Real.log N))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hL.eventually_ge_atTop 1)
  obtain ⟨X, hX⟩ := eventually_atTop.mp (bracket85_eventually Cerr0 c1 hc1)
  refine ⟨Cerr0, fun Cerr hCerr => ⟨max (max N0 N₁) (max 3 ⌈X⌉₊), ?_⟩⟩
  intro N hN hsmall k hk hke
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast (show 3 ≤ N by omega)
  have hXN : X ≤ (N : ℝ) :=
    (Nat.le_ceil X).trans (by exact_mod_cast (show ⌈X⌉₊ ≤ N by omega))
  obtain ⟨x, hqP, him, hb0, hb1, hz, hLambda, hterms⟩ := hcomponents N (by omega) hsmall
  obtain ⟨h35, h64⟩ := hterms k hk hke
  have hS : 0 ≤ majorScale N k := by
    unfold majorScale
    rw [mul_assoc, bad_mul N (by omega)]
    exact mul_nonneg (BG2026.Sing_pos k).le (by positivity)
  have hlog : 0 < Real.log (PP N) := by
    unfold PP
    rw [Real.log_rpow (by linarith)]
    exact mul_pos (by norm_num [c]) (Real.log_pos (by linarith))
  let L := Real.log (Real.log (Real.log N))
  let gap := (1 - x.rho.re) * Real.log (PP N)
  let gapLower := c1 * PP N ^ (-0.00001 : ℝ) * Real.log (PP N)
  have hgap : gapLower ≤ gap :=
    mul_le_mul_of_nonneg_right (hsiegel (PP N) x hqP him hb0 hb1 hz) hlog.le
  have hN0 : (0 : ℝ) < N := by linarith
  have hP : 0 < PP N := Real.rpow_pos_of_pos hN0 _
  have hgapPos : 0 < gapLower := mul_pos (mul_pos hc1 (Real.rpow_pos_of_pos hP _)) hlog
  have hdef := leaf_major85_power_deficit hN3 hb1.le (hN₁ N (by omega)) hLambda
  have h4re := (neg_le_abs (D4 N k).re).trans (Complex.abs_re_le_norm (D4 N k))
  have hsum : majorScale N k * gap * (2 * c⁻¹ - Cerr0 * L ^ (-0.1 : ℝ)) -
      ‖D6 M N k‖ ≤ (D1 N k).re := by
    have h := mul_le_mul_of_nonneg_left hdef hS
    rw [h27 N k]
    simp only [Complex.add_re] at h35 ⊢
    dsimp only [Cerr0, gap, L]
    simp only [PP] at h35 h64 ⊢
    nlinarith only [h35, h64, h4re, h]
  have hbracket : 0 ≤ 2 * c⁻¹ - Cerr0 * L ^ (-0.1 : ℝ) := by
    have hpos := (lt_of_lt_of_le (by positivity : 0 < 3 * (N : ℝ) ^ (-η)) (hX N hXN))
    change 0 < gapLower * (2 * c⁻¹ - Cerr0 * L ^ (-0.1 : ℝ)) at hpos
    exact nonneg_of_mul_nonneg_right hpos.le hgapPos
  have hmono : 2 * c⁻¹ - Cerr * L ^ (-0.1 : ℝ) ≤ 2 * c⁻¹ - Cerr0 * L ^ (-0.1 : ℝ) :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hCerr
      (Real.rpow_nonneg (by dsimp [L]; linarith [hN₁ N (by omega)]) _)) _
  calc
    _ ≤ majorScale N k * gapLower * (2 * c⁻¹ - Cerr0 * L ^ (-0.1 : ℝ)) -
        ‖D6 M N k‖ := by
      rw [show majorScale N k * c1 * PP N ^ (-0.00001 : ℝ) * Real.log (PP N) =
        majorScale N k * gapLower by dsimp [gapLower]; ring]
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left hmono (mul_nonneg hS hgapPos.le)) _
    _ ≤ _ := (sub_le_sub_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hgap hS) hbracket) _).trans hsum

/-- LEAF. Class EASY. Lu 2010 pages 2391 to 2392 displays 83 and 85.
The logarithmic loss from display 83 eventually exceeds any constant multiple of the
normalized Siegel scale in display 85. -/
theorem leaf_major85_display83_loss {C : ℝ} (hC : 0 < C) :
    ∀ᶠ N : ℝ in atTop,
      C * (N ^ c) ^ (-0.00001 : ℝ) * Real.log (N ^ c) <
        (Real.log N) ^ (-(1 / 2) : ℝ) := by
  let p : ℝ := c * 0.00001
  have hc : 0 < c := by norm_num [c]
  have hp : 0 < p := by positivity
  have hBound := (isLittleO_log_rpow_rpow_atTop (3 / 2) hp).bound
    (c := (2 * C * c)⁻¹) (by positivity)
  filter_upwards [hBound, Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop 2]
    with N h hlog hN
  have hN0 : 0 < N := by linarith
  have hL0 : 0 < Real.log N := by linarith
  have hP0 : 0 < N ^ p := Real.rpow_pos_of_pos hN0 _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
    Real.norm_of_nonneg hP0.le] at h
  have hlogPower : Real.log N * (Real.log N) ^ (1 / 2 : ℝ) =
      (Real.log N) ^ (3 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hL0, Real.rpow_one]
  have he : (N ^ c) ^ (-0.00001 : ℝ) = (N ^ p)⁻¹ := by
    rw [← Real.rpow_mul hN0.le, ← Real.rpow_neg hN0.le]
    congr 1
    dsimp [p]
    ring
  rw [Real.rpow_neg hL0.le, ← one_div]
  apply (lt_div_iff₀ (Real.rpow_pos_of_pos hL0 _)).mpr
  calc
    _ = C * c * (N ^ p)⁻¹ * (Real.log N) ^ (3 / 2 : ℝ) := by
      rw [he, Real.log_rpow hN0, ← hlogPower]
      ring
    _ ≤ C * c * (N ^ p)⁻¹ * ((2 * C * c)⁻¹ * N ^ p) := by gcongr
    _ = 1 / 2 := by field_simp [hC.ne', hc.ne', hP0.ne']
    _ < 1 := by norm_num

/-- LEAF. Class EASY. Lu 2010 pages 2391 to 2392, the branch before display 85.
At large N a real zero that meets the small gap condition belongs to a
nonprincipal quadratic character. -/
theorem leaf_major85_candidate_quadratic :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ x : Exponent,
      (x.modulus : ℝ) ≤ PP N → x.rho.im = 0 → x.rho.re < 1 →
      DirichletCharacter.LFunction x.character x.rho = 0 →
      (1 - x.rho.re) * Real.log (PP N) ≤ (Real.log (Real.log (Real.log N)))⁻¹ →
      x.character ^ 2 = 1 ∧ x.character ≠ 1 := by
  obtain ⟨a, ha, hs⟩ := UpJ200.Decomp559b.leaf_real_zero_forces_quadratic
  have hP : Tendsto PP atTop atTop :=
    (tendsto_rpow_atTop (by norm_num [c])).comp tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun N : ℕ => Real.log (Real.log (Real.log N))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp
    ((hP.eventually_ge_atTop 2).and (hL.eventually_ge_atTop a⁻¹))
  refine ⟨N0, fun N hN x hq him hb hz hgap => ?_⟩
  obtain ⟨hPN, hLN⟩ := hN0 N hN
  have hinv : (Real.log (Real.log (Real.log N)))⁻¹ ≤ a := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr ha) hLN
  have hlog : 0 < Real.log (PP N) := Real.log_pos (by linarith)
  have hnear : 1 - a / Real.log (PP N) ≤ x.rho.re := by
    linarith only [(le_div_iff₀ hlog).mpr (hgap.trans hinv)]
  have hreal : (x.rho.re : ℂ) = x.rho := by
    apply Complex.ext <;> simp [him]
  exact hs (PP N) hPN x.modulus inferInstance x.character x.modulus_pos hq x.primitive
    ⟨x.rho.re, hnear, hb, by simpa only [hreal] using hz⟩

/-- LEAF. Class MEDIUM. Lu 2010 page 2366 display 29 and page 2392 display 85.
The power error from the singular main term fits the small exceptional zero scale. -/
theorem leaf_major85_d3_normalized {c1 : ℝ} (hc1 : 0 < c1) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, ∀ C : ℝ, 0 ≤ C →
      C * (N : ℝ) ^ (1 - 0.00005 : ℝ) ≤ majorScale N k * (3 * C) *
        (c1 * PP N ^ (-0.00001 : ℝ) * Real.log (PP N)) *
          (Real.log (Real.log (Real.log N))) ^ (-0.1 : ℝ) := by
  let a : ℝ := 2 * c⁻¹
  let d : ℝ := 0.00005 - η
  have ha : 0 < a := by norm_num [a, c]
  have hd : 0 < d := by norm_num [d, η]
  have hslow := (isLittleO_log_rpow_rpow_atTop (0.1 : ℝ) hd).bound (c := 3 / a)
    (by positivity)
  have hL : Tendsto (fun x : ℝ => Real.log (Real.log (Real.log x))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  have hcompare : ∀ᶠ x : ℝ in atTop,
      x ^ (-0.00005 : ℝ) ≤
        c1 * (x ^ c) ^ (-0.00001 : ℝ) * Real.log (x ^ c) *
          (Real.log (Real.log (Real.log x))) ^ (-0.1 : ℝ) := by
    filter_upwards [bracket85_eventually 0 c1 hc1, hslow, hL.eventually_ge_atTop 1,
      eventually_ge_atTop 3] with x hbr hpow hL1 hx
    let L := Real.log (Real.log (Real.log x))
    have hL0 : 0 < L := by linarith
    have hx0 : 0 < x := by linarith
    have hlog1 : 1 ≤ Real.log x :=
      (Real.le_log_iff_exp_le hx0).mpr (Real.exp_one_lt_three.le.trans hx)
    have hlog0 : 0 ≤ Real.log x := by linarith
    have hloglog0 : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlog1
    have hLle : L ≤ Real.log x :=
      (Real.log_le_self hloglog0).trans (Real.log_le_self hlog0)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0 _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hpow
    have hLpow : L ^ (0.1 : ℝ) ≤ 3 / a * x ^ d :=
      (Real.rpow_le_rpow hL0.le hLle (by norm_num)).trans hpow
    have hscale : 3 / a * x ^ (-η) ≤ c1 * (x ^ c) ^ (-0.00001 : ℝ) * Real.log (x ^ c) := by
      have hb : 3 * x ^ (-η) ≤ c1 * (x ^ c) ^ (-0.00001 : ℝ) * Real.log (x ^ c) * a := by
        simpa [a] using hbr
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ ha).mpr hb
    have he : x ^ (-0.00005 : ℝ) * x ^ d = x ^ (-η) := by
      rw [← Real.rpow_add hx0]
      congr 1
      dsimp [d]
      ring
    rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hL0 _)).mpr
    calc
      _ ≤ x ^ (-0.00005 : ℝ) * (3 / a * x ^ d) :=
        mul_le_mul_of_nonneg_left hLpow (by positivity)
      _ = 3 / a * x ^ (-η) := by rw [mul_left_comm, he]
      _ ≤ _ := hscale
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hcompare, eventually_ge_atTop 1]
    with N hN hN1
  intro k C hC
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hscale : (N : ℝ) ≤ 3 * majorScale N k := by
    unfold majorScale
    rw [mul_assoc (BG2026.Sing k), bad_mul N (by omega)]
    nlinarith [Lu2010Singular.singular_product_ge_one k, hN0.le]
  have hpow : (N : ℝ) ^ (1 - 0.00005 : ℝ) = N * (N : ℝ) ^ (-0.00005 : ℝ) := by
    rw [sub_eq_add_neg, Real.rpow_add hN0, Real.rpow_one]
  have hfirst : C * (N : ℝ) ^ (1 - 0.00005 : ℝ) ≤
      majorScale N k * (3 * C) * (N : ℝ) ^ (-0.00005 : ℝ) := by
    rw [hpow]
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale hC)
      (Real.rpow_nonneg hN0.le (-0.00005 : ℝ))
    nlinarith only [h]
  have hs : 0 ≤ majorScale N k * (3 * C) := by
    have : 0 ≤ majorScale N k := by linarith
    positivity
  refine hfirst.trans ?_
  simpa only [mul_assoc, PP] using mul_le_mul_of_nonneg_left hN hs

/-- Lu 2010 page 2380 display 65. Retain the labelled zeros from moduli passing
the least common multiple bound, and omit the exceptional zero when specified. -/
noncomputable def majorW2Family (N q : ℕ) (M : ℝ) (exceptional : Option ℂ) : Finset Exponent :=
  (luFamily M N).filter fun x =>
    (q.lcm x.modulus : ℝ) ≤ (q.gcd x.modulus : ℝ) * Real.log (Real.log N) ∧
      some x.rho ≠ exceptional

/-- Lu 2010 page 2380 displays 64 and 65. The conductor restriction concerns the
product after inducing both characters to the least common multiple. -/
noncomputable def majorW2 (N q : ℕ) (χ : DirichletCharacter ℂ q) (M : ℝ)
    (exceptional : Option ℂ) : ℝ :=
  ∑ x ∈ (majorW2Family N q M exceptional).filter (fun x =>
      ((DirichletCharacter.changeLevel (Nat.dvd_lcm_left q x.modulus) χ *
          lift x (q.lcm x.modulus)).conductor : ℝ) ≤ (Real.log N) ^ (9 : ℕ)),
    ((N : ℝ) / 3) ^ (x.rho.re - 1)

/-- Lu 2010 page 2380 display 66, with the product conductor restriction dropped. -/
noncomputable def majorW2Unrestricted (N q : ℕ) (M : ℝ) (exceptional : Option ℂ) : ℝ :=
  ∑ x ∈ majorW2Family N q M exceptional, ((N : ℝ) / 3) ^ (x.rho.re - 1)

/-- LEAF. Class EASY. Lu 2010 page 2380 displays 65 and 66.
Dropping the product conductor restriction can only increase the sum. -/
theorem leaf_majorW2_le_unrestricted (N q : ℕ) (χ : DirichletCharacter ℂ q) (M : ℝ)
    (exceptional : Option ℂ) :
    majorW2 N q χ M exceptional ≤ majorW2Unrestricted N q M exceptional := by
  unfold majorW2 majorW2Unrestricted
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun x _ _ => Real.rpow_nonneg (by positivity) (x.rho.re - 1))

end LeanLab.ExceptionalSet.SplitS5LuZeros

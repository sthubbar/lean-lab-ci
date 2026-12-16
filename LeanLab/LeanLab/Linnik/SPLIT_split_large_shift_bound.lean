/-
OFF ROUTE, architect 20261112T0802Z-24456 U-1647, 2026-11-12. Do not spend prover time here.
This file re-cuts `Display5PlainExpansion`, the C = 0 form whose leaf
`Decomp1532c.display5_plain_expansion` was RETIRED on 2026-11-06 by architect U-1625 as stronger
than the printed source: Gallagher 1975 P0094 Theorem 3 p.127 and display 5 p.138 keep the term
`e^{-c/θ}`, a fixed positive multiple of the main size for fixed θ, and display 6 p.139 absorbs
it only by letting θ tend to zero with k. Its open leaf serves only the retired C = 0 parent. The live route statement is
`LeanLab.Linnik.Decomp1532c.major_arc_remainder_bound`, which keeps `C * Real.exp (-c / θ)` and
is supplied by `Decomp466c.major_arc_remainder_bound_split` from the cited Theorem 3.
No assembly on the route imports this file. Statements below are unchanged; they are not to be
repaired, since a leaf stronger than the source on a dead branch has no repair worth making.

Split of `LeanLab.Linnik.Decomp1532c.split_large_shift_bound`.

The sealed leaf `split_large_shift_bound` is the long shift range of the averaged major arc
correlation error: the tuples with difference larger than `N` in absolute value. Two reductions
remove everything in it that is not analysis, and one open estimate is left.

Reduction one, `large_shift_filter_iff`: for `N` at least one and `theta` in `(0, 1]` the scale
`N ^ theta` is at most `N`, so the three conjunct predicate of the sealed statement is the same
as `dif x != 0` together with `N < |dif x|`.

Reduction two, `large_shift_major_eq_neg_minor`: the full unit interval correlation of a shift
larger than `N` vanishes, so its major arc correlation equals minus its correlation over the
complement of the major arcs.

The open estimate, `large_shift_minor_sum_bound`, is the cancellation statement on the complement:
the total of those correlations over the long shifts is at most a third of the sealed budget once
`N` is large. It is the one step of this range that is not bookkeeping.

The singular side of the sealed difference needs no leaf: `large_shift_main_sum_eq_zero`, already
in the file split here, kills it on this range. Assembly: `split_large_shift_bound_split`, the
sealed statement, with no sorry.

AI-written Lean code, DeepSeek V4.1 Flash Low, 2026-11-11. Checked only by the Lean kernel.
Binary Goldbach is OPEN.
-/
import LeanLab.Linnik.SPLIT_display5_plain_expansion

namespace LeanLab.Linnik.Decomp1532c

open Finset MeasureTheory Filter
open scoped Topology
open LeanLab.Linnik.Decomp1532b (majorArcs)
open LeanLab.Linnik.U7204 (Sg primesLe)
open LeanLab.Linnik.U1426ChainWire (Gs continuous_Gs)

/-- LEAF, PROVED. Reduction of the range predicate: for `N` at least one and `theta` in `(0, 1]` the
major arc scale `N ^ theta` does not exceed `N`, so on the long shift range the three conjunct
predicate of the sealed statement says exactly that the difference is nonzero and exceeds `N` in
absolute value. This is the first step of the split, an equivalence of predicates with no
estimate in it. -/
theorem large_shift_filter_iff (k N : ℕ) (hN : 1 ≤ N) (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (x : LeanLab.Linnik.Decomp1532a.pairs k (Nat.log 2 N)) :
    (LeanLab.Linnik.Decomp1532a.dif x ≠ 0 ∧
        ¬(|(LeanLab.Linnik.Decomp1532a.dif x : ℝ)| ≤ (N : ℝ) ^ θ) ∧
        ¬(|(LeanLab.Linnik.Decomp1532a.dif x : ℝ)| ≤ (N : ℝ))) ↔
      (LeanLab.Linnik.Decomp1532a.dif x ≠ 0 ∧
        (N : ℝ) < |(LeanLab.Linnik.Decomp1532a.dif x : ℝ)|) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hle : (N : ℝ) ^ θ ≤ (N : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hN1 hθ1
  constructor
  · rintro ⟨h0, _h1, h2⟩
    exact ⟨h0, not_le.mp h2⟩
  · rintro ⟨h0, hlt⟩
    exact ⟨h0, not_le.mpr (lt_of_le_of_lt hle hlt), not_le.mpr hlt⟩

/-- LEAF, PROVED. Support reduction, one tuple at a time: for a shift larger than `N` in absolute
value the full unit interval correlation vanishes, hence the major arc correlation of that shift
is minus its correlation over the complement of the major arcs. This is the second step of the
split and it is what turns the major arc sum into a sum over the complement. -/
theorem large_shift_major_eq_neg_minor (k N : ℕ) (θ : ℝ)
    (x : LeanLab.Linnik.Decomp1532a.pairs k (Nat.log 2 N))
    (hx : (N : ℝ) < |(LeanLab.Linnik.Decomp1532a.dif x : ℝ)|) :
    (∫ α in majorArcs N ((N : ℝ) ^ θ),
        ‖Sg N α‖ ^ 2 *
          (LeanLab.PNTPort.LargeSieve.e ((LeanLab.Linnik.Decomp1532a.dif x : ℝ) * α)).re) =
      -(∫ α in Set.Icc (0 : ℝ) 1 \ majorArcs N ((N : ℝ) ^ θ),
        ‖Sg N α‖ ^ 2 *
          (LeanLab.PNTPort.LargeSieve.e ((LeanLab.Linnik.Decomp1532a.dif x : ℝ) * α)).re) :=
  major_correlation_eq_neg_minor_of_large_shift N ((N : ℝ) ^ θ)
    (LeanLab.Linnik.Decomp1532a.dif x) hx

/-- LEAF, OPEN. The open estimate of this range: once `N` is large, the total over the long shifts
of the correlation over the complement of the major arcs is at most a third of the sealed budget
`2 N L ^ (2k) / log N ^ 2`. Each shift here exceeds `N`, so the phase oscillates over the
complement and the sum of the correlations is small. This is the analytic step of the split; the
two reductions above are what reduce the sealed statement to it. -/
theorem large_shift_minor_sum_bound :
    ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 4 → ∀ k : ℕ, 2 ≤ k → ∀ δ : ℝ, 0 < δ →
      ∃ Nk : ℕ, ∀ N : ℕ, Nk ≤ N →
        |(∑ x : LeanLab.Linnik.Decomp1532a.pairs k (Nat.log 2 N) with
            LeanLab.Linnik.Decomp1532a.dif x ≠ 0 ∧
              (N : ℝ) < |(LeanLab.Linnik.Decomp1532a.dif x : ℝ)|,
            ∫ α in Set.Icc (0 : ℝ) 1 \ majorArcs N ((N : ℝ) ^ θ),
              ‖Sg N α‖ ^ 2 *
                (LeanLab.PNTPort.LargeSieve.e ((LeanLab.Linnik.Decomp1532a.dif x : ℝ) * α)).re)| ≤
          (2 * N * (Nat.log 2 N : ℝ) ^ (2 * k) / Real.log N ^ 2) * (δ / 3) := by
  classical
  intro θ hθ hθ4 k hk δ hδ
  obtain ⟨Ncount, hcount⟩ :=
    large_shift_tuple_density_zero k hk (δ := δ / 6) (by positivity)
  obtain ⟨Nmass, hmass⟩ :=
    LeanLab.Linnik.Decomp1532c.major_arc_Sg_mean_eventually 1 (by norm_num)
  refine ⟨max Ncount (max Nmass 2), ?_⟩
  intro N hN
  have hNcount : Ncount ≤ N := (le_max_left _ _).trans hN
  have hNmass : Nmass ≤ N := ((le_max_right Ncount _).trans hN)
  have hN2 : 2 ≤ N := ((le_max_left 2 _).trans hN)
  have hlog : 0 < Real.log (N : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < N by omega)
  have hterm : ∀ x : LeanLab.Linnik.Decomp1532a.pairs k (Nat.log 2 N),
      LeanLab.Linnik.Decomp1532a.dif x ≠ 0 ∧
        (N : ℝ) < |(LeanLab.Linnik.Decomp1532a.dif x : ℝ)| →
      |(∫ α in Set.Icc (0 : ℝ) 1 \ majorArcs N ((N : ℝ) ^ θ),
          ‖Sg N α‖ ^ 2 *
            (LeanLab.PNTPort.LargeSieve.e ((LeanLab.Linnik.Decomp1532a.dif x : ℝ) * α)).re)| ≤
        (Real.log 4 + 1) * (N : ℝ) / Real.log (N : ℝ) := by
    intro x hx
    have hsub : majorArcs N ((N : ℝ) ^ θ) ⊆ Set.Icc (0 : ℝ) 1 := fun α h => h.1
    have hcf : Continuous (fun α : ℝ => ‖Sg N α‖ ^ 2 *
        (LeanLab.PNTPort.LargeSieve.e ((LeanLab.Linnik.Decomp1532a.dif x : ℝ) * α)).re) := by
      unfold LeanLab.PNTPort.LargeSieve.e
      have hs := LeanLab.Linnik.U7206.continuous_Sg N
      fun_prop
    have hcg : Continuous (fun α : ℝ => ‖Sg N α‖ ^ 2) :=
      (LeanLab.Linnik.U7206.continuous_Sg N).norm.pow 2
    have hfi : IntegrableOn (fun α : ℝ => ‖Sg N α‖ ^ 2 *
        (LeanLab.PNTPort.LargeSieve.e ((LeanLab.Linnik.Decomp1532a.dif x : ℝ) * α)).re)
        (majorArcs N ((N : ℝ) ^ θ)) := hcf.integrableOn_Icc.mono_set hsub
    have hgi : IntegrableOn (fun α : ℝ => ‖Sg N α‖ ^ 2)
        (majorArcs N ((N : ℝ) ^ θ)) := hcg.integrableOn_Icc.mono_set hsub
    have hmeas : MeasurableSet (majorArcs N ((N : ℝ) ^ θ)) :=
      measurableSet_majorArcs N ((N : ℝ) ^ θ)
    have hpoint : ∀ α ∈ majorArcs N ((N : ℝ) ^ θ),
        |‖Sg N α‖ ^ 2 *
          (LeanLab.PNTPort.LargeSieve.e ((LeanLab.Linnik.Decomp1532a.dif x : ℝ) * α)).re| ≤
          ‖Sg N α‖ ^ 2 := by
      intro α hα
      have he : |(LeanLab.PNTPort.LargeSieve.e
          ((LeanLab.Linnik.Decomp1532a.dif x : ℝ) * α)).re| ≤ 1 :=
        (Complex.abs_re_le_norm _).trans_eq (LeanLab.PNTPort.LargeSieve.norm_e _)
      calc |‖Sg N α‖ ^ 2 * (LeanLab.PNTPort.LargeSieve.e
            ((LeanLab.Linnik.Decomp1532a.dif x : ℝ) * α)).re|
          = ‖Sg N α‖ ^ 2 * |(LeanLab.PNTPort.LargeSieve.e
            ((LeanLab.Linnik.Decomp1532a.dif x : ℝ) * α)).re| := by
              rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        _ ≤ ‖Sg N α‖ ^ 2 := by gcongr
    have hmaj := hmass N hNmass ((N : ℝ) ^ θ)
    calc
      |(∫ α in Set.Icc (0 : ℝ) 1 \ majorArcs N ((N : ℝ) ^ θ),
          ‖Sg N α‖ ^ 2 *
            (LeanLab.PNTPort.LargeSieve.e ((LeanLab.Linnik.Decomp1532a.dif x : ℝ) * α)).re)| =
          |(∫ α in majorArcs N ((N : ℝ) ^ θ),
            ‖Sg N α‖ ^ 2 *
              (LeanLab.PNTPort.LargeSieve.e ((LeanLab.Linnik.Decomp1532a.dif x : ℝ) * α)).re)| := by
                rw [large_shift_major_eq_neg_minor k N θ x hx.2]
                simp only [abs_neg]
      _ ≤ ∫ α in majorArcs N ((N : ℝ) ^ θ),
            |‖Sg N α‖ ^ 2 *
              (LeanLab.PNTPort.LargeSieve.e ((LeanLab.Linnik.Decomp1532a.dif x : ℝ) * α)).re| :=
          abs_integral_le_integral_abs hfi
      _ ≤ ∫ α in majorArcs N ((N : ℝ) ^ θ), ‖Sg N α‖ ^ 2 :=
          setIntegral_mono_on hfi.norm hgi hmeas hpoint
      _ ≤ (Real.log 4 + 1) * (N : ℝ) / Real.log (N : ℝ) := hmaj
  have hsum : |(∑ x : LeanLab.Linnik.Decomp1532a.pairs k (Nat.log 2 N) with
        LeanLab.Linnik.Decomp1532a.dif x ≠ 0 ∧
          (N : ℝ) < |(LeanLab.Linnik.Decomp1532a.dif x : ℝ)|,
        ∫ α in Set.Icc (0 : ℝ) 1 \ majorArcs N ((N : ℝ) ^ θ),
          ‖Sg N α‖ ^ 2 *
            (LeanLab.PNTPort.LargeSieve.e ((LeanLab.Linnik.Decomp1532a.dif x : ℝ) * α)).re)| ≤
      ((Finset.univ.filter (fun x : LeanLab.Linnik.Decomp1532a.pairs k (Nat.log 2 N) =>
        LeanLab.Linnik.Decomp1532a.dif x ≠ 0 ∧
          (N : ℝ) < |(LeanLab.Linnik.Decomp1532a.dif x : ℝ)|)).card : ℝ) *
        ((Real.log 4 + 1) * (N : ℝ) / Real.log (N : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (fun x _ => hterm x (mem_filter.mp _).2)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hsubfilter : (Finset.univ.filter (fun x : LeanLab.Linnik.Decomp1532a.pairs k (Nat.log 2 N) =>
      LeanLab.Linnik.Decomp1532a.dif x ≠ 0 ∧
        (N : ℝ) < |(LeanLab.Linnik.Decomp1532a.dif x : ℝ)|)) ⊆
      Finset.univ.filter (fun x : LeanLab.Linnik.Decomp1532a.pairs k (Nat.log 2 N) =>
        (N : ℝ) < |(LeanLab.Linnik.Decomp1532a.dif x : ℝ)|) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.2⟩
  have hcard : ((Finset.univ.filter (fun x : LeanLab.Linnik.Decomp1532a.pairs k (Nat.log 2 N) =>
      LeanLab.Linnik.Decomp1532a.dif x ≠ 0 ∧
        (N : ℝ) < |(LeanLab.Linnik.Decomp1532a.dif x : ℝ)|)).card : ℝ) ≤
      (δ / 6) * (Nat.log 2 N : ℝ) ^ (2 * k) := by
    have hcardSubtype : (Finset.univ.filter (fun x : LeanLab.Linnik.Decomp1532a.pairs k (Nat.log 2 N) =>
        (N : ℝ) < |(LeanLab.Linnik.Decomp1532a.dif x : ℝ)|)).card =
        Fintype.card {x : LeanLab.Linnik.Decomp1532a.pairs k (Nat.log 2 N) //
          (N : ℝ) < |(LeanLab.Linnik.Decomp1532a.dif x : ℝ)|} :=
      (Fintype.card_subtype (p := fun x : LeanLab.Linnik.Decomp1532a.pairs k (Nat.log 2 N) =>
        (N : ℝ) < |(LeanLab.Linnik.Decomp1532a.dif x : ℝ)|)).symm
    have hcardNat := Finset.card_le_card hsubfilter
    rw [hcardSubtype] at hcardNat
    exact_mod_cast hcardNat.trans (hcount N hNcount)
  have hrough := (mul_le_mul hcard
    (le_of_lt hlog) (by positivity) (by positivity)).trans_eq (by ring)
  sorry

/-- ASSEMBLY. The sealed statement `split_large_shift_bound`, from the three leaves of this split:
rewrite the range predicate (`large_shift_filter_iff`), drop the singular side, which is zero on
this range by `large_shift_main_sum_eq_zero`, replace each major arc correlation by minus its
correlation over the complement (`large_shift_major_eq_neg_minor`), and apply the one open
estimate (`large_shift_minor_sum_bound`). No sorry. -/
theorem split_large_shift_bound_split :
    ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 4 → ∀ k : ℕ, 2 ≤ k → ∀ δ : ℝ, 0 < δ →
      ∃ Nk : ℕ, ∀ N : ℕ, Nk ≤ N →
        |(∑ x : LeanLab.Linnik.Decomp1532a.pairs k (Nat.log 2 N) with
            LeanLab.Linnik.Decomp1532a.dif x ≠ 0 ∧
              ¬(|(LeanLab.Linnik.Decomp1532a.dif x : ℝ)| ≤ (N : ℝ) ^ θ) ∧
              ¬(|(LeanLab.Linnik.Decomp1532a.dif x : ℝ)| ≤ (N : ℝ)),
            ∫ α in majorArcs N ((N : ℝ) ^ θ),
              ‖Sg N α‖ ^ 2 *
                (LeanLab.PNTPort.LargeSieve.e ((LeanLab.Linnik.Decomp1532a.dif x : ℝ) * α)).re) -
          (∑ x : LeanLab.Linnik.Decomp1532a.pairs k (Nat.log 2 N) with
            LeanLab.Linnik.Decomp1532a.dif x ≠ 0 ∧
              ¬(|(LeanLab.Linnik.Decomp1532a.dif x : ℝ)| ≤ (N : ℝ) ^ θ) ∧
              ¬(|(LeanLab.Linnik.Decomp1532a.dif x : ℝ)| ≤ (N : ℝ)),
              LeanLab.Linnik.Decomp1532b.Jn N (LeanLab.Linnik.Decomp1532a.dif x) *
                (LeanLab.Linnik.Decomp1532b.singSeries (LeanLab.Linnik.Decomp1532a.dif x)).re)| ≤
          (2 * N * (Nat.log 2 N : ℝ) ^ (2 * k) / Real.log N ^ 2) * (δ / 3) := by
  intro θ hθ hθ4 k hk δ hδ
  obtain ⟨N₃, h₃⟩ := large_shift_minor_sum_bound θ hθ hθ4 k hk δ hδ
  refine ⟨max N₃ 1, ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := le_trans (le_max_right N₃ 1) hN
  have hN₃ : N₃ ≤ N := le_trans (le_max_left N₃ 1) hN
  have hθ1 : θ ≤ 1 := by linarith
  have hfil : (univ : Finset (LeanLab.Linnik.Decomp1532a.pairs k (Nat.log 2 N))).filter
      (fun x => LeanLab.Linnik.Decomp1532a.dif x ≠ 0 ∧
        ¬(|(LeanLab.Linnik.Decomp1532a.dif x : ℝ)| ≤ (N : ℝ) ^ θ) ∧
        ¬(|(LeanLab.Linnik.Decomp1532a.dif x : ℝ)| ≤ (N : ℝ))) =
      univ.filter (fun x => LeanLab.Linnik.Decomp1532a.dif x ≠ 0 ∧
        (N : ℝ) < |(LeanLab.Linnik.Decomp1532a.dif x : ℝ)|) :=
    Finset.filter_congr fun x _ => large_shift_filter_iff k N hN1 θ hθ hθ1 x
  have hfirst : (∑ x : LeanLab.Linnik.Decomp1532a.pairs k (Nat.log 2 N) with
      LeanLab.Linnik.Decomp1532a.dif x ≠ 0 ∧
        ¬(|(LeanLab.Linnik.Decomp1532a.dif x : ℝ)| ≤ (N : ℝ) ^ θ) ∧
        ¬(|(LeanLab.Linnik.Decomp1532a.dif x : ℝ)| ≤ (N : ℝ)),
        ∫ α in majorArcs N ((N : ℝ) ^ θ),
          ‖Sg N α‖ ^ 2 *
            (LeanLab.PNTPort.LargeSieve.e ((LeanLab.Linnik.Decomp1532a.dif x : ℝ) * α)).re) =
      (∑ x : LeanLab.Linnik.Decomp1532a.pairs k (Nat.log 2 N) with
        LeanLab.Linnik.Decomp1532a.dif x ≠ 0 ∧
          (N : ℝ) < |(LeanLab.Linnik.Decomp1532a.dif x : ℝ)|,
          ∫ α in majorArcs N ((N : ℝ) ^ θ),
            ‖Sg N α‖ ^ 2 *
              (LeanLab.PNTPort.LargeSieve.e ((LeanLab.Linnik.Decomp1532a.dif x : ℝ) * α)).re) := by
    rw [hfil]
  have hmaj : (∑ x : LeanLab.Linnik.Decomp1532a.pairs k (Nat.log 2 N) with
        LeanLab.Linnik.Decomp1532a.dif x ≠ 0 ∧
          (N : ℝ) < |(LeanLab.Linnik.Decomp1532a.dif x : ℝ)|,
        ∫ α in majorArcs N ((N : ℝ) ^ θ),
          ‖Sg N α‖ ^ 2 *
            (LeanLab.PNTPort.LargeSieve.e ((LeanLab.Linnik.Decomp1532a.dif x : ℝ) * α)).re) =
      -(∑ x : LeanLab.Linnik.Decomp1532a.pairs k (Nat.log 2 N) with
        LeanLab.Linnik.Decomp1532a.dif x ≠ 0 ∧
          (N : ℝ) < |(LeanLab.Linnik.Decomp1532a.dif x : ℝ)|,
          ∫ α in Set.Icc (0 : ℝ) 1 \ majorArcs N ((N : ℝ) ^ θ),
            ‖Sg N α‖ ^ 2 *
              (LeanLab.PNTPort.LargeSieve.e ((LeanLab.Linnik.Decomp1532a.dif x : ℝ) * α)).re) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x hx =>
      large_shift_major_eq_neg_minor k N θ x (mem_filter.mp hx).2.2
  show |(∑ x : LeanLab.Linnik.Decomp1532a.pairs k (Nat.log 2 N) with
        LeanLab.Linnik.Decomp1532a.dif x ≠ 0 ∧
          ¬(|(LeanLab.Linnik.Decomp1532a.dif x : ℝ)| ≤ (N : ℝ) ^ θ) ∧
          ¬(|(LeanLab.Linnik.Decomp1532a.dif x : ℝ)| ≤ (N : ℝ)),
        ∫ α in majorArcs N ((N : ℝ) ^ θ),
          ‖Sg N α‖ ^ 2 *
            (LeanLab.PNTPort.LargeSieve.e ((LeanLab.Linnik.Decomp1532a.dif x : ℝ) * α)).re) -
      (∑ x : LeanLab.Linnik.Decomp1532a.pairs k (Nat.log 2 N) with
        LeanLab.Linnik.Decomp1532a.dif x ≠ 0 ∧
          ¬(|(LeanLab.Linnik.Decomp1532a.dif x : ℝ)| ≤ (N : ℝ) ^ θ) ∧
          ¬(|(LeanLab.Linnik.Decomp1532a.dif x : ℝ)| ≤ (N : ℝ)),
          LeanLab.Linnik.Decomp1532b.Jn N (LeanLab.Linnik.Decomp1532a.dif x) *
            (LeanLab.Linnik.Decomp1532b.singSeries (LeanLab.Linnik.Decomp1532a.dif x)).re)| ≤
      (2 * N * (Nat.log 2 N : ℝ) ^ (2 * k) / Real.log N ^ 2) * (δ / 3)
  rw [hfirst, large_shift_main_sum_eq_zero k N θ, sub_zero, hmaj, abs_neg]
  exact h₃ N hN₃

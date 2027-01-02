/-
Kumchev and Liu 2007, P0088, arXiv 0801.0130, pages 5, 6, 7 and 15: display 26,
the fourth term of display 28 on M0, on the low theta2 slice. Design item Q3,
2027-01-01.

This file sits upstream of SPLIT_major_arc_low_theta_terms.lean, so the sealed
leaf Task768e.leaf_termD_low_theta can be closed in place. The proofs are those
of job Task889, EqualWindowInnerPrime889.lean and EqualWindowPrimeCount889.lean,
which import the shared file and so could not serve it. Three inputs change.
- The short window prime defect, eps at most 7/18, is
  BlockSplit628.corrected_prime_defect_broad, already upstream, in place of the
  named hypothesis A12Corr. Same statement.
- The full window endpoint eps = 5/6 uses the proved maximal Bombieri
  Vinogradov theorem PNTPort.BVMax.bvPi.
- primeDefect is restated here, word for word as in Prep1121KLMajor.

No sorry in this file. termD_low_theta is CONDITIONAL ON two existing open
leaves of PrimeShortIntervalCharacter_Leaves.lean, psc_leaf_huxley_short and
psc_leaf_siegel_walfisz_short, both stated for eps at most 11/36. These are
hypothesis A1.2 as page 15 asserts it. No new leaf is cut.

No paper error is claimed. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_block_inner_prime_correction
import LeanLab.KumchevLiu2007.SPLIT_block_inner_model_tail
import LeanLab.KumchevLiu2007.Eq33RouteC
import LeanLab.PNTPort.BVMax.PrimesUncond

namespace LeanLab.KumchevLiu2007.TermDUpstream

open Filter Finset MeasureTheory Task556a Task556d BlockSplit628 LeanLab.PNTPort.BVMax
open scoped BigOperators
open private corrected_prime_defect_broad bipc_primeWindow_filter_eq_Ico bipc_zpow_log
  bipc_sum_Ico_norm_telescope from LeanLab.KumchevLiu2007.SPLIT_block_inner_prime_correction

section

attribute [local instance] Classical.propDecidable

/-- P0088 page 5 hypothesis A1.2 for the primes: the defect with chi on the
weight only. Same body as Prep1121KLMajor.primeDefect. -/
noncomputable def primeDefect {q : ℕ} (χ : DirichletCharacter ℂ q) (X Y u v : ℝ) : ℂ :=
  ∑ m ∈ (primeWindow X Y).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
    ((if m.Prime then χ m else 0) -
      (if χ = 1 then ((1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0))

/-- P0088 page 5 hypothesis A1.2 for the primes on the written range of eps.
Same body as Prep1121KLMajor.A12Corr. -/
def PrimeDefectShort : Prop :=
  ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, ∀ u v : ℝ,
        X - windowY X ε ≤ u → u ≤ v → v ≤ X →
        ‖primeDefect χ X (windowY X ε) u v‖ ≤
          C * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ)

/-- The written range of A1.2, supplied upstream. CONDITIONAL ON
psc_leaf_huxley_short and psc_leaf_siegel_walfisz_short. -/
theorem primeDefectShort : PrimeDefectShort := corrected_prime_defect_broad

end

/-! ### The full window endpoint, eps = 5/6 -/

/-- Prime counts on `[u, v)` are differences of prefix counts. -/
private theorem prime_count_prefix_identity (q b : ℕ) (u v : ℝ) (huv : u ≤ v) :
    (Nat.card {p : ℕ | p.Prime ∧ (u : ℝ) ≤ p ∧ p < v ∧ p ≡ b [ZMOD q]} : ℝ)
      = (Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < v ∧ p ≡ b [ZMOD q]} : ℝ)
        - (Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < u ∧ p ≡ b [ZMOD q]} : ℝ) := by
  classical
  let P : ℕ → Prop := fun p => p.Prime ∧ p ≡ b [ZMOD q]
  let Fv : Finset ℕ := (Finset.range ⌈v⌉₊).filter P
  let Fu : Finset ℕ := (Finset.range ⌈u⌉₊).filter P
  have hcardA : Nat.card {p : ℕ | p.Prime ∧ (u : ℝ) ≤ p ∧ p < v ∧ p ≡ b [ZMOD q]} =
      (Fv \ Fu).card := by
    apply Nat.subtype_card
    intro x
    simp only [Fv, Fu, P, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]
    constructor
    · rintro ⟨⟨hxv, hxp, hxb⟩, hxn⟩
      refine ⟨hxp, ?_, hxv, hxb⟩
      by_contra hlt
      push Not at hlt
      exact hxn ⟨hlt, hxp, hxb⟩
    · rintro ⟨hxp, hux, hxv, hxb⟩
      refine ⟨⟨hxv, hxp, hxb⟩, ?_⟩
      rintro ⟨hxu, _⟩
      linarith
  have hcardV : Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < v ∧ p ≡ b [ZMOD q]} = Fv.card := by
    apply Nat.subtype_card
    intro x
    simp only [Fv, P, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil, Set.mem_ofPred_eq]
    tauto
  have hcardU : Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < u ∧ p ≡ b [ZMOD q]} = Fu.card := by
    apply Nat.subtype_card
    intro x
    simp only [Fu, P, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil, Set.mem_ofPred_eq]
    tauto
  have hsub : Fu ⊆ Fv := by
    intro x hx
    simp only [Fu, Fv, Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨lt_of_lt_of_le hx.1 (Nat.ceil_mono huv), hx.2⟩
  rw [hcardA, hcardV, hcardU, Finset.card_sdiff_of_subset hsub]
  rw [Nat.cast_sub (Finset.card_le_card hsub)]

/-- The reciprocal logarithm sum on `[u, v)` is a difference of prefix sums. -/
private theorem log_sum_prefix_identity (u v : ℝ) (huv : u ≤ v) :
    (∑ n ∈ Finset.Icc ⌈u⌉₊ (⌈v⌉₊ - 1), 1 / Real.log (n : ℝ))
      = (∑ n ∈ Finset.range ⌈v⌉₊, 1 / Real.log (n : ℝ))
        - (∑ n ∈ Finset.range ⌈u⌉₊, 1 / Real.log (n : ℝ)) := by
  classical
  let f : ℕ → ℝ := fun n => 1 / Real.log (n : ℝ)
  have hm : ⌈u⌉₊ ≤ ⌈v⌉₊ := Nat.ceil_mono huv
  by_cases hn : ⌈v⌉₊ = 0
  · have hm0 : ⌈u⌉₊ = 0 := by omega
    simp [hn, hm0]
  · have hIcc : Finset.Icc ⌈u⌉₊ (⌈v⌉₊ - 1) = Finset.Ico ⌈u⌉₊ ⌈v⌉₊ := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hIcc]
    exact Finset.sum_Ico_eq_sub f hm

/-- Prime counting on subintervals of the equal-window endpoint on page 15.
Use the maximal prime-counting theorem and the finite prefix identities. -/
theorem siegel_walfisz_subinterval_equal_window (A B : ℝ) (hA : 0 < A) (_hB : 0 < B) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ (b : ℕ), Nat.Coprime b q → ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ X →
        |(Nat.card {p : ℕ | p.Prime ∧ u ≤ p ∧ p < v ∧ p ≡ b [ZMOD q]} : ℝ)
          - (1 / (Nat.totient q : ℝ)) * ∑ n ∈ Icc ⌈u⌉₊ (⌈v⌉₊ - 1), 1 / Real.log (n : ℝ)| ≤
          C * X * Real.log X ^ (-A) := by
  classical
  obtain ⟨D, _, K, hBV⟩ := LeanLab.PNTPort.BVMax.bvPi A hA
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (Eq33RouteC.log_rpow_le_eventually (B + D) (1 / 2) 1 (by norm_num) one_pos)
  let C := max K 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨2 * C, max T 2, by positivity, le_max_right _ _, ?_⟩
  intro X hX q hq hqB b hb u v hu huv hv
  have hX2 : 2 ≤ X := (le_max_right _ _).trans hX
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hqD : (q : ℝ) ≤ Real.sqrt X / Real.log X ^ D := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hL _)).mpr
    calc
      _ ≤ Real.log X ^ B * Real.log X ^ D :=
        mul_le_mul_of_nonneg_right hqB (Real.rpow_nonneg hL.le _)
      _ = Real.log X ^ (B + D) := (Real.rpow_add hL _ _).symm
      _ ≤ Real.sqrt X := by
        rw [Real.sqrt_eq_rpow]
        simpa only [one_mul] using hT X ((le_max_left _ _).trans hX)
  have hmem : q ∈ Finset.Icc 1 ⌊Real.sqrt X / Real.log X ^ D⌋₊ :=
    Finset.mem_Icc.mpr ⟨hq, Nat.le_floor hqD⟩
  let a (r : ℕ) := if r = q then b else 1
  have ha (r : ℕ) : (a r).Coprime r := by
    by_cases hr : r = q
    · subst r
      simpa [a] using hb
    · simp [a, hr]
  let E (w : ℝ) := (Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < w ∧ p ≡ b [ZMOD q]} : ℝ)
    - (1 / (Nat.totient q : ℝ)) * ∑ n ∈ range ⌈w⌉₊, 1 / Real.log (n : ℝ)
  have hprefix (w : ℝ) (hw0 : 0 ≤ w) (hwX : w ≤ X) : |E w| ≤ C * X * Real.log X ^ (-A) := by
    let M := ⌈w⌉₊ - 1
    have hMw : (M : ℝ) ≤ w := by
      by_cases hw : ⌈w⌉₊ = 0
      · simpa [M, hw] using hw0
      · have hw1 : 1 ≤ ⌈w⌉₊ := by omega
        dsimp only [M]
        rw [Nat.cast_sub hw1, Nat.cast_one]
        linarith [Nat.ceil_lt_add_one hw0]
    have hπ : piAP (M : ℝ) q b =
        (Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < w ∧ p ≡ b [ZMOD q]} : ℝ) := by
      rw [piAP, Nat.floor_natCast, piN]
      congr 1
      symm
      apply Nat.subtype_card
      intro n
      simp only [mem_filter, mem_Icc, Set.mem_ofPred_eq, Int.natCast_modEq_iff, Nat.ModEq,
        ← Nat.lt_ceil]
      constructor
      · rintro ⟨⟨_, hnM⟩, hmod, hp⟩
        have hn : n < ⌈w⌉₊ := by dsimp [M] at hnM; omega
        exact ⟨hp, hn, hmod⟩
      · rintro ⟨hp, hn, hmod⟩
        refine ⟨⟨hp.one_lt.le, ?_⟩, hmod, hp⟩
        dsimp [M]
        omega
    have hli : liD (M : ℝ) = ∑ n ∈ range ⌈w⌉₊, 1 / Real.log (n : ℝ) := by
      rw [liD, Nat.floor_natCast, liN]
      apply sum_subset
      · intro n hn
        obtain ⟨_, hnM⟩ := mem_Icc.mp hn
        apply mem_range.mpr
        dsimp [M] at hnM
        omega
      · intro n hn hn'
        have hnlt := mem_range.mp hn
        have hn0 : n = 0 := by
          by_contra hne
          apply hn'
          refine mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hne, ?_⟩
          dsimp [M]
          omega
        simp [hn0]
    have hsum := hBV X hX2 a ha (fun _ => (M : ℝ))
      (fun _ => ⟨Nat.cast_nonneg _, hMw.trans hwX⟩)
    have hsingle := Finset.single_le_sum
      (f := fun r => |piAP (M : ℝ) r (a r) - liD (M : ℝ) / r.totient|)
      (fun _ _ => abs_nonneg _) hmem
    have habs := hsingle.trans hsum
    have haeq : a q = b := by simp [a]
    rw [haeq, hπ, hli] at habs
    calc
      |E w| ≤ K * X / Real.log X ^ A := by
        simpa only [E, one_div, div_eq_mul_inv, mul_comm, one_mul, mul_one] using habs
      _ ≤ C * X / Real.log X ^ A :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
          (Real.rpow_nonneg hL.le _)
      _ = _ := by rw [Real.rpow_neg hL.le, div_eq_mul_inv]
  rw [prime_count_prefix_identity q b u v huv, log_sum_prefix_identity u v huv]
  have heq :
      (Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < v ∧ p ≡ b [ZMOD q]} : ℝ) -
        (Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < u ∧ p ≡ b [ZMOD q]} : ℝ) -
        (1 / (Nat.totient q : ℝ)) *
          ((∑ n ∈ range ⌈v⌉₊, 1 / Real.log (n : ℝ)) -
            (∑ n ∈ range ⌈u⌉₊, 1 / Real.log (n : ℝ))) = E v - E u := by
    dsimp [E]
    ring
  rw [heq]
  calc
    _ ≤ |E v| + |E u| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (E v) (-(E u))
    _ ≤ C * X * Real.log X ^ (-A) + C * X * Real.log X ^ (-A) :=
      add_le_add (hprefix v (hu.trans huv) hv) (hprefix u hu (huv.trans hv))
    _ = _ := by ring

private theorem character_of_residue_counts {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (S : Finset ℕ) (M E : ℝ) (hE : 0 ≤ E)
    (hcounts : ∀ b : ZMod q, IsUnit b →
      |((S.filter (fun n : ℕ => (n : ZMod q) = b)).card : ℝ) - M / q.totient| ≤ E) :
    ‖(∑ n ∈ S, χ n) - (if χ = 1 then (M : ℂ) else 0)‖ ≤ q * E := by
  classical
  let N := fun b : ZMod q => (S.filter (fun n : ℕ => (n : ZMod q) = b)).card
  have hgroup : (∑ n ∈ S, χ n) = ∑ b : ZMod q, χ b * (N b : ℂ) := by
    rw [← Finset.sum_fiberwise' S (fun n : ℕ => (n : ZMod q)) χ]
    simp [N, mul_comm]
  have hχsum : (∑ b : ZMod q, χ b) = if χ = 1 then (q.totient : ℂ) else 0 := by
    split_ifs with hχ
    · subst χ
      rw [MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
    · exact MulChar.sum_eq_zero_of_ne_one hχ
  have htotient : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hmain : (∑ b : ZMod q, χ b * ((M / (q.totient : ℝ) : ℝ) : ℂ)) =
      if χ = 1 then (M : ℂ) else 0 := by
    rw [← Finset.sum_mul, hχsum]
    split_ifs
    · push_cast
      field_simp
    · exact zero_mul _
  rw [hgroup, ← hmain, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : ZMod q, E := by
      apply Finset.sum_le_sum
      intro b _
      by_cases hb : IsUnit b
      · rw [← mul_sub, norm_mul]
        calc
          _ ≤ 1 * ‖(N b : ℂ) - ((M / (q.totient : ℝ) : ℝ) : ℂ)‖ :=
            mul_le_mul_of_nonneg_right (χ.norm_le_one b) (norm_nonneg _)
          _ ≤ E := by
            simpa only [one_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
              Complex.norm_real, Real.norm_eq_abs] using hcounts b hb
      · simpa [MulChar.map_nonunit χ hb] using hE
    _ = q * E := by simp

/-- The corrected prime-character discrepancy at the endpoint where the prime window
is the full interval from zero to X. The smooth main term is unweighted. -/
theorem prime_defect_equal_window (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ X →
        ‖primeDefect χ X X u v‖ ≤ C * X * Real.log X ^ (-A) := by
  classical
  obtain ⟨C, X0, hC, hX0, hSW⟩ :=
    siegel_walfisz_subinterval_equal_window (A + B) B (by linarith) hB
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X hX q hq hqB χ u v hu huv hv
  let _ : NeZero q := ⟨by omega⟩
  let J := Ico ⌈u⌉₊ ⌈v⌉₊
  let S := J.filter Nat.Prime
  let M := ∑ n ∈ J, 1 / Real.log (n : ℝ)
  let E := C * X * Real.log X ^ (-(A + B))
  have hX2 := hX0.trans hX
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hwindow : (primeWindow X X).filter (fun n : ℕ => u ≤ (n : ℝ) ∧ (n : ℝ) < v) = J := by
    ext n
    simp only [primeWindow, mem_filter, mem_range, J, mem_Ico]
    constructor
    · rintro ⟨_, hnu, hnv⟩
      exact ⟨Nat.ceil_le.mpr hnu, Nat.lt_ceil.mpr hnv⟩
    · rintro ⟨hnu, hnv⟩
      have hnu' := Nat.ceil_le.mp hnu
      have hnv' := Nat.lt_ceil.mp hnv
      have hnX : (n : ℝ) < X := hnv'.trans_le hv
      exact ⟨⟨Nat.lt_succ_of_le (Nat.le_floor hnX.le), by simp, hnX⟩, hnu', hnv'⟩
  have hM : M = ∑ n ∈ Icc ⌈u⌉₊ (⌈v⌉₊ - 1), 1 / Real.log (n : ℝ) := by
    rw [log_sum_prefix_identity u v huv]
    exact Finset.sum_Ico_eq_sub _ (Nat.ceil_mono huv)
  have hc (b : ZMod q) (hb : IsUnit b) :
      |((S.filter (fun n : ℕ => (n : ZMod q) = b)).card : ℝ) - M / q.totient| ≤ E := by
    have hb' : b.val.Coprime q := (ZMod.isUnit_iff_coprime _ _).mp (by simpa using hb)
    have hcard : (S.filter (fun n : ℕ => (n : ZMod q) = b)).card =
        Nat.card {p : ℕ | p.Prime ∧ u ≤ p ∧ p < v ∧ p ≡ b.val [ZMOD q]} := by
      symm
      apply Nat.subtype_card
      intro n
      simp only [S, J, mem_filter, mem_Ico, Set.mem_ofPred_eq, Nat.ceil_le, Nat.lt_ceil]
      rw [Int.natCast_modEq_iff, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
      tauto
    rw [hcard, hM]
    simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul, mul_one] using hSW X hX q hq hqB b.val hb' u v hu huv hv
  have hdef : primeDefect χ X X u v = (∑ n ∈ S, χ n) -
      (if χ = 1 then (M : ℂ) else 0) := by
    rw [primeDefect, hwindow, Finset.sum_sub_distrib, ← Finset.sum_filter]
    congr 1
    split_ifs <;> simp [M, Complex.ofReal_sum]
  have hbound : ‖primeDefect χ X X u v‖ ≤ (q : ℝ) * E := by
    have h := character_of_residue_counts χ S M E hE hc
    by_cases hχ : χ = 1
    · rw [hdef]
      simpa only [hχ, ite_true] using h
    · rw [hdef]
      simpa only [hχ, ite_false] using h
  calc
    _ ≤ (q : ℝ) * E := hbound
    _ ≤ Real.log X ^ B * E := mul_le_mul_of_nonneg_right hqB hE
    _ = _ := by
      unfold E
      calc
        _ = C * X * (Real.log X ^ B * Real.log X ^ (-(A + B))) := by ring
        _ = _ := by rw [← Real.rpow_add hL, show B + -(A + B) = -A by ring]

/-! ### Every window, eps up to 5/6 -/

/-- Recenter shorter prime windows to cover every fixed larger prime window.
At the full endpoint use the maximal prime-counting estimate. -/
theorem prime_defect_wide_window (hshort : PrimeDefectShort)
    (A B ε : ℝ) (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) (hεhi : ε ≤ 5 / 6) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, ∀ u v : ℝ, X - windowY X ε ≤ u → u ≤ v → v ≤ X →
        ‖primeDefect χ X (windowY X ε) u v‖ ≤ C * windowY X ε * Real.log X ^ (-A) := by
  classical
  rcases hεhi.eq_or_lt with he | he
  · subst ε
    have hY (X : ℝ) : windowY X (5 / 6) = X := by
      rw [windowY, show (7 / 12 + (5 / 6 : ℝ) / 2) = 1 by norm_num, Real.rpow_one]
    obtain ⟨C, X0, hC, _, hprime⟩ := prime_defect_equal_window A B hA hB
    exact ⟨C, X0, hC, by simpa only [hY, sub_self] using hprime⟩
  let δ := min ε (1 / 6 : ℝ)
  let β := 2 * B + A / 5 + 1
  let θ := 7 / 12 + δ / 2
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδlo : δ ≤ ε := min_le_left _ _
  have hδhi : δ ≤ 1 / 6 := min_le_right _ _
  have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith
  have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith
  obtain ⟨C, T, hC, hprime⟩ := hshort β (by dsimp [β]; positivity) δ hδ (by linarith)
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (show 0 < 1 - (7 / 12 + ε / 2) by linarith)).eventually_ge_atTop (4 : ℝ))
  refine ⟨4 * (C * (2 : ℝ) ^ A), max (max (2 * T) U) (Real.exp 12), by positivity, ?_⟩
  intro X hX q hq hqP χ u v hu huv hv
  have hXT : 2 * T ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hXU : U ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hXe : Real.exp 12 ≤ X := (le_max_right _ _).trans hX
  have hX0 := (Real.exp_pos 12).trans_le hXe
  have hX1 : 1 ≤ X := by linarith [Real.add_one_le_exp (12 : ℝ)]
  let L := Real.log X
  have hL12 : 12 ≤ L := by
    have h := Real.log_le_log (Real.exp_pos 12) hXe
    simpa only [Real.log_exp] using h
  have hL : 0 < L := by linarith
  let Y := windowY X ε
  let Z := windowY X δ
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hZ0 : 0 < Z := Real.rpow_pos_of_pos hX0 _
  have hZY : Z ≤ Y := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hY4 : Y ≤ X / 4 := by
    apply (le_div_iff₀ (by norm_num)).mpr
    calc
      _ ≤ Y * X ^ (1 - (7 / 12 + ε / 2)) := mul_le_mul_of_nonneg_left (hU X hXU) hY0.le
      _ = X := by
        dsimp only [Y, windowY]
        rw [← Real.rpow_add hX0, show 7 / 12 + ε / 2 + (1 - (7 / 12 + ε / 2)) = 1 by ring,
          Real.rpow_one]
  let l := (3 / 4 : ℝ) * Z
  let M := (C * (2 : ℝ) ^ A) * Z * L ^ (-A)
  let N := ⌈(v - u) / l⌉₊
  let c (m : ℕ) : ℂ := (if m.Prime then χ m else 0) -
    (if χ = 1 then ((1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0)
  have hl : 0 < l := by dsimp [l]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hn : v - u ≤ (N : ℝ) * l := (div_le_iff₀ hl).mp (Nat.le_ceil _)
  have hn' : (N : ℝ) * l ≤ 2 * Y := by
    have hN := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr huv) hl.le)
    have htop : (N : ℝ) * l ≤ v - u + l := calc
      _ ≤ ((v - u) / l + 1) * l := mul_le_mul_of_nonneg_right hN.le hl.le
      _ = _ := by field_simp
    dsimp only [l] at htop ⊢
    change X - Y ≤ u at hu
    linarith
  have hlocal : ∀ {a b : ℝ}, X - Y ≤ a → a ≤ b → b ≤ v → b - a ≤ l →
      ‖∑ n ∈ Finset.Ico ⌈a⌉₊ ⌈b⌉₊, c n‖ ≤ M := by
    intro a b ha hab hbv hlen
    have hbX : (3 / 4 : ℝ) * X ≤ b := by linarith
    have hb0 : 0 < b := by linarith
    have hb1 : 1 ≤ b := by linarith [Real.add_one_le_exp (12 : ℝ)]
    have hbhi : b ≤ X := hbv.trans hv
    have hbT : T ≤ b := by linarith
    let d := Real.log b
    have hratio : X / b ≤ 4 / 3 := (div_le_iff₀ hb0).mpr (by linarith)
    have hlogGap := Real.log_le_sub_one_of_pos (div_pos hX0 hb0)
    rw [Real.log_div hX0.ne' hb0.ne'] at hlogGap
    have hd2 : 2 ≤ d := by dsimp [L] at hL12; dsimp [d]; linarith
    have hd0 : 0 < d := by linarith
    have hLd : L ≤ 2 * d := by dsimp [L, d]; linarith
    have hlogPow : L ^ B ≤ d ^ (2 * B) := calc
      _ ≤ (2 * d) ^ B := Real.rpow_le_rpow hL.le hLd hB.le
      _ = (2 : ℝ) ^ B * d ^ B := Real.mul_rpow (by norm_num) hd0.le
      _ ≤ d ^ B * d ^ B := by gcongr
      _ = _ := by rw [← Real.rpow_add hd0, show B + B = 2 * B by ring]
    have hq' : (q : ℝ) ≤ d ^ β := hqP.trans (hlogPow.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [β]; linarith)))
    have hZb : l ≤ windowY b δ := calc
      _ ≤ (3 / 4 : ℝ) ^ θ * X ^ θ := by
        dsimp only [l]
        change (3 / 4 : ℝ) * X ^ θ ≤ _
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
          (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num) hθ1
      _ = ((3 / 4 : ℝ) * X) ^ θ := (Real.mul_rpow (by norm_num) hX0.le).symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hbX hθ0
    have hcover : b - windowY b δ ≤ a := by linarith
    have hbY : 0 ≤ b - windowY b δ := sub_nonneg.mpr (by
      simpa only [windowY, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hb1 hθ1)
    have hshort' := hprime b hbT q hq hq' χ a b hcover hab le_rfl
    rw [primeDefect, bipc_primeWindow_filter_eq_Ico b (windowY b δ) a b hbY hcover le_rfl]
      at hshort'
    change ‖∑ n ∈ Finset.Ico ⌈a⌉₊ ⌈b⌉₊, c n‖ ≤ C * windowY b δ * (d ^ β) ^ (-5 : ℤ) at hshort'
    rw [bipc_zpow_log d β hd0.le, show -5 * β = -(5 * β) by ring] at hshort'
    have hLogPow : L ^ A ≤ (2 : ℝ) ^ A * d ^ A := calc
      _ ≤ (2 * d) ^ A := Real.rpow_le_rpow hL.le hLd hA.le
      _ = _ := Real.mul_rpow (by norm_num) hd0.le
    have hdecay : d ^ (-(5 * β)) ≤ (2 : ℝ) ^ A * L ^ (-A) := calc
      _ ≤ d ^ (-A) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [β]; linarith)
      _ ≤ _ := by
        rw [Real.rpow_neg hd0.le, Real.rpow_neg hL.le, ← one_div, ← div_eq_mul_inv]
        exact (div_le_div_iff₀ (Real.rpow_pos_of_pos hd0 _) (Real.rpow_pos_of_pos hL _)).mpr
          (by simpa only [one_mul] using hLogPow)
    have hZb' : windowY b δ ≤ Z := Real.rpow_le_rpow hb0.le hbhi hθ0
    calc
      _ ≤ _ := hshort'
      _ ≤ C * Z * ((2 : ℝ) ^ A * L ^ (-A)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hZb' hC.le) hdecay (by positivity) (by positivity)
      _ = M := by dsimp [M]; ring
  rw [primeDefect, bipc_primeWindow_filter_eq_Ico X Y u v (by linarith) hu hv]
  change ‖∑ n ∈ Finset.Ico ⌈u⌉₊ ⌈v⌉₊, c n‖ ≤ _
  calc
    _ ≤ (N : ℝ) * M :=
      bipc_sum_Ico_norm_telescope c (X - Y) v l M hl hM hlocal N u hu huv hn
    _ = ((4 / 3 : ℝ) * (C * (2 : ℝ) ^ A) * L ^ (-A)) * (N * l) := by dsimp [M, l]; ring
    _ ≤ ((4 / 3 : ℝ) * (C * (2 : ℝ) ^ A) * L ^ (-A)) * (2 * Y) :=
      mul_le_mul_of_nonneg_left hn' (by positivity)
    _ ≤ 4 * (C * (2 : ℝ) ^ A) * Y * L ^ (-A) := by
      have h := mul_nonneg (show 0 ≤ C * (2 : ℝ) ^ A * L ^ (-A) by positivity) hY0.le
      linarith only [h]

/-! ### From the prime defect to display 26 -/

/-- There are at most 2 P^2 major arc centres. Copied from
BlockSquareCorrection628, where it is private. -/
private theorem card_arcPairs_le {P : ℝ} (hP : 1 ≤ P) : ((arcPairs P).card : ℝ) ≤ 2 * P ^ 2 := by
  have hc : (arcPairs P).card ≤ ⌊P⌋₊ * (⌊P⌋₊ + 1) := by
    unfold arcPairs
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product, Nat.card_Icc, Finset.card_range, Nat.add_sub_cancel]
  have hf : (⌊P⌋₊ : ℝ) ≤ P := Nat.floor_le (by linarith)
  have hf0 : (0 : ℝ) ≤ ⌊P⌋₊ := Nat.cast_nonneg _
  calc ((arcPairs P).card : ℝ) ≤ ((⌊P⌋₊ * (⌊P⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast hc
    _ = (⌊P⌋₊ : ℝ) * ((⌊P⌋₊ : ℝ) + 1) := by push_cast; ring
    _ ≤ P * (P + P) := by gcongr
    _ = 2 * P ^ 2 := by ring

/-- The finite square model is bounded by its coefficient mass. -/
private theorem square_model_sup (Y H P : ℝ) (hY : 1 ≤ Y) (hP : 2 ≤ P)
    (hz : Real.exp 1 ≤ Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (α : ℝ) :
    ‖S2star Y H P α‖ ≤ 8 * P ^ 2 * Real.sqrt Y := by
  classical
  let z := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  have hY0 : 0 ≤ Y := by linarith
  have hzsq : z ^ 2 = Real.sqrt Y / P ^ 4 := by
    dsimp [z]
    rw [zpow_neg, zpow_ofNat, mul_pow, inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul hY0, Real.sqrt_eq_rpow]
    norm_num
    ring
  have hT (β : ℝ) : ‖T2 Y P β‖ ≤ 4 * Real.sqrt Y := by
    unfold T2
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _m ∈ squareWindow Y, (2 : ℝ) := by
        refine sum_le_sum fun m hm => ?_
        have hmlo := (mem_filter.mp hm).2.1
        have hzm : z ≤ Real.sqrt (m : ℝ) := by
          apply Real.le_sqrt_of_sq_le
          rw [hzsq]
          refine (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num) ?_).trans hmlo
          have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hP 4
          norm_num at h
          linarith
        simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, fourier_apply, Circle.norm_coe,
          mul_one] using BlockSplit628.abs_f2Weight_le_two z (m : ℝ) hz hzm
      _ = (squareWindow Y).card * (2 : ℝ) := by simp
      _ ≤ _ := by
        have hcount := Eq33RouteC.squareWindow_card_le Y
        have hroot := (Real.one_le_sqrt).mpr hY
        linarith
  have hcard := card_arcPairs_le (show 1 ≤ P by linarith)
  unfold S2star
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _v ∈ arcPairs P, 4 * Real.sqrt Y := by
      refine sum_le_sum fun v _ => ?_
      by_cases hv : α ∈ arc (H / P) v
      · rw [Set.indicator_of_mem hv, norm_mul, norm_div, Complex.norm_natCast]
        have hcoef : ‖U1534.gaussS v.1 v.2‖ / (v.1.totient : ℝ) ≤ 1 :=
          div_le_one_of_le₀ (Eq33RouteC.gaussS_norm_le _ _) (by positivity)
        simpa only [one_mul] using
          mul_le_mul hcoef (hT (α - v.2 / (v.1 : ℝ))) (norm_nonneg _) zero_le_one
      · simp only [Set.indicator_of_notMem hv, norm_zero]
        positivity
    _ = (arcPairs P).card * (4 * Real.sqrt Y) := by simp
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 4 * Real.sqrt Y by positivity)
      nlinarith only [h]

/-- Display 26 from the corrected prime-character discrepancy at saving twelve
in the cutoff. The estimate covers every window at least as large as X to seven twelfths. -/
theorem inner_prime_correction_of_window_defect (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
    (hdefect : ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, ∀ u v : ℝ, X - windowY X ε ≤ u → u ≤ v → v ≤ X →
        ‖primeDefect χ X (windowY X ε) u v‖ ≤
          C * windowY X ε * Real.log X ^ (-(12 * B))) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
      X ^ (1 / 6 : ℝ) < H → H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ)) (Real.log X ^ B),
          ‖(primeSum X (windowY X ε) α - S1star X (windowY X ε) H (Real.log X ^ B) α) *
            S2star (windowY X ε) H (Real.log X ^ B) α‖) ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  classical
  obtain ⟨C, T, hC, hchars⟩ := hdefect
  obtain ⟨T', hT'⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop).eventually_ge_atTop (2 : ℝ))
    -- The two comparisons allow the cutoffs to be absorbed by powers of X.
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp
    ((Eq33RouteC.log_rpow_le_eventually (2 * B) (7 / 48) (1 / 4) (by norm_num) (by norm_num)).and
      (Eq33RouteC.log_rpow_le_eventually (10 * B) (7 / 12) 1 (by norm_num) one_pos))
  let D := C * (1 + 4 * Real.pi) + 1
  refine ⟨48 * D, max (max (max T T') U) 3, by dsimp [D]; positivity, by
    exact (show (2 : ℝ) ≤ 3 by norm_num).trans (le_max_right _ _), ?_⟩
  intro X H hX hlow hhi
  let P := Real.log X ^ B
  let Y := windowY X ε
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1 (by positivity)
  have hY0 : 0 < Y := by linarith
  have hYbase : X ^ (7 / 12 : ℝ) ≤ Y :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hYcut : X ^ (7 / 48 : ℝ) ≤ Y ^ (1 / 4 : ℝ) := by
    change X ^ (7 / 48 : ℝ) ≤ (X ^ (7 / 12 + ε / 2 : ℝ)) ^ (1 / 4 : ℝ)
    rw [← Real.rpow_mul hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hTX : T ≤ X := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hX
  have hP2 : 2 ≤ P := hT' X
    (((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hX)
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  have hpres := hU X (((le_max_right _ _).trans (le_max_left _ _)).trans hX)
  have hpow (n : ℕ) : P ^ n = Real.log X ^ ((n : ℝ) * B) := by
    dsimp [P]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le, mul_comm]
  have h10 : P ^ 10 ≤ Y := (show P ^ 10 ≤ X ^ (7 / 12 : ℝ) by
    simpa [hpow 10] using hpres.2).trans hYbase
  have h2 : P ^ 2 ≤ 1 / 4 * X ^ (7 / 48 : ℝ) := by simpa [hpow 2] using hpres.1
  have hH : 2 * P ^ 2 < H := by
    have hlen : X ^ (7 / 48 : ℝ) ≤ X ^ (1 / 6 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    nlinarith only [h2, hlow, hlen, sq_nonneg P]
  have hz : Real.exp 1 ≤ Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc
      _ ≤ 4 * P ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_three]) (by positivity)
      _ ≤ X ^ (7 / 48 : ℝ) := by linarith
      _ ≤ _ := hYcut
  have hpowneg : Real.log X ^ (-(12 * B)) = P ^ (-12 : ℤ) := by
    dsimp [P]
    rw [← Real.rpow_mul_intCast hL.le]
    push_cast
    ring_nf
  have hsmallp (q : ℕ) (hq : 1 ≤ q) (hqP : (q : ℝ) ≤ P) :
      (((primeWindow X Y).filter (fun m => m.Prime ∧ ¬m.Coprime q)).card : ℝ) ≤ P := by
    have hsub : (primeWindow X Y).filter (fun m => m.Prime ∧ ¬m.Coprime q) ⊆ Icc 1 q := by
      intro m hm
      obtain ⟨_, hp, hc⟩ := mem_filter.mp hm
      have hd : m ∣ q := by
        by_contra hn
        exact hc ((Nat.Prime.coprime_iff_not_dvd hp).mpr hn)
      exact mem_Icc.mpr ⟨hp.one_lt.le, Nat.le_of_dvd (by omega) hd⟩
    have h := card_le_card hsub
    rw [Nat.card_Icc] at h
    simp at h
    exact (Nat.cast_le.mpr h).trans hqP
  have hPabsorb : P ≤ Y * P ^ (-9 : ℤ) := by
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith only [h10]
  let S := Set.Ioc (0 : ℝ) 1 ∩ majorArcs (Y * P ^ (-2 : ℤ)) P
  have hprime (α : ℝ) (hα : α ∈ S) :
      ‖primeSum X Y α - S1star X Y H P α‖ ≤ D * Y * P ^ (-9 : ℤ) := by
    have hchar (q : ℕ) (hq : 1 ≤ q) (hqP : (q : ℝ) ≤ P)
        (χ : DirichletCharacter ℂ q) (u v : ℝ) (hu : X - Y ≤ u) (huv : u ≤ v) (hv : v ≤ X) :
        ‖primeDefect χ X Y u v‖ ≤ C * Y * P ^ (-12 : ℤ) := by
      rw [hpowneg.symm]
      exact hchars X hTX q hq hqP χ u v hu huv hv
    have h := inner_prime_discrepancy_of_prefix X Y H P (C * Y * P ^ (-12 : ℤ)) P
      hY1 hP1 (by positivity) hH hhi hchar hsmallp α hα
    have hPsum : P ^ (-12 : ℤ) * P ^ 3 = P ^ (-9 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ hP0.ne']
      norm_num
    calc
      _ ≤ _ := h
      _ = C * (1 + 4 * Real.pi) * Y * P ^ (-9 : ℤ) + P := by
        rw [← hPsum]
        ring
      _ ≤ _ := by dsimp [D]; linarith only [hPabsorb]
  let K := (D * Y * P ^ (-9 : ℤ)) * (8 * P ^ 2 * Real.sqrt Y)
  have hS : MeasurableSet S := measurableSet_Ioc.inter (measurableSet_majorArcs _ _)
  have hR : 0 < Y * P ^ (-2 : ℤ) := by positivity
  have hPR : P ≤ Y * P ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc
      _ = P ^ 3 := by ring
      _ ≤ P ^ 10 := pow_le_pow_right₀ hP1 (by norm_num)
      _ ≤ Y := h10
  have hvol : volume S ≤ ENNReal.ofReal (6 * P ^ 4 / Y) := by
    have hv := Eq33RouteC.majorArcs_unit_volume_le (Y * P ^ (-2 : ℤ)) P hP0 hR hPR
    convert hv using 2
    rw [zpow_neg, zpow_ofNat]
    field_simp
  have _ : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr (hvol.trans_lt ENNReal.ofReal_lt_top).ne
  have hvol' : volume.real S ≤ 6 * P ^ 4 / Y := by
    rw [measureReal_def, ← ENNReal.toReal_ofReal (show 0 ≤ 6 * P ^ 4 / Y by positivity)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
  have hint : (∫ α in S, ‖(primeSum X Y α - S1star X Y H P α) * S2star Y H P α‖) ≤
      ∫ _ in S, K := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (integrable_const K) (ae_restrict_of_forall_mem hS fun α hα => ?_)
    dsimp only
    rw [norm_mul]
    exact mul_le_mul (hprime α hα) (square_model_sup Y H P hY1 hP2 hz α) (norm_nonneg _) (by
      dsimp [D]; positivity)
  have hK : 0 ≤ K := by dsimp [K, D]; positivity
  have hEq : (6 * P ^ 4 / Y) * K = 48 * D * Real.sqrt Y * P ^ (-3 : ℤ) := by
    dsimp [K]
    rw [show P ^ (-9 : ℤ) = (P ^ 9)⁻¹ by rw [zpow_neg, zpow_ofNat],
      show P ^ (-3 : ℤ) = (P ^ 3)⁻¹ by rw [zpow_neg, zpow_ofNat]]
    field_simp
    ring
  change (∫ α in S, ‖(primeSum X Y α - S1star X Y H P α) * S2star Y H P α‖) ≤ _
  calc
    _ ≤ ∫ _ in S, K := hint
    _ = volume.real S * K := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ (6 * P ^ 4 / Y) * K := mul_le_mul_of_nonneg_right hvol' hK
    _ = 48 * D * Real.sqrt Y * P ^ (-3 : ℤ) := hEq
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [D]; positivity)
      rw [← Real.rpow_intCast]
      exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)

/-- The sealed low-theta term D estimate follows from the corrected prime-character
discrepancy throughout the full prime window. -/
theorem termD_low_theta_of_window_defect
    (hdefect : ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
        ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ χ : DirichletCharacter ℂ q, ∀ u v : ℝ, X - windowY X ε ≤ u → u ≤ v → v ≤ X →
          ‖primeDefect χ X (windowY X ε) u v‖ ≤
            C * windowY X ε * Real.log X ^ (-(12 * B))) :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ,
          X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩
            majorArcs (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ)) (Real.log X ^ B),
          ‖(primeSum X (windowY X ε) α -
              S1star X (windowY X ε) H (Real.log X ^ B) α) *
            S2star (windowY X ε) H (Real.log X ^ B) α‖) ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  intro B hB ε hε hεhi η hη
  obtain ⟨C, T, hC, hT, hprime⟩ := inner_prime_correction_of_window_defect B ε hB hε
    (hdefect B hB ε hε hεhi)
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp
    (Eq33RouteC.log_rpow_le_eventually (4 * B) (1 / 12) 1 (by norm_num) one_pos)
  refine ⟨C, max T S, hC, ?_⟩
  intro X H hX hlo _ hhi
  have hXT : T ≤ X := (le_max_left _ _).trans hX
  have hX1 : 1 < X := by linarith
  have hX0 : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos hX1
  let P := Real.log X ^ B
  have hP : 0 < P := Real.rpow_pos_of_pos hL _
  have hP4 : P ^ 4 ≤ X ^ (1 / 12 : ℝ) := by
    dsimp [P]
    rw [← Real.rpow_mul_natCast hL.le, mul_comm]
    simpa only [Nat.cast_ofNat, one_mul] using hS X ((le_max_right _ _).trans hX)
  have hBase : X ^ (7 / 18 : ℝ) ≤ windowY X ε ^ (2 / 3 + η) := by
    rw [windowY, ← Real.rpow_mul hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le hX1.le
      (by nlinarith [mul_nonneg hε.le hη.le])
  have hLength : X ^ (1 / 6 : ℝ) < H := by
    apply lt_of_mul_lt_mul_right _ (pow_nonneg hP.le 4)
    change windowY X ε ^ (2 / 3 + η) * P ^ (-4 : ℤ) ≤ H at hlo
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hlo
    calc
      _ ≤ X ^ (1 / 6 : ℝ) * X ^ (1 / 12 : ℝ) := mul_le_mul_of_nonneg_left hP4 (by positivity)
      _ = X ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
      _ < X ^ (7 / 18 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hX1 (by norm_num)
      _ ≤ _ := hBase.trans hlo
  exact hprime X H hXT hLength hhi

/-- Display 26 on the full sealed low theta2 range from hypothesis A1.2 on its
written range. No sorry and no cited leaf enters this step. -/
theorem termD_low_theta_of_primeDefectShort (hshort : PrimeDefectShort) :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ,
          X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩
            majorArcs (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ)) (Real.log X ^ B),
          ‖(primeSum X (windowY X ε) α -
              S1star X (windowY X ε) H (Real.log X ^ B) α) *
            S2star (windowY X ε) H (Real.log X ^ B) α‖) ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) :=
  termD_low_theta_of_window_defect fun B hB ε hε hεhi =>
    prime_defect_wide_window hshort (12 * B) B ε (by positivity) hB hε hεhi

/-- P0088 page 7 display 26, the fourth term of display 28 over M0, low theta2
slice. CONDITIONAL ON psc_leaf_huxley_short and psc_leaf_siegel_walfisz_short. -/
theorem termD_low_theta :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ,
          X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩
            majorArcs (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ)) (Real.log X ^ B),
          ‖(primeSum X (windowY X ε) α -
              S1star X (windowY X ε) H (Real.log X ^ B) α) *
            S2star (windowY X ε) H (Real.log X ^ B) α‖) ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) :=
  termD_low_theta_of_primeDefectShort primeDefectShort

end LeanLab.KumchevLiu2007.TermDUpstream

#print axioms LeanLab.KumchevLiu2007.TermDUpstream.prime_defect_equal_window
#print axioms LeanLab.KumchevLiu2007.TermDUpstream.termD_low_theta_of_primeDefectShort
#print axioms LeanLab.KumchevLiu2007.TermDUpstream.termD_low_theta

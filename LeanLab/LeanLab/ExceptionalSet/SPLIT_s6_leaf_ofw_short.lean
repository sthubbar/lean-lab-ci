import LeanLab.ExceptionalSet.SPLIT_feed1122_leaf_arc_energy_offwindow

/-!
Split of `LeanLab.ExceptionalSet.BG2026.Decomp522a.leaf_ofw_short`, the odd frequencies
`0 ≤ n ≤ X` outside the even window, in the off window energy of P0029 Bhowmik and Grimmelt 2026
with the arc model of P0083 Pintz 2026.

The parent leaf names two ingredients, and `‖a - b‖² ≤ 2‖a‖² + 2‖b‖²` separates them:

* `leaf_ofw_short_primes`: a count of `R_Λ(n)` at odd `n`.  One of the two summands of an odd `n`
  is even, so a power of `2`, and `R_Λ(n) ≤ 2 log 2 · log n · log₂ n`; the energy of
  `R_Λ(n) e^{-n/X}` over odd `n ≤ X` is `O(X log⁴ X)`, below `X²`.
* `leaf_ofw_short_model`: Ramanujan sum bookkeeping at odd `n`.  The model coefficient `v_X(n)`
  at odd `n` nearly cancels between `q` and `2q`, since `c_{2q}(n) = -c_q(n)` and
  `φ(2q) = φ(q)` for odd `q` and odd `n`; only the pairs `q ≤ √X < 2q` and the difference of the
  arc widths survive, of energy `≪ X^{5/2 + ε}`.

`leaf_ofw_short_of_leaves` proves the statement of `leaf_ofw_short` from them.

AI wrote this Lean code. Binary Goldbach is OPEN.
-/

namespace LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwShort

open Finset Real MeasureTheory AddCircle
open LeanLab.ExceptionalSet.PintzAlthofer2026Bessel
open LeanLab.ExceptionalSet.PintzAlthofer2026Model
open LeanLab.ExceptionalSet.BG2026.Supply385

noncomputable section

/-- LEAF: a count of `R_Λ(n)` at odd `n`.  For odd `n` one of `u`, `n - u` is even, so a power of
`2` when `Λ` is nonzero there, and `R_Λ(n) ≤ 2 log 2 · log n · (log₂ n + 1)`; hence the energy of
`R_Λ(n) e^{-n/X}` over the odd `0 ≤ n ≤ X`, the integers of `[0, X]` outside the even window, is
`O(X log⁴ X)`, at most `C X²`.  This is the count of `R_Λ(n)` at odd `n` the parent leaf names.
EASY: elementary, no zero free input. -/
theorem leaf_ofw_short_primes :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if 0 ≤ n ∧ n ≤ (X : ℤ) ∧
          n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ)) then
        (LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ n.toNat *
            Real.exp (-(n.toNat : ℝ) / X)) ^ 2
        else 0)
        ≤ C * (X : ℝ) ^ (2 : ℝ) := by
  classical
  have mass727 (n : ℕ) (hn : 1 ≤ n) :
      ∑ m ∈ (range (n + 1)).filter Even, (ArithmeticFunction.vonMangoldt) m ≤ Real.log n := by
    classical
    let s := ((range (n + 1)).filter Even).filter (fun m => (ArithmeticFunction.vonMangoldt) m ≠ 0)
    have hs : s ⊆ (2 ^ Nat.log 2 n).divisors := by
      intro m hm
      obtain ⟨hm, hmΛ⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmn, hme⟩ := Finset.mem_filter.mp hm
      have hmn' : m ≤ n := by simpa using Finset.mem_range.mp hmn
      have hp := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hmΛ
      have hfac : m.minFac = 2 := (Nat.minFac_eq_two_iff m).mpr hme.two_dvd
      have hpow : 2 ^ m.factorization 2 = m := by
        simpa [hfac] using hp.minFac_pow_factorization_eq
      have hk : m.factorization 2 ≤ Nat.log 2 n :=
        Nat.le_log_of_pow_le (by decide) (hpow.trans_le hmn')
      apply Nat.mem_divisors.mpr
      refine ⟨?_, by positivity⟩
      rw [← hpow]
      exact pow_dvd_pow 2 hk
    calc
      ∑ m ∈ (range (n + 1)).filter Even, (ArithmeticFunction.vonMangoldt) m = ∑ m ∈ s, (ArithmeticFunction.vonMangoldt) m := by
        exact (Finset.sum_filter_ne_zero _).symm
      _ ≤ ∑ m ∈ (2 ^ Nat.log 2 n).divisors, (ArithmeticFunction.vonMangoldt) m :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ = Real.log (2 ^ Nat.log 2 n : ℕ) := ArithmeticFunction.vonMangoldt_sum
      _ ≤ Real.log n := Real.log_le_log (by positivity)
        (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0))

  have odd727 (n : ℕ) (ho : Odd n) :
      LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ n ≤ 2 * (Real.log n) ^ 2 := by
    classical
    have hn : 1 ≤ n := ho.pos
    have hne : ¬ Even n := Nat.not_even_iff_odd.mpr ho
    have hl0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have hv (u : ℕ) (hu : u ≤ n) : (ArithmeticFunction.vonMangoldt) u ≤ Real.log n := by
      by_cases hu0 : u = 0
      · subst u
        simpa using hl0
      · exact ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero hu0)) (by exact_mod_cast hu))
    have hp (u : ℕ) (hu : u ∈ range (n + 1)) :
        (ArithmeticFunction.vonMangoldt) u * (ArithmeticFunction.vonMangoldt) (n - u) ≤ Real.log n *
          ((if Even u then (ArithmeticFunction.vonMangoldt) u else 0) + (if Even (n - u) then (ArithmeticFunction.vonMangoldt) (n - u) else 0)) := by
      have hu' : u ≤ n := by simpa using Finset.mem_range.mp hu
      by_cases he : Even u
      · have he' : ¬ Even (n - u) := by
          intro hh
          exact hne ((Nat.even_sub hu').mp hh |>.mpr he)
        simp only [if_pos he, if_neg he', add_zero]
        nlinarith [mul_le_mul_of_nonneg_left (hv (n-u) (Nat.sub_le _ _))
          (ArithmeticFunction.vonMangoldt_nonneg (n := u))]
      · have he' : Even (n - u) :=
          (Nat.even_sub hu').mpr (by simp [he, hne])
        simp only [if_neg he, if_pos he', zero_add]
        exact mul_le_mul_of_nonneg_right (hv u hu') ArithmeticFunction.vonMangoldt_nonneg
    have hm : ∑ u ∈ range (n + 1), (if Even u then (ArithmeticFunction.vonMangoldt) u else 0) ≤ Real.log n := by
      simpa only [← Finset.sum_filter] using mass727 n hn
    have href : ∑ u ∈ range (n + 1), (if Even (n-u) then (ArithmeticFunction.vonMangoldt) (n-u) else 0) =
        ∑ u ∈ range (n + 1), (if Even u then (ArithmeticFunction.vonMangoldt) u else 0) := by
      simpa using Finset.sum_range_reflect (fun u => if Even u then (ArithmeticFunction.vonMangoldt) u else 0) (n+1)
    unfold LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ
    calc
      _ ≤ ∑ u ∈ range (n + 1), Real.log n *
          ((if Even u then (ArithmeticFunction.vonMangoldt) u else 0) + (if Even (n-u) then (ArithmeticFunction.vonMangoldt) (n-u) else 0)) :=
        Finset.sum_le_sum hp
      _ = Real.log n * ((∑ u ∈ range (n + 1), if Even u then (ArithmeticFunction.vonMangoldt) u else 0) +
          (∑ u ∈ range (n + 1), if Even (n-u) then (ArithmeticFunction.vonMangoldt) (n-u) else 0)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 2 * (Real.log n) ^ 2 := by rw [href]; nlinarith
  classical
  refine ⟨2048, by norm_num, 1, ?_⟩
  intro X hX
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hXp : (0 : ℝ) < X := by linarith
  have hlog0 : 0 ≤ Real.log X := Real.log_nonneg hXr
  let s := Finset.Icc (0 : ℤ) X
  have hpt (n : ℤ) :
      (if 0 ≤ n ∧ n ≤ (X : ℤ) ∧
          n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ)) then
        (LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ n.toNat *
            Real.exp (-(n.toNat : ℝ) / X)) ^ 2 else 0) ≤ 4 * (Real.log X) ^ 4 := by
    split_ifs with hn
    · have hnat : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn.1
      have hle : n.toNat ≤ X := by exact_mod_cast (show (n.toNat : ℤ) ≤ X by simpa [hnat] using hn.2.1)
      have hodd : Odd n.toNat := by
        apply Nat.not_even_iff_odd.mp
        intro he
        apply hn.2.2
        exact Finset.mem_image.mpr ⟨n.toNat,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), he⟩, hnat⟩
      have hn1 : 1 ≤ n.toNat := hodd.pos
      have hln : 0 ≤ Real.log n.toNat := Real.log_nonneg (by exact_mod_cast hn1)
      have hlogs : Real.log n.toNat ≤ Real.log X :=
        Real.log_le_log (by exact_mod_cast (show 0 < n.toNat by omega)) (by exact_mod_cast hle)
      have hr0 := LeanLab.ExceptionalSet.PintzAlthofer2026Split.RΛ_nonneg n.toNat
      have hr : LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ n.toNat ≤ 2 * (Real.log X)^2 :=
        (odd727 n.toNat hodd).trans (by nlinarith)
      have hd : Real.exp (-(n.toNat : ℝ) / X) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hXp.le)
      have hval : LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ n.toNat *
          Real.exp (-(n.toNat : ℝ) / X) ≤ 2 * (Real.log X)^2 :=
        (mul_le_of_le_one_right hr0 hd).trans hr
      have hval0 : 0 ≤ LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ n.toNat *
          Real.exp (-(n.toNat : ℝ) / X) := mul_nonneg hr0 (Real.exp_pos _).le
      nlinarith [sq_nonneg (2 * (Real.log X)^2 -
        LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ n.toNat * Real.exp (-(n.toNat : ℝ) / X))]
    · positivity
  have hsupport : (∑' n : ℤ, if 0 ≤ n ∧ n ≤ (X : ℤ) ∧
          n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ)) then
        (LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ n.toNat *
            Real.exp (-(n.toNat : ℝ) / X)) ^ 2 else 0) =
      ∑ n ∈ s, if 0 ≤ n ∧ n ≤ (X : ℤ) ∧
          n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ)) then
        (LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ n.toNat *
            Real.exp (-(n.toNat : ℝ) / X)) ^ 2 else 0 := by
    apply tsum_eq_sum
    intro n hn
    split_ifs with hp
    · exact False.elim (hn (Finset.mem_Icc.mpr ⟨hp.1, hp.2.1⟩))
    · rfl
  have hcard : (s.card : ℝ) = X + 1 := by
    dsimp [s]
    rw [Int.card_Icc]
    norm_num
  have hlog : (Real.log X)^4 ≤ 256 * (X : ℝ) := by
    have hh := Real.log_le_rpow_div hXp.le (show (0 : ℝ) < 1/4 by norm_num)
    have hh' : Real.log X ≤ 4 * (X : ℝ)^(1/4 : ℝ) := by linarith
    have hp := pow_le_pow_left₀ hlog0 hh' 4
    have he : ((X : ℝ)^(1/4 : ℝ))^4 = X := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXp.le]
      norm_num
    nlinarith [he]
  rw [hsupport, Real.rpow_two]
  calc
    _ ≤ (s.card : ℝ) * (4 * (Real.log X)^4) := by
      simpa using Finset.sum_le_card_nsmul s _ _ (fun n _ => hpt n)
    _ = ((X : ℝ)+1) * (4 * (Real.log X)^4) := by rw [hcard]
    _ ≤ (2 * (X : ℝ)) * (4 * (256 * (X : ℝ))) := by gcongr <;> linarith
    _ = 2048 * (X : ℝ)^2 := by ring

/-- LEAF: the arc model at odd frequencies.  For odd `n ≤ X` the model coefficient is
`v_X(n) = Σ_{q ≤ √X} μ(q)² c_q(n)/φ(q)² ∫_{|β| ≤ √X/(qX)} e(-nβ)(X⁻¹ − 2πiβ)⁻² dβ`; for odd `q` the
terms `q` and `2q` have `c_{2q}(n) = -c_q(n)` and `φ(2q) = φ(q)`, so they cancel up to the
difference of the cut integrals at widths `1/(q√X)` and `1/(2q√X)`, of size `O(q√X)`, and the
unpaired odd `q ∈ (√X/2, √X]` contribute `n e^{-n/X} Σ μ(q)² c_q(n)/φ(q)²`.  The energy over the
odd `0 ≤ n ≤ X` is `≪ X^{5/2 + ε}`.  This is the Ramanujan sum bookkeeping at odd `n` the parent
leaf names.  MEDIUM: Ramanujan sum mean squares over `n ≤ X` and the cut arc integrals. -/
theorem leaf_ofw_short_model (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if 0 ≤ n ∧ n ≤ (X : ℤ) ∧
          n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ)) then
        ‖fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n‖ ^ 2
        else 0)
        ≤ C * (X : ℝ) ^ (5 / 2 + ε) := by
  sorry

/-- `‖a - b‖² ≤ 2‖a - c‖² + 2‖c - b‖²`, summed over the indices with `P n`. -/
private lemma tsum_sq_split (P : ℤ → Prop) [DecidablePred P] (a b c : ℤ → ℂ)
    (h1 : Summable (fun n => if P n then ‖a n - c n‖ ^ 2 else 0))
    (h2 : Summable (fun n => if P n then ‖c n - b n‖ ^ 2 else 0)) :
    (∑' n, if P n then ‖a n - b n‖ ^ 2 else 0) ≤
      2 * (∑' n, if P n then ‖a n - c n‖ ^ 2 else 0) +
        2 * (∑' n, if P n then ‖c n - b n‖ ^ 2 else 0) := by
  have hpt : ∀ n, (if P n then ‖a n - b n‖ ^ 2 else 0) ≤
      2 * (if P n then ‖a n - c n‖ ^ 2 else 0) + 2 * (if P n then ‖c n - b n‖ ^ 2 else 0) := by
    intro n
    split_ifs
    · have htri : ‖a n - b n‖ ≤ ‖a n - c n‖ + ‖c n - b n‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      have h0 : 0 ≤ ‖a n - b n‖ := norm_nonneg _
      nlinarith [sq_nonneg (‖a n - c n‖ - ‖c n - b n‖), norm_nonneg (a n - c n),
        norm_nonneg (c n - b n)]
    · simp
  have hs : Summable (fun n => 2 * (if P n then ‖a n - c n‖ ^ 2 else 0) +
      2 * (if P n then ‖c n - b n‖ ^ 2 else 0)) := (h1.mul_left 2).add (h2.mul_left 2)
  have hl : Summable (fun n => if P n then ‖a n - b n‖ ^ 2 else 0) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) hpt hs
  calc _ ≤ ∑' n, (2 * (if P n then ‖a n - c n‖ ^ 2 else 0) +
        2 * (if P n then ‖c n - b n‖ ^ 2 else 0)) := hl.tsum_le_tsum hpt hs
    _ = _ := by rw [(h1.mul_left 2).tsum_add (h2.mul_left 2), tsum_mul_left, tsum_mul_left]

/-- A family supported on a finite set of integers is summable. -/
private lemma summable_of_support_Icc (f : ℤ → ℝ) (lo hi : ℤ)
    (hf : ∀ n, ¬ (lo ≤ n ∧ n ≤ hi) → f n = 0) : Summable f :=
  summable_of_ne_finset_zero (s := Finset.Icc lo hi) (fun n hn => hf n (by
    simpa [Finset.mem_Icc] using hn))

/-- Assembly: the statement of `leaf_ofw_short` from the two short leaves. -/
theorem leaf_ofw_short_of_leaves (Θ : ℝ) (hΘ1 : 1 / 2 ≤ Θ) (hΘ2 : Θ < 3 / 4)
    (hZF : ZeroFreeBeyond Θ) (ε : ℝ) (hε : 0 < ε)
    (hsublinear : ε < 3 / 2 - 2 * Θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if 0 ≤ n ∧ n ≤ (X : ℤ) ∧
          n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ)) then
        ‖((LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ n.toNat *
            Real.exp (-(n.toNat : ℝ) / X) : ℝ) : ℂ) -
          fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n‖ ^ 2
        else 0)
        ≤ C * (X : ℝ) ^ (3 / 2 + 2 * Θ + ε) := by
  classical
  obtain ⟨C1, hC1, X1, h1⟩ := leaf_ofw_short_primes
  obtain ⟨C2, hC2, X2, h2⟩ := leaf_ofw_short_model ε hε
  refine ⟨2 * C1 + 2 * C2, by positivity, X1 + X2 + 1, ?_⟩
  intro X hX
  have hXpos : 0 < X := by omega
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hXpos
  let P : ℤ → Prop := fun n => 0 ≤ n ∧ n ≤ (X : ℤ) ∧
    n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ))
  let a : ℤ → ℂ := fun n => ((LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ n.toNat *
      Real.exp (-(n.toNat : ℝ) / X) : ℝ) : ℂ)
  let b : ℤ → ℂ := fun n => fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n
  let c : ℤ → ℂ := fun _ => 0
  have hsupp : ∀ (g : ℤ → ℝ) (n : ℤ), ¬ ((0 : ℤ) ≤ n ∧ n ≤ (X : ℤ)) →
      (if P n then g n else 0) = 0 := by
    intro g n hn
    exact if_neg (fun h => hn ⟨h.1, h.2.1⟩)
  have hs1 : Summable (fun n => if P n then ‖a n - c n‖ ^ 2 else 0) :=
    summable_of_support_Icc _ _ _ (hsupp _)
  have hs2 : Summable (fun n => if P n then ‖c n - b n‖ ^ 2 else 0) :=
    summable_of_support_Icc _ _ _ (hsupp _)
  have hmain := tsum_sq_split P a b c hs1 hs2
  have hac : (∑' n, if P n then ‖a n - c n‖ ^ 2 else 0) =
      ∑' n : ℤ, if 0 ≤ n ∧ n ≤ (X : ℤ) ∧
          n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ)) then
        (LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ n.toNat *
            Real.exp (-(n.toNat : ℝ) / X)) ^ 2
        else 0 := by
    refine tsum_congr fun n => ?_
    by_cases hn : P n
    · rw [if_pos hn, if_pos hn]
      simp only [a, c, sub_zero]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · rw [if_neg hn, if_neg hn]
  have hcb : (∑' n, if P n then ‖c n - b n‖ ^ 2 else 0) =
      ∑' n : ℤ, if 0 ≤ n ∧ n ≤ (X : ℤ) ∧
          n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ)) then
        ‖fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n‖ ^ 2
        else 0 := by
    refine tsum_congr fun n => ?_
    by_cases hn : P n
    · rw [if_pos hn, if_pos hn]
      simp only [b, c, zero_sub, norm_neg]
    · rw [if_neg hn, if_neg hn]
  have e1 := h1 X (by omega)
  have e2 := h2 X (by omega)
  rw [← hac] at e1
  rw [← hcb] at e2
  have hpow1 : (X : ℝ) ^ (2 : ℝ) ≤ (X : ℝ) ^ (3 / 2 + 2 * Θ + ε) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hpow2 : (X : ℝ) ^ (5 / 2 + ε) ≤ (X : ℝ) ^ (3 / 2 + 2 * Θ + ε) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  calc _ ≤ 2 * (∑' n, if P n then ‖a n - c n‖ ^ 2 else 0) +
        2 * (∑' n, if P n then ‖c n - b n‖ ^ 2 else 0) := hmain
    _ ≤ 2 * (C1 * (X : ℝ) ^ (2 : ℝ)) + 2 * (C2 * (X : ℝ) ^ (5 / 2 + ε)) :=
        add_le_add (mul_le_mul_of_nonneg_left e1 (by norm_num))
          (mul_le_mul_of_nonneg_left e2 (by norm_num))
    _ ≤ (2 * C1 + 2 * C2) * (X : ℝ) ^ (3 / 2 + 2 * Θ + ε) := by
        nlinarith [mul_le_mul_of_nonneg_left hpow1 hC1, mul_le_mul_of_nonneg_left hpow2 hC2]

end

end LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwShort

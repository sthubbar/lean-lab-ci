/-
Schoenfeld 1976, Math. Comp. 30, p. 340: the Brent range of the proof of Corollary 1,
`|π x - li x| ≤ 4613.5` for `5·10⁷ ≤ x ≤ 49·10⁸`.

Schoenfeld's display, with `p` the least prime exceeding `x`:
`|π x - li x| = {li x - π x} < [li x + 1/2] - π x + 1/2 ≤ [li p + 1/2] - {π p - 1} + 1/2 ≤ 4613.5`.
The cited steps are LEAF theorems with a class tag; the glue is proved.

AI wrote this Lean code, Claude, ROUTE BURST S63 burst-20261122, unit brent_range.
Binary Goldbach is OPEN.
-/
import LeanLab.BS2022GRH.PaperInputs148
import LeanLab.BS2022GRH.LiPV

namespace LeanLab.BS2022GRH.BrentRangeS63
open Real
open LeanLab.BS2022GRH.PaperInputs148

noncomputable section

/-- LEAF: Brent 1975 Table 1, as used by Schoenfeld 1976 p. 340. HARD.
For all primes `p < 50·10⁸`, `[li p + 1/2] - π p ≤ 4612`. -/
theorem brent_table : ∀ p : ℕ, p.Prime → p < 5 * 10 ^ 9 →
    ((⌊liPV p + 1 / 2⌋ : ℤ) : ℝ) - primeCount p ≤ 4612 := by
  sorry

/-- LEAF: Schoenfeld 1976 p. 340, "a consequence of Brent [3], [4]": `li x - π x > 0`
on the range `5·10⁷ ≤ x ≤ 49·10⁸`. HARD. -/
theorem li_gt_pi : ∀ x : ℝ, 5 * 10 ^ 7 ≤ x → x ≤ 49 * 10 ^ 8 →
    primeCount x < liPV x := by
  sorry

set_option maxRecDepth 1000000 in
/-- LEAF: Brent [3] prime gaps, used implicitly by Schoenfeld 1976 p. 340 so that the least
prime above `x ≤ 49·10⁸` lies below `50·10⁸`. EASY numerical: a prime in `(49·10⁸, 50·10⁸)`.
PROVED in S63 with the witness 4900000013 and the norm_num primality extension. -/
theorem prime_below_5e9 : ∃ q : ℕ, q.Prime ∧ 49 * 10 ^ 8 < q ∧ q < 5 * 10 ^ 9 :=
  ⟨4900000013, by norm_num, by norm_num, by norm_num⟩

/-- Monotonicity of the logarithmic integral on `[2, ∞)`, from `liPV_eq_add`
and positivity of `1 / log t` for `t > 1`. Proved. -/
theorem liPV_mono : ∀ a b : ℝ, 2 ≤ a → a ≤ b → liPV a ≤ liPV b := by
  intro a b ha hab
  have hii : ∀ u v : ℝ, 2 ≤ u → 2 ≤ v →
      IntervalIntegrable (fun t => 1 / log t) MeasureTheory.volume u v := by
    intro u v hu hv
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const
    · exact Real.continuousOn_log.mono (fun t ht => by
        rw [Set.mem_uIcc] at ht
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith)
    · intro t ht
      rw [Set.mem_uIcc] at ht
      have : (1 : ℝ) < t := by rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
      exact (Real.log_pos this).ne'
  rw [liPV_eq_add ha, liPV_eq_add (le_trans ha hab),
    ← intervalIntegral.integral_add_adjacent_intervals (hii 2 a le_rfl ha)
      (hii a b ha (le_trans ha hab))]
  have : 0 ≤ ∫ t in a..b, 1 / log t := by
    apply intervalIntegral.integral_nonneg hab
    intro t ht
    have : (1 : ℝ) < t := by linarith [ht.1]
    exact (one_div_pos.mpr (Real.log_pos this)).le
  linarith

/-- If `p` is the least prime exceeding `n`, then `π p = π n + 1`. -/
lemma card_least_prime (n p : ℕ) (hnp : n < p) (hp : p.Prime)
    (hmin : ∀ k, n < k → k < p → ¬ k.Prime) :
    ((Finset.range (p + 1)).filter (fun k => k.Prime)).card
      = ((Finset.range (n + 1)).filter (fun k => k.Prime)).card + 1 := by
  have h : (Finset.range (p + 1)).filter (fun k => k.Prime)
      = insert p ((Finset.range (n + 1)).filter (fun k => k.Prime)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨hk, hkp⟩
      by_cases hkn : k < n + 1
      · exact Or.inr ⟨hkn, hkp⟩
      · left
        by_contra hne
        exact hmin k (by omega) (by omega) hkp
    · rintro (rfl | ⟨hk, hkp⟩)
      · exact ⟨by omega, hp⟩
      · exact ⟨by omega, hkp⟩
  rw [h, Finset.card_insert_of_notMem]
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- Schoenfeld 1976 p. 340, the Brent range: glue from the leaves above. -/
theorem brent_range_glue : ∀ x : ℝ, 5 * 10 ^ 7 ≤ x → x ≤ 49 * 10 ^ 8 →
    |primeCount x - liPV x| ≤ 4613.5 := by
  classical
  intro x h1 h2
  set n := ⌊x⌋₊ with hn
  have hex : ∃ p, n < p ∧ p.Prime := by
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (n + 1)
    exact ⟨p, by omega, hp2⟩
  set p := Nat.find hex with hpdef
  have hpspec := Nat.find_spec hex
  have hmin : ∀ k, n < k → k < p → ¬ k.Prime := fun k hk hkp hpr =>
    Nat.find_min hex hkp ⟨hk, hpr⟩
  obtain ⟨q, hq, hq1, hq2⟩ := prime_below_5e9
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hnq : n < q := by
    have : (n : ℝ) ≤ x := Nat.floor_le hx0
    have : ((49 * 10 ^ 8 : ℕ) : ℝ) < q := by exact_mod_cast hq1
    push_cast at this
    exact_mod_cast (show (n : ℝ) < q by linarith)
  have hpq : p ≤ q := Nat.find_min' hex ⟨hnq, hq⟩
  have hp5 : p < 5 * 10 ^ 9 := lt_of_le_of_lt hpq hq2
  have hxp : x < (p : ℝ) := by
    have h3 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
    have h4 : n + 1 ≤ p := hpspec.1
    have : ((n + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast h4
    push_cast at this
    linarith
  have hmono := liPV_mono x p (by linarith) hxp.le
  have hpos := li_gt_pi x h1 h2
  have hbt := brent_table p hpspec.2 hp5
  have hcount : primeCount (p : ℝ) = primeCount x + 1 := by
    unfold primeCount
    rw [Nat.floor_natCast, card_least_prime n p hpspec.1 hpspec.2 hmin]
    push_cast; ring
  have hfl : liPV p + 1 / 2 < ((⌊liPV p + 1 / 2⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  rw [abs_sub_comm, abs_of_pos (by linarith)]
  rw [hcount] at hbt
  linarith

/-- `primeCount x` depends only on `⌊x⌋₊`. -/
lemma primeCount_eq_floor (x : ℝ) : primeCount x = primeCount (⌊x⌋₊ : ℝ) := by
  unfold primeCount
  rw [Nat.floor_natCast]

/-- Reduction of `li_gt_pi` from all reals in `[5·10⁷, 49·10⁸]` to primes `p ≤ 49·10⁸`:
since `primeCount` only jumps at primes and `liPV` is monotone on `[2, ∞)`, positivity of
`liPV p - primeCount p` at every prime `p ≤ 49·10⁸` implies `primeCount x < liPV x` on the
whole real interval. -/
theorem li_gt_pi_of_primes
    (h : ∀ p : ℕ, p.Prime → p ≤ 49 * 10 ^ 8 → primeCount p < liPV p) :
    ∀ x : ℝ, 5 * 10 ^ 7 ≤ x → x ≤ 49 * 10 ^ 8 → primeCount x < liPV x := by
  classical
  intro x h1 h2
  set n := ⌊x⌋₊ with hn
  have h2n : 2 ≤ n := by
    have : (2 : ℕ) ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
    exact this
  set S := (Finset.range (n + 1)).filter (fun k => k.Prime) with hSdef
  have hS : S.Nonempty := ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩⟩
  set p := S.max' hS with hpdef
  have hpS : p ∈ S := Finset.max'_mem S hS
  have hp_lt : p < n + 1 := (Finset.mem_filter.mp hpS).1 |> Finset.mem_range.mp
  have hp_prime : p.Prime := (Finset.mem_filter.mp hpS).2
  have hpn : p ≤ n := by omega
  have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hpx : (p : ℝ) ≤ x := le_trans (by exact_mod_cast hpn) hnx
  have hp_le : p ≤ 49 * 10 ^ 8 := by
    have h1' : (p : ℝ) ≤ ((49 * 10 ^ 8 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h1'
  have hEq : S = (Finset.range (p + 1)).filter (fun k => k.Prime) := by
    ext k
    simp only [hSdef, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hk, hkp⟩
      have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hkp⟩
      have hkle : k ≤ p := Finset.le_max' S k hkS
      exact ⟨by omega, hkp⟩
    · rintro ⟨hk, hkp⟩
      exact ⟨by omega, hkp⟩
  have hpc : primeCount x = primeCount (p : ℝ) := by
    unfold primeCount
    rw [Nat.floor_natCast, ← hn, ← hSdef, hEq]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
  have hmono : liPV (p : ℝ) ≤ liPV x := liPV_mono (p : ℝ) x hp2 hpx
  have hlt : primeCount (p : ℝ) < liPV (p : ℝ) := h p hp_prime hp_le
  linarith

/-- Elementary small-range case of `brent_table`: for every prime `p ≤ 3000`,
`⌊liPV p + 1/2⌋ - π p ≤ 4612`. Proved from `liPV p ≤ 2 + (p - 2) / log 2` and `0.69 < log 2`. -/
theorem brent_table_small : ∀ p : ℕ, p.Prime → p ≤ 3000 →
    ((⌊liPV p + 1 / 2⌋ : ℤ) : ℝ) - primeCount p ≤ 4612 := by
  intro p hp hp3000
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpR : (p : ℝ) ≤ 3000 := by exact_mod_cast hp3000
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hii : IntervalIntegrable (fun t => 1 / log t) MeasureTheory.volume (2 : ℝ) (p : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const
    · exact Real.continuousOn_log.mono (fun t ht => by
        rw [Set.uIcc_of_le hp2] at ht
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith [ht.1])
    · intro t ht
      rw [Set.uIcc_of_le hp2] at ht
      exact (Real.log_pos (by linarith [ht.1])).ne'
  have hint : (∫ t in (2 : ℝ)..(p : ℝ), 1 / log t) ≤ ((p : ℝ) - 2) * (100 / 69 : ℝ) := by
    have hmono := intervalIntegral.integral_mono_on hp2 hii
      (intervalIntegrable_const (c := (100 / 69 : ℝ)))
      (fun t ht => by
        have ht2 : (2 : ℝ) ≤ t := ht.1
        have hlt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht2
        have hlt0 : (69 / 100 : ℝ) < Real.log t := lt_of_lt_of_le hlog2 hlt
        calc 1 / Real.log t ≤ 1 / (69 / 100 : ℝ) :=
              one_div_le_one_div_of_le (by norm_num) hlt0.le
          _ = (100 / 69 : ℝ) := by norm_num)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hmono
  have hli : liPV (p : ℝ) ≤ 2 + ((p : ℝ) - 2) * (100 / 69 : ℝ) := by
    rw [liPV_eq_add hp2]
    linarith [liPV_two_le.2]
  have hfl : ((⌊liPV (p : ℝ) + 1 / 2⌋ : ℤ) : ℝ) ≤ liPV (p : ℝ) + 1 / 2 := Int.floor_le _
  have hpc0 : (0 : ℝ) ≤ primeCount (p : ℝ) := by
    unfold primeCount
    exact Nat.cast_nonneg _
  linarith

end

end LeanLab.BS2022GRH.BrentRangeS63

#print axioms LeanLab.BS2022GRH.BrentRangeS63.liPV_mono
#print axioms LeanLab.BS2022GRH.BrentRangeS63.card_least_prime
#print axioms LeanLab.BS2022GRH.BrentRangeS63.brent_range_glue
#print axioms LeanLab.BS2022GRH.BrentRangeS63.prime_below_5e9
#print axioms LeanLab.BS2022GRH.BrentRangeS63.primeCount_eq_floor
#print axioms LeanLab.BS2022GRH.BrentRangeS63.li_gt_pi_of_primes
#print axioms LeanLab.BS2022GRH.BrentRangeS63.brent_table_small

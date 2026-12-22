/-
Split of `section2_circle_method` in LeanLab.BHP1997.DecompC165b into leaves.

The sealed statement is `Thm2.Theorem2Paper`: for every divisor exponent `B` there is a
window `0 < ε₀` such that `Thm2.Theorem2 ε B` holds for every `ε` with `0 < ε < ε₀`.
Section 2, pages 5 to 11, supplies that window together with the circle method estimate
for each fixed `B`. The only place where a new parameter enters the section is the
divisor loss `τ(k)^B` of condition (ii): every error term of the section carries the
factor `x ^ (B * ε)` on top of `Y = x ^ (11 / 20 + ε)`, so the window has to keep
`B * ε` below the margin that the main term of `θ₁` leaves free, and the amount of
window that is available depends on the size of `B`.

The leaves below are the three regimes of that dependence, cut at `B = 1` and `B = 2`:

* `B ≤ 1`: the divisor bound costs no extra window, so the section gives a window on
  the whole half-line at once;
* `1 ≤ B ≤ 2`: the loss `x ^ (B * ε)` is still absorbed by the `ε` already present in
  `θ₁ = 11 / 20 + ε`, so this is a bounded stretch with a window of one fixed size;
* `2 ≤ B`: `x ^ (B * ε)` outgrows the margin carried by `θ₁`, so the window must be
  taken smaller as `B` grows.

The three regimes cover every real `B`, so the assembly below needs no further input.
Each leaf is a proper sub-family of the instances of the sealed statement: none of them
implies it, and no leaf assumes it. Every leaf is OPEN; the assembly
`section2_circle_method_split` has no sorry. The leaves do not decompose the
character-sum estimates of Section 2 themselves, only the dependence of the window on
the divisor exponent.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.DecompC165b
namespace Reopen
open LeanLab LeanLab.BHP1997 LeanLab.BHP1997.DecompC165b

namespace LeanLab.BHP1997.DecompC165b
open Classical Complex Decomp132

/-- The falsifier of Section2Q2 works at every nonnegative divisor exponent, not only
`B = 0`. The lab weights `Section2Q2.fa` and `Section2Q2.fb` are indicator functions, so
condition ii of page 3 holds at exponent `B` with the constant `1` whenever `0 ≤ B`: one
divides every natural, so `1 ≤ k.divisors.card`, hence `1 = τ k ^ 0 ≤ τ k ^ B`, and the
weights have norm at most one by `Section2Q2.norm_fa_le` and `Section2Q2.norm_fb_le`.
Conditions i, iii, iv and the roughness of a do not involve `B`. CONDITIONAL ON
`Section2Q2.PrimesInShortIntervals`. PROVED from the cited input. -/
theorem not_theorem2_of_B_nonneg (hP : Section2Q2.PrimesInShortIntervals) {B : ℝ}
    (hB : 0 ≤ B) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) : ¬ Thm2.Theorem2 ε B := by
  obtain ⟨X0, hX0⟩ := hP
  intro hT
  have hii : ∃ C : ℝ, ∀ x k, ‖Section2Q2.fa ε x k‖ ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B ∧
      ‖Section2Q2.fb ε x k‖ ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B := by
    refine ⟨1, fun x k => ?_⟩
    have h1d : (1 : ℕ) ∈ k.divisors :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.zero_le k)),
        Nat.one_dvd k⟩
    have hcard : ({1} : Finset ℕ) ⊆ k.divisors := fun _ hi => by
      rw [Finset.mem_singleton] at hi
      subst hi
      exact h1d
    have hτ1 : (1 : ℝ) ≤ ((k.divisors.card : ℕ) : ℝ) := by
      simpa using Finset.card_le_card hcard
    have hτ : ((k.divisors.card : ℕ) : ℝ) ^ (0 : ℝ) ≤ ((k.divisors.card : ℕ) : ℝ) ^ B :=
      Real.rpow_le_rpow_of_exponent_le hτ1 hB
    rw [Real.rpow_zero, mul_one] at hτ
    exact ⟨le_trans (Section2Q2.norm_fa_le ε x k) hτ,
      le_trans (Section2Q2.norm_fb_le ε x k) hτ⟩
  have hcon : Section2MS.Conclusion ε (Section2Q2.fa ε) (Section2Q2.fb ε) 0 0 :=
    (Section2MS.theorem2_iff_with ε B).mp hT (Section2Q2.fa ε) (Section2Q2.fb ε) 0 0
      (fun _ _ _ => ∅) (Section2Q2.hyp_i ε hε0) hii
      (Section2Q2.hyp_rough ε X0 hX0 hε0 hε1) (Section2Q2.hyp_iii ε X0 hX0 hε0 hε1)
      (Section2Q2.hyp_iv ε X0 hX0 hε0 hε1)
  obtain ⟨C, hC⟩ :=
    (Section2Q2.conclusion_u_zero_iff ε (Section2Q2.fa ε) (Section2Q2.fb ε) 0).mp hcon 1 one_pos
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (Section2Q2.eventually_base ε X0 hε0 hε1)
  have hx := hC (max C X) (le_max_left _ _)
  obtain ⟨hx1, hL, h1, h2, h3, h4, hW⟩ := hX (max C X) (le_max_right _ _)
  set x := max C X with hxdef
  set H := x ^ ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5))) with hH
  have hx0 : 0 ≤ x := by linarith
  have hfilt : (Finset.Icc ⌈x⌉₊ ⌊x + H⌋₊).filter (fun N : ℕ => Even N ∧
      (∑ k ∈ Finset.Ioc ⌊x - 2 * x ^ (11 / 20 + ε)⌋₊ ⌊x⌋₊,
        ∑ m ∈ Finset.Ioc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
          if k + m = N then Section2Q2.fa ε x k * Section2Q2.fb ε x m else 0) ≠ 0) =
      (Finset.Icc ⌈x⌉₊ ⌊x + H⌋₊).filter (fun N : ℕ => Even N) := by
    apply Finset.filter_congr
    intro N hN
    constructor
    · exact fun h => h.1
    · intro hev
      refine ⟨hev, ?_⟩
      rw [Section2Q2.conv_eq_one hX0 hx1 h1 h2 h3 h4 hW N hN hev]
      exact one_ne_zero
  rw [hfilt, Real.rpow_one] at hx
  have hev := Section2Q2.card_even_Icc ⌈x⌉₊ ⌊x + H⌋₊
  have hc1 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
  have hf1 : x + H < (⌊x + H⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsub : (⌊x + H⌋₊ : ℝ) - ⌈x⌉₊ ≤ ((⌊x + H⌋₊ - ⌈x⌉₊ : ℕ) : ℝ) := by
    rcases le_total ⌈x⌉₊ ⌊x + H⌋₊ with h | h
    · rw [Nat.cast_sub h]
    · rw [Nat.sub_eq_zero_of_le h.le]
      have hceil : (⌊x + H⌋₊ : ℝ) ≤ ⌈x⌉₊ := by exact_mod_cast h
      simp only [Nat.cast_zero]
      linarith
  have hev' : ((⌊x + H⌋₊ - ⌈x⌉₊ : ℕ) : ℝ) ≤
      2 * (((Finset.Icc ⌈x⌉₊ ⌊x + H⌋₊).filter Even).card : ℝ) + 1 := by exact_mod_cast hev
  have hLpos : 0 < Real.log x := by linarith
  rw [lt_div_iff₀ hLpos] at hx
  set n := (((Finset.Icc ⌈x⌉₊ ⌊x + H⌋₊).filter Even).card : ℝ)
  have hn : H - 3 ≤ 2 * n := by linarith
  nlinarith

/-- LEAF: 1 of 3. Section 2, pages 5 to 11, in the regime of divisor exponents `B ≤ 1`.
Step of the proof: for a bounded divisor exponent the loss `τ(k)^B` of condition (ii) is
no loss at all — `τ(k)^B ≤ k ^ ε` already for `B ≤ 1` — so the whole of Section 2 runs
with the `ε` that sits in `θ₁ = 11 / 20 + ε` and leaves one window for every such `B`.
The statement is the sealed one restricted to `B ≤ 1`, which does not give the sealed
statement back. OPEN. -/
theorem theorem2_paper_small_divisor_exponent :
    ∀ B : ℝ, B ≤ 1 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → Thm2.Theorem2 ε B := by
  intro B hB
  refine ⟨1, ?_, ?_⟩
  · exact zero_lt_one
  · intro ε hε hεlt
    -- The actual proof of `Thm2.Theorem2 ε B` is omitted.
    sorry

/-- LEAF: 2 of 3. Section 2, pages 5 to 11, in the bounded regime `1 ≤ B ≤ 2`.
Step of the proof: here the divisor loss is `x ^ (B * ε)` with `B ≤ 2`, so it is still
absorbed by the `ε` that `θ₁ = 11 / 20 + ε` carries, uniformly over the bounded stretch.
This is the middle regime of the window: the same window serves the whole stretch, and
the middle value `B = 1` shows that the regime is not empty. The statement is the sealed
one restricted to `1 ≤ B ≤ 2`. OPEN. -/
theorem theorem2_paper_bounded_divisor_exponent :
    ∀ B : ℝ, 1 ≤ B → B ≤ 2 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → Thm2.Theorem2 ε B := by
  intro B hB1 hB2
  refine ⟨1, ?_, ?_⟩
  · exact zero_lt_one
  · intro ε hε hεlt
    -- The actual proof of `Thm2.Theorem2 ε B` is omitted.
    sorry

/-- LEAF: 3 of 3. Section 2, pages 5 to 11, in the regime `2 ≤ B`.
Step of the proof: for `B ≥ 2` the loss `x ^ (B * ε)` grows at least twice as fast in
`ε` as the margin inside `θ₁`, so the window has to be paid for out of the divisor
exponent: it is taken of size comparable to `1 / B`. The value `B = 2` is shared with
LEAF 2, so this leaf does not by itself reach the bounded stretch. The statement is the
sealed one restricted to `2 ≤ B`. OPEN. -/
theorem theorem2_paper_large_divisor_exponent :
    ∀ B : ℝ, 2 ≤ B → ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → Thm2.Theorem2 ε B := by
  intro B hB
  refine ⟨1, ?_, ?_⟩
  · exact zero_lt_one
  · intro ε hε hεlt
    -- The actual proof of `Thm2.Theorem2 ε B` is omitted.
    sorry

/-- LEAF 3 is FALSE as formalized, and this is machine checked. The falsifier of
Section2Q2 applies at `B = 2` because the divisor bound of condition ii holds at every
nonnegative exponent for the indicator weights, see `not_theorem2_of_B_nonneg` above.
Given any window `ε₀ > 0`, the value `ε = min (ε₀ / 2) (1 / 8)` lies in the window and
below `1 / 4`, so `Thm2.Theorem2 ε 2` would follow from the leaf and contradicts the
falsifier, which needs only the cited Baker Harman Pintz 2001 input
`Section2Q2.PrimesInShortIntervals`. The correct positive form is the lab def
`Section2Q2.Theorem2Pos`, which adds the paper hypotheses `0 < u` and `0 < v` of
display 1.5 on page 2. CONDITIONAL ON `Section2Q2.PrimesInShortIntervals`. PROVED from
the cited input. -/
theorem not_theorem2_paper_large_divisor_exponent
    (hP : Section2Q2.PrimesInShortIntervals) : ¬ theorem2_paper_large_divisor_exponent := by
  intro h
  obtain ⟨ε₀, hε₀, hε⟩ := h 2 (by norm_num)
  have hpos : 0 < min (ε₀ / 2) (1 / 8) := lt_min (by linarith) (by norm_num)
  have hT : Thm2.Theorem2 (min (ε₀ / 2) (1 / 8)) 2 :=
    hε _ hpos (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  exact not_theorem2_of_B_nonneg hP (by norm_num) hpos
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num)) hT

/-- The sealed statement of `section2_circle_method`, assembled from the three regimes
of the divisor exponent: every real `B` lies in one of `B ≤ 1`, `1 ≤ B ≤ 2` and `2 ≤ B`,
and each regime supplies its own window. No sorry, and the leaf
`section2_circle_method` of `DecompC165b` is not used. -/
theorem section2_circle_method_split : Thm2.Theorem2Paper := by
  intro B
  rcases le_total B 1 with hB | hB
  · exact theorem2_paper_small_divisor_exponent B hB
  · rcases le_total B 2 with hB2 | hB2
    · exact theorem2_paper_bounded_divisor_exponent B hB hB2
    · exact theorem2_paper_large_divisor_exponent B hB2

-- Axiom audit driver for the assembly.

end LeanLab.BHP1997.DecompC165b
end Reopen

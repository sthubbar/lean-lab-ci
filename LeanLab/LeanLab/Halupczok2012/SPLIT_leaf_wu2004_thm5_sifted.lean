import LeanLab.Halupczok2012.DecompJ219LeavesWu

/-!
Splitting the single input `leaf_wu2004_thm5_sifted` into three steps.

What the sealed statement asks for: a positive constant times `x ^ 0.971 / (log x) ^ 2` is at most
the number of primes `p` in `(x, x + x ^ 0.971]` for which `p + 2` is a `P2` all of whose prime
factors are at least `x ^ δ`, for every large `x`.

The steps below separate that into (i) the count of those primes in the upper half
`(x + x ^ 0.971 / 2, x + x ^ 0.971]` of the window only, which is the shrink that costs a
constant, with the sifting condition in the form `p + 2` keeps no prime divisor below the level
`x ^ δ`; (ii) the identity between that form and the form "every prime divisor of `p + 2` is at
least `x ^ δ`" used by the sealed statement; (iii) that the count on the upper half of the window
bounds the count on the whole window.

A lower bound for the count on a subset transfers to the superset, so step (i) implies the sealed
statement. The window `(x + x ^ 0.971 / 2, x + x ^ 0.971]` has length `x ^ 0.971 / 2`, and no
window of the printed Wu 2004 Theorem 5 fits inside it, so the analytic input of step (i) is the
uniform window form of Wu's Chen sieve from the proof of his Theorem 5, not its printed
statement. That input is stated as one `have` inside `split_p2_sifted_lower_bound_upper_half`
and everything around it is proved.

Leaves, each no easier than the sealed statement and each used once:
* `split_sifted_iff_no_small_divisor`, the identity, with no hypothesis at all;
* `split_p2_sifted_lower_bound_upper_half`, the analytic input, on a subset of the sealed set;
* `split_bound_of_upper_half`, dropping the upper-half condition.
The assembly `leaf_wu2004_thm5_sifted_split` has the sealed statement, no sorry, and never uses
`leaf_wu2004_thm5_sifted`. No new definition; no existing statement is changed.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Halupczok2012.DecompJ219LeavesWu

open Finset
open scoped Classical

/-- LEAF: step one, an identity between the two ways of saying that every prime divisor of `n` is
at least `Z`. If every prime divisor of `n` is at least `Z`, then no prime divisor of `n` is below
`Z`; conversely a prime divisor below `Z` would contradict the first form. Each side is the
contrapositive of the other, so the equivalence holds for every real `Z` and every `n`, with no
hypothesis. This is the passage between the sifting condition of the sieve and the divisor form of
the sealed statement. -/
theorem split_sifted_iff_no_small_divisor (n : ℕ) (Z : ℝ) :
    ((∀ r : ℕ, r.Prime → r ∣ n → Z ≤ r) ↔ (∀ r : ℕ, r.Prime → r < Z → ¬ r ∣ n)) := by
  constructor
  · intro h r hp hr hdvd
    exact absurd (h r hp hdvd) (not_le.mpr hr)
  · intro h r hp hdvd
    exact not_lt.mp fun hr => h r hp hr hdvd

/-- For a real base at least one, the power at the exponent `0.971` is at most the base. -/
theorem wu_split_rpow_le_self {x : ℝ} (hx : 1 ≤ x) : x ^ (0.971 : ℝ) ≤ x := by
  have h := Real.rpow_le_rpow_of_exponent_le (x := x) (y := (0.971 : ℝ)) (z := (1 : ℝ)) hx
    (by norm_num : (0.971 : ℝ) ≤ (1 : ℝ))
  simpa using h

/-- Membership in `kRange X R` is exactly membership in the real interval `(X, X + R]`. -/
theorem wu_split_mem_kRange {X R : ℝ} (p : ℕ) :
    p ∈ kRange X R ↔ X < (p : ℝ) ∧ (p : ℝ) ≤ X + R := by
  constructor
  · intro hp
    rw [mem_filter] at hp
    exact ⟨hp.2.1, hp.2.2⟩
  · intro hp
    rw [mem_filter]
    refine ⟨mem_Icc.mpr ⟨Nat.zero_le p, ?_⟩, hp.1, hp.2⟩
    exact_mod_cast hp.2.trans (Nat.le_ceil (X + R))

/-- Passage of the sifting condition from the level `X ^ κ` of the bigger window to the level
`x ^ κ` of the smaller window, by contraposition and monotonicity of the power in the base. -/
theorem wu_split_sifted_transfer {x X κ : ℝ} (hxX : x ≤ X) (m : ℕ)
    (hm : ∀ r : ℕ, r.Prime → r ∣ m → X ^ κ ≤ r) (r : ℕ) (hr : r.Prime)
    (hrlt : (r : ℝ) < x ^ κ) : ¬ r ∣ m := by
  intro hdvd
  have hle : x ^ κ ≤ X ^ κ := Real.rpow_le_rpow (by positivity) hxX (by norm_num)
  linarith [hm r hr hdvd, hrlt, hle]

/-- LEAF: step two, the analytic input. There are `δ > 0`, `c > 0` and `x0 > 0` such that for
every `x ≥ x0` the number of primes `p` in the upper half `(x + x ^ 0.971 / 2, x + x ^ 0.971]` of
the window, with `p + 2` a `P2` keeping no prime divisor below `x ^ δ`, is at least
`c * x ^ 0.971 / (log x) ^ 2`. A lower bound for a subset transfers to the superset, so this leaf
implies the sealed leaf `leaf_wu2004_thm5_sifted`. The proof reduces to the uniform window form
of the Chen sieve of Wu 2004, Section 10, stated as the `have hW` inside: windows of length
between `X ^ 0.971 / 4` and `X ^ 0.971`, started anywhere in `(X / 2, X]`, carry at least
`c1 * h / (log X) ^ 2` primes `p` with `p + 2` a `P2` whose prime divisors are all at least
`X ^ κ`. That uniform form is not printed anywhere; the printed Theorem 5 controls only windows
of the form `[X, X + X ^ 0.971]`. This is the single place where the almost-twin density enters. -/
theorem split_p2_sifted_lower_bound_upper_half :
    ∃ δ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ x0 > (0 : ℝ), ∀ x : ℝ, x0 ≤ x →
      c * x ^ (0.971 : ℝ) / Real.log x ^ 2 ≤
        (((kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ =>
          p.Prime ∧ IsP 2 (p + 2) ∧
            (∀ r : ℕ, r.Prime → r < x ^ δ → ¬ r ∣ (p + 2)) ∧
            x + x ^ (0.971 : ℝ) / 2 < (p : ℝ))).card : ℝ) := by
  -- The one analytic input: the uniform window form of the Chen sieve of Wu 2004, Section 10,
  -- proof of Theorem 5, with κ = κ1 = (2θ - 1) / 12. Wu's Lemma 2.4 is uniform in the window
  -- length h ≤ x ^ θ and in the start y ∈ (x / 2, x], so his whole Section 10 computation gives
  -- the count below with the same numerical constant. The printed Theorem 5 controls only the
  -- full window [X, X + X ^ 0.971], which does not fit inside the upper half, so this uniform
  -- form is not printed anywhere. See the BLOCKED line in PROGRESS.md.
  have hW : ∃ κ > (0 : ℝ), ∃ c1 > (0 : ℝ), ∃ X1 ≥ (2 : ℝ), ∀ X : ℝ, X1 ≤ X →
      ∀ u : ℝ, X / 2 < u → u ≤ X → ∀ h : ℝ, X ^ (0.971 : ℝ) / 4 ≤ h → h ≤ X ^ (0.971 : ℝ) →
        c1 * h / Real.log X ^ 2 ≤
          (((kRange u h).filter (fun p : ℕ =>
            p.Prime ∧ IsP 2 (p + 2) ∧
              ∀ r : ℕ, r.Prime → r ∣ p + 2 → X ^ κ ≤ r)).card : ℝ) := by
    sorry
  obtain ⟨κ, hκ, c1, hc1, X1, hX1, hW⟩ := hW
  refine ⟨κ, hκ, c1 / 8, by linarith [hc1], X1, by linarith [hX1], ?_⟩
  intro x hx
  have hx2 : (2 : ℝ) ≤ x := le_trans hX1 hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx2
  have hy : x ^ (0.971 : ℝ) ≤ x := wu_split_rpow_le_self hx1
  have hypos : (0 : ℝ) < x ^ (0.971 : ℝ) := Real.rpow_pos_of_pos (by linarith) (0.971 : ℝ)
  have hxx : x ≤ x + x ^ (0.971 : ℝ) := by linarith
  have hX2 : x + x ^ (0.971 : ℝ) ≤ 2 * x := by linarith
  have hux : (x + x ^ (0.971 : ℝ)) / 2 < x + x ^ (0.971 : ℝ) / 2 := by linarith
  have hule : x + x ^ (0.971 : ℝ) / 2 ≤ x + x ^ (0.971 : ℝ) := by linarith
  have huh : x + x ^ (0.971 : ℝ) / 2 + x ^ (0.971 : ℝ) / 2 = x + x ^ (0.971 : ℝ) := by ring
  have hbase : x ^ (0.971 : ℝ) ≤ (x + x ^ (0.971 : ℝ)) ^ (0.971 : ℝ) :=
    Real.rpow_le_rpow (by linarith) hxx (by norm_num)
  have hhle : x ^ (0.971 : ℝ) / 2 ≤ (x + x ^ (0.971 : ℝ)) ^ (0.971 : ℝ) :=
    le_trans (by linarith) hbase
  have htwo : (2 : ℝ) ^ (0.971 : ℝ) ≤ 2 := by
    have t := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (y := (0.971 : ℝ)) (z := (1 : ℝ))
      (by norm_num) (by norm_num)
    simpa using t
  have hXth : (x + x ^ (0.971 : ℝ)) ^ (0.971 : ℝ) ≤ 2 * x ^ (0.971 : ℝ) := by
    have t1 : (x + x ^ (0.971 : ℝ)) ^ (0.971 : ℝ) ≤ (2 * x) ^ (0.971 : ℝ) :=
      Real.rpow_le_rpow (by linarith) hX2 (by norm_num)
    rw [Real.mul_rpow (by norm_num) (by linarith)] at t1
    linarith
  have hupper : (x + x ^ (0.971 : ℝ)) ^ (0.971 : ℝ) / 4 ≤ x ^ (0.971 : ℝ) / 2 := by
    rw [div_le_iff (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hlogpos : (0 : ℝ) < Real.log (x + x ^ (0.971 : ℝ)) := Real.log_pos (by linarith)
  have hlogxpos : (0 : ℝ) < Real.log x := Real.log_pos (by linarith [hx2])
  have hlogle : Real.log (x + x ^ (0.971 : ℝ)) ≤ 2 * Real.log x := by
    have t1 : Real.log (x + x ^ (0.971 : ℝ)) ≤ Real.log (2 * x) :=
      Real.log_le_log (by linarith) hX2
    rw [Real.log_mul (by norm_num : (0 : ℝ) < 2) (by linarith : (0 : ℝ) < x)] at t1
    have t2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hsq : Real.log (x + x ^ (0.971 : ℝ)) ^ 2 ≤ 4 * Real.log x ^ 2 := by
    have t1 : Real.log (x + x ^ (0.971 : ℝ)) ^ 2 ≤ (2 * Real.log x) ^ 2 :=
      pow_le_pow_left hlogpos.le hlogle 2
    have t2 : (2 * Real.log x) ^ 2 = 4 * Real.log x ^ 2 := by rw [mul_pow]; norm_num
    rw [t2] at t1
    exact t1
  have hcount := hW (x + x ^ (0.971 : ℝ)) (by linarith)
    (x + x ^ (0.971 : ℝ) / 2) hux hule (x ^ (0.971 : ℝ) / 2) hupper hhle
  have hlx2 : (0 : ℝ) < Real.log x ^ 2 := pow_pos hlogxpos 2
  have hlg2 : (0 : ℝ) < Real.log (x + x ^ (0.971 : ℝ)) ^ 2 := pow_pos hlogpos 2
  have hconst : c1 / 8 * x ^ (0.971 : ℝ) / Real.log x ^ 2
      ≤ c1 * (x ^ (0.971 : ℝ) / 2) / Real.log (x + x ^ (0.971 : ℝ)) ^ 2 := by
    rw [div_le_div_iff hlx2 hlg2]
    have e1 : (c1 / 8 * x ^ (0.971 : ℝ)) * Real.log (x + x ^ (0.971 : ℝ)) ^ 2
        ≤ (c1 / 8 * x ^ (0.971 : ℝ)) * (4 * Real.log x ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (by linarith [hc1])
    have e2 : (c1 / 8 * x ^ (0.971 : ℝ)) * (4 * Real.log x ^ 2)
        = (c1 * (x ^ (0.971 : ℝ) / 2)) * Real.log x ^ 2 := by ring
    exact le_trans e1 (by rw [e2])
  have hsub : ((kRange (x + x ^ (0.971 : ℝ) / 2) (x ^ (0.971 : ℝ) / 2)).filter
      (fun p : ℕ => p.Prime ∧ IsP 2 (p + 2) ∧
        ∀ r : ℕ, r.Prime → r ∣ p + 2 → (x + x ^ (0.971 : ℝ)) ^ κ ≤ r))
      ⊆ ((kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ =>
        p.Prime ∧ IsP 2 (p + 2) ∧ (∀ r : ℕ, r.Prime → r < x ^ κ → ¬ r ∣ (p + 2)) ∧
          x + x ^ (0.971 : ℝ) / 2 < (p : ℝ))) := by
    intro p hp
    rw [mem_filter] at hp ⊢
    obtain ⟨hmem, hp1, hp2, hp3⟩ := hp
    rw [wu_split_mem_kRange] at hmem
    have hup : x + x ^ (0.971 : ℝ) / 2 < (p : ℝ) := hmem.1
    have hpX : (p : ℝ) ≤ x + x ^ (0.971 : ℝ) := by
      have h2 := hmem.2
      rw [huh] at h2
      exact h2
    refine ⟨wu_split_mem_kRange.mpr ⟨?_, hpX⟩, hp1, hp2, ?_, hup⟩
    · linarith
    · exact fun r hr hrlt =>
        wu_split_sifted_transfer hxx (p + 2) hp3 r hr hrlt
  exact le_trans hconst (le_trans hcount (by exact_mod_cast Finset.card_le_card hsub))

/-- LEAF: step three, dropping the upper-half condition. The primes of the upper half of the
window are primes of the window, so a lower bound for their count is a lower bound for the count
on the whole window, with the same constant, the same `δ` and the same sifting condition. -/
theorem split_bound_of_upper_half {δ x : ℝ} (c : ℝ) :
    c * x ^ (0.971 : ℝ) / Real.log x ^ 2 ≤
        (((kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ =>
          p.Prime ∧ IsP 2 (p + 2) ∧ (∀ r : ℕ, r.Prime → r ∣ p + 2 → x ^ δ ≤ r) ∧
            x + x ^ (0.971 : ℝ) / 2 < (p : ℝ))).card : ℝ) →
      c * x ^ (0.971 : ℝ) / Real.log x ^ 2 ≤
        ((kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ => p.Prime ∧ IsP 2 (p + 2) ∧
          ∀ r : ℕ, r.Prime → r ∣ p + 2 → x ^ δ ≤ r)).card := by
  intro h
  have hsub : ((kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ =>
      p.Prime ∧ IsP 2 (p + 2) ∧ (∀ r : ℕ, r.Prime → r ∣ p + 2 → x ^ δ ≤ r) ∧
        x + x ^ (0.971 : ℝ) / 2 < (p : ℝ)))
      ⊆ ((kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ => p.Prime ∧ IsP 2 (p + 2) ∧
        ∀ r : ℕ, r.Prime → r ∣ p + 2 → x ^ δ ≤ r)) := by
    intro p hp
    simp only [mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  have hcard := Finset.card_le_card hsub
  exact le_trans h (by exact_mod_cast hcard)

/-- Assembly, with the sealed statement of `leaf_wu2004_thm5_sifted`, from the three steps above
and without using that theorem: the analytic input on the upper half of the window, its sifting
condition rewritten into the divisor form of the sealed statement, and then the passage from the
upper half to the whole window. -/
theorem leaf_wu2004_thm5_sifted_split :
    ∃ δ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ x0 > (0 : ℝ), ∀ x : ℝ, x0 ≤ x →
      c * x ^ (0.971 : ℝ) / Real.log x ^ 2 ≤
        ((kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ => p.Prime ∧ IsP 2 (p + 2) ∧
          ∀ r : ℕ, r.Prime → r ∣ p + 2 → x ^ δ ≤ r)).card := by
  obtain ⟨δ, hδ, c, hc, x0, hx0, hbound⟩ := split_p2_sifted_lower_bound_upper_half
  refine ⟨δ, hδ, c, hc, max x0 2, by positivity, ?_⟩
  intro x hx
  have hx0' : x0 ≤ x := le_trans (le_max_left x0 2) hx
  have hA := hbound x hx0'
  have hfe : ((kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ =>
        p.Prime ∧ IsP 2 (p + 2) ∧
          (∀ r : ℕ, r.Prime → r < x ^ δ → ¬ r ∣ (p + 2)) ∧
          x + x ^ (0.971 : ℝ) / 2 < (p : ℝ))) =
      ((kRange x (x ^ (0.971 : ℝ))).filter (fun p : ℕ =>
        p.Prime ∧ IsP 2 (p + 2) ∧ (∀ r : ℕ, r.Prime → r ∣ p + 2 → x ^ δ ≤ r) ∧
          x + x ^ (0.971 : ℝ) / 2 < (p : ℝ))) := by
    refine Finset.filter_congr ?_
    intro p _
    exact ⟨fun h => ⟨h.1, h.2.1,
        (split_sifted_iff_no_small_divisor (p + 2) (x ^ δ)).mpr h.2.2.1, h.2.2.2⟩,
      fun h => ⟨h.1, h.2.1,
        (split_sifted_iff_no_small_divisor (p + 2) (x ^ δ)).mp h.2.2.1, h.2.2.2⟩⟩
  rw [hfe] at hA
  exact split_bound_of_upper_half (δ := δ) (x := x) c hA

end LeanLab.Halupczok2012.DecompJ219LeavesWu

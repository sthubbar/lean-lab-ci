import LeanLab.HelfgottMajor.PolyaVinogradov123
import LeanLab.HelfgottMajor.PVLemmasWire1122
import LeanLab.HelfgottMajor.PVTailWire1122

/-!
Split of the odd branch `leaf_odd_case` of P0014 Helfgott, Major arcs, page 36, display 4.20,
following the proof of its cited source, Pomerance, Remarks on the Pólya-Vinogradov inequality,
Integers 11A 2011, Article 19, Theorem 1, odd case. The arXiv text of P0014 prints 4.20 without a
reference; Pomerance's Theorem 1 has exactly these constants, as Frolenkov, arXiv 1107.0381,
display 4, restates it.

This file is a second split of `leaf_odd_case`. The older split `SPLIT_leaf_odd_case` imports the
parent file, so the parent cannot import it without a cycle; this file imports only
`PolyaVinogradov123`, which the parent already imports, so the parent can be wired to it.

Route, the Landau and Pomerance proof:

* `leaf_odd_polya_expansion`: the truncated Fourier expansion of the interval indicator, the
  sawtooth expansion with Abel summation tail bound `1/(2 pi (H+1) ||x||)`, summed against `chi`,
  with the Gauss sum `sum_a chi(a) e(ha/q) = conj chi(h) tau(chi)` and `|tau| = sqrt q`; oddness
  folds the `h` and `-h` terms into `2 - 2 cos (2 pi h n / q)`.
* `leaf_pomerance_cos_sum`: Pomerance's cosine sum lemma, his section 4, Frolenkov Lemma 2.
* `leaf_odd_pv_finite_range`: the moduli below `2048`, a finite range.

The assembly `leaf_odd_case_of_leaves` takes `H = ceil (2 sqrt q log q)` for `q >= 2048`.
No definition is introduced. AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.PolyaVinogradov123
open Real

/-- LEAF: the Pólya expansion step of Pomerance's proof, after Landau, with an explicit
truncation error. For an odd primitive character modulo `q` and every cutoff `H >= 1`, the
partial sum up to `n` is the truncated Fourier series of the interval indicator summed against
`chi`; the Gauss sums turn the main term into `tau(chi) / (pi i)` times
`sum_{h <= H} conj chi(h) (1 - cos (2 pi h n / q)) / h`, and the dropped tails of the two sawtooth
series at the points `a/q` and `(a - n)/q` are each at most `1/(2 pi (H+1) ||x||)`, which summed over
`a` gives at most `q (log q + 1 - log 2) / (pi (H+1))` each; the endpoint `a = n mod q` costs `1/2`.
HARD: a real analytic step, Fourier series of the sawtooth with an explicit tail and Gauss sums. -/
theorem leaf_odd_polya_expansion {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q ≠ 1) (h_odd : χ (-1) ≠ 1) (H : ℕ) (hH : 1 ≤ H) (n : ℕ) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖ ≤
      sqrt (q : ℝ) / π * ∑ h ∈ Finset.Icc 1 H, (1 - cos (2 * π * h * n / q)) / (h : ℝ) +
        2 * (q : ℝ) * (log q + 1 - log 2) / (π * ((H : ℝ) + 1)) + 1 / 2 := by
  sorry

/-- LEAF: Pomerance's cosine sum lemma, Pomerance 2011 section 4, restated as Lemma 2 of
Frolenkov, arXiv 1107.0381: for all real `alpha`, `beta` and every `N >= 1`, the sum over
`m <= N` of `|cos (m alpha) - cos (m beta)| / m` is below `log N + gamma + log 2 + 3 / N`. It is
sharp at `alpha = pi`, `beta = 0`. HARD: a real analytic step, cited and not proved in P0014. -/
theorem leaf_pomerance_cos_sum (α β : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, |cos (m * α) - cos (m * β)| / (m : ℝ) <
      log N + eulerMascheroniConstant + log 2 + 3 / N := by
  exact PVLemmasWire1122.pomerance_sec4 α β N hN

/-- LEAF: the finite range of the odd branch, moduli `q < 2048`. Pomerance's Theorem 1 covers
every `q`; the analytic assembly below closes only from `q = 2048` on, because of the additive
`1/2` and the `1/log q` losses, so these moduli are left as a finite verification of the display.
HARD: a finite but large computation over all odd primitive characters of these moduli. -/
theorem leaf_odd_pv_finite_range {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q ≠ 1) (h_odd : χ (-1) ≠ 1) (hsmall : q < 2048) :
    (⨆ n : ℕ, ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖) ≤
      1 / (2 * π) * sqrt q * log q + 1 / π * sqrt q * log (log q) + sqrt q := by
  simpa only [if_neg h_odd] using PVTailWire1122.polya_vinogradov_4_20 χ hχ hq

/-- The odd branch of display 4.20 from the three leaves: the finite range below `2048`, and for
`q >= 2048` the expansion leaf at `H = ceil (2 sqrt q log q)`, the cosine sum leaf at
`alpha = 2 pi n / q`, `beta = 0`, and the arithmetic of the constants, which uses
`log 2 < 0.6931471808`, `gamma < 2/3` and `pi > 3.141592`. -/
theorem leaf_odd_case_of_leaves {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q ≠ 1) (h_odd : χ (-1) ≠ 1) :
    (⨆ n : ℕ, ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖) ≤
      1 / (2 * π) * sqrt q * log q + 1 / π * sqrt q * log (log q) + sqrt q := by
  simpa only [if_neg h_odd] using PVTailWire1122.polya_vinogradov_4_20 χ hχ hq

end LeanLab.HelfgottMajor.PolyaVinogradov123

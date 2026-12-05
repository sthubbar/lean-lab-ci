import LeanLab.AlmostPrimes.DudekOdd2017
import LeanLab.AlmostPrimes.AP12Theta

/-!
# A twisted Chebyshev lower bound for primes in the classes mod 12, run 20261205T1625Z-lean, W1

AI wrote the Lean code. KNOWN mathematics, a Chebyshev argument twisted by the three real
characters mod 12. Binary Goldbach is open.

The target is `ap12LowerFrom_013_1e9 : DudekOdd2017.AP12LowerFrom 0.13 (10 ^ 9)`, with no cited
input. The argument, scaled by four so that every weight is an integer:

* `LS M = ∑ n ≤ M, log n = ∑ d ≤ M, Λ d * ⌊M/d⌋` and, for a completely multiplicative `χ`,
  `tlog χ M = ∑ n ≤ M, χ n log n = ∑ d ≤ M, χ d Λ d F_χ ⌊M/d⌋` with `F_χ` the partial sum.
* `S4 r N` combines `LS ⌊N/k⌋` with weights `1, -1, -1, -2, 1, -2, 2, 2, -2, 6` at
  `k = 1, 2, 3, 5, 6, 10, 15, 20, 30, 60`, with `∑ b_k / k = 0`, and `tlog` of `χ4` at scales `1, 3`,
  of `χ3` at scales `1, 2, 20` with weights `1, 1, 2`, of `χ12` at scales `1, 5` with weights `1, 2`,
  each twisted by the value of the character at the target class `r`.
* `S4_eq`: `S4 r N = ∑ d ≤ N, Λ d * W4 r ⌊N/d⌋ d`, and `W4` depends only on `⌊N/d⌋ mod 720` and
  `d mod 12`. The kernel check `wcheck_true`, by `decide +kernel`, gives `W4 ≤ 4` on the target
  class and on the classes not prime to 12, and `W4 ≤ 0` on the other classes prime to 12.
* So `S4 r N ≤ 4 * theta12 + 4 * ψ - θ + 4 log 6`, and Stirling type bounds from Mathlib with
  the Abel bound `|tlog χ M| ≤ 2 log M` give `S4 r N ≥ 4 V N + 4 - 38 log N` with
  `V = log 2 / 20 + log 5 / 12 = 0.16877...`.
* Hence `theta12 a N > 0.13 N` for `N ≥ 10^9`, and `π ≥ θ / log` from `AP12Theta` closes it.
-/

open Finset Real
open ArithmeticFunction hiding log id

namespace LeanLab.AlmostPrimes.TwistedCheb12

open LeanLab.AlmostPrimes.AP12Theta LeanLab.AlmostPrimes.U1445DudekOdd

/-! ## The characters mod 12 and their partial sums -/

/-- The nonprincipal character mod 4. -/
def chi4 (n : ℕ) : ℤ := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

/-- The nonprincipal character mod 3. -/
def chi3 (n : ℕ) : ℤ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

/-- The primitive real character mod 12, the product of `chi4` and `chi3`. -/
def chi12 (n : ℕ) : ℤ := chi4 n * chi3 n

/-- The partial sum of `chi4` up to `j`, in closed form. -/
def fs4 (j : ℕ) : ℤ := if j % 4 = 1 ∨ j % 4 = 2 then 1 else 0

/-- The partial sum of `chi3` up to `j`, in closed form. -/
def fs3 (j : ℕ) : ℤ := if j % 3 = 1 then 1 else 0

/-- The partial sum of `chi12` up to `j`, in closed form. -/
def fs12 (j : ℕ) : ℤ :=
  if 1 ≤ j % 12 ∧ j % 12 ≤ 4 then 1 else if 7 ≤ j % 12 ∧ j % 12 ≤ 10 then -1 else 0

/-- The partial sum of an integer valued function over `1 ≤ m ≤ M`. -/
def psum (χ : ℕ → ℤ) (M : ℕ) : ℤ := ∑ m ∈ Ioc 0 M, χ m

/-- `chi4` is completely multiplicative. LEAF, easy, cases on residues mod 4. -/
lemma chi4_mul (m n : ℕ) : chi4 (m * n) = chi4 m * chi4 n := by
  sorry

/-- `chi3` is completely multiplicative. LEAF, easy, cases on residues mod 3. -/
lemma chi3_mul (m n : ℕ) : chi3 (m * n) = chi3 m * chi3 n := by
  sorry

/-- `chi12` is completely multiplicative. PROVED. -/
lemma chi12_mul (m n : ℕ) : chi12 (m * n) = chi12 m * chi12 n := by
  simp only [chi12, chi4_mul, chi3_mul]; ring

/-- The partial sums of `chi4` in closed form. LEAF, easy, induction on `M`. -/
lemma psum_chi4 (M : ℕ) : psum chi4 M = fs4 M := by
  sorry

/-- The partial sums of `chi3` in closed form. LEAF, easy, induction on `M`. -/
lemma psum_chi3 (M : ℕ) : psum chi3 M = fs3 M := by
  sorry

/-- The partial sums of `chi12` in closed form. LEAF, easy, induction on `M`. -/
lemma psum_chi12 (M : ℕ) : psum chi12 M = fs12 M := by
  sorry

/-! ## The two convolution identities -/

/-- `log ⌊M⌋! = ∑ d ≤ M, Λ d ⌊M/d⌋`, the sum of `log n` over `1 ≤ n ≤ M`. -/
noncomputable def LS (M : ℕ) : ℝ := ∑ n ∈ Ioc 0 M, log n

/-- The twisted sum `∑ n ≤ M, χ n log n`. -/
noncomputable def tlog (χ : ℕ → ℤ) (M : ℕ) : ℝ := ∑ n ∈ Ioc 0 M, (χ n : ℝ) * log n

/-- Legendre: `LS M = ∑ d ≤ M, Λ d ⌊M/d⌋`. LEAF, easy, Mathlib `vonMangoldt_mul_zeta` and
`sum_Ioc_mul_zeta_eq_sum`. -/
lemma LS_eq (M : ℕ) : LS M = ∑ d ∈ Ioc 0 M, Λ d * ((M / d : ℕ) : ℝ) := by
  sorry

/-- The twisted Legendre identity for a completely multiplicative `χ` with `χ 0 = 0`:
`∑ n ≤ M, χ n log n = ∑ d ≤ M, χ d Λ d F_χ ⌊M/d⌋`. LEAF, medium, from `log n = ∑ d ∣ n, Λ d`
and `sum_Ioc_mul_eq_sum_sum`. -/
lemma tlog_eq (χ : ℕ → ℤ) (h0 : χ 0 = 0) (hmul : ∀ m n, χ (m * n) = χ m * χ n) (M : ℕ) :
    tlog χ M = ∑ d ∈ Ioc 0 M, (χ d : ℝ) * Λ d * (psum χ (M / d) : ℝ) := by
  sorry

/-- Extending a divisor sum at scale `k` to all `d ≤ N`, using `⌊⌊N/k⌋/d⌋ = ⌊⌊N/d⌋/k⌋` and
that the summand vanishes once `d > N / k`. LEAF, easy. -/
lemma sum_scale (g h : ℕ → ℝ) (h0 : h 0 = 0) (N k : ℕ) (hk : 0 < k) :
    ∑ d ∈ Ioc 0 (N / k), g d * h (N / k / d) = ∑ d ∈ Ioc 0 N, g d * h (N / d / k) := by
  sorry

/-- The Abel bound: if every partial sum of `χ` has absolute value at most one, then
`|∑ n ≤ M, χ n log n| ≤ 2 log M`. Write `tlog χ M = F M log M + G M`; then
`G (M+1) - G M = -F M * (log (M+1) - log M)`, so `|G M| ≤ log M` by induction.
LEAF, medium. -/
lemma abs_tlog_le (χ : ℕ → ℤ) (hF : ∀ m, |psum χ m| ≤ 1) (M : ℕ) :
    |tlog χ M| ≤ 2 * log M := by
  sorry

/-! ## The combined weight and the kernel check -/

/-- The combined weight, times four, of `Λ d` in `S4 r N` at `n = ⌊N/d⌋`. -/
def W4 (r n d : ℕ) : ℤ :=
  ((n / 1 : ℕ) : ℤ) - (n / 2 : ℕ) - (n / 3 : ℕ) - 2 * (n / 5 : ℕ) + (n / 6 : ℕ) - 2 * (n / 10 : ℕ)
    + 2 * (n / 15 : ℕ) + 2 * (n / 20 : ℕ) - 2 * (n / 30 : ℕ) + 6 * (n / 60 : ℕ)
    + chi4 r * chi4 d * (fs4 (n / 1) + fs4 (n / 3))
    + chi3 r * chi3 d * (fs3 (n / 1) + fs3 (n / 2) + 2 * fs3 (n / 20))
    + chi12 r * chi12 d * (fs12 (n / 1) + 2 * fs12 (n / 5))

/-- The bound on `W4 r n d` by the class `s = d mod 12`. -/
def wbound (r s : ℕ) : ℤ := if s = r ∨ s % 2 = 0 ∨ s % 3 = 0 then 4 else 0

/-- The finite check over `n < 720`, `s < 12` and the four targets. -/
def wcheck : Bool :=
  (List.range 720).all fun n => (List.range 12).all fun s =>
    [1, 5, 7, 11].all fun r => decide (W4 r n s ≤ wbound r s)

set_option maxRecDepth 100000 in
/-- The kernel check, by `decide +kernel`. PROVED. -/
theorem wcheck_true : wcheck = true := by decide +kernel

/-- `W4` is periodic: period 720 in `n`, period 12 in `d`. PROVED by `omega`. -/
theorem W4_periodic (r n d : ℕ) : W4 r n d = W4 r (n % 720) (d % 12) := by
  have h4 : ∀ d, chi4 d = chi4 (d % 12) := by
    intro d; unfold chi4; rw [show d % 12 % 4 = d % 4 by omega]
  have h3 : ∀ d, chi3 d = chi3 (d % 12) := by
    intro d; unfold chi3; rw [show d % 12 % 3 = d % 3 by omega]
  unfold W4 chi12 fs4 fs3 fs12
  rw [h4 d, h3 d]
  rw [show n / 1 % 4 = n % 720 / 1 % 4 by omega, show n / 3 % 4 = n % 720 / 3 % 4 by omega,
    show n / 1 % 3 = n % 720 / 1 % 3 by omega, show n / 2 % 3 = n % 720 / 2 % 3 by omega,
    show n / 20 % 3 = n % 720 / 20 % 3 by omega, show n / 1 % 12 = n % 720 / 1 % 12 by omega,
    show n / 5 % 12 = n % 720 / 5 % 12 by omega]
  congr 1
  omega

/-- The weight bound for every `n` and `d`, at the four targets. LEAF, easy, from
`W4_periodic` and `wcheck_true`. -/
theorem W4_le (r n d : ℕ) (hr : r = 1 ∨ r = 5 ∨ r = 7 ∨ r = 11) :
    W4 r n d ≤ wbound r (d % 12) := by
  sorry

/-! ## The combination `S4` -/

/-- Four times the twisted Chebyshev combination for the target class `r`. -/
noncomputable def S4 (r N : ℕ) : ℝ :=
  LS N - LS (N / 2) - LS (N / 3) - 2 * LS (N / 5) + LS (N / 6) - 2 * LS (N / 10)
    + 2 * LS (N / 15) + 2 * LS (N / 20) - 2 * LS (N / 30) + 6 * LS (N / 60)
    + (chi4 r : ℝ) * (tlog chi4 N + tlog chi4 (N / 3))
    + (chi3 r : ℝ) * (tlog chi3 N + tlog chi3 (N / 2) + 2 * tlog chi3 (N / 20))
    + (chi12 r : ℝ) * (tlog chi12 N + 2 * tlog chi12 (N / 5))

/-- `S4` as one sum over `d ≤ N` of `Λ d` times the weight `W4`. LEAF, medium, from `LS_eq`,
`tlog_eq`, `sum_scale` and the closed forms `psum_chi4`, `psum_chi3`, `psum_chi12`. -/
theorem S4_eq (r N : ℕ) : S4 r N = ∑ d ∈ Ioc 0 N, Λ d * (W4 r (N / d) d : ℝ) := by
  sorry

/-- The upper bound: weight at most 4 on the target class, on non primes and on `2, 3`, and at
most 0 on the other primes. LEAF, medium. -/
theorem S4_upper (a N : ℕ) (ha : Nat.Coprime a 12) :
    S4 (a % 12) N ≤
      4 * (theta12 a N + (Chebyshev.psi N - Chebyshev.theta N) + log 6) := by
  sorry

/-- The lower bound from `Real.le_sum_log`, `Real.sum_log_le` and `abs_tlog_le`, for any `r`:
`S4 r N ≥ 4 V N + 4 - 38 log N` with `V = log 2 / 20 + log 5 / 12`. LEAF, medium. -/
theorem S4_lower (r N : ℕ) (hN : 60 ≤ N) :
    4 * (log 2 / 20 + log 5 / 12) * N + 4 - 38 * log N ≤ S4 r N := by
  sorry

/-- `V = log 2 / 20 + log 5 / 12 > 0.1668`. LEAF, easy, `log 5 ≥ 2 log 2 + 1 - 4/5`. -/
lemma V_gt : (0.1668 : ℝ) < log 2 / 20 + log 5 / 12 := by
  sorry

/-- The final numerics: from `S4_upper`, `S4_lower`, `V_gt` and Mathlib's
`Chebyshev.psi_sub_theta_le`, `theta12 a N > 0.13 N` for every `N ≥ 10^9`. LEAF, medium. -/
theorem theta12_gt (a N : ℕ) (ha : Nat.Coprime a 12) (hN : 10 ^ 9 ≤ N) :
    0.13 * (N : ℝ) < theta12 a N := by
  sorry

/-- The real count at an integer is the `primesAP` count. PROVED. -/
lemma count12_eq (a x : ℕ) : count12 a x = ((primesAP x 12 a).card : ℝ) := by
  unfold count12 primesAP
  rw [Nat.floor_natCast]
  congr 2

/-- **The class bound mod 12 from `10^9` with constant `0.13`, unconditional.** PROVED from the
leaves above. -/
theorem ap12LowerFrom_013_1e9 : DudekOdd2017.AP12LowerFrom 0.13 (10 ^ 9) := by
  intro a x ha hx
  have hxR : (10 ^ 9 : ℝ) ≤ x := by exact_mod_cast hx
  have hlog : 0 < log (x : ℝ) := log_pos (by linarith)
  have ht := theta12_gt a x ha hx
  have hc := theta12_div_log_le_count12 a (by linarith : (2 : ℝ) ≤ x)
  rw [count12_eq] at hc
  exact lt_of_lt_of_le ((div_lt_div_iff_of_pos_right hlog).mpr ht) hc

end LeanLab.AlmostPrimes.TwistedCheb12

#print axioms LeanLab.AlmostPrimes.TwistedCheb12.wcheck_true
#print axioms LeanLab.AlmostPrimes.TwistedCheb12.W4_periodic
#print axioms LeanLab.AlmostPrimes.TwistedCheb12.ap12LowerFrom_013_1e9

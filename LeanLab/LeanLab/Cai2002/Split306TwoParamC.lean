/-
Split306TwoParamC: the LEAF leaf306_stieltjes_tp of Split306TwoParamA.lean split along the cases
of the proof of BJS Lemma 11, pages 11 to 13, ROUTE BURST S4 burst-20261208, units S4-01 and S4-02.
Bordignon, Johnston and Starichkova, arXiv 2207.09452v6, papers/P0009.pdf; Lemma 2.7 of the
journal version, papers/P0009-journal.pdf, pages 2508 to 2511; Nathanson Theorem 9.5.
For s at least 3 the paper proves display 34, the Stieltjes bound
  T_n(D, z) / V(z) < (K - 1)(f_(n-1) + h_(n-1))(s - 1) + (K / s) times the integral over t > s
  of (f_(n-1) + h_(n-1))(t - 1),
and then displays 35 to 38, which bound that right side by f_n(s) + h_n(s). Here display 34 is
stated for the sum over primes that the recursion of Split306TwoParamA.lean produces, as the
LEAF leaf306_stieltjes_large_tp, and displays 35 to 38 are the LEAF leaf306_stieltjes_large_arith_tp,
which contains no prime and no sieve. The cases 1 ≤ s < 3 of page 12, with V(D^(1/3)) for
odd n and the intervals s0 for even n, are the LEAF leaf306_stieltjes_small_tp.
leaf306_stieltjes_tp_of_split is the exact statement of leaf306_stieltjes_tp, PROVED from the three.
No new definition. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Split306TwoParamA

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- The bounds τ_n of BJS display 31 are positive for n at least 1 when ε ≥ 0 and every c_n is
positive: each ξ is a sum of positive terms and τ_n is τ_(n-1) times a maximum containing ξ_3.
Helper for the assembly. -/
theorem tau_pos_tp306 (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (ε : ℝ) (hε : 0 ≤ ε) (n : ℕ) :
    0 < bjsTau306 c ε (n + 1) := by
  induction n with
  | zero => simp [bjsTau306]
  | succ n ih =>
    show 0 < bjsTau306 c ε (n + 2)
    have hxi : ∀ γ κ : ℝ, 0 ≤ γ → 0 < κ →
        0 < bjsXi306 γ κ ε (c (n + 1) ^ n) (c (n + 2) ^ (n + 1)) (bjsTau306 c ε (n + 1)) := by
      intro γ κ hγ hκ
      unfold bjsXi306
      have h1 := hc (n + 1)
      have h2 := hc (n + 2)
      positivity
    simp only [bjsTau306]
    split_ifs with he
    · exact mul_pos ih (lt_max_of_lt_left (lt_max_of_lt_left (lt_max_of_lt_left
        (hxi 1 0.9607 (by norm_num) (by norm_num)))))
    · exact mul_pos ih (lt_max_of_lt_left (hxi (4 * exp 1 / 3) 0.8349 (by positivity) (by norm_num)))

/-- LEAF: BJS display 34, page 11, for s at least 3: Stieltjes bound of Nathanson Theorem 9.5.
With display 29 at every upper end w at most z, the sum over primes p below z of
g(p) V(p) φ(s_p), s_p = log (D / p) / log p, φ = f_(n-1) + B h, is at most
V(z) ((K - 1) φ(s - 1) + (K / s) times the integral of φ(t - 1) over t > s). The sum is Abel
summed against V, using that φ is nonincreasing on [2, ∞) and display 29 at u = p, w = z, then
compared with the integral of (log z / log t) dφ(s_t).
Class HARD: Abel summation and a Riemann-Stieltjes comparison over the primes of P. -/
theorem leaf306_stieltjes_large_tp (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℝ) (hz : 2 ≤ z)
    (g : ArithmeticFunction ℝ) (hgp : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) (K : ℝ) (hK1 : 1 < K)
    (h29 : ∀ w u : ℝ, 1 < u → u < w → w ≤ z →
      ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P w).filter (fun p : ℕ => u ≤ (p : ℝ)),
        (1 - g p)⁻¹ ≤ K * (log w / log u))
    (n : ℕ) (hn : 2 ≤ n) (B : ℝ) (hB : 0 ≤ B) (D : ℝ) (hD0 : 0 < D)
    (hs : 3 ≤ log D / log z) :
    ∑ p ∈ LeanLab.ChenExplicit.primesBelowIn P z,
      g p * (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q)) *
        (bjsF306 (n - 1) (log (D / (p : ℝ)) / log (p : ℝ)) +
          B * LeanLab.ChenExplicit.hSieve (log (D / (p : ℝ)) / log (p : ℝ))) ≤
      (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g q)) *
        ((K - 1) * (bjsF306 (n - 1) (log D / log z - 1) +
            B * LeanLab.ChenExplicit.hSieve (log D / log z - 1)) +
          K / (log D / log z) * ∫ t in Set.Ioi (log D / log z),
            (bjsF306 (n - 1) (t - 1) + B * LeanLab.ChenExplicit.hSieve (t - 1))) := by
  sorry

/-- LEAF: BJS displays 35 to 38, pages 11 and 12, the case s at least 3: with 1 < K < 1 + ε,
display 18 for f_(n-1) and f_n, Lemma 9 for h(s - 1) ≤ γ_3 h(s) with γ_3 = 4e/3, the identity
display 16 for the integral of f_(n-1)(t - 1), Lemma 10 for the integral of h(t - 1), and
τ_n ≥ τ_(n-1) ξ_3 from display 31, the right side of display 34 is at most
f_n(s) + ε τ_n e ^ 2 h(s). No prime and no sieve occur.
Class MEDIUM: real analysis from Lemmas 9 and 10 and display 18. -/
theorem leaf306_stieltjes_large_arith_tp (ε : ℝ) (hε : 0 < ε) (K : ℝ) (hK1 : 1 < K)
    (hKε : K < 1 + ε) (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (h18 : ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ, (Odd n ∧ 1 ≤ s) ∨ (Even n ∧ 2 ≤ s) →
      bjsF306 n s ≤ 2 * exp 2 * c n ^ (n - 1) * LeanLab.ChenExplicit.hSieve s)
    (n : ℕ) (hn : 2 ≤ n) (s : ℝ) (hs : 3 ≤ s) :
    (K - 1) * (bjsF306 (n - 1) (s - 1) +
        (ε * bjsTau306 c ε (n - 1) * exp 2) * LeanLab.ChenExplicit.hSieve (s - 1)) +
      K / s * ∫ t in Set.Ioi s, (bjsF306 (n - 1) (t - 1) +
        (ε * bjsTau306 c ε (n - 1) * exp 2) * LeanLab.ChenExplicit.hSieve (t - 1)) ≤
    bjsF306 n s + ε * bjsTau306 c ε n * exp 2 * LeanLab.ChenExplicit.hSieve s := by
  sorry

open Classical in
/-- LEAF: BJS Lemma 11 step for 1 ≤ s < 3, page 12: for odd n the recursion of display 39 with
V(D^(1/3)) and the Rosser cutoff p ^ 3 < D, and for even n the intervals s0 in 2, 2.2, 2.4, 2.6,
2.8 with the constants ξ_(s0) of Lemmas 9 and 10, in the form of leaf306_stieltjes_tp.
Class HARD. QUESTION: the Lemma 9 misprint, gamma for s0 is e ^ (s0 - 1.8), not e ^ (s0 - 2),
is not corrected in bjsTau306, so the cases s0 ≤ 2.8 are unverified. -/
theorem leaf306_stieltjes_small_tp (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℝ) (hz : 2 ≤ z)
    (g : ArithmeticFunction ℝ) (hgp : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (ε : ℝ) (hε : 0 < ε) (K : ℝ) (hK1 : 1 < K) (hKε : K < 1 + ε)
    (h29 : ∀ w u : ℝ, 1 < u → u < w → w ≤ z →
      ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P w).filter (fun p : ℕ => u ≤ (p : ℝ)),
        (1 - g p)⁻¹ ≤ K * (log w / log u))
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (h18 : ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ, (Odd n ∧ 1 ≤ s) ∨ (Even n ∧ 2 ≤ s) →
      bjsF306 n s ≤ 2 * exp 2 * c n ^ (n - 1) * LeanLab.ChenExplicit.hSieve s)
    (n : ℕ) (hn : 2 ≤ n) (D : ℝ) (hD0 : 0 < D)
    (hs : (Odd n ∧ 1 ≤ log D / log z) ∨ (Even n ∧ 2 ≤ log D / log z))
    (hs3 : log D / log z < 3) :
    ∑ p ∈ (LeanLab.ChenExplicit.primesBelowIn P z).filter
        (fun p : ℕ => Odd n → (p : ℝ) ^ 3 < D),
      g p * (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q)) *
        (bjsF306 (n - 1) (log (D / (p : ℝ)) / log (p : ℝ)) +
          ε * bjsTau306 c ε (n - 1) * exp 2 *
            LeanLab.ChenExplicit.hSieve (log (D / (p : ℝ)) / log (p : ℝ))) ≤
      (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g q)) *
        (bjsF306 n (log D / log z) +
          ε * bjsTau306 c ε n * exp 2 * LeanLab.ChenExplicit.hSieve (log D / log z)) := by
  sorry

open Classical in
/-- The exact statement of leaf306_stieltjes_tp, PROVED from the three LEAFs above: for
s ≥ 3 the filter p ^ 3 < D is all of the primes below z, display 34 is
leaf306_stieltjes_large_tp with B = ε τ_(n-1) e ^ 2 ≥ 0, displays 35 to 38 are
leaf306_stieltjes_large_arith_tp and V(z) ≥ 0 carries the inequality across; s < 3 is
leaf306_stieltjes_small_tp. -/
theorem leaf306_stieltjes_tp_of_split (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℝ) (hz : 2 ≤ z)
    (g : ArithmeticFunction ℝ) (hgp : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (ε : ℝ) (hε : 0 < ε) (K : ℝ) (hK1 : 1 < K) (hKε : K < 1 + ε)
    (h29 : ∀ w u : ℝ, 1 < u → u < w → w ≤ z →
      ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P w).filter (fun p : ℕ => u ≤ (p : ℝ)),
        (1 - g p)⁻¹ ≤ K * (log w / log u))
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (h18 : ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ, (Odd n ∧ 1 ≤ s) ∨ (Even n ∧ 2 ≤ s) →
      bjsF306 n s ≤ 2 * exp 2 * c n ^ (n - 1) * LeanLab.ChenExplicit.hSieve s)
    (n : ℕ) (hn : 2 ≤ n) (D : ℝ) (hD0 : 0 < D)
    (hs : (Odd n ∧ 1 ≤ log D / log z) ∨ (Even n ∧ 2 ≤ log D / log z)) :
    ∑ p ∈ (LeanLab.ChenExplicit.primesBelowIn P z).filter
        (fun p : ℕ => Odd n → (p : ℝ) ^ 3 < D),
      g p * (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q)) *
        (bjsF306 (n - 1) (log (D / (p : ℝ)) / log (p : ℝ)) +
          ε * bjsTau306 c ε (n - 1) * exp 2 *
            LeanLab.ChenExplicit.hSieve (log (D / (p : ℝ)) / log (p : ℝ))) ≤
      (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g q)) *
        (bjsF306 n (log D / log z) +
          ε * bjsTau306 c ε n * exp 2 * LeanLab.ChenExplicit.hSieve (log D / log z)) := by
  by_cases h3 : 3 ≤ log D / log z
  · have hlogz : 0 < log z := log_pos (by linarith)
    have hz0 : 0 < z := by linarith
    have hD3 : z ^ 3 ≤ D := by
      have h1 : 3 * log z ≤ log D := by rwa [le_div_iff₀ hlogz] at h3
      have h2 : log (z ^ 3) ≤ log D := by rw [Real.log_pow]; push_cast; linarith
      exact (Real.log_le_log_iff (by positivity) hD0).mp h2
    have hfilter : (LeanLab.ChenExplicit.primesBelowIn P z).filter
        (fun p : ℕ => Odd n → (p : ℝ) ^ 3 < D) = LeanLab.ChenExplicit.primesBelowIn P z := by
      refine Finset.filter_true_of_mem (fun p hp _ => ?_)
      have hpz : (p : ℝ) < z := (mem_S_tp306.mp hp).1
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
      calc (p : ℝ) ^ 3 < z ^ 3 := pow_lt_pow_left₀ hpz hp0 (by norm_num)
        _ ≤ D := hD3
    rw [hfilter]
    have hτ := tau_pos_tp306 c hc ε hε.le (n - 2)
    have hn1 : n - 2 + 1 = n - 1 := by omega
    rw [hn1] at hτ
    have hB : 0 ≤ ε * bjsTau306 c ε (n - 1) * exp 2 :=
      mul_nonneg (mul_nonneg hε.le hτ.le) (exp_pos _).le
    have h1 := leaf306_stieltjes_large_tp P hP z hz g hgp K hK1 h29 n hn
      (ε * bjsTau306 c ε (n - 1) * exp 2) hB D hD0 h3
    have h2 := leaf306_stieltjes_large_arith_tp ε hε K hK1 hKε c hc h18 n hn
      (log D / log z) h3
    have hV : 0 ≤ ∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g q) :=
      V_nonneg306 P z g hgp
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hV)
  · exact leaf306_stieltjes_small_tp P hP z hz g hgp ε hε K hK1 hKε h29 c hc h18 n hn D hD0 hs
      (lt_of_not_ge h3)

/-- Check, not a new statement: leaf306_stieltjes_tp_of_split has the type of the LEAF
leaf306_stieltjes_tp of Split306TwoParamA.lean, so the three LEAFs above replace it. -/
example : (type_of% @leaf306_stieltjes_tp) = (type_of% @leaf306_stieltjes_tp_of_split) := rfl

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.tau_pos_tp306
#print axioms LeanLab.Cai2002.leaf306_stieltjes_tp_of_split

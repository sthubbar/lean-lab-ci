/-
P0088 Kumchev and Liu 2007, arXiv 0801.0130, page 15, the assertion behind hypothesis (A1.2)
of page 5: "a short interval form of the Siegel-Walfisz theorem that can be established by the
same methods as Huxley's theorem on primes in short intervals". No proof is printed there.
Burst burst-20261127, session S4, unit S4-01: a split of the LEAF `thetaChi_short` of
Split1122A12Corr.lean along the standard reduction of that short interval Siegel-Walfisz
theorem, as in Huxley 1972, Invent. Math. 15, and the Siegel-Walfisz chapter of Davenport,
Multiplicative Number Theory, chapters 5, 21 and 22:
1. vonMangoldt_prime_tail, EASY: passing from chi(p) log p over primes to chi(m) Lambda(m)
   over all m costs only the prime powers p^k with k at least 2 in the window, at most
   O(sqrt X (log X)^2), far below Y (log X)^(-A).
2. huxley_psi_short, HARD: Huxley's prime number theorem in short intervals for the modulus
   one, psi(v) - psi(u) = v - u + O(Y (log X)^(-A)) for Y = X^(7/12 + eps/2), with the
   Vinogradov-Korobov zero free region giving the log power saving.
3. principal_coprime_tail, EASY: for the principal character mod q the terms with m sharing a
   factor with q are powers of the primes dividing q, O((log X)^3) in all.
4. primitive_reduction_tail, EASY: replacing chi by the primitive character inducing it
   changes chi(m) only when m shares a factor with q, the same O((log X)^3).
5. primitive_psi_short, HARD: the short interval Siegel-Walfisz bound for psi(x, chi) with chi
   primitive and nonprincipal of conductor at most (log X)^B: Huxley's density estimate for
   L(s, chi), the Vinogradov-Korobov region and Siegel's theorem for the exceptional zero.
thetaChi_short_of_leaves has exactly the statement of Split1122A12Corr.thetaChi_short and is
PROVED from the five LEAFs. New file, no new definition, no existing statement changed.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Split1122A12Corr
import LeanLab.KumchevLiu2007.PrimeShortIntervalCharacter_Leaves

namespace LeanLab.KumchevLiu2007.Split1122A12Corr

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d Prep1121KLMajor
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: P0088 page 15, the passage from the prime sum of (A1.2) in theta form to the von
Mangoldt sum psi(x, chi): the difference over a subinterval [u, v) of the window
[X - Y, X), Y = X^(7/12 + eps/2), is the sum of chi(p^k) log p over prime powers p^k with
k at least 2, O((log X)^2 (Y X^(-1/2) + 1)) since X - Y is at least X / 2, so it is O(Y (log X)^(-A)) for every A,
uniformly in q and chi. Elementary counting of k-th powers in a short interval. Class EASY. -/
theorem vonMangoldt_prime_tail :
    ∀ A : ℝ, 0 < A → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ q : ℕ, 1 ≤ q → ∀ χ : DirichletCharacter ℂ q, ∀ u v : ℝ,
        X - windowY X ε ≤ u → u ≤ v → v ≤ X →
        ‖∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ m -
            (if m.Prime then χ m * ((Real.log (m : ℝ) : ℝ) : ℂ) else 0))‖ ≤
          C * windowY X ε * Real.log X ^ (-A) := by
  intro A hA ε hε hε'
  have ht := psc_tail_log_absorb (A / 5) ε hε
  obtain ⟨X0, hbig⟩ := Filter.eventually_atTop.mp
    (ht.and (Filter.eventually_ge_atTop (2 : ℝ)))
  refine ⟨1, X0, one_pos, ?_⟩
  intro X hX q hq χ u v hu huv hv
  obtain ⟨habs, hX2⟩ := hbig X hX
  have hX0 : 0 < X := by linarith
  have hL0 : 0 < Real.log X := Real.log_pos (by linarith)
  have hp : (Real.log X ^ (A / 5)) ^ (-5 : ℤ) = Real.log X ^ (-A) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul hL0.le]
    congr 1
    norm_num
  rw [hp] at habs
  let S := (Finset.range (⌊X⌋₊ + 1)).filter
    (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v)
  have hterm : ∀ m ∈ S,
      ‖(((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ m -
        (if m.Prime then χ m * ((Real.log (m : ℝ) : ℝ) : ℂ) else 0))‖ ≤
      (if m.Prime then 0 else (ArithmeticFunction.vonMangoldt m : ℝ)) := by
    intro m hm
    by_cases hmP : m.Prime
    · simp [hmP, ArithmeticFunction.vonMangoldt_apply_prime hmP, mul_comm]
    · rw [if_neg hmP, if_neg hmP, sub_zero, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
        (DirichletCharacter.norm_le_one χ m)
  have hsub : S ⊆ Finset.Ioc 0 ⌊X⌋₊ ∪ {0} := by
    intro m hm
    have hmX := (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
    by_cases hm0 : m = 0
    · simp [hm0]
    · apply Finset.mem_union_left
      exact Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hm0, by omega⟩
  have hmass : ∑ m ∈ S, (if m.Prime then 0 else (ArithmeticFunction.vonMangoldt m : ℝ)) ≤
      2 * Real.sqrt X * Real.log X := by
    calc
      _ ≤ ∑ m ∈ Finset.Ioc 0 ⌊X⌋₊ ∪ {0},
          (if m.Prime then 0 else (ArithmeticFunction.vonMangoldt m : ℝ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro m _ _
        split_ifs <;> positivity
      _ = Chebyshev.psi X - Chebyshev.theta X := by
        rw [Finset.sum_union (by simp), Finset.sum_singleton]
        simp only [Nat.not_prime_zero, if_false, ArithmeticFunction.map_zero,
          add_zero]
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro m _
        split_ifs <;> simp_all
      _ ≤ _ := Chebyshev.psi_sub_theta_le (by linarith)
  change ‖∑ m ∈ S, _‖ ≤ _
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans
    (hmass.trans (by simpa only [one_mul] using habs)))

/-- LEAF: P0088 page 15, the modulus one case of the cited theorem, Huxley 1972, Invent.
Math. 15, primes in short intervals, with the Vinogradov-Korobov zero free region for the
log power saving, as in Ivic, The Riemann zeta-function, chapter 12: for every subinterval
[u, v) of [X - Y, X) with Y = X^(7/12 + eps/2), the sum of Lambda(m) - 1 over the integers m
in [u, v) is at most C Y (log X)^(-A). Class HARD, citation wall. -/
theorem huxley_psi_short :
    ∀ A : ℝ, 0 < A → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X → ∀ u v : ℝ,
        X - windowY X ε ≤ u → u ≤ v → v ≤ X →
        ‖∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) - 1)‖ ≤
          C * windowY X ε * Real.log X ^ (-A) := by
  sorry

/-- LEAF: P0088 page 15, the principal character step of the Siegel-Walfisz reduction,
Davenport chapter 22: for the principal character mod q with q at most (log X)^B, the terms
Lambda(m) chi0(m) and Lambda(m) differ only for m a power of a prime dividing q, at most
(log q) (log X / log 2 + 1) terms of size at most log X, so the difference over [u, v) in the
window is O(Y (log X)^(-A)). Elementary. Class EASY. -/
theorem principal_coprime_tail :
    ∀ A : ℝ, 0 < A → ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → ∀ u v : ℝ,
        X - windowY X ε ≤ u → u ≤ v → v ≤ X →
        ‖∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * (1 : DirichletCharacter ℂ q) m -
            ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ))‖ ≤
          C * windowY X ε * Real.log X ^ (-A) := by
  sorry

/-- LEAF: P0088 page 15, the reduction to primitive characters in the Siegel-Walfisz
argument, Davenport chapters 5 and 22: chi mod q and the primitive character chi* inducing
it, of conductor dividing q, agree on every m coprime to q, so the difference of the von
Mangoldt sums over [u, v) in the window comes from powers of the primes dividing q only and
is O((log X)^3), hence O(Y (log X)^(-A)) for q at most (log X)^B. Elementary. Class EASY. -/
theorem primitive_reduction_tail :
    ∀ A : ℝ, 0 < A → ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, ∀ u v : ℝ,
        X - windowY X ε ≤ u → u ≤ v → v ≤ X →
        ‖∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * (χ m - χ.primitiveCharacter m))‖ ≤
          C * windowY X ε * Real.log X ^ (-A) := by
  sorry

/-- LEAF: P0088 page 15, the cited short interval Siegel-Walfisz theorem for primitive
nonprincipal characters, by the methods of Huxley 1972 and Huxley 1975, Acta Arith. 26: for
chi primitive and nonprincipal of conductor d at most (log X)^B, the sum of Lambda(m) chi(m)
over [u, v) in the window [X - Y, X), Y = X^(7/12 + eps/2), is at most C Y (log X)^(-A). The
proof combines the truncated explicit formula for psi(x, chi), Huxley's zero density estimate
of exponent 12/5 for L(s, chi), the Vinogradov-Korobov zero free region and Siegel's theorem
for a possible exceptional real zero, which makes C ineffective. Class HARD, citation wall. -/
theorem primitive_psi_short :
    ∀ A : ℝ, 0 < A → ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Real.log X ^ B →
      ∀ ψ : DirichletCharacter ℂ d, ψ.IsPrimitive → ψ ≠ 1 → ∀ u v : ℝ,
        X - windowY X ε ≤ u → u ≤ v → v ≤ X →
        ‖∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * ψ m)‖ ≤
          C * windowY X ε * Real.log X ^ (-A) := by
  sorry

/-- PROVED. A nonprincipal character has a nonprincipal primitive character: the primitive
character changes level back to chi, and the change of level of 1 is 1. -/
theorem primitiveCharacter_ne_one {q : ℕ} (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    χ.primitiveCharacter ≠ 1 := by
  intro h
  apply hχ
  rw [← DirichletCharacter.changeLevel_primitiveCharacter χ, h]
  exact DirichletCharacter.changeLevel_one _

/-- PROVED, CONDITIONAL ON the five LEAFs above. The exact statement of
Split1122A12Corr.thetaChi_short: for chi principal the theta sum minus the count is
(psi minus count) + (chi0 psi minus psi) minus (chi0 psi minus chi0 theta); for chi
nonprincipal it is the primitive psi sum + the primitive reduction difference minus
(chi psi minus chi theta). -/
theorem thetaChi_short_of_leaves :
    ∀ A : ℝ, 0 < A → ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, ∀ u v : ℝ,
        X - windowY X ε ≤ u → u ≤ v → v ≤ X →
        ‖∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          ((if m.Prime then χ m * ((Real.log (m : ℝ) : ℝ) : ℂ) else 0) -
            (if χ = 1 then (1 : ℂ) else 0))‖ ≤
          C * windowY X ε * Real.log X ^ (-A) := by
  intro A hA B hB ε hε hε'
  obtain ⟨C1, X1, hC1, h1⟩ := vonMangoldt_prime_tail A hA ε hε hε'
  obtain ⟨C2, X2, hC2, h2⟩ := huxley_psi_short A hA ε hε hε'
  obtain ⟨C3, X3, hC3, h3⟩ := principal_coprime_tail A hA B hB ε hε hε'
  obtain ⟨C4, X4, hC4, h4⟩ := primitive_reduction_tail A hA B hB ε hε hε'
  obtain ⟨C5, X5, hC5, h5⟩ := primitive_psi_short A hA B hB ε hε hε'
  refine ⟨C1 + C2 + C3 + C4 + C5, max 2 (max X1 (max X2 (max X3 (max X4 X5)))),
    by linarith, ?_⟩
  intro X hX q hq hqB χ u v hu huv hv
  simp only [max_le_iff] at hX
  obtain ⟨hX2, hX1, hX2', hX3, hX4, hX5⟩ := hX
  have hXpos : (0 : ℝ) < X := by linarith
  have hY : 0 ≤ windowY X ε := by
    unfold windowY; exact Real.rpow_nonneg hXpos.le _
  have hL : 0 ≤ Real.log X ^ (-A) :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have e1 : 0 ≤ C1 * windowY X ε * Real.log X ^ (-A) := mul_nonneg (mul_nonneg hC1.le hY) hL
  have e2 : 0 ≤ C2 * windowY X ε * Real.log X ^ (-A) := mul_nonneg (mul_nonneg hC2.le hY) hL
  have e3 : 0 ≤ C3 * windowY X ε * Real.log X ^ (-A) := mul_nonneg (mul_nonneg hC3.le hY) hL
  have e4 : 0 ≤ C4 * windowY X ε * Real.log X ^ (-A) := mul_nonneg (mul_nonneg hC4.le hY) hL
  have e5 : 0 ≤ C5 * windowY X ε * Real.log X ^ (-A) := mul_nonneg (mul_nonneg hC5.le hY) hL
  have hsum : (C1 + C2 + C3 + C4 + C5) * windowY X ε * Real.log X ^ (-A) =
      C1 * windowY X ε * Real.log X ^ (-A) + C2 * windowY X ε * Real.log X ^ (-A) +
      C3 * windowY X ε * Real.log X ^ (-A) + C4 * windowY X ε * Real.log X ^ (-A) +
      C5 * windowY X ε * Real.log X ^ (-A) := by ring
  rw [hsum]
  have tri : ∀ a b d : ℂ, ‖a + b - d‖ ≤ ‖a‖ + ‖b‖ + ‖d‖ := fun a b d =>
    by
      have h1 := norm_sub_le (a + b) d
      have h2 := norm_add_le a b
      linarith
  have b1 := h1 X hX1 q hq χ u v hu huv hv
  rcases eq_or_ne χ 1 with rfl | hχ
  · have b2 := h2 X hX2' u v hu huv hv
    have b3 := h3 X hX3 q hq hqB u v hu huv hv
    have key : ∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter
          (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
        ((if m.Prime then (1 : DirichletCharacter ℂ q) m * ((Real.log (m : ℝ) : ℝ) : ℂ)
            else 0) - (if (1 : DirichletCharacter ℂ q) = 1 then (1 : ℂ) else 0)) =
        ∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) - 1) +
        ∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * (1 : DirichletCharacter ℂ q) m -
            ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) -
        ∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * (1 : DirichletCharacter ℂ q) m -
            (if m.Prime then (1 : DirichletCharacter ℂ q) m * ((Real.log (m : ℝ) : ℝ) : ℂ)
              else 0)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [if_pos rfl]
      ring
    rw [key]
    refine (tri _ _ _).trans ?_
    linarith
  · haveI : NeZero q := ⟨by omega⟩
    have hd1 : 1 ≤ χ.conductor := Nat.one_le_iff_ne_zero.mpr (χ.conductor_ne_zero)
    have hdq : χ.conductor ≤ q := Nat.le_of_dvd (by omega) χ.conductor_dvd_level
    have hdB : (χ.conductor : ℝ) ≤ Real.log X ^ B :=
      le_trans (by exact_mod_cast hdq) hqB
    have b4 := h4 X hX4 q hq hqB χ u v hu huv hv
    have b5 := h5 X hX5 χ.conductor hd1 hdB χ.primitiveCharacter
      χ.primitiveCharacter_isPrimitive (primitiveCharacter_ne_one χ hχ) u v hu huv hv
    have key : ∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter
          (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
        ((if m.Prime then χ m * ((Real.log (m : ℝ) : ℝ) : ℂ) else 0) -
          (if χ = 1 then (1 : ℂ) else 0)) =
        ∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ.primitiveCharacter m) +
        ∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * (χ m - χ.primitiveCharacter m)) -
        ∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ m -
            (if m.Prime then χ m * ((Real.log (m : ℝ) : ℝ) : ℂ) else 0)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [if_neg hχ]
      ring
    rw [key]
    refine (tri _ _ _).trans ?_
    linarith

/-- The exact statement check: thetaChi_short_of_leaves has the type of the target LEAF. -/
example : type_of% @thetaChi_short := thetaChi_short_of_leaves

end LeanLab.KumchevLiu2007.Split1122A12Corr

#print axioms LeanLab.KumchevLiu2007.Split1122A12Corr.vonMangoldt_prime_tail

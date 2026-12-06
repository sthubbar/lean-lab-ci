/-
Decomposition of `fejer_arc_majorant1129` from
`LeanLab.Linnik1951.SPLIT_principal_arc_mass491`.

The argument has three steps. First the principal character prime series is represented
by real nonnegative coefficients. Second the finite Fejer majorant controls every finite
truncation. Third dominated convergence passes from finite truncations to the arc
integral.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.SPLIT_principal_arc_mass491
import LeanLab.Linnik1951.PROVED_fejer_arc_majorant1129

namespace LeanLab.Linnik1951

open Finset MeasureTheory Filter Topology

/-- LEAF: The coefficient representation step. The principal character prime series is
the sum of the damped exponential series with nonnegative real coefficients, and each
coefficient is at most the damping factor. -/
theorem leaf_character_expansion6608 (q N : ℕ) :
    ∃ c : Nat.Primes → ℝ,
      (∀ p : Nat.Primes, 0 ≤ c p) ∧
      (∀ p : Nat.Primes, c p ≤ Real.exp (-((p : ℕ) : ℝ) / N)) ∧
      (∀ z : ℝ,
        characterPrime280 (1 : DirichletCharacter ℂ q) N z =
          ∑' p : Nat.Primes,
            (c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)) := by
  choose c hc0 hc1 hc using fun p : Nat.Primes => principal_coeff1129 q N p
  refine ⟨c, hc0, hc1, ?_⟩
  intro z
  unfold characterPrime280
  refine tsum_congr (fun p => ?_)
  have hA : ((-(2 * Real.pi * z * ((p : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I =
      Complex.I * ((2 * Real.pi * (-((p : ℕ) : ℝ) * z) : ℝ) : ℂ) := by
    rw [mul_comm]
    congr 2
    ring
  rw [hc p, hA]
  rfl

/-- LEAF: The finite majorant step. For every finite set of primes, the arc mean square
of the corresponding finite exponential sum is at most the Fejer pair-count bound with
the constant pi squared. -/
theorem leaf_finite_fejer6608 (N : ℕ) (hN : 1 ≤ N) (T : ℝ) (hT : 0 < T) (H : ℕ)
    (hH : 1 / T ≤ (H : ℝ)) (c : Nat.Primes → ℝ)
    (hc0 : ∀ p : Nat.Primes, 0 ≤ c p)
    (hc1 : ∀ p : Nat.Primes, c p ≤ Real.exp (-((p : ℕ) : ℝ) / N))
    (s : Finset Nat.Primes) :
    (∫ z in -T..T, ‖∑ p ∈ s, (c p : ℂ) *
        LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)‖ ^ 2) ≤
      Real.pi ^ 2 * T * ∑' p : Nat.Primes, Real.exp (-(2 * ((p : ℕ) : ℝ)) / N) *
        (((Finset.Icc (p : ℕ) ((p : ℕ) + H)).filter Nat.Prime).card : ℝ) := by
  exact fejer_finite1129 N hN T hT H hH c hc0 hc1 s

/-- LEAF: The limit step. Dominated convergence passes the finite Fejer estimate to the
full principal character prime series on the arc. -/
theorem leaf_arc_limit6608 (N : ℕ) (hN : 1 ≤ N) (q : ℕ) (T : ℝ) (hT : 0 < T)
    (H : ℕ) (hH : 1 / T ≤ (H : ℝ)) (c : Nat.Primes → ℝ)
    (hc0 : ∀ p : Nat.Primes, 0 ≤ c p)
    (hc1 : ∀ p : Nat.Primes, c p ≤ Real.exp (-((p : ℕ) : ℝ) / N))
    (hchar : ∀ z : ℝ,
      characterPrime280 (1 : DirichletCharacter ℂ q) N z =
        ∑' p : Nat.Primes,
          (c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z))
    (hfinite : ∀ s : Finset Nat.Primes,
      (∫ z in -T..T, ‖∑ p ∈ s, (c p : ℂ) *
          LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)‖ ^ 2) ≤
        Real.pi ^ 2 * T * ∑' p : Nat.Primes,
          Real.exp (-(2 * ((p : ℕ) : ℝ)) / N) *
            (((Finset.Icc (p : ℕ) ((p : ℕ) + H)).filter Nat.Prime).card : ℝ)) :
    (∫ z in -T..T, ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ ^ 2) ≤
      Real.pi ^ 2 * T * ∑' p : Nat.Primes, Real.exp (-(2 * ((p : ℕ) : ℝ)) / N) *
        (((Finset.Icc (p : ℕ) ((p : ℕ) + H)).filter Nat.Prime).card : ℝ) := by
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  -- 1. Summability of exp(-p/N) over the primes
  have hE : Summable (fun p : Nat.Primes => Real.exp (-((p : ℕ) : ℝ) / N)) := by
    have h := (Real.summable_exp_nat_mul_iff (a := -1 / (N : ℝ))).2
      (div_neg_of_neg_of_pos (by norm_num) hNr)
    have h2 := h.comp_injective Nat.Primes.coe_nat_injective
    refine h2.congr (fun p => ?_)
    show Real.exp _ = Real.exp _
    congr 1
    ring
  -- 2. Termwise norm bound: ‖c p * e(...)‖ ≤ exp(-p/N)
  have hnorm : ∀ (p : Nat.Primes) (z : ℝ),
      ‖(c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)‖ ≤
        Real.exp (-((p : ℕ) : ℝ) / N) := by
    intro p z
    rw [norm_mul, LeanLab.PNTPort.LargeSieve.norm_e, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hc0 p)]
    exact hc1 p
  -- 3. The complex series is summable at each z (norm-bounded by hE)
  have hsF : ∀ z : ℝ, Summable (fun p : Nat.Primes =>
      (c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)) := by
    intro z
    have h : Summable (fun p : Nat.Primes => Real.exp (-((p : ℕ) : ℝ) / N)) := hE
    refine Summable.of_norm_bounded h (fun p => hnorm p z)
  -- 4. Bound on finite partial sums by the tsum
  have hbound : ∀ (s : Finset Nat.Primes) (z : ℝ),
      ‖∑ p ∈ s, (c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)‖ ≤
        ∑' p : Nat.Primes, Real.exp (-((p : ℕ) : ℝ) / N) := by
    intro s z
    have h1 : ‖∑ p ∈ s, (c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)‖ ≤
        ∑ p ∈ s, Real.exp (-((p : ℕ) : ℝ) / N) := by
      calc
        ‖∑ p ∈ s, (c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)‖ ≤ ∑ p ∈ s,
            ‖(c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)‖ := by
          apply norm_sum_le
        _ ≤ ∑ p ∈ s, Real.exp (-((p : ℕ) : ℝ) / N) := by
          apply Finset.sum_le_sum
          intro p hp
          exact hnorm p z
    have h2 : ∑ p ∈ s, Real.exp (-((p : ℕ) : ℝ) / N) ≤
        ∑' p : Nat.Primes, Real.exp (-((p : ℕ) : ℝ) / N) := by
      have h3 : Summable (fun p : Nat.Primes => Real.exp (-((p : ℕ) : ℝ) / N)) := hE
      exact h3.sum_le_tsum s (fun p _ => by positivity)
    linarith
  -- 5. Continuity of the norm squared of each finite sum
  have hcont : ∀ s : Finset Nat.Primes, Continuous (fun z : ℝ =>
      ‖∑ p ∈ s, (c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)‖ ^ 2) := by
    intro s
    have h : Continuous (fun z : ℝ =>
        ∑ p ∈ s, (c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)) := by
      unfold LeanLab.PNTPort.LargeSieve.e; fun_prop
    exact h.norm.pow 2
  -- 6. Dominated convergence: the integrals of the finite sums tend to the integral of the limit
  have hlim : Tendsto (fun (s : Finset Nat.Primes) => ∫ z in -T..T,
      ‖∑ p ∈ s, (c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)‖ ^ 2) atTop
      (𝓝 (∫ z in -T..T, ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ ^ 2)) := by
    have h₁ := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (l := (atTop : Filter (Finset Nat.Primes)))
      (F := fun (s : Finset Nat.Primes) (z : ℝ) =>
        ‖∑ p ∈ s, (c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)‖ ^ 2)
      (f := fun z : ℝ => ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ ^ 2)
      (a := -T) (b := T) (μ := volume)
      (fun _ => (∑' p : Nat.Primes, Real.exp (-((p : ℕ) : ℝ) / N)) ^ 2)
      (Eventually.of_forall fun s => (hcont s).aestronglyMeasurable)
      (Eventually.of_forall fun s => Eventually.of_forall fun z _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hbound s z) 2)
      intervalIntegrable_const
      (Eventually.of_forall fun z _ => by
        have h : Tendsto (fun s : Finset Nat.Primes =>
            ∑ p ∈ s, (c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)) atTop
            (𝓝 (characterPrime280 (1 : DirichletCharacter ℂ q) N z)) := by
          rw [hchar z]
          exact (hsF z).hasSum
        exact (h.norm).pow 2)
    exact h₁
  -- 7. Since every finite-sum integral is bounded by hfinite, the limit integral is too
  have hmain : (∫ z in -T..T, ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ ^ 2) ≤
      Real.pi ^ 2 * T * ∑' p : Nat.Primes, Real.exp (-(2 * ((p : ℕ) : ℝ)) / N) *
        (((Finset.Icc (p : ℕ) ((p : ℕ) + H)).filter Nat.Prime).card : ℝ) := by
    have h₁ : ∀ (s : Finset Nat.Primes), (∫ z in -T..T,
        ‖∑ p ∈ s, (c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)‖ ^ 2) ≤
        Real.pi ^ 2 * T * ∑' p : Nat.Primes, Real.exp (-(2 * ((p : ℕ) : ℝ)) / N) *
          (((Finset.Icc (p : ℕ) ((p : ℕ) + H)).filter Nat.Prime).card : ℝ) := by
      intro s
      exact hfinite s
    exact le_of_tendsto' hlim h₁
  exact hmain

/-- Assembly of the exact Fejer arc majorant statement from the coefficient, finite
majorant, and limit steps. -/
theorem fejer_arc_majorant1129_F6608 : ∃ C0 : ℝ, 0 < C0 ∧ ∀ N : ℕ, 1 ≤ N → ∀ q : ℕ, 1 ≤ q → ∀ T : ℝ, 0 < T → ∀ H : ℕ, 1 / T ≤ (H : ℝ) → (∫ z in -T..T, ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ ^ 2) ≤ C0 * T * ∑' p : Nat.Primes, Real.exp (-(2 * ((p : ℕ) : ℝ)) / N) * (((Finset.Icc (p : ℕ) ((p : ℕ) + H)).filter Nat.Prime).card : ℝ) := by
  refine ⟨Real.pi ^ 2, by positivity, ?_⟩
  intro N hN q hq T hT H hH
  obtain ⟨c, hc0, hc1, hchar⟩ := leaf_character_expansion6608 q N
  apply leaf_arc_limit6608 N hN q T hT H hH c hc0 hc1 hchar
  intro s
  exact leaf_finite_fejer6608 N hN T hT H hH c hc0 hc1 s

end LeanLab.Linnik1951

#print axioms LeanLab.Linnik1951.leaf_character_expansion6608
#print axioms LeanLab.Linnik1951.leaf_finite_fejer6608
#print axioms LeanLab.Linnik1951.leaf_arc_limit6608
#print axioms LeanLab.Linnik1951.fejer_arc_majorant1129_F6608

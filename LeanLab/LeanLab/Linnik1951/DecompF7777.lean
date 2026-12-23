/-
Split of the Fejer arc majorant for FREE-nv-8 task7777.
The route separates the finite Gallagher bound from the infinite limit passage.
AI wrote the Lean code. Binary Goldbach is open.

Repair, OMOS-fix 20261210. Main has since proved this same decomposition, with these
statements verbatim, in LeanLab/Linnik1951/PROVED_fejer_arc_majorant1129.lean. The three
leaves whose statements occur there verbatim are closed from those theorems, the limit
passage is the same dominated convergence argument, and the split is complete.
No statement of this file is changed.
-/
import LeanLab.Linnik1951.SPLIT_principal_arc_mass491
import LeanLab.Linnik1951.PROVED_fejer_arc_majorant1129

namespace LeanLab.Linnik1951

open Finset MeasureTheory Filter Topology

/-- The damping series with weight exp(-p/N) over primes is summable for N at least one.
This is `summable_damped_prime_half1129` of `PROVED_fejer_arc_majorant1129`, whose
statement is this one verbatim. -/
theorem summable_damped_prime_half_F7777 (N : ℕ) (hN : 1 ≤ N) :
    Summable (fun p : Nat.Primes => Real.exp (-((p : ℕ) : ℝ) / N)) :=
  summable_damped_prime_half1129 N hN

/-- Each principal character coefficient is represented by a real number between zero and
exp(-p/N). This is `principal_coeff1129` of `PROVED_fejer_arc_majorant1129`, whose
statement is this one verbatim. -/
theorem principal_coeff_F7777 (q N : ℕ) (p : Nat.Primes) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ Real.exp (-((p : ℕ) : ℝ) / N) ∧
      (1 : DirichletCharacter ℂ q) (p : ℕ) * (Real.exp (-((p : ℕ) : ℝ) / N) : ℂ) = (c : ℂ) :=
  principal_coeff1129 q N p

/-- The finite Gallagher bound with Fejer smoothing gives the required weighted prime pair
bound. This is `fejer_finite1129` of `PROVED_fejer_arc_majorant1129`, whose statement is
this one verbatim. -/
theorem fejer_finite_F7777 (N : ℕ) (hN : 1 ≤ N) (T : ℝ) (hT : 0 < T) (H : ℕ)
    (hH : 1 / T ≤ (H : ℝ)) (c : Nat.Primes → ℝ) (hc0 : ∀ p, 0 ≤ c p)
    (hc1 : ∀ p, c p ≤ Real.exp (-((p : ℕ) : ℝ) / N)) (s : Finset Nat.Primes) :
    (∫ z in -T..T, ‖∑ p ∈ s, (c p : ℂ) *
        LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)‖ ^ 2) ≤
      Real.pi ^ 2 * T * ∑' p : Nat.Primes, Real.exp (-(2 * ((p : ℕ) : ℝ)) / N) *
        (((Finset.Icc (p : ℕ) ((p : ℕ) + H)).filter Nat.Prime).card : ℝ) :=
  fejer_finite1129 N hN T hT H hH c hc0 hc1 s

/-- A uniform finite arc bound passes to the infinite damped prime series by dominated
convergence. The argument is the limit passage of `fejer_arc_majorant1129_proved`, with the
finite bound left abstract as A. -/
theorem fejer_arc_limit_F7777 (N : ℕ) (hN : 1 ≤ N) (q : ℕ) (T A : ℝ)
    (c : Nat.Primes → ℝ) (hc0 : ∀ p, 0 ≤ c p)
    (hc1 : ∀ p, c p ≤ Real.exp (-((p : ℕ) : ℝ) / N))
    (hc : ∀ p : Nat.Primes,
      (1 : DirichletCharacter ℂ q) (p : ℕ) * (Real.exp (-((p : ℕ) : ℝ) / N) : ℂ) = (c p : ℂ))
    (hfinite : ∀ s : Finset Nat.Primes,
      (∫ z in -T..T, ‖∑ p ∈ s, (c p : ℂ) *
        LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)‖ ^ 2) ≤ A) :
    (∫ z in -T..T, ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ ^ 2) ≤ A := by
  have hE := summable_damped_prime_half1129 N hN
  have hchar : ∀ z : ℝ, characterPrime280 (1 : DirichletCharacter ℂ q) N z =
      ∑' p : Nat.Primes, (c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z) := by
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
  have hnorm : ∀ (p : Nat.Primes) (z : ℝ),
      ‖(c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)‖ ≤
        Real.exp (-((p : ℕ) : ℝ) / N) := by
    intro p z
    rw [norm_mul, LeanLab.PNTPort.LargeSieve.norm_e, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hc0 p)]
    exact hc1 p
  have hsF : ∀ z : ℝ, Summable (fun p : Nat.Primes =>
      (c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)) :=
    fun z => Summable.of_norm_bounded hE (fun p => hnorm p z)
  have hbound : ∀ (s : Finset Nat.Primes) (z : ℝ),
      ‖∑ p ∈ s, (c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)‖ ≤
        ∑' p : Nat.Primes, Real.exp (-((p : ℕ) : ℝ) / N) := by
    intro s z
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p _ => hnorm p z).trans ?_)
    exact hE.sum_le_tsum s (fun p _ => (Real.exp_pos _).le)
  have hcont : ∀ s : Finset Nat.Primes, Continuous (fun z : ℝ =>
      ‖∑ p ∈ s, (c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)‖ ^ 2) := by
    intro s
    have h : Continuous (fun z : ℝ =>
        ∑ p ∈ s, (c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)) := by
      unfold LeanLab.PNTPort.LargeSieve.e; fun_prop
    exact h.norm.pow 2
  have hlim := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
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
  exact le_of_tendsto' hlim (fun s => hfinite s)

/-- Assembly of the exact Fejer arc majorant from the four steps above. -/
theorem fejer_arc_majorant1129_F7777 : ∃ C0 : ℝ, 0 < C0 ∧ ∀ N : ℕ, 1 ≤ N → ∀ q : ℕ, 1 ≤ q → ∀ T : ℝ, 0 < T → ∀ H : ℕ, 1 / T ≤ (H : ℝ) → (∫ z in -T..T, ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ ^ 2) ≤ C0 * T * ∑' p : Nat.Primes, Real.exp (-(2 * ((p : ℕ) : ℝ)) / N) * (((Finset.Icc (p : ℕ) ((p : ℕ) + H)).filter Nat.Prime).card : ℝ) := by
  refine ⟨Real.pi ^ 2, by positivity, fun N hN q _ T hT H hH => ?_⟩
  choose c hc0 hc1 hc using fun p : Nat.Primes => principal_coeff_F7777 q N p
  apply fejer_arc_limit_F7777 N hN q T _ c hc0 hc1 hc
  intro s
  exact fejer_finite_F7777 N hN T hT H hH c hc0 hc1 s

end LeanLab.Linnik1951

/-
P0093 page 160, the principal mass in equation 5.5: a full proof of the leaf
fejer_arc_majorant1129 of SPLIT_principal_arc_mass491, the Fejer kernel form of
Gallagher's inequality, Gallagher 1970, A large sieve density estimate near sigma = 1,
Lemma 1, and Montgomery, Topics in multiplicative number theory, Lemma 1.9.

Route. The finite frequency form is the lab theorem
LeanLab.BHP1997.Gallagher605.gallagher_frequency_smoothing, used with the window
delta = 1 / (2T), a finite set of primes, the frequencies -p and the real coefficients
c_p equal to the principal character value times exp(-p/N), between 0 and exp(-p/N).
The triangle quadratic form is bounded termwise: a pair p, p' enters only when
|p - p'| is below 1 / (2T), hence at most H, and then c_p c_p' is at most exp(-2p/N) for
the smaller of the two primes. The infinite series is reached by dominated convergence
over finite sets of primes. The constant is pi^2.

The twin fejer_arc_majorant1129_proved has exactly the statement of the leaf, read by
type_of%. The twin principal_arc_mass491_proved has exactly the statement of the leaf
principal_arc_mass491 of SPLIT_mixed_pair_repair491 and no open leaf: it repeats the
assembly of SPLIT_principal_arc_mass491 with the proved Fejer majorant.
No statement on main is changed.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.SPLIT_principal_arc_mass491
import LeanLab.BHP1997.Gallagher605

namespace LeanLab.Linnik1951

open Finset MeasureTheory Filter Topology

/-- P0093 page 160 equation 5.5, the Fejer majorant step, Gallagher 1970, A large sieve
density estimate near sigma = 1, Lemma 1, and Montgomery, Topics in multiplicative number
theory, Lemma 1.9: a full proof of the leaf fejer_arc_majorant1129 with exactly its
statement and the constant pi^2. -/
theorem fejer_arc_majorant1129_proved : type_of% fejer_arc_majorant1129 := by
  refine ⟨Real.pi ^ 2, by positivity, fun N hN q _ T hT H hH => ?_⟩
  choose c hc0 hc1 hc using fun p : Nat.Primes => principal_coeff1129 q N p
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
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
  exact le_of_tendsto' hlim (fun s => fejer_finite1129 N hN T hT H hH c hc0 hc1 s)

/-- P0093 page 160 equation 5.5, the principal arc mass: the exact statement of the leaf
principal_arc_mass491 of SPLIT_mixed_pair_repair491, now with no open leaf. The proof is
the assembly principal_arc_mass491_split of SPLIT_principal_arc_mass491 with the proved
Fejer majorant fejer_arc_majorant1129_proved in place of the leaf, together with the
proved Brun Titchmarsh bound and the proved damped Chebyshev bound. Gallagher 1970
Lemma 1, Montgomery and Vaughan 1973 Theorem 2 with a weaker constant. -/
theorem principal_arc_mass491_proved :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) →
        (∫ z in -(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..
            (1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
          ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ ^ 2) ≤
          C * (N : ℝ) / Real.log N ^ 2 := by
  obtain ⟨C0, hC0, hA⟩ := fejer_arc_majorant1129_proved
  obtain ⟨C1, hC1, hB⟩ := brun_titchmarsh_interval1129
  obtain ⟨C2, hC2, hCh⟩ := damped_prime_sum1129
  refine ⟨14 * C0 * C1 * C2, by positivity, 128, ?_⟩
  intro N hN q hq _hqQ
  have hNr : (128 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  have hqr : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  -- N^(1/7) is at least 2
  have h128 : (128 : ℝ) ^ (1 / 7 : ℝ) = 2 := by
    have h7 : (128 : ℝ) = (2 : ℝ) ^ (7 : ℝ) := by
      rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    rw [h7, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hroot : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) := by
    rw [← h128]
    exact Real.rpow_le_rpow (by norm_num) hNr.le (by norm_num)
  set R : ℝ := (N : ℝ) ^ (1 / 7 : ℝ) with hR
  set X : ℝ := (q : ℝ) * R with hX
  have hRpos : 0 < R := by linarith
  have hXR : R ≤ X := by
    have := mul_le_mul_of_nonneg_right hqr hRpos.le
    simpa [hX] using this
  have hX2 : (2 : ℝ) ≤ X := le_trans hroot hXR
  have hXpos : 0 < X := by linarith
  have hT : 0 < 1 / X := by positivity
  set H : ℕ := ⌈X⌉₊ with hH
  have hHX : X ≤ (H : ℝ) := Nat.le_ceil X
  have hH1 : 1 / (1 / X) ≤ (H : ℝ) := by rw [one_div_one_div]; exact hHX
  have hHlt : (H : ℝ) < X + 1 := Nat.ceil_lt_add_one hXpos.le
  have hH2X : (H : ℝ) ≤ 2 * X := by linarith
  have hH2r : (2 : ℝ) ≤ (H : ℝ) := le_trans hX2 hHX
  have hH2 : 2 ≤ H := by exact_mod_cast hH2r
  have hlogR : Real.log R = (1 / 7 : ℝ) * Real.log N := by
    rw [hR, Real.log_rpow hNpos]
  have hlogH : (1 / 7 : ℝ) * Real.log N ≤ Real.log H := by
    rw [← hlogR]
    exact Real.log_le_log hRpos (le_trans hXR hHX)
  have hlog7 : 0 < (1 / 7 : ℝ) * Real.log N := by positivity
  set K : ℝ := C1 * (2 * X) / ((1 / 7 : ℝ) * Real.log N) with hK
  have hKnn : 0 ≤ K := by positivity
  have hcount : ∀ x : ℕ,
      (((Finset.Icc x (x + H)).filter Nat.Prime).card : ℝ) ≤ K := by
    intro x
    refine le_trans (hB x H hH2) ?_
    refine div_le_div₀ (by positivity) ?_ hlog7 hlogH
    exact mul_le_mul_of_nonneg_left hH2X hC1.le
  have hg := summable_damped_prime1129 N hN1
  have hterm : ∀ p : Nat.Primes,
      Real.exp (-(2 * ((p : ℕ) : ℝ)) / N) *
          (((Finset.Icc (p : ℕ) ((p : ℕ) + H)).filter Nat.Prime).card : ℝ) ≤
        Real.exp (-(2 * ((p : ℕ) : ℝ)) / N) * K := fun p =>
    mul_le_mul_of_nonneg_left (hcount p) (Real.exp_pos _).le
  have hf : Summable (fun p : Nat.Primes => Real.exp (-(2 * ((p : ℕ) : ℝ)) / N) *
      (((Finset.Icc (p : ℕ) ((p : ℕ) + H)).filter Nat.Prime).card : ℝ)) :=
    Summable.of_nonneg_of_le (fun p => by positivity) hterm (hg.mul_right K)
  have hsum : (∑' p : Nat.Primes, Real.exp (-(2 * ((p : ℕ) : ℝ)) / N) *
      (((Finset.Icc (p : ℕ) ((p : ℕ) + H)).filter Nat.Prime).card : ℝ)) ≤
      (C2 * (N : ℝ) / Real.log N) * K := by
    calc _ ≤ ∑' p : Nat.Primes, Real.exp (-(2 * ((p : ℕ) : ℝ)) / N) * K :=
          hf.tsum_le_tsum hterm (hg.mul_right K)
      _ = (∑' p : Nat.Primes, Real.exp (-(2 * ((p : ℕ) : ℝ)) / N)) * K := tsum_mul_right
      _ ≤ (C2 * (N : ℝ) / Real.log N) * K :=
          mul_le_mul_of_nonneg_right (hCh N hN2) hKnn
  have hmain := hA N hN1 q hq (1 / X) hT H hH1
  refine le_trans hmain ?_
  have hstep : C0 * (1 / X) * ((C2 * (N : ℝ) / Real.log N) * K) =
      14 * C0 * C1 * C2 * (N : ℝ) / Real.log N ^ 2 := by
    rw [hK]
    field_simp
    ring
  rw [← hstep]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

end LeanLab.Linnik1951

#print axioms LeanLab.Linnik1951.principal_arc_mass491_proved
#print axioms LeanLab.Linnik1951.fejer_arc_majorant1129_proved
#print axioms LeanLab.Linnik1951.fejer_finite1129
#print axioms LeanLab.Linnik1951.summable_pair_weight1129
#print axioms LeanLab.Linnik1951.principal_coeff1129
#print axioms LeanLab.Linnik1951.summable_damped_prime_half1129

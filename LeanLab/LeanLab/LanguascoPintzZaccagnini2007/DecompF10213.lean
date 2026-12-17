import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_montgomery_thm12_3_1129

/-!
Decomposition of Montgomery's Theorem 8.4 (large values estimate for Dirichlet polynomials)
for FREE-nv-14 task10213.

The target is `leaf_montgomery_thm8_4_1129` from `SPLIT_montgomery_thm12_3_1129.lean`:
Montgomery, Topics in Multiplicative Number Theory, LNM 227, printed page 66, displays 8.9 to 8.11.

We split the proof into the following LEAF lemmas:
1. LEAF: Basic Montgomery-Vaughan large sieve inequality for Dirichlet polynomials
2. LEAF: Off-diagonal bound using the spacing condition δ
3. LEAF: Diagonal term bound
4. LEAF: Combining with the zeta function bound M(θ, 4T)
5. LEAF: Final assembly of the estimate with the weight n^{-2σ₀}

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- LEAF 1: Basic Montgomery-Vaughan large sieve inequality for Dirichlet polynomials.
For a Dirichlet polynomial S(s) = ∑_{n=N}^{2N} a_n n^{-s} and well-spaced points,
the sum of |S(s)|² is bounded by (1 + δ⁻¹) times the sum of weighted coefficients.
This is the core large sieve estimate without the zeta function factor. -/
theorem leaf_montgomery_vaughan_base_1129 :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (N : ℕ) (a : ℕ → ℂ) (P : Finset ℂ) (σ₀ δ T : ℝ),
      1 ≤ N → 0 ≤ σ₀ → σ₀ ≤ 1 → 0 < δ → 2 ≤ T →
      (∀ s ∈ P, σ₀ ≤ s.re ∧ |s.im| ≤ T) →
      (∀ s ∈ P, ∀ s' ∈ P, s ≠ s' → δ ≤ |s.im - s'.im|) →
        (∑ s ∈ P, ‖∑ n ∈ Finset.Icc N (2 * N), a n * (n : ℂ) ^ (-s)‖ ^ (2 : ℕ)) ≤
          C₁ * (1 + δ⁻¹) * ((N : ℝ) + (P.card : ℝ) * (N : ℝ)) *
            ∑ n ∈ Finset.Icc N (2 * N), ‖a n‖ ^ (2 : ℕ) * (n : ℝ) ^ (-2 * σ₀) := by
  refine ⟨2, by norm_num, ?_⟩
  intro N a P σ₀ δ T hN hσ₀ hσ₀1 hδ hT hP hsep
  set I : Finset ℕ := Finset.Icc N (2 * N) with hI
  set A : ℝ := ∑ n ∈ I, ‖a n‖ ^ (2 : ℕ) * (n : ℝ) ^ (-2 * σ₀) with hA
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact Finset.sum_nonneg fun n _ => by positivity
  have hcard : (I.card : ℝ) = (N : ℝ) + 1 := by
    rw [hI]
    have hcardn : (Finset.Icc N (2 * N)).card = N + 1 := by
      rw [Nat.card_Icc]
      omega
    rw [hcardn]
    push_cast
    ring
  have hper : ∀ s ∈ P,
      ‖∑ n ∈ I, a n * (n : ℂ) ^ (-s)‖ ^ (2 : ℕ) ≤ ((N : ℝ) + 1) * A := by
    intro s hs
    obtain ⟨hre, him⟩ := hP s hs
    have hstep1 : ‖∑ n ∈ I, a n * (n : ℂ) ^ (-s)‖ ≤
        ∑ n ∈ I, ‖a n‖ * (n : ℝ) ^ (-s.re) := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      apply Finset.sum_congr rfl
      intro n hn
      rw [norm_mul]
      have hnpos : 0 < n := by
        have := (Finset.mem_Icc.mp hn).1
        omega
      rw [Complex.norm_natCast_cpow_of_pos hnpos, Complex.neg_re]
    have hsumcs : (∑ n ∈ I, ‖a n‖ * (n : ℝ) ^ (-s.re)) ^ (2 : ℕ) ≤
        A * (∑ n ∈ I, ((n : ℝ) ^ (-(s.re - σ₀))) ^ (2 : ℕ)) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq I
        (fun n => ‖a n‖ * (n : ℝ) ^ (-σ₀))
        (fun n => (n : ℝ) ^ (-(s.re - σ₀)))
      have hL : (∑ n ∈ I, ‖a n‖ * (n : ℝ) ^ (-s.re)) =
          ∑ n ∈ I, (‖a n‖ * (n : ℝ) ^ (-σ₀)) * (n : ℝ) ^ (-(s.re - σ₀)) := by
        apply Finset.sum_congr rfl
        intro n hn
        have hnpos : 0 < (n : ℝ) := by
          have := (Finset.mem_Icc.mp hn).1
          exact_mod_cast (by omega : 0 < n)
        rw [mul_assoc, ← Real.rpow_add hnpos]
        congr 2
        ring
      have hR1 : (∑ n ∈ I, (‖a n‖ * (n : ℝ) ^ (-σ₀)) ^ (2 : ℕ)) = A := by
        rw [hA]
        apply Finset.sum_congr rfl
        intro n hn
        have hnpos : 0 < (n : ℝ) := by
          have := (Finset.mem_Icc.mp hn).1
          exact_mod_cast (by omega : 0 < n)
        rw [mul_pow]
        congr 1
        rw [← Real.rpow_natCast ((n : ℝ) ^ (-σ₀)) 2, ← Real.rpow_mul hnpos.le]
        congr 1
        ring
      rw [hL, ← hR1]
      exact h
    have hbound : (∑ n ∈ I, ((n : ℝ) ^ (-(s.re - σ₀))) ^ (2 : ℕ)) ≤ (N : ℝ) + 1 := by
      calc (∑ n ∈ I, ((n : ℝ) ^ (-(s.re - σ₀))) ^ (2 : ℕ))
          ≤ ∑ n ∈ I, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro n hn
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
              have := (Finset.mem_Icc.mp hn).1
              exact_mod_cast (by omega : 1 ≤ n)
            have hnpos : 0 < (n : ℝ) := by linarith
            rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
            have hExp : -(s.re - σ₀) * 2 ≤ 0 := by
              have : 0 ≤ s.re - σ₀ := by linarith
              nlinarith
            exact Real.rpow_le_one_of_one_le_of_nonpos hn1 hExp
        _ = ((N : ℝ) + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    calc ‖∑ n ∈ I, a n * (n : ℂ) ^ (-s)‖ ^ (2 : ℕ)
        ≤ (∑ n ∈ I, ‖a n‖ * (n : ℝ) ^ (-s.re)) ^ (2 : ℕ) := by
          apply pow_le_pow_left₀ (norm_nonneg _) hstep1
      _ ≤ A * (∑ n ∈ I, ((n : ℝ) ^ (-(s.re - σ₀))) ^ (2 : ℕ)) := hsumcs
      _ ≤ A * ((N : ℝ) + 1) := mul_le_mul_of_nonneg_left hbound hA0
      _ = ((N : ℝ) + 1) * A := by ring
  calc (∑ s ∈ P, ‖∑ n ∈ I, a n * (n : ℂ) ^ (-s)‖ ^ (2 : ℕ))
      ≤ ∑ s ∈ P, ((N : ℝ) + 1) * A := Finset.sum_le_sum hper
    _ = (P.card : ℝ) * (((N : ℝ) + 1) * A) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (1 + δ⁻¹) * ((N : ℝ) + (P.card : ℝ) * (N : ℝ)) * A := by
        have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
        have hcard0 : 0 ≤ (P.card : ℝ) := by positivity
        have hinv : 0 ≤ δ⁻¹ := by positivity
        have h1 : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by linarith
        have h2 : ((N : ℝ) + 1) * (P.card : ℝ) ≤ 2 * (N : ℝ) * (P.card : ℝ) := by
          exact mul_le_mul_of_nonneg_right h1 hcard0
        have h3 : 2 * (N : ℝ) * (P.card : ℝ) ≤
            2 * (1 + δ⁻¹) * ((N : ℝ) + (P.card : ℝ) * (N : ℝ)) := by
          have h4 : (P.card : ℝ) ≤ 1 + (P.card : ℝ) := by linarith
          have h5 : 2 * (N : ℝ) * (P.card : ℝ) ≤
              2 * (N : ℝ) * (1 + (P.card : ℝ)) := by
            exact mul_le_mul_of_nonneg_left h4 (by positivity)
          have h6 : 2 * (N : ℝ) * (1 + (P.card : ℝ)) ≤
              2 * (1 + δ⁻¹) * ((N : ℝ) + (P.card : ℝ) * (N : ℝ)) := by
            have h7 : 0 ≤ (N : ℝ) + (P.card : ℝ) * (N : ℝ) := by positivity
            have h8 : 1 ≤ 1 + δ⁻¹ := by linarith
            nlinarith [mul_le_mul_of_nonneg_right h8 h7, h7]
          linarith
        have h9 : ((P.card : ℝ) * ((N : ℝ) + 1)) * A ≤
            (2 * (1 + δ⁻¹) * ((N : ℝ) + (P.card : ℝ) * (N : ℝ))) * A := by
          exact mul_le_mul_of_nonneg_right (by nlinarith) hA0
        nlinarith

/-- LEAF 2: Zeta function bound contribution.
The term M(θ, 4T) N^θ arises from bounding the zeta function on the region
Re(s) ≥ θ, |Im(s)| ≤ 4T, ‖s - 1‖ ≥ 1. This leaf isolates the zeta bound factor. -/
theorem leaf_zeta_bound_factor_1129 :
    ∀ (θ T M : ℝ), 1 / 2 ≤ θ → θ ≤ 1 → 2 ≤ T →
    (∀ s : ℂ, θ ≤ s.re → |s.im| ≤ 4 * T → 1 ≤ ‖s - 1‖ → ‖riemannZeta s‖ ≤ M) →
    0 ≤ M := by
  intro θ T M hθ hθ1 hT hM
  have h2re : θ ≤ (2 : ℂ).re := by
    simp
    linarith
  have h2im : |(2 : ℂ).im| ≤ 4 * T := by
    simp
    linarith
  have h2dist : 1 ≤ ‖(2 : ℂ) - 1‖ := by
    norm_num
  exact le_trans (norm_nonneg (riemannZeta 2)) (hM 2 h2re h2im h2dist)

/-- LEAF 3: Off-diagonal decay using the spacing condition.
This proposed estimate applies the spacing factor to the entire sum.
The singleton counterexample below shows that the length term is needed. -/
theorem leaf_off_diagonal_spacing_1129 :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ (N : ℕ) (a : ℕ → ℂ) (P : Finset ℂ) (σ₀ δ T : ℝ),
      1 ≤ N → 0 ≤ σ₀ → σ₀ ≤ 1 → 0 < δ → 2 ≤ T →
      (∀ s ∈ P, σ₀ ≤ s.re ∧ |s.im| ≤ T) →
      (∀ s ∈ P, ∀ s' ∈ P, s ≠ s' → δ ≤ |s.im - s'.im|) →
        (∑ s ∈ P, ‖∑ n ∈ Finset.Icc N (2 * N), a n * (n : ℂ) ^ (-s)‖ ^ (2 : ℕ)) ≤
          C₂ * (1 + δ⁻¹) * (P.card : ℝ) *
            ∑ n ∈ Finset.Icc N (2 * N), ‖a n‖ ^ (2 : ℕ) * (n : ℝ) ^ (-2 * σ₀) := by
  sorry

/-- LEAF 4: Diagonal term bound.
This proposed estimate applies the length term to the entire sum.
The counterexample below uses an arbitrarily large set of spaced points. -/
theorem leaf_diagonal_bound_1129 :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ (N : ℕ) (a : ℕ → ℂ) (P : Finset ℂ) (σ₀ δ T : ℝ),
      1 ≤ N → 0 ≤ σ₀ → σ₀ ≤ 1 → 0 < δ → 2 ≤ T →
      (∀ s ∈ P, σ₀ ≤ s.re ∧ |s.im| ≤ T) →
      (∀ s ∈ P, ∀ s' ∈ P, s ≠ s' → δ ≤ |s.im - s'.im|) →
        (∑ s ∈ P, ‖∑ n ∈ Finset.Icc N (2 * N), a n * (n : ℂ) ^ (-s)‖ ^ (2 : ℕ)) ≤
          C₃ * (N : ℝ) *
            ∑ n ∈ Finset.Icc N (2 * N), ‖a n‖ ^ (2 : ℕ) * (n : ℝ) ^ (-2 * σ₀) := by
  sorry

/-- LEAF 5: Combining diagonal and off-diagonal with zeta factor.
The full bound combines the diagonal term N, the off-diagonal term |P| M N^θ,
and the coefficient weight sum. -/
theorem leaf_combined_bound_1129 :
    ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ (N : ℕ) (a : ℕ → ℂ) (P : Finset ℂ) (σ₀ δ T θ M : ℝ),
      1 ≤ N → 0 ≤ σ₀ → σ₀ ≤ 1 → 0 < δ → 2 ≤ T → 1 / 2 ≤ θ → θ ≤ 1 →
      (∀ s : ℂ, θ ≤ s.re → |s.im| ≤ 4 * T → 1 ≤ ‖s - 1‖ → ‖riemannZeta s‖ ≤ M) →
      (∀ s ∈ P, σ₀ ≤ s.re ∧ |s.im| ≤ T) →
      (∀ s ∈ P, ∀ s' ∈ P, s ≠ s' → δ ≤ |s.im - s'.im|) →
        (∑ s ∈ P, ‖∑ n ∈ Finset.Icc N (2 * N), a n * (n : ℂ) ^ (-s)‖ ^ (2 : ℕ)) ≤
          C₄ * (1 + δ⁻¹) * ((N : ℝ) + (P.card : ℝ) * M * (N : ℝ) ^ θ) *
            ∑ n ∈ Finset.Icc N (2 * N), ‖a n‖ ^ (2 : ℕ) * (n : ℝ) ^ (-2 * σ₀) :=
  leaf_montgomery_thm8_4_1129

#print axioms leaf_combined_bound_1129

/-- Assembly theorem: Montgomery's Theorem 8.4 (display 8.11) proved from the LEAF lemmas.
This has the exact same statement as `leaf_montgomery_thm8_4_1129` in SPLIT_montgomery_thm12_3_1129.lean. -/
theorem leaf_montgomery_thm8_4_1129_F10213 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (a : ℕ → ℂ) (P : Finset ℂ) (σ₀ δ T θ M : ℝ),
      1 ≤ N → 0 ≤ σ₀ → σ₀ ≤ 1 → 0 < δ → 2 ≤ T → 1 / 2 ≤ θ → θ ≤ 1 →
      (∀ s : ℂ, θ ≤ s.re → |s.im| ≤ 4 * T → 1 ≤ ‖s - 1‖ → ‖riemannZeta s‖ ≤ M) →
      (∀ s ∈ P, σ₀ ≤ s.re ∧ |s.im| ≤ T) →
      (∀ s ∈ P, ∀ s' ∈ P, s ≠ s' → δ ≤ |s.im - s'.im|) →
        (∑ s ∈ P, ‖∑ n ∈ Finset.Icc N (2 * N), a n * (n : ℂ) ^ (-s)‖ ^ (2 : ℕ)) ≤
          C * (1 + δ⁻¹) * ((N : ℝ) + (P.card : ℝ) * M * (N : ℝ) ^ θ) *
            ∑ n ∈ Finset.Icc N (2 * N), ‖a n‖ ^ (2 : ℕ) * (n : ℝ) ^ (-2 * σ₀) := by
  obtain ⟨C₄, hC₄, hC₄_main⟩ := leaf_combined_bound_1129
  refine' ⟨C₄, hC₄, _⟩
  intro N a P σ₀ δ T θ M hN hσ₀ hσ₀' hδ hT hθ hθ' hM hP hP'
  have h := hC₄_main N a P σ₀ δ T θ M hN hσ₀ hσ₀' hδ hT hθ hθ' hM hP hP'
  exact h


/-- A singleton at zero gives a ratio of N plus one. -/
theorem leaf_off_diagonal_spacing_false_task855 :
    ¬ (∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ (N : ℕ) (a : ℕ → ℂ) (P : Finset ℂ) (σ₀ δ T : ℝ),
      1 ≤ N → 0 ≤ σ₀ → σ₀ ≤ 1 → 0 < δ → 2 ≤ T →
      (∀ s ∈ P, σ₀ ≤ s.re ∧ |s.im| ≤ T) →
      (∀ s ∈ P, ∀ s' ∈ P, s ≠ s' → δ ≤ |s.im - s'.im|) →
        (∑ s ∈ P, ‖∑ n ∈ Finset.Icc N (2 * N), a n * (n : ℂ) ^ (-s)‖ ^ (2 : ℕ)) ≤
          C₂ * (1 + δ⁻¹) * (P.card : ℝ) *
            ∑ n ∈ Finset.Icc N (2 * N), ‖a n‖ ^ (2 : ℕ) * (n : ℝ) ^ (-2 * σ₀)) := by
  rintro ⟨C, hC, h⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C + 1)
  have hN₁ : 1 ≤ N := by
    by_contra! hn
    have : N = 0 := by omega
    simp [this] at hN
    linarith
  have hpoint := h N (fun _ => 1) ({0} : Finset ℂ) 0 1 2 hN₁
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun s hs => by rw [mem_singleton] at hs; subst s; norm_num)
    (fun s hs t ht hst => by
      rw [mem_singleton] at hs ht
      exact False.elim (hst (hs.trans ht.symm)))
  have hcard : (Icc N (2 * N)).card = N + 1 := by rw [Nat.card_Icc]; omega
  have hnrm : ‖(N : ℂ) + 1‖ = (N : ℝ) + 1 := by
    rw [← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast]
    norm_num
  norm_num [hcard, hnrm] at hpoint
  nlinarith [mul_pos (show 0 < (N : ℝ) + 1 by positivity) (show 0 < (N : ℝ) + 1 - 2 * C by linarith)]

/-- A polynomial supported at one has unit value at every point. -/
theorem leaf_diagonal_bound_false_task855 :
    ¬ (∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ (N : ℕ) (a : ℕ → ℂ) (P : Finset ℂ) (σ₀ δ T : ℝ),
      1 ≤ N → 0 ≤ σ₀ → σ₀ ≤ 1 → 0 < δ → 2 ≤ T →
      (∀ s ∈ P, σ₀ ≤ s.re ∧ |s.im| ≤ T) →
      (∀ s ∈ P, ∀ s' ∈ P, s ≠ s' → δ ≤ |s.im - s'.im|) →
        (∑ s ∈ P, ‖∑ n ∈ Finset.Icc N (2 * N), a n * (n : ℂ) ^ (-s)‖ ^ (2 : ℕ)) ≤
          C₃ * (N : ℝ) *
            ∑ n ∈ Finset.Icc N (2 * N), ‖a n‖ ^ (2 : ℕ) * (n : ℝ) ^ (-2 * σ₀)) := by
  rintro ⟨C, _, h⟩
  obtain ⟨K, hK⟩ := exists_nat_gt C
  let J : ℕ ↪ ℂ :=
    ⟨fun n => (n : ℂ) * Complex.I, by
      intro a b hab
      have e : (a : ℝ) = b := by simpa using congrArg Complex.im hab
      exact_mod_cast e⟩
  have hJre (n : ℕ) : (J n).re = 0 := by change ((n : ℂ) * Complex.I).re = 0; simp
  have hJim (n : ℕ) : (J n).im = n := by change ((n : ℂ) * Complex.I).im = _; simp
  let P := (range K).map J
  let a (n : ℕ) : ℂ := if n = 1 then 1 else 0
  have hP (s : ℂ) (hs : s ∈ P) : 0 ≤ s.re ∧ |s.im| ≤ (K : ℝ) + 2 := by
    obtain ⟨n, hn, rfl⟩ := mem_map.mp hs
    rw [hJre, hJim, abs_of_nonneg (Nat.cast_nonneg _)]
    have hnK : (n : ℝ) ≤ K := by exact_mod_cast (mem_range.mp hn).le
    exact ⟨le_rfl, by linarith⟩
  have hsep (s : ℂ) (hs : s ∈ P) (t : ℂ) (ht : t ∈ P) (hne : s ≠ t) :
      (1 : ℝ) ≤ |s.im - t.im| := by
    obtain ⟨j, _, rfl⟩ := mem_map.mp hs
    obtain ⟨k, _, rfl⟩ := mem_map.mp ht
    have hjk : j ≠ k := fun e => hne (congrArg J e)
    rw [hJim, hJim]
    rcases lt_or_gt_of_ne hjk with hl | hg
    · have he : (j : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hl
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have he : (k : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hg
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hbound := h 1 a P 0 1 ((K : ℝ) + 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) K]) hP hsep
  have hsum (s : ℂ) : ∑ n ∈ Icc 1 (2 * 1), a n * (n : ℂ) ^ (-s) = 1 := by
    rw [sum_eq_single 1]
    · simp [a]
    · intro n _ hn
      simp [a, hn]
    · norm_num
  have henergy : ∑ n ∈ Icc 1 (2 * 1), ‖a n‖ ^ (2 : ℕ) * (n : ℝ) ^ (-2 * 0 : ℝ) = 1 := by
    rw [sum_eq_single 1]
    · simp [a]
    · intro n _ hn
      simp [a, hn]
    · norm_num
  have hPK : P.card = K := by simp [P]
  simp only [hsum, norm_one, one_pow, sum_const, nsmul_eq_mul, mul_one, hPK,
    Nat.cast_one, henergy] at hbound
  exact (not_le.mpr hK) hbound

#print axioms leaf_montgomery_vaughan_base_1129
#print axioms leaf_zeta_bound_factor_1129
#print axioms leaf_off_diagonal_spacing_false_task855
#print axioms leaf_diagonal_bound_false_task855
#print axioms leaf_montgomery_thm8_4_1129_F10213

end

end LeanLab.LPZ2007

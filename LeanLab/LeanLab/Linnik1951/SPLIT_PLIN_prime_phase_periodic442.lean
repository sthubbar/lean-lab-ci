import Mathlib

/-- The target `prime_phase_periodic442` of `SPLIT_prime_class_split442` is false as stated.
The expression `((p : ℕ) % q : ℝ)` elaborates as the real remainder `(↑p : ℝ) % ↑q` of the
Euclidean domain structure on a field, which is `0`, not the natural number remainder. With
`q = 3`, `a = 1`, `z = 0`, `p = 2` the claim becomes `exp (-(2 π (1/3) 2) I) = 1`. -/
theorem not_prime_phase_periodic442_plin :
    ¬ (∀ (q : ℕ) (_ : 2 ≤ q) (a : ℕ) (z : ℝ) (p : Nat.Primes),
    Complex.exp ((-(2 * Real.pi * ((a : ℝ) / q + z) * ((p : ℕ) : ℝ)) : ℝ) * Complex.I) =
      Complex.exp ((-(2 * Real.pi * (((a : ℝ) * (((p : ℕ) % q) : ℝ)) / (q : ℝ))) : ℝ) * Complex.I) * Complex.exp ((-(2 * Real.pi * z * ((p : ℕ) : ℝ)) : ℝ) * Complex.I)) := by
  intro h
  have h1 := h 3 (by norm_num) 1 0 ⟨2, Nat.prime_two⟩
  have hm : (((2:ℕ) : ℝ) % ((3:ℕ) : ℝ)) = 0 := by
    rw [EuclideanDomain.mod_eq_sub_mul_div]
    field_simp
    ring
  simp only [Nat.cast_one, Nat.cast_ofNat] at h1 
  have hm' : ((2:ℝ) % 3) = 0 := by exact_mod_cast hm
  rw [hm'] at h1
  simp at h1
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    have := Real.pi_ne_zero
    simp [this, Complex.I_ne_zero]
  have h3 : ((3 * n + 2 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) = 0 := by
    push_cast
    linear_combination (-3) * hn
  have h4 := (mul_eq_zero.1 h3).resolve_right hpi
  have h5 : (3 * n + 2 : ℤ) = 0 := by exact_mod_cast h4
  omega

#print axioms not_prime_phase_periodic442_plin

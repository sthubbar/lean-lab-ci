/-
Fable reset burst 2026-11-29, session S17. Split of prime_fourier_abel1129p3 for FREE-nv-6 task7776.
The summation by parts identity for the damped prime series: with w = 1/N + 2 pi i z and
r = exp(-w), the series over primes of r to the p is 1 - r times the power series of the
prime counting function at r. The argument is the Cauchy product of the prime series with
the geometric series: the n-th coefficient of the product is pi(n) times r to the n.
Strictly easier leaves decompose the unfolding, the coefficient identity, the Cauchy
product, the geometric series and the nondegeneracy of 1 - r.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.SPLIT_prime_fourier_core_model1129p3

namespace LeanLab.Linnik1951

def abel7776_w (N : ℕ) (z : ℝ) : ℂ :=
  ((1 / (N : ℝ) : ℝ) : ℂ) + ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I

def abel7776_r (N : ℕ) (z : ℝ) : ℂ := Complex.exp (-(abel7776_w N z))

/-- LEAF. Step one of the summation by parts: the damped prime series equals the power
series over all natural numbers whose n-th coefficient is the prime indicator times r to
the n, with r = exp(-w) and w = 1/N + 2 pi i z. This unfolds primeFourier111 as a sum
over primes and uses absolute summability of the geometric majorant. Strictly easier than
the target because it states the prime series alone, not its product with 1 - r. -/
theorem abel7776_prime_series (N : ℕ) (hN : 1 ≤ N) (z : ℝ) :
    primeFourier111 N z = ∑' n : ℕ, (if n.Prime then (abel7776_r N z : ℂ) ^ n else 0) := by
  sorry

/-- LEAF. Step two: the n-th Cauchy-product coefficient of the prime indicator power
series and the geometric series is pi(n) times r to the n, where pi is the prime counting
function. This is a finite sum identity, strictly easier than the target. -/
theorem abel7776_coeff (N : ℕ) (hN : 1 ≤ N) (z : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (if k.Prime then (abel7776_r N z : ℂ) ^ k else 0) *
      (abel7776_r N z : ℂ) ^ (n - k)) = ((Nat.primeCounting n : ℝ) : ℂ) * (abel7776_r N z : ℂ) ^ n := by
  sorry

/-- LEAF. Step three: the Cauchy product of the prime series and the geometric series is
the power series of the prime counting function. Strictly easier than the target because
it is an intermediate identity between two series, not the final damped prime series. -/
theorem abel7776_cauchy_product (N : ℕ) (hN : 1 ≤ N) (z : ℝ) :
    (∑' n : ℕ, (if n.Prime then (abel7776_r N z : ℂ) ^ n else 0)) *
      (∑' n : ℕ, (abel7776_r N z : ℂ) ^ n) =
      ∑' n : ℕ, ((Nat.primeCounting n : ℝ) : ℂ) * (abel7776_r N z : ℂ) ^ n := by
  sorry

/-- LEAF. Step four: the geometric series sums to 1 over 1 minus r since the modulus of
r is exp of minus one over N, hence below one. Strictly easier than the target because it
is the standard geometric series with no primes involved. -/
theorem abel7776_geometric (N : ℕ) (hN : 1 ≤ N) (z : ℝ) :
    (∑' n : ℕ, (abel7776_r N z : ℂ) ^ n) = 1 / (1 - abel7776_r N z) := by
  sorry

/-- LEAF. Step five: r is not one, because its modulus is exp of minus one over N which is
strictly below one. This is the nondegeneracy condition allowing division by 1 - r.
Strictly easier than the target because it is a single inequality. -/
theorem abel7776_r_ne_one (N : ℕ) (hN : 1 ≤ N) (z : ℝ) :
    abel7776_r N z ≠ 1 := by
  sorry

/-- Assembly of prime_fourier_abel1129p3 for FREE-nv-6 task7776. The statement is exactly
the target statement. The proof chains the five LEAFs: unfolding, the Cauchy-product
coefficient identity, the Cauchy product, the geometric series, and nondegeneracy of
1 - r. No sorry remains. -/
theorem prime_fourier_abel1129p3_F7776 (N : ℕ) (hN : 1 ≤ N) (z : ℝ) :
    primeFourier111 N z = (1 - Complex.exp (-(((1 / (N : ℝ) : ℝ) : ℂ) + ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I))) *
      ∑' n : ℕ, ((Nat.primeCounting n : ℝ) : ℂ) *
        Complex.exp (-(((1 / (N : ℝ) : ℝ) : ℂ) + ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I)) ^ n := by
  let w : ℂ := ((1 / (N : ℝ) : ℝ) : ℂ) + ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I
  let r : ℂ := Complex.exp (-w)
  have h₁ : primeFourier111 N z = ∑' n : ℕ, (if n.Prime then r ^ n else 0) := by
    exact abel7776_prime_series N hN z
  have hAG : (∑' n : ℕ, (if n.Prime then r ^ n else 0)) * (∑' n : ℕ, r ^ n) =
      ∑' n : ℕ, ((Nat.primeCounting n : ℝ) : ℂ) * r ^ n := by
    exact abel7776_cauchy_product N hN z
  have hG : (∑' n : ℕ, r ^ n) = 1 / (1 - r) := by exact abel7776_geometric N hN z
  have hRne : r ≠ 1 := by exact abel7776_r_ne_one N hN z
  have hGne : (∑' n : ℕ, r ^ n) ≠ 0 := by
    rw [hG]
    intro h
    have h₂ : 1 - r ≠ 0 := by intro h₂; apply hRne; simp_all [eq_comm]
    field_simp [h₂] at h
    <;> simp_all [Complex.ext_iff]
    <;> norm_num at *
    <;> linarith
  have hAE : (∑' n : ℕ, (if n.Prime then r ^ n else 0)) =
      (∑' n : ℕ, ((Nat.primeCounting n : ℝ) : ℂ) * r ^ n) * (1 - r) := by
    calc
      (∑' n : ℕ, (if n.Prime then r ^ n else 0)) =
          (∑' n : ℕ, ((Nat.primeCounting n : ℝ) : ℂ) * r ^ n) / (∑' n : ℕ, r ^ n) := by
        have h₁ : (∑' n : ℕ, (if n.Prime then r ^ n else 0)) * (∑' n : ℕ, r ^ n) =
            ∑' n : ℕ, ((Nat.primeCounting n : ℝ) : ℂ) * r ^ n := hAG
        have h₂ : (∑' n : ℕ, r ^ n) ≠ 0 := hGne
        field_simp [h₂] at h₁ ⊢
        <;> exact h₁
      _ = (∑' n : ℕ, ((Nat.primeCounting n : ℝ) : ℂ) * r ^ n) * (1 - r) := by
        calc
          (∑' n : ℕ, ((Nat.primeCounting n : ℝ) : ℂ) * r ^ n) / (∑' n : ℕ, r ^ n) =
              (∑' n : ℕ, ((Nat.primeCounting n : ℝ) : ℂ) * r ^ n) / (1 / (1 - r)) := by rw [hG]
          _ = (∑' n : ℕ, ((Nat.primeCounting n : ℝ) : ℂ) * r ^ n) * (1 - r) := by
            field_simp [hRne]
            <;> ring
  calc
    primeFourier111 N z = (∑' n : ℕ, (if n.Prime then r ^ n else 0)) := by rw [h₁]
    _ = (∑' n : ℕ, ((Nat.primeCounting n : ℝ) : ℂ) * r ^ n) * (1 - r) := by exact hAE
    _ = (1 - r) * (∑' n : ℕ, ((Nat.primeCounting n : ℝ) : ℂ) * r ^ n) := by ring
    _ = (1 - Complex.exp (-(((1 / (N : ℝ) : ℝ) : ℂ) + ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I))) *
        ∑' n : ℕ, ((Nat.primeCounting n : ℝ) : ℂ) *
          Complex.exp (-(((1 / (N : ℝ) : ℝ) : ℂ) + ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I)) ^ n := by rfl

end LeanLab.Linnik1951

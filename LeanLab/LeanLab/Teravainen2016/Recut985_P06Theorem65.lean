/-
Teräväinen, arXiv:1611.08585v2, pages 23 to 29.
The upper switching estimate is divided into finite switching, linear sifting,
the convolution cut, evaluation of the model sum and error absorption.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.Recut981_P06Theorem65
import LeanLab.AlmostPrimeSums.Decomp1527b

open Finset Filter
open scoped Classical

namespace LeanLab.Teravainen2016
namespace P06

/-- The set of switching scales in display 6.3, inside the range of Hypothesis 6.4. -/
noncomputable def switchingScales985 (K b : ℤ) (X : ℕ) (σ : ℝ) : Finset ℕ :=
  (linArcScales K b X 1).filter fun ℓ =>
    ∃ p m : ℕ, p.Prime ∧ p % 4 = 3 ∧ 3 < p ∧
      (X : ℝ) ^ (1 / σ) ≤ p ∧ 0 < m ∧
      (∀ q ∈ m.primeFactors, q % 4 = 1) ∧ Nat.Coprime m (K.natAbs / Int.gcd (b - 1) K) ∧
      p ^ 2 * m ≤ 3 * K.natAbs * X ∧ ℓ = Int.gcd (b - 1) K * p * m

/-- Sifting primes for the switched sequence at the linear cutoff of display 6.6. -/
noncomputable def switchingPrimes985 (K : ℤ) (X ℓ : ℕ) : Finset ℕ :=
  (range ⌈(X : ℝ) ^ ((1 : ℝ) / 5)⌉₊).filter
    fun p => p.Prime ∧ 2 < p ∧ Nat.Coprime p (K.natAbs * ℓ)

/-- Indices remaining after sifting the switched sequence at the linear cutoff. -/
noncomputable def switchingSifted985 (K b : ℤ) (X ℓ : ℕ) : Finset ℕ :=
  (linArcPrimeIndices K b X ℓ 1).filter fun n =>
    ∀ p ∈ switchingPrimes985 K X ℓ, ¬ (p : ℤ) ∣ K * (n : ℤ) + b

/-- The model mass before multiplication by the linear sieve function in display 6.6. -/
noncomputable def switchingModel985 (K b : ℤ) (X : ℕ) (L : Finset ℕ) (ω : ℕ → ℝ) : ℝ :=
  ∑ ℓ ∈ L,
    (∏ p ∈ switchingPrimes985 K X ℓ, (1 - 1 / ((p : ℝ) - 1))) *
      ((K : ℝ) / (Nat.totient (K.natAbs / Int.gcd (b - 1) K) : ℝ)) *
      (∑ n ∈ win X, ω n / ((ℓ : ℝ) * Real.log ((K : ℝ) * n / ℓ)))

/-- The linear discrepancy of Hypothesis 6.4 evaluated on a scale weight. -/
noncomputable def switchingError985 (K b : ℤ) (X : ℕ) (ρ : ℝ)
    (u : ℕ → ℂ) (g : ℕ → ℂ) : ℝ :=
  ∑ d ∈ linArcModuli K X ρ, ‖discLin K b X u g d‖

/-- The class one multiplicative weight entering display 6.10 before the local correction. -/
noncomputable def switchingClassOneWeight985 (m : ℕ) : ℝ :=
  if 0 < m ∧ (∀ p ∈ m.primeFactors, p % 4 = 1) then
    ∏ p ∈ m.primeFactors, (1 - 1 / ((p : ℝ) - 1))⁻¹
  else 0

/-- The constant A divided by C sub four comma one in the mean value on page 28. -/
noncomputable def switchingClassOneConstant985 : ℝ :=
  (Real.sqrt (∏' p : ℕ, if p.Prime ∧ p % 4 = 3 then 1 - 1 / (p : ℝ) ^ 2 else 1) /
    (2 * Real.sqrt 2)) /
    (∏' p : ℕ, if p.Prime ∧ p % 4 = 1 then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1)

/-- The switched local factor in display 6.11 after cancelling the class one factors in f. -/
noncomputable def switchingLocal985 (K b : ℤ) : ℝ :=
  let δ := Int.gcd (b - 1) K
  let Q := K.natAbs / δ
  (K : ℝ) / ((δ : ℝ) * (Q.totient : ℝ)) *
    (∏ p ∈ K.natAbs.primeFactors.filter (fun p => p % 4 = 3), (1 - 1 / ((p : ℝ) - 1))⁻¹) *
    (∏ p ∈ K.natAbs.primeFactors.filter (fun p => p % 4 = 1 ∧ ¬ p ∣ Q),
      (1 - 1 / (p : ℝ))⁻¹)


private lemma prod_mod4_of_all_one_m3x9c (l : List ℕ) (h : ∀ p ∈ l, p % 4 = 1) :
    l.prod % 4 = 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.prod_cons]
      have ha : a % 4 = 1 := h a (by simp)
      have ht : t.prod % 4 = 1 := ih (fun p hp => h p (by simp [hp]))
      rw [Nat.mul_mod, ha, ht, one_mul]

private lemma prod_mod4_eq_of_all_one_or_three_m3x9c (l : List ℕ)
    (h : ∀ p ∈ l, p % 4 = 1 ∨ p % 4 = 3) :
    l.prod % 4 = (if l.countP (fun p => decide (p % 4 = 3)) % 2 = 0 then 1 else 3) := by
  induction l with
  | nil => simp
  | cons a t ih =>
      have ha := h a (by simp)
      have ht := ih (fun p hp => h p (by simp [hp]))
      have hcount : (a :: t).countP (fun p => decide (p % 4 = 3)) =
          t.countP (fun p => decide (p % 4 = 3)) + (if a % 4 = 3 then 1 else 0) := by
        rw [List.countP_cons]
        by_cases h3 : a % 4 = 3 <;> simp [h3]
      rw [hcount, List.prod_cons, Nat.mul_mod]
      rcases ha with h1 | h3
      · have h3n : a % 4 ≠ 3 := by omega
        rw [if_neg h3n, add_zero, h1, one_mul, Nat.mod_mod]
        exact ht
      · rw [if_pos h3, h3]
        let c := t.countP (fun p => decide (p % 4 = 3))
        have hc : c % 2 < 2 := Nat.mod_lt _ (by norm_num)
        by_cases hc0 : c % 2 = 0
        · have hc1 : (c + 1) % 2 ≠ 0 := by omega
          have htv : t.prod % 4 = 1 := by rw [ht, if_pos hc0]
          rw [htv, if_neg hc1]
        · have hc1 : (c + 1) % 2 = 0 := by omega
          have htv : t.prod % 4 = 3 := by rw [ht, if_neg hc0]
          rw [htv, if_pos hc1]


private lemma list_prod_filter_le_m3x9c (p : ℕ → Bool) (l : List ℕ)
    (h : ∀ x ∈ l, 1 ≤ x) : (l.filter p).prod ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
      have ha : 1 ≤ a := h a (by simp)
      have ht : (t.filter p).prod ≤ t.prod := ih (fun x hx => h x (by simp [hx]))
      by_cases hp : p a
      · rw [List.filter_cons_of_pos hp, List.prod_cons, List.prod_cons]
        exact Nat.mul_le_mul_left a ht
      · rw [List.filter_cons_of_neg hp]
        exact ht.trans (Nat.le_mul_of_pos_left t.prod (by omega))

private lemma list_prod_ge_pow_m3x9c (l : List ℕ) (z : ℝ) (hz : 0 ≤ z)
    (h : ∀ p ∈ l, z ≤ (p : ℝ)) : z ^ l.length ≤ (l.prod : ℝ) := by
  induction l with
  | nil => simp
  | cons a t ih =>
      have ha : z ≤ (a : ℝ) := h a (by simp)
      have ht : z ^ t.length ≤ (t.prod : ℝ) := ih (fun p hp => h p (by simp [hp]))
      have hzpow : 0 ≤ z ^ t.length := pow_nonneg hz _
      have htpos : 0 ≤ (t.prod : ℝ) := Nat.cast_nonneg _
      calc z ^ (a :: t).length = z * z ^ t.length := by
            rw [List.length_cons, pow_succ']
        _ ≤ (a : ℝ) * (t.prod : ℝ) := by
            apply mul_le_mul ha ht hzpow (le_trans hz ha)
        _ = ((a :: t).prod : ℝ) := by
            rw [List.prod_cons, Nat.cast_mul]

private lemma list_prod_pos_of_all_pos_m3x9c (l : List ℕ) (h : ∀ x ∈ l, 0 < x) :
    0 < l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.prod_cons]
      have ha : 0 < a := h a (by simp)
      have ht : 0 < t.prod := ih (fun x hx => h x (by simp [hx]))
      exact Nat.mul_pos ha ht

private lemma prime_dvd_list_prod_mem_m3x9c (R : List ℕ) (hR : ∀ p ∈ R, Nat.Prime p)
    {q : ℕ} (hq : Nat.Prime q) (hd : q ∣ R.prod) : q ∈ R := by
  induction R with
  | nil =>
      simp only [List.prod_nil] at hd
      have := Nat.le_of_dvd (by norm_num) hd
      have := hq.two_le
      omega
  | cons a t ih =>
      rw [List.prod_cons] at hd
      have hpa : Nat.Prime a := hR a (by simp)
      rcases hq.dvd_mul.mp hd with hqa | hqt
      · have hqa' : q = a := (Nat.prime_dvd_prime_iff_eq hq hpa).mp hqa
        subst hqa'
        simp
      · exact List.mem_cons_of_mem a (ih (fun p hp => hR p (by simp [hp])) hqt)


private lemma amenable_nat_data_m3x9c {K b : ℤ} (hAmen : Amenable K b)
    (hb0 : 0 ≤ b) (hbK : b < K) :
    0 < K ∧ 1 ≤ b ∧
    ∃ j t K0 U : ℕ, 0 < K0 ∧ 0 < U ∧ U % 4 = 1 ∧ U % 2 = 1 ∧ U % 3 ≠ 0 ∧
      K.natAbs = 2 ^ (j + 2) * 3 ^ (2 * t + 1) * K0 ∧
      (b - 1).toNat = 2 ^ j * 3 ^ (2 * t) * U := by
  have hK : 0 < K := zero_lt_one.trans_le hAmen.1
  have hK216 : (6 : ℤ) ^ 3 ∣ K := hAmen.2.1
  have hCop : IsCoprime b K := hAmen.2.2.1
  obtain ⟨j, t, h, hbeq, hh3, hKdvd⟩ := hAmen.2.2.2.2
  have hb1 : 1 ≤ b := by
    by_contra hbnot
    have hb_eq0 : b = 0 := by omega
    have hg : Int.gcd b K = 1 := Int.isCoprime_iff_gcd_eq_one.mp hCop
    rw [hb_eq0, Int.gcd_zero_left] at hg
    have hKge : (216 : ℤ) ≤ K := by
      obtain ⟨c, hc⟩ := hK216
      have h216 : (6 : ℤ) ^ 3 = 216 := by norm_num
      rw [h216] at hc
      have hcpos : 0 < c := by
        have : 0 < 216 * c := by rwa [← hc]
        nlinarith
      nlinarith
    have hKabsZ : (216 : ℤ) ≤ (K.natAbs : ℤ) := by
      rwa [Int.natAbs_of_nonneg hK.le]
    omega
  have hb1nonneg : 0 ≤ b - 1 := by omega
  have hfac : (0 : ℤ) < (2 : ℤ) ^ j * 3 ^ (2 * t) := by positivity
  have hUp : 0 ≤ 4 * h + 1 := by
    apply nonneg_of_mul_nonneg_right _ hfac
    rwa [← hbeq]
  have hUne : 4 * h + 1 ≠ 0 := by omega
  have hUposZ : 0 < 4 * h + 1 := lt_of_le_of_ne hUp (Ne.symm hUne)
  have hh0 : 0 ≤ h := by omega
  let U : ℕ := (4 * h + 1).toNat
  have hUcast : (U : ℤ) = 4 * h + 1 := Int.toNat_of_nonneg hUposZ.le
  have hUpos : 0 < U := by
    by_contra hnot
    have hU0 : U = 0 := by omega
    have : (U : ℤ) = 0 := by rw [hU0]; simp
    omega
  have hu_eq : U = 4 * h.toNat + 1 := by
    have hh : (h.toNat : ℤ) = h := Int.toNat_of_nonneg hh0
    have hcast : (U : ℤ) = ((4 * h.toNat + 1 : ℕ) : ℤ) := by
      calc (U : ℤ) = 4 * h + 1 := hUcast
        _ = 4 * (h.toNat : ℤ) + 1 := by rw [hh]
        _ = ((4 * h.toNat + 1 : ℕ) : ℤ) := by push_cast; ring
    exact_mod_cast hcast
  have hU4 : U % 4 = 1 := by omega
  have hU2 : U % 2 = 1 := by omega
  have hU3 : U % 3 ≠ 0 := by
    intro hmod
    have hdvd : 3 ∣ U := Nat.dvd_of_mod_eq_zero hmod
    apply hh3
    have hdvdZ : (3 : ℤ) ∣ (U : ℤ) := by exact_mod_cast hdvd
    rwa [hUcast] at hdvdZ
  obtain ⟨c, hc⟩ := hKdvd
  have hDpos : (0 : ℤ) < (2 : ℤ) ^ (j + 2) * 3 ^ (2 * t + 1) := by positivity
  have hcpos : 0 < c := by
    have : 0 < (2 : ℤ) ^ (j + 2) * 3 ^ (2 * t + 1) * c := by rwa [← hc]
    exact pos_of_mul_pos_right this hDpos.le
  let K0 : ℕ := c.toNat
  have hK0cast : (K0 : ℤ) = c := Int.toNat_of_nonneg hcpos.le
  have hK0pos : 0 < K0 := by
    by_contra hnot
    have hK00 : K0 = 0 := by omega
    have hc0 : c = 0 := by rw [← hK0cast, hK00]; simp
    omega
  have hKnatEq : K.natAbs = 2 ^ (j + 2) * 3 ^ (2 * t + 1) * K0 := by
    have hcast : (K.natAbs : ℤ) = ((2 ^ (j + 2) * 3 ^ (2 * t + 1) * K0 : ℕ) : ℤ) := by
      rw [Int.natAbs_of_nonneg hK.le, hc, ← hK0cast]
      push_cast
      ring
    exact_mod_cast hcast
  have hBnatEq : (b - 1).toNat = 2 ^ j * 3 ^ (2 * t) * U := by
    have hcast : ((b - 1).toNat : ℤ) = ((2 ^ j * 3 ^ (2 * t) * U : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hb1nonneg, hbeq]
      push_cast
      rw [hUcast]
    exact_mod_cast hcast
  exact ⟨hK, hb1, j, t, K0, U, hK0pos, hUpos, hU4, hU2, hU3, hKnatEq, hBnatEq⟩


private lemma split_predecessor_m3x9c {K b : ℤ} (hAmen : Amenable K b) (hb0 : 0 ≤ b)
    (hbK : b < K) {X n P : ℕ} {σ : ℝ}
    (hPprime : Nat.Prime P) (hPeq : K * (n : ℤ) + b = (P : ℤ))
    (hsmall : ∀ p : ℕ, p.Prime → p % 4 = 3 → 3 < p → (p : ℝ) < (X : ℝ) ^ (1 / σ) →
      ¬ (p : ℤ) ∣ K * (n : ℤ) + b - 1)
    (hex : ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ 3 < p ∧
      (p : ℝ) < Real.sqrt (3 * (K : ℝ) * X) ∧ (p : ℤ) ∣ K * (n : ℤ) + b - 1)
    (hNbound : P - 1 ≤ 3 * K.natAbs * X)
    (hsize : (X : ℝ) ^ (4 / σ) > 3 * (K.natAbs : ℝ) * X)
    (hσpos : 0 < σ) (hX1 : 1 ≤ X) :
    ∃ q r m : ℕ,
      q.Prime ∧ r.Prime ∧ q % 4 = 3 ∧ r % 4 = 3 ∧ 3 < q ∧ q ≤ r ∧
      (X : ℝ) ^ (1 / σ) ≤ (q : ℝ) ∧
      (q : ℝ) < Real.sqrt (3 * (K : ℝ) * X) ∧
      0 < m ∧ (∀ p ∈ m.primeFactors, p % 4 = 1) ∧
      Nat.Coprime m (K.natAbs / Int.gcd (b - 1) K) ∧
      q ^ 2 * m ≤ 3 * K.natAbs * X ∧
      P - 1 = Int.gcd (b - 1) K * q * m * r ∧
      Nat.gcd (Int.gcd (b - 1) K * q * m) K.natAbs = Int.gcd (b - 1) K := by
  obtain ⟨hK, hb1, j, t, K0, U, hK0pos, hUpos, hU4, hU2, hU3, hKnatEq, hBnatEq⟩ :=
    amenable_nat_data_m3x9c hAmen hb0 hbK
  have hb1nonneg : 0 ≤ b - 1 := by omega
  let D : ℕ := 2 ^ j * 3 ^ (2 * t)
  have hDpos : 0 < D := by dsimp [D]; positivity
  let δ1 : ℕ := Nat.gcd (12 * K0) U
  have hδ1pos : 0 < δ1 := by
    apply Nat.gcd_pos_of_pos_left
    exact Nat.mul_pos (by norm_num) hK0pos
  have hδ1dvdU : δ1 ∣ U := Nat.gcd_dvd_right _ _
  have hδ1dvdK0 : δ1 ∣ 12 * K0 := Nat.gcd_dvd_left _ _
  have hKform : 2 ^ (j + 2) * 3 ^ (2 * t + 1) * K0 = D * (12 * K0) := by
    dsimp [D]
    rw [pow_add, pow_add, pow_one, pow_two]
    norm_num
    ring
  let δ : ℕ := Nat.gcd (b - 1).toNat K.natAbs
  have hδdef : Int.gcd (b - 1) K = δ := by
    have hnatAbsEq : (b - 1).natAbs = (b - 1).toNat := by
      apply Nat.cast_injective (R := ℤ)
      rw [Int.natAbs_of_nonneg hb1nonneg, Int.toNat_of_nonneg hb1nonneg]
    dsimp [δ]
    rw [Int.gcd_def, hnatAbsEq]
  have hδdvdK : δ ∣ K.natAbs := by
    dsimp [δ]
    exact Nat.gcd_dvd_right (b - 1).toNat K.natAbs
  have hδdvdB : δ ∣ (b - 1).toNat := by
    dsimp [δ]
    exact Nat.gcd_dvd_left (b - 1).toNat K.natAbs
  have hδ_eq : δ = D * δ1 := by
    have hg := Nat.gcd_mul_left D (12 * K0) U
    dsimp [δ, δ1]
    rw [hBnatEq, hKnatEq, hKform, Nat.gcd_comm]
    exact hg
  have hδpos : 0 < δ := by
    rw [hδ_eq]
    exact Nat.mul_pos hDpos hδ1pos
  have hKnatpos : 0 < K.natAbs := by omega
  let N : ℕ := P - 1
  have hP1 : 1 ≤ P := hPprime.one_lt.le
  have hNcast : (N : ℤ) = (P : ℤ) - 1 := by
    dsimp [N]
    rw [Nat.cast_sub hP1]
    norm_num
  have hNint : (N : ℤ) = K * (n : ℤ) + b - 1 := by
    rw [hNcast]
    linarith [hPeq]
  have hKcastZ : (K.natAbs : ℤ) = K := Int.natAbs_of_nonneg hK.le
  have hBcastZ : ((b - 1).toNat : ℤ) = b - 1 := Int.toNat_of_nonneg hb1nonneg
  let T : ℕ := 12 * K0 * n + U
  have hNfactorZ : (N : ℤ) = (D : ℤ) * (T : ℤ) := by
    rw [hNint]
    have hsplit : K * (n : ℤ) + b - 1 = K * (n : ℤ) + (b - 1) := by ring
    rw [hsplit, ← hKcastZ, ← hBcastZ, hKnatEq, hBnatEq, hKform]
    dsimp [T, D]
    push_cast
    ring
  have hNT : N = D * T := by
    have h : (N : ℤ) = ((D * T : ℕ) : ℤ) := by
      push_cast
      exact hNfactorZ
    exact_mod_cast h
  have hT4 : T % 4 = 1 := by
    have h12 : 12 * K0 * n = 4 * (3 * K0 * n) := by ring
    dsimp [T]
    rw [h12, Nat.mul_add_mod_self_left, hU4]
  have hT2 : T % 2 = 1 := by
    have h12 : 12 * K0 * n = 2 * (6 * K0 * n) := by ring
    dsimp [T]
    rw [h12, Nat.mul_add_mod_self_left, hU2]
  have hT3 : T % 3 ≠ 0 := by
    have h12 : 12 * K0 * n = 3 * (4 * K0 * n) := by ring
    dsimp [T]
    rw [h12, Nat.mul_add_mod_self_left]
    exact hU3
  have hδ1_4 : δ1 % 4 = 1 := by
    have hδ1ne : δ1 ≠ 0 := by omega
    let dl := δ1.primeFactorsList
    have hdlprod : dl.prod = δ1 := Nat.prod_primeFactorsList hδ1ne
    have hall : ∀ p ∈ dl, p % 4 = 1 := by
      intro p hp
      have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactorsList hp
      have hp_dvd : p ∣ δ1 := (Nat.mem_primeFactorsList hδ1ne).mp hp |>.2
      have hp_U : p ∣ U := hp_dvd.trans hδ1dvdU
      have hp_K0 : p ∣ 12 * K0 := hp_dvd.trans hδ1dvdK0
      have hp_ne2 : p ≠ 2 := by
        intro h2
        subst h2
        have hdvd : 2 ∣ U := hp_U
        omega
      have hp_ne3 : p ≠ 3 := by
        intro h3
        subst h3
        have hdvd : 3 ∣ U := hp_U
        exact hU3 (Nat.dvd_iff_mod_eq_zero.mp hdvd)
      rcases hp_prime.odd_of_ne_two hp_ne2 with ⟨k, hk⟩
      have hp_odd : p % 2 = 1 := by omega
      have hp_mod : p % 4 = 1 ∨ p % 4 = 3 := by
        have hmod2 : (p % 4) % 2 = 1 := by
          rw [Nat.mod_mod_of_dvd p (show 2 ∣ 4 by norm_num)]
          exact hp_odd
        have hlt : p % 4 < 4 := Nat.mod_lt _ (by norm_num)
        omega
      rcases hp_mod with h1 | h3
      · exact h1
      · exfalso
        have hp_gt3 : 3 < p := by
          have hp2 := hp_prime.two_le
          omega
        have hp_dvdK0 : p ∣ K0 := by
          rcases hp_prime.dvd_mul.mp hp_K0 with h12 | hK0
          · exfalso
            have h12' : p ∣ 12 := h12
            rw [show (12 : ℕ) = 2 * 2 * 3 by norm_num] at h12'
            rcases hp_prime.dvd_mul.mp h12' with h4 | h3d
            · rcases hp_prime.dvd_mul.mp h4 with h2 | h2b
              · exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp h2)
              · exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp h2b)
            · exact hp_ne3 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_three).mp h3d)
          · exact hK0
        have hp_dvdKnat : p ∣ K.natAbs := by
          rw [hKnatEq]
          exact dvd_mul_of_dvd_right hp_dvdK0 _
        have hp_dvdKZ : (p : ℤ) ∣ K := by
          rw [← hKcastZ]
          exact_mod_cast hp_dvdKnat
        have hp_dvdb : (p : ℤ) ∣ b - 1 := by
          have hbEqZ : b - 1 = (D : ℤ) * (U : ℤ) := by
            rw [← hBcastZ, hBnatEq]
            push_cast
            dsimp [D]
          have hUZ : (p : ℤ) ∣ (U : ℤ) := by exact_mod_cast hp_U
          rw [hbEqZ]
          exact dvd_mul_of_dvd_right hUZ _
        exact hAmen.2.2.2.1 p hp_prime h3 hp_ne3 hp_dvdKZ hp_dvdb
    have hprod4 : dl.prod % 4 = 1 := prod_mod4_of_all_one_m3x9c dl hall
    rwa [hdlprod] at hprod4
  have hδ1dvdT : δ1 ∣ T := by
    dsimp [T]
    apply Nat.dvd_add
    · exact dvd_mul_of_dvd_left hδ1dvdK0 n
    · exact hδ1dvdU
  let Qn : ℕ := T / δ1
  have hT_eq : T = δ1 * Qn := by
    dsimp [Qn]
    exact (Nat.mul_div_cancel' hδ1dvdT).symm
  have hQn4 : Qn % 4 = 1 := by
    have h1 : (δ1 * Qn) % 4 = 1 := by
      rw [← hT_eq]
      exact hT4
    rw [Nat.mul_mod, hδ1_4, one_mul] at h1
    have hlt : Qn % 4 < 4 := Nat.mod_lt _ (by norm_num)
    rwa [Nat.mod_eq_of_lt hlt] at h1
  have hQn2 : Qn % 2 = 1 := by
    have hδ1_2 : δ1 % 2 = 1 := by omega
    have h1 : (δ1 * Qn) % 2 = 1 := by
      rw [← hT_eq]
      exact hT2
    rw [Nat.mul_mod, hδ1_2, one_mul] at h1
    have hlt : Qn % 2 < 2 := Nat.mod_lt _ (by norm_num)
    rwa [Nat.mod_eq_of_lt hlt] at h1
  have hQn3 : Qn % 3 ≠ 0 := by
    intro hmod
    have hdvd : 3 ∣ Qn := Nat.dvd_of_mod_eq_zero hmod
    have hdvdT : 3 ∣ T := by
      rw [hT_eq]
      exact dvd_mul_of_dvd_right hdvd δ1
    exact hT3 (Nat.dvd_iff_mod_eq_zero.mp hdvdT)
  have hQnpos : 0 < Qn := by
    by_contra hnot
    have hQ0 : Qn = 0 := Nat.le_zero.mp (Nat.not_lt.mp hnot)
    have hT0 : T = 0 := by rw [hT_eq, hQ0]; simp
    have hUle : U ≤ T := by
      dsimp [T]
      exact Nat.le_add_left U (12 * K0 * n)
    omega
  have hQn_ne : Qn ≠ 0 := by omega
  have hNδ : N = δ * Qn := by
    rw [hNT, hδ_eq, hT_eq]
    dsimp [D]
    ring
  let l := Qn.primeFactorsList
  have hlprod : l.prod = Qn := Nat.prod_primeFactorsList hQn_ne
  have hlprime : ∀ p ∈ l, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactorsList hp
  have hl_not2 : ∀ p ∈ l, p ≠ 2 := by
    intro p hp hp2
    subst hp2
    have hpd : 2 ∣ Qn := ((Nat.mem_primeFactorsList hQn_ne).mp hp).2
    have hzero := Nat.dvd_iff_mod_eq_zero.mp hpd
    omega
  have hl_not3 : ∀ p ∈ l, p ≠ 3 := by
    intro p hp hp3
    subst hp3
    have hpd : 3 ∣ Qn := ((Nat.mem_primeFactorsList hQn_ne).mp hp).2
    have hzero := Nat.dvd_iff_mod_eq_zero.mp hpd
    exact hQn3 hzero
  have hl_or : ∀ p ∈ l, p % 4 = 1 ∨ p % 4 = 3 := by
    intro p hp
    have hpp := hlprime p hp
    have hp2 := hl_not2 p hp
    rcases hpp.odd_of_ne_two hp2 with ⟨k, hk⟩
    have hp2mod : p % 2 = 1 := by omega
    have hmod2 : (p % 4) % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd p (show 2 ∣ 4 by norm_num)]
      exact hp2mod
    have hlt : p % 4 < 4 := Nat.mod_lt _ (by norm_num)
    omega
  let pred : ℕ → Bool := fun p => decide (p % 4 = 3)
  let L3 := l.filter pred
  let R := l.filter (fun p => !pred p)
  have hmod := prod_mod4_eq_of_all_one_or_three_m3x9c l hl_or
  rw [hlprod, hQn4] at hmod
  have hcount_even : l.countP pred % 2 = 0 := by
    by_contra hne
    rw [if_neg hne] at hmod
    omega
  have hlen_even : L3.length % 2 = 0 := by
    have hc : l.countP pred = L3.length := by
      dsimp [L3]
      exact List.countP_eq_length_filter
    rw [← hc]
    exact hcount_even
  obtain ⟨p0, hp0prime, hp0mod, hp0gt3, hp0lt, hp0dvd_int⟩ := hex
  have hp0dvdN : p0 ∣ N := by
    have h : (p0 : ℤ) ∣ (N : ℤ) := by
      rw [hNint]
      exact hp0dvd_int
    exact Int.natCast_dvd_natCast.mp h
  have hp0notδ : ¬ p0 ∣ δ := by
    intro hd
    have hp0Knat : p0 ∣ K.natAbs := hd.trans hδdvdK
    have hp0B : p0 ∣ (b - 1).toNat := hd.trans hδdvdB
    have hp0KZ : (p0 : ℤ) ∣ K := by
      rw [← hKcastZ]
      exact_mod_cast hp0Knat
    have hp0bZ : (p0 : ℤ) ∣ b - 1 := by
      have : (p0 : ℤ) ∣ ((b - 1).toNat : ℤ) := by exact_mod_cast hp0B
      rwa [hBcastZ] at this
    have hp0ne3 : p0 ≠ 3 := by omega
    exact hAmen.2.2.2.1 p0 hp0prime hp0mod hp0ne3 hp0KZ hp0bZ
  have hp0dvdQn : p0 ∣ Qn := by
    have hmult : p0 ∣ δ * Qn := by rwa [← hNδ]
    rcases hp0prime.dvd_mul.mp hmult with h | h
    · exact absurd h hp0notδ
    · exact h
  have hp0memL : p0 ∈ l := by
    dsimp [l]
    exact (Nat.mem_primeFactorsList hQn_ne).mpr ⟨hp0prime, hp0dvdQn⟩
  have hp0memL3 : p0 ∈ L3 := by
    dsimp [L3, pred]
    exact List.mem_filter.mpr ⟨hp0memL, by simp [hp0mod]⟩
  have hlen_pos : 0 < L3.length := List.length_pos_of_mem hp0memL3
  have hlen_le3 : L3.length ≤ 3 := by
    by_contra hnot
    have hlen4 : 4 ≤ L3.length := by omega
    have hprod_le : L3.prod ≤ Qn := by
      have h := list_prod_filter_le_m3x9c pred l (fun x hx => (hlprime x hx).one_lt.le)
      have h' : L3.prod ≤ l.prod := by simpa [L3] using h
      rwa [hlprod] at h'
    have hz_le : ∀ p ∈ L3, (X : ℝ) ^ (1 / σ) ≤ (p : ℝ) := by
      intro p hp
      have hp_l : p ∈ l := (List.mem_filter.mp hp).1
      have hp_pred : pred p = true := (List.mem_filter.mp hp).2
      have hp_mod : p % 4 = 3 := by
        dsimp [pred] at hp_pred
        simpa using hp_pred
      have hp_prime := hlprime p hp_l
      have hp_ne2 := hl_not2 p hp_l
      have hp_ne3 := hl_not3 p hp_l
      have hp_dvdQn : p ∣ Qn := ((Nat.mem_primeFactorsList hQn_ne).mp hp_l).2
      have hp_dvdN : p ∣ N := by
        rw [hNδ, Nat.mul_comm]
        exact dvd_mul_of_dvd_left hp_dvdQn δ
      have hp_dvdNint : (p : ℤ) ∣ K * (n : ℤ) + b - 1 := by
        have : (p : ℤ) ∣ (N : ℤ) := by exact_mod_cast hp_dvdN
        rwa [hNint] at this
      have hp_gt3 : 3 < p := by
        rcases hp_prime.odd_of_ne_two hp_ne2 with ⟨k, hk⟩
        omega
      by_contra hnotz
      have hlt : (p : ℝ) < (X : ℝ) ^ (1 / σ) := lt_of_not_ge hnotz
      exact hsmall p hp_prime hp_mod hp_gt3 hlt hp_dvdNint
    have hpow := list_prod_ge_pow_m3x9c L3 ((X : ℝ) ^ (1 / σ))
      (Real.rpow_nonneg (Nat.cast_nonneg X) _) hz_le
    have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX1
    have hz_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / σ) := by
      have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hXr (by positivity : 0 ≤ 1 / σ)
      simpa using h
    have hz4 : ((X : ℝ) ^ (1 / σ)) ^ (4 : ℕ) = (X : ℝ) ^ ((4 : ℝ) / σ) := by
      rw [← Real.rpow_natCast ((X : ℝ) ^ (1 / σ)) 4, ← Real.rpow_mul (Nat.cast_nonneg X)]
      congr 1
      field_simp
      norm_num
    have hz_pow_le : ((X : ℝ) ^ (1 / σ)) ^ (4 : ℕ) ≤ ((X : ℝ) ^ (1 / σ)) ^ L3.length :=
      pow_le_pow_right₀ hz_ge1 hlen4
    have hQn_le_N : Qn ≤ N := by
      rw [hNδ]
      exact Nat.le_mul_of_pos_left Qn hδpos
    have hQnR : (Qn : ℝ) ≤ 3 * (K.natAbs : ℝ) * X := by
      have hnat : Qn ≤ 3 * K.natAbs * X := hQn_le_N.trans hNbound
      exact_mod_cast hnat
    have hboundQn : (X : ℝ) ^ (4 / σ) ≤ (Qn : ℝ) := by
      calc (X : ℝ) ^ (4 / σ) = ((X : ℝ) ^ (1 / σ)) ^ (4 : ℕ) := hz4.symm
        _ ≤ ((X : ℝ) ^ (1 / σ)) ^ L3.length := hz_pow_le
        _ ≤ (L3.prod : ℝ) := hpow
        _ ≤ (Qn : ℝ) := by exact_mod_cast hprod_le
    linarith
  have hlen2 : L3.length = 2 := by
    have h := hlen_even
    omega
  obtain ⟨q, r, hL3eq⟩ := List.length_eq_two.mp hlen2
  have hq_memL3 : q ∈ L3 := by rw [hL3eq]; simp
  have hr_memL3 : r ∈ L3 := by rw [hL3eq]; simp
  have hq_memL : q ∈ l := (List.mem_filter.mp hq_memL3).1
  have hr_memL : r ∈ l := (List.mem_filter.mp hr_memL3).1
  have hq_pred : pred q = true := (List.mem_filter.mp hq_memL3).2
  have hr_pred : pred r = true := (List.mem_filter.mp hr_memL3).2
  have hq_mod : q % 4 = 3 := by dsimp [pred] at hq_pred; simpa using hq_pred
  have hr_mod : r % 4 = 3 := by dsimp [pred] at hr_pred; simpa using hr_pred
  have hq_prime : Nat.Prime q := hlprime q hq_memL
  have hr_prime : Nat.Prime r := hlprime r hr_memL
  have hq_ne2 := hl_not2 q hq_memL
  have hr_ne2 := hl_not2 r hr_memL
  have hq_ne3 := hl_not3 q hq_memL
  have hr_ne3 := hl_not3 r hr_memL
  have hq_gt3 : 3 < q := by
    rcases hq_prime.odd_of_ne_two hq_ne2 with ⟨k, hk⟩
    omega
  have hr_gt3 : 3 < r := by
    rcases hr_prime.odd_of_ne_two hr_ne2 with ⟨k, hk⟩
    omega
  have hsortL : l.Pairwise (· ≤ ·) := (Nat.primeFactorsList_sorted Qn).pairwise
  have hsortL3 : L3.Pairwise (· ≤ ·) := hsortL.filter pred
  rw [hL3eq] at hsortL3
  have hqr : q ≤ r := by simpa using hsortL3
  have hq_le_p0 : q ≤ p0 := by
    have hmem : p0 = q ∨ p0 = r := by
      have hp := hp0memL3
      rw [hL3eq] at hp
      simpa using hp
    rcases hmem with h | h
    · rw [h]
    · rw [h]; exact hqr
  have hq_lt_sqrt : (q : ℝ) < Real.sqrt (3 * (K : ℝ) * X) := by
    have hle : (q : ℝ) ≤ (p0 : ℝ) := by exact_mod_cast hq_le_p0
    linarith
  have hq_dvdQn : q ∣ Qn := ((Nat.mem_primeFactorsList hQn_ne).mp hq_memL).2
  have hq_dvdN : q ∣ N := by
    rw [hNδ, Nat.mul_comm]
    exact dvd_mul_of_dvd_left hq_dvdQn δ
  have hq_dvdNint : (q : ℤ) ∣ K * (n : ℤ) + b - 1 := by
    have : (q : ℤ) ∣ (N : ℤ) := by exact_mod_cast hq_dvdN
    rwa [hNint] at this
  have hzq : (X : ℝ) ^ (1 / σ) ≤ (q : ℝ) := by
    by_contra hnot
    have hlt : (q : ℝ) < (X : ℝ) ^ (1 / σ) := lt_of_not_ge hnot
    exact hsmall q hq_prime hq_mod hq_gt3 hlt hq_dvdNint
  let m := R.prod
  have hperm := List.filter_append_perm pred l
  have hperm_prod : (L3 ++ R).prod = Qn := by
    rw [hperm.prod_eq, hlprod]
  have hQn_qrm : Qn = q * r * m := by
    have hcalc : (L3 ++ R).prod = q * r * m := by
      rw [hL3eq]
      dsimp [m, R]
      ring
    calc Qn = (L3 ++ R).prod := hperm_prod.symm
      _ = q * r * m := hcalc
  have hRprime : ∀ p ∈ R, Nat.Prime p := by
    intro p hp
    exact hlprime p (List.mem_filter.mp hp).1
  have hR_one : ∀ p ∈ R, p % 4 = 1 := by
    intro p hp
    have hp_l := (List.mem_filter.mp hp).1
    have hp_np := (List.mem_filter.mp hp).2
    have hp_not : p % 4 ≠ 3 := by
      intro h3
      have ht : pred p = true := by simp [pred, h3]
      rw [ht] at hp_np
      simp at hp_np
    rcases hl_or p hp_l with h1 | h3
    · exact h1
    · exact absurd h3 hp_not
  have hmpos : 0 < m := by
    apply list_prod_pos_of_all_pos_m3x9c
    intro p hp
    exact (hRprime p hp).pos
  have hm_pf : ∀ p ∈ m.primeFactors, p % 4 = 1 := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hp_inR : p ∈ R := by
      apply prime_dvd_list_prod_mem_m3x9c R hRprime hp_prime
      dsimp [m] at hp_dvd
      exact hp_dvd
    exact hR_one p hp_inR
  have hPrel : P - 1 = Int.gcd (b - 1) K * q * m * r := by
    have h1 : N = δ * (q * r * m) := by rw [hNδ, hQn_qrm]
    have h2 : δ * (q * r * m) = Int.gcd (b - 1) K * q * m * r := by
      rw [← hδdef]
      ring
    exact h1.trans h2
  have hq2m : q ^ 2 * m ≤ 3 * K.natAbs * X := by
    have hstep1 : q ^ 2 * m ≤ δ * (q ^ 2 * m) := Nat.le_mul_of_pos_left _ hδpos
    have heq : δ * (q ^ 2 * m) = δ * q * m * q := by ring
    have hstep2 : δ * q * m * q ≤ δ * q * m * r := Nat.mul_le_mul_left (δ * q * m) hqr
    have hPrelδ : P - 1 = δ * q * m * r := by
      rw [hPrel, ← hδdef]
    have hfinal : δ * q * m * r = P - 1 := hPrelδ.symm
    calc q ^ 2 * m ≤ δ * (q ^ 2 * m) := hstep1
      _ = δ * q * m * q := heq
      _ ≤ δ * q * m * r := hstep2
      _ = P - 1 := hfinal
      _ ≤ 3 * K.natAbs * X := hNbound
  have hNnat : N = K.natAbs * n + (b - 1).toNat := by
    have h : (N : ℤ) = ((K.natAbs * n + (b - 1).toNat : ℕ) : ℤ) := by
      rw [hNint]
      have hR : ((K.natAbs * n + (b - 1).toNat : ℕ) : ℤ) =
          K * (n : ℤ) + (b - 1) := by
        simp only [Nat.cast_add, Nat.cast_mul]
        rw [show ((K.natAbs : ℕ) : ℤ) = K from hKcastZ,
          show (((b - 1).toNat : ℕ) : ℤ) = b - 1 from hBcastZ]
      rw [hR]
      ring
    exact_mod_cast h
  have hKN : Nat.gcd K.natAbs N = δ := by
    rw [hNnat, Nat.mul_comm K.natAbs n, Nat.add_comm (n * K.natAbs) (b - 1).toNat]
    rw [Nat.gcd_add_mul_right_right K.natAbs (b - 1).toNat n]
    dsimp [δ]
    exact Nat.gcd_comm _ _
  have hℓdvdN : Int.gcd (b - 1) K * q * m ∣ N := by
    dsimp [N]
    exact ⟨r, hPrel⟩
  have hgcd_eq : Nat.gcd (Int.gcd (b - 1) K * q * m) K.natAbs = δ := by
    have hgdvd : Nat.gcd (Int.gcd (b - 1) K * q * m) K.natAbs ∣ δ := by
      rw [← hKN]
      exact Nat.dvd_gcd
        (Nat.gcd_dvd_right _ _)
        ((Nat.gcd_dvd_left _ _).trans hℓdvdN)
    have hδdvdℓ : δ ∣ Int.gcd (b - 1) K * q * m := by
      rw [← hδdef]
      exact ⟨q * m, by ring⟩
    have hδdvdgcd : δ ∣ Nat.gcd (Int.gcd (b - 1) K * q * m) K.natAbs :=
      Nat.dvd_gcd hδdvdℓ hδdvdK
    exact (Nat.dvd_antisymm hδdvdgcd hgdvd).symm
  have hcop : Nat.Coprime m (K.natAbs / Int.gcd (b - 1) K) := by
    let d := Nat.gcd m (K.natAbs / Int.gcd (b - 1) K)
    have hdm : d ∣ m := Nat.gcd_dvd_left _ _
    have hdq : d ∣ K.natAbs / Int.gcd (b - 1) K := Nat.gcd_dvd_right _ _
    have hdqm : d ∣ q * m := dvd_mul_of_dvd_right hdm q
    have hdℓ : δ * d ∣ Int.gcd (b - 1) K * q * m := by
      have hℓeq : Int.gcd (b - 1) K * q * m = δ * (q * m) := by
        rw [← hδdef]
        ring
      rw [hℓeq]
      obtain ⟨c, hc⟩ := hdqm
      exact ⟨c, by rw [hc]; ring⟩
    have hdK : δ * d ∣ K.natAbs := by
      have hKeq : K.natAbs = δ * (K.natAbs / Int.gcd (b - 1) K) := by
        rw [hδdef]
        exact (Nat.mul_div_cancel' hδdvdK).symm
      obtain ⟨c, hc⟩ := hdq
      exact ⟨c, by rw [hKeq, hc]; ring⟩
    have hdδ : δ * d ∣ Nat.gcd (Int.gcd (b - 1) K * q * m) K.natAbs :=
      Nat.dvd_gcd hdℓ hdK
    rw [hgcd_eq] at hdδ
    obtain ⟨c, hc⟩ := hdδ
    have h1 : δ * 1 = δ * (d * c) := by
      rw [mul_one]
      simpa only [mul_assoc] using hc
    have hdc : 1 = d * c := Nat.eq_of_mul_eq_mul_left hδpos h1
    have hd_one : d = 1 := by
      have : d ∣ 1 := ⟨c, hdc⟩
      exact Nat.dvd_one.mp this
    dsimp [d] at hd_one
    exact hd_one
  exact ⟨q, r, m, hq_prime, hr_prime, hq_mod, hr_mod, hq_gt3, hqr, hzq, hq_lt_sqrt,
    hmpos, hm_pf, hcop, hq2m, hPrel, hgcd_eq.trans hδdef.symm⟩
/-- LEAF: MEDIUM. Teräväinen, pages 23 to 24, display 6.3.
The least class three prime of a predecessor in the loss gives a switched term.
Amenability fixes the powers of two and three, and parity leaves exactly two
class three factors exceeding three at large scales. -/
theorem leaf_985_switching_geometry (σ : ℝ) (hσlo : 3 < σ) (hσhi : σ < 4) (A : ℕ) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ K b : ℤ,
      Amenable K b → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ A →
      ∀ ω : ℕ → ℝ, (∀ n, 0 ≤ ω n) →
      (∑ n ∈ sieve65Sifted K b X ((X : ℝ) ^ (1 / σ)) \
          sieve65Sifted K b X (Real.sqrt (3 * (K : ℝ) * X)), ω n) ≤
        ∑ ℓ ∈ switchingScales985 K b X σ, ∑ n ∈ switchingSifted985 K b X ℓ, ω n := by
  have hσpos : 0 < σ := by linarith
  have hinv_gt : (1 : ℝ) / 4 < 1 / σ := by
    have h1 : (1 : ℝ) < 4 / σ := by
      rw [one_lt_div hσpos]
      exact hσhi
    have h2 : (4 : ℝ) / σ = 4 * (1 / σ) := by ring
    linarith
  let δe : ℝ := min (1 / 20 : ℝ) ((4 / σ - 1) / 4)
  have h4pos : 0 < 4 / σ - 1 := by
    have h2 : (4 : ℝ) / σ = 4 * (1 / σ) := by ring
    linarith
  have hδepos : 0 < δe := by
    exact lt_min (by norm_num) (by linarith)
  have hδle1 : δe ≤ 1 / 20 := min_le_left _ _
  have hδle2 : δe ≤ (4 / σ - 1) / 4 := min_le_right _ _
  let γ1 : ℝ := (4 / σ - 1) - δe
  have hγ1pos : 0 < γ1 := by
    dsimp [γ1]
    linarith
  let e1 : ℝ := δe + 1 - 1 / σ
  let γ2 : ℝ := (9 : ℝ) / 10 - e1
  have hγ2pos : 0 < γ2 := by
    dsimp [γ2, e1]
    linarith
  have hKtop : ∀ᶠ X : ℕ in atTop, Real.log (X : ℝ) ^ A ≤ (X : ℝ) ^ δe :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop).eventually
      (eventually_log_pow_le_rpow A hδepos)
  have hBtop : ∀ᶠ X : ℕ in atTop, (3 : ℝ) < (X : ℝ) ^ γ1 :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop).eventually
      ((tendsto_rpow_atTop hγ1pos).eventually (eventually_gt_atTop (3 : ℝ)))
  have hCtop : ∀ᶠ X : ℕ in atTop, (3 : ℝ) < (X : ℝ) ^ γ2 :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop).eventually
      ((tendsto_rpow_atTop hγ2pos).eventually (eventually_gt_atTop (3 : ℝ)))
  obtain ⟨XK, hXK⟩ := eventually_atTop.mp hKtop
  obtain ⟨XB, hXB⟩ := eventually_atTop.mp hBtop
  obtain ⟨XC, hXC⟩ := eventually_atTop.mp hCtop
  refine ⟨max 2 (max XK (max XB XC)), ?_⟩
  intro X hX K b hAmen hb0 hbK hKcap ω hω
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hXM1 : max XK (max XB XC) ≤ X := (le_max_right _ _).trans hX
  have hXK' : XK ≤ X := (le_max_left XK _).trans hXM1
  have hXB' : XB ≤ X := ((le_max_left XB XC).trans (le_max_right XK _)).trans hXM1
  have hXC' : XC ≤ X := ((le_max_right XB XC).trans (le_max_right XK _)).trans hXM1
  have hX1 : 1 ≤ X := by omega
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hK : 0 < K := zero_lt_one.trans_le hAmen.1
  have hKnatpos : 0 < K.natAbs := by omega
  have hKcastZ : (K.natAbs : ℤ) = K := Int.natAbs_of_nonneg hK.le
  have hKcastR : (K.natAbs : ℝ) = (K : ℝ) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) hKcastZ
    simpa using h
  have hlog_le : Real.log (X : ℝ) ^ A ≤ (X : ℝ) ^ δe := hXK X hXK'
  have hKleX : (K.natAbs : ℝ) ≤ (X : ℝ) ^ δe := hKcastR.trans_le (hKcap.trans hlog_le)
  have hpowγ1 : (3 : ℝ) < (X : ℝ) ^ γ1 := hXB X hXB'
  have hpowγ2 : (3 : ℝ) < (X : ℝ) ^ γ2 := hXC X hXC'
  have hsize : (X : ℝ) ^ (4 / σ) > 3 * (K.natAbs : ℝ) * X := by
    have h3 : 3 * (X : ℝ) ^ δe < (X : ℝ) ^ (4 / σ - 1) := by
      calc 3 * (X : ℝ) ^ δe < (X : ℝ) ^ γ1 * (X : ℝ) ^ δe :=
            mul_lt_mul_of_pos_right hpowγ1 (Real.rpow_pos_of_pos hXpos _)
        _ = (X : ℝ) ^ (γ1 + δe) := by rw [Real.rpow_add hXpos]
        _ = (X : ℝ) ^ (4 / σ - 1) := by congr 1; dsimp [γ1]; ring
    have hKX : 3 * (K.natAbs : ℝ) * X ≤ 3 * (X : ℝ) ^ δe * X := by
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hKleX (by norm_num : (0 : ℝ) ≤ 3)) hXpos.le
      linarith
    have hpow : 3 * (X : ℝ) ^ δe * X < (X : ℝ) ^ (4 / σ) := by
      calc 3 * (X : ℝ) ^ δe * X = (3 * (X : ℝ) ^ δe) * X := by ring
        _ < (X : ℝ) ^ (4 / σ - 1) * X := mul_lt_mul_of_pos_right h3 hXpos
        _ = (X : ℝ) ^ (4 / σ - 1) * (X : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (X : ℝ) ^ ((4 / σ - 1) + 1) := by rw [← Real.rpow_add hXpos]
        _ = (X : ℝ) ^ (4 / σ) := by congr 1; ring
    linarith
  let smallS := sieve65Sifted K b X ((X : ℝ) ^ (1 / σ))
  let largeS := sieve65Sifted K b X (Real.sqrt (3 * (K : ℝ) * X))
  let Sw := switchingScales985 K b X σ
  let Sset : ℕ → Finset ℕ := fun ℓ => switchingSifted985 K b X ℓ
  have hcover : ∀ n ∈ smallS \ largeS, ∃ ℓ ∈ Sw, n ∈ Sset ℓ := by
    intro n hnD
    obtain ⟨hn_small, hn_not_large⟩ := Finset.mem_sdiff.mp hnD
    obtain ⟨hn_win, hn_pos, hn_prime, hn_sift⟩ := Finset.mem_filter.mp hn_small
    let P : ℕ := (K * (n : ℤ) + b).toNat
    have hPcast : (P : ℤ) = K * (n : ℤ) + b := by
      dsimp [P]
      exact Int.toNat_of_nonneg (le_of_lt hn_pos)
    have hPeq : K * (n : ℤ) + b = (P : ℤ) := hPcast.symm
    have hPprime : Nat.Prime P := by simpa [P] using hn_prime
    have hex : ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ 3 < p ∧
        (p : ℝ) < Real.sqrt (3 * (K : ℝ) * X) ∧ (p : ℤ) ∣ K * (n : ℤ) + b - 1 := by
      by_contra hno
      apply hn_not_large
      apply Finset.mem_filter.mpr
      refine ⟨hn_win, hn_pos, hn_prime, ?_⟩
      intro p hp hp4 hp3 hpz hdvd
      exact hno ⟨p, hp, hp4, hp3, hpz, hdvd⟩
    have hn_lt : n < 2 * X := (Finset.mem_Ico.mp hn_win).2
    have hb_toNat_lt : b.toNat < K.natAbs := by
      have hbcast : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb0
      have hltZ : (b.toNat : ℤ) < K := by rw [hbcast]; exact hbK
      have hltZ' : (b.toNat : ℤ) < (K.natAbs : ℤ) := by rwa [hKcastZ]
      exact_mod_cast hltZ'
    have hPnat : P = K.natAbs * n + b.toNat := by
      have h : (P : ℤ) = ((K.natAbs * n + b.toNat : ℕ) : ℤ) := by
        rw [hPcast]
        have hbcast : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb0
        have hR : ((K.natAbs * n + b.toNat : ℕ) : ℤ) =
            K * (n : ℤ) + b := by
          simp only [Nat.cast_add, Nat.cast_mul]
          rw [show ((K.natAbs : ℕ) : ℤ) = K from hKcastZ, hbcast]
        rw [hR]
      exact_mod_cast h
    have hNbound : P - 1 ≤ 3 * K.natAbs * X := by
      have hb_le : b.toNat ≤ K.natAbs := le_of_lt hb_toNat_lt
      have h1 : K.natAbs * n < K.natAbs * (2 * X) :=
        Nat.mul_lt_mul_of_pos_left hn_lt hKnatpos
      have h2 : K.natAbs * n + b.toNat < K.natAbs * (2 * X) + K.natAbs := by
        have hble : b.toNat < K.natAbs := hb_toNat_lt
        exact Nat.add_lt_add h1 hble
      have h3 : K.natAbs * (2 * X) + K.natAbs = K.natAbs * (2 * X + 1) := by ring
      have h4 : 2 * X + 1 ≤ 3 * X := by omega
      have h5 : K.natAbs * (2 * X + 1) ≤ K.natAbs * (3 * X) :=
        Nat.mul_le_mul_left _ h4
      have h6 : K.natAbs * (3 * X) = 3 * K.natAbs * X := by ring
      have hP_lt : P < 3 * K.natAbs * X := by
        rw [hPnat]
        calc K.natAbs * n + b.toNat < K.natAbs * (2 * X) + K.natAbs := h2
          _ = K.natAbs * (2 * X + 1) := h3
          _ ≤ K.natAbs * (3 * X) := h5
          _ = 3 * K.natAbs * X := h6
      have hP2 : 2 ≤ P := hPprime.two_le
      omega
    have hsmall : ∀ p : ℕ, p.Prime → p % 4 = 3 → 3 < p → (p : ℝ) < (X : ℝ) ^ (1 / σ) →
        ¬ (p : ℤ) ∣ K * (n : ℤ) + b - 1 := by
      intro p hp hp4 hp3 hpz
      exact hn_sift p hp hp4 hp3 hpz
    obtain ⟨q, r, m, hq_prime, hr_prime, hq_mod, hr_mod, hq_gt3, hqr, hzq, hq_lt_sqrt,
      hmpos, hm_pf, hcop, hq2m, hPrel, hgcd_eq⟩ :=
      split_predecessor_m3x9c hAmen hb0 hbK hPprime hPeq hsmall hex hNbound hsize hσpos hX1
    let ℓ : ℕ := Int.gcd (b - 1) K * q * m
    have hℓpos : 1 ≤ ℓ := by
      have hP2 : 2 ≤ P := hPprime.two_le
      have hpos_prod : 0 < (P - 1 : ℕ) := by omega
      have hpos : 0 < ℓ * r := by
        rw [← hPrel]
        exact hpos_prod
      have hℓne : ℓ ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hpos
        exact lt_irrefl _ hpos
      omega
    have hℓ_le_real : (ℓ : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 10) := by
      have hPrelR : ((P - 1 : ℕ) : ℝ) = (ℓ : ℝ) * (r : ℝ) := by
        exact_mod_cast hPrel
      have hNboundR : ((P - 1 : ℕ) : ℝ) ≤ 3 * (K.natAbs : ℝ) * X := by
        exact_mod_cast hNbound
      have hqrR : (q : ℝ) ≤ (r : ℝ) := by exact_mod_cast hqr
      have hr_z : (X : ℝ) ^ (1 / σ) ≤ (r : ℝ) := hzq.trans hqrR
      have hzpos : 0 < (X : ℝ) ^ (1 / σ) := Real.rpow_pos_of_pos hXpos _
      have hℓ_le_div : (ℓ : ℝ) ≤ (3 * (K.natAbs : ℝ) * X) / (X : ℝ) ^ (1 / σ) := by
        have hnonneg : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
        have h1 : (ℓ : ℝ) * (X : ℝ) ^ (1 / σ) ≤ (ℓ : ℝ) * (r : ℝ) :=
          mul_le_mul_of_nonneg_left hr_z hnonneg
        have h2 : (ℓ : ℝ) * (r : ℝ) ≤ 3 * (K.natAbs : ℝ) * X := by
          rw [← hPrelR]
          exact hNboundR
        exact (le_div_iff₀ hzpos).mpr (h1.trans h2)
      have hdiv_eq : (3 * (K.natAbs : ℝ) * X) / (X : ℝ) ^ (1 / σ) =
          3 * (K.natAbs : ℝ) * ((X : ℝ) / (X : ℝ) ^ (1 / σ)) := by
        field_simp [hzpos.ne']
      have hpow_sub : (X : ℝ) / (X : ℝ) ^ (1 / σ) = (X : ℝ) ^ (1 - 1 / σ) := by
        have h := (Real.rpow_sub hXpos 1 (1 / σ)).symm
        simpa [Real.rpow_one] using h
      have hbound_frac : 3 * (K.natAbs : ℝ) * ((X : ℝ) / (X : ℝ) ^ (1 / σ)) ≤
          (X : ℝ) ^ ((9 : ℝ) / 10) := by
        rw [hpow_sub]
        calc 3 * (K.natAbs : ℝ) * (X : ℝ) ^ (1 - 1 / σ)
            ≤ 3 * (X : ℝ) ^ δe * (X : ℝ) ^ (1 - 1 / σ) := by
              apply mul_le_mul_of_nonneg_right
              · exact mul_le_mul_of_nonneg_left hKleX (by norm_num)
              · exact Real.rpow_nonneg hXpos.le _
          _ = 3 * (X : ℝ) ^ (δe + (1 - 1 / σ)) := by
              rw [mul_assoc, ← Real.rpow_add hXpos]
          _ = 3 * (X : ℝ) ^ e1 := by
              congr 2
              dsimp [e1]; ring
          _ ≤ (X : ℝ) ^ γ2 * (X : ℝ) ^ e1 := by
              apply mul_le_mul_of_nonneg_right (le_of_lt hpowγ2)
              exact Real.rpow_nonneg hXpos.le _
          _ = (X : ℝ) ^ (γ2 + e1) := by rw [← Real.rpow_add hXpos]
          _ = (X : ℝ) ^ ((9 : ℝ) / 10) := by
              congr 1
              dsimp [γ2]; ring
      calc (ℓ : ℝ) ≤ (3 * (K.natAbs : ℝ) * X) / (X : ℝ) ^ (1 / σ) := hℓ_le_div
        _ = 3 * (K.natAbs : ℝ) * ((X : ℝ) / (X : ℝ) ^ (1 / σ)) := hdiv_eq
        _ ≤ (X : ℝ) ^ ((9 : ℝ) / 10) := hbound_frac
    have hℓ_le_floor : ℓ ≤ ⌊(X : ℝ) ^ ((9 : ℝ) / 10)⌋₊ := Nat.le_floor hℓ_le_real
    have hℓ_gcd_int : Int.gcd (ℓ : ℤ) K = Int.gcd (b - 1) K := by
      have h1 : Int.gcd (ℓ : ℤ) K = Nat.gcd ℓ K.natAbs := by
        rw [Int.gcd_def]
        simp
      rw [h1]
      exact hgcd_eq
    have hℓ_mem_lin : ℓ ∈ linArcScales K b X 1 := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨hℓpos, hℓ_le_floor⟩, hℓ_gcd_int, ?_⟩
      simp
    have hℓ_mem_sw : ℓ ∈ Sw := by
      dsimp [Sw, switchingScales985]
      apply Finset.mem_filter.mpr
      refine ⟨hℓ_mem_lin, q, m, hq_prime, hq_mod, hq_gt3, hzq, hmpos, hm_pf, hcop, hq2m, ?_⟩
      rfl
    have hn_sifted : n ∈ Sset ℓ := by
      dsimp [Sset, switchingSifted985]
      apply Finset.mem_filter.mpr
      constructor
      · dsimp [linArcPrimeIndices]
        apply Finset.mem_filter.mpr
        constructor
        · exact hn_win
        · constructor
          · refine ⟨r, hr_prime, ?_⟩
            have h1 : ((P - 1 : ℕ) : ℤ) = (ℓ : ℤ) * (r : ℤ) := by exact_mod_cast hPrel
            have hPge1 : 1 ≤ P := hPprime.one_lt.le
            have h2 : ((P - 1 : ℕ) : ℤ) = (P : ℤ) - 1 := by
              rw [Nat.cast_sub hPge1]
              norm_num
            linarith
          · simp
      · intro p hp
        simp only [switchingPrimes985, Finset.mem_filter, Finset.mem_range] at hp
        obtain ⟨hp_range, hp_prime, hp_gt2, hp_cop⟩ := hp
        have hp_lt_X15 : (p : ℝ) < (X : ℝ) ^ ((1 : ℝ) / 5) := Nat.lt_ceil.mp hp_range
        have hp_lt_X : (p : ℝ) < (X : ℝ) := by
          calc (p : ℝ) < (X : ℝ) ^ ((1 : ℝ) / 5) := hp_lt_X15
            _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hXr (by norm_num)
            _ = (X : ℝ) := Real.rpow_one _
        have hPgeX : X ≤ P := by
          have hnge : X ≤ n := (Finset.mem_Ico.mp hn_win).1
          have hK1 : (1 : ℤ) ≤ K := hAmen.1
          have hnnonneg : (0 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.zero_le n
          have hXleN : (X : ℤ) ≤ (n : ℤ) := by exact_mod_cast hnge
          have hKmul : (n : ℤ) ≤ K * (n : ℤ) :=
            le_mul_of_one_le_left hnnonneg hK1
          have hPge : (X : ℤ) ≤ (P : ℤ) := by
            rw [hPcast]
            linarith
          exact_mod_cast hPge
        have hp_lt_P : p < P := by
          have hPX : (X : ℝ) ≤ (P : ℝ) := by exact_mod_cast hPgeX
          have : (p : ℝ) < (P : ℝ) := hp_lt_X.trans_le hPX
          exact_mod_cast this
        intro hdvd
        have hdvdZ : (p : ℤ) ∣ (P : ℤ) := by
          rw [hPcast]
          exact hdvd
        have hdvdP : p ∣ P := Int.natCast_dvd_natCast.mp hdvdZ
        have heq := (Nat.prime_dvd_prime_iff_eq hp_prime hPprime).mp hdvdP
        omega
    exact ⟨ℓ, hℓ_mem_sw, hn_sifted⟩
  calc (∑ n ∈ smallS \ largeS, ω n)
      ≤ ∑ n ∈ smallS \ largeS,
          ∑ ℓ ∈ Sw.filter (fun ℓ => n ∈ Sset ℓ), ω n := by
        apply Finset.sum_le_sum
        intro n hn
        obtain ⟨ℓ0, hℓ0, hnℓ0⟩ := hcover n hn
        have hmem : ℓ0 ∈ Sw.filter (fun ℓ => n ∈ Sset ℓ) :=
          Finset.mem_filter.mpr ⟨hℓ0, hnℓ0⟩
        have hnonneg : ∀ ℓ ∈ Sw.filter (fun ℓ => n ∈ Sset ℓ), 0 ≤ ω n :=
          fun _ _ => hω n
        exact Finset.single_le_sum hnonneg hmem
    _ = ∑ ℓ ∈ Sw, ∑ n ∈ (smallS \ largeS).filter (fun n => n ∈ Sset ℓ), ω n := by
        have hrewrite : ∀ n ∈ smallS \ largeS,
            (∑ ℓ ∈ Sw.filter (fun ℓ => n ∈ Sset ℓ), ω n) =
              ∑ ℓ ∈ Sw, if n ∈ Sset ℓ then ω n else 0 := by
          intro n hn
          rw [Finset.sum_filter]
        rw [Finset.sum_congr rfl hrewrite]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro ℓ hℓ
        rw [Finset.sum_filter]
    _ ≤ ∑ ℓ ∈ Sw, ∑ n ∈ Sset ℓ, ω n := by
        apply Finset.sum_le_sum
        intro ℓ hℓ
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          exact (Finset.mem_filter.mp hn).2
        · intro n hn _
          exact hω n
private lemma sum_divisors_primeFactors_eq_powerset_m3x9c {P : ℕ} (hP0 : P ≠ 0)
    (hsq : Squarefree P) (F : Finset ℕ → ℝ) :
    (∑ d ∈ P.divisors, F d.primeFactors) =
      ∑ S ∈ P.primeFactors.powerset, F S := by
  have hh := Nat.sum_divisors_filter_squarefree
    (f := fun d => F d.primeFactors) hP0
  rw [Nat.divisors_filter_squarefree_of_squarefree hsq, Nat.factors_eq] at hh
  convert hh using 1
  apply Finset.sum_congr rfl
  intro S hS
  congr 1
  simp only [Finset.prod_val]
  exact (Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors
    ((Finset.mem_powerset.mp hS) hp)).symm

private lemma sum_divisors_eq_powerset_prod_m3x9c {P : ℕ} (hP0 : P ≠ 0)
    (hsq : Squarefree P) (g : ℕ → ℝ) :
    (∑ d ∈ P.divisors, g d) =
      ∑ S ∈ P.primeFactors.powerset, g (∏ p ∈ S, p) := by
  have hh := Nat.sum_divisors_filter_squarefree (f := fun d => g d) hP0
  rw [Nat.divisors_filter_squarefree_of_squarefree hsq, Nat.factors_eq] at hh
  convert hh using 1
  apply Finset.sum_congr rfl
  intro S hS
  congr 1
  simp [Finset.prod_val]

private lemma sum_powerset_superset_prod_m3x9c (Q S : Finset ℕ) (hSQ : S ⊆ Q)
    (x : ℕ → ℝ) :
    (∑ T ∈ Q.powerset.filter (fun T => S ⊆ T),
      (∏ p ∈ T, x p) * (∏ p ∈ Q \ T, (1 - x p))) = ∏ p ∈ S, x p := by
  let R := Q \ S
  have hReindex : (∑ T ∈ Q.powerset.filter (fun T => S ⊆ T),
      (∏ p ∈ T, x p) * (∏ p ∈ Q \ T, (1 - x p)))
      = ∑ U ∈ R.powerset, (∏ p ∈ S ∪ U, x p) * (∏ p ∈ Q \ (S ∪ U), (1 - x p)) := by
    symm
    apply Finset.sum_bij (fun U _ => S ∪ U)
    · intro U hU
      have hUR : U ⊆ Q \ S := Finset.mem_powerset.mp hU
      have hUQ : U ⊆ Q := hUR.trans (Finset.sdiff_subset)
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.subset_union_left⟩
      intro p hp
      rcases Finset.mem_union.mp hp with hpS | hpU
      · exact hSQ hpS
      · exact hUQ hpU
    · intro U1 hU1 U2 hU2 heq
      have h1 : U1 ⊆ Q \ S := Finset.mem_powerset.mp hU1
      have h2 : U2 ⊆ Q \ S := Finset.mem_powerset.mp hU2
      apply Finset.Subset.antisymm
      · intro p hp
        have hp' : p ∈ S ∪ U2 := by
          rw [← heq]; exact Finset.mem_union_right S hp
        rcases Finset.mem_union.mp hp' with hpS | hpU
        · exact absurd hpS (Finset.mem_sdiff.mp (h1 hp)).2
        · exact hpU
      · intro p hp
        have hp' : p ∈ S ∪ U1 := by
          rw [heq]; exact Finset.mem_union_right S hp
        rcases Finset.mem_union.mp hp' with hpS | hpU
        · exact absurd hpS (Finset.mem_sdiff.mp (h2 hp)).2
        · exact hpU
    · intro T hT
      have hTmem := Finset.mem_filter.mp hT
      have hTQ : T ⊆ Q := Finset.mem_powerset.mp hTmem.1
      have hST : S ⊆ T := hTmem.2
      refine ⟨T \ S, Finset.mem_powerset.mpr ?_, ?_⟩
      · intro p hp
        rw [Finset.mem_sdiff] at hp ⊢
        exact ⟨hTQ hp.1, hp.2⟩
      · ext p
        simp only [Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (hpS | ⟨hpT, hpS⟩)
          · exact hST hpS
          · exact hpT
        · intro hpT
          by_cases hpS : p ∈ S
          · exact Or.inl hpS
          · exact Or.inr ⟨hpT, hpS⟩
    · intro U _
      rfl
  rw [hReindex]
  have hUnionEq : ∀ U ∈ R.powerset, Q \ (S ∪ U) = R \ U := by
    intro U _
    ext p
    dsimp only [R]
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hTerm : ∀ U ∈ R.powerset,
      (∏ p ∈ S ∪ U, x p) * (∏ p ∈ Q \ (S ∪ U), (1 - x p))
      = (∏ p ∈ S, x p) * ((∏ p ∈ U, x p) * (∏ p ∈ R \ U, (1 - x p))) := by
    intro U hU
    have hUR : U ⊆ Q \ S := Finset.mem_powerset.mp hU
    have hdisj : Disjoint S U := by
      apply Finset.disjoint_left.mpr
      intro p hpS hpU
      exact (Finset.mem_sdiff.mp (hUR hpU)).2 hpS
    rw [Finset.prod_union hdisj, hUnionEq U hU]
    ring
  rw [Finset.sum_congr rfl hTerm]
  rw [← Finset.mul_sum]
  have hsum : (∑ U ∈ R.powerset, (∏ p ∈ U, x p) * (∏ p ∈ R \ U, (1 - x p))) = 1 := by
    rw [← Finset.prod_add x (fun p => 1 - x p) R]
    apply Finset.prod_eq_one
    intro p hp
    ring
  rw [hsum, mul_one]

private lemma dummy_weight_sum_nonneg_m3x9c
    (μ : ℕ → ℝ)
    (hμ : ∀ n, (if n = 1 then (1 : ℝ) else 0) ≤ ∑ d ∈ n.divisors, μ d)
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime ∧ 3 ≤ p)
    (ℓ : ℕ) (cin : ℝ) (hcin : 0 ≤ cin) :
    0 ≤ ∑ d ∈ (∏ p ∈ Q, p).divisors, μ d * (cin * (
      (∏ p ∈ Q, if p ∣ ℓ then (1 - 1 / ((p : ℝ) - 1))⁻¹ else 1) *
        (∏ p ∈ d.primeFactors, 1 / ((p : ℝ) - 1)) -
      ∏ p ∈ d.primeFactors, if p ∣ ℓ then 0 else 1 / ((p : ℝ) - 1))) := by
  classical
  let P := ∏ p ∈ Q, p
  let b : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1)
  let g : ℕ → ℝ := fun p => if p ∣ ℓ then 0 else b p
  let w : ℝ := ∏ p ∈ Q, if p ∣ ℓ then (1 - b p)⁻¹ else 1
  let F : Finset ℕ → ℝ := fun S => w * (∏ p ∈ S, b p) - ∏ p ∈ S, g p
  let W : Finset ℕ → ℝ := fun T =>
    w * (∏ p ∈ T, b p) * (∏ p ∈ Q \ T, (1 - b p)) -
      (∏ p ∈ T, g p) * (∏ p ∈ Q \ T, (1 - g p))
  have hP0 : P ≠ 0 := by
    dsimp [P]
    exact Finset.prod_ne_zero_iff.mpr fun p hp => (hQ p hp).1.ne_zero
  have hsq : Squarefree P := by
    dsimp [P]
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hQ p hp).1 (hQ q hq).1).mpr hpq)
    · intro p hp
      exact (hQ p hp).1.squarefree
  have hQpf : P.primeFactors = Q := by
    dsimp [P]
    exact Nat.primeFactors_prod fun p hp => (hQ p hp).1
  have hb_pos : ∀ p ∈ Q, 0 < b p := by
    intro p hp
    dsimp [b]
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (hQ p hp).2
    have hden : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    exact one_div_pos.mpr hden
  have hb_lt : ∀ p ∈ Q, b p < 1 := by
    intro p hp
    dsimp [b]
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (hQ p hp).2
    have hden : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    exact (div_lt_one hden).mpr (by linarith)
  have h1b_pos : ∀ p ∈ Q, 0 < 1 - b p := fun p hp => sub_pos.mpr (hb_lt p hp)
  have h1b_nonneg : ∀ p ∈ Q, 0 ≤ 1 - b p := fun p hp => (h1b_pos p hp).le
  have h1b_ne : ∀ p ∈ Q, (1 - b p) ≠ 0 := fun p hp => (h1b_pos p hp).ne'
  have hg_nonneg : ∀ p ∈ Q, 0 ≤ g p := by
    intro p hp
    dsimp [g]
    by_cases h : p ∣ ℓ <;> simp [h, (hb_pos p hp).le]
  have hg_le_one : ∀ p ∈ Q, g p ≤ 1 := by
    intro p hp
    dsimp [g]
    by_cases h : p ∣ ℓ
    · simp [h]
    · simp only [h, ite_false]
      exact (hb_lt p hp).le
  have h1g_nonneg : ∀ p ∈ Q, 0 ≤ 1 - g p := fun p hp => sub_nonneg.mpr (hg_le_one p hp)
  have hw_nonneg : 0 ≤ w := by
    dsimp [w]
    apply Finset.prod_nonneg
    intro p hp
    by_cases h : p ∣ ℓ
    · simp only [h, ite_true]
      exact inv_nonneg.mpr (h1b_nonneg p hp)
    · simp only [h, ite_false]
      norm_num
  have hW_nonneg : ∀ T ∈ Q.powerset, 0 ≤ W T := by
    intro T hT
    have hTQ : T ⊆ Q := Finset.mem_powerset.mp hT
    by_cases hhit : ∃ p ∈ T, p ∣ ℓ
    · obtain ⟨p, hpT, hpℓ⟩ := hhit
      have hgT0 : (∏ q ∈ T, g q) = 0 := by
        apply Finset.prod_eq_zero hpT
        simp [g, hpℓ]
      have hsecond : (∏ q ∈ T, g q) * (∏ q ∈ Q \ T, (1 - g q)) = 0 := by
        rw [hgT0, zero_mul]
      have hfirst : 0 ≤ w * (∏ q ∈ T, b q) * (∏ q ∈ Q \ T, (1 - b q)) := by
        apply mul_nonneg
        · apply mul_nonneg hw_nonneg
          exact Finset.prod_nonneg fun q hq => (hb_pos q (hTQ hq)).le
        · exact Finset.prod_nonneg fun q hq => h1b_nonneg q (Finset.mem_sdiff.mp hq).1
      dsimp only [W]
      rw [hsecond, sub_zero]
      exact hfirst
    · have hno : ∀ q ∈ T, ¬ q ∣ ℓ := by
        intro q hq hdvd
        exact hhit ⟨q, hq, hdvd⟩
      have hTg : (∏ q ∈ T, g q) = ∏ q ∈ T, b q := by
        apply Finset.prod_congr rfl
        intro q hq
        dsimp [g]
        rw [if_neg (hno q hq)]
      let D := Q.filter (fun q => q ∣ ℓ)
      let R := Q \ T
      have hDsub : D ⊆ R := by
        intro q hq
        obtain ⟨hqQ, hqd⟩ := Finset.mem_filter.mp hq
        refine Finset.mem_sdiff.mpr ⟨hqQ, ?_⟩
        intro hqT
        exact hhit ⟨q, hqT, hqd⟩
      have hRfilter : R.filter (fun q => q ∣ ℓ) = D := by
        ext q
        simp only [R, D, Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨hqQ, _⟩, hqd⟩; exact ⟨hqQ, hqd⟩
        · rintro ⟨hqQ, hqd⟩
          exact ⟨⟨hqQ, fun hqT => hhit ⟨q, hqT, hqd⟩⟩, hqd⟩
      have hw_eq : w = ∏ q ∈ D, (1 - b q)⁻¹ := by
        dsimp [w, D]
        rw [Finset.prod_filter]
      have hDne : (∏ q ∈ D, (1 - b q)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun q hq => h1b_ne q (Finset.mem_filter.mp hq).1
      have hsplit := Finset.prod_sdiff hDsub (f := fun q => 1 - b q)
      have hprodR : w * (∏ q ∈ R, (1 - b q)) = ∏ q ∈ R \ D, (1 - b q) := by
        calc w * (∏ q ∈ R, (1 - b q))
            = (∏ q ∈ D, (1 - b q)⁻¹) * ((∏ q ∈ R \ D, (1 - b q)) * (∏ q ∈ D, (1 - b q))) := by
              rw [hw_eq, ← hsplit]
          _ = (∏ q ∈ R \ D, (1 - b q)) * ((∏ q ∈ D, (1 - b q)⁻¹) * (∏ q ∈ D, (1 - b q))) := by
              ring
          _ = (∏ q ∈ R \ D, (1 - b q)) * 1 := by
              rw [Finset.prod_inv_distrib]
              rw [inv_mul_cancel₀ hDne]
          _ = ∏ q ∈ R \ D, (1 - b q) := by ring
      have hprodRg : (∏ q ∈ R, (1 - g q)) = ∏ q ∈ R \ D, (1 - b q) := by
        rw [← Finset.prod_filter_mul_prod_filter_not R (fun q => q ∣ ℓ) (fun q => 1 - g q)]
        have hDg : (∏ q ∈ R.filter (fun q => q ∣ ℓ), (1 - g q)) = 1 := by
          rw [hRfilter]
          apply Finset.prod_eq_one
          intro q hq
          have hqd : q ∣ ℓ := (Finset.mem_filter.mp hq).2
          dsimp [g]
          simp [hqd]
        have hRDg : (∏ q ∈ R.filter (fun q => ¬ q ∣ ℓ), (1 - g q)) =
            ∏ q ∈ R \ D, (1 - b q) := by
          have hset : R.filter (fun q => ¬ q ∣ ℓ) = R \ D := by
            ext q
            constructor
            · intro hq
              obtain ⟨hqR, hqd⟩ := Finset.mem_filter.mp hq
              exact Finset.mem_sdiff.mpr
                ⟨hqR, fun hD => hqd (Finset.mem_filter.mp hD).2⟩
            · intro hq
              obtain ⟨hqR, hnotD⟩ := Finset.mem_sdiff.mp hq
              apply Finset.mem_filter.mpr
              refine ⟨hqR, fun hd => hnotD ?_⟩
              exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hqR).1, hd⟩
          rw [hset]
          apply Finset.prod_congr rfl
          intro q hq
          have hqQ : q ∈ Q := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hq).1).1
          have hqd : ¬ q ∣ ℓ := fun hd =>
            (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr ⟨hqQ, hd⟩)
          dsimp [g]
          rw [if_neg hqd]
        rw [hDg, one_mul, hRDg]
      dsimp only [W]
      rw [hTg, hprodRg]
      change 0 ≤ w * (∏ q ∈ T, b q) * (∏ q ∈ R, (1 - b q)) -
        (∏ q ∈ T, b q) * (∏ q ∈ R \ D, (1 - b q))
      have hassoc : w * (∏ q ∈ T, b q) * (∏ q ∈ R, (1 - b q)) =
          (∏ q ∈ T, b q) * (w * (∏ q ∈ R, (1 - b q))) := by ring
      rw [hassoc, hprodR]
      norm_num
  have hF_expand : ∀ S ∈ Q.powerset, F S =
      ∑ T ∈ Q.powerset, (if S ⊆ T then W T else 0) := by
    intro S hS
    have hSQ : S ⊆ Q := Finset.mem_powerset.mp hS
    have hsum1 : (∑ T ∈ Q.powerset, (if S ⊆ T then W T else 0)) =
        ∑ T ∈ Q.powerset.filter (fun T => S ⊆ T), W T := by
      rw [Finset.sum_filter]
    rw [hsum1]
    have hsplit : (∑ T ∈ Q.powerset.filter (fun T => S ⊆ T), W T)
        = w * (∑ T ∈ Q.powerset.filter (fun T => S ⊆ T),
            (∏ p ∈ T, b p) * (∏ p ∈ Q \ T, (1 - b p))) -
          (∑ T ∈ Q.powerset.filter (fun T => S ⊆ T),
            (∏ p ∈ T, g p) * (∏ p ∈ Q \ T, (1 - g p))) := by
      calc
        (∑ T ∈ Q.powerset.filter (fun T => S ⊆ T), W T)
            = ∑ T ∈ Q.powerset.filter (fun T => S ⊆ T),
              (w * ((∏ p ∈ T, b p) * (∏ p ∈ Q \ T, (1 - b p))) -
                (∏ p ∈ T, g p) * (∏ p ∈ Q \ T, (1 - g p))) := by
              apply Finset.sum_congr rfl
              intro T hT
              dsimp only [W]
              ring
        _ = (∑ T ∈ Q.powerset.filter (fun T => S ⊆ T),
              w * ((∏ p ∈ T, b p) * (∏ p ∈ Q \ T, (1 - b p)))) -
            (∑ T ∈ Q.powerset.filter (fun T => S ⊆ T),
              (∏ p ∈ T, g p) * (∏ p ∈ Q \ T, (1 - g p))) := by
              rw [Finset.sum_sub_distrib]
        _ = w * (∑ T ∈ Q.powerset.filter (fun T => S ⊆ T),
              (∏ p ∈ T, b p) * (∏ p ∈ Q \ T, (1 - b p))) -
            (∑ T ∈ Q.powerset.filter (fun T => S ⊆ T),
              (∏ p ∈ T, g p) * (∏ p ∈ Q \ T, (1 - g p))) := by
              rw [Finset.mul_sum]
    rw [hsplit, sum_powerset_superset_prod_m3x9c Q S hSQ b,
      sum_powerset_superset_prod_m3x9c Q S hSQ g]
  have hF_eq : ∀ d ∈ P.divisors,
      μ d * (cin * ((∏ p ∈ Q, if p ∣ ℓ then (1 - b p)⁻¹ else 1) *
          (∏ p ∈ d.primeFactors, b p) - ∏ p ∈ d.primeFactors, g p))
      = μ (∏ p ∈ d.primeFactors, p) * (cin * F d.primeFactors) := by
    intro d hd
    have hdvd : d ∣ P := (Nat.mem_divisors.mp hd).1
    have hdsq : Squarefree d := Squarefree.squarefree_of_dvd hdvd hsq
    have hdprod : (∏ p ∈ d.primeFactors, p) = d := Nat.prod_primeFactors_of_squarefree hdsq
    rw [hdprod]
  have h1 := sum_divisors_primeFactors_eq_powerset_m3x9c hP0 hsq
      (fun S => μ (∏ p ∈ S, p) * (cin * F S))
  calc
    (∑ d ∈ P.divisors, μ d * (cin * (
      (∏ p ∈ Q, if p ∣ ℓ then (1 - 1 / ((p : ℝ) - 1))⁻¹ else 1) *
        (∏ p ∈ d.primeFactors, 1 / ((p : ℝ) - 1)) -
      ∏ p ∈ d.primeFactors, if p ∣ ℓ then 0 else 1 / ((p : ℝ) - 1))))
      = ∑ d ∈ P.divisors,
          μ (∏ p ∈ d.primeFactors, p) * (cin * F d.primeFactors) := by
        apply Finset.sum_congr rfl
        intro d hd
        exact hF_eq d hd
    _ = ∑ S ∈ P.primeFactors.powerset, μ (∏ p ∈ S, p) * (cin * F S) := h1
    _ = ∑ S ∈ Q.powerset, μ (∏ p ∈ S, p) * (cin * F S) := by rw [hQpf]
    _ = ∑ S ∈ Q.powerset, μ (∏ p ∈ S, p) *
          (cin * ∑ T ∈ Q.powerset, (if S ⊆ T then W T else 0)) := by
        apply Finset.sum_congr rfl
        intro S hS
        rw [hF_expand S hS]
    _ = cin * ∑ T ∈ Q.powerset, W T *
          (∑ S ∈ Q.powerset, if S ⊆ T then μ (∏ p ∈ S, p) else 0) := by
        have hstep1 : (∑ S ∈ Q.powerset, μ (∏ p ∈ S, p) *
            (cin * ∑ T ∈ Q.powerset, (if S ⊆ T then W T else 0)))
            = ∑ S ∈ Q.powerset, ∑ T ∈ Q.powerset,
              cin * ((if S ⊆ T then W T else 0) * μ (∏ p ∈ S, p)) := by
          apply Finset.sum_congr rfl
          intro S hS
          rw [Finset.mul_sum]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro T hT
          ring
        rw [hstep1, Finset.sum_comm]
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro T hT
        apply Finset.sum_congr rfl
        intro S hS
        by_cases h : S ⊆ T <;> simp [h] <;> ring
    _ ≥ 0 := by
        apply mul_nonneg hcin
        apply Finset.sum_nonneg
        intro T hT
        apply mul_nonneg (hW_nonneg T hT)
        have hTQ : T ⊆ Q := Finset.mem_powerset.mp hT
        have hPT0 : (∏ p ∈ T, p) ≠ 0 := by
          exact Finset.prod_ne_zero_iff.mpr fun p hp => (hQ p (hTQ hp)).1.ne_zero
        have hPTsq : Squarefree (∏ p ∈ T, p) := by
          apply Finset.squarefree_prod_of_pairwise_isCoprime
          · intro p hp q hq hpq
            exact Nat.coprime_iff_isRelPrime.mp
              ((Nat.coprime_primes (hQ p (hTQ hp)).1 (hQ q (hTQ hq)).1).mpr hpq)
          · intro p hp
            exact (hQ p (hTQ hp)).1.squarefree
        have hPTpf : (∏ p ∈ T, p).primeFactors = T := by
          exact Nat.primeFactors_prod fun p hp => (hQ p (hTQ hp)).1
        have hdiv := sum_divisors_eq_powerset_prod_m3x9c hPT0 hPTsq μ
        rw [hPTpf] at hdiv
        have hfilter : Q.powerset.filter (fun S => S ⊆ T) = T.powerset := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_powerset]
          constructor
          · exact fun h => h.2
          · intro hST
            exact ⟨hST.trans hTQ, hST⟩
        have hsum_eq : (∑ S ∈ Q.powerset,
            (if S ⊆ T then μ (∏ p ∈ S, p) else 0)) =
            ∑ d ∈ (∏ p ∈ T, p).divisors, μ d := by
          rw [hdiv, ← hfilter]
          rw [Finset.sum_filter]
        rw [hsum_eq]
        have hle := hμ (∏ p ∈ T, p)
        by_cases hone : (∏ p ∈ T, p) = 1
        · rw [if_pos hone] at hle; linarith
        · rw [if_neg hone] at hle; exact hle
private lemma rosser_support_linArc_m3x9c
    {K b : ℤ} {X : ℕ} {ρ : ℝ} (hρlo : 1 / 3 < ρ) (hρhi : ρ < 1 / 2)
    (hX : 32 ≤ X) {d : ℕ}
    (hdvd : d ∣ ∏ p ∈ switchingPrimes985 K X 1, p)
    (hne : LeanLab.AlmostPrimeSums.Decomp1527b.rosserWeight ((X : ℝ) ^ ρ) true d ≠ 0) :
    d ∈ linArcModuli K X ρ := by
  let D : ℝ := (X : ℝ) ^ ρ
  let z : ℝ := (X : ℝ) ^ ((1 : ℝ) / 5)
  have hX1 : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hD1 : 1 < D := by
    dsimp [D]
    calc (1 : ℝ) = (1 : ℝ) ^ ρ := (Real.one_rpow ρ).symm
      _ < (X : ℝ) ^ ρ := Real.rpow_lt_rpow (by norm_num) hX1 (by linarith)
  have hadm : Squarefree d ∧ ∀ m < (LeanLab.AlmostPrimeSums.Decomp1527b.decPrimes d).length,
      (true = true ↔ m % 2 = 0) →
      (((LeanLab.AlmostPrimeSums.Decomp1527b.decPrimes d).take m).prod : ℝ) *
        ((LeanLab.AlmostPrimeSums.Decomp1527b.decPrimes d).getD m 0 : ℝ) ^ 3 < D := by
    by_contra hh
    apply hne
    unfold LeanLab.AlmostPrimeSums.Decomp1527b.rosserWeight
    rw [if_neg hh]
  have hdD : (d : ℝ) < D := by
    rcases LeanLab.AlmostPrimeSums.Decomp1527b.rosserWeight_support D hD1 true d hne with hlt | hprime
    · exact hlt
    · have hdec : LeanLab.AlmostPrimeSums.Decomp1527b.decPrimes d = [d] := by
        dsimp [LeanLab.AlmostPrimeSums.Decomp1527b.decPrimes]
        have hpf : d.primeFactors = {d} := by
          ext q
          rw [Nat.mem_primeFactors]
          constructor
          · rintro ⟨hq, hqd, _⟩
            exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hprime).mp hqd)
          · intro hq
            rw [Finset.mem_singleton.mp hq]
            exact ⟨hprime, dvd_rfl, hprime.ne_zero⟩
        rw [hpf]
        simp
      have hcond := hadm.2 0 (by rw [hdec]; simp) (by norm_num)
      rw [hdec] at hcond
      simp at hcond
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hprime.one_le
      have hle : (d : ℝ) ≤ (d : ℝ) ^ 3 := by
        have hpow := pow_le_pow_right₀ hd1 (show 1 ≤ 3 by norm_num)
        simpa using hpow
      linarith
  unfold linArcModuli
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.le_floor hdD.le)
  · refine ⟨?_, ?_⟩
    · unfold LinSupport
      refine ⟨hdD.le, LeanLab.AlmostPrimeSums.Decomp1527b.decPrimes d, ?_, ?_, ?_, ?_⟩
      · have hprod : (LeanLab.AlmostPrimeSums.Decomp1527b.decPrimes d).prod = d := by
          calc (LeanLab.AlmostPrimeSums.Decomp1527b.decPrimes d).prod =
              ∏ p ∈ d.primeFactors, p :=
              (Finset.sort_perm_toList _ _).prod_eq.trans (by simp)
            _ = d := Nat.prod_primeFactors_of_squarefree hadm.1
        exact hprod
      · dsimp [LeanLab.AlmostPrimeSums.Decomp1527b.decPrimes]
        simpa using (Finset.sortedGT_sort d.primeFactors).pairwise
      · intro p hp
        have hpmem : p ∈ d.primeFactors := by
          simpa [LeanLab.AlmostPrimeSums.Decomp1527b.decPrimes] using hp
        have hpprime := Nat.prime_of_mem_primeFactors hpmem
        have hpdvdP : p ∣ ∏ q ∈ switchingPrimes985 K X 1, q :=
          (Nat.dvd_of_mem_primeFactors hpmem).trans hdvd
        obtain ⟨q, hq, hpq⟩ := hpprime.prime.dvd_finsetProd_iff (id) |>.mp hpdvdP
        have hqprime := (Finset.mem_filter.mp hq).2.1
        have hpqq : p = q := (Nat.prime_dvd_prime_iff_eq hpprime hqprime).mp hpq
        have hpSw : p ∈ switchingPrimes985 K X 1 := by rwa [hpqq]
        have hpRange : p < ⌈z⌉₊ := Finset.mem_range.mp (Finset.mem_filter.mp hpSw).1
        have hpzlt : (p : ℝ) < z := Nat.lt_ceil.mp hpRange
        exact ⟨hpprime, le_of_lt hpzlt⟩
      · intro k hk1 hklen
        have hm : 2 * k - 2 < (LeanLab.AlmostPrimeSums.Decomp1527b.decPrimes d).length := by omega
        have heven : (2 * k - 2) % 2 = 0 := by omega
        have hcond := hadm.2 (2 * k - 2) hm (by simp [heven])
        have hget : (LeanLab.AlmostPrimeSums.Decomp1527b.decPrimes d).getD (2 * k - 2) 0 =
            (LeanLab.AlmostPrimeSums.Decomp1527b.decPrimes d).getD (2 * k - 2) 1 := by
          have h1 := List.getD_eq_getElem (l := LeanLab.AlmostPrimeSums.Decomp1527b.decPrimes d)
            (d := 0) hm
          have h2 := List.getD_eq_getElem (l := LeanLab.AlmostPrimeSums.Decomp1527b.decPrimes d)
            (d := 1) hm
          rw [h1, h2]
        rw [hget] at hcond
        exact le_of_lt hcond
    · have hdprod : (∏ p ∈ d.primeFactors, p) = d := Nat.prod_primeFactors_of_squarefree hadm.1
      have hcop : IsCoprime (∏ p ∈ d.primeFactors, (p : ℤ)) K := by
        apply IsCoprime.prod_left
        intro p hp
        have hpprime := Nat.prime_of_mem_primeFactors hp
        have hpdvdP : p ∣ ∏ q ∈ switchingPrimes985 K X 1, q :=
          (Nat.dvd_of_mem_primeFactors hp).trans hdvd
        obtain ⟨q, hq, hpq⟩ := hpprime.prime.dvd_finsetProd_iff (id) |>.mp hpdvdP
        have hqprime := (Finset.mem_filter.mp hq).2.1
        have hpqq : p = q := (Nat.prime_dvd_prime_iff_eq hpprime hqprime).mp hpq
        have hpSw : p ∈ switchingPrimes985 K X 1 := by rwa [hpqq]
        have hcopK : Nat.Coprime p (K.natAbs * 1) := (Finset.mem_filter.mp hpSw).2.2.2
        have hcopK' : Nat.Coprime p K.natAbs := by simpa using hcopK
        rw [Int.isCoprime_iff_nat_coprime]
        simpa using hcopK'
      have hcast : (∏ p ∈ d.primeFactors, (p : ℤ)) = (d : ℤ) := by
        rw [← Finset.prod_natCast (s := d.primeFactors) (f := fun p => p)]
        rw [hdprod]
      rwa [hcast] at hcop

private lemma switchingPrimes_ell_iff_m3x9c (K : ℤ) (X ℓ p : ℕ) :
    p ∈ switchingPrimes985 K X ℓ ↔
      p ∈ switchingPrimes985 K X 1 ∧ ¬ p ∣ ℓ := by
  classical
  constructor
  · intro hp
    obtain ⟨hr, hpp, h2, hcop⟩ := Finset.mem_filter.mp hp
    have hnotdvd : ¬ p ∣ K.natAbs * ℓ := hpp.coprime_iff_not_dvd.mp hcop
    have hnotK : ¬ p ∣ K.natAbs := fun h => hnotdvd (dvd_mul_of_dvd_left h ℓ)
    have hnotℓ : ¬ p ∣ ℓ := fun h => hnotdvd (dvd_mul_of_dvd_right h K.natAbs)
    refine ⟨Finset.mem_filter.mpr ⟨hr, hpp, h2, ?_⟩, hnotℓ⟩
    have hcopK : Nat.Coprime p K.natAbs := hpp.coprime_iff_not_dvd.mpr hnotK
    simpa using hcopK
  · rintro ⟨h1, hnotℓ⟩
    obtain ⟨hr, hpp, h2, hcopK⟩ := Finset.mem_filter.mp h1
    have hnotK : ¬ p ∣ K.natAbs := hpp.coprime_iff_not_dvd.mp (by simpa using hcopK)
    have hnotdvd : ¬ p ∣ K.natAbs * ℓ := by
      intro h
      rcases hpp.dvd_mul.mp h with hK | hℓ
      · exact hnotK hK
      · exact hnotℓ hℓ
    have hcop : Nat.Coprime p (K.natAbs * ℓ) := hpp.coprime_iff_not_dvd.mpr hnotdvd
    exact Finset.mem_filter.mpr ⟨hr, hpp, h2, hcop⟩

private lemma rep_dvd_one_contra_m3x9c {K b : ℤ} {ℓ n p q : ℕ}
    (hp : p.Prime) (hℓ : p ∣ ℓ) (hq : K * (n : ℤ) + b = (ℓ : ℤ) * q + 1)
    (hdiv : (p : ℤ) ∣ K * (n : ℤ) + b) : False := by
  have hpℓZ : (p : ℤ) ∣ (ℓ : ℤ) := by exact_mod_cast hℓ
  have hsub : (p : ℤ) ∣ K * (n : ℤ) + b - 1 := by
    rw [hq]
    have h1 : ((ℓ : ℤ) * (q : ℤ) + 1) - 1 = (ℓ : ℤ) * (q : ℤ) := by ring
    rw [h1]
    exact dvd_mul_of_dvd_left hpℓZ (q : ℤ)
  have h1 : (p : ℤ) ∣ 1 := by
    have hh := dvd_sub hdiv hsub
    convert hh using 1
    ring
  have h1nat : p ∣ 1 := by
    have h1' : (p : ℤ) ∣ ((1 : ℕ) : ℤ) := by simpa using h1
    exact Int.natCast_dvd_natCast.mp h1'
  exact hp.not_dvd_one h1nat

private lemma switchingSifted_iff_P1_m3x9c {K b : ℤ} {X ℓ n : ℕ}
    (hrep : n ∈ linArcPrimeIndices K b X ℓ 1) :
    n ∈ switchingSifted985 K b X ℓ ↔
      n ∈ linArcPrimeIndices K b X ℓ 1 ∧
        ∀ p ∈ switchingPrimes985 K X 1, ¬ (p : ℤ) ∣ K * (n : ℤ) + b := by
  unfold switchingSifted985
  constructor
  · intro hmemS
    obtain ⟨hmem, hcond⟩ := Finset.mem_filter.mp hmemS
    refine ⟨hmem, fun p hp1 => ?_⟩
    by_cases hpℓ : p ∈ switchingPrimes985 K X ℓ
    · exact hcond p hpℓ
    · have hpprime : p.Prime := (Finset.mem_filter.mp hp1).2.1
      have hdvdℓ : p ∣ ℓ := by
        by_contra hnd
        exact hpℓ ((switchingPrimes_ell_iff_m3x9c K X ℓ p).mpr ⟨hp1, hnd⟩)
      obtain ⟨q, hqprime, hqeq⟩ := (Finset.mem_filter.mp hrep).2.1
      intro hdiv
      exact rep_dvd_one_contra_m3x9c hpprime hdvdℓ hqeq hdiv
  · rintro ⟨hmem, hcondP1⟩
    apply Finset.mem_filter.mpr
    refine ⟨hmem, fun p hpℓ => ?_⟩
    have hp1 : p ∈ switchingPrimes985 K X 1 :=
      ((switchingPrimes_ell_iff_m3x9c K X ℓ p).mp hpℓ).1
    exact hcondP1 p hp1

private lemma not_dvd_of_not_coprime_m3x9c {K b : ℤ} {X ℓ d n : ℕ}
    (hrep : n ∈ linArcPrimeIndices K b X ℓ 1) (hnot : ¬ Nat.Coprime ℓ d) :
    ¬ (d : ℤ) ∣ K * (n : ℤ) + b := by
  intro hdiv
  obtain ⟨p, hpprime, hpℓ, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
  have hpD : (p : ℤ) ∣ (d : ℤ) := by exact_mod_cast hpd
  have hpM : (p : ℤ) ∣ K * (n : ℤ) + b := hpD.trans hdiv
  obtain ⟨q, hqprime, hqeq⟩ := (Finset.mem_filter.mp hrep).2.1
  exact rep_dvd_one_contra_m3x9c hpprime hpℓ hqeq hpM

private lemma inv_totient_eq_prod_m3x9c {d : ℕ} (hdsq : Squarefree d) :
    (1 : ℝ) / (d.totient : ℝ) = ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 1)) := by
  have hdprod : (∏ p ∈ d.primeFactors, p) = d := Nat.prod_primeFactors_of_squarefree hdsq
  have hd0 : d ≠ 0 := hdsq.ne_zero
  have hprod0 : (∏ p ∈ d.primeFactors, p) ≠ 0 := by rw [hdprod]; exact hd0
  have htotNat : d.totient = ∏ p ∈ d.primeFactors, (p - 1) := by
    have h := Nat.totient_eq_div_primeFactors_mul d
    rw [hdprod, Nat.div_self (Nat.pos_of_ne_zero hd0), one_mul] at h
    exact h
  have htotR : (d.totient : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
    rw [htotNat, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
    rw [Nat.cast_sub hp1]
    simp
  rw [htotR]
  simp only [one_div, Finset.prod_inv_distrib]

private lemma prod_g_eq_m3x9c {d ℓ : ℕ} (hdsq : Squarefree d) :
    (∏ p ∈ d.primeFactors, (if p ∣ ℓ then (0 : ℝ) else 1 / ((p : ℝ) - 1)))
      = if Nat.Coprime ℓ d then (1 : ℝ) / (d.totient : ℝ) else 0 := by
  by_cases hcop : Nat.Coprime ℓ d
  · rw [if_pos hcop]
    have hno : ∀ p ∈ d.primeFactors, ¬ p ∣ ℓ := by
      intro p hp hpℓ
      have hpdvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hpg : p ∣ Nat.gcd ℓ d := Nat.dvd_gcd hpℓ hpdvd
      have hgcd : Nat.gcd ℓ d = 1 := hcop
      rw [hgcd] at hpg
      exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one hpg
    have hprod : (∏ p ∈ d.primeFactors,
        (if p ∣ ℓ then (0 : ℝ) else 1 / ((p : ℝ) - 1))) =
        ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 1)) := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [if_neg (hno p hp)]
    rw [hprod, ← inv_totient_eq_prod_m3x9c hdsq]
  · rw [if_neg hcop]
    obtain ⟨p, hpprime, hpℓ, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
    have hpdvd : p ∣ d := hpd
    have hpmem : p ∈ d.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hpprime, hpdvd, hdsq.ne_zero⟩
    apply Finset.prod_eq_zero hpmem
    rw [if_pos hpℓ]

private lemma finite_sieve_sum_le_m3x9c
    {Pprod : ℕ} (hsq : Squarefree Pprod)
    (Pprime : Finset ℕ) (hPpf : Pprod.primeFactors = Pprime)
    (hPprime : ∀ p ∈ Pprime, p.Prime)
    (μ : ℕ → ℝ)
    (hμ : ∀ n, (if n = 1 then (1 : ℝ) else 0) ≤ ∑ d ∈ n.divisors, μ d)
    (L : Finset ℕ) (S : ℕ → Finset ℕ) (M : ℕ → ℕ)
    (hMpos : ∀ ℓ ∈ L, ∀ n ∈ S ℓ, 0 < M n)
    (ω : ℕ → ℝ) (hω : ∀ n, 0 ≤ ω n) :
    (∑ ℓ ∈ L, ∑ n ∈ S ℓ, if (∀ p ∈ Pprime, ¬ p ∣ M n) then ω n else 0)
      ≤ ∑ d ∈ Pprod.divisors, μ d *
          (∑ ℓ ∈ L, ∑ n ∈ S ℓ, if d ∣ M n then ω n else 0) := by
  have hPprod0 : Pprod ≠ 0 := hsq.ne_zero
  have hpair : ∀ (ℓ : ℕ), ℓ ∈ L → ∀ n : ℕ, n ∈ S ℓ →
      (if (∀ p ∈ Pprime, ¬ p ∣ M n) then ω n else 0)
        ≤ ∑ d ∈ Pprod.divisors, μ d * (if d ∣ M n then ω n else 0) := by
    intro ℓ hℓ n hn
    let m := M n
    have hm0 : 0 < m := hMpos ℓ hℓ n hn
    let g := Nat.gcd Pprod m
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_right Pprod hm0
    have hiff : (∀ p ∈ Pprime, ¬ p ∣ m) ↔ Nat.Coprime Pprod m := by
      constructor
      · intro hno
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨p, hpprime, hpdvdg⟩ := Nat.exists_prime_and_dvd hne
        have hpP : p ∈ Pprime := by
          rw [← hPpf]
          exact Nat.mem_primeFactors.mpr
            ⟨hpprime, hpdvdg.trans (Nat.gcd_dvd_left Pprod m), hPprod0⟩
        exact hno p hpP (hpdvdg.trans (Nat.gcd_dvd_right Pprod m))
      · intro hcop p hp hpm
        have hpprime := hPprime p hp
        have hpP : p ∣ Pprod := by
          have hpPf : p ∈ Pprod.primeFactors := by rw [hPpf]; exact hp
          exact Nat.dvd_of_mem_primeFactors hpPf
        have hpg : p ∣ g := Nat.dvd_gcd hpP hpm
        have hcop1 : Nat.gcd Pprod m = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
        rw [show g = 1 from hcop1] at hpg
        exact hpprime.not_dvd_one hpg
    have hg_iff : (∀ p ∈ Pprime, ¬ p ∣ m) ↔ g = 1 :=
      hiff.trans (by exact Nat.coprime_iff_gcd_eq_one)
    have hfilter : Pprod.divisors.filter (fun d => d ∣ m) = g.divisors := by
      ext d
      rw [Finset.mem_filter, Nat.mem_divisors, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hdP, _⟩, hdm⟩
        exact ⟨Nat.dvd_gcd hdP hdm, hgpos.ne'⟩
      · rintro ⟨hdg, _⟩
        exact ⟨⟨hdg.trans (Nat.gcd_dvd_left Pprod m), hPprod0⟩,
          hdg.trans (Nat.gcd_dvd_right Pprod m)⟩
    have hR : (∑ d ∈ Pprod.divisors, μ d * (if d ∣ m then ω n else 0))
        = ω n * ∑ d ∈ g.divisors, μ d := by
      have h1 : (∑ d ∈ Pprod.divisors, μ d * (if d ∣ m then ω n else 0))
          = ∑ d ∈ Pprod.divisors.filter (fun d => d ∣ m), μ d * ω n := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro d hd
        by_cases hdm : d ∣ m <;> simp [hdm]
      rw [h1, hfilter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      ring
    have hstep : (if (∀ p ∈ Pprime, ¬ p ∣ m) then ω n else 0)
        ≤ ω n * (if g = 1 then (1 : ℝ) else 0) := by
      by_cases hc : ∀ p ∈ Pprime, ¬ p ∣ m
      · have hg1 : g = 1 := hg_iff.mp hc
        rw [if_pos hc, if_pos hg1]
        norm_num
      · have hg1 : g ≠ 1 := fun h1 => hc (hg_iff.mpr h1)
        rw [if_neg hc, if_neg hg1]
        simp
    calc (if (∀ p ∈ Pprime, ¬ p ∣ m) then ω n else 0)
        ≤ ω n * (if g = 1 then (1 : ℝ) else 0) := hstep
      _ ≤ ω n * (∑ d ∈ g.divisors, μ d) := by
          apply mul_le_mul_of_nonneg_left _ (hω n)
          have hle := hμ g
          by_cases hg1 : g = 1
          · rw [if_pos hg1] at hle
            simpa [hg1] using hle
          · rw [if_neg hg1] at hle
            simpa [hg1] using hle
      _ = ∑ d ∈ Pprod.divisors, μ d * (if d ∣ m then ω n else 0) := hR.symm
  calc
    (∑ ℓ ∈ L, ∑ n ∈ S ℓ, if (∀ p ∈ Pprime, ¬ p ∣ M n) then ω n else 0)
      ≤ ∑ ℓ ∈ L, ∑ n ∈ S ℓ,
          ∑ d ∈ Pprod.divisors, μ d * (if d ∣ M n then ω n else 0) :=
        Finset.sum_le_sum fun ℓ hℓ => Finset.sum_le_sum fun n hn => hpair ℓ hℓ n hn
    _ = ∑ ℓ ∈ L, ∑ d ∈ Pprod.divisors,
          ∑ n ∈ S ℓ, μ d * (if d ∣ M n then ω n else 0) := by
        apply Finset.sum_congr rfl
        intro ℓ hℓ
        exact Finset.sum_comm
    _ = ∑ d ∈ Pprod.divisors, ∑ ℓ ∈ L,
          ∑ n ∈ S ℓ, μ d * (if d ∣ M n then ω n else 0) :=
        Finset.sum_comm
    _ = ∑ d ∈ Pprod.divisors, μ d *
          (∑ ℓ ∈ L, ∑ n ∈ S ℓ, if d ∣ M n then ω n else 0) := by
        apply Finset.sum_congr rfl
        intro d hd
        simp_rw [Finset.mul_sum]

private lemma rem_eq_discLin_m3x9c
    {K b : ℤ} {X : ℕ} {L : Finset ℕ}
    (hL : L ⊆ linArcScales K b X 1)
    (d : ℕ) (ω : ℕ → ℝ) :
    (discLin K b X (fun n => (ω n : ℂ)) (fun ℓ => if ℓ ∈ L then (1 : ℂ) else 0) d).re
      = (∑ ℓ ∈ L, if Nat.Coprime ℓ d then
            (∑ n ∈ linArcPrimeIndices K b X ℓ 1,
              if (d : ℤ) ∣ K * (n : ℤ) + b then ω n else 0)
          else 0)
        - (((K : ℝ) / (Nat.totient (K.natAbs / Int.gcd (b - 1) K) : ℝ)) *
            (1 / (d.totient : ℝ)) *
            (∑ ℓ ∈ L, if Nat.Coprime ℓ d then
              (∑ n ∈ win X, ω n / ((ℓ : ℝ) * Real.log ((K : ℝ) * n / ℓ))) else 0)) := by
  classical
  let u : ℕ → ℂ := fun n => (ω n : ℂ)
  let g : ℕ → ℂ := fun ℓ => if ℓ ∈ L then (1 : ℂ) else 0
  let c0 : ℝ := (K : ℝ) / (Nat.totient (K.natAbs / Int.gcd (b - 1) K) : ℝ)
  let big : Finset ℕ := (Icc 1 ⌊(X : ℝ) ^ ((9 : ℝ) / 10)⌋₊).filter
      (fun ℓ : ℕ => Int.gcd (ℓ : ℤ) K = Int.gcd (b - 1) K ∧ Nat.Coprime ℓ d)
  have hbr : ∀ ℓ : ℕ, (brLin K b X u ℓ d).re =
      (∑ n ∈ linArcPrimeIndices K b X ℓ 1,
          if (d : ℤ) ∣ K * (n : ℤ) + b then ω n else 0)
        - c0 * (1 / (d.totient : ℝ)) *
          (∑ n ∈ win X, ω n / ((ℓ : ℝ) * Real.log ((K : ℝ) * n / ℓ))) := by
    intro ℓ
    let Afilter := (win X).filter (fun n : ℕ =>
      (∃ p : ℕ, p.Prime ∧ K * (n : ℤ) + b = (ℓ : ℤ) * p + 1) ∧
        (d : ℤ) ∣ K * (n : ℤ) + b)
    have hAeq : Afilter =
        (linArcPrimeIndices K b X ℓ 1).filter
          (fun n : ℕ => (d : ℤ) ∣ K * (n : ℤ) + b) := by
      ext n
      simp only [Afilter, linArcPrimeIndices, Finset.mem_filter]
      constructor
      · rintro ⟨hnw, hex, hd⟩
        exact ⟨⟨hnw, hex, by simp⟩, hd⟩
      · rintro ⟨⟨hnw, hex, _⟩, hd⟩
        exact ⟨hnw, hex, hd⟩
    have hAre : ((∑ n ∈ Afilter, u n)).re =
        ∑ n ∈ linArcPrimeIndices K b X ℓ 1,
          if (d : ℤ) ∣ K * (n : ℤ) + b then ω n else 0 := by
      calc ((∑ n ∈ Afilter, u n)).re = ∑ n ∈ Afilter, ω n := by
            rw [Complex.re_sum]
            apply Finset.sum_congr rfl
            intro n hn
            simp [u]
        _ = ∑ n ∈ linArcPrimeIndices K b X ℓ 1,
              if (d : ℤ) ∣ K * (n : ℤ) + b then ω n else 0 := by
            rw [hAeq, Finset.sum_filter]
    have hBre : ((∑ n ∈ win X,
        u n / (((ℓ : ℝ) * Real.log ((K : ℝ) * n / ℓ) : ℝ) : ℂ))).re =
        ∑ n ∈ win X, ω n / ((ℓ : ℝ) * Real.log ((K : ℝ) * n / ℓ)) := by
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro n hn
      rw [show u n = (ω n : ℂ) from rfl]
      rw [← Complex.ofReal_div, Complex.ofReal_re]
    unfold brLin
    rw [Complex.sub_re, Complex.re_ofReal_mul]
    have hAre' : ((∑ n ∈ (win X).filter (fun n : ℕ =>
        (∃ p : ℕ, p.Prime ∧ K * (n : ℤ) + b = (ℓ : ℤ) * p + 1) ∧
          (d : ℤ) ∣ K * (n : ℤ) + b), u n)).re =
        ∑ n ∈ linArcPrimeIndices K b X ℓ 1,
          if (d : ℤ) ∣ K * (n : ℤ) + b then ω n else 0 := by
      exact hAre
    have hBre' : ((∑ n ∈ win X,
        u n / (((ℓ : ℝ) * Real.log ((K : ℝ) * n / ℓ) : ℝ) : ℂ))).re =
        ∑ n ∈ win X, ω n / ((ℓ : ℝ) * Real.log ((K : ℝ) * n / ℓ)) := hBre
    rw [hAre', hBre']
    have hcoef : (((1 / (d.totient : ℝ)) *
          ((K : ℝ) / (Nat.totient (K.natAbs / Int.gcd (b - 1) K) : ℝ))) : ℝ)
        = c0 * (1 / (d.totient : ℝ)) := by
      dsimp [c0]; ring
    rw [hcoef]
  have hfilterL : big.filter (fun ℓ => ℓ ∈ L) = L.filter (fun ℓ => Nat.Coprime ℓ d) := by
    ext ℓ
    constructor
    · intro h
      obtain ⟨hbig, hℓL⟩ := Finset.mem_filter.mp h
      have hcop := (Finset.mem_filter.mp hbig).2.2
      exact Finset.mem_filter.mpr ⟨hℓL, hcop⟩
    · intro h
      obtain ⟨hℓL, hcop⟩ := Finset.mem_filter.mp h
      have hmem : ℓ ∈ linArcScales K b X 1 := hL hℓL
      unfold linArcScales at hmem
      obtain ⟨hIcc, hgcd, _⟩ := Finset.mem_filter.mp hmem
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hIcc, hgcd, hcop⟩, hℓL⟩
  have hdisc : (discLin K b X u g d) =
      ∑ ℓ ∈ L.filter (fun ℓ => Nat.Coprime ℓ d), brLin K b X u ℓ d := by
    unfold discLin
    change (∑ ℓ ∈ big, g ℓ * brLin K b X u ℓ d) = _
    calc (∑ ℓ ∈ big, g ℓ * brLin K b X u ℓ d)
        = ∑ ℓ ∈ big, (if ℓ ∈ L then brLin K b X u ℓ d else 0) := by
          apply Finset.sum_congr rfl
          intro ℓ hℓ
          dsimp [g]
          by_cases h : ℓ ∈ L <;> simp [h]
      _ = ∑ ℓ ∈ big.filter (fun ℓ => ℓ ∈ L), brLin K b X u ℓ d := by
          rw [← Finset.sum_filter]
      _ = ∑ ℓ ∈ L.filter (fun ℓ => Nat.Coprime ℓ d), brLin K b X u ℓ d := by
          rw [hfilterL]
  rw [hdisc]
  rw [Complex.re_sum]
  simp_rw [hbr]
  rw [Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_filter]
  · rw [Finset.sum_filter]
    have hfac : (∑ ℓ ∈ L, if Nat.Coprime ℓ d then
          c0 * (1 / (d.totient : ℝ)) *
            (∑ n ∈ win X, ω n / ((ℓ : ℝ) * Real.log ((K : ℝ) * n / ℓ)))
        else 0)
        = c0 * (1 / (d.totient : ℝ)) *
          (∑ ℓ ∈ L, if Nat.Coprime ℓ d then
            (∑ n ∈ win X, ω n / ((ℓ : ℝ) * Real.log ((K : ℝ) * n / ℓ))) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ℓ hℓ
      by_cases h : Nat.Coprime ℓ d <;> simp [h]
    rw [hfac]

private lemma linear_density_primes_m3x9c :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 ≤ p) →
        ∀ w y : ℝ, 2 ≤ w → w ≤ y →
          (∏ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < y),
            (1 - 1 / ((p : ℝ) - 1))⁻¹) ≤
            Real.log y / Real.log w * (1 + B / Real.log w) := by
  let C : ℝ := 22
  have hC : 0 ≤ C := by dsimp only [C]; norm_num
  let B := (Real.exp (2 * C) - 1) / 2
  have hB : 0 ≤ B := div_nonneg
    (sub_nonneg.mpr (Real.one_le_exp (by positivity))) (by norm_num)
  refine ⟨B, hB, ?_⟩
  intro P hP w y hw hwy
  let S := P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < y)
  let u := max 2 (w - 1)
  have hu : 2 ≤ u := le_max_left _ _
  have huw : u ≤ w := max_le hw (by linarith)
  have huy := huw.trans hwy
  have hw2u : w ≤ 2 * u := by linarith [le_max_right (2 : ℝ) (w - 1)]
  have hLu := Real.log_pos (show 1 < u by linarith)
  have hLw := Real.log_pos (show 1 < w by linarith)
  have hLy := Real.log_pos (show 1 < y by linarith)
  have hLogTwo : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hLuTwo := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hu
  have hLwHalf : (1 / 2 : ℝ) < Real.log w := hLogTwo.trans_le (Real.log_le_log (by norm_num) hw)
  have hLn : Real.log w ≤ Real.log 2 + Real.log u := by
    have h := Real.log_le_log (by linarith : 0 < w) hw2u
    rwa [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : u ≠ 0)] at h
  have hLn2 : Real.log w ≤ 2 * Real.log u := by linarith
  have huLog : 1 / Real.log u ≤ 2 / Real.log w := by
    rw [div_le_div_iff₀ hLu hLw, one_mul]
    exact hLn2
  have hLL : Real.log (Real.log w) - Real.log (Real.log u) ≤ 1 / Real.log u := by
    have hLnOne : Real.log w ≤ Real.log u + 1 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    calc
      _ = Real.log (Real.log w / Real.log u) := (Real.log_div hLw.ne' hLu.ne').symm
      _ ≤ Real.log w / Real.log u - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hLw hLu)
      _ ≤ (Real.log u + 1) / Real.log u - 1 :=
        sub_le_sub_right (div_le_div_of_nonneg_right hLnOne hLu.le) 1
      _ = _ := by field_simp; ring
  have hSPrime {p : ℕ} (hp : p ∈ S) : p.Prime ∧ 3 ≤ p :=
    hP p (mem_filter.mp hp).1
  have hSSub : S ⊆ ((Ioc ⌊u⌋₊ ⌊y⌋₊).filter Nat.Prime) := by
    intro p hp
    obtain ⟨hPrime, h3⟩ := hSPrime hp
    obtain ⟨_, hpw, hpy⟩ := mem_filter.mp hp
    have hp3 : (2 : ℝ) < p := by exact_mod_cast (show 2 < p by omega)
    have hup : u < p := max_lt hp3 (by linarith)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt (by linarith : 0 ≤ u)).mpr hup, Nat.le_floor hpy.le⟩,
      hPrime⟩
  have hPrimes : (∑ p ∈ S, (1 : ℝ) / p) ≤
      (Real.log (Real.log y) - Real.log (Real.log w)) + 10 / Real.log w := by
    have hAll := (le_abs_self _).trans
      (LeanLab.AlmostPrimes.Decomp1528b.mertens2_block hu huy)
    have hAll' : (∑ p ∈ (Ioc ⌊u⌋₊ ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / p) ≤
        (Real.log (Real.log y) - Real.log (Real.log u)) + 4 / Real.log u := by
      linarith only [hAll]
    have hBounds := (sum_le_sum_of_subset_of_nonneg hSSub
      (f := fun p : ℕ => (1 : ℝ) / p)
      fun p _ _ => div_nonneg zero_le_one (Nat.cast_nonneg p)).trans hAll'
    have hcor := mul_le_mul_of_nonneg_left huLog (show 0 ≤ 1 by norm_num)
    have hcor2 := mul_le_mul_of_nonneg_left huLog (show 0 ≤ 1 + 4 by norm_num)
    simp only [div_eq_mul_inv] at hcor hcor2 hLL hBounds ⊢
    linarith only [hcor, hcor2, hLL, hBounds, hLu.le]
  have hCeils : ⌈w⌉₊ ≤ ⌈y⌉₊ := Nat.ceil_mono hwy
  have hSuffix : S ⊆ Ico ⌈w⌉₊ ⌈y⌉₊ := by
    intro p hp
    obtain ⟨_, hpw, hpy⟩ := mem_filter.mp hp
    exact mem_Ico.mpr ⟨Nat.ceil_le.mpr hpw, Nat.lt_ceil.mpr hpy⟩
  have hSumDiff : (∑ p ∈ S, ((1 : ℝ) / p - 1 / (p + 1))) ≤ 1 / w := by
    have hSum := sum_le_sum_of_subset_of_nonneg hSuffix
      (f := fun p : ℕ => (1 : ℝ) / p - 1 / (p + 1)) (fun p hp _ => by
        have hpw := (Nat.le_ceil w).trans
          (show (⌈w⌉₊ : ℝ) ≤ p by exact_mod_cast (mem_Ico.mp hp).1)
        have hp0 : (0 : ℝ) < p := by linarith
        exact sub_nonneg.mpr (one_div_le_one_div_of_le hp0 (by linarith)))
    have hTel := sum_Ico_sub (fun p : ℕ => -(1 : ℝ) / p) hCeils
    simp only [Nat.cast_add, Nat.cast_one, neg_div, neg_sub_neg] at hTel
    calc
      _ ≤ ∑ p ∈ Ico ⌈w⌉₊ ⌈y⌉₊, ((1 : ℝ) / p - 1 / (p + 1)) := hSum
      _ = 1 / (⌈w⌉₊ : ℝ) - 1 / (⌈y⌉₊ : ℝ) := hTel
      _ ≤ 1 / (⌈w⌉₊ : ℝ) := sub_le_self _ (by positivity)
      _ ≤ 1 / w := one_div_le_one_div_of_le (by linarith) (Nat.le_ceil w)
  let f (p : ℕ) := (1 - 1 / ((p : ℝ) - 1))⁻¹
  have hPos {p : ℕ} (hp : p ∈ S) : 0 < f p := by
    have hp3 : (3 : ℝ) ≤ p := by
      have := (hSPrime hp).2
      exact_mod_cast this
    unfold f
    rw [inv_pos, sub_pos, div_lt_one (by linarith)]
    linarith
  have hTerm {p : ℕ} (hp : p ∈ S) :
      Real.log (f p) ≤ (1 : ℝ) / p + 12 * (1 / p - 1 / (p + 1)) := by
    have hp3 : (3 : ℝ) ≤ p := by
      have := (hSPrime hp).2
      exact_mod_cast this
    have hp0 : (0 : ℝ) < p := by linarith
    have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    calc
      _ ≤ f p - 1 := Real.log_le_sub_one_of_pos (hPos hp)
      _ = 1 / ((p : ℝ) - 2) := by
        dsimp only [f]
        have hDen : 1 - 1 / ((p : ℝ) - 1) = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
          field_simp [hp1.ne']
          ring
        rw [hDen, inv_div]
        field_simp [hp2.ne']
        ring
      _ = 1 / (p : ℝ) + 2 / ((p : ℝ) * ((p : ℝ) - 2)) := by
        field_simp [hp0.ne', hp2.ne']
        ring
      _ ≤ 1 / (p : ℝ) + 12 / ((p : ℝ) * ((p : ℝ) + 1)) := by
        apply add_le_add_right
        rw [div_le_div_iff₀ (mul_pos hp0 hp2) (by positivity)]
        nlinarith [mul_nonneg hp0.le (show 0 ≤ 10 * (p : ℝ) - 26 by linarith)]
      _ = _ := by
        field_simp [hp0.ne']
        ring
  have hwlog : Real.log w ≤ w := (Real.log_le_sub_one_of_pos (by linarith : 0 < w)).trans (by linarith)
  have hCorr : 12 / w ≤ 12 / Real.log w := div_le_div_of_nonneg_left (by norm_num) hLw hwlog
  have hTotal : (∑ p ∈ S, Real.log (f p)) ≤
      (Real.log (Real.log y) - Real.log (Real.log w)) + C / Real.log w := by
    calc
      _ ≤ ∑ p ∈ S, ((1 : ℝ) / p + 12 * (1 / p - 1 / (p + 1))) :=
        sum_le_sum fun p hp => hTerm hp
      _ = (∑ p ∈ S, (1 : ℝ) / p) + 12 * ∑ p ∈ S, ((1 : ℝ) / p - 1 / (p + 1)) := by
        rw [sum_add_distrib, mul_sum]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hSumDiff (by norm_num : (0 : ℝ) ≤ 12)
        dsimp only [C]
        simp only [div_eq_mul_inv] at hPrimes hCorr h ⊢
        linarith only [hPrimes, hCorr, h]
  have hExpProd : (∏ p ∈ S, f p) = Real.exp (∑ p ∈ S, Real.log (f p)) := by
    rw [Real.exp_sum]
    exact prod_congr rfl fun p hp => (Real.exp_log (hPos hp)).symm
  have hRatio : Real.exp (Real.log (Real.log y) - Real.log (Real.log w)) =
      Real.log y / Real.log w := by
    rw [Real.exp_sub, Real.exp_log hLy, Real.exp_log hLw]
  have hExpCorr : Real.exp (C / Real.log w) ≤ 1 + B / Real.log w := by
    let t := 1 / (2 * Real.log w)
    have ht₀ : 0 ≤ t := by dsimp only [t]; positivity
    have ht₁ : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 * C))
      (sub_nonneg.mpr ht₁) ht₀ (show 1 - t + t = (1 : ℝ) by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
    have htC : t * (2 * C) = C / Real.log w := by dsimp only [t]; ring
    rw [htC] at h
    exact h.trans_eq (by dsimp only [t, B]; ring)
  calc
    (∏ p ∈ S, f p) = Real.exp (∑ p ∈ S, Real.log (f p)) := hExpProd
    _ ≤ Real.exp ((Real.log (Real.log y) - Real.log (Real.log w)) + C / Real.log w) :=
      Real.exp_le_exp.mpr hTotal
    _ = Real.log y / Real.log w * Real.exp (C / Real.log w) := by
      rw [Real.exp_add, hRatio]
    _ ≤ _ := mul_le_mul_of_nonneg_left hExpCorr (div_nonneg hLy.le hLw.le)

/-- LEAF: HARD. CONDITIONAL on the cited linear sieve.
Teräväinen, pages 25 to 27, displays 6.6 and 6.8.
John Friedlander and Henryk Iwaniec, Opera de cribro, AMS Colloquium Publications 57, 2010,
Theorems 11.12 and 11.13, pages 206 to 207. https://doi.org/10.1090/coll/057
Take dimension one and beta two. Sum the signed remainder with the common
linear weights before taking the absolute values over moduli. -/
theorem leaf_985_linear_sieve (ρ τ : ℝ) (hρlo : 1 / 3 < ρ) (hρhi : ρ < 1 / 2)
    (hτ : 0 < τ) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ K b : ℤ, Amenable K b → 0 ≤ b → b < K →
      ∀ L : Finset ℕ, L ⊆ linArcScales K b X 1 →
      ∀ ω : ℕ → ℝ, (∀ n, 0 ≤ ω n) →
      (∑ ℓ ∈ L, ∑ n ∈ switchingSifted985 K b X ℓ, ω n) ≤
        (2 * Real.exp Real.eulerMascheroniConstant / (5 * ρ) + τ) *
          switchingModel985 K b X L ω +
        switchingError985 K b X ρ (fun n => (ω n : ℂ)) (fun ℓ => if ℓ ∈ L then 1 else 0) := by
  classical
  obtain ⟨Bden, hBden, hDen⟩ := linear_density_primes_m3x9c
  obtain ⟨C, hC, hMainSum⟩ :=
    LeanLab.AlmostPrimeSums.Decomp1527b.jr_mainSum_upper Bden hBden
  have hρpos : 0 < ρ := by linarith
  have hLogTop : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨X1, hX1⟩ := eventually_atTop.mp
    (hLogTop.eventually (eventually_ge_atTop
      (max 1 (((C / τ) ^ (3 : ℕ)) / ρ))))
  refine ⟨max 32 X1, ?_⟩
  intro X hX K b hAmen hb0 hbK L hL ω hω
  have hX32 : 32 ≤ X := le_trans (le_max_left _ _) hX
  have hXbig : X1 ≤ X := le_trans (le_max_right _ _) hX
  have hX1lt : (1 : ℕ) < X := by omega
  have hXr1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast hX1lt
  have hXrpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hXr : (1 : ℝ) ≤ (X : ℝ) := hXr1.le
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos hXr1
  let z : ℝ := (X : ℝ) ^ ((1 : ℝ) / 5)
  let D : ℝ := (X : ℝ) ^ ρ
  have hz5eq : z ^ (5 : ℕ) = (X : ℝ) := by
    dsimp [z]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hXrpos.le]
    norm_num
  have hz2 : 2 ≤ z := by
    have hz0 : 0 ≤ z := Real.rpow_nonneg hXrpos.le _
    by_contra hlt
    have hzlt : z < 2 := lt_of_not_ge hlt
    have hpowlt : z ^ (5 : ℕ) < (2 : ℝ) ^ (5 : ℕ) :=
      pow_lt_pow_left₀ hzlt hz0 (by norm_num)
    have h32 : (32 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX32
    rw [hz5eq] at hpowlt
    norm_num at hpowlt
    linarith
  have hzD : z ≤ D := by
    dsimp [z, D]
    exact Real.rpow_le_rpow_of_exponent_le hXr (by linarith)
  have hDz5 : D ≤ z ^ (5 : ℕ) := by
    rw [hz5eq]
    dsimp [D]
    calc (X : ℝ) ^ ρ ≤ (X : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hXr (by linarith)
      _ = (X : ℝ) := Real.rpow_one _
  have hD1 : 1 < D := by
    dsimp [D]
    calc (1 : ℝ) = (1 : ℝ) ^ ρ := (Real.one_rpow ρ).symm
      _ < (X : ℝ) ^ ρ := Real.rpow_lt_rpow (by norm_num) hXr1 hρpos
  have hlogD : Real.log D = ρ * Real.log (X : ℝ) := by
    dsimp [D]
    rw [Real.log_rpow hXrpos]
  have hlogz : Real.log z = (1 / 5 : ℝ) * Real.log (X : ℝ) := by
    dsimp [z]
    rw [Real.log_rpow hXrpos]
  have hratio : Real.log D / Real.log z = 5 * ρ := by
    rw [hlogD, hlogz]
    field_simp [hlogX.ne']
  have hFs : LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve (Real.log D / Real.log z) =
      2 * Real.exp Real.eulerMascheroniConstant / (5 * ρ) := by
    rw [hratio, LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve,
      if_pos (by linarith : 5 * ρ ≤ 3)]
  have hlog_ge : ((C / τ) ^ (3 : ℕ)) / ρ ≤ Real.log (X : ℝ) := by
    have h := hX1 X hXbig
    exact le_trans (le_max_right _ _) h
  have hlogD_ge : (C / τ) ^ (3 : ℕ) ≤ Real.log D := by
    rw [hlogD]
    have h := mul_le_mul_of_nonneg_left hlog_ge hρpos.le
    have hl : ρ * ((C / τ) ^ (3 : ℕ) / ρ) = (C / τ) ^ (3 : ℕ) := by
      field_simp [hρpos.ne']
    rw [hl] at h
    exact h
  have hCτpos : 0 < C / τ := div_pos hC hτ
  have hbaseD : 0 < Real.log D := Real.log_pos hD1
  have hAbsorb : C * Real.log D ^ (-(1 / 3 : ℝ)) ≤ τ := by
    have hpow13 : C / τ ≤ (Real.log D) ^ ((1 : ℝ) / 3) := by
      calc C / τ = ((C / τ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_natCast (C / τ) 3, ← Real.rpow_mul hCτpos.le]
            norm_num
        _ ≤ (Real.log D) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow (pow_nonneg hCτpos.le 3) hlogD_ge (by norm_num)
    have hC_le : C ≤ τ * (Real.log D) ^ ((1 : ℝ) / 3) := by
      have h := (div_le_iff₀ hτ).mp hpow13
      linarith [mul_comm ((Real.log D) ^ ((1 : ℝ) / 3)) τ]
    have hpos13 : 0 < (Real.log D) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hbaseD _
    rw [Real.rpow_neg hbaseD.le]
    calc C * ((Real.log D) ^ ((1 : ℝ) / 3))⁻¹
        ≤ (τ * (Real.log D) ^ ((1 : ℝ) / 3)) * ((Real.log D) ^ ((1 : ℝ) / 3))⁻¹ :=
          mul_le_mul_of_nonneg_right hC_le (inv_nonneg.mpr hpos13.le)
      _ = τ := by field_simp [hpos13.ne']
  let Pprime : Finset ℕ := switchingPrimes985 K X 1
  let Pprod : ℕ := ∏ p ∈ Pprime, p
  have hPprime : ∀ p ∈ Pprime, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2.1
  have hPprime_ge3 : ∀ p ∈ Pprime, p.Prime ∧ 3 ≤ p := by
    intro p hp
    obtain ⟨_, hpp, h2, _⟩ := Finset.mem_filter.mp hp
    exact ⟨hpp, by omega⟩
  have hPprod_sq : Squarefree Pprod := by
    dsimp [Pprod]
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hPprime p hp) (hPprime q hq)).mpr hpq)
    · intro p hp
      exact (hPprime p hp).squarefree
  have hPprod_pf : Pprod.primeFactors = Pprime := by
    dsimp [Pprod]
    exact Nat.primeFactors_prod hPprime
  let μ : ℕ → ℝ := fun d => LeanLab.AlmostPrimeSums.Decomp1527b.rosserWeight D true d
  have hμ : ∀ n, (if n = 1 then (1 : ℝ) else 0) ≤ ∑ d ∈ n.divisors, μ d := by
    intro n
    exact LeanLab.AlmostPrimeSums.Decomp1527b.rosser_upper_isUpperMoebius D n
  let nu : ArithmeticFunction ℝ := ⟨fun d => 1 / (d.totient : ℝ), by simp⟩
  have hnu : ∀ d, nu d = 1 / (d.totient : ℝ) := fun d => rfl
  have hnu_mult : nu.IsMultiplicative := by
    refine ⟨by rw [hnu]; simp, fun {m n} hmn => ?_⟩
    rw [hnu, hnu, hnu, Nat.totient_mul hmn]
    push_cast
    rw [one_div_mul_one_div]
  let s : BoundingSieve := {
    support := ∅
    prodPrimes := Pprod
    prodPrimes_squarefree := hPprod_sq
    weights := fun _ => 0
    weights_nonneg := fun _ => le_rfl
    totalMass := 0
    nu := nu
    nu_mult := hnu_mult
    nu_pos_of_prime := by
      intro p hp hpd
      have hpmem : p ∈ Pprime := by
        rw [← hPprod_pf]
        exact Nat.mem_primeFactors.mpr ⟨hp, hpd, hPprod_sq.ne_zero⟩
      have hp3 := (hPprime_ge3 p hpmem).2
      rw [hnu, Nat.totient_prime hp]
      have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub hp.one_le]; simp
      rw [hcast]
      have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
      exact one_div_pos.mpr (by linarith)
    nu_lt_one_of_prime := by
      intro p hp hpd
      have hpmem : p ∈ Pprime := by
        rw [← hPprod_pf]
        exact Nat.mem_primeFactors.mpr ⟨hp, hpd, hPprod_sq.ne_zero⟩
      have hp3 := (hPprime_ge3 p hpmem).2
      rw [hnu, Nat.totient_prime hp]
      have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub hp.one_le]; simp
      have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
      rw [hcast, div_lt_one (by linarith)]
      linarith
  }
  have hnu_prime : ∀ p ∈ Pprime, s.nu p = 1 / ((p : ℝ) - 1) := by
    intro p hp
    dsimp [s]
    rw [hnu, Nat.totient_prime (hPprime p hp)]
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (hPprime p hp).one_le]; simp
    rw [hcast]
  have hLinDensity : LeanLab.AlmostPrimeSums.Decomp1527b.LinearDensity s Bden := by
    intro w w' hw hww'
    change (∏ p ∈ s.prodPrimes.primeFactors.filter
      (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < w'), (1 - s.nu p)⁻¹) ≤
      Real.log w' / Real.log w * (1 + Bden / Real.log w)
    have hpf : s.prodPrimes.primeFactors = Pprime := by dsimp [s]; exact hPprod_pf
    rw [hpf]
    have hprod : (∏ p ∈ Pprime.filter
        (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < w'), (1 - s.nu p)⁻¹)
        = ∏ p ∈ Pprime.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < w'),
            (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [hnu_prime p (Finset.mem_filter.mp hp).1]
    rw [hprod]
    exact hDen Pprime hPprime_ge3 w w' hw hww'.le
  have hPz : ∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z := by
    intro p hp
    have hpf : s.prodPrimes.primeFactors = Pprime := by dsimp [s]; exact hPprod_pf
    rw [hpf] at hp
    have hpRange : p < ⌈z⌉₊ := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    exact Nat.lt_ceil.mp hpRange
  let Vcommon : ℝ := ∏ p ∈ Pprime, (1 - 1 / ((p : ℝ) - 1))
  have hmain_expanded : (∑ d ∈ Pprod.divisors, μ d * (1 / (d.totient : ℝ))) ≤
      Vcommon * (2 * Real.exp Real.eulerMascheroniConstant / (5 * ρ) +
        C * Real.log D ^ (-(1 / 3 : ℝ))) := by
    have h := hMainSum s z D hz2 hzD hDz5 hPz hLinDensity
    have hsum : s.mainSum μ = ∑ d ∈ Pprod.divisors, μ d * (1 / (d.totient : ℝ)) := by
      dsimp [BoundingSieve.mainSum, s]
      apply Finset.sum_congr rfl
      intro d hd
      dsimp [nu]
    have hprod : (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) = Vcommon := by
      dsimp [Vcommon]
      have hpf : s.prodPrimes.primeFactors = Pprime := by dsimp [s]; exact hPprod_pf
      rw [hpf]
      apply Finset.prod_congr rfl
      intro p hp
      rw [hnu_prime p hp]
    rw [hsum, hprod, hFs] at h
    exact h
  let inner : ℕ → ℝ := fun ℓ => ∑ n ∈ win X,
    ω n / ((ℓ : ℝ) * Real.log ((K : ℝ) * n / ℓ))
  let Vratio : ℕ → ℝ := fun ℓ => ∏ p ∈ Pprime,
    if p ∣ ℓ then (1 - 1 / ((p : ℝ) - 1))⁻¹ else 1
  let T : ℝ := ∑ ℓ ∈ L, Vratio ℓ * inner ℓ
  have hlogpos_inner : ∀ ℓ ∈ L, ∀ n ∈ win X,
      0 < Real.log ((K : ℝ) * n / ℓ) := by
    intro ℓ hℓ n hn
    have hℓmem : ℓ ∈ linArcScales K b X 1 := hL hℓ
    unfold linArcScales at hℓmem
    obtain ⟨hIcc, _, _⟩ := Finset.mem_filter.mp hℓmem
    obtain ⟨hlen1, hlen2⟩ := Finset.mem_Icc.mp hIcc
    have hnIco := Finset.mem_Ico.mp hn
    have hnX : X ≤ n := hnIco.1
    have hℓpos : 0 < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
    have hK1 : (1 : ℤ) ≤ K := hAmen.1
    have hKr1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hℓlefloor : ℓ ≤ ⌊(X : ℝ) ^ ((9 : ℝ) / 10)⌋₊ := hlen2
    have hfloorle : (⌊(X : ℝ) ^ ((9 : ℝ) / 10)⌋₊ : ℝ) ≤
        (X : ℝ) ^ ((9 : ℝ) / 10) := Nat.floor_le (Real.rpow_nonneg hXrpos.le _)
    have hpowlt : (X : ℝ) ^ ((9 : ℝ) / 10) < (X : ℝ) := by
      calc (X : ℝ) ^ ((9 : ℝ) / 10) < (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt hXr1 (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _
    have hℓltX : (ℓ : ℝ) < (X : ℝ) := by
      have hle : (ℓ : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 10) :=
        le_trans (by exact_mod_cast hℓlefloor) hfloorle
      exact lt_of_le_of_lt hle hpowlt
    have hngeX : (X : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnX
    have hnum : (X : ℝ) ≤ (K : ℝ) * (n : ℝ) := by
      calc (X : ℝ) ≤ (n : ℝ) := hngeX
        _ = 1 * (n : ℝ) := (one_mul _).symm
        _ ≤ (K : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hKr1 (Nat.cast_nonneg n)
    have hgt1 : 1 < (K : ℝ) * (n : ℝ) / (ℓ : ℝ) := by
      rw [one_lt_div hℓpos]
      nlinarith [hnum, hℓltX]
    exact Real.log_pos hgt1
  have hinner_nonneg : ∀ ℓ ∈ L, 0 ≤ inner ℓ := by
    intro ℓ hℓ
    dsimp [inner]
    apply Finset.sum_nonneg
    intro n hn
    apply div_nonneg (hω n)
    apply mul_nonneg
    · exact Nat.cast_nonneg ℓ
    · exact (hlogpos_inner ℓ hℓ n hn).le
  have hVratio_nonneg : ∀ ℓ ∈ L, 0 ≤ Vratio ℓ := by
    intro ℓ hℓ
    dsimp [Vratio]
    apply Finset.prod_nonneg
    intro p hp
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (hPprime_ge3 p hp).2
    by_cases h : p ∣ ℓ
    · rw [if_pos h]
      apply inv_nonneg.mpr
      have hpm1 : 0 < (p : ℝ) - 1 := by linarith
      have hpos : 0 < 1 - 1 / ((p : ℝ) - 1) := by
        rw [sub_pos, div_lt_one hpm1]
        linarith
      exact hpos.le
    · rw [if_neg h]
      norm_num
  have hVcommon_nonneg : 0 ≤ Vcommon := by
    dsimp [Vcommon]
    apply Finset.prod_nonneg
    intro p hp
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (hPprime_ge3 p hp).2
    have hpm1 : 0 < (p : ℝ) - 1 := by linarith
    have hle : 1 / ((p : ℝ) - 1) ≤ 1 := (div_le_one hpm1).mpr (by linarith)
    linarith
  have hT_nonneg : 0 ≤ T := by
    dsimp [T]
    apply Finset.sum_nonneg
    intro ℓ hℓ
    exact mul_nonneg (hVratio_nonneg ℓ hℓ) (hinner_nonneg ℓ hℓ)
  have hc0_nonneg : 0 ≤ (K : ℝ) /
      (Nat.totient (K.natAbs / Int.gcd (b - 1) K) : ℝ) := by
    have hKpos : 0 < K := zero_lt_one.trans_le hAmen.1
    exact div_nonneg (by exact_mod_cast hKpos.le) (Nat.cast_nonneg _)
  let Sfun : ℕ → Finset ℕ := fun ℓ => linArcPrimeIndices K b X ℓ 1
  let M : ℕ → ℕ := fun n => (K * (n : ℤ) + b).toNat
  have hwin_posM : ∀ n ∈ win X, 0 < M n ∧ ((M n : ℕ) : ℤ) = K * (n : ℤ) + b := by
    intro n hn
    obtain ⟨hnx, _⟩ := Finset.mem_Ico.mp hn
    have hK1 : (1 : ℤ) ≤ K := hAmen.1
    have hnX : (X : ℤ) ≤ (n : ℤ) := by exact_mod_cast hnx
    have hnnonneg : (0 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.zero_le n
    have hnposZ : 0 < (n : ℤ) := lt_of_lt_of_le
      (by exact_mod_cast (show 0 < X by omega)) hnX
    have hKn : (n : ℤ) ≤ K * (n : ℤ) := le_mul_of_one_le_left hnnonneg hK1
    have hMposInt : 0 < K * (n : ℤ) + b := by linarith
    have hcast : ((M n : ℕ) : ℤ) = K * (n : ℤ) + b := Int.toNat_of_nonneg hMposInt.le
    have hMpos : 0 < M n := by
      rw [Nat.pos_iff_ne_zero]
      intro hz
      have h' := hcast
      rw [hz] at h'
      norm_num at h'
      linarith
    exact ⟨hMpos, hcast⟩
  have hdvd_iff_win : ∀ n ∈ win X, ∀ q : ℕ,
      q ∣ M n ↔ (q : ℤ) ∣ K * (n : ℤ) + b := by
    intro n hn q
    obtain ⟨_, hcast⟩ := hwin_posM n hn
    constructor
    · intro hq
      have hqZ : (q : ℤ) ∣ ((M n : ℕ) : ℤ) := by exact_mod_cast hq
      rwa [hcast] at hqZ
    · intro hqZ
      have hqZ' : (q : ℤ) ∣ ((M n : ℕ) : ℤ) := by rwa [hcast]
      exact Int.natCast_dvd_natCast.mp hqZ'
  have hLHS_eq : (∑ ℓ ∈ L, ∑ n ∈ switchingSifted985 K b X ℓ, ω n)
      = ∑ ℓ ∈ L, ∑ n ∈ Sfun ℓ,
          if (∀ p ∈ Pprime, ¬ p ∣ M n) then ω n else 0 := by
    apply Finset.sum_congr rfl
    intro ℓ hℓ
    have hfil : switchingSifted985 K b X ℓ =
        (Sfun ℓ).filter (fun n : ℕ => ∀ p ∈ Pprime, ¬ (p : ℤ) ∣ K * (n : ℤ) + b) := by
      ext n
      dsimp [Sfun, switchingSifted985]
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hn, hc⟩
        have h := (switchingSifted_iff_P1_m3x9c (K := K) (b := b) (X := X)
          (ℓ := ℓ) (n := n) hn).mp (Finset.mem_filter.mpr ⟨hn, hc⟩)
        exact ⟨hn, h.2⟩
      · rintro ⟨hn, hc⟩
        have h := (switchingSifted_iff_P1_m3x9c (K := K) (b := b) (X := X)
          (ℓ := ℓ) (n := n) hn).mpr ⟨hn, hc⟩
        exact ⟨hn, (Finset.mem_filter.mp h).2⟩
    rw [hfil, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    have hnwin : n ∈ win X := (Finset.mem_filter.mp hn).1
    by_cases hc : ∀ p ∈ Pprime, ¬ p ∣ M n
    · have hcInt : ∀ p ∈ Pprime, ¬ (p : ℤ) ∣ K * (n : ℤ) + b := by
        intro p hp hd
        exact hc p hp ((hdvd_iff_win n hnwin p).mpr hd)
      rw [if_pos hcInt, if_pos hc]
    · have hcInt : ¬ ∀ p ∈ Pprime, ¬ (p : ℤ) ∣ K * (n : ℤ) + b := by
        intro hI
        apply hc
        intro p hp
        exact fun hd => hI p hp ((hdvd_iff_win n hnwin p).mp hd)
      rw [if_neg hcInt, if_neg hc]
  have hRHS_rewrite : ∀ d ∈ Pprod.divisors,
      (∑ ℓ ∈ L, ∑ n ∈ Sfun ℓ, if d ∣ M n then ω n else 0)
        = ∑ ℓ ∈ L, ∑ n ∈ Sfun ℓ,
            if (d : ℤ) ∣ K * (n : ℤ) + b then ω n else 0 := by
    intro d hd
    apply Finset.sum_congr rfl
    intro ℓ hℓ
    apply Finset.sum_congr rfl
    intro n hn
    have hnwin : n ∈ win X := (Finset.mem_filter.mp hn).1
    have hdvd := hdvd_iff_win n hnwin d
    by_cases h : d ∣ M n
    · rw [if_pos h, if_pos (hdvd.mp h)]
    · rw [if_neg h, if_neg (fun hI => h (hdvd.mpr hI))]
  have hMposS : ∀ ℓ ∈ L, ∀ n ∈ Sfun ℓ, 0 < M n := by
    intro ℓ hℓ n hn
    exact (hwin_posM n (Finset.mem_filter.mp hn).1).1
  have hSieve := finite_sieve_sum_le_m3x9c hPprod_sq Pprime hPprod_pf hPprime
      μ hμ L Sfun M hMposS ω hω
  have hSieveW : (∑ ℓ ∈ L, ∑ n ∈ switchingSifted985 K b X ℓ, ω n)
      ≤ ∑ d ∈ Pprod.divisors, μ d *
          (∑ ℓ ∈ L, ∑ n ∈ Sfun ℓ,
            if (d : ℤ) ∣ K * (n : ℤ) + b then ω n else 0) := by
    rw [← hLHS_eq] at hSieve
    refine hSieve.trans (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro d hd
    rw [hRHS_rewrite d hd]
  let W : ℕ → ℝ := fun d => ∑ ℓ ∈ L, ∑ n ∈ Sfun ℓ,
      if (d : ℤ) ∣ K * (n : ℤ) + b then ω n else 0
  let Scop : ℕ → ℝ := fun d => ∑ ℓ ∈ L,
    if Nat.Coprime ℓ d then inner ℓ else 0
  have hW_disc : ∀ d ∈ Pprod.divisors, W d =
      (discLin K b X (fun n => (ω n : ℂ)) (fun ℓ => if ℓ ∈ L then (1 : ℂ) else 0) d).re
        + ((K : ℝ) / (Nat.totient (K.natAbs / Int.gcd (b - 1) K) : ℝ)) *
            (1 / (d.totient : ℝ)) * Scop d := by
    intro d hd
    have hrem := rem_eq_discLin_m3x9c (K := K) (b := b) (X := X) (L := L) hL d ω
    have hWcop : W d = ∑ ℓ ∈ L,
        if Nat.Coprime ℓ d then
          (∑ n ∈ Sfun ℓ, if (d : ℤ) ∣ K * (n : ℤ) + b then ω n else 0) else 0 := by
      dsimp [W]
      apply Finset.sum_congr rfl
      intro ℓ hℓ
      by_cases hcop : Nat.Coprime ℓ d
      · rw [if_pos hcop]
      · rw [if_neg hcop]
        apply Finset.sum_eq_zero
        intro n hn
        have hnot := not_dvd_of_not_coprime_m3x9c (K := K) (b := b) (X := X)
          (ℓ := ℓ) (d := d) (n := n) hn hcop
        rw [if_neg hnot]
    rw [hWcop]
    dsimp [Scop]
    rw [hrem]
    ring
  have hbd : ∀ d ∈ Pprod.divisors,
      (∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 1))) = 1 / (d.totient : ℝ) := by
    intro d hd
    have hdsq := Squarefree.squarefree_of_dvd (Nat.mem_divisors.mp hd).1 hPprod_sq
    exact (inv_totient_eq_prod_m3x9c hdsq).symm
  have hgd : ∀ (ℓ : ℕ) (d : ℕ), d ∈ Pprod.divisors →
      (∏ p ∈ d.primeFactors, (if p ∣ ℓ then (0 : ℝ) else 1 / ((p : ℝ) - 1)))
        = if Nat.Coprime ℓ d then 1 / (d.totient : ℝ) else 0 := by
    intro ℓ d hd
    have hdsq := Squarefree.squarefree_of_dvd (Nat.mem_divisors.mp hd).1 hPprod_sq
    exact prod_g_eq_m3x9c hdsq
  have hperℓ : ∀ ℓ ∈ L,
      0 ≤ ∑ d ∈ Pprod.divisors, μ d * (inner ℓ * (
        Vratio ℓ * (∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 1)))
          - ∏ p ∈ d.primeFactors,
              (if p ∣ ℓ then (0 : ℝ) else 1 / ((p : ℝ) - 1)) )) := by
    intro ℓ hℓ
    have hdum := dummy_weight_sum_nonneg_m3x9c μ hμ Pprime hPprime_ge3 ℓ (inner ℓ)
      (hinner_nonneg ℓ hℓ)
    simpa [Vratio] using hdum
  have hDnonneg :
      0 ≤ ∑ ℓ ∈ L, ∑ d ∈ Pprod.divisors, μ d * (inner ℓ * (
        Vratio ℓ * (∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 1)))
          - ∏ p ∈ d.primeFactors,
              (if p ∣ ℓ then (0 : ℝ) else 1 / ((p : ℝ) - 1)) )) :=
    Finset.sum_nonneg fun ℓ hℓ => hperℓ ℓ hℓ
  have hdummy_expand :
      (∑ ℓ ∈ L, ∑ d ∈ Pprod.divisors, μ d * (inner ℓ * (
        Vratio ℓ * (∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 1)))
          - ∏ p ∈ d.primeFactors,
              (if p ∣ ℓ then (0 : ℝ) else 1 / ((p : ℝ) - 1)) )))
      = T * (∑ d ∈ Pprod.divisors, μ d * (1 / (d.totient : ℝ))) -
        ∑ d ∈ Pprod.divisors, μ d * ((1 / (d.totient : ℝ)) * Scop d) := by
    have hterm : ∀ ℓ ∈ L, ∀ d ∈ Pprod.divisors,
        μ d * (inner ℓ * (Vratio ℓ * (∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 1)))
          - ∏ p ∈ d.primeFactors,
              (if p ∣ ℓ then (0 : ℝ) else 1 / ((p : ℝ) - 1))))
        = μ d * (inner ℓ * (Vratio ℓ * (1 / (d.totient : ℝ))))
          - μ d * (inner ℓ * (if Nat.Coprime ℓ d then (1 / (d.totient : ℝ)) else 0)) := by
      intro ℓ hℓ d hd
      rw [hbd d hd, hgd ℓ d hd]
      ring
    have hstep1 :
        (∑ ℓ ∈ L, ∑ d ∈ Pprod.divisors, μ d * (inner ℓ * (
          Vratio ℓ * (∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 1)))
            - ∏ p ∈ d.primeFactors,
                (if p ∣ ℓ then (0 : ℝ) else 1 / ((p : ℝ) - 1)) )))
        = ∑ ℓ ∈ L, ∑ d ∈ Pprod.divisors,
            (μ d * (inner ℓ * (Vratio ℓ * (1 / (d.totient : ℝ))))
              - μ d * (inner ℓ * (if Nat.Coprime ℓ d then (1 / (d.totient : ℝ)) else 0))) := by
      apply Finset.sum_congr rfl
      intro ℓ hℓ
      apply Finset.sum_congr rfl
      intro d hd
      exact hterm ℓ hℓ d hd
    have hsplit :
        (∑ ℓ ∈ L, ∑ d ∈ Pprod.divisors,
            (μ d * (inner ℓ * (Vratio ℓ * (1 / (d.totient : ℝ))))
              - μ d * (inner ℓ * (if Nat.Coprime ℓ d then (1 / (d.totient : ℝ)) else 0))))
        = (∑ ℓ ∈ L, ∑ d ∈ Pprod.divisors,
              μ d * (inner ℓ * (Vratio ℓ * (1 / (d.totient : ℝ)))))
          - ∑ ℓ ∈ L, ∑ d ∈ Pprod.divisors,
              μ d * (inner ℓ * (if Nat.Coprime ℓ d then (1 / (d.totient : ℝ)) else 0)) := by
      simp_rw [Finset.sum_sub_distrib]
    have hA :
        (∑ ℓ ∈ L, ∑ d ∈ Pprod.divisors,
            μ d * (inner ℓ * (Vratio ℓ * (1 / (d.totient : ℝ)))))
        = T * (∑ d ∈ Pprod.divisors, μ d * (1 / (d.totient : ℝ))) := by
      have hinner : ∀ ℓ ∈ L,
          (∑ d ∈ Pprod.divisors,
              μ d * (inner ℓ * (Vratio ℓ * (1 / (d.totient : ℝ)))))
          = (Vratio ℓ * inner ℓ) *
              (∑ d ∈ Pprod.divisors, μ d * (1 / (d.totient : ℝ))) := by
        intro ℓ hℓ
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d hd
        ring
      rw [Finset.sum_congr rfl hinner]
      dsimp [T]
      rw [Finset.sum_mul]
    have hB :
        (∑ ℓ ∈ L, ∑ d ∈ Pprod.divisors,
            μ d * (inner ℓ * (if Nat.Coprime ℓ d then (1 / (d.totient : ℝ)) else 0)))
        = ∑ d ∈ Pprod.divisors, μ d * ((1 / (d.totient : ℝ)) * Scop d) := by
      have hinner : ∀ ℓ ∈ L, ∀ d ∈ Pprod.divisors,
          μ d * (inner ℓ * (if Nat.Coprime ℓ d then (1 / (d.totient : ℝ)) else 0))
          = if Nat.Coprime ℓ d then
              μ d * inner ℓ * (1 / (d.totient : ℝ)) else 0 := by
        intro ℓ hℓ d hd
        by_cases h : Nat.Coprime ℓ d
        · rw [if_pos h, if_pos h]; ring
        · rw [if_neg h, if_neg h]; ring
      calc
        (∑ ℓ ∈ L, ∑ d ∈ Pprod.divisors,
            μ d * (inner ℓ * (if Nat.Coprime ℓ d then (1 / (d.totient : ℝ)) else 0)))
            = ∑ ℓ ∈ L, ∑ d ∈ Pprod.divisors,
                if Nat.Coprime ℓ d then
                  μ d * inner ℓ * (1 / (d.totient : ℝ)) else 0 := by
              apply Finset.sum_congr rfl
              intro ℓ hℓ
              apply Finset.sum_congr rfl
              intro d hd
              exact hinner ℓ hℓ d hd
        _ = ∑ d ∈ Pprod.divisors, ∑ ℓ ∈ L,
                if Nat.Coprime ℓ d then
                  μ d * inner ℓ * (1 / (d.totient : ℝ)) else 0 := Finset.sum_comm
        _ = ∑ d ∈ Pprod.divisors, μ d * ((1 / (d.totient : ℝ)) * Scop d) := by
              apply Finset.sum_congr rfl
              intro d hd
              have hfac :
                  (∑ ℓ ∈ L, if Nat.Coprime ℓ d then
                      μ d * inner ℓ * (1 / (d.totient : ℝ)) else 0)
                  = μ d * (1 / (d.totient : ℝ)) *
                      (∑ ℓ ∈ L, if Nat.Coprime ℓ d then inner ℓ else 0) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro ℓ hℓ
                by_cases h : Nat.Coprime ℓ d
                · rw [if_pos h, if_pos h]; ring
                · rw [if_neg h, if_neg h]; ring
              rw [hfac]
              dsimp [Scop]
              ring
    rw [hstep1, hsplit, hA, hB]
  have hdummy_le : (∑ d ∈ Pprod.divisors,
        μ d * ((1 / (d.totient : ℝ)) * Scop d))
      ≤ T * (∑ d ∈ Pprod.divisors, μ d * (1 / (d.totient : ℝ))) := by
    have h := hDnonneg
    rw [hdummy_expand] at h
    linarith
  have herror :
      (∑ d ∈ Pprod.divisors,
        μ d * (discLin K b X (fun n => (ω n : ℂ))
          (fun ℓ => if ℓ ∈ L then (1 : ℂ) else 0) d).re)
      ≤ switchingError985 K b X ρ (fun n => (ω n : ℂ))
          (fun ℓ => if ℓ ∈ L then (1 : ℂ) else 0) := by
    have hsubset : Pprod.divisors.filter (fun d => μ d ≠ 0) ⊆ linArcModuli K X ρ := by
      intro d hd
      obtain ⟨hddiv, hne⟩ := Finset.mem_filter.mp hd
      have hdvd : d ∣ Pprod := (Nat.mem_divisors.mp hddiv).1
      exact rosser_support_linArc_m3x9c (K := K) (b := b) hρlo hρhi hX32 hdvd (by simpa [μ] using hne)
    have hfilt : (∑ d ∈ Pprod.divisors,
          μ d * (discLin K b X (fun n => (ω n : ℂ))
            (fun ℓ => if ℓ ∈ L then (1 : ℂ) else 0) d).re)
        = ∑ d ∈ Pprod.divisors.filter (fun d => μ d ≠ 0),
            μ d * (discLin K b X (fun n => (ω n : ℂ))
              (fun ℓ => if ℓ ∈ L then (1 : ℂ) else 0) d).re := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d hd
      by_cases h : μ d = 0 <;> simp [h]
    rw [hfilt]
    calc (∑ d ∈ Pprod.divisors.filter (fun d => μ d ≠ 0),
          μ d * (discLin K b X (fun n => (ω n : ℂ))
            (fun ℓ => if ℓ ∈ L then (1 : ℂ) else 0) d).re)
        ≤ ∑ d ∈ Pprod.divisors.filter (fun d => μ d ≠ 0),
            ‖discLin K b X (fun n => (ω n : ℂ))
              (fun ℓ => if ℓ ∈ L then (1 : ℂ) else 0) d‖ := by
          apply Finset.sum_le_sum
          intro d hd
          calc μ d * (discLin K b X (fun n => (ω n : ℂ))
                (fun ℓ => if ℓ ∈ L then (1 : ℂ) else 0) d).re
              ≤ |μ d * (discLin K b X (fun n => (ω n : ℂ))
                (fun ℓ => if ℓ ∈ L then (1 : ℂ) else 0) d).re| := le_abs_self _
            _ = |μ d| * |(discLin K b X (fun n => (ω n : ℂ))
                (fun ℓ => if ℓ ∈ L then (1 : ℂ) else 0) d).re| := abs_mul _ _
            _ ≤ 1 * ‖discLin K b X (fun n => (ω n : ℂ))
                (fun ℓ => if ℓ ∈ L then (1 : ℂ) else 0) d‖ := by
                apply mul_le_mul
                · exact LeanLab.AlmostPrimeSums.Decomp1527b.abs_rosserWeight_le_one D true d
                · exact Complex.abs_re_le_norm _
                · exact abs_nonneg _
                · norm_num
            _ = ‖discLin K b X (fun n => (ω n : ℂ))
                (fun ℓ => if ℓ ∈ L then (1 : ℂ) else 0) d‖ := one_mul _
      _ ≤ ∑ d ∈ linArcModuli K X ρ,
            ‖discLin K b X (fun n => (ω n : ℂ))
              (fun ℓ => if ℓ ∈ L then (1 : ℂ) else 0) d‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun d _ _ => norm_nonneg _)
      _ = switchingError985 K b X ρ (fun n => (ω n : ℂ))
          (fun ℓ => if ℓ ∈ L then (1 : ℂ) else 0) := rfl
  have hV_ell : ∀ ℓ ∈ L,
      (∏ p ∈ switchingPrimes985 K X ℓ, (1 - 1 / ((p : ℝ) - 1)))
        = Vcommon * Vratio ℓ := by
    intro ℓ hℓ
    dsimp [Vcommon, Vratio]
    have hfilter : switchingPrimes985 K X ℓ = Pprime.filter (fun p => ¬ p ∣ ℓ) := by
      ext p
      rw [switchingPrimes_ell_iff_m3x9c K X ℓ p]
      dsimp [Pprime]
      simp
    rw [hfilter, Finset.prod_filter, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (hPprime_ge3 p hp).2
    have hpm1 : 0 < (p : ℝ) - 1 := by linarith
    have hpos : 0 < 1 - 1 / ((p : ℝ) - 1) := by
      rw [sub_pos, div_lt_one hpm1]
      linarith
    have hfne : (1 - 1 / ((p : ℝ) - 1)) ≠ 0 := hpos.ne'
    by_cases h : p ∣ ℓ
    · simp only [h, if_true, not_true_eq_false, if_false]
      exact (mul_inv_cancel₀ hfne).symm
    · simp only [h, if_false, not_false_eq_true, if_true]
      ring
  have hswitchModel_eq : switchingModel985 K b X L ω =
      ((K : ℝ) / (Nat.totient (K.natAbs / Int.gcd (b - 1) K) : ℝ)) *
        Vcommon * T := by
    calc switchingModel985 K b X L ω
        = ∑ ℓ ∈ L, (Vcommon * Vratio ℓ) *
            ((K : ℝ) / (Nat.totient (K.natAbs / Int.gcd (b - 1) K) : ℝ)) *
            inner ℓ := by
          dsimp [switchingModel985, inner]
          apply Finset.sum_congr rfl
          intro ℓ hℓ
          rw [hV_ell ℓ hℓ]
      _ = ((K : ℝ) / (Nat.totient (K.natAbs / Int.gcd (b - 1) K) : ℝ)) *
            Vcommon * ∑ ℓ ∈ L, Vratio ℓ * inner ℓ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro ℓ hℓ
          ring
      _ = ((K : ℝ) / (Nat.totient (K.natAbs / Int.gcd (b - 1) K) : ℝ)) *
            Vcommon * T := rfl
  have hMainTerm :
      ((K : ℝ) / (Nat.totient (K.natAbs / Int.gcd (b - 1) K) : ℝ)) *
        (T * (∑ d ∈ Pprod.divisors, μ d * (1 / (d.totient : ℝ))))
      ≤ (2 * Real.exp Real.eulerMascheroniConstant / (5 * ρ) + τ) *
          switchingModel985 K b X L ω := by
    have hmul := mul_le_mul_of_nonneg_left hmain_expanded
      (mul_nonneg hc0_nonneg hT_nonneg)
    have hle_s : 2 * Real.exp Real.eulerMascheroniConstant / (5 * ρ) +
          C * Real.log D ^ (-(1 / 3 : ℝ)) ≤
        2 * Real.exp Real.eulerMascheroniConstant / (5 * ρ) + τ := by
      linarith
    have hfin := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hle_s hVcommon_nonneg)
      (mul_nonneg hc0_nonneg hT_nonneg)
    calc ((K : ℝ) / (Nat.totient (K.natAbs / Int.gcd (b - 1) K) : ℝ)) *
          (T * (∑ d ∈ Pprod.divisors, μ d * (1 / (d.totient : ℝ))))
        = ((K : ℝ) / (Nat.totient (K.natAbs / Int.gcd (b - 1) K) : ℝ)) * T *
            (∑ d ∈ Pprod.divisors, μ d * (1 / (d.totient : ℝ))) := by ring
      _ ≤ ((K : ℝ) / (Nat.totient (K.natAbs / Int.gcd (b - 1) K) : ℝ)) * T *
            (Vcommon * (2 * Real.exp Real.eulerMascheroniConstant / (5 * ρ) +
              C * Real.log D ^ (-(1 / 3 : ℝ)))) := by
          simpa [mul_assoc] using hmul
      _ ≤ ((K : ℝ) / (Nat.totient (K.natAbs / Int.gcd (b - 1) K) : ℝ)) * T *
            (Vcommon * (2 * Real.exp Real.eulerMascheroniConstant / (5 * ρ) + τ)) := by
          simpa [mul_assoc] using hfin
      _ = (2 * Real.exp Real.eulerMascheroniConstant / (5 * ρ) + τ) *
            switchingModel985 K b X L ω := by
          rw [hswitchModel_eq]
          ring
  have hStep1 : (∑ ℓ ∈ L, ∑ n ∈ switchingSifted985 K b X ℓ, ω n)
      ≤ (∑ d ∈ Pprod.divisors,
          μ d * (discLin K b X (fun n => (ω n : ℂ))
            (fun ℓ => if ℓ ∈ L then (1 : ℂ) else 0) d).re)
        + ((K : ℝ) / (Nat.totient (K.natAbs / Int.gcd (b - 1) K) : ℝ)) *
          (∑ d ∈ Pprod.divisors,
            μ d * ((1 / (d.totient : ℝ)) * Scop d)) := by
    calc (∑ ℓ ∈ L, ∑ n ∈ switchingSifted985 K b X ℓ, ω n)
        ≤ ∑ d ∈ Pprod.divisors, μ d * W d := hSieveW
      _ = ∑ d ∈ Pprod.divisors,
            μ d * ((discLin K b X (fun n => (ω n : ℂ))
              (fun ℓ => if ℓ ∈ L then (1 : ℂ) else 0) d).re
              + ((K : ℝ) / (Nat.totient (K.natAbs / Int.gcd (b - 1) K) : ℝ)) *
                (1 / (d.totient : ℝ)) * Scop d) := by
          apply Finset.sum_congr rfl
          intro d hd
          rw [hW_disc d hd]
      _ = (∑ d ∈ Pprod.divisors,
            μ d * (discLin K b X (fun n => (ω n : ℂ))
              (fun ℓ => if ℓ ∈ L then (1 : ℂ) else 0) d).re)
          + ((K : ℝ) / (Nat.totient (K.natAbs / Int.gcd (b - 1) K) : ℝ)) *
            (∑ d ∈ Pprod.divisors,
              μ d * ((1 / (d.totient : ℝ)) * Scop d)) := by
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d hd
          ring
  have hdummy_c0 :
      ((K : ℝ) / (Nat.totient (K.natAbs / Int.gcd (b - 1) K) : ℝ)) *
        (∑ d ∈ Pprod.divisors, μ d * ((1 / (d.totient : ℝ)) * Scop d))
      ≤ ((K : ℝ) / (Nat.totient (K.natAbs / Int.gcd (b - 1) K) : ℝ)) *
        (T * (∑ d ∈ Pprod.divisors, μ d * (1 / (d.totient : ℝ)))) :=
    mul_le_mul_of_nonneg_left hdummy_le hc0_nonneg
  calc (∑ ℓ ∈ L, ∑ n ∈ switchingSifted985 K b X ℓ, ω n)
      ≤ (∑ d ∈ Pprod.divisors,
          μ d * (discLin K b X (fun n => (ω n : ℂ))
            (fun ℓ => if ℓ ∈ L then (1 : ℂ) else 0) d).re)
        + ((K : ℝ) / (Nat.totient (K.natAbs / Int.gcd (b - 1) K) : ℝ)) *
          (∑ d ∈ Pprod.divisors,
            μ d * ((1 / (d.totient : ℝ)) * Scop d)) := hStep1
    _ ≤ switchingError985 K b X ρ (fun n => (ω n : ℂ))
            (fun ℓ => if ℓ ∈ L then (1 : ℂ) else 0)
        + ((K : ℝ) / (Nat.totient (K.natAbs / Int.gcd (b - 1) K) : ℝ)) *
          (T * (∑ d ∈ Pprod.divisors, μ d * (1 / (d.totient : ℝ)))) :=
      add_le_add herror hdummy_c0
    _ ≤ switchingError985 K b X ρ (fun n => (ω n : ℂ))
            (fun ℓ => if ℓ ∈ L then (1 : ℂ) else 0)
        + (2 * Real.exp Real.eulerMascheroniConstant / (5 * ρ) + τ) *
          switchingModel985 K b X L ω := by
          linarith only [hMainTerm]
    _ = (2 * Real.exp Real.eulerMascheroniConstant / (5 * ρ) + τ) *
          switchingModel985 K b X L ω +
        switchingError985 K b X ρ (fun n => (ω n : ℂ))
          (fun ℓ => if ℓ ∈ L then (1 : ℂ) else 0) := by ring



private lemma amenable_delta_two_le_m3x9c {K b : ℤ} (hAmen : Amenable K b)
    (hb0 : 0 ≤ b) (hbK : b < K) : 2 ≤ Int.gcd (b - 1) K := by
  obtain ⟨hK, hb1, j, t, K0, U, hK0pos, hUpos, hU4, hU2, hU3, hKnatEq, hBnatEq⟩ :=
    amenable_nat_data_m3x9c hAmen hb0 hbK
  have hKcastZ : (K.natAbs : ℤ) = K := Int.natAbs_of_nonneg hK.le
  have hKnatpos : 0 < K.natAbs := by omega
  have h2Knat : 2 ∣ K.natAbs := by
    rw [hKnatEq]
    have hp : 2 ∣ 2 ^ (j + 2) := by
      have h := Nat.pow_dvd_pow 2 (show 1 ≤ j + 2 by omega)
      simpa using h
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp (3 ^ (2 * t + 1))) K0
  have h2Kint : (2 : ℤ) ∣ K := by
    rw [← hKcastZ]
    exact_mod_cast h2Knat
  have hb_not_even : ¬ Even b := by
    intro heven
    have h2b : (2 : ℤ) ∣ b := heven.two_dvd
    have h2bnat : 2 ∣ b.natAbs := by
      have hcast : ((b.natAbs : ℕ) : ℤ) = b := Int.natAbs_of_nonneg hb0
      have h2bZ : ((2 : ℕ) : ℤ) ∣ ((b.natAbs : ℕ) : ℤ) := by
        rw [hcast]
        exact h2b
      exact Int.natCast_dvd_natCast.mp h2bZ
    have h2g : 2 ∣ Int.gcd b K := by
      rw [Int.gcd_def]
      exact Nat.dvd_gcd h2bnat h2Knat
    have hg : Int.gcd b K = 1 := Int.isCoprime_iff_gcd_eq_one.mp hAmen.2.2.1
    rw [hg] at h2g
    omega
  have hb_odd : Odd b := (Int.even_or_odd b).resolve_left hb_not_even
  obtain ⟨c, hc⟩ := hb_odd
  have hb1nonneg : 0 ≤ b - 1 := by omega
  have h2b1 : (2 : ℤ) ∣ b - 1 := ⟨c, by omega⟩
  have h2Bnat : 2 ∣ (b - 1).toNat := by
    have hcast : (((b - 1).toNat : ℕ) : ℤ) = b - 1 := Int.toNat_of_nonneg hb1nonneg
    have h2b1Z : ((2 : ℕ) : ℤ) ∣ (((b - 1).toNat : ℕ) : ℤ) := by
      rw [hcast]
      exact h2b1
    exact Int.natCast_dvd_natCast.mp h2b1Z
  have hnatAbsEq : (b - 1).natAbs = (b - 1).toNat := by
    apply Nat.cast_injective (R := ℤ)
    rw [Int.natAbs_of_nonneg hb1nonneg, Int.toNat_of_nonneg hb1nonneg]
  have hδdef : Int.gcd (b - 1) K = Nat.gcd (b - 1).toNat K.natAbs := by
    rw [Int.gcd_def, hnatAbsEq]
  have h2g : 2 ∣ Int.gcd (b - 1) K := by
    rw [hδdef]
    exact Nat.dvd_gcd h2Bnat h2Knat
  have hpos : 0 < Int.gcd (b - 1) K := by
    rw [hδdef]
    exact Nat.gcd_pos_of_pos_right _ hKnatpos
  obtain ⟨m, hm⟩ := h2g
  omega

private lemma sum_cexp_orth_m3x9c (Q : ℕ) (hQ : 0 < Q) (d : ℤ) :
    (∑ t ∈ Finset.range Q,
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (d : ℂ) / (Q : ℂ)))
      = if (Q : ℤ) ∣ d then (Q : ℂ) else 0 := by
  have hQc : (Q : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hQ)
  let z : ℂ := 2 * Real.pi * Complex.I * (d : ℂ) / (Q : ℂ)
  let ω : ℂ := Complex.exp z
  have hterm : ∀ t : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (d : ℂ) / (Q : ℂ)) = ω ^ t := by
    intro t
    have harg : 2 * Real.pi * Complex.I * (t : ℂ) * (d : ℂ) / (Q : ℂ) = (t : ℂ) * z := by
      dsimp [z]
      ring
    rw [harg]
    exact Complex.exp_nat_mul z t
  have hωQ : ω ^ Q = 1 := by
    have h1 : ω ^ Q = Complex.exp ((Q : ℂ) * z) := (Complex.exp_nat_mul z Q).symm
    rw [h1]
    have hQz : (Q : ℂ) * z = (d : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp [z]
      field_simp [hQc]
    rw [hQz]
    exact Complex.exp_int_mul_two_pi_mul_I d
  have hω_iff : ω = 1 ↔ (Q : ℤ) ∣ d := by
    constructor
    · intro hω
      have hexp : Complex.exp z = 1 := hω
      rw [Complex.exp_eq_one_iff] at hexp
      obtain ⟨n, hn⟩ := hexp
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Complex.I_ne_zero, Real.pi_ne_zero]
      have hcancel : (2 * Real.pi * Complex.I : ℂ) * ((d : ℂ) / (Q : ℂ)) =
          (2 * Real.pi * Complex.I : ℂ) * (n : ℂ) := by
        calc (2 * Real.pi * Complex.I) * ((d : ℂ) / (Q : ℂ))
            = z := by dsimp [z]; field_simp [hQc]
          _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
          _ = (2 * Real.pi * Complex.I) * (n : ℂ) := by ring
      have hdn : (d : ℂ) / (Q : ℂ) = (n : ℂ) := mul_left_cancel₀ hpi hcancel
      have hdC : (d : ℂ) = (n : ℂ) * (Q : ℂ) := by
        rw [div_eq_iff hQc] at hdn
        exact hdn
      have hdZ : d = n * (Q : ℤ) := by
        apply Int.cast_injective (α := ℂ)
        push_cast
        exact hdC
      exact ⟨n, by rw [hdZ]; ring⟩
    · rintro ⟨k, hk⟩
      dsimp [ω]
      have hz : z = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp [z]
        rw [hk]
        push_cast
        field_simp [hQc]
      rw [hz]
      exact Complex.exp_int_mul_two_pi_mul_I k
  rw [Finset.sum_congr rfl (fun t ht => hterm t)]
  by_cases hd : (Q : ℤ) ∣ d
  · rw [if_pos hd]
    have hω1 : ω = 1 := hω_iff.mpr hd
    simp [hω1]
  · rw [if_neg hd]
    have hωne : ω ≠ 1 := fun h => hd (hω_iff.mp h)
    rw [geom_sum_eq hωne Q, hωQ]
    simp


private lemma div_pow_mul_add_m3x9c {i s a b : ℕ} (hsi : s ≤ i) :
    (a * 2 ^ i + b) / 2 ^ s = a * 2 ^ (i - s) + b / 2 ^ s := by
  have hpow : 2 ^ i = 2 ^ s * 2 ^ (i - s) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow]
  rw [show a * (2 ^ s * 2 ^ (i - s)) + b = 2 ^ s * (a * 2 ^ (i - s)) + b by ring]
  exact Nat.mul_add_div (Nat.two_pow_pos s) (a * 2 ^ (i - s)) b

private lemma int_dvd_sub_eq_of_bounds_m3x9c {Q A B : ℕ} (hQ : 0 < Q)
    (hA : A < Q) (hB : B < Q)
    (h : (Q : ℤ) ∣ (A : ℤ) - (B : ℤ)) : A = B := by
  rcases le_total B A with hBA | hAB
  · have hsub : ((A - B : ℕ) : ℤ) = (A : ℤ) - (B : ℤ) := by
      rw [Nat.cast_sub hBA]
    have hdvd : (Q : ℤ) ∣ ((A - B : ℕ) : ℤ) := by rwa [hsub]
    have hdvdNat : Q ∣ A - B := by
      rw [← Int.natCast_dvd_natCast]
      exact hdvd
    have hlt : A - B < Q := by omega
    have hzero : A - B = 0 := Nat.eq_zero_of_dvd_of_lt hdvdNat hlt
    omega
  · have hsub : ((B - A : ℕ) : ℤ) = (B : ℤ) - (A : ℤ) := by
      rw [Nat.cast_sub hAB]
    have hneg : (Q : ℤ) ∣ ((B - A : ℕ) : ℤ) := by
      have : (A : ℤ) - (B : ℤ) = -(((B - A : ℕ) : ℤ)) := by
        rw [hsub]; ring
      rw [this] at h
      exact dvd_neg.mp h
    have hdvdNat : Q ∣ B - A := by
      rw [← Int.natCast_dvd_natCast]
      exact hneg
    have hlt : B - A < Q := by omega
    have hzero : B - A = 0 := Nat.eq_zero_of_dvd_of_lt hdvdNat hlt
    omega

private lemma binary_indicator_sums_m3x9c :
    ∀ (L a b : ℕ), a < 2 ^ L → b < 2 ^ L →
    (∑ s ∈ Finset.range L,
       if (a / 2 ^ s) % 2 = 0 ∧ (b / 2 ^ s) % 2 = 1 ∧
          a / 2 ^ (s + 1) = b / 2 ^ (s + 1) then (1 : ℂ) else 0) +
      (if a = b then 1 else 0) = if a ≤ b then 1 else 0 := by
  intro L
  induction L with
  | zero =>
      intro a b ha hb
      have ha0 : a = 0 := by simp at ha; omega
      have hb0 : b = 0 := by simp at hb; omega
      subst ha0; subst hb0; simp
  | succ L ih =>
      intro a b ha hb
      have h2L : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
      have haH : a < 2 * 2 ^ L := by rwa [← h2L]
      have hbH : b < 2 * 2 ^ L := by rwa [← h2L]
      let ah := a / 2 ^ L
      let al := a % 2 ^ L
      let bh := b / 2 ^ L
      let bl := b % 2 ^ L
      have hHpos : 0 < 2 ^ L := Nat.two_pow_pos L
      have hal : a = ah * 2 ^ L + al := by
        have h := Nat.div_add_mod a (2 ^ L)
        dsimp [ah, al]
        rw [Nat.mul_comm] at h
        exact h.symm
      have hbl : b = bh * 2 ^ L + bl := by
        have h := Nat.div_add_mod b (2 ^ L)
        dsimp [bh, bl]
        rw [Nat.mul_comm] at h
        exact h.symm
      have hal_lt : al < 2 ^ L := Nat.mod_lt _ hHpos
      have hbl_lt : bl < 2 ^ L := Nat.mod_lt _ hHpos
      have hah_lt : ah < 2 := by
        dsimp [ah]
        rw [Nat.div_lt_iff_lt_mul hHpos]
        exact haH
      have hbh_lt : bh < 2 := by
        dsimp [bh]
        rw [Nat.div_lt_iff_lt_mul hHpos]
        exact hbH
      have hah_mod : ah % 2 = ah := Nat.mod_eq_of_lt hah_lt
      have hbh_mod : bh % 2 = bh := Nat.mod_eq_of_lt hbh_lt
      rw [Finset.sum_range_succ]
      have htop : (if (a / 2 ^ L) % 2 = 0 ∧ (b / 2 ^ L) % 2 = 1 ∧
            a / 2 ^ (L + 1) = b / 2 ^ (L + 1) then (1 : ℂ) else 0)
          = if ah = 0 ∧ bh = 1 then (1 : ℂ) else 0 := by
        have h1 : a / 2 ^ L = ah := rfl
        have h2 : b / 2 ^ L = bh := rfl
        have h3 : a / 2 ^ (L + 1) = 0 := Nat.div_eq_of_lt ha
        have h4 : b / 2 ^ (L + 1) = 0 := Nat.div_eq_of_lt hb
        rw [h1, h2, h3, h4, hah_mod, hbh_mod]
        simp
      have hceil_lt : ∀ s < L, al / 2 ^ (s + 1) < 2 ^ (L - (s + 1)) := by
        intro s hs
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
        have hp : 2 ^ (L - (s + 1)) * 2 ^ (s + 1) = 2 ^ L := by
          rw [← pow_add]
          congr 1
          omega
        rwa [hp]
      have hceil_lt_bl : ∀ s < L, bl / 2 ^ (s + 1) < 2 ^ (L - (s + 1)) := by
        intro s hs
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
        have hp : 2 ^ (L - (s + 1)) * 2 ^ (s + 1) = 2 ^ L := by
          rw [← pow_add]
          congr 1
          omega
        rwa [hp]
      by_cases hcase : ah = bh
      · have htot : (if ah = 0 ∧ bh = 1 then (1 : ℂ) else 0) = 0 := by
          rw [if_neg]
          intro h
          omega
        rw [htop, htot, add_zero]
        have hlow : ∀ s ∈ Finset.range L,
            (if (a / 2 ^ s) % 2 = 0 ∧ (b / 2 ^ s) % 2 = 1 ∧
                a / 2 ^ (s + 1) = b / 2 ^ (s + 1) then (1 : ℂ) else 0)
            = (if (al / 2 ^ s) % 2 = 0 ∧ (bl / 2 ^ s) % 2 = 1 ∧
                al / 2 ^ (s + 1) = bl / 2 ^ (s + 1) then (1 : ℂ) else 0) := by
          intro s hs
          have hsL : s < L := Finset.mem_range.mp hs
          have hbita : (a / 2 ^ s) % 2 = (al / 2 ^ s) % 2 := by
            have h1 : a / 2 ^ s = ah * 2 ^ (L - s) + al / 2 ^ s := by
              rw [hal]
              exact div_pow_mul_add_m3x9c (by omega)
            rw [h1]
            have heven : 2 ^ (L - s) = 2 * 2 ^ (L - s - 1) := by
              have hd : L - s - 1 + 1 = L - s := by omega
              calc 2 ^ (L - s) = 2 ^ (L - s - 1 + 1) := by rw [hd]
                _ = 2 ^ (L - s - 1) * 2 := by rw [pow_succ]
                _ = 2 * 2 ^ (L - s - 1) := by ring
            rw [heven]
            rw [show ah * (2 * 2 ^ (L - s - 1)) + al / 2 ^ s =
                al / 2 ^ s + (ah * 2 ^ (L - s - 1)) * 2 by ring]
            exact Nat.add_mul_mod_self_right _ _ _
          have hbitb : (b / 2 ^ s) % 2 = (bl / 2 ^ s) % 2 := by
            have h1 : b / 2 ^ s = bh * 2 ^ (L - s) + bl / 2 ^ s := by
              rw [hbl]
              exact div_pow_mul_add_m3x9c (by omega)
            rw [h1]
            have heven : 2 ^ (L - s) = 2 * 2 ^ (L - s - 1) := by
              have hd : L - s - 1 + 1 = L - s := by omega
              calc 2 ^ (L - s) = 2 ^ (L - s - 1 + 1) := by rw [hd]
                _ = 2 ^ (L - s - 1) * 2 := by rw [pow_succ]
                _ = 2 * 2 ^ (L - s - 1) := by ring
            rw [heven]
            rw [show bh * (2 * 2 ^ (L - s - 1)) + bl / 2 ^ s =
                bl / 2 ^ s + (bh * 2 ^ (L - s - 1)) * 2 by ring]
            exact Nat.add_mul_mod_self_right _ _ _
          have hfloor : (a / 2 ^ (s + 1) = b / 2 ^ (s + 1)) ↔
              (al / 2 ^ (s + 1) = bl / 2 ^ (s + 1)) := by
            have h1 : a / 2 ^ (s + 1) = ah * 2 ^ (L - (s + 1)) + al / 2 ^ (s + 1) := by
              rw [hal]
              exact div_pow_mul_add_m3x9c (by omega)
            have h2 : b / 2 ^ (s + 1) = bh * 2 ^ (L - (s + 1)) + bl / 2 ^ (s + 1) := by
              rw [hbl]
              exact div_pow_mul_add_m3x9c (by omega)
            rw [h1, h2, ← hcase]
            constructor
            · intro h
              exact Nat.add_left_cancel h
            · intro h
              rw [h]
          rw [hbita, hbitb]
          have hiff : ((al / 2 ^ s) % 2 = 0 ∧ (bl / 2 ^ s) % 2 = 1 ∧
                a / 2 ^ (s + 1) = b / 2 ^ (s + 1))
              ↔ ((al / 2 ^ s) % 2 = 0 ∧ (bl / 2 ^ s) % 2 = 1 ∧
                al / 2 ^ (s + 1) = bl / 2 ^ (s + 1)) := by
            constructor
            · rintro ⟨h0, h1, hf⟩
              exact ⟨h0, h1, hfloor.mp hf⟩
            · rintro ⟨h0, h1, hf⟩
              exact ⟨h0, h1, hfloor.mpr hf⟩
          rw [if_congr hiff rfl rfl]
        rw [Finset.sum_congr rfl hlow]
        have heqiff : (a = b) ↔ (al = bl) := by
          constructor
          · intro h
            have := congrArg (fun x => x % 2 ^ L) h
            simpa [al, bl] using this
          · intro h
            rw [hal, hbl, h, hcase]
        have hleiff : (a ≤ b) ↔ (al ≤ bl) := by
          constructor
          · intro h
            by_contra hnot
            have hlt : bl < al := by omega
            have hba : b < a := by
              rw [hbl, hal, hcase]
              exact Nat.add_lt_add_left hlt _
            omega
          · intro h
            rw [hal, hbl, hcase]
            exact Nat.add_le_add_left h (bh * 2 ^ L)
        have hih := ih al bl hal_lt hbl_lt
        rw [if_congr heqiff rfl rfl, if_congr hleiff rfl rfl]
        exact hih
      · have hfloor_ne : ∀ s < L, a / 2 ^ (s + 1) ≠ b / 2 ^ (s + 1) := by
          intro s hs
          have h1 : a / 2 ^ (s + 1) = ah * 2 ^ (L - (s + 1)) + al / 2 ^ (s + 1) := by
            rw [hal]
            exact div_pow_mul_add_m3x9c (by omega)
          have h2 : b / 2 ^ (s + 1) = bh * 2 ^ (L - (s + 1)) + bl / 2 ^ (s + 1) := by
            rw [hbl]
            exact div_pow_mul_add_m3x9c (by omega)
          have halt := hceil_lt s hs
          have hbllt := hceil_lt_bl s hs
          have hKpos : 0 < 2 ^ (L - (s + 1)) := by positivity
          rw [h1, h2]
          intro heq
          have hah0or1 : ah = 0 ∨ ah = 1 := by omega
          have hbh0or1 : bh = 0 ∨ bh = 1 := by omega
          rcases hah0or1 with hah0 | hah1 <;> rcases hbh0or1 with hbh0 | hbh1
          · exact hcase (hah0.trans hbh0.symm)
          · rw [hah0, hbh1] at heq
            simp at heq
            have hle : 2 ^ (L - (s + 1)) ≤
                2 ^ (L - (s + 1)) + bl / 2 ^ (s + 1) := Nat.le_add_right _ _
            omega
          · rw [hah1, hbh0] at heq
            simp at heq
            have hle : 2 ^ (L - (s + 1)) ≤
                2 ^ (L - (s + 1)) + al / 2 ^ (s + 1) := Nat.le_add_right _ _
            omega
          · exact hcase (hah1.trans hbh1.symm)
        have hlowzero : ∀ s ∈ Finset.range L,
            (if (a / 2 ^ s) % 2 = 0 ∧ (b / 2 ^ s) % 2 = 1 ∧
                a / 2 ^ (s + 1) = b / 2 ^ (s + 1) then (1 : ℂ) else 0) = 0 := by
          intro s hs
          rw [if_neg]
          intro h
          exact hfloor_ne s (Finset.mem_range.mp hs) h.2.2
        rw [Finset.sum_congr rfl hlowzero]
        simp only [Finset.sum_const_zero, zero_add]
        have hah0or1 : ah = 0 ∨ ah = 1 := by omega
        have hbh0or1 : bh = 0 ∨ bh = 1 := by omega
        rcases hah0or1 with hah0 | hah1 <;> rcases hbh0or1 with hbh0 | hbh1
        · omega
        · have hltop : (if ah = 0 ∧ bh = 1 then (1 : ℂ) else 0) = 1 := by
            rw [if_pos ⟨hah0, hbh1⟩]
          have hlt : a ≤ b := by
            rw [hal, hbl, hah0, hbh1]; omega
          have hne : ¬ a = b := by
            rw [hal, hbl, hah0, hbh1]; omega
          rw [htop, hltop, if_pos hlt, if_neg hne]
          simp
        · have hltop : (if ah = 0 ∧ bh = 1 then (1 : ℂ) else 0) = 0 := by
            rw [if_neg]; omega
          have hgt : ¬ a ≤ b := by
            rw [hal, hbl, hah1, hbh0]; omega
          have hne : ¬ a = b := by
            rw [hal, hbl, hah1, hbh0]; omega
          rw [htop, hltop, if_neg hgt, if_neg hne]
          simp
        · omega


private lemma sum_range_blocks_m3x9c (M Q : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ Finset.range (M * Q), f n)
      = ∑ s ∈ Finset.range M, ∑ t ∈ Finset.range Q, f (s * Q + t) := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private lemma indicator_expansion_m3x9c (Q L : ℕ) (hQ : Q = 2 ^ L) (hQpos : 0 < Q)
    (a b : ℕ) (ha : a < Q) (hb : b < Q) :
    ((1 : ℂ) / (Q : ℂ)) *
      ((∑ s ∈ Finset.range L, ∑ t ∈ Finset.range Q,
          (if (a / 2 ^ s) % 2 = 0 then
            Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) *
              (((a / 2 ^ (s + 1) : ℕ)) : ℂ) / (Q : ℂ)) else 0) *
          (if (b / 2 ^ s) % 2 = 1 then
            Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ) *
              (((b / 2 ^ (s + 1) : ℕ)) : ℂ) / (Q : ℂ))) else 0))
        + ∑ t ∈ Finset.range Q,
          Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (a : ℂ) / (Q : ℂ)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ) * (b : ℂ) / (Q : ℂ))))
      = if a ≤ b then (1 : ℂ) else 0 := by
  have hQc : (Q : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hQpos)
  have hinner : ∀ s : ℕ,
      (∑ t ∈ Finset.range Q,
        (if (a / 2 ^ s) % 2 = 0 then
          Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) *
            (((a / 2 ^ (s + 1) : ℕ)) : ℂ) / (Q : ℂ)) else 0) *
        (if (b / 2 ^ s) % 2 = 1 then
          Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ) *
            (((b / 2 ^ (s + 1) : ℕ)) : ℂ) / (Q : ℂ))) else 0))
      = if (a / 2 ^ s) % 2 = 0 ∧ (b / 2 ^ s) % 2 = 1 ∧
          a / 2 ^ (s + 1) = b / 2 ^ (s + 1) then (Q : ℂ) else 0 := by
    intro s
    by_cases h0 : (a / 2 ^ s) % 2 = 0
    · by_cases h1 : (b / 2 ^ s) % 2 = 1
      · simp_rw [if_pos h0, if_pos h1]
        let A := a / 2 ^ (s + 1)
        let B := b / 2 ^ (s + 1)
        have hA : A < Q := lt_of_le_of_lt (Nat.div_le_self _ _) ha
        have hB : B < Q := lt_of_le_of_lt (Nat.div_le_self _ _) hb
        let d : ℤ := (A : ℤ) - (B : ℤ)
        have hprod : ∀ t : ℕ,
            Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (A : ℂ) / (Q : ℂ)) *
              Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ) * (B : ℂ) / (Q : ℂ)))
            = Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (d : ℂ) / (Q : ℂ)) := by
          intro t
          rw [← Complex.exp_add]
          congr 1
          dsimp [d]
          push_cast
          ring
        have hsum_eq : (∑ t ∈ Finset.range Q,
            Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (A : ℂ) / (Q : ℂ)) *
              Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ) * (B : ℂ) / (Q : ℂ))))
            = ∑ t ∈ Finset.range Q,
              Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (d : ℂ) / (Q : ℂ)) :=
          Finset.sum_congr rfl (fun t ht => hprod t)
        rw [hsum_eq, sum_cexp_orth_m3x9c Q hQpos d]
        by_cases hAB : A = B
        · have hdvd : (Q : ℤ) ∣ d := ⟨0, by dsimp [d]; rw [hAB]; ring⟩
          rw [if_pos hdvd]
          have hcond : (a / 2 ^ s) % 2 = 0 ∧ (b / 2 ^ s) % 2 = 1 ∧
              a / 2 ^ (s + 1) = b / 2 ^ (s + 1) := ⟨h0, h1, hAB⟩
          rw [if_pos hcond]
        · have hdvd : ¬ (Q : ℤ) ∣ d := by
            intro hd
            exact hAB (int_dvd_sub_eq_of_bounds_m3x9c hQpos hA hB hd)
          rw [if_neg hdvd]
          have hcond : ¬ ((a / 2 ^ s) % 2 = 0 ∧ (b / 2 ^ s) % 2 = 1 ∧
              a / 2 ^ (s + 1) = b / 2 ^ (s + 1)) := by
            intro hc; exact hAB hc.2.2
          rw [if_neg hcond]
      · have hzero : ∀ t : ℕ,
            (if (a / 2 ^ s) % 2 = 0 then
              Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) *
                (((a / 2 ^ (s + 1) : ℕ)) : ℂ) / (Q : ℂ)) else 0) *
              (if (b / 2 ^ s) % 2 = 1 then
                Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ) *
                  (((b / 2 ^ (s + 1) : ℕ)) : ℂ) / (Q : ℂ))) else 0) = 0 := by
          intro t
          rw [if_neg h1]
          simp
        rw [Finset.sum_congr rfl (fun t ht => hzero t)]
        simp only [Finset.sum_const_zero]
        rw [if_neg]
        intro hc; exact h1 hc.2.1
    · have hzero : ∀ t : ℕ,
          (if (a / 2 ^ s) % 2 = 0 then
            Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) *
              (((a / 2 ^ (s + 1) : ℕ)) : ℂ) / (Q : ℂ)) else 0) *
            (if (b / 2 ^ s) % 2 = 1 then
              Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ) *
                (((b / 2 ^ (s + 1) : ℕ)) : ℂ) / (Q : ℂ))) else 0) = 0 := by
        intro t
        rw [if_neg h0]
        simp
      rw [Finset.sum_congr rfl (fun t ht => hzero t)]
      simp only [Finset.sum_const_zero]
      rw [if_neg]
      intro hc; exact h0 hc.1
  let de : ℤ := (a : ℤ) - (b : ℤ)
  have heq_prod : ∀ t : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (a : ℂ) / (Q : ℂ)) *
        Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ) * (b : ℂ) / (Q : ℂ)))
      = Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (de : ℂ) / (Q : ℂ)) := by
    intro t
    rw [← Complex.exp_add]
    congr 1
    dsimp [de]
    push_cast
    ring
  have hEqsum : (∑ t ∈ Finset.range Q,
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (a : ℂ) / (Q : ℂ)) *
        Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ) * (b : ℂ) / (Q : ℂ))))
      = if a = b then (Q : ℂ) else 0 := by
    rw [Finset.sum_congr rfl (fun t ht => heq_prod t)]
    rw [sum_cexp_orth_m3x9c Q hQpos de]
    by_cases hab : a = b
    · have hdvd : (Q : ℤ) ∣ de := ⟨0, by dsimp [de]; rw [hab]; ring⟩
      rw [if_pos hdvd, if_pos hab]
    · have hdvd : ¬ (Q : ℤ) ∣ de := by
        intro hd
        exact hab (int_dvd_sub_eq_of_bounds_m3x9c hQpos ha hb hd)
      rw [if_neg hdvd, if_neg hab]
  have hsm : (∑ s ∈ Finset.range L, ∑ t ∈ Finset.range Q,
      (if (a / 2 ^ s) % 2 = 0 then
        Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) *
          (((a / 2 ^ (s + 1) : ℕ)) : ℂ) / (Q : ℂ)) else 0) *
      (if (b / 2 ^ s) % 2 = 1 then
        Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ) *
          (((b / 2 ^ (s + 1) : ℕ)) : ℂ) / (Q : ℂ))) else 0))
      = ∑ s ∈ Finset.range L,
        if (a / 2 ^ s) % 2 = 0 ∧ (b / 2 ^ s) % 2 = 1 ∧
          a / 2 ^ (s + 1) = b / 2 ^ (s + 1) then (Q : ℂ) else 0 :=
    Finset.sum_congr rfl (fun s hs => hinner s)
  have hsumQ : (∑ s ∈ Finset.range L,
        if (a / 2 ^ s) % 2 = 0 ∧ (b / 2 ^ s) % 2 = 1 ∧
          a / 2 ^ (s + 1) = b / 2 ^ (s + 1) then (Q : ℂ) else 0)
      = (Q : ℂ) * (∑ s ∈ Finset.range L,
        if (a / 2 ^ s) % 2 = 0 ∧ (b / 2 ^ s) % 2 = 1 ∧
          a / 2 ^ (s + 1) = b / 2 ^ (s + 1) then (1 : ℂ) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    split_ifs <;> simp
  have hEqQ : (if a = b then (Q : ℂ) else 0) =
      (Q : ℂ) * (if a = b then (1 : ℂ) else 0) := by split_ifs <;> simp
  rw [hsm, hsumQ, hEqsum, hEqQ, ← mul_add]
  have hQfactor : ((1 : ℂ) / (Q : ℂ)) *
      ((Q : ℂ) * ((∑ s ∈ Finset.range L,
        if (a / 2 ^ s) % 2 = 0 ∧ (b / 2 ^ s) % 2 = 1 ∧
          a / 2 ^ (s + 1) = b / 2 ^ (s + 1) then (1 : ℂ) else 0) +
        (if a = b then (1 : ℂ) else 0))) =
      (∑ s ∈ Finset.range L,
        if (a / 2 ^ s) % 2 = 0 ∧ (b / 2 ^ s) % 2 = 1 ∧
          a / 2 ^ (s + 1) = b / 2 ^ (s + 1) then (1 : ℂ) else 0) +
        (if a = b then (1 : ℂ) else 0) := by
    field_simp [hQc]
  rw [hQfactor]
  have ha2 : a < 2 ^ L := by rwa [hQ] at ha
  have hb2 : b < 2 ^ L := by rwa [hQ] at hb
  exact binary_indicator_sums_m3x9c L a b ha2 hb2


private lemma nat_divisors_bound_card_m3x9c {m : ℕ} (hm : 2 ≤ m) :
    (1 : ℝ) ≤ ((Nat.divisors m).card : ℝ) ^ 2 * Real.log m := by
  have hm0 : m ≠ 0 := by omega
  have h1 : 1 ∈ Nat.divisors m := by
    rw [Nat.mem_divisors]
    exact ⟨one_dvd m, hm0⟩
  have hmem : m ∈ Nat.divisors m := by
    rw [Nat.mem_divisors]
    exact ⟨dvd_rfl, hm0⟩
  have hne : (1 : ℕ) ≠ m := by omega
  have hcard2 : 2 ≤ (Nat.divisors m).card := by
    have hsub : ({1, m} : Finset ℕ) ⊆ Nat.divisors m := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h1
      · exact hmem
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hcard
    exact hcard
  have hcardR : (2 : ℝ) ≤ ((Nat.divisors m).card : ℝ) := by exact_mod_cast hcard2
  have hlog2m : Real.log 2 ≤ Real.log m :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hm)
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogmpos : 0 < Real.log m := lt_of_lt_of_le hlog2pos hlog2m
  have hsq : (4 : ℝ) ≤ ((Nat.divisors m).card : ℝ) ^ 2 := by nlinarith
  have h4log : (4 : ℝ) * Real.log m ≤ ((Nat.divisors m).card : ℝ)^2 * Real.log m :=
    mul_le_mul_of_nonneg_right hsq hlogmpos.le
  have hlog2gt : (1 / 4 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith

private lemma norm_cexp_two_pi_I_mul_m3x9c (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (2 * Real.pi * Complex.I * (x : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre, Real.exp_zero]


private lemma coprime_quot_gcd_m3x9c {ℓ K δ : ℕ} (hKpos : 0 < K) (hδpos : 0 < δ)
    (hgcd : Nat.gcd ℓ K = δ) : Nat.Coprime (ℓ / δ) (K / δ) := by
  let d := Nat.gcd (ℓ / δ) (K / δ)
  have hdℓ : d ∣ ℓ / δ := Nat.gcd_dvd_left _ _
  have hdK : d ∣ K / δ := Nat.gcd_dvd_right _ _
  have hδℓ : δ ∣ ℓ := by
    rw [← hgcd]
    exact Nat.gcd_dvd_left _ _
  have hδK : δ ∣ K := by
    rw [← hgcd]
    exact Nat.gcd_dvd_right _ _
  have hdℓ' : d * δ ∣ ℓ := by
    obtain ⟨c, hc⟩ := hdℓ
    refine ⟨c, ?_⟩
    have hℓeq : ℓ = δ * (ℓ / δ) := (Nat.mul_div_cancel' hδℓ).symm
    rw [hℓeq, hc]
    ring
  have hdK' : d * δ ∣ K := by
    obtain ⟨c, hc⟩ := hdK
    refine ⟨c, ?_⟩
    have hKeq : K = δ * (K / δ) := (Nat.mul_div_cancel' hδK).symm
    rw [hKeq, hc]
    ring
  have hdg : d * δ ∣ Nat.gcd ℓ K := Nat.dvd_gcd hdℓ' hdK'
  rw [hgcd] at hdg
  have hle : d * δ ≤ δ := Nat.le_of_dvd hδpos hdg
  have hdle : d ≤ 1 := by
    have hle' : d * δ ≤ 1 * δ := by simpa using hle
    exact Nat.le_of_mul_le_mul_right hle' hδpos
  have hKδpos : 0 < K / δ := Nat.div_pos (Nat.le_of_dvd hKpos hδK) hδpos
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_right _ hKδpos
  have hd1 : d = 1 := by omega
  exact hd1

private lemma structural_pair_unique_m3x9c {ℓ δ k1 m1 k2 m2 : ℕ}
    (hδpos : 0 < δ) (hδdvdℓ : δ ∣ ℓ)
    (hk1 : Nat.Prime k1) (hk1mod : k1 % 4 = 3) (hk1gt : 3 < k1)
    (hδm1 : δ ∣ m1) (hm1pos : 0 < m1 / δ)
    (hm1pf : ∀ p ∈ (m1 / δ).primeFactors, p % 4 = 1)
    (hkm1 : k1 * m1 = ℓ)
    (hk2 : Nat.Prime k2) (hk2mod : k2 % 4 = 3) (hk2gt : 3 < k2)
    (hδm2 : δ ∣ m2) (hm2pos : 0 < m2 / δ)
    (hm2pf : ∀ p ∈ (m2 / δ).primeFactors, p % 4 = 1)
    (hkm2 : k2 * m2 = ℓ) :
    k1 = k2 ∧ m1 = m2 := by
  let m01 := m1 / δ
  let m02 := m2 / δ
  have hm1_eq : m1 = δ * m01 := (Nat.mul_div_cancel' hδm1).symm
  have hm2_eq : m2 = δ * m02 := (Nat.mul_div_cancel' hδm2).symm
  have hℓ_eq : ℓ = δ * (ℓ / δ) := (Nat.mul_div_cancel' hδdvdℓ).symm
  have hprod1 : δ * (k1 * m01) = ℓ := by
    rw [← hkm1, hm1_eq]; ring
  have hprod2 : δ * (k2 * m02) = ℓ := by
    rw [← hkm2, hm2_eq]; ring
  have hprod_eq : k1 * m01 = k2 * m02 := by
    have h1 : δ * (k1 * m01) = δ * (k2 * m02) := by rw [hprod1, hprod2]
    exact Nat.eq_of_mul_eq_mul_left hδpos h1
  have hdvd : k1 ∣ k2 * m02 := by
    rw [← hprod_eq]
    exact dvd_mul_right k1 m01
  have hk_eq : k1 = k2 := by
    rcases hk1.dvd_mul.mp hdvd with h12 | hm
    · exact (Nat.prime_dvd_prime_iff_eq hk1 hk2).mp h12
    · exfalso
      have hm02ne : m02 ≠ 0 := by omega
      have hmem : k1 ∈ m02.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hk1, hm, hm02ne⟩
      have hpf := hm2pf k1 hmem
      omega
  have hm01_eq : m01 = m02 := by
    have h1 : k1 * m01 = k1 * m02 := by rw [hprod_eq, hk_eq]
    exact Nat.eq_of_mul_eq_mul_left hk1.pos h1
  refine ⟨hk_eq, ?_⟩
  rw [hm1_eq, hm2_eq, hm01_eq]

set_option maxHeartbeats 1000000 in
/-- LEAF: MEDIUM. Teräväinen, page 26, the separation following display 6.8.
Separate the integer comparison between the square of the prime and the
floor of three times the modulus times the scale divided by the cofactor.
At each bit, average characters over the equal higher digits, and include
the equality case. This gives an exact expansion with logarithmic total
coefficient mass. Put delta into the second variable, including when the
cofactor is one. -/
theorem leaf_985_convolution_cut (σ : ℝ) (hσlo : 3 < σ) (hσhi : σ < 4) (A : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ K b : ℤ,
      Amenable K b → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ A →
      ∃ (J : Finset ℕ) (c : ℕ → ℂ) (g : ℕ → ℕ → ℂ),
        (∀ j ∈ J, ConvType X σ (g j)) ∧
        (∑ j ∈ J, ‖c j‖) ≤ B * Real.log X ∧
        ∀ ℓ ∈ linArcScales K b X 1,
          (if ℓ ∈ switchingScales985 K b X σ then (1 : ℂ) else 0) =
            ∑ j ∈ J, c j * g j ℓ := by
  refine ⟨10, by norm_num, ?_⟩
  have hσpos : 0 < σ := by linarith
  have h20pos : (0 : ℝ) < 1 / 20 := by norm_num
  have hlogA20 : ∀ᶠ X : ℕ in atTop, Real.log (X : ℝ) ^ A ≤ (X : ℝ) ^ (1 / 20 : ℝ) :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop).eventually
      (eventually_log_pow_le_rpow A h20pos)
  have hlog1top : ∀ᶠ X : ℕ in atTop, (1 : ℝ) ≤ Real.log (X : ℝ) :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop).eventually
      (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)))
  have h17pos : (0 : ℝ) < 17 / 120 := by norm_num
  have hpowtop : ∀ᶠ X : ℕ in atTop, (2 : ℝ) ≤ (X : ℝ) ^ (17 / 120 : ℝ) :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop).eventually
      ((tendsto_rpow_atTop h17pos).eventually (eventually_ge_atTop (2 : ℝ)))
  obtain ⟨X20, hX20⟩ := eventually_atTop.mp hlogA20
  obtain ⟨Xlog, hXlog⟩ := eventually_atTop.mp hlog1top
  obtain ⟨Xpow, hXpow⟩ := eventually_atTop.mp hpowtop
  refine ⟨max 4 (max X20 (max Xlog Xpow)), ?_⟩
  intro X hX K b hAmen hb0 hbK hKcap
  have hX4 : 4 ≤ X := (le_max_left _ _).trans hX
  have hXM : max X20 (max Xlog Xpow) ≤ X := (le_max_right _ _).trans hX
  have hX20' : X20 ≤ X := (le_max_left _ _).trans hXM
  have hXlog' : Xlog ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hXM
  have hXpow' : Xpow ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hXM
  have hX1 : 1 ≤ X := by omega
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hlogXge1 : 1 ≤ Real.log (X : ℝ) := hXlog X hXlog'
  have hlogXpos : 0 < Real.log (X : ℝ) := by linarith
  have hK : 0 < K := zero_lt_one.trans_le hAmen.1
  have hKnatpos : 0 < K.natAbs := by omega
  have hKcastZ : (K.natAbs : ℤ) = K := Int.natAbs_of_nonneg hK.le
  have hKcastR : (K.natAbs : ℝ) = (K : ℝ) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) hKcastZ
    simpa using h
  have hKle20 : (K.natAbs : ℝ) ≤ (X : ℝ) ^ (1 / 20 : ℝ) :=
    hKcastR.trans_le (hKcap.trans (hX20 X hX20'))
  have hKleX : (K.natAbs : ℝ) ≤ (X : ℝ) := by
    calc (K.natAbs : ℝ) ≤ (X : ℝ) ^ (1 / 20 : ℝ) := hKle20
      _ ≤ (X : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hXr (by norm_num)
      _ = (X : ℝ) := Real.rpow_one _
  let bd : ℝ := 3 * (X : ℝ) ^ 2 + 1
  let L : ℕ := Nat.ceil (Real.log bd / Real.log 2)
  let Q : ℕ := 2 ^ L
  have hbdpos : 0 < bd := by dsimp [bd]; positivity
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hceil_le : Real.log bd / Real.log 2 ≤ (L : ℝ) := Nat.le_ceil _
  have hlogbd_le : Real.log bd ≤ (L : ℝ) * Real.log 2 := by
    have h := mul_le_mul_of_nonneg_right hceil_le hlog2pos.le
    rwa [div_mul_cancel₀ _ hlog2pos.ne'] at h
  have hbd_le_Q : bd ≤ (Q : ℝ) := by
    have h1 := (Real.log_le_iff_le_exp hbdpos).mp hlogbd_le
    have h2 : Real.exp ((L : ℝ) * Real.log 2) = (Q : ℝ) := by
      have h := Real.exp_nat_mul (Real.log 2) L
      rw [h, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      dsimp [Q]
      norm_cast
    rwa [h2] at h1
  have h3X2_lt_Q : 3 * (X : ℝ) ^ 2 < (Q : ℝ) := by
    dsimp [bd] at hbd_le_Q
    linarith
  have hQpos : 0 < Q := by dsimp [Q]; positivity
  have hQeq : Q = 2 ^ L := rfl
  have hQgt1 : (1 : ℝ) ≤ (Q : ℝ) := by
    have hQnat : 1 ≤ Q := by omega
    exact_mod_cast hQnat
  have hX3bound : bd ≤ (X : ℝ) ^ (3 : ℕ) := by
    have hX4r : (4 : ℝ) ≤ X := by exact_mod_cast hX4
    dsimp [bd]
    nlinarith [hX4r, sq_nonneg ((X : ℝ) - 4)]
  have hlogbd_le3 : Real.log bd ≤ 3 * Real.log (X : ℝ) := by
    have h := Real.log_le_log hbdpos hX3bound
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have hL_le : (L : ℝ) ≤ 3 * Real.log (X : ℝ) / Real.log 2 + 1 := by
    have hnonneg : 0 ≤ Real.log bd / Real.log 2 := by
      apply div_nonneg
      · apply Real.log_nonneg
        dsimp [bd]
        have hX4r : (4 : ℝ) ≤ X := by exact_mod_cast hX4
        nlinarith
      · exact hlog2pos.le
    have hlt : (L : ℝ) < Real.log bd / Real.log 2 + 1 := Nat.ceil_lt_add_one hnonneg
    have hdiv : Real.log bd / Real.log 2 ≤ 3 * Real.log (X : ℝ) / Real.log 2 :=
      div_le_div_of_nonneg_right hlogbd_le3 hlog2pos.le
    linarith
  have h3div : (3 : ℝ) / Real.log 2 ≤ 6 := by
    rw [div_le_iff₀ hlog2pos]
    nlinarith [Real.log_two_gt_d9]
  have hLplus : ((L + 1 : ℕ) : ℝ) ≤ 10 * Real.log (X : ℝ) := by
    have hdiv_eq : 3 * Real.log (X : ℝ) / Real.log 2 =
        (3 / Real.log 2) * Real.log (X : ℝ) := by ring
    have hloglen : 0 ≤ Real.log (X : ℝ) := by linarith
    have hcoef : (3 / Real.log 2) * Real.log (X : ℝ) ≤ 6 * Real.log (X : ℝ) :=
      mul_le_mul_of_nonneg_right h3div hloglen
    rw [hdiv_eq] at hL_le
    push_cast
    linarith
  let δn : ℕ := Int.gcd (b - 1) K
  let Nval : ℕ := 3 * K.natAbs * X
  let J : Finset ℕ := Finset.range ((L + 1) * Q)
  let c : ℕ → ℂ := fun _ => ((Q : ℂ))⁻¹
  let alpha : ℕ → ℕ → ℂ := fun n k =>
    let s := n / Q
    let t := n % Q
    if k.Prime ∧ k % 4 = 3 ∧ 3 < k then
      if s < L then
        if (k ^ 2 / 2 ^ s) % 2 = 0 then
          Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) *
            (((k ^ 2 / 2 ^ (s + 1) : ℕ)) : ℂ) / (Q : ℂ))
        else 0
      else
        Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ((k ^ 2 : ℕ) : ℂ) / (Q : ℂ))
    else 0
  let beta : ℕ → ℕ → ℂ := fun n m =>
    let s := n / Q
    let t := n % Q
    if δn ∣ m then
      if 0 < m / δn ∧ (∀ p ∈ (m / δn).primeFactors, p % 4 = 1) then
        let bv := Nval / (m / δn)
        if s < L then
          if (bv / 2 ^ s) % 2 = 1 then
            Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ) *
              (((bv / 2 ^ (s + 1) : ℕ)) : ℂ) / (Q : ℂ)))
          else 0
        else
          Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ) * ((bv : ℕ) : ℂ) / (Q : ℂ)))
      else 0
    else 0
  let g : ℕ → ℕ → ℂ := fun n ℓ =>
    ∑ km ∈ (Nat.divisorsAntidiagonal ℓ).filter
      (fun km : ℕ × ℕ => (X : ℝ) ^ (1 / σ) ≤ (km.1 : ℝ) ∧
        (km.1 : ℝ) ≤ (X : ℝ) ^ (1 - 1 / σ)),
      alpha n km.1 * beta n km.2
  refine ⟨J, c, g, ?_, ?_, ?_⟩
  · -- ConvType
    intro n hn
    have halpha_bound : ∀ k : ℕ,
        ‖alpha n k‖ ≤ ((Nat.divisors k).card : ℝ) ^ 2 * Real.log k := by
      intro k
      dsimp [alpha]
      by_cases hk : k.Prime ∧ k % 4 = 3 ∧ 3 < k
      · rw [if_pos hk]
        have hk2 : 2 ≤ k := by have := hk.1.two_le; omega
        have hrhs := nat_divisors_bound_card_m3x9c hk2
        have hnorm : ‖(if (n / Q) < L then
              (if (k ^ 2 / 2 ^ (n / Q)) % 2 = 0 then
                Complex.exp (2 * Real.pi * Complex.I * (((n % Q : ℕ)) : ℂ) *
                  (((k ^ 2 / 2 ^ (n / Q + 1) : ℕ)) : ℂ) / (Q : ℂ)) else 0)
            else
              Complex.exp (2 * Real.pi * Complex.I * (((n % Q : ℕ)) : ℂ) *
                ((k ^ 2 : ℕ) : ℂ) / (Q : ℂ)))‖ ≤ (1 : ℝ) := by
          by_cases hs : n / Q < L
          · rw [if_pos hs]
            by_cases hbit : (k ^ 2 / 2 ^ (n / Q)) % 2 = 0
            · rw [if_pos hbit]
              have h := norm_cexp_two_pi_I_mul_m3x9c
                (((((n % Q : ℕ)) : ℝ) * ((k ^ 2 / 2 ^ (n / Q + 1) : ℕ) : ℝ)) / (Q : ℝ))
              rw [show 2 * Real.pi * Complex.I * ((n % Q : ℕ) : ℂ) *
                    (((k ^ 2 / 2 ^ (n / Q + 1) : ℕ)) : ℂ) / (Q : ℂ) =
                  2 * Real.pi * Complex.I *
                    ((((((n % Q : ℕ)) : ℝ) * ((k ^ 2 / 2 ^ (n / Q + 1) : ℕ) : ℝ)) /
                      (Q : ℝ) : ℝ) : ℂ) by push_cast; ring]
              exact le_of_eq h
            · rw [if_neg hbit]
              simp
          · rw [if_neg hs]
            have h := norm_cexp_two_pi_I_mul_m3x9c
              (((((n % Q : ℕ)) : ℝ) * ((k ^ 2 : ℕ) : ℝ)) / (Q : ℝ))
            rw [show 2 * Real.pi * Complex.I * ((n % Q : ℕ) : ℂ) *
                  ((k ^ 2 : ℕ) : ℂ) / (Q : ℂ) =
                2 * Real.pi * Complex.I *
                  ((((((n % Q : ℕ)) : ℝ) * ((k ^ 2 : ℕ) : ℝ)) / (Q : ℝ) : ℝ) : ℂ) by
              push_cast; ring]
            exact le_of_eq h
        exact hnorm.trans hrhs
      · rw [if_neg hk]
        simp only [norm_zero]
        exact mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg k)
    have hbeta_bound : ∀ m : ℕ,
        ‖beta n m‖ ≤ ((Nat.divisors m).card : ℝ) ^ 2 * Real.log m := by
      intro m
      dsimp [beta]
      by_cases hδ : δn ∣ m
      · rw [if_pos hδ]
        by_cases hm : 0 < m / δn ∧ (∀ p ∈ (m / δn).primeFactors, p % 4 = 1)
        · rw [if_pos hm]
          have hδge2 : 2 ≤ δn := amenable_delta_two_le_m3x9c hAmen hb0 hbK
          have hm_eq : m = δn * (m / δn) := (Nat.mul_div_cancel' hδ).symm
          have hle : δn ≤ δn * (m / δn) := by
            have := Nat.le_mul_of_pos_right δn hm.1
            exact this
          have hm2 : 2 ≤ m := by rw [hm_eq]; exact le_trans hδge2 hle
          have hrhs := nat_divisors_bound_card_m3x9c hm2
          let bv := Nval / (m / δn)
          have hnorm : ‖(if (n / Q) < L then
                (if (bv / 2 ^ (n / Q)) % 2 = 1 then
                  Complex.exp (-(2 * Real.pi * Complex.I * (((n % Q : ℕ)) : ℂ) *
                    (((bv / 2 ^ (n / Q + 1) : ℕ)) : ℂ) / (Q : ℂ))) else 0)
              else
                Complex.exp (-(2 * Real.pi * Complex.I * (((n % Q : ℕ)) : ℂ) *
                  ((bv : ℕ) : ℂ) / (Q : ℂ))))‖ ≤ (1 : ℝ) := by
            by_cases hs : n / Q < L
            · rw [if_pos hs]
              by_cases hbit : (bv / 2 ^ (n / Q)) % 2 = 1
              · rw [if_pos hbit]
                have h := norm_cexp_two_pi_I_mul_m3x9c
                  (-(((((n % Q : ℕ)) : ℝ) * ((bv / 2 ^ (n / Q + 1) : ℕ) : ℝ)) / (Q : ℝ)))
                rw [show -(2 * Real.pi * Complex.I * ((n % Q : ℕ) : ℂ) *
                      (((bv / 2 ^ (n / Q + 1) : ℕ)) : ℂ) / (Q : ℂ)) =
                    2 * Real.pi * Complex.I *
                      (((-(((((n % Q : ℕ)) : ℝ) * ((bv / 2 ^ (n / Q + 1) : ℕ) : ℝ)) /
                        (Q : ℝ))) : ℝ) : ℂ) by push_cast; ring]
                exact le_of_eq h
              · rw [if_neg hbit]
                simp
            · rw [if_neg hs]
              have h := norm_cexp_two_pi_I_mul_m3x9c
                (-(((((n % Q : ℕ)) : ℝ) * ((bv : ℕ) : ℝ)) / (Q : ℝ)))
              rw [show -(2 * Real.pi * Complex.I * ((n % Q : ℕ) : ℂ) *
                    ((bv : ℕ) : ℂ) / (Q : ℂ)) =
                  2 * Real.pi * Complex.I *
                    (((-(((((n % Q : ℕ)) : ℝ) * ((bv : ℕ) : ℝ)) / (Q : ℝ))) : ℝ) : ℂ) by
                push_cast; ring]
              exact le_of_eq h
          exact hnorm.trans hrhs
        · rw [if_neg hm]
          simp only [norm_zero]
          exact mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg m)
      · rw [if_neg hδ]
        simp only [norm_zero]
        exact mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg m)
    refine ⟨alpha n, beta n, halpha_bound, hbeta_bound, ?_⟩
    intro ℓ
    dsimp [g]
  · -- coefficient mass
    have hnormc : ‖((Q : ℂ))⁻¹‖ = (Q : ℝ)⁻¹ := by
      rw [norm_inv]
      norm_cast
    calc (∑ j ∈ J, ‖c j‖)
        = (((L + 1) * Q : ℕ) : ℝ) * (Q : ℝ)⁻¹ := by
          dsimp [J, c]
          simp [hnormc, Finset.sum_const, nsmul_eq_mul]
      _ = ((L + 1 : ℕ) : ℝ) := by
          have hQr : (Q : ℝ) ≠ 0 := by
            have : (0 : ℝ) < Q := by exact_mod_cast hQpos
            linarith
          rw [Nat.cast_mul]
          field_simp [hQr]
      _ ≤ 10 * Real.log (X : ℝ) := hLplus
  · -- evaluation
    intro ℓ hℓ
    obtain ⟨hℓ_range, hℓ_gcd_cond, hℓ_cop⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨hℓ_ge1, hℓ_le_floor⟩ := Finset.mem_Icc.mp hℓ_range
    have hℓ_le_real : (ℓ : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 10) := by
      have hnn : 0 ≤ (X : ℝ) ^ ((9 : ℝ) / 10) := Real.rpow_nonneg hXpos.le _
      exact (Nat.le_floor_iff hnn).mp hℓ_le_floor
    have hℓ_le_X : (ℓ : ℝ) ≤ (X : ℝ) := by
      calc (ℓ : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 10) := hℓ_le_real
        _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hXr (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _
    have hℓgcd_nat : Nat.gcd ℓ K.natAbs = δn := by
      have h1 : Int.gcd (ℓ : ℤ) K = Nat.gcd ℓ K.natAbs := by
        rw [Int.gcd_def]; simp
      rw [← h1]
      exact hℓ_gcd_cond
    have hδdvdℓ : δn ∣ ℓ := by
      rw [← hℓgcd_nat]; exact Nat.gcd_dvd_left ℓ K.natAbs
    have hδdvdK : δn ∣ K.natAbs := by
      rw [← hℓgcd_nat]; exact Nat.gcd_dvd_right ℓ K.natAbs
    have hδge2 : 2 ≤ δn := amenable_delta_two_le_m3x9c hAmen hb0 hbK
    have hδpos : 0 < δn := by omega
    let ℓ0 := ℓ / δn
    have hℓ_eqδ : ℓ = δn * ℓ0 := (Nat.mul_div_cancel' hδdvdℓ).symm
    have hcop0 : Nat.Coprime ℓ0 (K.natAbs / δn) := by
      dsimp [ℓ0]
      exact coprime_quot_gcd_m3x9c hKnatpos hδpos hℓgcd_nat
    let z : ℝ := (X : ℝ) ^ (1 / σ)
    let up : ℝ := (X : ℝ) ^ (1 - 1 / σ)
    let Fw : Finset (ℕ × ℕ) := (Nat.divisorsAntidiagonal ℓ).filter
      (fun km : ℕ × ℕ => z ≤ (km.1 : ℝ) ∧ (km.1 : ℝ) ≤ up)
    have hzpos : 0 < z := Real.rpow_pos_of_pos hXpos _
    have hinv_lt_third : (1 : ℝ) / σ < 1 / 3 := by
      rw [div_lt_div_iff₀ hσpos (by norm_num : (0 : ℝ) < 3)]
      nlinarith [hσlo]
    have hscale_upper : ∀ p m0v : ℕ, 0 < m0v → p ^ 2 * m0v ≤ Nval → (p : ℝ) ≤ up := by
      intro p m0v hm0 hp2
      have hp2le : p ^ 2 ≤ Nval := by
        have hle : p ^ 2 ≤ p ^ 2 * m0v := Nat.le_mul_of_pos_right (p ^ 2) hm0
        exact hle.trans hp2
      have hp2R : (p : ℝ) ^ 2 ≤ (Nval : ℝ) := by
        have h : ((p ^ 2 : ℕ) : ℝ) ≤ (Nval : ℝ) := by exact_mod_cast hp2le
        simpa [pow_two] using h
      have hpsqrt : (p : ℝ) ≤ Real.sqrt (Nval : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg p) (Nat.cast_nonneg Nval)]
        exact hp2R
      have hNle : (Nval : ℝ) ≤ 3 * (X : ℝ) ^ ((21 : ℝ) / 20) := by
        have hX : (0 : ℝ) ≤ X := hXpos.le
        have h := mul_le_mul_of_nonneg_left hKle20 (by norm_num : (0 : ℝ) ≤ 3)
        have h2 := mul_le_mul_of_nonneg_right h hX
        have h3 : 3 * (X : ℝ) ^ ((1 : ℝ) / 20) * X =
            3 * ((X : ℝ) ^ ((1 : ℝ) / 20) * (X : ℝ) ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
        have h4 : (X : ℝ) ^ ((1 : ℝ) / 20) * (X : ℝ) ^ (1 : ℝ) =
            (X : ℝ) ^ ((1 : ℝ) / 20 + 1) := (Real.rpow_add hXpos _ _).symm
        have h5 : (1 : ℝ) / 20 + 1 = (21 : ℝ) / 20 := by norm_num
        dsimp [Nval]
        push_cast
        calc (3 : ℝ) * (K.natAbs : ℝ) * X ≤ 3 * (X : ℝ) ^ ((1 : ℝ) / 20) * X := h2
          _ = 3 * ((X : ℝ) ^ ((1 : ℝ) / 20) * (X : ℝ) ^ (1 : ℝ)) := h3
          _ = 3 * (X : ℝ) ^ ((1 : ℝ) / 20 + 1) := by rw [h4]
          _ = 3 * (X : ℝ) ^ ((21 : ℝ) / 20) := by rw [h5]
      have hsqrtN_le : Real.sqrt (Nval : ℝ) ≤
          Real.sqrt (3 * (X : ℝ) ^ ((21 : ℝ) / 20)) := Real.sqrt_le_sqrt hNle
      have hsq_le : Real.sqrt (3 * (X : ℝ) ^ ((21 : ℝ) / 20)) ≤ up := by
        apply Real.sqrt_le_iff.mpr
        refine ⟨Real.rpow_nonneg hXpos.le _, ?_⟩
        have hpow2 : (2 : ℝ) ≤ (X : ℝ) ^ ((17 : ℝ) / 120) := hXpow X hXpow'
        have hfour : (4 : ℝ) ≤ (X : ℝ) ^ ((17 : ℝ) / 60) := by
          have h := mul_le_mul hpow2 hpow2 (by norm_num : (0 : ℝ) ≤ 2)
            (Real.rpow_nonneg hXpos.le _)
          have hmul : (X : ℝ) ^ ((17 : ℝ) / 120) * (X : ℝ) ^ ((17 : ℝ) / 120) =
              (X : ℝ) ^ ((17 : ℝ) / 60) := by
            rw [← Real.rpow_add hXpos]; congr 1; norm_num
          rw [hmul] at h
          norm_num at h
          exact h
        have h3le : (3 : ℝ) ≤ (X : ℝ) ^ ((17 : ℝ) / 60) := by linarith
        have hXa_pos : 0 ≤ (X : ℝ) ^ ((21 : ℝ) / 20) := Real.rpow_nonneg hXpos.le _
        have hstep : 3 * (X : ℝ) ^ ((21 : ℝ) / 20) ≤
            (X : ℝ) ^ ((17 : ℝ) / 60) * (X : ℝ) ^ ((21 : ℝ) / 20) :=
          mul_le_mul_of_nonneg_right h3le hXa_pos
        have hcomb : (X : ℝ) ^ ((17 : ℝ) / 60) * (X : ℝ) ^ ((21 : ℝ) / 20) =
            (X : ℝ) ^ ((4 : ℝ) / 3) := by
          rw [← Real.rpow_add hXpos]; congr 1; norm_num
        have h4le : ((4 : ℝ) / 3) ≤ 2 - 2 / σ := by
          have h2 : 2 / σ < 2 / 3 := by
            rw [div_lt_div_iff₀ hσpos (by norm_num : (0 : ℝ) < 3)]
            nlinarith [hσlo]
          linarith
        have hexp_le : (X : ℝ) ^ ((4 : ℝ) / 3) ≤ (X : ℝ) ^ (2 - 2 / σ) :=
          Real.rpow_le_rpow_of_exponent_le hXr h4le
        have hup_sq : up ^ 2 = (X : ℝ) ^ (2 - 2 / σ) := by
          dsimp [up]
          rw [pow_two, ← Real.rpow_add hXpos]
          congr 1; ring
        rw [hup_sq]
        calc 3 * (X : ℝ) ^ ((21 : ℝ) / 20) ≤
              (X : ℝ) ^ ((17 : ℝ) / 60) * (X : ℝ) ^ ((21 : ℝ) / 20) := hstep
          _ = (X : ℝ) ^ ((4 : ℝ) / 3) := hcomb
          _ ≤ (X : ℝ) ^ (2 - 2 / σ) := hexp_le
      exact hpsqrt.trans (hsqrtN_le.trans hsq_le)
    let PValid : ℕ → ℕ → Prop := fun k m =>
      k.Prime ∧ k % 4 = 3 ∧ 3 < k ∧ δn ∣ m ∧ 0 < m / δn ∧
        (∀ p ∈ (m / δn).primeFactors, p % 4 = 1) ∧ k * m = ℓ
    have hstruct : ∀ n k m, alpha n k * beta n m ≠ 0 →
        k.Prime ∧ k % 4 = 3 ∧ 3 < k ∧ δn ∣ m ∧ 0 < m / δn ∧
          (∀ p ∈ (m / δn).primeFactors, p % 4 = 1) := by
      intro n k m hne
      have hak : alpha n k ≠ 0 := fun h => hne (by rw [h, zero_mul])
      have hbe : beta n m ≠ 0 := fun h => hne (by rw [h, mul_zero])
      have hks : k.Prime ∧ k % 4 = 3 ∧ 3 < k := by
        by_contra hk
        apply hak
        dsimp only [alpha]
        rw [if_neg hk]
      have hbs : δn ∣ m ∧ 0 < m / δn ∧
          (∀ p ∈ (m / δn).primeFactors, p % 4 = 1) := by
        by_contra hb
        apply hbe
        dsimp only [beta]
        by_cases hδ : δn ∣ m
        · rw [if_pos hδ]
          have h2 : ¬ (0 < m / δn ∧ (∀ p ∈ (m / δn).primeFactors, p % 4 = 1)) := by
            intro hh; exact hb ⟨hδ, hh⟩
          rw [if_neg h2]
        · rw [if_neg hδ]
      exact ⟨hks.1, hks.2.1, hks.2.2, hbs.1, hbs.2.1, hbs.2.2⟩
    have huniq : ∀ k1 m1 k2 m2, PValid k1 m1 → PValid k2 m2 → k1 = k2 ∧ m1 = m2 := by
      intro k1 m1 k2 m2 h1 h2
      rcases h1 with ⟨hk1, hm1mod, hk1gt, hδm1, hm1pos, hm1pf, hkm1⟩
      rcases h2 with ⟨hk2, hm2mod, hk2gt, hδm2, hm2pos, hm2pf, hkm2⟩
      exact structural_pair_unique_m3x9c hδpos hδdvdℓ hk1 hm1mod hk1gt hδm1 hm1pos hm1pf hkm1
        hk2 hm2mod hk2gt hδm2 hm2pos hm2pf hkm2
    have hℓne : ℓ ≠ 0 := by omega
    have hsw_iff : ℓ ∈ switchingScales985 K b X σ ↔
        ∃ k m, (k, m) ∈ Fw ∧ PValid k m ∧ k ^ 2 * (m / δn) ≤ Nval := by
      constructor
      · intro hsw
        dsimp [switchingScales985] at hsw
        obtain ⟨hℓlin, k, m0v, hkprime, hkmod, hkgt, hkz, hm0pos, hm0pf, hcop, hk2m0,
          hℓeqsw⟩ := Finset.mem_filter.mp hsw
        let m := δn * m0v
        have hq_eq : m / δn = m0v := by
          dsimp [m]
          exact Nat.mul_div_cancel_left m0v hδpos
        have hkm : k * m = ℓ := by
          dsimp [m]
          rw [hℓeqsw]
          dsimp [δn]
          ring
        have hkup : (k : ℝ) ≤ up := by
          apply hscale_upper k m0v hm0pos
          dsimp [Nval]
          exact hk2m0
        refine ⟨k, m, ?_, ⟨hkprime, hkmod, hkgt, ?_, ?_, ?_, hkm⟩, ?_⟩
        · apply Finset.mem_filter.mpr
          refine ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨hkm, hℓne⟩, ?_, hkup⟩
          dsimp [z]
          exact hkz
        · dsimp [m]; exact dvd_mul_right δn m0v
        · rw [hq_eq]; exact hm0pos
        · rw [hq_eq]; exact hm0pf
        · rw [hq_eq]; exact hk2m0
      · rintro ⟨k, m, hmemFw, hvalid, hk2le⟩
        obtain ⟨hdivmem, hwin⟩ := Finset.mem_filter.mp hmemFw
        obtain ⟨hkm, _⟩ := Nat.mem_divisorsAntidiagonal.mp hdivmem
        rcases hvalid with ⟨hkprime, hkmod, hkgt, hδm, hmpos, hmpf, hkmℓ⟩
        have hkm' : k * m = ℓ := hkmℓ
        let m0v := m / δn
        have hm_eq : m = δn * m0v := (Nat.mul_div_cancel' hδm).symm
        have hkm0 : k * m0v = ℓ0 := by
          have h1 : δn * (k * m0v) = ℓ := by
            rw [← hkm']
            rw [hm_eq]
            ring
          have h2 : δn * (k * m0v) = δn * ℓ0 := by rw [h1, hℓ_eqδ]
          exact Nat.eq_of_mul_eq_mul_left hδpos h2
        have hm0dvdℓ0 : m0v ∣ ℓ0 := ⟨k, by rw [← hkm0]; ring⟩
        have hcop_m0 : Nat.Coprime m0v (K.natAbs / δn) := by
          have hg : Nat.gcd m0v (K.natAbs / δn) ∣ Nat.gcd ℓ0 (K.natAbs / δn) :=
            Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hm0dvdℓ0) (Nat.gcd_dvd_right _ _)
          have hg1 : Nat.gcd ℓ0 (K.natAbs / δn) = 1 := hcop0
          rw [hg1] at hg
          exact Nat.dvd_one.mp hg
        dsimp [switchingScales985]
        apply Finset.mem_filter.mpr
        refine ⟨hℓ, k, m0v, hkprime, hkmod, hkgt, hwin.1, hmpos, hmpf, hcop_m0, ?_, ?_⟩
        · exact hk2le
        · have h := hkm'
          rw [hm_eq] at h
          rw [← h]
          dsimp [δn]
          ring
    have hsumJ : (∑ j ∈ J, c j * g j ℓ) =
        ((Q : ℂ))⁻¹ * ∑ n ∈ Finset.range ((L + 1) * Q), g n ℓ := by
      dsimp [J, c]
      rw [Finset.mul_sum]
    have hdivQ : ∀ s t : ℕ, t < Q → (s * Q + t) / Q = s ∧ (s * Q + t) % Q = t := by
      intro s t ht
      constructor
      · rw [Nat.mul_comm s Q]
        rw [show (Q * s + t) / Q = s + t / Q from Nat.mul_add_div (m := Q) hQpos s t]
        rw [Nat.div_eq_of_lt ht, add_zero]
      · exact Nat.mul_add_mod_of_lt (a := s) (b := Q) (c := t) ht
    have hg_single : ∀ (p m : ℕ), (p, m) ∈ Fw → PValid p m →
        ∀ n : ℕ, g n ℓ = alpha n p * beta n m := by
      intro p m hmemFw hvalid n
      dsimp [g]
      refine Finset.sum_eq_single (p, m) ?_ ?_
      · intro km hkm hne
        by_contra hprod
        have hs := hstruct n km.1 km.2 hprod
        obtain ⟨hdivmem, hwin⟩ := Finset.mem_filter.mp hkm
        obtain ⟨hkm_eq, _⟩ := Nat.mem_divisorsAntidiagonal.mp hdivmem
        have hvalid_km : PValid km.1 km.2 :=
          ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2, hkm_eq⟩
        have huniq_pair := huniq km.1 km.2 p m hvalid_km hvalid
        exact hne (Prod.ext huniq_pair.1 huniq_pair.2)
      · intro hnot
        exact absurd hmemFw hnot
    have hpoint : ∀ (p m : ℕ), (p, m) ∈ Fw → PValid p m →
        ∀ s t : ℕ, t < Q →
          alpha (s * Q + t) p * beta (s * Q + t) m =
            (let bv := Nval / (m / δn)
             if s < L then
               (if (p ^ 2 / 2 ^ s) % 2 = 0 then
                 Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) *
                   (((p ^ 2 / 2 ^ (s + 1) : ℕ)) : ℂ) / (Q : ℂ)) else 0) *
               (if (bv / 2 ^ s) % 2 = 1 then
                 Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ) *
                   (((bv / 2 ^ (s + 1) : ℕ)) : ℂ) / (Q : ℂ))) else 0)
             else
               Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) *
                 ((p ^ 2 : ℕ) : ℂ) / (Q : ℂ)) *
               Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ) *
                 ((bv : ℕ) : ℂ) / (Q : ℂ)))) := by
      intro p m hmemFw hvalid s t ht
      obtain ⟨hp, hp4, hpgt, hδm, hmpos, hmpf, hkm⟩ := hvalid
      have hdm := hdivQ s t ht
      dsimp only [alpha, beta]
      rw [hdm.1, hdm.2]
      have hkcond : p.Prime ∧ p % 4 = 3 ∧ 3 < p := ⟨hp, hp4, hpgt⟩
      rw [if_pos hkcond]
      rw [if_pos hδm]
      have hmcond : 0 < m / δn ∧ (∀ q ∈ (m / δn).primeFactors, q % 4 = 1) :=
        ⟨hmpos, hmpf⟩
      rw [if_pos hmcond]
      by_cases hs : s < L
      · simp only [if_pos hs]
      · simp only [if_neg hs]
    have hEval_pair : ∀ (p m : ℕ), (p, m) ∈ Fw → PValid p m →
        ((Q : ℂ))⁻¹ * (∑ n ∈ Finset.range ((L + 1) * Q), g n ℓ) =
          if p ^ 2 ≤ Nval / (m / δn) then (1 : ℂ) else 0 := by
      intro p m hmemFw hvalid
      have hvalid_keep := hvalid
      obtain ⟨hp, hp4, hpgt, hδm, hmpos, hmpf, hkm⟩ := hvalid
      let bv := Nval / (m / δn)
      have hsumg : (∑ n ∈ Finset.range ((L + 1) * Q), g n ℓ) =
          ∑ s ∈ Finset.range (L + 1), ∑ t ∈ Finset.range Q,
            alpha (s * Q + t) p * beta (s * Q + t) m := by
        rw [sum_range_blocks_m3x9c (L + 1) Q (fun n => g n ℓ)]
        apply Finset.sum_congr rfl
        intro s hs
        apply Finset.sum_congr rfl
        intro t ht
        rw [hg_single p m hmemFw hvalid_keep]
      have hsum_point : (∑ s ∈ Finset.range (L + 1), ∑ t ∈ Finset.range Q,
            alpha (s * Q + t) p * beta (s * Q + t) m) =
          (∑ s ∈ Finset.range L, ∑ t ∈ Finset.range Q,
            (if (p ^ 2 / 2 ^ s) % 2 = 0 then
              Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) *
                (((p ^ 2 / 2 ^ (s + 1) : ℕ)) : ℂ) / (Q : ℂ)) else 0) *
            (if (bv / 2 ^ s) % 2 = 1 then
              Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ) *
                (((bv / 2 ^ (s + 1) : ℕ)) : ℂ) / (Q : ℂ))) else 0))
          + ∑ t ∈ Finset.range Q,
              Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) *
                ((p ^ 2 : ℕ) : ℂ) / (Q : ℂ)) *
              Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ) *
                ((bv : ℕ) : ℂ) / (Q : ℂ))) := by
        rw [Finset.sum_range_succ]
        congr 1
        · apply Finset.sum_congr rfl
          intro s hs
          apply Finset.sum_congr rfl
          intro t ht
          have hpnt := hpoint p m hmemFw hvalid_keep s t (Finset.mem_range.mp ht)
          dsimp only at hpnt
          rw [hpnt]
          rw [if_pos (Finset.mem_range.mp hs)]
        · apply Finset.sum_congr rfl
          intro t ht
          have hpnt := hpoint p m hmemFw hvalid_keep L t (Finset.mem_range.mp ht)
          dsimp only at hpnt
          rw [hpnt]
          rw [if_neg (lt_irrefl L)]
      have hp_le_ℓ : p ≤ ℓ := by
        have hm_mem : m = δn * (m / δn) := (Nat.mul_div_cancel' hδm).symm
        have hmposm : 0 < m := by
          rw [hm_mem]
          exact Nat.mul_pos hδpos hmpos
        have hle := Nat.le_mul_of_pos_right p hmposm
        rw [hkm] at hle
        exact hle
      have hp_le_X : (p : ℝ) ≤ X := by
        have h1 : (p : ℝ) ≤ ℓ := by exact_mod_cast hp_le_ℓ
        exact h1.trans hℓ_le_X
      have hA : p ^ 2 < Q := by
        have h1 : (p : ℝ) ^ 2 ≤ (X : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le_X 2
        have h2 : (X : ℝ) ^ 2 ≤ 3 * (X : ℝ) ^ 2 := by
          have hx2 : (0 : ℝ) ≤ (X : ℝ) ^ 2 := sq_nonneg _
          nlinarith
        have hcast : ((p ^ 2 : ℕ) : ℝ) < (Q : ℝ) := by
          push_cast
          linarith
        exact_mod_cast hcast
      have hNle3X2 : (Nval : ℝ) ≤ 3 * (X : ℝ) ^ 2 := by
        dsimp [Nval]
        push_cast
        have hX : (0 : ℝ) ≤ X := hXpos.le
        have hstep1 : 3 * (K.natAbs : ℝ) * X ≤ 3 * (X : ℝ) ^ ((1 : ℝ) / 20) * X := by
          have h := mul_le_mul_of_nonneg_left hKle20 (by norm_num : (0 : ℝ) ≤ 3)
          exact mul_le_mul_of_nonneg_right h hX
        have hstep2 : 3 * (X : ℝ) ^ ((1 : ℝ) / 20) * X ≤ 3 * (X : ℝ) ^ 2 := by
          have hpowle : (X : ℝ) ^ ((1 : ℝ) / 20) ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hXr (by norm_num)
          rw [Real.rpow_one] at hpowle
          have h := mul_le_mul_of_nonneg_left hpowle (by norm_num : (0 : ℝ) ≤ 3)
          have h2 := mul_le_mul_of_nonneg_right h hX
          have h3 : 3 * (X : ℝ) * X = 3 * (X : ℝ) ^ 2 := by ring
          linarith
        exact hstep1.trans hstep2
      have hB : bv < Q := by
        have hbv_le : bv ≤ Nval := Nat.div_le_self Nval (m / δn)
        have hcast : (bv : ℝ) < (Q : ℝ) := by
          have h1 : (bv : ℝ) ≤ (Nval : ℝ) := by exact_mod_cast hbv_le
          linarith
        exact_mod_cast hcast
      have hind := indicator_expansion_m3x9c Q L hQeq hQpos (p ^ 2) bv hA hB
      rw [hsumg, hsum_point]
      simpa [bv, one_div] using hind
    have hsumzero_of_nopair : (¬ ∃ p m, (p, m) ∈ Fw ∧ PValid p m) →
        (∑ n ∈ Finset.range ((L + 1) * Q), g n ℓ) = 0 := by
      intro hpair
      have hgzero : ∀ n : ℕ, g n ℓ = 0 := by
        intro n
        dsimp [g]
        apply Finset.sum_eq_zero
        intro km hkm
        by_contra hprod
        have hs := hstruct n km.1 km.2 hprod
        obtain ⟨hdivmem, hwin⟩ := Finset.mem_filter.mp hkm
        obtain ⟨hkm_eq, _⟩ := Nat.mem_divisorsAntidiagonal.mp hdivmem
        apply hpair
        refine ⟨km.1, km.2, ?_, ?_⟩
        · dsimp [Fw]
          exact hkm
        · exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
            hs.2.2.2.2.2, hkm_eq⟩
      apply Finset.sum_eq_zero
      intro n hn
      exact hgzero n
    rw [hsumJ]
    by_cases hsw : ℓ ∈ switchingScales985 K b X σ
    · rw [if_pos hsw]
      obtain ⟨p, m, hmemFw, hvalid, hk2le⟩ := hsw_iff.mp hsw
      have hE := hEval_pair p m hmemFw hvalid
      rw [hE]
      have hmposq := hvalid.2.2.2.2.1
      have hle : p ^ 2 ≤ Nval / (m / δn) := (Nat.le_div_iff_mul_le hmposq).mpr hk2le
      rw [if_pos hle]
    · rw [if_neg hsw]
      by_cases hpair : ∃ p m, (p, m) ∈ Fw ∧ PValid p m
      · obtain ⟨p, m, hmemFw, hvalid⟩ := hpair
        have hE := hEval_pair p m hmemFw hvalid
        rw [hE]
        have hnot : ¬ p ^ 2 ≤ Nval / (m / δn) := by
          intro hle
          have hmposq := hvalid.2.2.2.2.1
          have hmul := (Nat.le_div_iff_mul_le hmposq).mp hle
          exact hsw (hsw_iff.mpr ⟨p, m, hmemFw, hvalid, hmul⟩)
        rw [if_neg hnot]
      · rw [hsumzero_of_nopair hpair, mul_zero]


/-- LEAF: EASY. Teräväinen, page 26, the discrepancy estimate after display 6.8.
The modulus sum of norms is subadditive and each separated test is
covered by Hypothesis 6.4. -/
theorem leaf_985_discrepancy_transfer {K b : ℤ} {X : ℕ} {ρ σ E : ℝ}
    {u g₀ : ℕ → ℂ} {J : Finset ℕ} {c : ℕ → ℂ} {g : ℕ → ℕ → ℂ}
    (hExpand : ∀ ℓ ∈ linArcScales K b X 1, g₀ ℓ = ∑ j ∈ J, c j * g j ℓ)
    (hConv : ∀ j ∈ J, ConvType X σ (g j))
    (hLin : ∀ f : ℕ → ℂ, ConvType X σ f → HypLin K b X u ρ f E) :
    switchingError985 K b X ρ u g₀ ≤ (∑ j ∈ J, ‖c j‖) * E := by
  have hDistribute (d : ℕ) :
      discLin K b X u g₀ d = ∑ j ∈ J, c j * discLin K b X u (g j) d := by
    change (∑ ℓ ∈ linArcScales K b X d, g₀ ℓ * brLin K b X u ℓ d) =
      ∑ j ∈ J, c j * ∑ ℓ ∈ linArcScales K b X d, g j ℓ * brLin K b X u ℓ d
    calc
      _ = ∑ ℓ ∈ linArcScales K b X d, ∑ j ∈ J, (c j * g j ℓ) * brLin K b X u ℓ d := by
        apply sum_congr rfl
        intro ℓ hℓ
        obtain ⟨hRange, hGcd, _⟩ := mem_filter.mp hℓ
        have hℓ₁ : ℓ ∈ linArcScales K b X 1 := mem_filter.mpr ⟨hRange, hGcd, by simp⟩
        rw [hExpand ℓ hℓ₁, sum_mul]
      _ = _ := by rw [sum_comm]; simp only [mul_assoc, ← mul_sum]
  calc
    switchingError985 K b X ρ u g₀ ≤
        ∑ d ∈ linArcModuli K X ρ, ∑ j ∈ J, ‖c j‖ * ‖discLin K b X u (g j) d‖ := by
      unfold switchingError985
      apply sum_le_sum
      intro d _
      rw [hDistribute]
      simpa only [norm_mul] using
        norm_sum_le J (fun j => c j * discLin K b X u (g j) d)
    _ = ∑ j ∈ J, ‖c j‖ * switchingError985 K b X ρ u (g j) := by
      rw [sum_comm]
      simp only [switchingError985, mul_sum]
    _ ≤ ∑ j ∈ J, ‖c j‖ * E := by
      exact sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (hLin (g j) (hConv j hj)) (norm_nonneg _)
    _ = _ := (sum_mul _ _ _).symm

/-- LEAF: HARD. CONDITIONAL on the cited mean value.
Jie Wu, Primes of the form p = 1 + m² + n² in short intervals, Proceedings of the American
Mathematical Society 126, 1998, pages 1 to 8, Lemma 3.
https://doi.org/10.1090/S0002-9939-98-04414-1
Kaisa Matomäki, Prime numbers of the form p = m² + n² + 1 in short intervals,
Acta Arithmetica 128, 2007, pages 193 to 200, Lemma 4 on page 195 gives the quantitative form. https://doi.org/10.4064/aa128-2-9
Teräväinen uses the leading term on page 28 after display 6.10. -/
theorem leaf_985_wu_mean :
    ∃ B x₀ : ℝ, 0 ≤ B ∧ 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      |(∑ m ∈ Icc 1 ⌊x⌋₊, switchingClassOneWeight985 m) -
        switchingClassOneConstant985 * x / Real.sqrt (Real.log x)| ≤
        B * x / (Real.log x * Real.sqrt (Real.log x)) := by
  sorry

/-- LEAF: MEDIUM. Teräväinen, pages 28 to 29, display 6.12.
The primes dividing the modulus that are absent from its quotient by delta
are all in class one. The totient product then gives the shared local factor. -/
theorem leaf_985_local_identity {K b : ℤ} (hAmen : Amenable K b) :
    switchingLocal985 K b = sieve65Local K := by
  let δ := Int.gcd (b - 1) K
  let Q := K.natAbs / δ
  let P := K.natAbs.primeFactors
  let f (p : ℕ) : ℝ := (1 - 1 / (p : ℝ))⁻¹
  have hK : 0 < K := zero_lt_one.trans_le hAmen.1
  have hKnat : 0 < K.natAbs := by omega
  have hKcast : (K.natAbs : ℤ) = K := Int.natAbs_of_nonneg hK.le
  have hKr : (K.natAbs : ℝ) = K := by
    simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) hKcast
  have hδK : δ ∣ K.natAbs := Nat.gcd_dvd_right _ _
  have hδQ : δ * Q = K.natAbs := Nat.mul_div_cancel' hδK
  have hδ0 : δ ≠ 0 := by
    intro h
    simp only [h, zero_mul] at hδQ
    omega
  have hQ0 : Q ≠ 0 := by
    intro h
    simp only [h, mul_zero] at hδQ
    omega
  have hδb : (δ : ℤ) ∣ b - 1 := Int.gcd_dvd_left _ _
  have hTransfer {p e : ℕ} (hp : p.Prime) (hpQ : ¬ p ∣ Q)
      (hpK : (p : ℤ) ^ e ∣ K) : (p : ℤ) ^ e ∣ b - 1 := by
    have hpNat : p ^ e ∣ δ * Q := by
      rw [hδQ]
      exact Int.natCast_dvd.mp (by exact_mod_cast hpK)
    have hpδ : p ^ e ∣ δ :=
      (hp.coprime_pow_of_not_dvd hpQ).symm.dvd_of_dvd_mul_right hpNat
    exact (show (p : ℤ) ^ e ∣ (δ : ℤ) by exact_mod_cast hpδ).trans hδb
  obtain ⟨j, t, a, hb, ha, hPows⟩ := hAmen.2.2.2.2
  have h2 : 2 ∣ Q := by
    by_contra h
    have hTwoK : (2 : ℤ) ^ (j + 1) ∣ K :=
      ((pow_dvd_pow (2 : ℤ) (by omega : j + 1 ≤ j + 2)).trans
        (dvd_mul_right _ _)).trans hPows
    have hV : ¬ (2 : ℤ) ∣ 3 ^ (2 * t) * (4 * a + 1) := by
      have hp : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
      intro hEven
      rcases hp.dvd_mul.mp hEven with hPow | hCore
      · have := hp.dvd_of_dvd_pow hPow
        norm_num at this
      · omega
    have hDiv : (2 : ℤ) ^ (j + 1) ∣ b - 1 := hTransfer Nat.prime_two h hTwoK
    rw [hb, mul_assoc] at hDiv
    exact not_pow_succ_dvd_pow_mul_odd hV hDiv
  have h3 : 3 ∣ Q := by
    by_contra h
    have hThreeK : (3 : ℤ) ^ (2 * t + 1) ∣ K :=
      (dvd_mul_left _ _).trans hPows
    have hV : ¬ (3 : ℤ) ∣ 2 ^ j * (4 * a + 1) := by
      have hp : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
      intro hDiv
      rcases hp.dvd_mul.mp hDiv with hPow | hCore
      · have := hp.dvd_of_dvd_pow hPow
        norm_num at this
      · exact ha hCore
    have hDiv : (3 : ℤ) ^ (2 * t + 1) ∣ b - 1 := hTransfer Nat.prime_three h hThreeK
    have hb' : b - 1 = (3 : ℤ) ^ (2 * t) * (2 ^ j * (4 * a + 1)) := by
      rw [hb]
      ac_rfl
    rw [hb', pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num : (3 : ℤ) ≠ 0))]
      at hDiv
    exact hV hDiv
  have hOnly {p : ℕ} (hp : p ∈ P) (hpQ : ¬ p ∣ Q) : p % 4 = 1 := by
    have hpPrime := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := fun he => hpQ (he ▸ h2)
    have hp3 : p ≠ 3 := fun he => hpQ (he ▸ h3)
    obtain ⟨k, hk⟩ := hpPrime.odd_of_ne_two hp2
    by_contra hn
    have hClass : p % 4 = 3 := by omega
    have hpK : (p : ℤ) ∣ K := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
    apply hAmen.2.2.2.1 p hpPrime hClass hp3 hpK
    simpa only [pow_one] using
      hTransfer hpPrime hpQ (by simpa only [pow_one] using hpK : (p : ℤ) ^ 1 ∣ K)
  have hDiff : P.filter (fun p => p % 4 = 1 ∧ ¬ p ∣ Q) = P \ Q.primeFactors := by
    ext p
    rw [mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hp, _, hn⟩
      exact ⟨hp, fun hm => hn (Nat.dvd_of_mem_primeFactors hm)⟩
    · rintro ⟨hp, hn⟩
      have hpQ : ¬ p ∣ Q :=
        fun h => hn (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h, hQ0⟩)
      exact ⟨hp, hOnly hp hpQ, hpQ⟩
  have hSub : Q.primeFactors ⊆ P := by
    intro p hp
    have hQK : Q ∣ K.natAbs := hδQ ▸ dvd_mul_left Q δ
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans hQK, hKnat.ne'⟩
  have hTotient (n : ℕ) (hn : n ≠ 0) : (n : ℝ) / n.totient = ∏ p ∈ n.primeFactors, f p := by
    have hEuler : (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
      simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_one, Rat.cast_prod, Rat.cast_sub,
        Rat.cast_inv] using congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors n)
    have hProduct : 0 < ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
      apply prod_pos
      intro p hp
      have h : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
      rw [← one_div, sub_pos, div_lt_one (by positivity)]
      exact h
    simp only [f, one_div]
    rw [hEuler, prod_inv_distrib]
    field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn, hProduct.ne']
  have hRatio : (K : ℝ) / ((δ : ℝ) * (Q.totient : ℝ)) = (Q : ℝ) / (Q.totient : ℝ) := by
    rw [← hKr, ← hδQ]
    push_cast
    rw [mul_comm (δ : ℝ) (Q : ℝ), mul_comm (δ : ℝ) (Q.totient : ℝ),
      mul_div_mul_right _ _ (show (δ : ℝ) ≠ 0 by exact_mod_cast hδ0)]
  let V := ∏ p ∈ P.filter (fun p => p % 4 = 3), (1 - 1 / ((p : ℝ) - 1))⁻¹
  change (K : ℝ) / ((δ : ℝ) * (Q.totient : ℝ)) * V *
        (∏ p ∈ P.filter (fun p => p % 4 = 1 ∧ ¬ p ∣ Q), f p) =
    (K : ℝ) / (K.natAbs.totient : ℝ) * V
  rw [hRatio, ← hKr, hTotient _ hQ0, hTotient _ hKnat.ne', hDiff]
  calc
    _ = ((∏ p ∈ P \ Q.primeFactors, f p) * (∏ p ∈ Q.primeFactors, f p)) * V := by ac_rfl
    _ = _ := by rw [prod_sdiff hSub]

/-- LEAF: HARD. Teräväinen, pages 26 to 28, displays 6.7 and 6.9 to 6.11.
CONDITIONAL on the Wu mean value. Evaluate the model alone by the linear
Euler product, local removal of primes, and partial summation over the
two switching variables. The threshold is uniform under the logarithmic
modulus cap. The error tolerance includes the linear sieve function. -/
theorem leaf_985_model_moment (hWu : type_of% @leaf_985_wu_mean)
    (ρ σ : ℝ) (hρlo : 1 / 3 < ρ) (hρhi : ρ < 1 / 2)
    (hσlo : 3 < σ) (hσhi : σ < 4) (A : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ K b : ℤ,
      Amenable K b → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ A →
      ∀ ω : ℕ → ℝ, (∀ n, 0 ≤ ω n) →
      Real.log X ^ ((3 : ℝ) / 2) *
        ((2 * Real.exp Real.eulerMascheroniConstant / (5 * ρ) + τ) *
          switchingModel985 K b X (switchingScales985 K b X σ) ω) ≤
        (sieve65Coefficient * sieve65I₂ ρ σ + η) *
          switchingLocal985 K b * (∑ n ∈ win X, ω n) := by
  sorry

/-- LEAF: EASY. Teräväinen, pages 26 to 27, the discrepancy at display 6.8.
After the logarithmic cost of separation and the final normalization,
the error kernel is smaller than any prescribed positive tolerance. -/
theorem leaf_985_log_absorption (B Cst η : ℝ) (hB : 0 ≤ B) (hη : 0 < η) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      1 ≤ Real.log X ∧
      Real.log X ^ ((3 : ℝ) / 2) * (B * Real.log X * (|Cst| / Real.log X ^ 100)) ≤ η := by
  have hLog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    (hLog.eventually (eventually_ge_atTop (max 1 (B * |Cst| / η))))
  refine ⟨X₀, fun X hX => ?_⟩
  let t := Real.log (X : ℝ)
  have ht1 : 1 ≤ t := (le_max_left _ _).trans (hX₀ X hX)
  have ht : 0 < t := zero_lt_one.trans_le ht1
  have hBη : B * |Cst| ≤ η * t := by
    have h := (div_le_iff₀ hη).mp ((le_max_right _ _).trans (hX₀ X hX))
    simpa only [mul_comm] using h
  have hPow : t ^ ((3 : ℝ) / 2) ≤ t ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
  refine ⟨ht1, ?_⟩
  change t ^ ((3 : ℝ) / 2) * (B * t * (|Cst| / t ^ 100)) ≤ η
  calc
    _ ≤ t ^ (2 : ℕ) * (B * t * (|Cst| / t ^ 100)) := by
      exact mul_le_mul_of_nonneg_right hPow (by positivity)
    _ = (B * |Cst|) * t ^ (3 : ℕ) / t ^ 100 := by ring
    _ ≤ (η * t) * t ^ (3 : ℕ) / t ^ 100 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hBη (by positivity)) (by positivity)
    _ = η * (t ^ (4 : ℕ) / t ^ 100) := by ring
    _ ≤ η * 1 := by
      apply mul_le_mul_of_nonneg_left _ hη.le
      exact (div_le_one (pow_pos ht _)).mpr (pow_le_pow_right₀ ht1 (by decide))
    _ = η := mul_one η

/-- CONDITIONAL on the switching geometry, linear sieve, convolution cut,
Wu mean value and model moment.
Combine the independent model and discrepancy budgets. -/
theorem recut985_P06_theorem65_upper (ρ₁ σ : ℝ) (hρlo : 1 / 3 < ρ₁) (hρhi : ρ₁ < 1 / 2)
    (hσlo : 3 < σ) (hσhi : σ < 4) (A : ℕ) (Cst ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ K b : ℤ,
      Amenable K b → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ A →
      ∀ (M : ℝ) (ω : ℕ → ℝ), (∀ n, 0 ≤ ω n) → (∀ n, ω n ≤ M) →
      ε * M * X ≤ (∑ n ∈ win X, ω n) →
      (∀ g : ℕ → ℂ, ConvType X σ g → HypLin K b X (fun n => (ω n : ℂ)) ρ₁ g
        (Cst * (∑ n ∈ win X, ω n) / Real.log X ^ 100)) →
      Real.log X ^ ((3 : ℝ) / 2) *
        (∑ n ∈ sieve65Sifted K b X ((X : ℝ) ^ (1 / σ)) \
            sieve65Sifted K b X (Real.sqrt (3 * (K : ℝ) * X)), ω n) ≤
        (sieve65Coefficient * sieve65I₂ ρ₁ σ + η) * sieve65Local K * (∑ n ∈ win X, ω n) := by
  have hHalf : 0 < η / 2 := by positivity
  obtain ⟨Xg, hGeom⟩ := leaf_985_switching_geometry σ hσlo hσhi A
  obtain ⟨B, hB, Xc, hCut⟩ := leaf_985_convolution_cut σ hσlo hσhi A
  obtain ⟨τ, hτ, Xm, hModel⟩ :=
    leaf_985_model_moment leaf_985_wu_mean ρ₁ σ hρlo hρhi hσlo hσhi A (η / 2) hHalf
  obtain ⟨Xs, hSieve⟩ := leaf_985_linear_sieve ρ₁ τ hρlo hρhi hτ
  obtain ⟨Xe, hAbsorb⟩ := leaf_985_log_absorption B Cst (η / 2) hB hHalf
  refine ⟨max (max Xg Xc) (max Xm (max Xs Xe)), ?_⟩
  intro X hX K b hAmen hb hbK hCap M ω hω hωM hMass hLin
  have hXg : Xg ≤ X := by omega
  have hXc : Xc ≤ X := by omega
  have hXm : Xm ≤ X := by omega
  have hXs : Xs ≤ X := by omega
  have hXe : Xe ≤ X := by omega
  let L := switchingScales985 K b X σ
  let u : ℕ → ℂ := fun n => (ω n : ℂ)
  let mass := ∑ n ∈ win X, ω n
  let E := |Cst| * mass / Real.log X ^ 100
  let z := Real.log X ^ ((3 : ℝ) / 2)
  let F := 2 * Real.exp Real.eulerMascheroniConstant / (5 * ρ₁) + τ
  have hMass0 : 0 ≤ mass := sum_nonneg fun n _ => hω n
  have hSub : L ⊆ linArcScales K b X 1 := filter_subset _ _
  obtain ⟨hLog, hSmall⟩ := hAbsorb X hXe
  have hLog0 : 0 ≤ Real.log (X : ℝ) := zero_le_one.trans hLog
  have hz : 0 ≤ z := Real.rpow_nonneg hLog0 _
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hLin' (f : ℕ → ℂ) (hf : ConvType X σ f) : HypLin K b X u ρ₁ f E := by
    apply (hLin f hf).trans
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self Cst) hMass0) (pow_nonneg hLog0 100)
  obtain ⟨J, c, g, hConv, hCoeffs, hExpand⟩ := hCut X hXc K b hAmen hb hbK hCap
  have hErr := leaf_985_discrepancy_transfer hExpand hConv hLin'
  have hErrAbs : z * switchingError985 K b X ρ₁ u (fun ℓ => if ℓ ∈ L then 1 else 0) ≤
      (η / 2) * sieve65Local K * mass := by
    have hLocal : 1 ≤ sieve65Local K :=
      (leaf_981_local_product (zero_lt_one.trans_le hAmen.1)).2
    calc
      _ ≤ z * ((∑ j ∈ J, ‖c j‖) * E) := mul_le_mul_of_nonneg_left hErr hz
      _ ≤ z * ((B * Real.log X) * E) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCoeffs hE) hz
      _ = (z * (B * Real.log X * (|Cst| / Real.log X ^ 100))) * mass := by
        dsimp only [E]
        ring
      _ ≤ (η / 2) * mass := mul_le_mul_of_nonneg_right hSmall hMass0
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right hHalf.le hLocal) hMass0
  have hMain := hModel X hXm K b hAmen hb hbK hCap ω hω
  rw [leaf_985_local_identity hAmen] at hMain
  calc
    _ ≤ z * (∑ ℓ ∈ L, ∑ n ∈ switchingSifted985 K b X ℓ, ω n) :=
      mul_le_mul_of_nonneg_left (hGeom X hXg K b hAmen hb hbK hCap ω hω) hz
    _ ≤ z * (F * switchingModel985 K b X L ω +
          switchingError985 K b X ρ₁ u (fun ℓ => if ℓ ∈ L then 1 else 0)) :=
      mul_le_mul_of_nonneg_left (hSieve X hXs K b hAmen hb hbK L hSub ω hω) hz
    _ = z * (F * switchingModel985 K b X L ω) +
          z * switchingError985 K b X ρ₁ u (fun ℓ => if ℓ ∈ L then 1 else 0) := mul_add _ _ _
    _ ≤ (sieve65Coefficient * sieve65I₂ ρ₁ σ + η / 2) * sieve65Local K * mass +
          (η / 2) * sieve65Local K * mass := add_le_add hMain hErrAbs
    _ = _ := by ring

end P06
end LeanLab.Teravainen2016

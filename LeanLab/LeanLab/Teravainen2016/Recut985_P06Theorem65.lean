/-
Teräväinen, arXiv:1611.08585v2, pages 23 to 29.
The upper switching estimate is divided into finite switching, linear sifting,
the convolution cut, evaluation of the model sum and error absorption.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.Recut981_P06Theorem65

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
  sorry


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

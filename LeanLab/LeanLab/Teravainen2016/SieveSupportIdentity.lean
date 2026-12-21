/-
Teräväinen, Section 6, page 23, display 6.2.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.MainInputsRestriction
import Mathlib.NumberTheory.SumTwoSquares

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-- Primitive representations multiply when their norms are coprime. -/
theorem primitive_sq_add_sq_mul {m n x y u v : ℤ}
    (hm : m = x ^ 2 + y ^ 2) (hn : n = u ^ 2 + v ^ 2)
    (hxy : IsCoprime x y) (huv : IsCoprime u v) (hmn : IsCoprime m n) :
    ∃ r s : ℤ, m * n = r ^ 2 + s ^ 2 ∧ IsCoprime r s := by
  refine ⟨x * u - y * v, x * v + y * u, ?_, ?_⟩
  · rw [hm, hn]
    ring
  · obtain ⟨a, b, hab⟩ := hxy
    obtain ⟨c, d, hcd⟩ := huv
    obtain ⟨e, f, hef⟩ := hmn
    refine ⟨e * (c * x - d * y) + f * (a * u - b * v),
      e * (c * y + d * x) + f * (a * v + b * u), ?_⟩
    calc
      _ = e * ((c * u + d * v) * (x ^ 2 + y ^ 2)) +
          f * ((a * x + b * y) * (u ^ 2 + v ^ 2)) := by ring
      _ = 1 := by rw [hcd, hab, one_mul, one_mul, ← hm, ← hn, hef]

/-- Every power of a prime that is one modulo four has a primitive
sum of two squares representation. -/
theorem prime_pow_primitive_sq_add_sq {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (k : ℕ) :
    ∃ x y : ℤ, (p : ℤ) ^ k = x ^ 2 + y ^ 2 ∧ IsCoprime x y := by
  cases k with
  | zero => exact ⟨1, 0, by norm_num, ⟨1, 0, by norm_num⟩⟩
  | succ k =>
    have : Fact p.Prime := ⟨hp⟩
    have hp2 : 2 < p := by have := hp.two_le; omega
    obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (by omega : p % 4 ≠ 3)
    have ha0 : 0 < a := by
      by_contra! h
      have hzero : a = 0 := by omega
      have hb : b ^ 2 = p := by simpa [hzero] using hab
      have := (hp.pow_eq_iff.mp hb).2
      omega
    have haP : a < p := by
      by_contra! h
      have hsq : p ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left h _
      nlinarith only [hab, hsq, hp2]
    have hnz : (a : ZMod p) ≠ 0 := by
      intro h
      exact (not_le_of_gt haP) (Nat.le_of_dvd ha0 ((ZMod.natCast_eq_zero_iff a p).mp h))
    have hTwo : (2 : ZMod p) ≠ 0 := by
      intro h
      have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact h)
      exact (not_le_of_gt hp2) (Nat.le_of_dvd (by norm_num) hdiv)
    have hNorm : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = p := by exact_mod_cast hab
    have hMod : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = 0 := by
      simpa only [Nat.cast_add, Nat.cast_pow, ZMod.natCast_self] using
        congrArg (fun n : ℕ => (n : ZMod p)) hab
    have hAux (i : ℕ) : ∃ x y : ℤ, x ^ 2 + y ^ 2 = (p : ℤ) ^ (i + 1) ∧
        (x : ZMod p) ≠ 0 ∧ (a : ZMod p) * y = (b : ZMod p) * x := by
      induction i with
      | zero => exact ⟨a, b, by simpa using hNorm,
          by simpa only [Int.cast_natCast] using hnz, by push_cast; ring⟩
      | succ i ih =>
        obtain ⟨x, y, hxy, hx, hRel⟩ := ih
        refine ⟨a * x - b * y, a * y + b * x, ?_, ?_, ?_⟩
        · calc
            _ = ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) * (x ^ 2 + y ^ 2) := by ring
            _ = _ := by rw [hNorm, hxy, pow_succ' (p : ℤ) (i + 1)]
        · push_cast
          intro hz
          have hProduct : (2 : ZMod p) * (a : ZMod p) ^ 2 * x = 0 := by
            linear_combination (x : ZMod p) * hMod + (a : ZMod p) * hz +
              (b : ZMod p) * hRel
          exact (mul_ne_zero (mul_ne_zero hTwo (pow_ne_zero _ hnz)) hx) hProduct
        · push_cast
          linear_combination (y : ZMod p) * hMod
    obtain ⟨x, y, hxy, hx, _⟩ := hAux k
    refine ⟨x, y, hxy.symm, isCoprime_of_primes (fun r hr hrx hry => ?_)⟩
    have hd : (r : ℤ) ∣ (p : ℤ) ^ (k + 1) := hxy ▸ dvd_add
      (dvd_pow hrx (by decide : 2 ≠ 0)) (dvd_pow hry (by decide : 2 ≠ 0))
    have hd' : r ∣ p ^ (k + 1) := by exact_mod_cast hd
    have hrp := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hd')
    subst r
    exact hx ((ZMod.intCast_zmod_eq_zero_iff_dvd x p).mpr hrx)

/-- A positive integer with all prime factors one modulo four is a
primitive sum of two squares. -/
theorem primitive_sq_add_sq_of_primeFactors_mod_four {n : ℕ} (hn : 0 < n)
    (hFactors : ∀ p ∈ n.primeFactors, p % 4 = 1) :
    ∃ x y : ℤ, (n : ℤ) = x ^ 2 + y ^ 2 ∧ IsCoprime x y := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    by_cases hk : k = 0
    · subst k
      exact ⟨1, 0, by norm_num, ⟨1, 0, by norm_num⟩⟩
    · have hpp : p ∈ (p ^ k).primeFactors := by
        rw [Nat.primeFactors_prime_pow hk hp]
        exact mem_singleton_self p
      simpa only [Nat.cast_pow] using prime_pow_primitive_sq_add_sq hp (hFactors p hpp) k
  | coprime a b ha hb hab iha ihb =>
    obtain ⟨x, y, hxy, hCxy⟩ := iha (by omega) (fun p hp =>
      hFactors p ((Nat.primeFactors_mono (dvd_mul_right _ _) (by omega)) hp))
    obtain ⟨u, v, huv, hCuv⟩ := ihb (by omega) (fun p hp =>
      hFactors p ((Nat.primeFactors_mono (dvd_mul_left _ _) (by omega)) hp))
    rw [Nat.cast_mul]
    exact primitive_sq_add_sq_mul hxy huv hCxy hCuv hab.isCoprime

/-- Amenability fixes the two-adic exponent and makes the three-adic
exponent even. The remaining odd factor is one modulo four. -/
private theorem amenable_predecessor_odd_core {K b n : ℤ} (hAmen : Amenable K b)
    (hPos : 0 < K * n + b - 1) :
    ∃ (j t : ℕ) (v : ℤ), K * n + b - 1 = 2 ^ j * 3 ^ (2 * t) * v ∧
      0 < v ∧ v % 4 = 1 ∧ ¬ (3 : ℤ) ∣ v := by
  obtain ⟨j, t, h, hb, h3, d, hK⟩ := hAmen.2.2.2.2
  let v : ℤ := 12 * d * n + 4 * h + 1
  have hFactor : K * n + b - 1 = 2 ^ j * 3 ^ (2 * t) * v := by
    rw [show K * n + b - 1 = K * n + (b - 1) by ring, hb, hK,
      pow_add (2 : ℤ) j 2, pow_succ (3 : ℤ) (2 * t)]
    dsimp [v]
    ring
  have hv : 0 < v := by
    by_contra! hv
    have h := mul_nonpos_of_nonneg_of_nonpos
      (show (0 : ℤ) ≤ 2 ^ j * 3 ^ (2 * t) by positivity) hv
    rw [← hFactor] at h
    exact (not_lt_of_ge h) hPos
  have hvForm : v = 4 * (3 * d * n + h) + 1 := by dsimp [v]; ring
  refine ⟨j, t, v, hFactor, hv, ?_, ?_⟩
  · rw [hvForm]
    omega
  · intro hd3
    apply h3
    have hPart : (3 : ℤ) ∣ 12 * d * n := ⟨4 * d * n, by ring⟩
    have hDiff : v - 12 * d * n = 4 * h + 1 := by dsimp [v]; ring
    exact hDiff ▸ dvd_sub hd3 hPart

/-- An amenable predecessor is in S precisely when it has no prime
factor above three that is three modulo four. This is the arithmetic
criterion in the proof of display 6.2. -/
theorem amenable_predecessor_mem_SSet_iff {K b n : ℤ} (hAmen : Amenable K b)
    (hPos : 0 < K * n + b - 1) :
    K * n + b - 1 ∈ SSet ↔
      ∀ p : ℕ, p.Prime → p % 4 = 3 → 3 < p → ¬ (p : ℤ) ∣ K * n + b - 1 := by
  refine ⟨fun h p hp hp4 hp3 => sSet_no_sieving_prime h hp hp4 hp3, ?_⟩
  intro hAvoid
  obtain ⟨j, t, v, hFactor, hv, hv4, hvNot3⟩ := amenable_predecessor_odd_core hAmen hPos
  have hvNot2 : ¬ (2 : ℤ) ∣ v := by omega
  let u := v.toNat
  have hu : (u : ℤ) = v := Int.toNat_of_nonneg hv.le
  have huPos : 0 < u := by
    exact_mod_cast (show (0 : ℤ) < (u : ℤ) by rwa [hu])
  have h2u : (2 : ℤ) ∣ (u : ℤ) → False := fun hd => hvNot2 (hu ▸ hd)
  have hFactors (p : ℕ) (hpU : p ∈ u.primeFactors) : p % 4 = 1 := by
    have hp := Nat.prime_of_mem_primeFactors hpU
    have hd : (p : ℤ) ∣ v := by
      rw [← hu]
      exact_mod_cast Nat.dvd_of_mem_primeFactors hpU
    have hp2 : p ≠ 2 := fun he => hvNot2 (by simpa only [he, Nat.cast_ofNat] using hd)
    have hp3 : p ≠ 3 := fun he => hvNot3 (by simpa only [he, Nat.cast_ofNat] using hd)
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    have hpNot3 : p % 4 ≠ 3 := by
      intro hp4
      apply hAvoid p hp hp4 (by have := hp.two_le; omega)
      rw [hFactor]
      exact dvd_mul_of_dvd_right hd _
    omega
  obtain ⟨x, y, hxy, hCop⟩ := primitive_sq_add_sq_of_primeFactors_mod_four huPos hFactors
  rw [hu] at hxy
  have h2Cop : IsCoprime (2 : ℤ) v := by
    rw [← hu]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun hd => h2u (by exact_mod_cast hd))).isCoprime
  obtain ⟨r, s, hrs, hCrs⟩ : ∃ r s : ℤ, (2 : ℤ) ^ (j % 2) * v = r ^ 2 + s ^ 2 ∧ IsCoprime r s := by
    rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with hj | hj
    · simpa only [hj, pow_zero, one_mul] using ⟨x, y, hxy, hCop⟩
    · rw [hj, pow_one]
      exact primitive_sq_add_sq_mul (by norm_num : (2 : ℤ) = 1 ^ 2 + 1 ^ 2)
        hxy ⟨1, 0, by norm_num⟩ hCop h2Cop
  let M : ℤ := 2 ^ (j / 2) * 3 ^ t
  have hTwo : (2 : ℤ) ^ j = ((2 : ℤ) ^ (j / 2)) ^ 2 * 2 ^ (j % 2) := by
    rw [← pow_mul, ← pow_add, show j / 2 * 2 + j % 2 = j by omega]
  have hThree : (3 : ℤ) ^ (2 * t) = ((3 : ℤ) ^ t) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm 2 t]
  refine ⟨M * r, M * s, ?_, j / 2 + t, ?_⟩
  · calc
      K * n + b - 1 = M ^ 2 * ((2 : ℤ) ^ (j % 2) * v) := by
        rw [hFactor, hTwo, hThree]
        dsimp [M]
        ring
      _ = _ := by rw [hrs]; ring
  · obtain ⟨a, c, hac⟩ := hCrs
    have hGcd : (Int.gcd (M * r) (M * s) : ℤ) ∣ M := by
      have h1 := Int.gcd_dvd_left (M * r) (M * s)
      have h2 := Int.gcd_dvd_right (M * r) (M * s)
      have hBezout : a * (M * r) + c * (M * s) = M := by
        calc
          _ = M * (a * r + c * s) := by ring
          _ = _ := by rw [hac, mul_one]
      have hDiv := dvd_add (dvd_mul_of_dvd_right h1 a) (dvd_mul_of_dvd_right h2 c)
      rwa [hBezout] at hDiv
    refine hGcd.trans ?_
    calc
      M ∣ (2 : ℤ) ^ (j / 2 + t) * 3 ^ (j / 2 + t) :=
        mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))
      _ = (6 : ℤ) ^ (j / 2 + t) := by rw [← mul_pow]; norm_num

/-- An integer with only prime factors one modulo four is one modulo four. -/
private theorem mod_four_one_of_primeFactors {n : ℕ} (hn : 0 < n)
    (hFactors : ∀ p ∈ n.primeFactors, p % 4 = 1) : n % 4 = 1 := by
  induction n using induction_on_primes with
  | zero => omega
  | one => decide
  | prime_mul p a hp ih =>
    have ha : 0 < a := Nat.pos_of_mul_pos_left hn
    have hP : p ∈ (p * a).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right p a, hn.ne'⟩
    have hA : a % 4 = 1 := ih ha (fun q hq =>
      hFactors q ((Nat.primeFactors_mono (dvd_mul_left a p) hn.ne') hq))
    rw [Nat.mul_mod, hFactors p hP, hA]

/-- Below the square of the sifting limit, the amenable predecessor is
in S precisely when the primes below the limit leave it unsieved. -/
theorem amenable_predecessor_mem_SSet_iff_sifted {K b n : ℤ} (hAmen : Amenable K b)
    (hPos : 0 < K * n + b - 1) (R : ℝ) (hR : 0 ≤ R)
    (hSize : ((K * n + b - 1 : ℤ) : ℝ) < R ^ 2) :
    K * n + b - 1 ∈ SSet ↔
      ∀ p : ℕ, p.Prime → p % 4 = 3 → 3 < p → (p : ℝ) < R →
        ¬ (p : ℤ) ∣ K * n + b - 1 := by
  rw [amenable_predecessor_mem_SSet_iff hAmen hPos]
  refine ⟨fun h p hp hp4 hp3 _ => h p hp hp4 hp3, ?_⟩
  intro hSift p hp hp4 hp3 hpDiv
  have hpBig : R ≤ (p : ℝ) := le_of_not_gt (fun hpR => hSift p hp hp4 hp3 hpR hpDiv)
  obtain ⟨j, t, v, hFactor, hv, hv4, hNot3⟩ := amenable_predecessor_odd_core hAmen hPos
  have hNot2 : ¬ (2 : ℤ) ∣ v := by omega
  have hpI := (Nat.prime_iff_prime_int.mp hp)
  have hpv : (p : ℤ) ∣ v := by
    rw [hFactor] at hpDiv
    rcases hpI.dvd_mul.mp hpDiv with hbad | hvd
    · rcases hpI.dvd_mul.mp hbad with h2 | h3
      · have hd : p ∣ 2 := by exact_mod_cast hpI.dvd_of_dvd_pow h2
        have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd
        omega
      · have hd : p ∣ 3 := by exact_mod_cast hpI.dvd_of_dvd_pow h3
        have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd
        omega
    · exact hvd
  obtain ⟨r, hr⟩ := hpv
  have hpPos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hrPos : 0 < r := by
    by_contra! hn
    exact (not_lt_of_ge (hr.symm ▸ mul_nonpos_of_nonneg_of_nonpos hpPos.le hn)) hv
  have hrv : r ∣ v := ⟨p, by rw [hr, mul_comm]⟩
  have hvle : v ≤ K * n + b - 1 := by
    rw [hFactor]
    have hPow : (1 : ℤ) ≤ 2 ^ j * 3 ^ (2 * t) := by
      have h2 : (1 : ℤ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      have h3 : (1 : ℤ) ≤ 3 ^ (2 * t) := one_le_pow₀ (by norm_num)
      nlinarith only [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h3), h2, h3]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hPow hv.le
  let m := r.toNat
  have hm : (m : ℤ) = r := Int.toNat_of_nonneg hrPos.le
  have hmPos : 0 < m := by exact_mod_cast (show (0 : ℤ) < (m : ℤ) by rwa [hm])
  have hMFactors (q : ℕ) (hqM : q ∈ m.primeFactors) : q % 4 = 1 := by
    have hq := Nat.prime_of_mem_primeFactors hqM
    have hqR : (q : ℤ) ∣ r := by
      rw [← hm]
      exact_mod_cast Nat.dvd_of_mem_primeFactors hqM
    have hqv := hqR.trans hrv
    have hq2 : q ≠ 2 := fun he => hNot2 (by simpa only [he, Nat.cast_ofNat] using hqv)
    have hq3 : q ≠ 3 := fun he => hNot3 (by simpa only [he, Nat.cast_ofNat] using hqv)
    obtain ⟨l, hl⟩ := hq.odd_of_ne_two hq2
    have hqNot3 : q % 4 ≠ 3 := by
      intro hq4
      have hqBig : R ≤ (q : ℝ) := le_of_not_gt (fun hqR' =>
        hSift q hq hq4 (by have := hq.two_le; omega) hqR' (hqv.trans ⟨2 ^ j * 3 ^ (2 * t), hFactor.trans (mul_comm _ _)⟩))
      have hpq : (p : ℤ) * q ∣ v := by
        rw [hr]
        exact mul_dvd_mul_left _ hqR
      have hpqLe := (Int.le_of_dvd hv hpq).trans hvle
      have hLe : (p : ℝ) * q ≤ ((K * n + b - 1 : ℤ) : ℝ) := by exact_mod_cast hpqLe
      have hR2 : R ^ 2 ≤ (p : ℝ) * q := by
        simpa only [pow_two] using mul_le_mul hpBig hqBig hR (Nat.cast_nonneg p)
      exact (not_le_of_gt hSize) (hR2.trans hLe)
    omega
  have hm4 : m % 4 = 1 := mod_four_one_of_primeFactors hmPos hMFactors
  have hr4 : r % 4 = 1 := by omega
  rw [hr, Int.mul_emod, hr4, mul_one] at hv4
  omega

/-- Display 6.2 on the dyadic interval. The weighted sum of Good prime
values equals the weighted sum left by the stated sifting limit. -/
theorem good_weighted_sieve_identity {K b : ℤ} (hAmen : Amenable K b) (hb : 0 ≤ b)
    (hbK : b < K) {N : ℕ} (hN : 2 ≤ N) (w : ℕ → ℝ) :
    (∑ n ∈ (Ico N (2 * N)).filter (fun n : ℕ => Good (K * n + b)), w n) =
      ∑ n ∈ (Ico N (2 * N)).filter (fun n : ℕ =>
        0 < K * n + b ∧ (K * n + b).toNat.Prime ∧
          ∀ p : ℕ, p.Prime → p % 4 = 3 → 3 < p →
            (p : ℝ) < Real.sqrt (3 * (K : ℝ) * N) → ¬ (p : ℤ) ∣ K * n + b - 1), w n := by
  classical
  congr 1
  ext n
  simp only [mem_filter]
  constructor <;> rintro ⟨hn, h⟩
  all_goals
    obtain ⟨hnL, hnR⟩ := mem_Ico.mp hn
    have hK := hAmen.1
    have hnI : (2 : ℤ) ≤ n := by exact_mod_cast (hN.trans hnL)
    have hnR' : (n : ℤ) ≤ 2 * (N : ℤ) := by exact_mod_cast hnR.le
    have hNI : (2 : ℤ) ≤ N := by exact_mod_cast hN
    have hPos : 0 < K * (n : ℤ) + b - 1 := by
      nlinarith only [hK, hb, mul_le_mul_of_nonneg_left hnI (show 0 ≤ K by omega)]
    have hUpper : K * (n : ℤ) + b - 1 < 3 * K * (N : ℤ) := by
      nlinarith only [hbK, mul_le_mul_of_nonneg_left hnR' (show 0 ≤ K by omega),
        mul_le_mul_of_nonneg_left hNI (show 0 ≤ K by omega), hK]
    have hSize : ((K * (n : ℤ) + b - 1 : ℤ) : ℝ) < (Real.sqrt (3 * (K : ℝ) * N)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      exact_mod_cast hUpper
    have hIff := amenable_predecessor_mem_SSet_iff_sifted hAmen hPos _
      (Real.sqrt_nonneg _) hSize
    exact ⟨hn, h.1, h.2.1, by
      first | exact hIff.mp h.2.2 | exact hIff.mpr h.2.2⟩

#print axioms primitive_sq_add_sq_mul
#print axioms prime_pow_primitive_sq_add_sq
#print axioms primitive_sq_add_sq_of_primeFactors_mod_four
#print axioms amenable_predecessor_odd_core
#print axioms amenable_predecessor_mem_SSet_iff
#print axioms mod_four_one_of_primeFactors
#print axioms amenable_predecessor_mem_SSet_iff_sifted
#print axioms good_weighted_sieve_identity

end LeanLab.Teravainen2016

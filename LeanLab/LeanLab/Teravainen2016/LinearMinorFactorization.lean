/-
Teräväinen, arXiv:1611.08585v2, Section 10.5, page 43.
Finite convolution expansion in the prime sum.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.P06LinearMinor
import LeanLab.Teravainen2016.LinearFactorization
import LeanLab.Teravainen2016.TypeIISelection
import LeanLab.HeathBrown1985.Elementary

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016.P06

/-- Expand the convolution in the linear minor arc prime sum and collect by the two factors. -/
theorem linArcPrime_eq_factor_sum (K b : ℤ) (X d : ℕ) (σ : ℝ)
    (u g a c : ℕ → ℂ)
    (hg : ∀ ℓ : ℕ, g ℓ = ∑ km ∈ (Nat.divisorsAntidiagonal ℓ).filter
      (fun km : ℕ × ℕ =>
        (X : ℝ) ^ (1 / σ) ≤ km.1 ∧ (km.1 : ℝ) ≤ (X : ℝ) ^ (1 - 1 / σ)),
      a km.1 * c km.2) :
    linArcPrime K b X u g d =
      ∑ km ∈ ((Icc 1 ⌊(X : ℝ) ^ ((9 : ℝ) / 10)⌋₊) ×ˢ
        (Icc 1 ⌊(X : ℝ) ^ ((9 : ℝ) / 10)⌋₊)).filter
        (fun km : ℕ × ℕ => km.1 * km.2 ∈ linArcScales K b X d ∧
          (X : ℝ) ^ (1 / σ) ≤ km.1 ∧ (km.1 : ℝ) ≤ (X : ℝ) ^ (1 - 1 / σ)),
        (a km.1 * c km.2) *
          ∑ n ∈ linArcPrimeIndices K b X (km.1 * km.2) d, u n := by
  let H := ⌊(X : ℝ) ^ ((9 : ℝ) / 10)⌋₊
  let P (km : ℕ × ℕ) := km.1 * km.2
  let good (km : ℕ × ℕ) :=
    (X : ℝ) ^ (1 / σ) ≤ km.1 ∧ (km.1 : ℝ) ≤ (X : ℝ) ^ (1 - 1 / σ)
  let S := ((Icc 1 H) ×ˢ (Icc 1 H)).filter
    (fun km => P km ∈ linArcScales K b X d ∧ good km)
  let F (ℓ : ℕ) := ∑ n ∈ linArcPrimeIndices K b X ℓ d, u n
  have hS : ∀ km ∈ S, P km ∈ linArcScales K b X d :=
    fun km hkm => (mem_filter.mp hkm).2.1
  change (∑ ℓ ∈ linArcScales K b X d, g ℓ * F ℓ) =
    ∑ km ∈ S, (a km.1 * c km.2) * F (P km)
  rw [← sum_fiberwise_of_maps_to hS]
  apply sum_congr rfl
  intro ℓ hℓ
  have hlo : 1 ≤ ℓ := (mem_Icc.mp (mem_filter.mp hℓ).1).1
  have hhi : ℓ ≤ H := (mem_Icc.mp (mem_filter.mp hℓ).1).2
  have hfiber : S.filter (fun km => P km = ℓ) =
      (Nat.divisorsAntidiagonal ℓ).filter good := by
    ext km
    simp only [S, P, mem_filter, mem_product, mem_Icc,
      Nat.mem_divisorsAntidiagonal]
    constructor
    · rintro ⟨⟨_, _, hg⟩, hp⟩
      exact ⟨⟨hp, by omega⟩, hg⟩
    · rintro ⟨⟨hp, _⟩, hg⟩
      have hprod : 0 < km.1 * km.2 := by simpa only [hp] using (by omega : 0 < ℓ)
      have hfirst := Nat.pos_of_mul_pos_right hprod
      have hsecond := Nat.pos_of_mul_pos_left hprod
      have hfirst_le : km.1 ≤ ℓ :=
        Nat.le_of_dvd (by omega) ⟨km.2, hp.symm⟩
      have hsecond_le : km.2 ≤ ℓ :=
        Nat.le_of_dvd (by omega) ⟨km.1, by simpa [Nat.mul_comm] using hp.symm⟩
      exact ⟨⟨⟨⟨hfirst, hfirst_le.trans hhi⟩, ⟨hsecond, hsecond_le.trans hhi⟩⟩,
        (by simpa only [hp] using hℓ), hg⟩, hp⟩
  rw [hg ℓ, sum_mul, hfiber]
  apply sum_congr rfl
  intro km hkm
  rw [show P km = ℓ from
    (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hkm).1).1]

/-- The two scale filters follow from the prime product and sieve congruence
when the convolution index is below the lower endpoint of the summation window. -/
theorem linArcScales_mem_of_prime_product {K b : ℤ} {X d ℓ n p : ℕ}
    (hK : 0 < K) (hb : 1 ≤ b) (hX : X ≤ n) (hℓX : ℓ < X)
    (hℓ : ℓ ∈ Icc 1 ⌊(X : ℝ) ^ ((9 : ℝ) / 10)⌋₊)
    (hp : p.Prime) (hprod : K * (n : ℤ) + b = (ℓ : ℤ) * p + 1)
    (hd : (d : ℤ) ∣ K * (n : ℤ) + b) :
    ℓ ∈ linArcScales K b X d := by
  have hℓn : (ℓ : ℤ) < n := by exact_mod_cast hℓX.trans_le hX
  have hℓ0 : (0 : ℤ) ≤ ℓ := by positivity
  have hKp : K < (p : ℤ) := by
    by_contra! hle
    have hleft := mul_le_mul_of_nonneg_left hle hℓ0
    have hright := mul_lt_mul_of_pos_left hℓn hK
    linarith only [hprod, hb, hleft, hright, mul_comm (ℓ : ℤ) K]
  have hKabs : (K.natAbs : ℤ) = K := Int.natAbs_of_nonneg hK.le
  have hpcop : p.Coprime K.natAbs := hp.coprime_iff_not_dvd.mpr <|
    Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hK.ne') (by
      exact_mod_cast (show (K.natAbs : ℤ) < (p : ℤ) by rwa [hKabs]))
  have hg : Int.gcd (ℓ : ℤ) K = Int.gcd (b - 1) K := by
    have he : (b - 1) + K * (n : ℤ) = (ℓ : ℤ) * p := by linarith
    rw [← Int.gcd_add_mul_left_left K (b - 1) (n : ℤ), he]
    simp only [Int.gcd, Int.natAbs_mul, Int.natAbs_natCast]
    exact (hpcop.gcd_mul_right_cancel ℓ).symm
  have hcop : IsCoprime (ℓ : ℤ) (d : ℤ) := by
    obtain ⟨r, hr⟩ := hd
    exact ⟨-(p : ℤ), r, by linear_combination hprod - hr⟩
  exact mem_filter.mpr ⟨hℓ, hg, by
    rwa [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast] at hcop⟩

/-- Specialize the upper linear sieve factorization to the level of the minor prime leaf. -/
theorem linSupport_minor_factorization {x ε D : ℝ} {d : ℕ}
    (hx : 1 ≤ x) (hε : 0 < ε) (hε' : ε ≤ 1 / 10)
    (hD : x ^ ((1 : ℝ) / 5) ≤ D) (hD' : D ≤ x ^ (1 / 2 - 10 * ε))
    (hd : LinSupport (x ^ (1 / 2 - 10 * ε)) (x ^ ((1 : ℝ) / 5)) d) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ d = a * b ∧ (a : ℝ) ≤ D ∧
      (a : ℝ) * b ^ 2 ≤ x ^ (1 - 2 * (10 * ε) ^ 2) / D ∧
      (x ^ ((1 : ℝ) / 10) ≤ a ∨ b = 1) := by
  obtain ⟨_, ps, hprod, hord, hprime, hprefix⟩ := hd
  have hodd (k : ℕ) (hk : 2 * k < ps.length) :
      ((ps.take (2 * k)).prod : ℝ) * ((ps[2 * k] : ℕ) : ℝ) ^ 3 ≤
        x ^ (1 / 2 - 10 * ε) := by
    have h := hprefix (k + 1) (by omega) (by omega)
    simpa only [show 2 * (k + 1) - 2 = 2 * k by omega,
      List.getD, getElem?_pos ps (2 * k) hk, Option.getD_some] using h
  obtain ⟨a, b, ha, hb, hab, haD, hbound, hlarge⟩ :=
    upper_linear_factorization x 0 (10 * ε) D hx (by norm_num) (by norm_num)
      (by positivity) (by linarith) hD (by simpa using hD') ps hord
      (fun p hp => (hprime p hp).1) (by simpa using hodd)
  exact ⟨a, b, ha, hb, hprod.symm.trans hab, haD, by simpa using hbound, hlarge⟩

/-- The coefficient obtained by grouping the second convolution factor with a prime
has at most one additional logarithm of growth. This bound also holds after truncation. -/
theorem norm_prime_cofactor_sum_le {r : ℕ} (hr : 0 < r) (S : Finset ℕ)
    (hS : S ⊆ r.primeFactors) (c : ℕ → ℂ)
    (hc : ∀ m : ℕ, ‖c m‖ ≤ ((Nat.divisors m).card : ℝ) ^ 2 * Real.log m) :
    ‖∑ p ∈ S, c (r / p)‖ ≤
      ((Nat.divisors r).card : ℝ) ^ 2 * Real.log r ^ 2 / Real.log 2 := by
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpoint (p : ℕ) (hp : p ∈ S) :
      ‖c (r / p)‖ ≤ ((Nat.divisors r).card : ℝ) ^ 2 * Real.log r := by
    have hpd : p ∣ r := Nat.dvd_of_mem_primeFactors (hS hp)
    have hp0 : 0 < p := (Nat.prime_of_mem_primeFactors (hS hp)).pos
    have hquot : 0 < r / p := Nat.div_pos (Nat.le_of_dvd hr hpd) hp0
    have hd : r / p ∣ r := ⟨p, (Nat.div_mul_cancel hpd).symm⟩
    have hcard : ((Nat.divisors (r / p)).card : ℝ) ≤ (Nat.divisors r).card := by
      exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hr.ne' hd)
    have hlog : Real.log (r / p : ℕ) ≤ Real.log r :=
      Real.log_le_log (by exact_mod_cast hquot) (by exact_mod_cast Nat.div_le_self r p)
    exact (hc _).trans <| mul_le_mul (pow_le_pow_left₀ (by positivity) hcard 2)
      hlog (Real.log_nonneg (by exact_mod_cast hquot)) (by positivity)
  have hcard : (S.card : ℝ) ≤ Real.log r / Real.log 2 :=
    (by exact_mod_cast card_le_card hS : (S.card : ℝ) ≤ r.primeFactors.card).trans
      ((le_div_iff₀ hlog₂).mpr (LeanLab.HeathBrown1985.card_primeFactors_mul_log_two_le r hr))
  calc
    _ ≤ ∑ p ∈ S, ‖c (r / p)‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ S, ((Nat.divisors r).card : ℝ) ^ 2 * Real.log r :=
      sum_le_sum hpoint
    _ = (S.card : ℝ) * (((Nat.divisors r).card : ℝ) ^ 2 * Real.log r) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ (Real.log r / Real.log 2) * (((Nat.divisors r).card : ℝ) ^ 2 * Real.log r) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

/-- The two choices of intermediate level on page 44 give the size
bounds needed before estimating the linear minor arc Type II sums. -/
theorem linSupport_minor_typeII_sizes {x ε M : ℝ} {d : ℕ}
    (hx : 1 ≤ x) (hε : 0 < ε) (hε' : ε ≤ 1 / 80)
    (hMlo : x ^ ((1 : ℝ) / 2) ≤ M) (hMhi : M ≤ x ^ ((3 : ℝ) / 4))
    (hd : LinSupport (x ^ (1 / 2 - 10 * ε)) (x ^ ((1 : ℝ) / 5)) d) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ d = a * b ∧
      (a : ℝ) ≤ x ^ (1 - ε ^ 2) / M ∧
      (a : ℝ) * b ^ 2 ≤ M * x ^ (-ε ^ 2) ∧
      (x ^ ((1 : ℝ) / 10) ≤ a ∨ b = 1) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hM : 0 < M := (Real.rpow_pos_of_pos hx0 _).trans_le hMlo
  have heθ : (0 : ℝ) ≤ 1 / 80 - ε := sub_nonneg.mpr hε'
  by_cases hcut : x ^ (1 - (1 / 2 - 10 * ε) - ε ^ 2) ≤ M
  · obtain ⟨hDhi, hDlo, _⟩ := typeII_case_one_cutoff_bounds
      (θ := 0) (ρ := 1 / 2 - 10 * ε) hx hM heθ hε.le (by linarith)
      (by simpa using hcut)
    have hDlo' : x ^ ((1 : ℝ) / 5) ≤ x ^ (1 - ε ^ 2) / M := by
      simpa using hDlo hMhi
    have hDhi' : x ^ (1 - ε ^ 2) / M ≤ x ^ (1 / 2 - 10 * ε) := by
      simpa using hDhi
    obtain ⟨a, b, ha, hb, hab, hsize, henergy, hlarge⟩ :=
      linSupport_minor_factorization hx hε (by linarith) hDlo' hDhi' hd
    refine ⟨a, b, ha, hb, hab, hsize, henergy.trans ?_, hlarge⟩
    calc
      _ ≤ x ^ (1 - 2 * ε ^ 2) / (x ^ (1 - ε ^ 2) / M) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hx (by nlinarith [sq_nonneg ε])
      _ = M * x ^ (-ε ^ 2) := by
        rw [div_div_eq_mul_div, mul_comm _ M, mul_div_assoc, ← Real.rpow_sub hx0]
        congr 2
        ring
  · have hdpos : 0 < d := by
      obtain ⟨_, ps, heq, _, hp, _⟩ := hd
      rw [← heq]
      exact List.prod_pos (fun p hp' => (hp p hp').1.pos)
    have hρupper : (1 / 2 - 10 * ε : ℝ) ≤ 1 / 2 - 2 * 0 - ε ^ 2 := by
      nlinarith [mul_nonneg hε.le (show 0 ≤ 10 - ε by linarith)]
    have hsmall := typeII_case_three_conditions (θ := 0) (ρ := 1 / 2 - 10 * ε)
      hx heθ (by linarith) hρupper hMlo (by simpa using (le_of_lt (lt_of_not_ge hcut)))
    have hA : x ^ (1 / 2 - 10 * ε) ≤ x ^ (1 - ε ^ 2) / M := by
      simpa using hsmall.1
    have hB : x ^ (1 / 2 - 10 * ε) ≤ M * x ^ (-ε ^ 2) := by
      simpa using hsmall.2.1
    exact ⟨d, 1, hdpos, by decide, by simp, hd.1.trans hA,
      by simpa using hd.1.trans hB, Or.inr rfl⟩

/-- Regroup the second factor times a prime by its product. An arbitrary
pair restriction retains the cutoff on the original convolution factors. -/
theorem prime_cofactor_sum_eq (r : ℕ) (P : ℕ × ℕ → Prop) (c : ℕ → ℂ) :
    (∑ mp ∈ r.divisorsAntidiagonal.filter (fun mp => mp.2.Prime ∧ P mp), c mp.1) =
      ∑ p ∈ r.primeFactors.filter (fun p => P (r / p, p)), c (r / p) := by
  let f : ℕ ↪ ℕ × ℕ :=
    ⟨fun p => (r / p, p), fun _ _ he => congrArg Prod.snd he⟩
  have hf (p : ℕ) : f p = (r / p, p) := rfl
  have hmap : r.divisorsAntidiagonal.filter (fun mp => mp.2.Prime ∧ P mp) =
      (r.primeFactors.filter (fun p => P (r / p, p))).map f := by
    ext mp
    simp only [mem_filter, mem_map, Nat.mem_divisorsAntidiagonal, Nat.mem_primeFactors, hf]
    constructor
    · rintro ⟨⟨hr, hr0⟩, hp, hP⟩
      have hq : r / mp.2 = mp.1 := by rw [← hr, Nat.mul_div_cancel _ hp.pos]
      have he : (r / mp.2, mp.2) = mp := Prod.ext hq rfl
      exact ⟨mp.2, ⟨⟨hp, ⟨mp.1, by simpa [Nat.mul_comm] using hr.symm⟩, hr0⟩,
        he.symm ▸ hP⟩, he⟩
    · rintro ⟨p, ⟨⟨hp, hpd, hr0⟩, hP⟩, rfl⟩
      exact ⟨⟨Nat.div_mul_cancel hpd, hr0⟩, hp, hP⟩
  rw [hmap, sum_map]
  simp only [hf]

#print axioms linArcPrime_eq_factor_sum
#print axioms linArcScales_mem_of_prime_product
#print axioms linSupport_minor_factorization
#print axioms norm_prime_cofactor_sum_le
#print axioms linSupport_minor_typeII_sizes
#print axioms prime_cofactor_sum_eq

end LeanLab.Teravainen2016.P06

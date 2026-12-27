/-
Teräväinen, arXiv:1611.08585v2, Section 10.5, pages 43 to 44.
The convolution prime sum and the reciprocal-logarithm model are estimated separately.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.P06Hypotheses

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016
namespace P06

/-- The prime convolution part of display 10.2. -/
noncomputable def linArcPrime (K b : ℤ) (X : ℕ) (u g : ℕ → ℂ) (d : ℕ) : ℂ :=
  ∑ ℓ ∈ linArcScales K b X d, g ℓ * ∑ n ∈ linArcPrimeIndices K b X ℓ d, u n

/-- The reciprocal-logarithm part of display 10.2. -/
noncomputable def linArcModel (K b : ℤ) (X : ℕ) (u g : ℕ → ℂ) (d : ℕ) : ℂ :=
  ∑ ℓ ∈ linArcScales K b X d, g ℓ * (linArcModelCoeff K b d *
    ∑ n ∈ win X, u n / linArcDenominator K ℓ n)

/-- Separate the prime and model contributions in the linear discrepancy of Hypothesis 6.4. -/
theorem discLin_eq_prime_sub_model (K b : ℤ) (X : ℕ) (u g : ℕ → ℂ) (d : ℕ) :
    discLin K b X u g d = linArcPrime K b X u g d - linArcModel K b X u g d := by
  unfold discLin linArcPrime linArcModel linArcScales linArcPrimeIndices linArcModelCoeff
    linArcDenominator brLin
  simp_rw [mul_sub, sum_sub_distrib]

/-- Private transplant of `antitone_weighted_additive_sum_le` from MajorArcSummation
(the module is outside this file's import closure). -/
private theorem antitone_weighted_additive_sum_le_k7q2 (α : ℝ) (hα : 0 < distInt α)
    (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) (hmono : Antitone g) (N : ℕ) :
    ‖∑ n ∈ range N, (g n : ℂ) * eC (α * n)‖ ≤ g 0 / (2 * distInt α) := by
  let z := eC α
  let A (k : ℕ) := ∑ n ∈ range k, z ^ n
  let B := 1 / (2 * distInt α)
  have hB : 0 ≤ B := by positivity
  have hgeom (k : ℕ) : ‖A k‖ ≤ B := by
    by_cases hk : k = 0
    · simpa [A, hk] using hB
    have hkpos : 1 ≤ k := by omega
    have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
    have hz : 4 * distInt α ≤ ‖z - 1‖ := by
      change _ ≤ ‖eC α - 1‖
      rw [← eC_sub_int α (round α)]
      exact GT42SmallSet1122d.gt42d_four_le_norm_eC_sub_one (abs_sub_round α)
    have hb := GT42SmallSet1122d.gt42d_geom_norm_le k hkpos z (eC_norm α)
      (distInt α) hα.le hz
    refine hb.trans ?_
    have hd : 0 < 2 * (k : ℝ) * distInt α := by positivity
    have he : (k : ℝ) / (2 * (k : ℝ) * distInt α) = B := by dsimp [B]; field_simp
    rw [← he]
    exact div_le_div_of_nonneg_left hkR.le hd (le_max_right _ _)
  have he (n : ℕ) : eC (α * n) = z ^ n := by
    rw [mul_comm]
    exact efs_eC_nat_mul n α
  have hparts := Finset.sum_range_by_parts (fun i => (g i : ℂ)) (fun i => z ^ i) N
  simp only [smul_eq_mul] at hparts
  simp_rw [he]
  rw [hparts]
  change ‖(g (N - 1) : ℂ) * A N -
    ∑ i ∈ range (N - 1), ((g (i + 1) : ℂ) - g i) * A (i + 1)‖ ≤ _
  have htel (k : ℕ) : (∑ i ∈ range k, (g i - g (i + 1))) = g 0 - g k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; ring
  calc
    _ ≤ ‖(g (N - 1) : ℂ) * A N‖ +
        ∑ i ∈ range (N - 1), ‖((g (i + 1) : ℂ) - g i) * A (i + 1)‖ :=
      (norm_sub_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
    _ ≤ g (N - 1) * B + ∑ i ∈ range (N - 1), (g i - g (i + 1)) * B := by
      apply add_le_add
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg _)]
        exact mul_le_mul_of_nonneg_left (hgeom _) (hg _)
      · refine sum_le_sum (fun i _ => ?_)
        have hgi : g (i + 1) ≤ g i := hmono (Nat.le_succ i)
        rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr hgi), neg_sub]
        exact mul_le_mul_of_nonneg_left (hgeom _) (sub_nonneg.mpr hgi)
    _ = _ := by
      rw [← sum_mul, htel]
      dsimp [B]
      ring

/-- Private transplant of `convType_support_and_bound` from P06LinearMajor
(the module is outside this file's import closure). -/
private theorem convType_support_and_bound_k7q2 {X : ℕ} {σ : ℝ} {g : ℕ → ℂ}
    (hg : ConvType X σ g) :
    (∀ ℓ : ℕ, (ℓ : ℝ) < (X : ℝ) ^ (1 / σ) → g ℓ = 0) ∧
      ∀ ℓ : ℕ, ‖g ℓ‖ ≤ ((Nat.divisors ℓ).card : ℝ) ^ 5 * Real.log ℓ ^ 2 := by
  obtain ⟨a, b, ha, hb, hRep⟩ := hg
  constructor
  · intro ℓ hℓ
    rw [hRep]
    apply sum_eq_zero
    intro km hkm
    obtain ⟨hpair, hlo, _⟩ := mem_filter.mp hkm
    obtain ⟨hprod, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hpair
    have hdiv : km.1 ∣ ℓ := ⟨km.2, hprod.symm⟩
    have hle : km.1 ≤ ℓ := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdiv
    exact (not_lt_of_ge (hlo.trans (by exact_mod_cast hle)) hℓ).elim
  · intro ℓ
    let T := (Nat.divisorsAntidiagonal ℓ).filter (fun km : ℕ × ℕ =>
      (X : ℝ) ^ (1 / σ) ≤ km.1 ∧ (km.1 : ℝ) ≤ (X : ℝ) ^ (1 - 1 / σ))
    let D : ℝ := (Nat.divisors ℓ).card
    let L : ℝ := D ^ 2 * Real.log ℓ
    have hCoeff (f : ℕ → ℂ)
        (hf : ∀ k, ‖f k‖ ≤ ((Nat.divisors k).card : ℝ) ^ 2 * Real.log k)
        {k : ℕ} (hk : k ∣ ℓ) (hℓ : ℓ ≠ 0) : ‖f k‖ ≤ L := by
      have hkpos := Nat.pos_of_dvd_of_pos hk (Nat.pos_of_ne_zero hℓ)
      have hCard : ((Nat.divisors k).card : ℝ) ≤ D := by
        dsimp only [D]
        exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hℓ hk)
      have hLog : Real.log k ≤ Real.log ℓ := Real.log_le_log
        (by exact_mod_cast hkpos) (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hℓ) hk)
      apply (hf k).trans
      exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hCard _) hLog
        (Real.log_nonneg (by exact_mod_cast hkpos)) (sq_nonneg D)
    have hPoint (km : ℕ × ℕ) (hkm : km ∈ T) : ‖a km.1 * b km.2‖ ≤ L ^ 2 := by
      obtain ⟨hprod, hne⟩ := Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hkm).1
      have h₁ : km.1 ∣ ℓ := ⟨km.2, hprod.symm⟩
      have h₂ : km.2 ∣ ℓ := ⟨km.1, by rw [mul_comm]; exact hprod.symm⟩
      rw [norm_mul, pow_two]
      exact mul_le_mul (hCoeff a ha h₁ hne) (hCoeff b hb h₂ hne) (norm_nonneg _)
        ((norm_nonneg _).trans (hCoeff a ha h₁ hne))
    have hCard : (T.card : ℝ) ≤ D := by
      have h : T.card ≤ (Nat.divisorsAntidiagonal ℓ).card :=
        card_le_card fun km hkm => (mem_filter.mp hkm).1
      rw [← Nat.map_div_right_divisors, card_map] at h
      dsimp only [D]
      exact_mod_cast h
    calc
      ‖g ℓ‖ = ‖∑ km ∈ T, a km.1 * b km.2‖ := by rw [hRep]
      _ ≤ ∑ km ∈ T, ‖a km.1 * b km.2‖ := norm_sum_le _ _
      _ ≤ ∑ _km ∈ T, L ^ 2 := sum_le_sum hPoint
      _ = (T.card : ℝ) * L ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ D * L ^ 2 := mul_le_mul_of_nonneg_right hCard (sq_nonneg _)
      _ = _ := by dsimp only [L, D]; ring

/-- `n ≤ φ(n) τ(n)` for every `n` (with `τ(n) = #divisors n`). -/
private theorem totient_mul_card_divisors_ge_k7q2 :
    ∀ n : ℕ, n ≤ Nat.totient n * (Nat.divisors n).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n = 0
    · subst n; simp
    by_cases hn1 : n = 1
    · subst n; simp
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
    have hp2 : 2 ≤ p := hp.two_le
    let m := n / p
    have hmul : p * m = n := Nat.mul_div_cancel' hpn
    have hm_pos : 0 < m := by
      have : 0 < n := Nat.pos_of_ne_zero hn0
      exact Nat.div_pos (Nat.le_of_dvd this hpn) hp.pos
    have hm_lt : m < n := by
      have h2 : m < p * m := by
        calc m = 1 * m := (one_mul m).symm
          _ < p * m := Nat.mul_lt_mul_of_pos_right hp.one_lt hm_pos
      simpa [hmul] using h2
    have hM : m ≤ Nat.totient m * (Nat.divisors m).card := ih m hm_lt
    by_cases hpm : p ∣ m
    · have htot : Nat.totient n = p * Nat.totient m := by
        rw [← hmul]
        exact Nat.totient_mul_of_prime_of_dvd hp hpm
      have hdiv : m ∣ n := by
        refine ⟨p, ?_⟩
        rw [mul_comm, hmul]
      have hsub : Nat.divisors m ⊆ Nat.divisors n :=
        Nat.divisors_subset_of_dvd hn0 hdiv
      have hcard : (Nat.divisors m).card ≤ (Nat.divisors n).card := card_le_card hsub
      calc n = p * m := hmul.symm
        _ ≤ p * (Nat.totient m * (Nat.divisors m).card) := Nat.mul_le_mul_left p hM
        _ = (p * Nat.totient m) * (Nat.divisors m).card := by ring
        _ = Nat.totient n * (Nat.divisors m).card := by rw [htot]
        _ ≤ Nat.totient n * (Nat.divisors n).card := Nat.mul_le_mul_left _ hcard
    · have hcop : p.Coprime m := (hp.coprime_iff_not_dvd).mpr hpm
      have htot : Nat.totient n = (p - 1) * Nat.totient m := by
        rw [← hmul]
        exact Nat.totient_mul_of_prime_of_not_dvd hp hpm
      have htaumul : (Nat.divisors n).card =
          (Nat.divisors p).card * (Nat.divisors m).card := by
        rw [← hmul]
        exact hcop.card_divisors_mul
      have hcardp : (Nat.divisors p).card = 2 := by
        rw [hp.divisors, Finset.card_pair_eq_two_iff]
        exact hp.ne_one.symm
      have hpm_le : p ≤ 2 * (p - 1) := by omega
      calc n = p * m := hmul.symm
        _ ≤ (2 * (p - 1)) * m := Nat.mul_le_mul_right m hpm_le
        _ ≤ (2 * (p - 1)) * (Nat.totient m * (Nat.divisors m).card) :=
            Nat.mul_le_mul_left _ hM
        _ = ((p - 1) * Nat.totient m) * (2 * (Nat.divisors m).card) := by ring
        _ = Nat.totient n * (Nat.divisors n).card := by
            rw [htot, htaumul, hcardp]

/-- Pointwise form of the totient divisor bound. -/
private theorem inv_totient_le_card_divisors_div_k7q2 (n : ℕ) :
    (1 : ℝ) / (Nat.totient n : ℝ) ≤
      ((Nat.divisors n).card : ℝ) / (n : ℝ) := by
  by_cases hn : n = 0
  · subst n; simp
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hnat := totient_mul_card_divisors_ge_k7q2 n
  have hR : (n : ℝ) ≤ (Nat.totient n : ℝ) * ((Nat.divisors n).card : ℝ) := by
    exact_mod_cast hnat
  have hphi : (0 : ℝ) < (Nat.totient n : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hnpos
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  rw [div_le_div_iff₀ hphi hnR]
  nlinarith [hR]

/-- A weighted divisor sum bound, using an arithmetic-function convolution. -/
private theorem sum_tau_div_le_k7q2 (D : ℕ) :
    ∑ n ∈ Finset.Ioc 0 D, ((Nat.divisors n).card : ℝ) / (n : ℝ)
      ≤ (1 + Real.log D) ^ 2 := by
  let F : ArithmeticFunction ℝ :=
    ⟨fun n => if n = 0 then 0 else 1 / (n : ℝ), by simp⟩
  have hF0 : F 0 = 0 := rfl
  have hFn (n : ℕ) (hn : n ≠ 0) : F n = 1 / (n : ℝ) := by
    dsimp only [F]
    simp [hn]
  have hFF (n : ℕ) (hn : 0 < n) :
      (F * F) n = ((Nat.divisors n).card : ℝ) / (n : ℝ) := by
    rw [ArithmeticFunction.mul_apply]
    have hterm : ∀ x ∈ Nat.divisorsAntidiagonal n, F x.1 * F x.2 = (1 : ℝ) / (n : ℝ) := by
      intro x hx
      obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
      have hx1 : x.1 ≠ 0 := by
        intro h0
        have : n = 0 := by rw [← hprod, h0, zero_mul]
        omega
      have hx2 : x.2 ≠ 0 := by
        intro h0
        have : n = 0 := by rw [← hprod, h0, mul_zero]
        omega
      rw [hFn x.1 hx1, hFn x.2 hx2]
      have hcast : (n : ℝ) = (x.1 : ℝ) * (x.2 : ℝ) := by
        exact_mod_cast hprod.symm
      rw [one_div, one_div, one_div, hcast, mul_inv]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    rw [one_div, div_eq_mul_inv]
    congr 1
    rw [← Nat.map_div_right_divisors, Finset.card_map]
  have hsum_eq : ∑ n ∈ Finset.Ioc 0 D, ((Nat.divisors n).card : ℝ) / (n : ℝ)
      = ∑ n ∈ Finset.Ioc 0 D, (F * F) n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hFF n (Finset.mem_Ioc.mp hn).1]
  let S : ℝ := ∑ n ∈ Finset.Ioc 0 D, F n
  have hFnonneg : ∀ m : ℕ, 0 ≤ F m := by
    intro m
    by_cases hm : m = 0
    · simp [F, hm]
    · rw [hFn m hm]
      positivity
  have hSge : ∑ n ∈ Finset.Ioc 0 D, F n = S := rfl
  -- bound the convolution sum by S squared
  have hconv_le : ∑ n ∈ Finset.Ioc 0 D, (F * F) n ≤ S ^ 2 := by
    rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum F F D]
    have hinner : ∀ n ∈ Finset.Ioc 0 D,
        ∑ m ∈ Finset.Ioc 0 (D / n), F m ≤ S := by
      intro n hn
      have hsub : Finset.Ioc 0 (D / n) ⊆ Finset.Ioc 0 D := by
        intro m hm
        simp only [Finset.mem_Ioc] at hm ⊢
        exact ⟨hm.1, hm.2.trans (Nat.div_le_self D n)⟩
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hFnonneg m)
    calc
      ∑ n ∈ Finset.Ioc 0 D, F n * ∑ m ∈ Finset.Ioc 0 (D / n), F m
          ≤ ∑ n ∈ Finset.Ioc 0 D, F n * S := by
            refine Finset.sum_le_sum fun n hn => ?_
            exact mul_le_mul_of_nonneg_left (hinner n hn) (hFnonneg n)
      _ = S * S := by
            rw [← Finset.sum_mul]
      _ = S ^ 2 := by ring
  -- evaluate S as a harmonic sum
  have hS_eq : S = ∑ n ∈ Finset.Ioc 0 D, (1 : ℝ) / (n : ℝ) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnpos : n ≠ 0 := (Finset.mem_Ioc.mp hn).1.ne'
    exact hFn n hnpos
  have hIoc : (Finset.Ioc 0 D : Finset ℕ) = Finset.Icc 1 D := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have hharmonic : ∑ n ∈ Finset.Ioc 0 D, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log D := by
    rw [hIoc]
    have hh := harmonic_le_one_add_log D
    have hcast : ((harmonic D : ℚ) : ℝ) =
        ∑ n ∈ Finset.Icc 1 D, (1 : ℝ) / (n : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      rw [Rat.cast_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Rat.cast_inv, Rat.cast_natCast]
      ring
    rw [← hcast]
    exact hh
  have hS_le : S ≤ 1 + Real.log D := by
    rw [hS_eq]
    exact hharmonic
  have hSnonneg : 0 ≤ S := by
    rw [hS_eq]
    apply Finset.sum_nonneg
    intro n hn
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact div_nonneg zero_le_one this
  calc
    ∑ n ∈ Finset.Ioc 0 D, ((Nat.divisors n).card : ℝ) / (n : ℝ)
        = ∑ n ∈ Finset.Ioc 0 D, (F * F) n := hsum_eq
    _ ≤ S ^ 2 := hconv_le
    _ ≤ (1 + Real.log D) ^ 2 := by
          apply pow_le_pow_left₀ hSnonneg hS_le 2

/-- The reciprocal-totient sum over initial intervals is `O(log^2)`. -/
private theorem sum_inv_totient_le_k7q2 (D : ℕ) :
    ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (Nat.totient d : ℝ)
      ≤ (1 + Real.log D) ^ 2 := by
  calc
    ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (Nat.totient d : ℝ)
        ≤ ∑ d ∈ Finset.Icc 1 D, ((Nat.divisors d).card : ℝ) / (d : ℝ) :=
          Finset.sum_le_sum fun d _ => inv_totient_le_card_divisors_div_k7q2 d
    _ = ∑ d ∈ Finset.Ioc 0 D, ((Nat.divisors d).card : ℝ) / (d : ℝ) := by
          have hIoc : (Finset.Ioc 0 D : Finset ℕ) = Finset.Icc 1 D := by
            ext n
            simp only [Finset.mem_Ioc, Finset.mem_Icc]
            omega
          rw [hIoc]
    _ ≤ (1 + Real.log D) ^ 2 := sum_tau_div_le_k7q2 D

/-- Local binomial inequality `(e+1)^2 ≤ C(e+3,3)`. -/
private theorem choose_three_ge_sq_k7q2 (e : ℕ) :
    (e + 1) ^ 2 ≤ Nat.choose (e + 3) 3 := by
  cases e with
  | zero => norm_num
  | succ t =>
    have hfac : Nat.choose (t + 1 + 3) 3 =
        (t + 1 + 3) * (t + 1 + 2) * (t + 1 + 1) / 6 := by
      rw [Nat.choose_eq_descFactorial_div_factorial (t + 1 + 3) 3]
      have hdesc : (t + 1 + 3).descFactorial 3 =
          (t + 1 + 3) * (t + 1 + 2) * (t + 1 + 1) := by
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ]
        simp only [Nat.descFactorial_zero]
        have h1 : t + 1 + 3 - 2 = t + 1 + 1 := by omega
        have h2 : t + 1 + 3 - 1 = t + 1 + 2 := by omega
        have h3 : t + 1 + 3 - 0 = t + 1 + 3 := by omega
        rw [show (t + 1 + 3) - 2 = t + 1 + 1 by omega,
            show (t + 1 + 3) - 1 = t + 1 + 2 by omega,
            show (t + 1 + 3) - 0 = t + 1 + 3 by omega]
        ring
      rw [hdesc]
      norm_num [Nat.factorial]
    rw [hfac, Nat.le_div_iff_mul_le (by norm_num : 0 < 6)]
    have hnonneg : 0 ≤ (t + 1) * (t + 2) * t := Nat.zero_le _
    nlinarith [hnonneg]

/-- The square of `ζ` is `σ_0` (the divisor-counting function). -/
private theorem zeta_sq_eq_sigma_zero_k7q2 :
    (ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 2 = ArithmeticFunction.sigma 0 := by
  have h := ArithmeticFunction.zeta_mul_pow_eq_sigma (k := 0)
  rw [ArithmeticFunction.pow_zero_eq_zeta] at h
  rw [pow_two]
  exact h

private theorem zeta_sq_prime_pow_k7q2 {p e : ℕ} (hp : p.Prime) :
    ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 2) (p ^ e) = e + 1 := by
  rw [zeta_sq_eq_sigma_zero_k7q2]
  exact ArithmeticFunction.sigma_zero_apply_prime_pow hp

private theorem zeta_three_prime_pow_k7q2 {p e : ℕ} (hp : p.Prime) :
    ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 3) (p ^ e) = Nat.choose (e + 2) 2 := by
  have hsplit : (ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 3 =
      ArithmeticFunction.zeta * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 2) := by
    rw [show (3 : ℕ) = 1 + 2 by norm_num, pow_add, pow_one]
  rw [hsplit, ArithmeticFunction.zeta_mul_apply, Nat.divisors_prime_pow hp e, Finset.sum_map]
  calc
    ∑ x ∈ Finset.range (e + 1),
        ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 2) (p ^ x)
        = ∑ x ∈ Finset.range (e + 1), (x + 1) := by
          refine Finset.sum_congr rfl fun x hx => zeta_sq_prime_pow_k7q2 hp
    _ = ∑ x ∈ Finset.range (e + 1), (x + 1).choose 1 := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Nat.choose_one_right]
    _ = (e + 1 + 1).choose (1 + 1) := Nat.sum_range_add_choose e 1
    _ = Nat.choose (e + 2) 2 := by norm_num

private theorem zeta_four_prime_pow_k7q2 {p e : ℕ} (hp : p.Prime) :
    ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 4) (p ^ e) =
      Nat.choose (e + 3) 3 := by
  have hsplit : (ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 4 =
      ArithmeticFunction.zeta * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 3) := by
    rw [show (4 : ℕ) = 1 + 3 by norm_num, pow_add, pow_one]
  rw [hsplit, ArithmeticFunction.zeta_mul_apply, Nat.divisors_prime_pow hp e, Finset.sum_map]
  calc
    ∑ x ∈ Finset.range (e + 1),
        ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 3) (p ^ x)
        = ∑ x ∈ Finset.range (e + 1), Nat.choose (x + 2) 2 := by
          refine Finset.sum_congr rfl fun x hx => zeta_three_prime_pow_k7q2 hp
    _ = (e + 1 + 2).choose (2 + 1) := Nat.sum_range_add_choose e 2
    _ = Nat.choose (e + 3) 3 := by norm_num

/-- Pointwise `τ(n)^2 ≤ (ζ^4)(n)`, from the prime-power factorization. -/
private theorem card_divisors_sq_le_zeta_four_k7q2 (n : ℕ) :
    (Nat.divisors n).card ^ 2 ≤ ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 4) n := by
  by_cases hn : n = 0
  · subst n; simp
  have hmult : ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 4).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_zeta.pow
  have h4fac : ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 4) n =
      ∏ p ∈ n.primeFactors, Nat.choose (n.factorization p + 3) 3 := by
    rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization _ hmult hn,
      Nat.prod_factorization_eq_prod_primeFactors]
    refine Finset.prod_congr rfl fun p hp => ?_
    exact zeta_four_prime_pow_k7q2 (Nat.prime_of_mem_primeFactors hp)
  have hcard : (Nat.divisors n).card =
      ∏ p ∈ n.primeFactors, (n.factorization p + 1) := Nat.card_divisors hn
  rw [hcard, ← Finset.prod_pow, h4fac]
  refine Finset.prod_le_prod fun p hp => ?_
  exact choose_three_ge_sq_k7q2 (n.factorization p)

/-- A convolution sum of nonnegative arithmetic functions is bounded by a power of the single sum. -/
private theorem sum_arith_pow_le_k7q2 (F : ArithmeticFunction ℝ)
    (hFnonneg : ∀ n, 0 ≤ F n) (k Y : ℕ) :
    ∑ n ∈ Finset.Ioc 0 Y, (F ^ k) n
      ≤ (∑ n ∈ Finset.Ioc 0 Y, F n) ^ k := by
  have hpow_nonneg : ∀ k n : ℕ, 0 ≤ (F ^ k) n := by
    intro k
    induction k with
    | zero =>
      intro n
      by_cases h : n = 1
      · subst n; simp
      · simp [h]
    | succ k ih =>
      intro n
      rw [pow_succ, ArithmeticFunction.mul_apply]
      exact Finset.sum_nonneg fun x _ => mul_nonneg (ih x.1) (hFnonneg x.2)
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    have hbase : ∑ n ∈ Finset.Ioc 0 Y, ((1 : ArithmeticFunction ℝ) n) ≤ 1 := by
      by_cases hY : 1 ≤ Y
      · rw [Finset.sum_eq_single 1]
        · simp
        · intro b hb hb1
          simp [hb1]
        · intro hmem
          exfalso; apply hmem
          simp only [Finset.mem_Ioc]
          omega
      · have hempty : Finset.Ioc 0 Y = ∅ := by
          have hY0 : Y = 0 := by omega
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro n hn
          have hn1 := (Finset.mem_Ioc.mp hn).1
          have hn2 := (Finset.mem_Ioc.mp hn).2
          rw [hY0] at hn2
          omega
        rw [hempty]
        simp
    simpa using hbase
  | succ k ih =>
    let S : ℝ := ∑ n ∈ Finset.Ioc 0 Y, F n
    have hSnonneg : 0 ≤ S := Finset.sum_nonneg fun n _ => hFnonneg n
    rw [pow_succ]
    rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum (F ^ k) F Y]
    have hinner : ∀ n ∈ Finset.Ioc 0 Y,
        ∑ m ∈ Finset.Ioc 0 (Y / n), F m ≤ S := by
      intro n hn
      have hsub : Finset.Ioc 0 (Y / n) ⊆ Finset.Ioc 0 Y := by
        intro m hm
        simp only [Finset.mem_Ioc] at hm ⊢
        exact ⟨hm.1, hm.2.trans (Nat.div_le_self Y n)⟩
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hFnonneg m)
    calc
      ∑ n ∈ Finset.Ioc 0 Y, (F ^ k) n * ∑ m ∈ Finset.Ioc 0 (Y / n), F m
          ≤ ∑ n ∈ Finset.Ioc 0 Y, (F ^ k) n * S := by
            refine Finset.sum_le_sum fun n hn => ?_
            exact mul_le_mul_of_nonneg_left (hinner n hn) (hpow_nonneg k n)
      _ = S * ∑ n ∈ Finset.Ioc 0 Y, (F ^ k) n := by
            rw [← Finset.sum_mul, mul_comm]
      _ ≤ S * S ^ k := by
            apply mul_le_mul_of_nonneg_left ih hSnonneg
      _ = S ^ (k + 1) := by rw [pow_succ, mul_comm]

/-- Weighted powers of the arithmetic function `n ↦ 1/n` give weighted convolution powers of `ζ`. -/
private theorem weightF_pow_zeta_pow_k7q2 (F : ArithmeticFunction ℝ)
    (hF : ∀ m, m ≠ 0 → F m = 1 / (m : ℝ)) (k : ℕ) :
    ∀ n, 0 < n → (F ^ k) n =
      (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) n : ℝ) / (n : ℝ) := by
  induction k with
  | zero =>
    intro n hn
    by_cases h1 : n = 1
    · subst n
      simp
    · simp [h1]
  | succ k ih =>
    intro n hn
    rw [pow_succ, ArithmeticFunction.mul_apply]
    have hterm : ∀ x ∈ n.divisorsAntidiagonal,
        (F ^ k) x.1 * F x.2 =
          ((((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) x.1 : ℕ) : ℝ) / (n : ℝ) := by
      intro x hx
      obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
      have hx1 : x.1 ≠ 0 := by
        intro h0
        have : n = 0 := by rw [← hprod, h0, zero_mul]
        omega
      have hx2 : x.2 ≠ 0 := by
        intro h0
        have : n = 0 := by rw [← hprod, h0, mul_zero]
        omega
      rw [ih x.1 (Nat.pos_of_ne_zero hx1), hF x.2 hx2]
      have hcast : (n : ℝ) = (x.1 : ℝ) * (x.2 : ℝ) := by
        exact_mod_cast hprod.symm
      have hx1R : (x.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hx1
      have hx2R : (x.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hx2
      rw [hcast]
      field_simp [hx1R, hx2R]
    have hsum : ∑ x ∈ n.divisorsAntidiagonal, (F ^ k) x.1 * F x.2 =
        (∑ x ∈ n.divisorsAntidiagonal,
          ((((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) x.1 : ℕ) : ℝ)) / (n : ℝ) := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_div]
    rw [hsum]
    congr 1
    -- identify the numerator with the convolution power
    have hconv : (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (k + 1)) n : ℝ) =
        ∑ x ∈ n.divisorsAntidiagonal,
          ((((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) x.1 : ℕ) : ℝ) := by
      have hmul : ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (k + 1)) n =
          ∑ x ∈ n.divisorsAntidiagonal,
            ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) x.1 *
              (ArithmeticFunction.zeta : ArithmeticFunction ℕ) x.2 := by
        rw [pow_succ, ArithmeticFunction.mul_apply]
      rw [hmul, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
      have hx2 : x.2 ≠ 0 := by
        intro h0
        have : n = 0 := by rw [← hprod, h0, mul_zero]
        omega
      have hzeta : (ArithmeticFunction.zeta : ArithmeticFunction ℕ) x.2 = 1 :=
        ArithmeticFunction.zeta_apply_ne hx2
      rw [Nat.cast_mul, hzeta, Nat.cast_one, mul_one]
    rw [hconv]

/-- Weighted sum of the divisor function squared. -/
private theorem sum_tau_sq_div_le_k7q2 (Y : ℕ) :
    ∑ n ∈ Finset.Ioc 0 Y, ((Nat.divisors n).card : ℝ) ^ 2 / (n : ℝ)
      ≤ (1 + Real.log Y) ^ 4 := by
  let F : ArithmeticFunction ℝ :=
    ⟨fun n => if n = 0 then 0 else 1 / (n : ℝ), by simp⟩
  have hFn (n : ℕ) (hn : n ≠ 0) : F n = 1 / (n : ℝ) := by
    dsimp only [F]; simp [hn]
  have hFnonneg : ∀ m : ℕ, 0 ≤ F m := by
    intro m
    by_cases hm : m = 0
    · simp [F, hm]
    · rw [hFn m hm]; positivity
  have hpoint : ∀ n ∈ Finset.Ioc 0 Y,
      ((Nat.divisors n).card : ℝ) ^ 2 / (n : ℝ) ≤ (F ^ 4) n := by
    intro n hn
    have hnpos : 0 < n := (Finset.mem_Ioc.mp hn).1
    rw [weightF_pow_zeta_pow_k7q2 F hFn 4 n hnpos]
    have hnat := card_divisors_sq_le_zeta_four_k7q2 n
    have hcast : (((Nat.divisors n).card ^ 2 : ℕ) : ℝ) ≤
        ((((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 4) n : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_pow] at hcast
    exact div_le_div_of_nonneg_right hcast (Nat.cast_nonneg n)
  have hS := sum_arith_pow_le_k7q2 F hFnonneg 4 Y
  have hharm : ∑ n ∈ Finset.Ioc 0 Y, F n ≤ 1 + Real.log Y := by
    have heq : ∑ n ∈ Finset.Ioc 0 Y, F n =
        ∑ n ∈ Finset.Ioc 0 Y, (1 : ℝ) / (n : ℝ) := by
      refine Finset.sum_congr rfl fun n hn => hFn n (Finset.mem_Ioc.mp hn).1.ne'
    rw [heq]
    have hIoc : (Finset.Ioc 0 Y : Finset ℕ) = Finset.Icc 1 Y := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    rw [hIoc]
    have hh := harmonic_le_one_add_log Y
    have hcast : ((harmonic Y : ℚ) : ℝ) =
        ∑ n ∈ Finset.Icc 1 Y, (1 : ℝ) / (n : ℝ) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Rat.cast_inv, Rat.cast_natCast]; ring
    rw [← hcast]; exact hh
  have hSnonneg : 0 ≤ ∑ n ∈ Finset.Ioc 0 Y, F n :=
    Finset.sum_nonneg fun n _ => hFnonneg n
  calc ∑ n ∈ Finset.Ioc 0 Y, ((Nat.divisors n).card : ℝ) ^ 2 / (n : ℝ)
      ≤ ∑ n ∈ Finset.Ioc 0 Y, (F ^ 4) n := Finset.sum_le_sum hpoint
    _ ≤ (∑ n ∈ Finset.Ioc 0 Y, F n) ^ 4 := hS
    _ ≤ (1 + Real.log Y) ^ 4 := pow_le_pow_left₀ hSnonneg hharm 4

/-- A convolution square bound for nonnegative arithmetic functions. -/
private theorem sum_arith_mul_sq_le_k7q2 (F : ArithmeticFunction ℝ)
    (hFnonneg : ∀ n, 0 ≤ F n) (Y : ℕ) :
    ∑ n ∈ Finset.Ioc 0 Y, (F * F) n ≤ (∑ n ∈ Finset.Ioc 0 Y, F n) ^ 2 := by
  let S : ℝ := ∑ n ∈ Finset.Ioc 0 Y, F n
  have hSnonneg : 0 ≤ S := Finset.sum_nonneg fun n _ => hFnonneg n
  rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum F F Y]
  have hinner : ∀ n ∈ Finset.Ioc 0 Y,
      ∑ m ∈ Finset.Ioc 0 (Y / n), F m ≤ S := by
    intro n hn
    have hsub : Finset.Ioc 0 (Y / n) ⊆ Finset.Ioc 0 Y := by
      intro m hm
      simp only [Finset.mem_Ioc] at hm ⊢
      exact ⟨hm.1, hm.2.trans (Nat.div_le_self Y n)⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hFnonneg m)
  calc
    ∑ n ∈ Finset.Ioc 0 Y, F n * ∑ m ∈ Finset.Ioc 0 (Y / n), F m
        ≤ ∑ n ∈ Finset.Ioc 0 Y, F n * S := by
          refine Finset.sum_le_sum fun n hn => ?_
          exact mul_le_mul_of_nonneg_left (hinner n hn) (hFnonneg n)
    _ = S * S := by rw [← Finset.sum_mul]
    _ = S ^ 2 := by ring

/-- Convolution-type sequences have a logarithmic weighted `ℓ`-sum. -/
private theorem sum_g_div_le_k7q2 {X : ℕ} {σ : ℝ} {g : ℕ → ℂ} (hg : ConvType X σ g)
    (Y : ℕ) :
    ∑ ℓ ∈ Finset.Ioc 0 Y, ‖g ℓ‖ / (ℓ : ℝ)
      ≤ (Real.log Y) ^ 2 * (1 + Real.log Y) ^ 8 := by
  obtain ⟨α, β, hα, hβ, hRep⟩ := hg
  have hYlog_nonneg : 0 ≤ Real.log Y := by
    by_cases hY0 : Y = 0
    · subst Y; simp
    · exact Real.log_nonneg (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hY0))
  let Sτ : ℝ := ∑ n ∈ Finset.Ioc 0 Y, ((Nat.divisors n).card : ℝ) ^ 2 / (n : ℝ)
  have hSτ_le : Sτ ≤ (1 + Real.log Y) ^ 4 := by
    dsimp only [Sτ]
    exact sum_tau_sq_div_le_k7q2 Y
  have hSτ_nonneg : 0 ≤ Sτ := by
    apply Finset.sum_nonneg
    intro n hn
    positivity
  let Fac : ArithmeticFunction ℝ :=
    ⟨fun n => if n = 0 then 0 else ((Nat.divisors n).card : ℝ) ^ 2 / (n : ℝ), by simp⟩
  have hFac (n : ℕ) (hn : n ≠ 0) : Fac n = ((Nat.divisors n).card : ℝ) ^ 2 / (n : ℝ) := by
    dsimp only [Fac]; simp [hn]
  have hFac_nonneg : ∀ n, 0 ≤ Fac n := by
    intro n
    by_cases hn : n = 0
    · simp [Fac, hn]
    · rw [hFac n hn]; positivity
  have hsumFac : ∑ n ∈ Finset.Ioc 0 Y, Fac n = Sτ := by
    refine Finset.sum_congr rfl fun n hn => hFac n (Finset.mem_Ioc.mp hn).1.ne'
  have hFF (n : ℕ) (hn : 0 < n) :
      (Fac * Fac) n = ∑ x ∈ Nat.divisorsAntidiagonal n,
        ((Nat.divisors x.1).card : ℝ) ^ 2 * ((Nat.divisors x.2).card : ℝ) ^ 2 /
          (n : ℝ) := by
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have hx1 : x.1 ≠ 0 := by
      intro h0
      have : n = 0 := by rw [← hprod, h0, zero_mul]
      omega
    have hx2 : x.2 ≠ 0 := by
      intro h0
      have : n = 0 := by rw [← hprod, h0, mul_zero]
      omega
    rw [hFac x.1 hx1, hFac x.2 hx2]
    have hcast : (n : ℝ) = (x.1 : ℝ) * (x.2 : ℝ) := by
      exact_mod_cast hprod.symm
    have hx1R : (x.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hx1
    have hx2R : (x.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hx2
    rw [hcast]
    field_simp [hx1R, hx2R]
  have hgle : ∀ ℓ ∈ Finset.Ioc 0 Y, ‖g ℓ‖ / (ℓ : ℝ) ≤
      (Real.log Y) ^ 2 * (Fac * Fac) ℓ := by
    intro ℓ hℓ
    have hℓpos : 0 < ℓ := (Finset.mem_Ioc.mp hℓ).1
    have hℓle : ℓ ≤ Y := (Finset.mem_Ioc.mp hℓ).2
    have hlog_le : Real.log (ℓ : ℝ) ≤ Real.log Y :=
      Real.log_le_log (by exact_mod_cast hℓpos) (by exact_mod_cast hℓle)
    have hnorm : ‖g ℓ‖ ≤ ∑ x ∈ Nat.divisorsAntidiagonal ℓ,
        ((Nat.divisors x.1).card : ℝ) ^ 2 * Real.log (x.1 : ℝ) *
          (((Nat.divisors x.2).card : ℝ) ^ 2 * Real.log (x.2 : ℝ)) := by
      rw [hRep]
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun x _ _ => norm_nonneg _)).trans ?_
      refine Finset.sum_le_sum fun x hx => ?_
      obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
      have hx1 : 0 < x.1 := by
        by_contra h0
        have : x.1 = 0 := by omega
        have : ℓ = 0 := by rw [← hprod, this, zero_mul]
        omega
      have hx2 : 0 < x.2 := by
        by_contra h0
        have : x.2 = 0 := by omega
        have : ℓ = 0 := by rw [← hprod, this, mul_zero]
        omega
      rw [norm_mul]
      exact mul_le_mul (hα x.1) (hβ x.2) (norm_nonneg _)
        (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 2) (Real.log_nonneg (by
          have : (1 : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast hx1
          exact this)))
    have hterm_le : ∀ x ∈ Nat.divisorsAntidiagonal ℓ,
        ((Nat.divisors x.1).card : ℝ) ^ 2 * Real.log (x.1 : ℝ) *
          (((Nat.divisors x.2).card : ℝ) ^ 2 * Real.log (x.2 : ℝ)) ≤
        (Real.log Y) ^ 2 * (((Nat.divisors x.1).card : ℝ) ^ 2 *
          ((Nat.divisors x.2).card : ℝ) ^ 2) := by
      intro x hx
      obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
      have hx1 : 0 < x.1 := by
        by_contra h0
        have : x.1 = 0 := by omega
        have : ℓ = 0 := by rw [← hprod, this, zero_mul]
        omega
      have hx2 : 0 < x.2 := by
        by_contra h0
        have : x.2 = 0 := by omega
        have : ℓ = 0 := by rw [← hprod, this, mul_zero]
        omega
      have hle1 : x.1 ≤ ℓ := Nat.le_of_dvd (by omega) ⟨x.2, hprod.symm⟩
      have hle2 : x.2 ≤ ℓ := Nat.le_of_dvd (by omega) ⟨x.1, by rw [mul_comm]; exact hprod.symm⟩
      have hx1_ge1 : (1 : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast hx1
      have hx2_ge1 : (1 : ℝ) ≤ (x.2 : ℝ) := by exact_mod_cast hx2
      have hlog1n : 0 ≤ Real.log (x.1 : ℝ) := Real.log_nonneg hx1_ge1
      have hlog2n : 0 ≤ Real.log (x.2 : ℝ) := Real.log_nonneg hx2_ge1
      have hlog1 : Real.log (x.1 : ℝ) ≤ Real.log Y :=
        (Real.log_le_log (by exact_mod_cast hx1) (by exact_mod_cast hle1)).trans hlog_le
      have hlog2 : Real.log (x.2 : ℝ) ≤ Real.log Y :=
        (Real.log_le_log (by exact_mod_cast hx2) (by exact_mod_cast hle2)).trans hlog_le
      have hA : 0 ≤ ((Nat.divisors x.1).card : ℝ) ^ 2 := by positivity
      have hB : 0 ≤ ((Nat.divisors x.2).card : ℝ) ^ 2 := by positivity
      calc ((Nat.divisors x.1).card : ℝ) ^ 2 * Real.log (x.1 : ℝ) *
            (((Nat.divisors x.2).card : ℝ) ^ 2 * Real.log (x.2 : ℝ))
          = (((Nat.divisors x.1).card : ℝ) ^ 2 * ((Nat.divisors x.2).card : ℝ) ^ 2) *
              (Real.log (x.1 : ℝ) * Real.log (x.2 : ℝ)) := by ring
        _ ≤ (((Nat.divisors x.1).card : ℝ) ^ 2 * ((Nat.divisors x.2).card : ℝ) ^ 2) *
              ((Real.log Y) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA hB)
            rw [sq]
            exact mul_le_mul hlog1 hlog2 hlog2n hYlog_nonneg
        _ = (Real.log Y) ^ 2 * (((Nat.divisors x.1).card : ℝ) ^ 2 *
              ((Nat.divisors x.2).card : ℝ) ^ 2) := by ring
    calc
      ‖g ℓ‖ / (ℓ : ℝ)
          ≤ (∑ x ∈ Nat.divisorsAntidiagonal ℓ,
              ((Nat.divisors x.1).card : ℝ) ^ 2 * Real.log (x.1 : ℝ) *
                (((Nat.divisors x.2).card : ℝ) ^ 2 * Real.log (x.2 : ℝ))) / (ℓ : ℝ) :=
            div_le_div_of_nonneg_right hnorm (Nat.cast_nonneg ℓ)
      _ ≤ (∑ x ∈ Nat.divisorsAntidiagonal ℓ,
              (Real.log Y) ^ 2 * (((Nat.divisors x.1).card : ℝ) ^ 2 *
                ((Nat.divisors x.2).card : ℝ) ^ 2)) / (ℓ : ℝ) := by
            apply div_le_div_of_nonneg_right
            exact Finset.sum_le_sum hterm_le
            exact Nat.cast_nonneg ℓ
      _ = (Real.log Y) ^ 2 * (∑ x ∈ Nat.divisorsAntidiagonal ℓ,
              ((Nat.divisors x.1).card : ℝ) ^ 2 * ((Nat.divisors x.2).card : ℝ) ^ 2 /
                (ℓ : ℝ)) := by
            rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]
      _ = (Real.log Y) ^ 2 * (Fac * Fac) ℓ := by rw [hFF ℓ hℓpos]
  have hsum_ineq : ∑ ℓ ∈ Finset.Ioc 0 Y, ‖g ℓ‖ / (ℓ : ℝ)
      ≤ (Real.log Y) ^ 2 * ∑ ℓ ∈ Finset.Ioc 0 Y, (Fac * Fac) ℓ := by
    calc ∑ ℓ ∈ Finset.Ioc 0 Y, ‖g ℓ‖ / (ℓ : ℝ)
        ≤ ∑ ℓ ∈ Finset.Ioc 0 Y, (Real.log Y) ^ 2 * (Fac * Fac) ℓ :=
          Finset.sum_le_sum hgle
      _ = (Real.log Y) ^ 2 * ∑ ℓ ∈ Finset.Ioc 0 Y, (Fac * Fac) ℓ := by
          rw [Finset.mul_sum]
  have hFac_sq := sum_arith_mul_sq_le_k7q2 Fac hFac_nonneg Y
  have hFac_sum : ∑ n ∈ Finset.Ioc 0 Y, Fac n = Sτ := hsumFac
  have hFac_sq_S : ∑ ℓ ∈ Finset.Ioc 0 Y, (Fac * Fac) ℓ ≤ Sτ ^ 2 := by
    calc ∑ ℓ ∈ Finset.Ioc 0 Y, (Fac * Fac) ℓ
        ≤ (∑ n ∈ Finset.Ioc 0 Y, Fac n) ^ 2 := hFac_sq
      _ = Sτ ^ 2 := by rw [hsumFac]
  calc ∑ ℓ ∈ Finset.Ioc 0 Y, ‖g ℓ‖ / (ℓ : ℝ)
      ≤ (Real.log Y) ^ 2 * ∑ ℓ ∈ Finset.Ioc 0 Y, (Fac * Fac) ℓ := hsum_ineq
    _ ≤ (Real.log Y) ^ 2 * Sτ ^ 2 := by
        apply mul_le_mul_of_nonneg_left hFac_sq_S (sq_nonneg _)
    _ ≤ (Real.log Y) ^ 2 * (1 + Real.log Y) ^ 8 := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        calc Sτ ^ 2 ≤ ((1 + Real.log Y) ^ 4) ^ 2 :=
              pow_le_pow_left₀ hSτ_nonneg hSτ_le 2
          _ = (1 + Real.log Y) ^ 8 := by ring


private theorem div_gcd_sq_dvd_of_dvd_mul_k7q2 {q Q Wn : ℕ}
    (hq : 0 < q) (hQ : 0 < Q) (hW : 0 < Wn)
    (h : q ∣ Q * Wn) : q / Nat.gcd q (Q ^ 2) ∣ Wn := by
  have hgpos : 0 < Nat.gcd q (Q ^ 2) := Nat.gcd_pos_of_pos_left _ hq
  have hgdvd : Nat.gcd q (Q ^ 2) ∣ q := Nat.gcd_dvd_left _ _
  have hdivpos : 0 < q / Nat.gcd q (Q ^ 2) :=
    Nat.div_pos (Nat.le_of_dvd hq hgdvd) hgpos
  rw [← Nat.factorization_le_iff_dvd hdivpos.ne' hW.ne']
  intro p
  have hqfac : (q / Nat.gcd q (Q ^ 2)).factorization p =
      q.factorization p - (Nat.gcd q (Q ^ 2)).factorization p := by
    rw [Nat.factorization_div hgdvd]
    rfl
  have hgfac : (Nat.gcd q (Q ^ 2)).factorization p =
      min (q.factorization p) ((Q ^ 2).factorization p) := by
    rw [Nat.factorization_gcd hq.ne' (by positivity : Q ^ 2 ≠ 0)]
    rfl
  have hQfac : (Q ^ 2).factorization p = 2 * Q.factorization p := by
    rw [Nat.factorization_pow]
    simp [Finsupp.smul_apply]
  have hmul : (Q * Wn).factorization p =
      Q.factorization p + Wn.factorization p := by
    rw [Nat.factorization_mul hQ.ne' hW.ne']
    rfl
  have hle : q.factorization p ≤ Q.factorization p + Wn.factorization p := by
    have h1 := (Nat.factorization_le_iff_dvd hq.ne'
      (Nat.mul_ne_zero hQ.ne' hW.ne')).mpr h p
    simpa [hmul] using h1
  rw [hqfac, hgfac, hQfac]
  omega

private theorem distInt_rat_ge_inv_k7q2 (P : ℤ) {q : ℕ} (hq : 0 < q)
    (hnot : ∀ m : ℤ, (P : ℝ) / (q : ℝ) ≠ (m : ℝ)) :
    (1 : ℝ) / (q : ℝ) ≤ distInt ((P : ℝ) / (q : ℝ)) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  unfold distInt
  set m : ℤ := round ((P : ℝ) / (q : ℝ)) with hm
  have hdiff : (P : ℝ) / (q : ℝ) - (m : ℝ) =
      ((P - m * (q : ℤ) : ℤ) : ℝ) / (q : ℝ) := by
    push_cast
    field_simp [hqR.ne']
  have hnum_ne : P - m * (q : ℤ) ≠ 0 := by
    intro h0
    apply hnot m
    have hzero : (P : ℝ) / (q : ℝ) - (m : ℝ) = 0 := by
      rw [hdiff, h0]
      simp
    exact sub_eq_zero.mp hzero
  have habs_int : (1 : ℝ) ≤ |((P - m * (q : ℤ) : ℤ) : ℝ)| := by
    have hpos : (0 : ℤ) < |(P - m * (q : ℤ))| := abs_pos.mpr hnum_ne
    have hge1 : (1 : ℤ) ≤ |(P - m * (q : ℤ))| := by omega
    have hcast : (1 : ℝ) ≤ ((|(P - m * (q : ℤ))| : ℤ) : ℝ) := by
      exact_mod_cast hge1
    simpa using hcast
  have hrew : (P : ℝ) / (q : ℝ) - (round ((P : ℝ) / (q : ℝ)) : ℝ) =
      ((P - m * (q : ℤ) : ℤ) : ℝ) / (q : ℝ) := by
    rw [← hm]
    exact hdiff
  rw [hrew, abs_div, abs_of_pos hqR]
  exact div_le_div_of_nonneg_right habs_int hqR.le

private theorem linArcModelCoeff_norm_le_k7q2 (K b : ℤ) (d : ℕ) (hK : 0 < K) :
    ‖linArcModelCoeff K b d‖ ≤ (K : ℝ) * ((1 : ℝ) / (Nat.totient d : ℝ)) := by
  unfold linArcModelCoeff
  rw [Complex.norm_real, Real.norm_eq_abs]
  let e1 : ℝ := (1 : ℝ) / (Nat.totient d : ℝ)
  let e2 : ℝ := (K : ℝ) / (Nat.totient (K.natAbs / Int.gcd (b - 1) K) : ℝ)
  have he1_nonneg : 0 ≤ e1 := by
    dsimp only [e1]
    by_cases hd : Nat.totient d = 0
    · simp [hd]
    · have hpos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
      positivity
  have hKnonneg : (0 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK.le
  have he2_nonneg : 0 ≤ e2 := by
    dsimp only [e2]
    exact div_nonneg hKnonneg (Nat.cast_nonneg _)
  have hfactor : e2 ≤ (K : ℝ) := by
    dsimp only [e2]
    let qnat := K.natAbs / Int.gcd (b - 1) K
    by_cases hq : qnat = 0
    · have htot : Nat.totient qnat = 0 := by simp [hq]
      rw [htot, Nat.cast_zero, div_zero]
      exact hKnonneg
    · have hphi1 : (1 : ℝ) ≤ (Nat.totient qnat : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq)
      exact div_le_self hKnonneg hphi1
  change |e1 * e2| ≤ (K : ℝ) * ((1 : ℝ) / (Nat.totient d : ℝ))
  rw [abs_of_nonneg (mul_nonneg he1_nonneg he2_nonneg)]
  calc e1 * e2 ≤ e1 * (K : ℝ) := mul_le_mul_of_nonneg_left hfactor he1_nonneg
    _ = (K : ℝ) * ((1 : ℝ) / (Nat.totient d : ℝ)) := by
      dsimp only [e1]; ring

private theorem sum_linArcModuli_coeff_le_k7q2 (K b : ℤ) (X : ℕ) (ρ : ℝ)
    (hK : 0 < K) :
    ∑ d ∈ linArcModuli K X ρ, ‖linArcModelCoeff K b d‖
      ≤ (K : ℝ) * (1 + Real.log (⌊(X : ℝ) ^ ρ⌋₊ : ℕ)) ^ 2 := by
  let D := ⌊(X : ℝ) ^ ρ⌋₊
  have hsub : linArcModuli K X ρ ⊆ Finset.range (D + 1) := by
    intro d hd
    dsimp only [linArcModuli] at hd
    exact (Finset.mem_filter.mp hd).1
  have hstep1 : ∑ d ∈ linArcModuli K X ρ, ‖linArcModelCoeff K b d‖
      ≤ ∑ d ∈ Finset.range (D + 1), ‖linArcModelCoeff K b d‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => norm_nonneg _)
  have hstep2 : ∑ d ∈ Finset.range (D + 1), ‖linArcModelCoeff K b d‖
      ≤ ∑ d ∈ Finset.range (D + 1), (K : ℝ) * ((1 : ℝ) / (Nat.totient d : ℝ)) :=
    Finset.sum_le_sum fun d _ => linArcModelCoeff_norm_le_k7q2 K b d hK
  have hsum : ∑ d ∈ Finset.range (D + 1), (1 : ℝ) / (Nat.totient d : ℝ)
      = ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (Nat.totient d : ℝ) := by
    have hset : Finset.range (D + 1) = insert 0 (Finset.Icc 1 D) := by
      ext n
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert (by simp)]
    simp [Nat.totient_zero]
  calc ∑ d ∈ linArcModuli K X ρ, ‖linArcModelCoeff K b d‖
      ≤ ∑ d ∈ Finset.range (D + 1), ‖linArcModelCoeff K b d‖ := hstep1
    _ ≤ ∑ d ∈ Finset.range (D + 1), (K : ℝ) * ((1 : ℝ) / (Nat.totient d : ℝ)) := hstep2
    _ = (K : ℝ) * ∑ d ∈ Finset.range (D + 1), (1 : ℝ) / (Nat.totient d : ℝ) := by
        rw [Finset.mul_sum]
    _ = (K : ℝ) * ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (Nat.totient d : ℝ) := by rw [hsum]
    _ ≤ (K : ℝ) * (1 + Real.log D) ^ 2 := by
        apply mul_le_mul_of_nonneg_left (sum_inv_totient_le_k7q2 D)
        exact_mod_cast hK.le

private theorem linArcPhase_sum_le_k7q2 (K : ℤ) (ℓ X : ℕ) (ξ : ℝ)
    (hK : 1 ≤ K) (hℓ1 : 1 ≤ ℓ) (hℓX : (ℓ : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 10))
    (hX12 : 12 ≤ X) (hξ : 0 < distInt ξ) :
    ‖∑ n ∈ win X, eC (ξ * (n : ℝ)) / linArcDenominator K ℓ n‖
      ≤ (10 : ℝ) / ((ℓ : ℝ) * Real.log (X : ℝ) * distInt ξ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hXgt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hlogXpos : 0 < Real.log (X : ℝ) := Real.log_pos hXgt1
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
  have hKge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hXpowpos : 0 < (X : ℝ) ^ ((9 : ℝ) / 10) := Real.rpow_pos_of_pos hXpos _
  have hXsplit : (X : ℝ) = (X : ℝ) ^ ((1 : ℝ) / 10) * (X : ℝ) ^ ((9 : ℝ) / 10) := by
    rw [← Real.rpow_add hXpos]
    norm_num
  have hXpow10 : (X : ℝ) / (X : ℝ) ^ ((9 : ℝ) / 10) = (X : ℝ) ^ ((1 : ℝ) / 10) := by
    have hXeq : (X : ℝ) ^ ((1 : ℝ) / 10) * (X : ℝ) ^ ((9 : ℝ) / 10) = (X : ℝ) := by
      rw [← Real.rpow_add hXpos]
      norm_num
    calc (X : ℝ) / (X : ℝ) ^ ((9 : ℝ) / 10)
        = ((X : ℝ) ^ ((1 : ℝ) / 10) * (X : ℝ) ^ ((9 : ℝ) / 10)) /
            (X : ℝ) ^ ((9 : ℝ) / 10) := by rw [hXeq]
      _ = (X : ℝ) ^ ((1 : ℝ) / 10) := by field_simp [ne_of_gt hXpowpos]
  have hlogXpow : Real.log ((X : ℝ) ^ ((1 : ℝ) / 10)) = (1 / 10 : ℝ) * Real.log (X : ℝ) := by
    rw [Real.log_rpow hXpos]
  have hdenpos : ∀ n : ℕ, X ≤ n →
      (1 / 10 : ℝ) * Real.log (X : ℝ) ≤
        Real.log (((K : ℝ) * (n : ℝ)) / (ℓ : ℝ)) := by
    intro n hn
    have hnR : (X : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    have hnum : (X : ℝ) ≤ (K : ℝ) * (n : ℝ) := by
      have h1 : (1 : ℝ) * (X : ℝ) ≤ (K : ℝ) * (n : ℝ) :=
        mul_le_mul hKge1 hnR hXpos.le (by linarith : (0 : ℝ) ≤ (K : ℝ))
      simpa using h1
    have hratio : (X : ℝ) / (X : ℝ) ^ ((9 : ℝ) / 10) ≤
        ((K : ℝ) * (n : ℝ)) / (ℓ : ℝ) := by
      have h1 : (X : ℝ) / (X : ℝ) ^ ((9 : ℝ) / 10) ≤
          ((K : ℝ) * (n : ℝ)) / (X : ℝ) ^ ((9 : ℝ) / 10) :=
        div_le_div_of_nonneg_right hnum hXpowpos.le
      have h2 : ((K : ℝ) * (n : ℝ)) / (X : ℝ) ^ ((9 : ℝ) / 10) ≤
          ((K : ℝ) * (n : ℝ)) / (ℓ : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hℓpos hℓX
      exact h1.trans h2
    rw [hXpow10] at hratio
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hXpos _) hratio
    rw [hlogXpow] at hlog
    exact hlog
  let w : ℕ → ℝ := fun j =>
    1 / ((ℓ : ℝ) * Real.log (((K : ℝ) * ((X + j : ℕ) : ℝ)) / (ℓ : ℝ)))
  have hdenpos_j : ∀ j : ℕ,
      0 < (ℓ : ℝ) * Real.log (((K : ℝ) * ((X + j : ℕ) : ℝ)) / (ℓ : ℝ)) := by
    intro j
    have hle := hdenpos (X + j) (Nat.le_add_right X j)
    have hposlog : 0 < Real.log (((K : ℝ) * ((X + j : ℕ) : ℝ)) / (ℓ : ℝ)) := by
      linarith [hlogXpos]
    exact mul_pos hℓpos hposlog
  have hw_nonneg : ∀ j, 0 ≤ w j := by
    intro j
    dsimp only [w]
    exact div_nonneg zero_le_one (hdenpos_j j).le
  have hw_antitone : Antitone w := by
    intro i j hij
    dsimp only [w]
    have hXi : X + i ≤ X + j := Nat.add_le_add_left hij X
    have hratio_le : (((K : ℝ) * ((X + i : ℕ) : ℝ)) / (ℓ : ℝ)) ≤
        (((K : ℝ) * ((X + j : ℕ) : ℝ)) / (ℓ : ℝ)) := by
      apply div_le_div_of_nonneg_right _ hℓpos.le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast hXi
    have hpos_i : 0 < (((K : ℝ) * ((X + i : ℕ) : ℝ)) / (ℓ : ℝ)) := by positivity
    have hlog_le := Real.log_le_log hpos_i hratio_le
    have hden_le : (ℓ : ℝ) * Real.log (((K : ℝ) * ((X + i : ℕ) : ℝ)) / (ℓ : ℝ))
        ≤ (ℓ : ℝ) * Real.log (((K : ℝ) * ((X + j : ℕ) : ℝ)) / (ℓ : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_le hℓpos.le
    exact one_div_le_one_div_of_le (hdenpos_j i) hden_le
  have hw0_le : w 0 ≤ 10 / ((ℓ : ℝ) * Real.log (X : ℝ)) := by
    dsimp only [w]
    have hlog0 := hdenpos (X + 0) (Nat.le_add_right X 0)
    have hposlog : 0 < Real.log (((K : ℝ) * ((X + 0 : ℕ) : ℝ)) / (ℓ : ℝ)) := by
      linarith [hlogXpos]
    rw [div_le_div_iff₀ (mul_pos hℓpos hposlog) (mul_pos hℓpos hlogXpos)]
    nlinarith [hlog0, hℓpos, hlogXpos]
  have hreindex : ∑ n ∈ win X, eC (ξ * (n : ℝ)) / linArcDenominator K ℓ n
      = eC (ξ * (X : ℝ)) *
        ∑ j ∈ Finset.range X, (w j : ℂ) * eC (ξ * (j : ℝ)) := by
    rw [mul_sum, win, Finset.sum_Ico_eq_sum_range]
    have hsub : 2 * X - X = X := by omega
    rw [hsub]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hden : linArcDenominator K ℓ (X + j) =
        (((ℓ : ℝ) * Real.log (((K : ℝ) * ((X + j : ℕ) : ℝ)) / (ℓ : ℝ))) : ℂ) := by
      simp [linArcDenominator]
    have hposlog : 0 < Real.log (((K : ℝ) * ((X + j : ℕ) : ℝ)) / (ℓ : ℝ)) := by
      linarith [hlogXpos, hdenpos (X + j) (Nat.le_add_right X j)]
    rw [hden, div_eq_mul_inv, ← Complex.ofReal_mul, ← Complex.ofReal_inv]
    rw [show ξ * ((X + j : ℕ) : ℝ) = ξ * (X : ℝ) + ξ * (j : ℝ) by push_cast; ring,
      efs_eC_add]
    dsimp only [w]
    rw [one_div, Complex.ofReal_inv]
    ring
  have hnorm_eq : ‖∑ n ∈ win X, eC (ξ * (n : ℝ)) / linArcDenominator K ℓ n‖
      = ‖∑ j ∈ Finset.range X, (w j : ℂ) * eC (ξ * (j : ℝ))‖ := by
    rw [hreindex, norm_mul, eC_norm, one_mul]
  have hanti := antitone_weighted_additive_sum_le_k7q2 ξ hξ w hw_nonneg hw_antitone X
  calc ‖∑ n ∈ win X, eC (ξ * (n : ℝ)) / linArcDenominator K ℓ n‖
      = ‖∑ j ∈ Finset.range X, (w j : ℂ) * eC (ξ * (j : ℝ))‖ := hnorm_eq
    _ ≤ w 0 / (2 * distInt ξ) := hanti
    _ ≤ (10 / ((ℓ : ℝ) * Real.log (X : ℝ))) / (2 * distInt ξ) := by
        apply div_le_div_of_nonneg_right hw0_le
        exact mul_nonneg (by norm_num) hξ.le
    _ = 5 / ((ℓ : ℝ) * Real.log (X : ℝ) * distInt ξ) := by
        field_simp [hℓpos.ne', hlogXpos.ne', hξ.ne']
        ring
    _ ≤ (10 : ℝ) / ((ℓ : ℝ) * Real.log (X : ℝ) * distInt ξ) := by
        apply div_le_div_of_nonneg_right
        · norm_num
        · positivity


/-- LEAF. CONDITIONAL. Published estimate from Section 10.5, pages 43 to 44.
Use the convolution representation and the linear support factorization, then the Type II estimate. -/
theorem leaf_P06_linear_minor_prime :
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → ∀ Cc : ℕ, ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
    ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∃ Cst : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
    ∀ X : ℕ, N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
    ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b → ∀ c₀ ∈ QRes Q (WW J w) b,
    ∀ α : ℝ, FreqAdapted false α (WW J w) N A (A * (3 * Cc) ^ Cc) Q →
    ∀ g : ℕ → ℂ, ConvType X (3 + ε) g →
      ∑ d ∈ linArcModuli ((Q : ℤ) * WW J w) X (1 / 2 - 10 * ε),
        ‖linArcPrime ((Q : ℤ) * WW J w) (WW J w * c₀ + b) X
          (fun m : ℕ => eC (-((Q : ℝ) * α) * m)) g d‖ ≤ Cst * X / Real.log X ^ 200 := by
  sorry

/-- LEAF. MEDIUM. Model part of Section 10.5, page 43, before the prime convolution.
Use `antitone_weighted_additive_sum_le` from MajorArcSummation for the reciprocal logarithm.
The coefficient estimate `convType_support_and_bound` is in P06LinearMajor.
Sum the coefficient bound with weight one over the convolution index. -/
theorem leaf_P06_linear_minor_model :
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → ∀ Cc : ℕ, ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
    ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∃ Cst : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
    ∀ X : ℕ, N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
    ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b → ∀ c₀ ∈ QRes Q (WW J w) b,
    ∀ α : ℝ, FreqAdapted false α (WW J w) N A (A * (3 * Cc) ^ Cc) Q →
    ∀ g : ℕ → ℂ, ConvType X (3 + ε) g →
      ∑ d ∈ linArcModuli ((Q : ℤ) * WW J w) X (1 / 2 - 10 * ε),
        ‖linArcModel ((Q : ℤ) * WW J w) (WW J w * c₀ + b) X
          (fun m : ℕ => eC (-((Q : ℝ) * α) * m)) g d‖ ≤ Cst * X / Real.log X ^ 200 := by
  refine ⟨1 / 100, by norm_num, ?_⟩
  intro ε hε hεle Cc
  refine ⟨3, ?_⟩
  intro A hA J w hJ hw
  let W : ℤ := WW J w
  have hW : 0 < W := by dsimp only [W]; exact WW_pos' J w
  let Wn : ℕ := W.toNat
  have hWn_cast : (Wn : ℤ) = W := by
    dsimp only [Wn]
    exact Int.toNat_of_nonneg hW.le
  have hWn_pos : 0 < Wn := by
    by_contra h0
    have hWn0 : Wn = 0 := by omega
    have hWzero : W = 0 := by rw [← hWn_cast, hWn0]; simp
    omega
  have hWn1 : 1 ≤ Wn := hWn_pos
  have hWnR1 : (1 : ℝ) ≤ (Wn : ℝ) := by exact_mod_cast hWn1
  have hWreal1 : (1 : ℝ) ≤ (W : ℝ) := by
    have : (1 : ℤ) ≤ W := by omega
    exact_mod_cast this
  let B : ℕ := A * (3 * Cc) ^ Cc
  have hBge3 : 3 ≤ B := by
    have hp1 : 1 ≤ (3 * Cc) ^ Cc := by
      by_cases hc0 : Cc = 0
      · subst Cc; norm_num
      · have hbase : 0 < 3 * Cc := by omega
        have hpos : 0 < (3 * Cc) ^ Cc := Nat.pow_pos hbase
        omega
    have hAle : A ≤ A * (3 * Cc) ^ Cc := by
      have h := Nat.mul_le_mul_left A hp1
      simpa using h
    dsimp only [B]
    omega
  obtain ⟨Nlog, hNlog⟩ := eventually_log_rpow_le_sqrt
      ((2 : ℝ) * (3 : ℝ) ^ (100 * B)) ((101 * B + 1 : ℕ) : ℝ)
  let Nthr : ℕ := Nat.ceil (Real.exp ((Wn : ℝ) + 1))
  let L₀ : ℕ := max (max 12 Nthr) Nlog
  obtain ⟨N₀, hScale⟩ := phase_scale_bounds B L₀ W hW
  refine ⟨1000000, N₀, ?_⟩
  intro N hN Q hQ hQlog X hXlo hXhi b hb hbW hAmen c₀ hc₀ α hα g hg
  change (Q : ℝ) ≤ Real.log N ^ B at hQlog
  change FreqAdapted false α W N A B Q at hα
  obtain ⟨hXL₀, hX12, h3QN, hlogNle, hKWle, hElog⟩ :=
    hScale N Q X hN hQ hQlog hXlo hXhi
  have hX1 : 1 < X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hXge1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hlogXpos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast hX1)
  have hlogXge1 : 1 ≤ Real.log (X : ℝ) := by
    have hX3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 3 ≤ X by omega)
    have hlog := Real.log_le_log (Real.exp_pos 1)
      (le_trans (le_of_lt Real.exp_one_lt_three) hX3)
    rwa [Real.log_exp] at hlog
  have hNgeX_real : (X : ℝ) ≤ (N : ℝ) := by
    have hQr : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    have hXhiR : 3 * (Q : ℝ) * (X : ℝ) ≤ (N : ℝ) + 3 * (Q : ℝ) := by
      exact_mod_cast hXhi
    have hXr : (12 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX12
    have hnonneg : 0 ≤ ((Q : ℝ) - 1) * ((X : ℝ) - 1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hQr, hXr, hXhiR, hnonneg]
  have hNgeX : X ≤ N := by exact_mod_cast hNgeX_real
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogNpos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlogNge_logX : Real.log (X : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hXpos hNgeX_real
  have hNthr_le : Nthr ≤ N := by
    have h1 : Nthr ≤ max 12 Nthr := le_max_right _ _
    have h2 : max 12 Nthr ≤ L₀ := le_max_left _ _
    exact le_trans (le_trans (le_trans h1 h2) hXL₀) hNgeX
  have hlogN_ge_W : (Wn : ℝ) + 1 ≤ Real.log (N : ℝ) := by
    have hceil : Real.exp ((Wn : ℝ) + 1) ≤ (Nthr : ℝ) := by
      dsimp only [Nthr]
      exact Nat.le_ceil _
    have hNthrR : (Nthr : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNthr_le
    have hExp : Real.exp ((Wn : ℝ) + 1) ≤ (N : ℝ) := le_trans hceil hNthrR
    calc (Wn : ℝ) + 1 = Real.log (Real.exp ((Wn : ℝ) + 1)) := (Real.log_exp _).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) hExp
  have hlogNp_gt_W : (Wn : ℝ) < (Real.log (N : ℝ)) ^ A := by
    have hlogN1 : 1 ≤ Real.log (N : ℝ) := by linarith [hlogN_ge_W, hWnR1]
    have hpow := pow_le_pow_right₀ hlogN1 (by omega : 1 ≤ A)
    have hpow' : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ A := by simpa using hpow
    linarith
  unfold FreqAdapted at hα
  obtain ⟨a, q, εk, hαeq, hcop, hq1, hqle, hεk, hminor⟩ := hα
  simp only [Bool.false_eq_true, ite_false] at hminor
  have hqpos : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  let P : ℤ := (Q : ℤ) * W * a
  let θ : ℝ := (P : ℝ) / (q : ℝ)
  have hQα : (Q : ℝ) * α = θ + (Q : ℝ) * εk := by
    dsimp only [θ, P]
    rw [hαeq]
    push_cast
    field_simp [hqR.ne']
  have hθ_not_int : ∀ m : ℤ, θ ≠ (m : ℝ) := by
    intro m hm
    have hPq : (P : ℝ) = (m : ℝ) * (q : ℝ) := by
      dsimp only [θ] at hm
      have h := congrArg (fun x : ℝ => x * (q : ℝ)) hm
      field_simp [hqR.ne'] at h
      simpa [mul_comm] using h
    have hPint : P = m * (q : ℤ) := by
      have hPq' : (P : ℝ) = ((m * (q : ℤ) : ℤ) : ℝ) := by
        rw [hPq]
        push_cast
        ring
      exact_mod_cast hPq'
    have hqZ_dvd_P : (q : ℤ) ∣ (Q : ℤ) * W * a := by
      refine ⟨m, ?_⟩
      dsimp only [P] at hPint
      rw [hPint]
      ring
    have hqZ_dvd_QW : (q : ℤ) ∣ (Q : ℤ) * W := by
      have h1 : (q : ℤ) ∣ ((Q : ℤ) * W) * a := by
        simpa [mul_assoc] using hqZ_dvd_P
      exact hcop.symm.dvd_of_dvd_mul_right h1
    have hdivN : q ∣ Q * Wn := by
      have hZ : (q : ℤ) ∣ ((Q * Wn : ℕ) : ℤ) := by
        have hcast : ((Q * Wn : ℕ) : ℤ) = (Q : ℤ) * W := by
          push_cast
          rw [hWn_cast]
        rw [hcast]
        exact hqZ_dvd_QW
      exact Int.natCast_dvd_natCast.mp hZ
    have hdvdW : q / Nat.gcd q (Q ^ 2) ∣ Wn :=
      div_gcd_sq_dvd_of_dvd_mul_k7q2 hqpos (by omega : 0 < Q) hWn_pos hdivN
    have hq0leWn : q / Nat.gcd q (Q ^ 2) ≤ Wn :=
      Nat.le_of_dvd hWn_pos hdvdW
    have hq0ge : (Real.log (N : ℝ)) ^ A ≤ ((q / Nat.gcd q (Q ^ 2) : ℕ) : ℝ) := by
      have hgpos : 0 < Nat.gcd q (Q ^ 2) := Nat.gcd_pos_of_pos_left _ hqpos
      have hgdvd : Nat.gcd q (Q ^ 2) ∣ q := Nat.gcd_dvd_left _ _
      have hcastdiv : (q : ℝ) / (Nat.gcd q (Q ^ 2) : ℝ) =
          ((q / Nat.gcd q (Q ^ 2) : ℕ) : ℝ) := by
        have hmul : (Nat.gcd q (Q ^ 2)) * (q / Nat.gcd q (Q ^ 2)) = q :=
          Nat.mul_div_cancel' hgdvd
        have hgR : (Nat.gcd q (Q ^ 2) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr hgpos.ne'
        field_simp [hgR]
        exact_mod_cast hmul.symm
      rw [← hcastdiv]
      exact hminor
    have hq0leWnR : ((q / Nat.gcd q (Q ^ 2) : ℕ) : ℝ) ≤ (Wn : ℝ) := by
      exact_mod_cast hq0leWn
    linarith [hlogNp_gt_W, hq0ge, hq0leWnR]
  have hθ_dist : (1 : ℝ) / (q : ℝ) ≤ distInt θ :=
    distInt_rat_ge_inv_k7q2 P hqpos (by simpa [θ] using hθ_not_int)
  have hQWLN : (2 : ℝ) * (Q : ℝ) * (W : ℝ) * (Real.log (N : ℝ)) ^ (100 * B) ≤ (N : ℝ) := by
    have hlogpow_le : (Real.log (N : ℝ)) ^ (100 * B) ≤
        (3 : ℝ) ^ (100 * B) * (Real.log (X : ℝ)) ^ (100 * B) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hlogNpos.le hlogNle _
    have hstep1 : (2 : ℝ) * (Q : ℝ) * (W : ℝ) * (Real.log (N : ℝ)) ^ (100 * B)
        ≤ (2 : ℝ) * (Q : ℝ) * (W : ℝ) *
            ((3 : ℝ) ^ (100 * B) * (Real.log (X : ℝ)) ^ (100 * B)) := by
      apply mul_le_mul_of_nonneg_left hlogpow_le
      positivity
    have hNlogleX : Nlog ≤ X := by
      have h1 : Nlog ≤ L₀ := le_max_right _ _
      exact le_trans h1 hXL₀
    have hbound := hNlog X hNlogleX
    rw [Real.rpow_natCast] at hbound
    have hsqrt_le : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
      rw [Real.sqrt_le_self_iff]
      right
      exact_mod_cast (show 1 ≤ X by omega)
    have hXbound : (2 : ℝ) * (3 : ℝ) ^ (100 * B) *
        (Real.log (X : ℝ)) ^ (101 * B + 1) ≤ (X : ℝ) :=
      le_trans hbound hsqrt_le
    have hstep2 : (2 : ℝ) * (Q : ℝ) * (W : ℝ) *
        ((3 : ℝ) ^ (100 * B) * (Real.log (X : ℝ)) ^ (100 * B))
        ≤ (2 : ℝ) * (3 : ℝ) ^ (100 * B) *
            ((Real.log (X : ℝ)) ^ (B + 1) * (Real.log (X : ℝ)) ^ (100 * B)) := by
      have hcoef : (0 : ℝ) ≤ 2 * (3 : ℝ) ^ (100 * B) := by positivity
      have h3 := mul_le_mul_of_nonneg_left hKWle hcoef
      have hlogpow_nonneg : (0 : ℝ) ≤ (Real.log (X : ℝ)) ^ (100 * B) :=
        pow_nonneg hlogXpos.le _
      have h4 := mul_le_mul_of_nonneg_right h3 hlogpow_nonneg
      calc (2 : ℝ) * (Q : ℝ) * (W : ℝ) *
              ((3 : ℝ) ^ (100 * B) * (Real.log (X : ℝ)) ^ (100 * B))
          = ((2 : ℝ) * (3 : ℝ) ^ (100 * B) * ((Q : ℝ) * (W : ℝ))) *
              (Real.log (X : ℝ)) ^ (100 * B) := by ring
        _ ≤ ((2 : ℝ) * (3 : ℝ) ^ (100 * B) * (Real.log (X : ℝ)) ^ (B + 1)) *
              (Real.log (X : ℝ)) ^ (100 * B) := h4
        _ = (2 : ℝ) * (3 : ℝ) ^ (100 * B) *
              ((Real.log (X : ℝ)) ^ (B + 1) * (Real.log (X : ℝ)) ^ (100 * B)) := by ring
    have hpowadd : (Real.log (X : ℝ)) ^ (B + 1) * (Real.log (X : ℝ)) ^ (100 * B)
        = (Real.log (X : ℝ)) ^ (101 * B + 1) := by
      rw [← pow_add]
      congr 1
      omega
    calc (2 : ℝ) * (Q : ℝ) * (W : ℝ) * (Real.log (N : ℝ)) ^ (100 * B)
        ≤ (2 : ℝ) * (Q : ℝ) * (W : ℝ) *
            ((3 : ℝ) ^ (100 * B) * (Real.log (X : ℝ)) ^ (100 * B)) := hstep1
      _ ≤ (2 : ℝ) * (3 : ℝ) ^ (100 * B) *
            ((Real.log (X : ℝ)) ^ (B + 1) * (Real.log (X : ℝ)) ^ (100 * B)) := hstep2
      _ = (2 : ℝ) * (3 : ℝ) ^ (100 * B) * (Real.log (X : ℝ)) ^ (101 * B + 1) := by rw [hpowadd]
      _ ≤ (X : ℝ) := hXbound
      _ ≤ (N : ℝ) := hNgeX_real
  have hQε_le : (Q : ℝ) * |εk| ≤ 1 / (2 * (q : ℝ)) := by
    have hεk' : |εk| ≤ (Real.log (N : ℝ)) ^ (100 * B) * (W : ℝ) /
        ((q : ℝ) * (N : ℝ)) := by
      simpa only [Nat.cast_mul] using hεk
    calc (Q : ℝ) * |εk|
        ≤ (Q : ℝ) * ((Real.log (N : ℝ)) ^ (100 * B) * (W : ℝ) /
            ((q : ℝ) * (N : ℝ))) := mul_le_mul_of_nonneg_left hεk' (by positivity)
      _ = ((2 : ℝ) * (Q : ℝ) * (W : ℝ) * (Real.log (N : ℝ)) ^ (100 * B)) /
            (2 * (q : ℝ) * (N : ℝ)) := by
          field_simp [hqR.ne', hNpos.ne']
      _ ≤ 1 / (2 * (q : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (q : ℝ) * (N : ℝ))
            (by positivity : (0 : ℝ) < 2 * (q : ℝ))]
          have hm := mul_le_mul_of_nonneg_left hQWLN (by positivity : (0 : ℝ) ≤ 2 * (q : ℝ))
          nlinarith
  let ξ : ℝ := -((Q : ℝ) * α)
  have hξ_dist : (1 : ℝ) / (2 * (q : ℝ)) ≤ distInt ξ := by
    let t : ℝ := (Q : ℝ) * εk
    have hθt_dist : (1 : ℝ) / (2 * (q : ℝ)) ≤ distInt (θ + t) := by
      have hLipschitz : distInt θ ≤ distInt (θ + t) + |t| := by
        have h1 : distInt θ ≤ |θ - ((round (θ + t) : ℤ) : ℝ)| :=
          round_le θ (round (θ + t))
        have h2 : |θ - ((round (θ + t) : ℤ) : ℝ)| ≤
            |(θ + t) - ((round (θ + t) : ℤ) : ℝ)| + |t| := by
          have heq : θ - ((round (θ + t) : ℤ) : ℝ) =
              ((θ + t) - ((round (θ + t) : ℤ) : ℝ)) - t := by ring
          rw [heq]
          exact abs_sub _ _
        have h3 : |(θ + t) - ((round (θ + t) : ℤ) : ℝ)| = distInt (θ + t) := rfl
        linarith
      have ht_le : |t| ≤ (Q : ℝ) * |εk| := by
        dsimp only [t]
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Q : ℝ))]
      have hdistθ := hθ_dist
      have hhalf : (1 : ℝ) / (2 * (q : ℝ)) = (1 / (q : ℝ)) / 2 := by
        field_simp [hqR.ne']
      linarith [hLipschitz, ht_le, hQε_le]
    have hξ_eq : ξ = -(θ + t) := by
      dsimp only [ξ, t]
      rw [hQα]
    have hneg_le : ∀ y : ℝ, distInt (-y) ≤ distInt y := by
      intro y
      have h1 := round_le (-y) (-round y)
      have h2 : |-y - (((-round y : ℤ)) : ℝ)| = distInt y := by
        have heq : (-y : ℝ) - (((-round y : ℤ)) : ℝ) =
            -(y - ((round y : ℤ) : ℝ)) := by push_cast; ring
        rw [heq, abs_neg]
        rfl
      unfold distInt
      exact le_trans h1 (le_of_eq h2)
    have hneg : distInt (-(θ + t)) = distInt (θ + t) := by
      apply le_antisymm
      · exact hneg_le (θ + t)
      · have h := hneg_le (-(θ + t))
        simpa using h
    rw [hξ_eq, hneg]
    exact hθt_dist
  have hξpos : 0 < distInt ξ :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (2 * (q : ℝ))) hξ_dist
  let ρ : ℝ := 1 / 2 - 10 * ε
  have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; linarith
  have hρ1 : ρ ≤ 1 := by dsimp only [ρ]; linarith
  let D : ℕ := ⌊(X : ℝ) ^ ρ⌋₊
  let Y : ℕ := ⌊(X : ℝ) ^ ((9 : ℝ) / 10)⌋₊
  have hD1 : 1 ≤ D := by
    dsimp only [D]
    exact Nat.le_floor (n := 1) (by simpa using Real.one_le_rpow hXge1R hρ0)
  have hXpowρ_leX : (X : ℝ) ^ ρ ≤ (X : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le hXge1R hρ1
    simpa [Real.rpow_one] using h
  have hDleX : D ≤ X := by
    have hDreal : (D : ℝ) ≤ (X : ℝ) := by
      dsimp only [D]
      have hfloorle : ((⌊(X : ℝ) ^ ρ⌋₊ : ℕ) : ℝ) ≤ (X : ℝ) ^ ρ :=
        Nat.floor_le (Real.rpow_nonneg hXpos.le _)
      exact hfloorle.trans hXpowρ_leX
    exact_mod_cast hDreal
  have hY1 : 1 ≤ Y := by
    dsimp only [Y]
    exact Nat.le_floor (n := 1) (by
      have h := Real.one_le_rpow hXge1R (show (0 : ℝ) ≤ (9 : ℝ) / 10 by norm_num)
      simpa using h)
  have hXpow9_leX : (X : ℝ) ^ ((9 : ℝ) / 10) ≤ (X : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le hXge1R
      (by norm_num : ((9 : ℝ) / 10) ≤ 1)
    simpa [Real.rpow_one] using h
  have hYleX : Y ≤ X := by
    have hYreal : (Y : ℝ) ≤ (X : ℝ) := by
      dsimp only [Y]
      have hfloorle : ((⌊(X : ℝ) ^ ((9 : ℝ) / 10)⌋₊ : ℕ) : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 10) :=
        Nat.floor_le (Real.rpow_nonneg hXpos.le _)
      exact hfloorle.trans hXpow9_leX
    exact_mod_cast hYreal
  have hYposR : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hlogY_le_logX : Real.log (Y : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log hYposR (by exact_mod_cast hYleX)
  have hlogY_nonneg : 0 ≤ Real.log (Y : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hY1)
  let K : ℤ := (Q : ℤ) * W
  let c : ℤ := W * (c₀ : ℤ) + b
  have hKpos : 0 < K := by
    dsimp only [K]
    apply mul_pos
    · exact_mod_cast (show (0 : ℤ) < (Q : ℤ) by exact_mod_cast hQ)
    · exact hW
  have hKge1int : (1 : ℤ) ≤ K := by omega
  have hKge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hKge1int
  have hKreal : (K : ℝ) = (Q : ℝ) * (W : ℝ) := by
    dsimp only [K]
    push_cast
    ring
  change ∑ d ∈ linArcModuli K X ρ,
      ‖linArcModel K c X (fun m : ℕ => eC (ξ * (m : ℝ))) g d‖
      ≤ (1000000 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ^ 200
  have hℓ_bound : ∀ ℓ ∈ Finset.Icc 1 Y,
      ‖∑ n ∈ win X, eC (ξ * (n : ℝ)) / linArcDenominator K ℓ n‖
        ≤ 10 / ((ℓ : ℝ) * Real.log (X : ℝ) * distInt ξ) := by
    intro ℓ hℓmem
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓmem).1
    have hℓY : ℓ ≤ Y := (Finset.mem_Icc.mp hℓmem).2
    have hℓlepow : (ℓ : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 10) := by
      have h1 : (ℓ : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hℓY
      have h2 : (Y : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 10) := by
        dsimp only [Y]
        exact Nat.floor_le (Real.rpow_nonneg hXpos.le _)
      exact h1.trans h2
    exact linArcPhase_sum_le_k7q2 K ℓ X ξ hKge1int hℓ1 hℓlepow hX12 hξpos
  let Sfun : ℕ → ℂ := fun ℓ => ∑ n ∈ win X,
      eC (ξ * (n : ℝ)) / linArcDenominator K ℓ n
  let T : ℝ := ∑ ℓ ∈ Finset.Icc 1 Y,
      ‖g ℓ‖ * (10 / ((ℓ : ℝ) * Real.log (X : ℝ) * distInt ξ))
  have hT_nonneg : 0 ≤ T := by
    dsimp only [T]
    apply Finset.sum_nonneg
    intro ℓ hℓ
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
    have hdiv : 0 ≤ 10 / ((ℓ : ℝ) * Real.log (X : ℝ) * distInt ξ) :=
      div_nonneg (by norm_num) (by positivity)
    exact mul_nonneg (norm_nonneg _) hdiv
  have hlinArcModel_le : ∀ d ∈ linArcModuli K X ρ,
      ‖linArcModel K c X (fun m : ℕ => eC (ξ * (m : ℝ))) g d‖
        ≤ ‖linArcModelCoeff K c d‖ * T := by
    intro d hd
    have hscales_sub : linArcScales K c X d ⊆ Finset.Icc 1 Y := by
      intro ℓ hℓ
      dsimp only [linArcScales, Y] at hℓ ⊢
      exact (Finset.mem_filter.mp hℓ).1
    have hmodel_eq : linArcModel K c X (fun m : ℕ => eC (ξ * (m : ℝ))) g d =
        ∑ ℓ ∈ linArcScales K c X d, g ℓ * (linArcModelCoeff K c d * Sfun ℓ) := rfl
    rw [hmodel_eq]
    calc ‖∑ ℓ ∈ linArcScales K c X d, g ℓ * (linArcModelCoeff K c d * Sfun ℓ)‖
        ≤ ∑ ℓ ∈ linArcScales K c X d, ‖g ℓ * (linArcModelCoeff K c d * Sfun ℓ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ ℓ ∈ linArcScales K c X d,
            ‖g ℓ‖ * (‖linArcModelCoeff K c d‖ *
              (10 / ((ℓ : ℝ) * Real.log (X : ℝ) * distInt ξ))) := by
          refine Finset.sum_le_sum fun ℓ hℓ => ?_
          rw [norm_mul, norm_mul]
          have hSb := hℓ_bound ℓ (hscales_sub hℓ)
          have hb := mul_le_mul_of_nonneg_left hSb (norm_nonneg (linArcModelCoeff K c d))
          exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = ‖linArcModelCoeff K c d‖ *
            ∑ ℓ ∈ linArcScales K c X d,
              ‖g ℓ‖ * (10 / ((ℓ : ℝ) * Real.log (X : ℝ) * distInt ξ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro ℓ hℓ
          ring
      _ ≤ ‖linArcModelCoeff K c d‖ * T := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          apply Finset.sum_le_sum_of_subset_of_nonneg hscales_sub
          intro ℓ hℓ _
          have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
          have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
          have hdiv : 0 ≤ 10 / ((ℓ : ℝ) * Real.log (X : ℝ) * distInt ξ) :=
            div_nonneg (by norm_num) (by positivity)
          exact mul_nonneg (norm_nonneg _) hdiv
  have hsum_g := sum_g_div_le_k7q2 hg Y
  have hsum_g_Icc : ∑ ℓ ∈ Finset.Icc 1 Y, ‖g ℓ‖ / (ℓ : ℝ)
      ≤ (Real.log (Y : ℝ)) ^ 2 * (1 + Real.log (Y : ℝ)) ^ 8 := by
    have hIoc : (Finset.Ioc 0 Y : Finset ℕ) = Finset.Icc 1 Y := by
      ext n
      simp only [Finset.mem_Ioc, Finset.mem_Icc]
      omega
    rw [← hIoc]
    exact hsum_g
  have hT_le : T ≤ 2560 * (Real.log (X : ℝ)) ^ 9 / distInt ξ := by
    dsimp only [T]
    have hfac : ∑ ℓ ∈ Finset.Icc 1 Y,
          ‖g ℓ‖ * (10 / ((ℓ : ℝ) * Real.log (X : ℝ) * distInt ξ))
        = (10 / (Real.log (X : ℝ) * distInt ξ)) *
          ∑ ℓ ∈ Finset.Icc 1 Y, ‖g ℓ‖ / (ℓ : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ℓ hℓ
      have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
      have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
      field_simp [hℓpos.ne', hlogXpos.ne', hξpos.ne']
    rw [hfac]
    have hlogYpow_le : (Real.log (Y : ℝ)) ^ 2 * (1 + Real.log (Y : ℝ)) ^ 8
        ≤ (Real.log (X : ℝ)) ^ 2 * (1 + Real.log (X : ℝ)) ^ 8 := by
      have h1 : (Real.log (Y : ℝ)) ^ 2 ≤ (Real.log (X : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlogY_nonneg hlogY_le_logX 2
      have h2 : (1 + Real.log (Y : ℝ)) ≤ (1 + Real.log (X : ℝ)) := by linarith
      have h2n : 0 ≤ 1 + Real.log (Y : ℝ) := by linarith
      have h3 := pow_le_pow_left₀ h2n h2 8
      exact mul_le_mul h1 h3 (pow_nonneg h2n 8) (sq_nonneg _)
    have h1logX : 1 + Real.log (X : ℝ) ≤ 2 * Real.log (X : ℝ) := by linarith
    have hpow2 : (1 + Real.log (X : ℝ)) ^ 8 ≤ (2 * Real.log (X : ℝ)) ^ 8 :=
      pow_le_pow_left₀ (by linarith) h1logX 8
    have hround : (Real.log (X : ℝ)) ^ 2 * (1 + Real.log (X : ℝ)) ^ 8
        ≤ 256 * (Real.log (X : ℝ)) ^ 10 := by
      calc (Real.log (X : ℝ)) ^ 2 * (1 + Real.log (X : ℝ)) ^ 8
          ≤ (Real.log (X : ℝ)) ^ 2 * (2 * Real.log (X : ℝ)) ^ 8 :=
            mul_le_mul_of_nonneg_left hpow2 (sq_nonneg _)
        _ = 256 * (Real.log (X : ℝ)) ^ 10 := by
            rw [mul_pow]
            norm_num
            ring
    have hsum_g_le : ∑ ℓ ∈ Finset.Icc 1 Y, ‖g ℓ‖ / (ℓ : ℝ)
        ≤ 256 * (Real.log (X : ℝ)) ^ 10 :=
      hsum_g_Icc.trans (hlogYpow_le.trans hround)
    have hfactor_nonneg : 0 ≤ 10 / (Real.log (X : ℝ) * distInt ξ) :=
      div_nonneg (by norm_num) (mul_nonneg hlogXpos.le hξpos.le)
    calc (10 / (Real.log (X : ℝ) * distInt ξ)) *
          ∑ ℓ ∈ Finset.Icc 1 Y, ‖g ℓ‖ / (ℓ : ℝ)
        ≤ (10 / (Real.log (X : ℝ) * distInt ξ)) *
            (256 * (Real.log (X : ℝ)) ^ 10) :=
          mul_le_mul_of_nonneg_left hsum_g_le hfactor_nonneg
      _ = 2560 * (Real.log (X : ℝ)) ^ 9 / distInt ξ := by
          field_simp [hlogXpos.ne', hξpos.ne']
          ring
  have hsum_coeff_le : ∑ d ∈ linArcModuli K X ρ, ‖linArcModelCoeff K c d‖
      ≤ 4 * (K : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    have hbase := sum_linArcModuli_coeff_le_k7q2 K c X ρ hKpos
    have hDleXr : Real.log (D : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < D by omega)) (by exact_mod_cast hDleX)
    have hlogDnonneg : 0 ≤ Real.log (D : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hD1)
    have h1logD : 1 + Real.log (D : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      linarith
    have hsq : (1 + Real.log (D : ℝ)) ^ 2 ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by
      have hpow := pow_le_pow_left₀ (by linarith) h1logD 2
      calc (1 + Real.log (D : ℝ)) ^ 2 ≤ (2 * Real.log (X : ℝ)) ^ 2 := hpow
        _ = 4 * (Real.log (X : ℝ)) ^ 2 := by ring
    have hKnonneg : 0 ≤ (K : ℝ) := by exact_mod_cast hKpos.le
    have hbase' : ∑ d ∈ linArcModuli K X ρ, ‖linArcModelCoeff K c d‖
        ≤ (K : ℝ) * (1 + Real.log (D : ℝ)) ^ 2 := by
      simpa only [D] using hbase
    calc ∑ d ∈ linArcModuli K X ρ, ‖linArcModelCoeff K c d‖
        ≤ (K : ℝ) * (1 + Real.log (D : ℝ)) ^ 2 := hbase'
      _ ≤ (K : ℝ) * (4 * (Real.log (X : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq hKnonneg
      _ = 4 * (K : ℝ) * (Real.log (X : ℝ)) ^ 2 := by ring
  have hq_le_bound : (q : ℝ) ≤ 6 * (Q : ℝ) * (X : ℝ) /
      (Real.log (X : ℝ)) ^ (100 * B) := by
    have hNle : (N : ℝ) ≤ 3 * (Q : ℝ) * ((X : ℝ) + 1) := by exact_mod_cast hXlo
    have hXp1 : (X : ℝ) + 1 ≤ 2 * (X : ℝ) := by linarith
    have hNle6 : (N : ℝ) ≤ 6 * (Q : ℝ) * (X : ℝ) := by
      have h1 : 3 * (Q : ℝ) * ((X : ℝ) + 1) ≤ 3 * (Q : ℝ) * (2 * (X : ℝ)) :=
        mul_le_mul_of_nonneg_left hXp1 (by positivity)
      calc (N : ℝ) ≤ 3 * (Q : ℝ) * ((X : ℝ) + 1) := hNle
        _ ≤ 3 * (Q : ℝ) * (2 * (X : ℝ)) := h1
        _ = 6 * (Q : ℝ) * (X : ℝ) := by ring
    have hlogXpow_pos : 0 < (Real.log (X : ℝ)) ^ (100 * B) := pow_pos hlogXpos _
    have hden_le : (Real.log (X : ℝ)) ^ (100 * B) ≤ (Real.log (N : ℝ)) ^ (100 * B) :=
      pow_le_pow_left₀ hlogXpos.le hlogNge_logX _
    have hqle' : (q : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ (100 * B) := by
      simpa only [Nat.cast_mul] using hqle
    have hstep : (N : ℝ) / (Real.log (N : ℝ)) ^ (100 * B)
        ≤ (6 * (Q : ℝ) * (X : ℝ)) / (Real.log (X : ℝ)) ^ (100 * B) := by
      rw [div_le_div_iff₀ (pow_pos hlogNpos _) hlogXpow_pos]
      have h1 : (N : ℝ) * (Real.log (X : ℝ)) ^ (100 * B)
          ≤ (6 * (Q : ℝ) * (X : ℝ)) * (Real.log (X : ℝ)) ^ (100 * B) := by
        have h := mul_le_mul_of_nonneg_left hNle6 (pow_nonneg hlogXpos.le (100 * B))
        simpa [mul_comm] using h
      have h2 := mul_le_mul_of_nonneg_left hden_le (by positivity : (0 : ℝ) ≤ 6 * (Q : ℝ) * (X : ℝ))
      calc (N : ℝ) * (Real.log (X : ℝ)) ^ (100 * B)
          ≤ (6 * (Q : ℝ) * (X : ℝ)) * (Real.log (X : ℝ)) ^ (100 * B) := h1
        _ ≤ (6 * (Q : ℝ) * (X : ℝ)) * (Real.log (N : ℝ)) ^ (100 * B) := h2
    exact hqle'.trans hstep
  have hQ_le : (Q : ℝ) ≤ (Real.log (X : ℝ)) ^ (B + 1) := by
    have hQnonneg : 0 ≤ (Q : ℝ) := by positivity
    have hWle := mul_le_mul_of_nonneg_left hWreal1 hQnonneg
    have h1 : (Q : ℝ) ≤ (Q : ℝ) * (W : ℝ) := by simpa using hWle
    exact h1.trans hKWle
  have hKQ_le : (K : ℝ) * (Q : ℝ) ≤ (Real.log (X : ℝ)) ^ (2 * B + 2) := by
    rw [hKreal]
    calc ((Q : ℝ) * (W : ℝ)) * (Q : ℝ)
        ≤ ((Real.log (X : ℝ)) ^ (B + 1)) * ((Real.log (X : ℝ)) ^ (B + 1)) :=
          mul_le_mul hKWle hQ_le (by positivity) (pow_nonneg hlogXpos.le _)
      _ = (Real.log (X : ℝ)) ^ (2 * B + 2) := by
          rw [← pow_add]
          congr 1
          omega
  have hKq_le : (K : ℝ) * (q : ℝ) ≤
      6 * (Real.log (X : ℝ)) ^ (2 * B + 2) * (X : ℝ) /
        (Real.log (X : ℝ)) ^ (100 * B) := by
    calc (K : ℝ) * (q : ℝ)
        ≤ (K : ℝ) * (6 * (Q : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ (100 * B)) :=
          mul_le_mul_of_nonneg_left hq_le_bound (by exact_mod_cast hKpos.le)
      _ = 6 * ((K : ℝ) * (Q : ℝ)) * (X : ℝ) / (Real.log (X : ℝ)) ^ (100 * B) := by ring
      _ ≤ 6 * (Real.log (X : ℝ)) ^ (2 * B + 2) * (X : ℝ) /
            (Real.log (X : ℝ)) ^ (100 * B) := by
          apply div_le_div_of_nonneg_right _ (pow_nonneg hlogXpos.le _)
          apply mul_le_mul_of_nonneg_right _ (by positivity : (0 : ℝ) ≤ (X : ℝ))
          have h := mul_le_mul_of_nonneg_left hKQ_le (by norm_num : (0 : ℝ) ≤ 6)
          simpa [mul_assoc] using h
  have hdist_inv_le : 1 / distInt ξ ≤ 2 * (q : ℝ) := by
    have h1 : (1 : ℝ) ≤ (2 * (q : ℝ)) * distInt ξ := by
      have h2 := mul_le_mul_of_nonneg_left hξ_dist (by positivity : (0 : ℝ) ≤ 2 * (q : ℝ))
      have h3 : (2 * (q : ℝ)) * (1 / (2 * (q : ℝ))) = 1 := by
        field_simp [hqR.ne']
      linarith
    rw [div_le_iff₀ hξpos]
    linarith
  have hratio_le : (Real.log (X : ℝ)) ^ (2 * B + 13) /
      (Real.log (X : ℝ)) ^ (100 * B) ≤ 1 / (Real.log (X : ℝ)) ^ 200 := by
    have hpos200 : 0 < (Real.log (X : ℝ)) ^ 200 := pow_pos hlogXpos _
    have hposSub : 0 < (Real.log (X : ℝ)) ^ (100 * B - 200) := pow_pos hlogXpos _
    have hsplit : (Real.log (X : ℝ)) ^ (100 * B) =
        (Real.log (X : ℝ)) ^ 200 * (Real.log (X : ℝ)) ^ (100 * B - 200) := by
      have hexp : 200 + (100 * B - 200) = 100 * B := by omega
      rw [← pow_add, hexp]
    have hpow_le : (Real.log (X : ℝ)) ^ (2 * B + 13) ≤
        (Real.log (X : ℝ)) ^ (100 * B - 200) := by
      apply pow_le_pow_right₀ hlogXge1
      omega
    rw [hsplit]
    have hnum_le : (Real.log (X : ℝ)) ^ (2 * B + 13) /
        (Real.log (X : ℝ)) ^ (100 * B - 200) ≤ 1 := by
      rw [div_le_one hposSub]
      exact hpow_le
    have hrew : (Real.log (X : ℝ)) ^ (2 * B + 13) /
        ((Real.log (X : ℝ)) ^ 200 * (Real.log (X : ℝ)) ^ (100 * B - 200)) =
        ((Real.log (X : ℝ)) ^ (2 * B + 13) /
          (Real.log (X : ℝ)) ^ (100 * B - 200)) / (Real.log (X : ℝ)) ^ 200 := by
      field_simp [hpos200.ne', hposSub.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_right hnum_le hpos200.le
  have hLHS_le1 : ∑ d ∈ linArcModuli K X ρ,
      ‖linArcModel K c X (fun m : ℕ => eC (ξ * (m : ℝ))) g d‖
      ≤ (4 * (K : ℝ) * (Real.log (X : ℝ)) ^ 2) * T := by
    calc ∑ d ∈ linArcModuli K X ρ,
          ‖linArcModel K c X (fun m : ℕ => eC (ξ * (m : ℝ))) g d‖
        ≤ ∑ d ∈ linArcModuli K X ρ, ‖linArcModelCoeff K c d‖ * T :=
          Finset.sum_le_sum hlinArcModel_le
      _ = (∑ d ∈ linArcModuli K X ρ, ‖linArcModelCoeff K c d‖) * T := by
          rw [Finset.sum_mul]
      _ ≤ (4 * (K : ℝ) * (Real.log (X : ℝ)) ^ 2) * T :=
          mul_le_mul_of_nonneg_right hsum_coeff_le hT_nonneg
  have hKlog_nonneg : 0 ≤ 4 * (K : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    have hKnonneg : 0 ≤ (K : ℝ) := by exact_mod_cast hKpos.le
    positivity
  have hfinal : ∑ d ∈ linArcModuli K X ρ,
      ‖linArcModel K c X (fun m : ℕ => eC (ξ * (m : ℝ))) g d‖
      ≤ 122880 * (X : ℝ) / (Real.log (X : ℝ)) ^ 200 := by
    have hlogpow_nonneg : 0 ≤ (Real.log (X : ℝ)) ^ 11 := pow_nonneg hlogXpos.le _
    have hcoef : 0 ≤ 10240 * (K : ℝ) * (Real.log (X : ℝ)) ^ 11 := by
      have hKnonneg : 0 ≤ (K : ℝ) := by exact_mod_cast hKpos.le
      positivity
    have hEqStep : 20480 * (6 * (Real.log (X : ℝ)) ^ (2 * B + 2) * (X : ℝ) /
          (Real.log (X : ℝ)) ^ (100 * B)) * (Real.log (X : ℝ)) ^ 11
        = 122880 * (X : ℝ) * ((Real.log (X : ℝ)) ^ (2 * B + 13) /
            (Real.log (X : ℝ)) ^ (100 * B)) := by
      have hpow : (Real.log (X : ℝ)) ^ (2 * B + 2) * (Real.log (X : ℝ)) ^ 11 =
          (Real.log (X : ℝ)) ^ (2 * B + 13) := by
        rw [← pow_add]
      calc 20480 * (6 * (Real.log (X : ℝ)) ^ (2 * B + 2) * (X : ℝ) /
              (Real.log (X : ℝ)) ^ (100 * B)) * (Real.log (X : ℝ)) ^ 11
          = 122880 * (X : ℝ) *
              ((Real.log (X : ℝ)) ^ (2 * B + 2) * (Real.log (X : ℝ)) ^ 11) /
              (Real.log (X : ℝ)) ^ (100 * B) := by ring
        _ = 122880 * (X : ℝ) * ((Real.log (X : ℝ)) ^ (2 * B + 13) /
              (Real.log (X : ℝ)) ^ (100 * B)) := by
            rw [hpow]
            ring
    calc ∑ d ∈ linArcModuli K X ρ,
          ‖linArcModel K c X (fun m : ℕ => eC (ξ * (m : ℝ))) g d‖
        ≤ (4 * (K : ℝ) * (Real.log (X : ℝ)) ^ 2) * T := hLHS_le1
      _ ≤ (4 * (K : ℝ) * (Real.log (X : ℝ)) ^ 2) *
            (2560 * (Real.log (X : ℝ)) ^ 9 / distInt ξ) :=
          mul_le_mul_of_nonneg_left hT_le hKlog_nonneg
      _ = 10240 * (K : ℝ) * (Real.log (X : ℝ)) ^ 11 / distInt ξ := by
          field_simp [hξpos.ne']
          ring
      _ = 10240 * (K : ℝ) * (Real.log (X : ℝ)) ^ 11 * (1 / distInt ξ) := by ring
      _ ≤ 10240 * (K : ℝ) * (Real.log (X : ℝ)) ^ 11 * (2 * (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hdist_inv_le hcoef
      _ = 20480 * ((K : ℝ) * (q : ℝ)) * (Real.log (X : ℝ)) ^ 11 := by ring
      _ ≤ 20480 * (6 * (Real.log (X : ℝ)) ^ (2 * B + 2) * (X : ℝ) /
            (Real.log (X : ℝ)) ^ (100 * B)) * (Real.log (X : ℝ)) ^ 11 := by
          have hmul := mul_le_mul_of_nonneg_left hKq_le
            (by positivity : (0 : ℝ) ≤ 20480 * (Real.log (X : ℝ)) ^ 11)
          simpa [mul_assoc, mul_comm, mul_left_comm] using hmul
      _ = 122880 * (X : ℝ) * ((Real.log (X : ℝ)) ^ (2 * B + 13) /
            (Real.log (X : ℝ)) ^ (100 * B)) := hEqStep
      _ ≤ 122880 * (X : ℝ) * (1 / (Real.log (X : ℝ)) ^ 200) :=
          mul_le_mul_of_nonneg_left hratio_le (by positivity)
      _ = 122880 * (X : ℝ) / (Real.log (X : ℝ)) ^ 200 := by ring
  calc ∑ d ∈ linArcModuli K X ρ,
        ‖linArcModel K c X (fun m : ℕ => eC (ξ * (m : ℝ))) g d‖
      ≤ 122880 * (X : ℝ) / (Real.log (X : ℝ)) ^ 200 := hfinal
    _ ≤ (1000000 : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 200 := by
        apply div_le_div_of_nonneg_right
        · apply mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        · positivity


/-- CONDITIONAL on the prime convolution and model estimates of Section 10.5. -/
theorem phaseLinMinor_of_parts
    (hPrime : type_of% @leaf_P06_linear_minor_prime)
    (hModel : type_of% @leaf_P06_linear_minor_model) : PhaseLin false := by
  obtain ⟨εP, hεP, hPrime⟩ := hPrime
  obtain ⟨εM, hεM, hModel⟩ := hModel
  refine ⟨min εP εM, lt_min hεP hεM, ?_⟩
  intro ε hε hεmax Cc
  obtain ⟨AP, hPrime⟩ := hPrime ε hε (hεmax.trans (min_le_left _ _)) Cc
  obtain ⟨AM, hModel⟩ := hModel ε hε (hεmax.trans (min_le_right _ _)) Cc
  refine ⟨max AP AM, ?_⟩
  intro A hA J w hJ hw
  obtain ⟨CP, NP, hPrime⟩ := hPrime A ((le_max_left _ _).trans hA) J w hJ hw
  obtain ⟨CM, NM, hModel⟩ := hModel A ((le_max_right _ _).trans hA) J w hJ hw
  refine ⟨CP + CM, max NP NM, ?_⟩
  intro N hN Q hQ hQlog X hXlo hXhi b hb hbW hAmen c₀ hc₀ α hα g hg
  have hp := hPrime N ((le_max_left _ _).trans hN) Q hQ hQlog X hXlo hXhi b hb hbW
    hAmen c₀ hc₀ α hα g hg
  have hm := hModel N ((le_max_right _ _).trans hN) Q hQ hQlog X hXlo hXhi b hb hbW
    hAmen c₀ hc₀ α hα g hg
  let K := (Q : ℤ) * WW J w
  let c := WW J w * c₀ + b
  let u := fun m : ℕ => eC (-((Q : ℝ) * α) * m)
  let S := linArcModuli K X (1 / 2 - 10 * ε)
  change ∑ d ∈ S, ‖discLin K c X u g d‖ ≤ _
  simp_rw [discLin_eq_prime_sub_model]
  calc
    _ ≤ ∑ d ∈ S, (‖linArcPrime K c X u g d‖ + ‖linArcModel K c X u g d‖) :=
      sum_le_sum fun d _ => norm_sub_le _ _
    _ ≤ CP * X / Real.log X ^ 200 + CM * X / Real.log X ^ 200 := by
      rw [sum_add_distrib]
      exact add_le_add hp hm
    _ = _ := by ring

end P06
end LeanLab.Teravainen2016

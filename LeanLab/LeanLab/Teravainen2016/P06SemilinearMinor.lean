/-
Teräväinen, arXiv:1611.08585v2, Section 10.4, pages 40 to 43.
The prime exponential sum and the reciprocal-logarithm model are separate estimates.
AI wrote the Lean code. Goldbach is open.
-/

import LeanLab.Teravainen2016.P06Hypotheses

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016
namespace P06

/-- Moduli of the semilinear estimate in Hypothesis 6.4. -/
noncomputable def semArcModuli (K : ℤ) (X : ℕ) (ρ σ : ℝ) : Finset ℕ :=
  (range (⌊(X : ℝ) ^ ρ⌋₊ + 1)).filter (fun d : ℕ =>
    SemilinearSupport false ((X : ℝ) ^ ρ) ((X : ℝ) ^ (1 / σ)) d ∧ IsCoprime (d : ℤ) K)

/-- Prime term in display 10.1 before subtracting the expected value. -/
noncomputable def semArcPrime (K b : ℤ) (X : ℕ) (u : ℕ → ℂ) (d : ℕ) : ℂ :=
  ∑ n ∈ (win X).filter (fun n : ℕ =>
    (K * (n : ℤ) + b).toNat.Prime ∧ (d : ℤ) ∣ K * (n : ℤ) + b - 1), u n

/-- Reciprocal-logarithm term in display 10.1. -/
noncomputable def semArcModel (K : ℤ) (X : ℕ) (u : ℕ → ℂ) (d : ℕ) : ℂ :=
  (((1 / (Nat.totient d : ℝ)) * ((K : ℝ) / (Nat.totient K.natAbs : ℝ)) : ℝ) : ℂ) *
    ∑ n ∈ win X, u n / ((Real.log ((K : ℝ) * n) : ℝ) : ℂ)

/-- LEAF. CONDITIONAL. Published estimate from Section 10.4, pages 41 to 43, after displays 10.11 and 10.12.
The prime term uses the Vaughan decomposition and the three Type II cases. -/
theorem leaf_P06_semilinear_minor_prime :
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → ∀ Cc : ℕ, ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
    ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∃ Cst : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
    ∀ X : ℕ, N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
    ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b → ∀ c₀ ∈ QRes Q (WW J w) b,
    ∀ α : ℝ, FreqAdapted false α (WW J w) N A (A * (3 * Cc) ^ Cc) Q →
      ∑ d ∈ semArcModuli ((Q : ℤ) * WW J w) X (3 / 7 - 10 * ε) (3 + ε),
        ‖semArcPrime ((Q : ℤ) * WW J w) (WW J w * c₀ + b) X
          (fun m : ℕ => eC (-((Q : ℝ) * α) * m)) d‖ ≤ Cst * X / Real.log X ^ 200 := by
  sorry

private theorem antitone_weighted_additive_sum_le_c0318z (α : ℝ) (hα : 0 < distInt α)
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

private theorem totient_mul_card_divisors_ge_c0318z :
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

private theorem inv_totient_le_card_divisors_div_c0318z (n : ℕ) :
    (1 : ℝ) / (Nat.totient n : ℝ) ≤
      ((Nat.divisors n).card : ℝ) / (n : ℝ) := by
  by_cases hn : n = 0
  · subst n; simp
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hnat := totient_mul_card_divisors_ge_c0318z n
  have hR : (n : ℝ) ≤ (Nat.totient n : ℝ) * ((Nat.divisors n).card : ℝ) := by
    exact_mod_cast hnat
  have hphi : (0 : ℝ) < (Nat.totient n : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hnpos
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  rw [div_le_div_iff₀ hphi hnR]
  nlinarith [hR]

private theorem sum_tau_div_le_c0318z (D : ℕ) :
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


private theorem sum_inv_totient_le_c0318z (D : ℕ) :
    ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (Nat.totient d : ℝ)
      ≤ (1 + Real.log D) ^ 2 := by
  calc
    ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (Nat.totient d : ℝ)
        ≤ ∑ d ∈ Finset.Icc 1 D, ((Nat.divisors d).card : ℝ) / (d : ℝ) :=
          Finset.sum_le_sum fun d _ => inv_totient_le_card_divisors_div_c0318z d
    _ = ∑ d ∈ Finset.Ioc 0 D, ((Nat.divisors d).card : ℝ) / (d : ℝ) := by
          have hIoc : (Finset.Ioc 0 D : Finset ℕ) = Finset.Icc 1 D := by
            ext n
            simp only [Finset.mem_Ioc, Finset.mem_Icc]
            omega
          rw [hIoc]
    _ ≤ (1 + Real.log D) ^ 2 := sum_tau_div_le_c0318z D


private theorem div_gcd_sq_dvd_of_dvd_mul_c0318z {q Q Wn : ℕ}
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

private theorem distInt_rat_ge_inv_c0318z (P : ℤ) {q : ℕ} (hq : 0 < q)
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

/-- The semilinear model sum over `win X` with weight `1 / log (K n)`. -/
private theorem semArcPhase_sum_le_c0318z (K : ℤ) (X : ℕ) (ξ : ℝ)
    (hK : 1 ≤ K) (hX12 : 12 ≤ X) (hξ : 0 < distInt ξ) :
    ‖∑ n ∈ win X, eC (ξ * (n : ℝ)) / ((Real.log ((K : ℝ) * n) : ℝ) : ℂ)‖
      ≤ 1 / (Real.log (X : ℝ) * distInt ξ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hXgt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hlogXpos : 0 < Real.log (X : ℝ) := Real.log_pos hXgt1
  have hX12R : (12 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX12
  have hKge1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKposR : (0 : ℝ) < (K : ℝ) := by linarith
  let w : ℕ → ℝ := fun j => 1 / Real.log ((K : ℝ) * ((X + j : ℕ) : ℝ))
  have hdenpos_j : ∀ j : ℕ, 0 < Real.log ((K : ℝ) * ((X + j : ℕ) : ℝ)) := by
    intro j
    have hXle : (X : ℝ) ≤ ((X + j : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right X j
    have hKX : (X : ℝ) ≤ (K : ℝ) * ((X + j : ℕ) : ℝ) := by
      have h := mul_le_mul hKge1R hXle hXpos.le hKposR.le
      simpa using h
    have hge : (1 : ℝ) < (K : ℝ) * ((X + j : ℕ) : ℝ) := by linarith
    exact Real.log_pos hge
  have hw_nonneg : ∀ j, 0 ≤ w j := by
    intro j
    dsimp only [w]
    exact div_nonneg zero_le_one (hdenpos_j j).le
  have hw_antitone : Antitone w := by
    intro i j hij
    dsimp only [w]
    have hXi : X + i ≤ X + j := Nat.add_le_add_left hij X
    have hpos_i : 0 < (K : ℝ) * ((X + i : ℕ) : ℝ) := by
      have hXle : (X : ℝ) ≤ ((X + i : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right X i
      have hKX : (X : ℝ) ≤ (K : ℝ) * ((X + i : ℕ) : ℝ) := by
        have h := mul_le_mul hKge1R hXle hXpos.le hKposR.le
        simpa using h
      linarith
    have hle : (K : ℝ) * ((X + i : ℕ) : ℝ) ≤ (K : ℝ) * ((X + j : ℕ) : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hKposR.le
      exact_mod_cast hXi
    have hlog_le := Real.log_le_log hpos_i hle
    exact one_div_le_one_div_of_le (hdenpos_j i) hlog_le
  have hw0_le : w 0 ≤ 1 / Real.log (X : ℝ) := by
    dsimp only [w]
    have h0 : ((X + 0 : ℕ) : ℝ) = (X : ℝ) := by simp
    have hge : (X : ℝ) ≤ (K : ℝ) * ((X + 0 : ℕ) : ℝ) := by
      rw [h0]
      have h := mul_le_mul_of_nonneg_right hKge1R hXpos.le
      simpa using h
    have hlog_le : Real.log (X : ℝ) ≤ Real.log ((K : ℝ) * ((X + 0 : ℕ) : ℝ)) :=
      Real.log_le_log hXpos hge
    exact one_div_le_one_div_of_le hlogXpos hlog_le
  have hreindex : (∑ n ∈ win X,
        eC (ξ * (n : ℝ)) / ((Real.log ((K : ℝ) * n) : ℝ) : ℂ))
      = eC (ξ * (X : ℝ)) *
        ∑ j ∈ Finset.range X, (w j : ℂ) * eC (ξ * (j : ℝ)) := by
    rw [mul_sum, win, Finset.sum_Ico_eq_sum_range]
    have hsub : 2 * X - X = X := by omega
    rw [hsub]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hpos := hdenpos_j j
    rw [show ξ * ((X + j : ℕ) : ℝ) = ξ * (X : ℝ) + ξ * (j : ℝ) by push_cast; ring,
      efs_eC_add]
    dsimp only [w]
    rw [one_div, Complex.ofReal_inv, div_eq_mul_inv]
    ring
  have hnorm_eq : ‖∑ n ∈ win X,
      eC (ξ * (n : ℝ)) / ((Real.log ((K : ℝ) * n) : ℝ) : ℂ)‖
      = ‖∑ j ∈ Finset.range X, (w j : ℂ) * eC (ξ * (j : ℝ))‖ := by
    rw [hreindex, norm_mul, eC_norm, one_mul]
  have hanti := antitone_weighted_additive_sum_le_c0318z ξ hξ w hw_nonneg hw_antitone X
  calc ‖∑ n ∈ win X,
        eC (ξ * (n : ℝ)) / ((Real.log ((K : ℝ) * n) : ℝ) : ℂ)‖
      = ‖∑ j ∈ Finset.range X, (w j : ℂ) * eC (ξ * (j : ℝ))‖ := hnorm_eq
    _ ≤ w 0 / (2 * distInt ξ) := hanti
    _ ≤ (1 / Real.log (X : ℝ)) / (2 * distInt ξ) :=
        div_le_div_of_nonneg_right hw0_le (by positivity)
    _ = 1 / (2 * (Real.log (X : ℝ) * distInt ξ)) := by
        field_simp [hlogXpos.ne', hξ.ne'] <;> ring
    _ ≤ 1 / (Real.log (X : ℝ) * distInt ξ) := by
        have hprod : 0 < Real.log (X : ℝ) * distInt ξ := mul_pos hlogXpos hξ
        apply one_div_le_one_div_of_le hprod
        linarith

/-- LEAF. MEDIUM. Model term of the minor-arc estimate on page 40.
Use `antitone_weighted_additive_sum_le` from MajorArcSummation and
`LeanLab.PNTPort.BV.sum_inv_totient_le` from BV.Helpers. The minor denominator
condition gives the required lower bound on the distance to an integer. -/
theorem leaf_P06_semilinear_minor_model :
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → ∀ Cc : ℕ, ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
    ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∃ Cst : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
    ∀ X : ℕ, N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
    ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b → ∀ c₀ ∈ QRes Q (WW J w) b,
    ∀ α : ℝ, FreqAdapted false α (WW J w) N A (A * (3 * Cc) ^ Cc) Q →
      ∑ d ∈ semArcModuli ((Q : ℤ) * WW J w) X (3 / 7 - 10 * ε) (3 + ε),
        ‖semArcModel ((Q : ℤ) * WW J w) X
          (fun m : ℕ => eC (-((Q : ℝ) * α) * m)) d‖ ≤ Cst * X / Real.log X ^ 200 := by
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
  intro N hN Q hQ hQlog X hXlo hXhi b hb hbW hAmen c₀ hc₀ α hα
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
      div_gcd_sq_dvd_of_dvd_mul_c0318z hqpos (by omega : 0 < Q) hWn_pos hdivN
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
    distInt_rat_ge_inv_c0318z P hqpos (by simpa [θ] using hθ_not_int)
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
  let ρ : ℝ := 3 / 7 - 10 * ε
  have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; linarith [hεle]
  have hρ1 : ρ ≤ 1 := by dsimp only [ρ]; linarith [hε.le]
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

  change ∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
      ‖semArcModel K X (fun m : ℕ => eC (ξ * (m : ℝ))) d‖
      ≤ (1000000 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ^ 200
  have hphase : ‖∑ n ∈ win X,
      eC (ξ * (n : ℝ)) / ((Real.log ((K : ℝ) * n) : ℝ) : ℂ)‖
      ≤ 1 / (Real.log (X : ℝ) * distInt ξ) :=
    semArcPhase_sum_le_c0318z K X ξ hKge1int hX12 hξpos
  have hmodel_le : ∀ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
      ‖semArcModel K X (fun m : ℕ => eC (ξ * (m : ℝ))) d‖
        ≤ (K : ℝ) * ((1 : ℝ) / (Nat.totient d : ℝ)) *
            (1 / (Real.log (X : ℝ) * distInt ξ)) := by
    intro d hd
    have hφd_nonneg : 0 ≤ (1 : ℝ) / (Nat.totient d : ℝ) := by
      by_cases hd0 : Nat.totient d = 0
      · simp [hd0]
      · have hpos : (0 : ℝ) < (Nat.totient d : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero hd0
        positivity
    have hKnonneg : (0 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hKpos.le
    have hφK1 : (1 : ℝ) ≤ (Nat.totient K.natAbs : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (Int.natAbs_pos.mpr hKpos.ne')
    have hratio_le : (K : ℝ) / (Nat.totient K.natAbs : ℝ) ≤ (K : ℝ) :=
      div_le_self hKnonneg hφK1
    have hratio_nonneg : 0 ≤ (K : ℝ) / (Nat.totient K.natAbs : ℝ) :=
      div_nonneg hKnonneg (Nat.cast_nonneg _)
    have hcoef_le : |(1 / (Nat.totient d : ℝ)) *
          ((K : ℝ) / (Nat.totient K.natAbs : ℝ))|
        ≤ (K : ℝ) * ((1 : ℝ) / (Nat.totient d : ℝ)) := by
      rw [abs_of_nonneg (mul_nonneg hφd_nonneg hratio_nonneg)]
      calc (1 / (Nat.totient d : ℝ)) * ((K : ℝ) / (Nat.totient K.natAbs : ℝ))
          ≤ (1 / (Nat.totient d : ℝ)) * (K : ℝ) :=
            mul_le_mul_of_nonneg_left hratio_le hφd_nonneg
        _ = (K : ℝ) * ((1 : ℝ) / (Nat.totient d : ℝ)) := by ring
    unfold semArcModel
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hcoef_le hphase (norm_nonneg _) (mul_nonneg hKnonneg hφd_nonneg)
  have hsum_inv : ∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
      (1 : ℝ) / (Nat.totient d : ℝ) ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by
    have hsub : semArcModuli K X (3 / 7 - 10 * ε) (3 + ε) ⊆
        Finset.range (D + 1) := by
      intro d hd
      dsimp only [semArcModuli] at hd
      exact (Finset.mem_filter.mp hd).1
    have hstep1 : ∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
        (1 : ℝ) / (Nat.totient d : ℝ)
        ≤ ∑ d ∈ Finset.range (D + 1), (1 : ℝ) / (Nat.totient d : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by
        by_cases hd0 : Nat.totient d = 0
        · simp [hd0]
        · have hpos : (0 : ℝ) < (Nat.totient d : ℝ) := by
            exact_mod_cast Nat.pos_of_ne_zero hd0
          positivity)
    have hsum : ∑ d ∈ Finset.range (D + 1), (1 : ℝ) / (Nat.totient d : ℝ)
        = ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (Nat.totient d : ℝ) := by
      have hset : Finset.range (D + 1) = insert 0 (Finset.Icc 1 D) := by
        ext n
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hset, Finset.sum_insert (by simp)]
      simp [Nat.totient_zero]
    have hbase := sum_inv_totient_le_c0318z D
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
    have hlogDnonneg : 0 ≤ Real.log (D : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hD1)
    have hlogD_le : Real.log (D : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log hDpos (by exact_mod_cast hDleX)
    have h1logD : 1 + Real.log (D : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      linarith [hlogD_le, hlogXge1]
    have hsq : (1 + Real.log (D : ℝ)) ^ 2 ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by
      have hbase : 0 ≤ 1 + Real.log (D : ℝ) := by linarith
      have hpow := pow_le_pow_left₀ hbase h1logD 2
      calc (1 + Real.log (D : ℝ)) ^ 2 ≤ (2 * Real.log (X : ℝ)) ^ 2 := hpow
        _ = 4 * (Real.log (X : ℝ)) ^ 2 := by ring
    calc ∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
          (1 : ℝ) / (Nat.totient d : ℝ)
        ≤ ∑ d ∈ Finset.range (D + 1), (1 : ℝ) / (Nat.totient d : ℝ) := hstep1
      _ = ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (Nat.totient d : ℝ) := hsum
      _ ≤ (1 + Real.log (D : ℝ)) ^ 2 := hbase
      _ ≤ 4 * (Real.log (X : ℝ)) ^ 2 := hsq
  have hsum_model : ∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
      ‖semArcModel K X (fun m : ℕ => eC (ξ * (m : ℝ))) d‖
      ≤ (K : ℝ) * (4 * (Real.log (X : ℝ)) ^ 2) *
          (1 / (Real.log (X : ℝ) * distInt ξ)) := by
    have hc_nonneg : 0 ≤ 1 / (Real.log (X : ℝ) * distInt ξ) :=
      div_nonneg zero_le_one (mul_nonneg hlogXpos.le hξpos.le)
    have hstep : ∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
        ‖semArcModel K X (fun m : ℕ => eC (ξ * (m : ℝ))) d‖
        ≤ ∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
          ((K : ℝ) * (1 / (Real.log (X : ℝ) * distInt ξ))) *
            ((1 : ℝ) / (Nat.totient d : ℝ)) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have h := hmodel_le d hd
      calc ‖semArcModel K X (fun m : ℕ => eC (ξ * (m : ℝ))) d‖
          ≤ (K : ℝ) * ((1 : ℝ) / (Nat.totient d : ℝ)) *
              (1 / (Real.log (X : ℝ) * distInt ξ)) := h
        _ = ((K : ℝ) * (1 / (Real.log (X : ℝ) * distInt ξ))) *
              ((1 : ℝ) / (Nat.totient d : ℝ)) := by ring
    have hfactor : ∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
          ((K : ℝ) * (1 / (Real.log (X : ℝ) * distInt ξ))) *
            ((1 : ℝ) / (Nat.totient d : ℝ))
        = ((K : ℝ) * (1 / (Real.log (X : ℝ) * distInt ξ))) *
            ∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
              (1 : ℝ) / (Nat.totient d : ℝ) := by
      rw [Finset.mul_sum]
    calc ∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
          ‖semArcModel K X (fun m : ℕ => eC (ξ * (m : ℝ))) d‖
        ≤ ∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
            ((K : ℝ) * (1 / (Real.log (X : ℝ) * distInt ξ))) *
              ((1 : ℝ) / (Nat.totient d : ℝ)) := hstep
      _ = ((K : ℝ) * (1 / (Real.log (X : ℝ) * distInt ξ))) *
            ∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
              (1 : ℝ) / (Nat.totient d : ℝ) := hfactor
      _ ≤ ((K : ℝ) * (1 / (Real.log (X : ℝ) * distInt ξ))) *
            (4 * (Real.log (X : ℝ)) ^ 2) := by
          apply mul_le_mul_of_nonneg_left hsum_inv
          have hKnn : (0 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hKpos.le
          exact mul_nonneg hKnn (div_nonneg zero_le_one (mul_nonneg hlogXpos.le hξpos.le))
      _ = (K : ℝ) * (4 * (Real.log (X : ℝ)) ^ 2) *
            (1 / (Real.log (X : ℝ) * distInt ξ)) := by ring
  have hdist_inv_le : 1 / distInt ξ ≤ 2 * (q : ℝ) := by
    have h1 : (1 : ℝ) ≤ (2 * (q : ℝ)) * distInt ξ := by
      have h2 := mul_le_mul_of_nonneg_left hξ_dist (by positivity : (0 : ℝ) ≤ 2 * (q : ℝ))
      have h3 : (2 * (q : ℝ)) * (1 / (2 * (q : ℝ))) = 1 := by
        field_simp [hqR.ne']
      linarith
    rw [div_le_iff₀ hξpos]
    linarith
  have hratio_le : (Real.log (X : ℝ)) ^ (2 * B + 3) /
      (Real.log (X : ℝ)) ^ (100 * B) ≤ 1 / (Real.log (X : ℝ)) ^ 200 := by
    have hpos200 : 0 < (Real.log (X : ℝ)) ^ 200 := pow_pos hlogXpos _
    have hposSub : 0 < (Real.log (X : ℝ)) ^ (100 * B - 200) := pow_pos hlogXpos _
    have hsplit : (Real.log (X : ℝ)) ^ (100 * B) =
        (Real.log (X : ℝ)) ^ 200 * (Real.log (X : ℝ)) ^ (100 * B - 200) := by
      have hexp : 200 + (100 * B - 200) = 100 * B := by omega
      rw [← pow_add, hexp]
    have hpow_le : (Real.log (X : ℝ)) ^ (2 * B + 3) ≤
        (Real.log (X : ℝ)) ^ (100 * B - 200) := by
      apply pow_le_pow_right₀ hlogXge1
      omega
    rw [hsplit]
    have hnum_le : (Real.log (X : ℝ)) ^ (2 * B + 3) /
        (Real.log (X : ℝ)) ^ (100 * B - 200) ≤ 1 := by
      rw [div_le_one hposSub]
      exact hpow_le
    have hrew : (Real.log (X : ℝ)) ^ (2 * B + 3) /
        ((Real.log (X : ℝ)) ^ 200 * (Real.log (X : ℝ)) ^ (100 * B - 200)) =
        ((Real.log (X : ℝ)) ^ (2 * B + 3) /
          (Real.log (X : ℝ)) ^ (100 * B - 200)) / (Real.log (X : ℝ)) ^ 200 := by
      field_simp [hpos200.ne', hposSub.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_right hnum_le hpos200.le
  have hpow2B : (Real.log (X : ℝ)) ^ (2 * B + 2) * Real.log (X : ℝ) =
      (Real.log (X : ℝ)) ^ (2 * B + 3) := by
    rw [show 2 * B + 3 = (2 * B + 2) + 1 by omega]
    exact (pow_succ (Real.log (X : ℝ)) (2 * B + 2)).symm
  have hfinal : ∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
      ‖semArcModel K X (fun m : ℕ => eC (ξ * (m : ℝ))) d‖
      ≤ 48 * (X : ℝ) / (Real.log (X : ℝ)) ^ 200 := by
    have hcoef_nonneg : 0 ≤ 8 * (Real.log (X : ℝ)) := by positivity
    calc ∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
          ‖semArcModel K X (fun m : ℕ => eC (ξ * (m : ℝ))) d‖
        ≤ (K : ℝ) * (4 * (Real.log (X : ℝ)) ^ 2) *
            (1 / (Real.log (X : ℝ) * distInt ξ)) := hsum_model
      _ = 4 * (K : ℝ) * (Real.log (X : ℝ)) * (1 / distInt ξ) := by
          field_simp [hlogXpos.ne', hξpos.ne'] <;> ring
      _ ≤ 4 * (K : ℝ) * (Real.log (X : ℝ)) * (2 * (q : ℝ)) := by
          apply mul_le_mul_of_nonneg_left hdist_inv_le
          have hKnn : (0 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hKpos.le
          positivity
      _ = 8 * ((K : ℝ) * (q : ℝ)) * (Real.log (X : ℝ)) := by ring
      _ ≤ 8 * (6 * (Real.log (X : ℝ)) ^ (2 * B + 2) * (X : ℝ) /
            (Real.log (X : ℝ)) ^ (100 * B)) * (Real.log (X : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hmul := mul_le_mul_of_nonneg_left hKq_le (by norm_num : (0 : ℝ) ≤ 8)
          simpa [mul_assoc] using hmul
      _ = 48 * (X : ℝ) * ((Real.log (X : ℝ)) ^ (2 * B + 3) /
            (Real.log (X : ℝ)) ^ (100 * B)) := by
          have hp100 : (Real.log (X : ℝ)) ^ (100 * B) ≠ 0 := by positivity
          have hstep : 8 * (6 * (Real.log (X : ℝ)) ^ (2 * B + 2) * (X : ℝ) /
                (Real.log (X : ℝ)) ^ (100 * B)) * (Real.log (X : ℝ)) =
              48 * (X : ℝ) *
                  (((Real.log (X : ℝ)) ^ (2 * B + 2)) * Real.log (X : ℝ) /
                    (Real.log (X : ℝ)) ^ (100 * B)) := by
            field_simp [hp100] <;> ring
          rw [hstep, hpow2B]
      _ ≤ 48 * (X : ℝ) * (1 / (Real.log (X : ℝ)) ^ 200) :=
          mul_le_mul_of_nonneg_left hratio_le (by positivity)
      _ = 48 * (X : ℝ) / (Real.log (X : ℝ)) ^ 200 := by ring
  calc ∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
        ‖semArcModel K X (fun m : ℕ => eC (ξ * (m : ℝ))) d‖
      ≤ 48 * (X : ℝ) / (Real.log (X : ℝ)) ^ 200 := hfinal
    _ ≤ (1000000 : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 200 := by
        apply div_le_div_of_nonneg_right
        · apply mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        · positivity


/-- CONDITIONAL on the prime and model estimates of Section 10.4.
The two terms of the semilinear discrepancy combine by the triangle inequality. -/
theorem phaseSemMinor_of_parts
    (hPrime : type_of% @leaf_P06_semilinear_minor_prime)
    (hModel : type_of% @leaf_P06_semilinear_minor_model) : PhaseSem false := by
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
  intro N hN Q hQ hQlog X hXlo hXhi b hb hbW hAmen c₀ hc₀ α hα
  have hp := hPrime N ((le_max_left _ _).trans hN) Q hQ hQlog X hXlo hXhi b hb hbW
    hAmen c₀ hc₀ α hα
  have hm := hModel N ((le_max_right _ _).trans hN) Q hQ hQlog X hXlo hXhi b hb hbW
    hAmen c₀ hc₀ α hα
  let K := (Q : ℤ) * WW J w
  let c := WW J w * c₀ + b
  let u := fun m : ℕ => eC (-((Q : ℝ) * α) * m)
  let S := semArcModuli K X (3 / 7 - 10 * ε) (3 + ε)
  change ∑ d ∈ S, ‖semArcPrime K c X u d - semArcModel K X u d‖ ≤ _
  calc
    _ ≤ ∑ d ∈ S, (‖semArcPrime K c X u d‖ + ‖semArcModel K X u d‖) :=
      sum_le_sum fun d _ => norm_sub_le _ _
    _ ≤ CP * X / Real.log X ^ 200 + CM * X / Real.log X ^ 200 := by
      rw [sum_add_distrib]
      exact add_le_add hp hm
    _ = _ := by ring

end P06
end LeanLab.Teravainen2016

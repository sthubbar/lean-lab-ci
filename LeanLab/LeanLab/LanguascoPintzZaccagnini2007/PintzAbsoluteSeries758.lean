import LeanLab.LanguascoPintzZaccagnini2007.PintzSharp758
import LeanLab.LanguascoPintzZaccagnini2007.PintzLocalDecay758

/-!
Pintz, https://arxiv.org/abs/1804.05561v1, pages 19 and 20, displays 7.7 and 7.15.
The absolute series is bounded by four times the norm of the signed series.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Filter
open scoped Classical

/-- The absolute pole series with moduli restricted by coprimality is at most
four times the norm of the signed restricted series. The constant comes from
the finite products over odd primes in Pintz displays 7.7 and 7.15. -/
theorem pintz_pole_absolute_le758 (L n : ℕ) (hev : Even n) (hn : 1 ≤ n) :
    let pole (t : ℕ) : ℂ := if L.Coprime t then
      pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) t (n : ℤ)
      else 0
    (∑' t, ‖pole t‖) ≤ 4 * ‖∑' t, pole t‖ := by
  dsimp only
  let f (q : ℕ) := ((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 * ((Nat.totient q : ℂ) ^ 2)⁻¹ *
    ∑ d ∈ (Nat.gcd q n).divisors, (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ)
  let g (q : ℕ) := if L.Coprime q then f q else 0
  have hge (t : ℕ) : g t = if L.Coprime t then
      pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) t (n : ℤ)
      else 0 := by
    simp only [g, f, pintzCterm_pole_ramanujan1129, pintz_pole_term_moebius1129]
  simp_rw [← hge]
  have hg0 : g 0 = 0 := by simp [g, f]
  have hg1 : g 1 = 1 := by
    simpa only [g, f, ite_eq_left (Nat.coprime_one_right L)] using pintz_pole_term_one1129 n
  have hgm {a b : ℕ} (hab : a.Coprime b) : g (a * b) = g a * g b := by
    unfold g
    simp only [Nat.coprime_mul_iff_right]
    split_ifs <;> simp_all [f, pintz_pole_term_mul1129 hab n]
  have hgs : Summable (fun q => ‖g q‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_)
      (pintz_pole_series_summable1129 n hn)
    change ‖g q‖ ≤ ‖f q‖
    unfold g
    split_ifs <;> simp
  have hpow (p : Nat.Primes) (e : ℕ) (he : e ∉ ({0, 1} : Finset ℕ)) : g ((p : ℕ) ^ e) = 0 := by
    have he2 : 2 ≤ e := by simp only [mem_insert, mem_singleton] at he; omega
    have hv : ArithmeticFunction.moebius ((p : ℕ) ^ e) = 0 := by
      rw [ArithmeticFunction.moebius_apply_prime_pow p.2 (by omega), ite_eq_right (by omega)]
    simp [g, f, hv]
  let x (p : Nat.Primes) : ℝ := 1 / (((p : ℕ) : ℝ) - 1) ^ 2
  let a (p : Nat.Primes) : ℝ := if (p : ℕ) ∣ L then 1 else
    if (p : ℕ) ∣ n then ((p : ℕ) : ℝ) / (((p : ℕ) : ℝ) - 1) else 1 - x p
  let c (p : Nat.Primes) : ℝ := if ¬ (p : ℕ) ∣ L ∧ ¬ (p : ℕ) ∣ n then 1 - x p else 1
  have hp2 (p : Nat.Primes) : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
  have hx (p : Nat.Primes) : 0 ≤ x p ∧ x p ≤ 1 := by
    have hh := hp2 p
    refine ⟨by dsimp [x]; positivity, ?_⟩
    dsimp [x]
    rw [div_le_one (pow_pos (by linarith) 2)]
    nlinarith
  have ha1 (p : Nat.Primes) (hp : (p : ℕ) ∣ n) : 1 ≤ a p := by
    by_cases hL : (p : ℕ) ∣ L
    · simp [a, hL]
    · have hh := hp2 p
      simp only [a, hL, hp, ite_false, ite_true]
      rw [le_div_iff₀ (by linarith)]
      linarith
  have ha (p : Nat.Primes) : 0 ≤ a p := by
    by_cases hp : (p : ℕ) ∣ n
    · exact zero_le_one.trans (ha1 p hp)
    by_cases hL : (p : ℕ) ∣ L
    · simp [a, hL]
    · simpa [a, hL, hp] using sub_nonneg.mpr (hx p).2
  have hgPrime (p : Nat.Primes) : 1 + g p = (a p : ℂ) := by
    by_cases hL : (p : ℕ) ∣ L
    · have hncp : ¬ L.Coprime (p : ℕ) := fun hc => (p.2.coprime_iff_not_dvd.mp hc.symm) hL
      simp [g, a, hL, hncp]
    · have hcp : L.Coprime (p : ℕ) := (p.2.coprime_iff_not_dvd.mpr hL).symm
      simpa only [g, a, x, ite_eq_right hL, ite_eq_left hcp, f] using pintz_pole_factor_prime1129 p.2 n
  have hgRe (p : Nat.Primes) : g p = ((a p - 1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, ← hgPrime, Complex.ofReal_one]
    ring
  have hloc (p : Nat.Primes) : (∑' e : ℕ, g ((p : ℕ) ^ e)) = (a p : ℂ) := by
    rw [tsum_eq_sum (s := {0, 1}) (hpow p), sum_pair (by decide : (0 : ℕ) ≠ 1),
      pow_zero, pow_one, hg1, hgPrime]
  have hlocNorm (p : Nat.Primes) : (∑' e : ℕ, ‖g ((p : ℕ) ^ e)‖) = 1 + ‖g p‖ := by
    rw [tsum_eq_sum (s := {0, 1}) (fun e he => by rw [hpow p e he, norm_zero]),
      sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one, hg1, norm_one]
  have hP := EulerProduct.eulerProduct_hasProd hg1 hgm hgs hg0
  simp only [hloc] at hP
  have hA : HasProd a ‖∑' q, g q‖ := by
    refine (hP.map (normHom.toMonoidHom : ℂ →* ℝ) (by exact continuous_norm)).congr_fun ?_
    intro p
    change a p = ‖(a p : ℂ)‖
    rw [Complex.norm_real, Real.norm_of_nonneg (ha p)]
  have hBn : HasProd (fun p : Nat.Primes => 1 + ‖g p‖) (∑' q, ‖g q‖) := by
    have h := EulerProduct.eulerProduct_hasProd (f := fun q => ‖g q‖) (by rw [hg1, norm_one])
      (fun {b d} hbd => by rw [hgm hbd, norm_mul])
      (by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hgs) (by rw [hg0, norm_zero])
    simpa only [hlocNorm] using h
  have hcmp (p : Nat.Primes) : (1 + ‖g p‖) * c p ^ 2 ≤ a p := by
    rw [hgRe, Complex.norm_real, Real.norm_eq_abs]
    by_cases hl : (p : ℕ) ∣ L
    · simp [a, c, hl]
    · by_cases hp : (p : ℕ) ∣ n
      · rw [abs_of_nonneg (sub_nonneg.mpr (ha1 p hp))]
        simp [c, hp]
      · simp only [a, c, hl, hp, not_false_eq_true, and_self, ite_true, ite_false]
        rw [show 1 - x p - 1 = -x p by ring, abs_neg, abs_of_nonneg (hx p).1]
        calc
          _ = (1 - x p) * (1 - x p * x p) := by ring
          _ ≤ (1 - x p) * 1 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x p)])
            (sub_nonneg.mpr (hx p).2)
          _ = _ := mul_one _
  have hfinite (s : Finset Nat.Primes) : (∏ p ∈ s, c p) ≥ 1 / 2 := by
    let t : Finset Nat.Primes := s.filter (fun p => ¬ (p : ℕ) ∣ L ∧ ¬ (p : ℕ) ∣ n)
    let val : Nat.Primes ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
    let u := t.map val
    have hu : ∀ p ∈ u, Nat.Prime p ∧ 3 ≤ p := by
      intro p hp
      obtain ⟨q, hq, hqp⟩ := mem_map.mp hp
      change (q : ℕ) = p at hqp
      subst p
      have hdiv : ¬ (q : ℕ) ∣ n := (mem_filter.mp hq).2.2
      refine ⟨q.2, ?_⟩
      by_contra h
      have hq2 : (q : ℕ) = 2 := by have := q.2.two_le; omega
      exact hdiv (hq2 ▸ even_iff_two_dvd.mp hev)
    have hEq : (∏ p ∈ s, c p) = ∏ q ∈ u, (1 - 1 / ((q : ℝ) - 1) ^ 2) := by
      rw [← Finset.prod_filter]
      change (∏ q ∈ t, (1 - x q)) = ∏ q ∈ t.map val, (1 - 1 / ((q : ℝ) - 1) ^ 2)
      rw [Finset.prod_map]
      rfl
    rw [hEq]
    exact twin_factor_product_ge_half758 u hu
  have hfin (s : Finset Nat.Primes) : (∏ p ∈ s, (1 + ‖g p‖)) ≤ 4 * ∏ p ∈ s, a p := by
    have hm : (∏ p ∈ s, (1 + ‖g p‖)) * (∏ p ∈ s, c p) ^ 2 ≤ ∏ p ∈ s, a p := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun p _ => hcmp p)
    have hB0 : 0 ≤ ∏ p ∈ s, (1 + ‖g p‖) := prod_nonneg (fun _ _ => by positivity)
    have hc2 : 1 / 4 ≤ (∏ p ∈ s, c p) ^ 2 := by nlinarith [hfinite s]
    nlinarith [mul_le_mul_of_nonneg_left hc2 hB0]
  exact le_of_tendsto_of_tendsto' hBn (hA.const_mul 4) hfin

/-- Pintz page 19 display 7.7. The sum of the norms of the generalized
coefficients is at most four times the norm of the generalized series. -/
theorem pintz_absolute_series758 {r₁ r₂ : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂)
    (n : ℕ) (hev : Even n) (hn : 1 ≤ n) :
    (∑' q : ℕ, ‖pintzCterm1129 χ₁ χ₂ q (n : ℤ)‖) ≤ 4 * ‖pintzSing1129 χ₁ χ₂ n‖ := by
  let L := Nat.lcm r₁ r₂
  have hL : 0 < L := Nat.lcm_pos hr₁ hr₂
  have : NeZero L := ⟨hL.ne'⟩
  let term (q : ℕ) := ‖pintzCterm1129 χ₁ χ₂ q (n : ℤ)‖
  let pole (t : ℕ) : ℂ := if L.Coprime t then
    pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) t (n : ℤ)
    else 0
  have hinj : Function.Injective (fun t : ℕ => L * t) := mul_right_injective₀ hL.ne'
  have hsupport : Function.support term ⊆ Set.range (fun t : ℕ => L * t) := by
    intro q hq
    by_contra h
    have hdiv : ¬ (r₁ ∣ q ∧ r₂ ∣ q) := by
      rintro ⟨h₁, h₂⟩
      obtain ⟨t, ht⟩ := Nat.lcm_dvd h₁ h₂
      exact h ⟨t, ht.symm⟩
    exact hq (by simp [term, pintzCterm1129, hdiv])
  have hterm (t : ℕ) : term (L * t) = term L * ‖pole t‖ := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [term, pole, pintzCterm1129, pintzCsum1129]
    by_cases hcop : L.Coprime t
    · have : NeZero t := ⟨ht.ne'⟩
      have : NeZero (L * t) := ⟨(Nat.mul_pos hL ht).ne'⟩
      change ‖pintzCterm1129 χ₁ χ₂ (L * t) (n : ℤ)‖ = term L * ‖pole t‖
      rw [pintzCterm_coprime_factor758 hcop χ₁ χ₂
        (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _), norm_mul]
      simp only [term, pole, ite_eq_left hcop]
    · have he := pintzCterm_zero_of_shared_lcm_prime758 hr₁ hr₂ χ₁ χ₂ ht hcop (n : ℤ)
      simp [term, pole, L, he, hcop]
  change (∑' q : ℕ, term q) ≤ _
  rw [← hinj.tsum_eq hsupport, tsum_congr hterm, tsum_mul_left,
    pintz_sing_factor758 hr₁ hr₂, norm_mul]
  change term L * (∑' t, ‖pole t‖) ≤ 4 * (term L * ‖∑' t, pole t‖)
  calc
    _ ≤ term L * (4 * ‖∑' t, pole t‖) := mul_le_mul_of_nonneg_left
      (pintz_pole_absolute_le758 L n hev hn) (norm_nonneg _)
    _ = _ := by ring

end LeanLab.LPZ2007

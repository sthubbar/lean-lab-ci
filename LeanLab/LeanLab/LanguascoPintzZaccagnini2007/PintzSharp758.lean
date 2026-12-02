import LeanLab.LanguascoPintzZaccagnini2007.PintzGauss758
import LeanLab.LanguascoPintzZaccagnini2007.PintzResidues758

/-!
Pintz, https://arxiv.org/abs/1804.05561v1, pages 18 to 21.
The base coefficient is bounded by the number of unit pairs. The coprime
series factor completes the classical singular series comparison.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset DirichletCharacter
open scoped Classical

noncomputable section

/-- Pintz displays 7.2 and 7.14. The generalized series is the base term at the
conductor lcm times the classical pole series restricted to coprime moduli. -/
theorem pintz_sing_factor758 {r₁ r₂ : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂) (n : ℕ) :
    let L := Nat.lcm r₁ r₂
    pintzSing1129 χ₁ χ₂ n =
      pintzCterm1129 χ₁ χ₂ L (n : ℤ) *
        ∑' t : ℕ, if L.Coprime t then
          pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) t (n : ℤ)
        else 0 := by
  dsimp only
  let L := Nat.lcm r₁ r₂
  have hL : 0 < L := Nat.lcm_pos hr₁ hr₂
  have : NeZero L := ⟨hL.ne'⟩
  let term (q : ℕ) := pintzCterm1129 χ₁ χ₂ q (n : ℤ)
  have hinj : Function.Injective (fun t : ℕ => L * t) := mul_right_injective₀ hL.ne'
  have hsupport : Function.support term ⊆ Set.range (fun t : ℕ => L * t) := by
    intro q hq
    by_contra h
    have hdiv : ¬ (r₁ ∣ q ∧ r₂ ∣ q) := by
      rintro ⟨h₁, h₂⟩
      obtain ⟨t, ht⟩ := Nat.lcm_dvd h₁ h₂
      exact h ⟨t, ht.symm⟩
    exact hq (by simp [term, pintzCterm1129, hdiv])
  change (∑' q : ℕ, term q) = _
  rw [← hinj.tsum_eq hsupport, ← tsum_mul_left]
  refine tsum_congr fun t => ?_
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [term, pintzCterm1129, pintzCsum1129]
  by_cases hcop : L.Coprime t
  · have : NeZero t := ⟨ht.ne'⟩
    have : NeZero (L * t) := ⟨(Nat.mul_pos hL ht).ne'⟩
    rw [ite_eq_left hcop]
    exact pintzCterm_coprime_factor758 hcop χ₁ χ₂
      (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _) _
  · rw [ite_eq_right hcop, mul_zero]
    exact pintzCterm_zero_of_shared_lcm_prime758 hr₁ hr₂ χ₁ χ₂ ht hcop _

/-- Pintz page 21, displays 7.16 to 7.18. The norm of the base term is at most
the product of the local classical singular factors at primes dividing its modulus. -/
theorem pintz_base_coefficient_le758 {r₁ r₂ : ℕ}
    (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂)
    (h₁ : χ₁.IsPrimitive) (h₂ : χ₂.IsPrimitive)
    [NeZero (Nat.lcm r₁ r₂)] (n : ℕ) :
    ‖pintzCterm1129 χ₁ χ₂ (Nat.lcm r₁ r₂) (n : ℤ)‖ ≤
      ∏ p ∈ (Nat.lcm r₁ r₂).primeFactors,
        if p ∣ n then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
  let q := Nat.lcm r₁ r₂
  let χ := changeLevel (Nat.dvd_lcm_left r₁ r₂) χ₁
  let ψ := changeLevel (Nat.dvd_lcm_right r₁ r₂) χ₂
  have hc : Nat.lcm χ.conductor ψ.conductor = q := by
    simp only [χ, ψ, conductor_changeLevel, show χ₁.conductor = r₁ from h₁,
      show χ₂.conductor = r₂ from h₂, q]
  have hz := pintz_base_coefficient_convolution758 χ ψ hc (n : ℤ)
  have hb : pintzCterm1129 χ₁ χ₂ q (n : ℤ) =
      ((q.totient : ℂ) ^ 2)⁻¹ * ((q : ℂ) *
        ∑ x : ZMod q, χ⁻¹ x * ψ⁻¹ ((n : ZMod q) - x)) := by
    unfold pintzCterm1129
    rw [dite_eq_left ⟨Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _⟩]
    simp only [← mul_assoc, map_inv]
    have he : ((Nat.totient q : ℂ) ^ 2)⁻¹ *
          (pintzCsum1129 (χ * ψ) (-(n : ℤ)) * pintzCsum1129 χ⁻¹ 1 * pintzCsum1129 ψ⁻¹ 1) =
        ((Nat.totient q : ℂ) ^ 2)⁻¹ * ((q : ℂ) *
          ∑ x : ZMod q, χ⁻¹ x * ψ⁻¹ ((n : ZMod q) - x)) := by
      rw [hz, Int.cast_natCast]
    simpa only [χ, ψ, mul_assoc] using he
  have hnorm (x : ZMod q) :
      ‖χ⁻¹ x * ψ⁻¹ ((n : ZMod q) - x)‖ =
        if IsUnit x ∧ IsUnit ((n : ZMod q) - x) then (1 : ℝ) else 0 := by
    by_cases hx : IsUnit x
    · by_cases hy : IsUnit ((n : ZMod q) - x)
      · have hu : ‖χ⁻¹ x‖ = 1 := by
          simpa only [hx.unit_spec] using DirichletCharacter.unit_norm_eq_one χ⁻¹ hx.unit
        have hv : ‖ψ⁻¹ ((n : ZMod q) - x)‖ = 1 := by
          simpa only [hy.unit_spec] using DirichletCharacter.unit_norm_eq_one ψ⁻¹ hy.unit
        rw [ite_eq_left ⟨hx, hy⟩, norm_mul, hu, hv, one_mul]
      · rw [ite_eq_right (not_and_of_not_right _ hy), MulChar.map_nonunit _ hy, mul_zero, norm_zero]
    · rw [ite_eq_right (not_and_of_not_left _ hx), MulChar.map_nonunit _ hx, zero_mul, norm_zero]
  change ‖pintzCterm1129 χ₁ χ₂ q (n : ℤ)‖ ≤ _
  rw [hb, ← pintz_residue_density758 q n, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
    norm_mul, Complex.norm_natCast]
  calc
    _ ≤ ((q.totient : ℝ) ^ 2)⁻¹ *
        ((q : ℝ) * ∑ x : ZMod q, ‖χ⁻¹ x * ψ⁻¹ ((n : ZMod q) - x)‖) := by
      gcongr
      exact norm_sum_le _ _
    _ = _ := by simp_rw [hnorm]; ring

theorem pintz_pole_coprime_factor758 (L n : ℕ) (hL : 0 < L) (hn : 1 ≤ n) :
    let a (p : ℕ) : ℝ := if p ∣ n then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2
    (∏ p ∈ L.primeFactors, a p) *
      ‖∑' t : ℕ, if L.Coprime t then
          pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) t (n : ℤ)
        else 0‖ = Sing n := by
  dsimp only
  let a (p : ℕ) : ℝ := if p ∣ n then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2
  let f (q : ℕ) := ((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 * ((Nat.totient q : ℂ) ^ 2)⁻¹ *
    ∑ d ∈ (Nat.gcd q n).divisors, (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ)
  let g (q : ℕ) := if L.Coprime q then f q else 0
  have hg0 : g 0 = 0 := by simp [g, f]
  have hg1 : g 1 = 1 := by simpa only [g, f, ite_eq_left (Nat.coprime_one_right L)] using pintz_pole_term_one1129 n
  have hgm {b c : ℕ} (hbc : b.Coprime c) : g (b * c) = g b * g c := by
    unfold g
    simp only [Nat.coprime_mul_iff_right]
    split_ifs <;> simp_all [f, pintz_pole_term_mul1129 hbc n]
  have hgs : Summable (fun q => ‖g q‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_)
      (pintz_pole_series_summable1129 n hn)
    change ‖g q‖ ≤ ‖f q‖
    unfold g
    split_ifs <;> simp
  have hloc (p : Nat.Primes) : (∑' e : ℕ, g ((p : ℕ) ^ e)) =
      (if (p : ℕ) ∣ L then (1 : ℝ) else a p : ℝ) := by
    rw [tsum_eq_sum (s := {0, 1}) ?_, sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one, hg1]
    · by_cases h : (p : ℕ) ∣ L
      · have hncp : ¬ L.Coprime (p : ℕ) := fun hc => (p.2.coprime_iff_not_dvd.mp hc.symm) h
        simp [g, h, hncp]
      · have hcp : L.Coprime (p : ℕ) := (p.2.coprime_iff_not_dvd.mpr h).symm
        simpa only [g, ite_eq_right h, ite_eq_left hcp, f, a] using pintz_pole_factor_prime1129 p.2 n
    · intro e he
      have he2 : 2 ≤ e := by simp only [mem_insert, mem_singleton] at he; omega
      have hv : ArithmeticFunction.moebius ((p : ℕ) ^ e) = 0 := by
        rw [ArithmeticFunction.moebius_apply_prime_pow p.2 (by omega), ite_eq_right (by omega)]
      simp [g, f, hv]
  have hP := EulerProduct.eulerProduct_hasProd hg1 hgm hgs hg0
  simp only [hloc] at hP
  have hN := hP.map (normHom.toMonoidHom : ℂ →* ℝ) (by exact continuous_norm)
  have ha (p : Nat.Primes) : 0 ≤ a p := by
    have hp : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
    dsimp [a]
    split_ifs
    · exact div_nonneg (by positivity) (by linarith)
    · apply sub_nonneg.mpr
      rw [div_le_one (pow_pos (by linarith : 0 < ((p : ℕ) : ℝ) - 1) 2)]
      nlinarith
  have hN' : HasProd (fun p : Nat.Primes => if (p : ℕ) ∣ L then 1 else a p)
      ‖∑' q, g q‖ := by
    refine hN.congr_fun fun p => ?_
    change (if (p : ℕ) ∣ L then 1 else a p) =
      ‖((if (p : ℕ) ∣ L then 1 else a p : ℝ) : ℂ)‖
    by_cases h : (p : ℕ) ∣ L
    · simp [h]
    · simp [h, Complex.norm_real, Real.norm_of_nonneg (ha p)]
  let s := L.primeFactors.subtype Nat.Prime
  have hs (p : Nat.Primes) : p ∈ s ↔ (p : ℕ) ∣ L := by
    have hmem : p ∈ s ↔ (p : ℕ) ∈ L.primeFactors :=
      @Finset.mem_subtype ℕ Nat.Prime _ L.primeFactors p
    exact hmem.trans ⟨fun h => Nat.dvd_of_mem_primeFactors h,
      fun h => p.2.mem_primeFactors h hL.ne'⟩
  have hA : HasProd (fun p : Nat.Primes => if (p : ℕ) ∣ L then a p else 1)
      (∏ p ∈ L.primeFactors, a p) := by
    have hprod : (∏ p ∈ s, if (p : ℕ) ∣ L then a p else 1) = ∏ p ∈ L.primeFactors, a p := by
      calc
        _ = ∏ p ∈ s, a p := prod_congr rfl fun p hp => ite_eq_left ((hs p).mp hp)
        _ = _ := Finset.prod_subtype_of_mem a fun _ hp => Nat.prime_of_mem_primeFactors hp
    rw [← hprod]
    exact hasProd_prod_of_ne_finset_one (fun p hp => ite_eq_right ((hs p).not.mp hp))
  have hfull : HasProd (fun p : Nat.Primes => a p)
      ((∏ p ∈ L.primeFactors, a p) * ‖∑' q, g q‖) := by
    apply (hA.mul hN').congr_fun
    intro p
    by_cases h : (p : ℕ) ∣ L <;> simp [h]
  have hge (t : ℕ) : g t = if L.Coprime t then
      pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) t (n : ℤ)
    else 0 := by
    simp only [g, f, pintzCterm_pole_ramanujan1129, pintz_pole_term_moebius1129]
  rw [← tsum_congr hge]
  exact hfull.tprod_eq.symm

/-- The sharp generalized singular series comparison of Pintz page 5 display 1.20
and page 19 display 7.7. Its Lean statement agrees with the existing cited input. -/
theorem pintz_sing_bound758 (r₁ r₂ : ℕ) (χ₁ : DirichletCharacter ℂ r₁)
    (χ₂ : DirichletCharacter ℂ r₂) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (h₁ : χ₁.IsPrimitive) (h₂ : χ₂.IsPrimitive) (n : ℕ) (_hev : Even n) (hn : 1 ≤ n) :
    ‖pintzSing1129 χ₁ χ₂ n‖ ≤ Sing n := by
  let L := Nat.lcm r₁ r₂
  have hL : 0 < L := Nat.lcm_pos hr₁ hr₂
  have : NeZero L := ⟨hL.ne'⟩
  rw [pintz_sing_factor758 hr₁ hr₂, norm_mul, ← pintz_pole_coprime_factor758 L n hL hn]
  exact mul_le_mul_of_nonneg_right (pintz_base_coefficient_le758 χ₁ χ₂ h₁ h₂ n) (norm_nonneg _)

end

end LeanLab.LPZ2007

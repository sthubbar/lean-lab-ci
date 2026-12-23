/-
Teräväinen, Section 10.3, page 40, between displays 10.9 and 10.10.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.HeathBrown1985.Elementary
import LeanLab.PNTPort.BV.Helpers

open Finset

namespace LeanLab.Teravainen2016

/-- After removing the common divisor from the first factor and affine
modulus, coprimality of the main term product excludes exactly the
primes that divide the sieve modulus. -/
theorem linear_major_arc_coprime_quotient {K l p d : ℕ}
    (hK : 0 < K) (hp : p.Prime) (hpK : K < p) (hl : l.Coprime d) :
    let δ := l.gcd K
    ((l / δ) * p).Coprime ((K / δ) * d) ↔ ¬ p ∣ d := by
  dsimp only
  have hδ : 0 < l.gcd K := Nat.gcd_pos_of_pos_right _ hK
  have hlK : (l / l.gcd K).Coprime (K / l.gcd K) := Nat.coprime_div_gcd_div_gcd hδ
  have hld : (l / l.gcd K).Coprime d :=
    hl.of_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left l K))
  have hpK' : p.Coprime (K / l.gcd K) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hdvd
    exact (not_le_of_gt hpK) (Nat.le_of_dvd hK
      (hdvd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right l K))))
  rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left]
  exact ⟨fun h => hp.coprime_iff_not_dvd.mp h.2.2,
    fun h => ⟨⟨hlK, hpK'⟩, hld, hp.coprime_iff_not_dvd.mpr h⟩⟩


/-- In the linear main term, imposing coprimality of the product
only drops pairs whose prime factor divides the sieve modulus.
This bounds the dropped weight in a product region. -/
theorem linear_major_arc_prime_divisor_error {d P X : ℕ} (hd : 0 < d) (hP : 0 < P)
    (F : Finset (ℕ × ℕ)) (g : ℕ → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (hF : ∀ z ∈ F, 1 ≤ z.1 ∧ z.2.Prime ∧ P ≤ z.2 ∧ z.1 * z.2 ≤ X ∧ z.1.Coprime d)
    (hg : ∀ l ∈ Icc 1 (X / P), |g l| ≤ H) :
    |(∑ z ∈ F, g z.1) - ∑ z ∈ F.filter (fun z => (z.1 * z.2).Coprime d), g z.1| ≤
      H * ((X : ℝ) / P) * (Real.log d / Real.log 2) := by
  let B := F.filter (fun z => ¬ (z.1 * z.2).Coprime d)
  have hsplit : (∑ z ∈ F.filter (fun z => (z.1 * z.2).Coprime d), g z.1) +
      (∑ z ∈ B, g z.1) = ∑ z ∈ F, g z.1 :=
    sum_filter_add_sum_filter_not F (fun z => (z.1 * z.2).Coprime d) (fun z => g z.1)
  rw [← hsplit, add_sub_cancel_left]
  have hsub : B ⊆ (Icc 1 (X / P)) ×ˢ d.primeFactors := by
    intro z hz
    obtain ⟨hzF, hbad⟩ := mem_filter.mp hz
    obtain ⟨hl, hpp, hple, hmul, hcop⟩ := hF z hzF
    have hpd : z.2 ∣ d := by
      by_contra hnd
      exact hbad (Nat.coprime_mul_iff_left.mpr ⟨hcop, hpp.coprime_iff_not_dvd.mpr hnd⟩)
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hl, (Nat.le_div_iff_mul_le hP).mpr
      ((Nat.mul_le_mul_left _ hple).trans hmul)⟩,
      Nat.mem_primeFactors.mpr ⟨hpp, hpd, hd.ne'⟩⟩
  have hcard : (B.card : ℝ) ≤ ((X : ℝ) / P) * (Real.log d / Real.log 2) := by
    have hB : B.card ≤ (X / P) * d.primeFactors.card := by
      simpa using card_le_card hsub
    have hcount : (d.primeFactors.card : ℝ) ≤ Real.log d / Real.log 2 :=
      (le_div_iff₀ (Real.log_pos (by norm_num))).mpr
        (LeanLab.HeathBrown1985.card_primeFactors_mul_log_two_le d hd)
    calc
      _ ≤ ((X / P : ℕ) : ℝ) * d.primeFactors.card := by exact_mod_cast hB
      _ ≤ _ := mul_le_mul Nat.cast_div_le hcount (Nat.cast_nonneg _)
          (by positivity)
  calc
    _ ≤ ∑ z ∈ B, |g z.1| := by simpa only [Real.norm_eq_abs] using norm_sum_le B (fun z => g z.1)
    _ ≤ ∑ _z ∈ B, H := sum_le_sum (fun z hz => hg _ (mem_product.mp (hsub hz)).1)
    _ = H * B.card := by simp [mul_comm]
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hcard hH


/-- The prime-divisor correction in the linear major arcs remains bounded
after summing over the sieve moduli with reciprocal totient weights. -/
theorem linear_major_arc_total_prime_divisor_error :
    ∃ C : ℝ, 0 < C ∧ ∀ {K D P X : ℕ}, 0 < K → 0 < P →
      ∀ (F : ℕ → Finset (ℕ × ℕ)) (g : ℕ → ℝ) {H : ℝ}, 0 ≤ H →
      (∀ d ∈ Icc 1 D, ∀ z ∈ F d,
        1 ≤ z.1 ∧ z.2.Prime ∧ P ≤ z.2 ∧ z.1 * z.2 ≤ X ∧ z.1.Coprime d) →
      (∀ l ∈ Icc 1 (X / P), |g l| ≤ H) →
      ∑ d ∈ Icc 1 D,
        |(∑ z ∈ F d, g z.1) - ∑ z ∈ (F d).filter (fun z => (z.1 * z.2).Coprime d), g z.1| /
          (Nat.totient (K * d) : ℝ) ≤ C * H * ((X : ℝ) / P) * (1 + Real.log D) ^ 2 := by
  obtain ⟨C₀, hC₀, hφ⟩ := LeanLab.PNTPort.BV.sum_inv_totient_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C₀ / Real.log 2, div_pos hC₀ hlog2, ?_⟩
  intro K D P X hK hP F g H hH hF hg
  let E := H * ((X : ℝ) / P) * ((1 + Real.log D) / Real.log 2)
  have hE : 0 ≤ E := by
    have hlog := Real.log_natCast_nonneg D
    dsimp [E]
    positivity
  calc
    _ ≤ ∑ d ∈ Icc 1 D, E / (d.totient : ℝ) := by
      refine sum_le_sum (fun d hd => ?_)
      obtain ⟨hd₁, hd₂⟩ := mem_Icc.mp hd
      have hdpos : 0 < d := hd₁
      have hφpos : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hdpos
      have hφle : (d.totient : ℝ) ≤ (Nat.totient (K * d) : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.mul_pos hK hdpos))
          (Nat.totient_dvd_of_dvd (dvd_mul_left d K))
      have hdlog : Real.log d ≤ 1 + Real.log D := by
        have hh : Real.log (d : ℝ) ≤ Real.log (D : ℝ) :=
          Real.log_le_log (by exact_mod_cast hdpos) (by exact_mod_cast hd₂)
        linarith
      refine (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)).trans
        (div_le_div_of_nonneg_left hE hφpos hφle)
      refine (linear_major_arc_prime_divisor_error hdpos hP (F d) g hH (hF d hd) hg).trans ?_
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdlog hlog2.le) (by positivity)
    _ = E * ∑ d ∈ Icc 1 D, (1 : ℝ) / d.totient := by
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
    _ ≤ E * (C₀ * (1 + Real.log D)) := mul_le_mul_of_nonneg_left (hφ D) hE
    _ = _ := by dsimp [E]; ring

#print axioms linear_major_arc_coprime_quotient
#print axioms linear_major_arc_total_prime_divisor_error
#print axioms linear_major_arc_prime_divisor_error

end LeanLab.Teravainen2016

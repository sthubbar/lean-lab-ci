import LeanLab.LanguascoPintzZaccagnini2007.PintzSharp758
import LeanLab.Perelli1996.Series320
import LeanLab.Perelli1996.TotientRatio320
import LeanLab.HeathBrown1985.DivisorEps

/-!
Pintz, https://arxiv.org/abs/1804.05561v1, page 35 display 10.21.
The absolute coefficient tail loses a power of the relative cutoff.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset
open scoped Classical
open LeanLab.Perelli1996

/-- The classical complete sum in the LPZ encoding agrees with the Perelli
signed Ramanujan sum. This compares the finite factors in Pintz display 7.2. -/
theorem pintz_principal_complete_sum758 (q : ℕ) (m : ℤ) :
    (∑ h ∈ (Icc 1 q).filter (fun h => Nat.Coprime h q),
      phase131 ((h : ℝ) * (m : ℝ) / (q : ℝ))) = RamanujanInt400.ramanujanSumInt q m := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [RamanujanInt400.ramanujanSumInt]
  let f (h : ℕ) := if Nat.Coprime h q then
    phase131 ((h : ℝ) * (m : ℝ) / (q : ℝ)) else 0
  have hcop : Nat.Coprime q q ↔ Nat.Coprime 0 q := by simp [Nat.coprime_iff_gcd_eq_one]
  have heq : f q = f 0 := by
    dsimp [f]
    simp only [hcop]
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have hphase : (q : ℝ) * (m : ℝ) / (q : ℝ) = (m : ℝ) := by field_simp
    simp only [hphase, Nat.cast_zero, zero_mul, zero_div, phase_int131,
      show phase131 0 = 1 by simpa using phase_int131 0]
  have hI : Icc 1 q = Ico 1 (q + 1) := by ext j; simp
  have hsum : (∑ j ∈ Icc 1 q, f j) = ∑ j ∈ range q, f j := by
    rw [hI, sum_Ico_succ_top hq, range_eq_Ico, sum_eq_sum_Ico_succ_bot hq, heq, add_comm]
  rw [sum_filter, RamanujanInt400.ramanujanSumInt, sum_filter]
  change (∑ j ∈ Icc 1 q, f j) = _
  rw [hsum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : Nat.Coprime j q
  · simp only [f, ite_eq_left h]
    unfold phase131 Kernel.e
    congr 1
    push_cast
    ring
  · simp only [f, ite_eq_right h]

/-- The pole terms in Pintz display 7.2 are the classical coefficients
used in the finite divisor estimate for the tail. -/
theorem pintz_pole_term_eq_perelli758 (q n : ℕ) :
    pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) q (n : ℤ) =
      Series320.coefficient n q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [pintzCterm1129, pintzCsum1129, Series320.coefficient_zero]
  rw [pintzCterm_pole_ramanujan1129]
  simp only [ramanujan_one_eq_moebius1129 hq]
  rw [pintz_principal_complete_sum758, RamanujanInt400.ramanujanSumInt_eq_natAbs _ _ hq,
    Int.natAbs_neg, Int.natAbs_natCast]
  unfold Series320.coefficient
  ring

/-- The arithmetic tail in Pintz display 10.21 over an arbitrary finite set of
cofactors. The constant is uniform in the two levels, the index and the cutoff. -/
theorem pintz_coefficient_tail758 :
    ∃ K : ℝ, 0 < K ∧ ∀ (r₁ r₂ : ℕ) (χ₁ : DirichletCharacter ℂ r₁)
        (χ₂ : DirichletCharacter ℂ r₂),
      0 < r₁ → 0 < r₂ → ∀ n : ℕ, 0 < n → ∀ P : ℝ, 0 < P →
      ∀ s : Finset ℕ, (∀ t ∈ s, P < (t : ℝ)) →
        (∑ t ∈ s, ‖pintzCterm1129 χ₁ χ₂ (Nat.lcm r₁ r₂ * t) (n : ℤ)‖) ≤
          ‖pintzCterm1129 χ₁ χ₂ (Nat.lcm r₁ r₂) (n : ℤ)‖ *
            (K / P * ((n : ℝ) * n.divisors.card / n.totient)) := by
  obtain ⟨K, hK, htail⟩ := InverseTotient320.inverse_totient_sq_tail
  refine ⟨K, hK, ?_⟩
  intro r₁ r₂ χ₁ χ₂ hr₁ hr₂ n hn P hP s hs
  let L := Nat.lcm r₁ r₂
  have hL : 0 < L := Nat.lcm_pos hr₁ hr₂
  have : NeZero L := ⟨hL.ne'⟩
  have ht (t : ℕ) (hts : t ∈ s) : 0 < t := by
    exact_mod_cast hP.trans (hs t hts)
  have hterm (t : ℕ) (hts : t ∈ s) :
      ‖pintzCterm1129 χ₁ χ₂ (L * t) (n : ℤ)‖ ≤ ‖pintzCterm1129 χ₁ χ₂ L (n : ℤ)‖ *
        ‖Series320.coefficient n t‖ := by
    by_cases hcop : L.Coprime t
    · have : NeZero t := ⟨(ht t hts).ne'⟩
      have : NeZero (L * t) := ⟨(Nat.mul_pos hL (ht t hts)).ne'⟩
      rw [pintzCterm_coprime_factor758 hcop χ₁ χ₂
        (Nat.dvd_lcm_left r₁ r₂) (Nat.dvd_lcm_right r₁ r₂),
        pintz_pole_term_eq_perelli758, norm_mul]
    · rw [pintzCterm_zero_of_shared_lcm_prime758 hr₁ hr₂ χ₁ χ₂ (ht t hts) hcop, norm_zero]
      positivity
  change (∑ t ∈ s, ‖pintzCterm1129 χ₁ χ₂ (L * t) (n : ℤ)‖) ≤ _
  calc
    _ ≤ ‖pintzCterm1129 χ₁ χ₂ L (n : ℤ)‖ * ∑ t ∈ s, ‖Series320.coefficient n t‖ := by
      rw [mul_sum]
      exact sum_le_sum hterm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      calc
        _ ≤ ∑ q ∈ s, 1 / ((q.totient : ℝ) * (q / Nat.gcd q n).totient) :=
          sum_le_sum fun t hts => Ramanujan400.norm_weighted_ramanujanSum_le t n (ht t hts)
        _ ≤ _ := Tail320.finite_totient_tail n hn P K hP htail s
          (fun t hts => ⟨ht t hts, hs t hts⟩)

/-- If the relative cutoff is X to the power ε, the coefficient tail is at
most a constant times X to the power minus ε over two. This is the
coefficient estimate in Pintz display 10.21 before multiplying by the energy. -/
theorem pintz_large_modulus_coefficient_tail758 (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ), 2 ≤ X →
      ∀ (r₁ r₂ : ℕ) (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂),
      0 < r₁ → 0 < r₂ → χ₁.IsPrimitive → χ₂.IsPrimitive → (Nat.lcm r₁ r₂ : ℝ) ≤ X →
      ∀ n : ℕ, 0 < n → (n : ℝ) ≤ X →
      ∀ s : Finset ℕ, (∀ t ∈ s, X ^ ε < (t : ℝ)) →
        (∑ t ∈ s, ‖pintzCterm1129 χ₁ χ₂ (Nat.lcm r₁ r₂ * t) (n : ℤ)‖) ≤ C * X ^ (-ε / 2) := by
  obtain ⟨K, hK, htail⟩ := pintz_coefficient_tail758
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (4 / ε))
  have hk₁ : 1 ≤ k := by exact_mod_cast (le_max_left 1 (4 / ε)).trans hk.le
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkinv : ((k : ℝ)⁻¹) ≤ ε / 4 := by
    have hle : (4 : ℝ) / ε ≤ (k : ℝ) := (le_max_right _ _).trans hk.le
    have h : (4 : ℝ) ≤ (k : ℝ) * ε := (div_le_iff₀ hε).mp hle
    rw [← one_div, div_le_iff₀ hkpos]
    nlinarith
  obtain ⟨D, hD, hdivcount⟩ := LeanLab.HeathBrown1985.card_divisors_le_rpow k hk₁
  let A : ℝ := 1 + 8 / ε
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨4 * K * D * A ^ 2, by positivity, ?_⟩
  intro X hX r₁ r₂ χ₁ χ₂ hr₁ hr₂ h₁ h₂ hLX n hn hnX s hs
  let L := Nat.lcm r₁ r₂
  have hL : 0 < L := Nat.lcm_pos hr₁ hr₂
  have : NeZero L := ⟨hL.ne'⟩
  have hX₀ : 0 < X := by linarith
  have hX₁ : 1 ≤ X := by linarith
  have hbase : ‖pintzCterm1129 χ₁ χ₂ L (n : ℤ)‖ ≤ 2 * (1 + Real.log X) := by
    calc
      _ ≤ ∏ p ∈ L.primeFactors,
        if p ∣ n then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2 :=
        pintz_base_coefficient_le758 χ₁ χ₂ h₁ h₂ n
      _ ≤ ∏ p ∈ L.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
        apply Finset.prod_le_prod₀
        · intro p hp
          have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          split_ifs
          · exact div_nonneg (by linarith) (by linarith)
          · apply sub_nonneg.mpr
            rw [div_le_one (pow_pos (by linarith) 2)]
            nlinarith
        · intro p hp
          split_ifs
          · exact le_rfl
          · have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
            calc
              1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ (1 : ℝ) := sub_le_self _ (by positivity)
              _ ≤ (p : ℝ) / ((p : ℝ) - 1) := (le_div_iff₀ (by linarith)).mpr (by linarith)
      _ = (L : ℝ) / L.totient := (TotientRatio320.ratio_eq_product L hL).symm
      _ ≤ 2 * (1 + Real.log L) := TotientRatio320.ratio_le_log L hL
      _ ≤ _ := by have h := Real.log_le_log (show (0 : ℝ) < L by exact_mod_cast hL) hLX; linarith
  have hnlog : (n : ℝ) / n.totient ≤ 2 * (1 + Real.log X) := by
    have h₀ := TotientRatio320.ratio_le_log n hn
    have h₁' := Real.log_le_log (show (0 : ℝ) < n by exact_mod_cast hn) hnX
    linarith
  have hnD : (n.divisors.card : ℝ) ≤ D * X ^ (ε / 4) := by
    calc
      _ ≤ D * (n : ℝ) ^ ((k : ℝ)⁻¹) := hdivcount n hn
      _ ≤ D * X ^ ((k : ℝ)⁻¹) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX₁ hkinv) hD.le
  have hlog : 1 + Real.log X ≤ A * X ^ (ε / 8) := by
    have hlog := Real.log_le_rpow_div hX₀.le (show 0 < ε / 8 by positivity)
    have hp : 1 ≤ X ^ (ε / 8) := Real.one_le_rpow hX₁ (by positivity)
    have hε₀ : ε ≠ 0 := hε.ne'
    have hId : X ^ (ε / 8) / (ε / 8) = (8 / ε) * X ^ (ε / 8) := by field_simp
    rw [hId] at hlog
    dsimp only [A]
    nlinarith
  calc
    _ ≤ ‖pintzCterm1129 χ₁ χ₂ L (n : ℤ)‖ *
        (K / X ^ ε * ((n : ℝ) * n.divisors.card / n.totient)) :=
      htail r₁ r₂ χ₁ χ₂ hr₁ hr₂ n hn (X ^ ε) (Real.rpow_pos_of_pos hX₀ ε) s hs
    _ = K * ‖pintzCterm1129 χ₁ χ₂ L (n : ℤ)‖ *
        ((n : ℝ) / n.totient) * (n.divisors.card : ℝ) / X ^ ε := by ring
    _ ≤ K * (2 * (1 + Real.log X)) * (2 * (1 + Real.log X)) *
        (D * X ^ (ε / 4)) / X ^ ε := by
      gcongr
      all_goals have := Real.log_nonneg hX₁; positivity
    _ ≤ K * (2 * (A * X ^ (ε / 8))) * (2 * (A * X ^ (ε / 8))) *
        (D * X ^ (ε / 4)) / X ^ ε := by
      gcongr
      all_goals have := Real.log_nonneg hX₁; positivity
    _ = _ := by
      have he : X ^ (ε / 8) * X ^ (ε / 8) * X ^ (ε / 4) / X ^ ε = X ^ (-ε / 2) := by
        rw [← Real.rpow_add hX₀, ← Real.rpow_add hX₀, ← Real.rpow_sub hX₀]
        congr 1
        ring
      rw [← he]
      ring

end LeanLab.LPZ2007

import LeanLab.BHP1997.DecompC165dBase312
import LeanLab.BHP1997.S208PrimeBlockCoprime

namespace LeanLab.BHP1997.DecompC165d

open Complex

/-- P0069 page 20, Lemma 5. Removing the principal character from the rough sum
only loses multiples of prime divisors of the modulus at least as large as z. -/
theorem s208_rough_principal_difference {q : ℕ} (hq : 0 < q)
    {z u v : ℝ} (hz : 0 < z) (hu : 0 < u) (huv : u ≤ v) (t : ℝ) :
    ‖(∑ m ∈ (Finset.range (⌊v⌋₊ + 1)).filter
        (fun m : ℕ => u < (m : ℝ) ∧ (m : ℝ) ≤ v),
        (upperRough m z : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) -
      (∑ m ∈ (Finset.range (⌊v⌋₊ + 1)).filter
        (fun m : ℕ => u < (m : ℝ) ∧ (m : ℝ) ≤ v),
        (upperRough m z : ℂ) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤
      (q.primeFactors.card : ℝ) * (v / z) * u ^ (-1 / 2 : ℝ) := by
  classical
  let s : ℂ := 1 / 2 + (t : ℂ) * I
  let S := (Finset.range (⌊v⌋₊ + 1)).filter
    (fun m : ℕ => u < (m : ℝ) ∧ (m : ℝ) ≤ v)
  let bad := S.filter (fun m => (∀ p : ℕ, p ∈ m.primeFactors → z ≤ (p : ℝ)) ∧ ¬ m.Coprime q)
  let D := q.primeFactors.filter (fun p : ℕ => z ≤ (p : ℝ))
  let F (p : ℕ) := (Finset.range (⌊v⌋₊ + 1)).filter (fun m => m ≠ 0 ∧ p ∣ m)
  let f (m : ℕ) : ℂ := 1 / (m : ℂ) ^ s
  have hdiff : (∑ m ∈ S, (upperRough m z : ℂ) *
      (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s) -
      (∑ m ∈ S, (upperRough m z : ℂ) / (m : ℂ) ^ s) = -∑ m ∈ bad, f m := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    unfold bad
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hr : ∀ p : ℕ, p ∈ m.primeFactors → z ≤ (p : ℝ)
    · rw [show upperRough m z = 1 from ite_eq_left hr]
      by_cases hc : m.Coprime q
      · have hunit := (ZMod.isUnit_iff_coprime m q).mpr hc
        rw [ite_eq_right (fun h => h.2 hc)]
        simp [MulChar.one_apply hunit]
      · have hnon : ¬ IsUnit (m : ZMod q) := fun h => hc ((ZMod.isUnit_iff_coprime m q).mp h)
        rw [ite_eq_left ⟨hr, hc⟩]
        simp [f, MulChar.map_nonunit _ hnon]
    · rw [show upperRough m z = 0 from ite_eq_right hr, ite_eq_right (fun h => hr h.1)]
      simp
  change ‖(∑ m ∈ S, _) - (∑ m ∈ S, _)‖ ≤ _
  rw [hdiff, norm_neg]
  have hcard : (bad.card : ℝ) ≤ (q.primeFactors.card : ℝ) * (v / z) := by
    have hsub : bad ⊆ D.biUnion F := by
      intro m hm
      obtain ⟨hmS, hr, hc⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmrg, hmu, _⟩ := Finset.mem_filter.mp hmS
      have hm0 : 0 < m := Nat.cast_pos.mp (hu.trans hmu)
      obtain ⟨p, hp, hpm, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      refine Finset.mem_biUnion.mpr ⟨p, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨hp.mem_primeFactors hpq hq.ne',
          hr p (hp.mem_primeFactors hpm hm0.ne')⟩
      · exact Finset.mem_filter.mpr ⟨hmrg, hm0.ne', hpm⟩
    calc
      _ ≤ ∑ p ∈ D, ((F p).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ D, v / z := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨hpq, hzp⟩ := Finset.mem_filter.mp hp
        have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hpq).pos
        rw [show (F p).card = ⌊v⌋₊ / p from Nat.card_multiples' _ _]
        have hd : ((⌊v⌋₊ / p : ℕ) : ℝ) * p ≤ (⌊v⌋₊ : ℕ) := by
          exact_mod_cast Nat.div_mul_le_self ⌊v⌋₊ p
        calc
          _ ≤ v / (p : ℝ) := (le_div_iff₀ hp0).mpr
            (hd.trans (Nat.floor_le (hu.le.trans huv)))
          _ ≤ v / z := div_le_div_of_nonneg_left (hu.le.trans huv) hz hzp
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_filter_le q.primeFactors (fun p : ℕ => z ≤ (p : ℝ))))
          (div_nonneg (hu.le.trans huv) hz.le)
  have hs : s.re = 1 / 2 := by norm_num [s, Complex.mul_re]
  calc
    _ ≤ ∑ m ∈ bad, ‖f m‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ bad, u ^ (-1 / 2 : ℝ) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hmu := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.1
      have hm0 : 0 < m := Nat.cast_pos.mp (hu.trans hmu)
      change ‖1 / (m : ℂ) ^ s‖ ≤ _
      rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos hm0, hs,
        one_div, ← Real.rpow_neg (Nat.cast_nonneg m), neg_div]
      exact Real.rpow_le_rpow_of_nonpos hu hmu.le (by norm_num)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hu.le _)

/-- P0069 page 20, Lemma 5. For the sifting levels on page 19, removing
the principal character costs less than every fixed logarithmic power. -/
theorem s208_rough_principal_difference_eventually (A : ℝ) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ q : ℕ, 0 < q → (q : ℝ) ≤ x →
      ∀ z M u v : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ z → 0 < M →
        M ≤ u → u ≤ v → v ≤ 2 * M → ∀ t : ℝ,
      ‖(∑ m ∈ (Finset.range (⌊v⌋₊ + 1)).filter
          (fun m : ℕ => u < (m : ℝ) ∧ (m : ℝ) ≤ v),
          (upperRough m z : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) -
        (∑ m ∈ (Finset.range (⌊v⌋₊ + 1)).filter
          (fun m : ℕ => u < (m : ℝ) ∧ (m : ℝ) ≤ v),
          (upperRough m z : ℂ) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤
        M ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  have hr : 0 < (9 / 10 : ℝ) := by norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ho := ((isLittleO_rpow_exp_atTop ((A + 1) / (9 / 10 : ℝ))).comp_tendsto
    ((tendsto_rpow_atTop hr).comp Real.tendsto_log_atTop)).bound
      (show 0 < Real.log 2 / 2 by positivity)
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ), ho] with x hx hpow
  intro q hq hqx z M u v hz hM hMu huv hv t
  let L := Real.log x
  have hL : 0 < L := Real.log_pos hx
  have hz0 : 0 < z := (Real.exp_pos _).trans_le hz
  change ‖(L ^ (9 / 10 : ℝ)) ^ ((A + 1) / (9 / 10 : ℝ))‖ ≤
    (Real.log 2 / 2) * ‖Real.exp (L ^ (9 / 10 : ℝ))‖ at hpow
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hL.le _) _),
    Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.rpow_mul hL.le,
    show (9 / 10 : ℝ) * ((A + 1) / (9 / 10 : ℝ)) = A + 1 by ring] at hpow
  have hdecay : (Real.log x / Real.log 2) * (2 / z) ≤ Real.log x ^ (-A) := by
    change (L / Real.log 2) * (2 / z) ≤ L ^ (-A)
    have hcoef : (2 / Real.log 2) * L ^ (A + 1) / z ≤ 1 := by
      apply (div_le_iff₀ hz0).mpr
      calc
        _ ≤ (2 / Real.log 2) * ((Real.log 2 / 2) * z) :=
          mul_le_mul_of_nonneg_left (hpow.trans (mul_le_mul_of_nonneg_left hz (by positivity)))
            (by positivity)
        _ = _ := by field_simp
    calc
      _ = ((2 / Real.log 2) * L ^ (A + 1) / z) * L ^ (-A) := by
        have he : L ^ (A + 1) * L ^ (-A) = L := by
          rw [← Real.rpow_add hL, show A + 1 + -A = 1 by ring, Real.rpow_one]
        calc
          _ = (2 / Real.log 2 / z) * L := by ring
          _ = (2 / Real.log 2 / z) * (L ^ (A + 1) * L ^ (-A)) := by rw [he]
          _ = _ := by ring
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hL.le (-A))
  have hcard : (q.primeFactors.card : ℝ) ≤ Real.log x / Real.log 2 :=
    (s208_primeFactors_card_le_log hq).trans <|
      div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr hq) hqx) hlog2.le
  have hscale : (v / z) * u ^ (-1 / 2 : ℝ) ≤ (2 / z) * M ^ (1 / 2 : ℝ) := by
    calc
      _ ≤ (2 * M / z) * M ^ (-1 / 2 : ℝ) :=
        mul_le_mul (div_le_div_of_nonneg_right hv hz0.le)
          (Real.rpow_le_rpow_of_nonpos hM hMu (by norm_num))
          (Real.rpow_nonneg (hM.trans_le hMu).le _) (by positivity)
      _ = (2 / z) * (M * M ^ (-1 / 2 : ℝ)) := by ring
      _ = _ := by
        rw [show M * M ^ (-1 / 2 : ℝ) = M ^ (1 / 2 : ℝ) by
          nth_rw 1 [← Real.rpow_one M]
          rw [← Real.rpow_add hM]
          norm_num]
  calc
    _ ≤ (q.primeFactors.card : ℝ) * (v / z) * u ^ (-1 / 2 : ℝ) :=
      s208_rough_principal_difference hq hz0 (hM.trans_le hMu) huv t
    _ ≤ (Real.log x / Real.log 2) * ((2 / z) * M ^ (1 / 2 : ℝ)) := by
      rw [mul_assoc]
      exact mul_le_mul hcard hscale
        (mul_nonneg (div_nonneg (hM.trans_le (hMu.trans huv)).le hz0.le)
          (Real.rpow_nonneg (hM.trans_le hMu).le _)) (div_nonneg hL.le hlog2.le)
    _ = ((Real.log x / Real.log 2) * (2 / z)) * M ^ (1 / 2 : ℝ) := by rw [mul_assoc]
    _ ≤ _ := by
      rw [mul_comm (M ^ (1 / 2 : ℝ))]
      exact mul_le_mul_of_nonneg_right hdecay (by positivity)

end LeanLab.BHP1997.DecompC165d

import LeanLab.BHP1997.S208RootLogHeight
import LeanLab.BHP1997.S208RoughBlockCoprime
import LeanLab.BHP1997.S64PerronBase

namespace LeanLab.BHP1997.DecompC165d

open Complex Filter DecompC165b

/-- P0069 page 20, Lemma 5. The reciprocal height bound persists at the
prime lengths used in the rough factor decomposition. -/
theorem s208_prime_inverse_height_rough_scale :
    ∃ b : ℝ, 0 < b ∧ ∃ K X : ℝ, 0 ≤ K ∧ ∀ x : ℝ, X ≤ x →
      ∀ u v : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ u → u ≤ v → v ≤ 2 * u →
      ∀ t : ℝ, 1 ≤ |t| →
        |t| ≤ Real.exp (b * Real.log x ^ (9 / 20 : ℝ)) →
        ‖∑ p ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,
          1 / (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * u ^ (1 / 2 : ℝ) / |t| := by
  obtain ⟨b, hb, K, U, hK, hU⟩ := s208_prime_inverse_height_root_log (show 0 < (1 : ℝ) by norm_num)
  refine ⟨b, hb, ?_⟩
  let f (x : ℝ) := Real.exp (Real.log x ^ (9 / 10 : ℝ))
  have hft : Tendsto f atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop)
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hft.eventually_ge_atTop U)
  refine ⟨K, max X (Real.exp 1), hK, ?_⟩
  intro x hx u v hu huv hv t hlo hhi
  have hlog : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hx)
  have hlog0 := zero_le_one.trans hlog
  have hlogf : Real.log (f x) = Real.log x ^ (9 / 10 : ℝ) := Real.log_exp _
  have ht₂ : |t| ≤ Real.exp (b * Real.sqrt (Real.log (f x))) := by
    refine hhi.trans_eq ?_
    rw [hlogf, Real.sqrt_eq_rpow, ← Real.rpow_mul hlog0]
    rw [show (9 / 10 : ℝ) * (1 / 2 : ℝ) = 9 / 20 by norm_num]
  exact hU (f x) (hX x ((le_max_left _ _).trans hx)) u v
    (by simpa only [Real.rpow_one] using hu) huv hv t hlo ht₂

/-- P0069 page 19 display 3.32 and page 20 Lemma 5. The strong prime number
theorem gives prime cancellation at the smaller prime lengths of the rough
factor argument. The upper height has exponent nine twentieths on log x. -/
theorem s208_prime_twist_rough_scale :
    ∃ b : ℝ, 0 < b ∧ ∀ A : ℝ, ∃ K X : ℝ, 0 ≤ K ∧ ∀ x : ℝ, X ≤ x →
      ∀ u v : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ u → u ≤ v → v ≤ 2 * u →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| →
        |t| ≤ Real.exp (b * Real.log x ^ (9 / 20 : ℝ)) →
        ‖∑ p ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,
          1 / (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * u ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  obtain ⟨b, hb, K, X, hK, hX⟩ := s208_prime_inverse_height_rough_scale
  refine ⟨b, hb, fun A => ?_⟩
  obtain ⟨U, hU⟩ := f11051_height_log_saving A
  refine ⟨K, max 1 (max X U), hK, ?_⟩
  intro x hx u v hu huv hv t htlo hthi
  have hx1 := (le_max_left _ _).trans hx
  have hxXU := (le_max_right _ _).trans hx
  have ht1 : 1 ≤ |t| := (Real.one_le_exp (Real.rpow_nonneg (Real.log_nonneg hx1) _)).trans htlo
  refine (hX x ((le_max_left _ _).trans hxXU) u v hu huv hv t ht1 hthi).trans ?_
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (hU x ((le_max_right _ _).trans hxXU) t htlo)
    (mul_nonneg hK (Real.rpow_nonneg ((Real.exp_pos _).trans_le hu).le _))

/-- P0069 page 19 display 3.32. The sifting threshold dominates any fixed
logarithmic power times the square root logarithm scale of the rough height range. -/
theorem s208_rough_threshold_dominates (A d : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop,
      Real.log x ^ A * Real.exp (d * Real.log x ^ (9 / 20 : ℝ)) ≤
        Real.exp (c * Real.log x ^ (9 / 10 : ℝ)) := by
  let f (x : ℝ) := Real.log x ^ (9 / 20 : ℝ)
  have hf : Tendsto f atTop atTop := (tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop
  have he := Real.tendsto_log_atTop.eventually
    (f11051_eventually_exp_neg_rpow_le A (9 / 10) (c / 2) (by norm_num) (half_pos hc))
  filter_upwards [he, hf.eventually_ge_atTop (d / (c / 2))] with x hx hfx
  let L := Real.log x
  have hL : 0 < L := zero_lt_one.trans_le hx.1
  have hf0 : 0 ≤ f x := Real.rpow_nonneg hL.le _
  have hsq : (f x) ^ 2 = L ^ (9 / 10 : ℝ) := by
    dsimp [f, L]
    rw [← Real.rpow_mul_natCast hL.le]
    congr 1
    norm_num
  have hd : d * f x ≤ (c / 2) * L ^ (9 / 10 : ℝ) := by
    have h := (div_le_iff₀ (half_pos hc)).mp hfx
    rw [← hsq, pow_two]
    nlinarith [mul_le_mul_of_nonneg_right h hf0]
  have hlog : L ^ A ≤ Real.exp ((c / 2) * L ^ (9 / 10 : ℝ)) := by
    have h := hx.2
    rw [Real.exp_neg, Real.rpow_neg hL.le] at h
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (Real.exp_pos _)) h
  change L ^ A * Real.exp (d * f x) ≤ _
  calc
    _ ≤ Real.exp ((c / 2) * L ^ (9 / 10 : ℝ)) * Real.exp ((c / 2) * L ^ (9 / 10 : ℝ)) :=
      mul_le_mul hlog (Real.exp_le_exp.mpr hd) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- P0069 page 19 display 3.32. Sifting a block from u to twice u at
the level u keeps exactly the primes once u exceeds two. -/
theorem s208_rough_as_prime {u : ℝ} {n : ℕ} (hu : 2 < u) (hlo : u < (n : ℝ))
    (hhi : (n : ℝ) ≤ 2 * u) :
    upperRough n u = if n.Prime then 1 else 0 := by
  classical
  by_cases hp : n.Prime
  · simp [upperRough, hp, hlo.le]
  · rw [ite_eq_right hp]
    unfold upperRough
    refine ite_eq_right ?_
    intro h
    have hn0 : 0 < n := Nat.cast_pos.mp (show (0 : ℝ) < (n : ℝ) by linarith)
    have hn1 : n ≠ 1 := by
      rintro rfl
      norm_num at hlo
      linarith
    have hmin := (Nat.minFac_prime hn1).mem_primeFactors (Nat.minFac_dvd n) hn0.ne'
    have hsq : ((n.minFac : ℝ) ^ 2) ≤ (n : ℝ) := by
      exact_mod_cast Nat.minFac_sq_le_self hn0 hp
    have h₁ := pow_le_pow_left₀ (by linarith : 0 ≤ u) (h n.minFac hmin) 2
    nlinarith

/-- P0069 page 20, Lemma 5. The principal character correction preserves the
reciprocal height bound at the rough sifting scale. -/
theorem s208_prime_block_rough_inverse_height {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ b : ℝ, 0 < b ∧ ∃ K X : ℝ, 0 ≤ K ∧ ∀ x : ℝ, X ≤ x →
      ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ u v : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ u → u ≤ v → v ≤ 2 * u →
      ∀ t : ℝ, 1 ≤ |t| →
        |t| ≤ Real.exp (b * Real.log x ^ (9 / 20 : ℝ)) →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
            (fun p : ℕ => p.Prime ∧ u < (p : ℝ) ∧ (p : ℝ) ≤ v),
          (1 : DirichletCharacter ℂ q) (p : ZMod q) /
            (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * u ^ (1 / 2 : ℝ) / |t| := by
  obtain ⟨b, hb, K, X, hK, hX⟩ := s208_prime_inverse_height_rough_scale
  refine ⟨b, hb, ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlarge : Tendsto (fun x : ℝ => Real.exp (Real.log x ^ (9 / 10 : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop)
  obtain ⟨V, hV⟩ := eventually_atTop.mp
    ((hlarge.eventually_gt_atTop (2 : ℝ)).and
      ((s208_rough_threshold_dominates 2 b zero_lt_one).and
        (Real.tendsto_log_atTop.eventually_ge_atTop (2 / Real.log 2))))
  refine ⟨K + 1, max 1 (max X V), by positivity, ?_⟩
  intro x hx q hq hqQ u v hu huv hv t htl hth
  have hx1 := (le_max_left _ _).trans hx
  have hx0 := zero_le_one.trans hx1
  have hxX := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxV := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  obtain ⟨hV2, hthreshold, hL⟩ := hV x hxV
  simp only [one_mul] at hthreshold
  have hu2 := hV2.trans_le hu
  have hu0 : 0 ≤ u := zero_le_two.trans hu2.le
  have hv0 := hu0.trans huv
  have hY : 1 ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx1 (by linarith)
  have hqX : (q : ℝ) ≤ x := (Nat.cast_le.mpr hqQ).trans <| (S64LowExcCharNP.sieveQ_le_sixteenth hY).trans (by
    rw [← Real.rpow_mul hx0]
    calc
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = _ := Real.rpow_one _)
  classical
  let S := (Finset.range (⌊v⌋₊ + 1)).filter (fun n : ℕ => u < (n : ℝ) ∧ (n : ℝ) ≤ v)
  let s : ℂ := 1 / 2 + (t : ℂ) * I
  have hS : S.filter Nat.Prime = (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime := by
    ext n
    simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨_, hu', hv'⟩, hn⟩
      exact ⟨⟨(Nat.floor_lt hu0).2 hu', Nat.le_floor hv'⟩, hn⟩
    · rintro ⟨⟨hu', hv'⟩, hn⟩
      exact ⟨⟨Nat.lt_succ_of_le hv', (Nat.floor_lt hu0).1 hu',
        (Nat.cast_le.mpr hv').trans (Nat.floor_le hv0)⟩, hn⟩
  have hS' : (Finset.range (⌊v⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ u < (p : ℝ) ∧ (p : ℝ) ≤ v) = S.filter Nat.Prime := by
    ext n
    simp only [S, Finset.mem_filter]
    tauto
  have hreindex (F : ℕ → ℂ) :
      (∑ n ∈ S, (upperRough n u : ℂ) * F n) = ∑ n ∈ S.filter Nat.Prime, F n := by
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hs := (Finset.mem_filter.mp hn).2
    rw [s208_rough_as_prime hu2 hs.1 (hs.2.trans hv)]
    split_ifs <;> simp
  have huPos : 0 < u := zero_lt_two.trans hu2
  have hdiff := s208_rough_principal_difference (Nat.succ_le_iff.mp hq) huPos huPos huv t
  change ‖(∑ n ∈ S, _) - ∑ n ∈ S, _‖ ≤ _ at hdiff
  have h₁ := hreindex (fun n => (1 : DirichletCharacter ℂ q) (n : ZMod q) / (n : ℂ) ^ s)
  have h₂ := hreindex (fun n => 1 / (n : ℂ) ^ s)
  simp only [← mul_div_assoc, mul_one] at h₁ h₂
  rw [h₁, h₂] at hdiff
  let L := Real.log x
  have hL0 := Real.log_nonneg hx1
  have ht0 : 0 < |t| := zero_lt_one.trans_le htl
  have hqc : (q.primeFactors.card : ℝ) ≤ L / Real.log 2 :=
    (s208_primeFactors_card_le_log (Nat.succ_le_iff.mp hq)).trans
      (div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr hq) hqX) hlog2.le)
  have hL2 : 2 * L / Real.log 2 ≤ L ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    calc
      _ = (2 / Real.log 2) * L := by ring
      _ ≤ _ := by simpa [pow_two] using mul_le_mul_of_nonneg_right hL hL0
  have hcoef : (2 * L / Real.log 2) / u ≤ 1 / |t| := by
    apply (le_div_iff₀ ht0).mpr
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ huPos).mpr
    rw [one_mul]
    exact (mul_le_mul hL2 hth (abs_nonneg _) (by positivity)).trans (hthreshold.trans hu)
  have hcor :
      (q.primeFactors.card : ℝ) * (v / u) * u ^ (-1 / 2 : ℝ) ≤ u ^ (1 / 2 : ℝ) / |t| := calc
    _ ≤ (L / Real.log 2) * 2 * u ^ (-1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hqc ((div_le_iff₀ huPos).mpr (by simpa [mul_comm] using hv))
          (div_nonneg hv0 hu0) (div_nonneg hL0 hlog2.le)) (Real.rpow_nonneg hu0 _)
    _ = ((2 * L / Real.log 2) / u) * u ^ (1 / 2 : ℝ) := by
      rw [show (-1 / 2 : ℝ) = 1 / 2 - 1 by norm_num, Real.rpow_sub huPos, Real.rpow_one]
      ring
    _ ≤ _ := by
      rw [show u ^ (1 / 2 : ℝ) / |t| = (1 / |t|) * u ^ (1 / 2 : ℝ) by ring]
      exact mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hu0 _)
  have hbare := hX x hxX u v hu huv hv t htl hth
  rw [← hS] at hbare
  rw [hS']
  calc
    _ ≤ _ := norm_le_norm_add_norm_sub' _ _
    _ ≤ _ := add_le_add hbare (hdiff.trans hcor)
    _ = _ := by ring

/-- P0069 page 20, Lemma 5. The principal character prime estimate at
the rough sifting scale holds over the same longer lower height band. -/
theorem s208_prime_block_rough_scale {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ b : ℝ, 0 < b ∧ ∀ A : ℝ, 0 < A → ∃ K X : ℝ, ∀ x : ℝ, X ≤ x →
      ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ u v : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ u → u ≤ v → v ≤ 2 * u →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| →
        |t| ≤ Real.exp (b * Real.log x ^ (9 / 20 : ℝ)) →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
            (fun p : ℕ => p.Prime ∧ u < (p : ℝ) ∧ (p : ℝ) ≤ v),
          (1 : DirichletCharacter ℂ q) (p : ZMod q) /
            (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * u ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  obtain ⟨b, hb, K, X, hK, hX⟩ := s208_prime_block_rough_inverse_height hε hε8
  refine ⟨b, hb, fun A _ => ?_⟩
  obtain ⟨U, hU⟩ := f11051_height_log_saving A
  refine ⟨K, max 1 (max X U), ?_⟩
  intro x hx q hq hqQ u v hu huv hv t htlo hthi
  have hx1 := (le_max_left _ _).trans hx
  have hxXU := (le_max_right _ _).trans hx
  have ht1 : 1 ≤ |t| := (Real.one_le_exp (Real.rpow_nonneg (Real.log_nonneg hx1) _)).trans htlo
  refine (hX x ((le_max_left _ _).trans hxXU) q hq hqQ u v hu huv hv t ht1 hthi).trans ?_
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (hU x ((le_max_right _ _).trans hxXU) t htlo)
    (mul_nonneg hK (Real.rpow_nonneg ((Real.exp_pos _).trans_le hu).le _))

end LeanLab.BHP1997.DecompC165d

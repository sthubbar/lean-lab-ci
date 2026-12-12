/-
Cai 2002, pages 602 to 604, displays 4.8 to 4.15.
The two upper bounds are conditional on the Wu discrepancy for their own supports.
Source https://doi.org/10.1007/s101140200168
Wu source https://doi.org/10.1093/qmath/44.1.109
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.SelbergSwitching777
import LeanLab.Cai2002.RosserDimension781
import LeanLab.Cai2002.Split118SieveTwoHuxley
import LeanLab.Cai2002.WuLiteral

open Filter Finset Real
open scoped Topology

namespace LeanLab.Cai2002

/-- LEAF. Cai page 602, the product set E in display 4.8. Class EASY.
The two enumerations describe the same mixed prime products. -/
theorem caiE118Two_eq_switchedE816 (N : ℕ) (hN : 2 ≤ N) :
    caiE118Two N = switchedE118 N := by
  classical
  ext e
  simp only [caiE118Two, switchedE118, mem_filter, mem_image]
  constructor
  · rintro ⟨_, p, _, q, _, hp, hq, rfl, hp1, hp2, hq1, hq2, hc⟩
    exact ⟨(p, q), (mem_switchedPairs118_iff N p q hN).2
      ⟨hp, hq, hp1, hp2, hq1, hq2, hc⟩, rfl⟩
  · rintro ⟨⟨p, q⟩, hpq, rfl⟩
    have hmem := mem_product.mp (mem_filter.mp hpq).1
    obtain ⟨hp, hq, hp1, hp2, hq1, hq2, hc⟩ := (mem_switchedPairs118_iff N p q hN).1 hpq
    have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hprod := (switched_product_range118 (N : ℝ) p q hNr hp1 hp2 hq1 hq2).2
    have hupper : (N : ℝ) ^ (2 / 3 : ℝ) ≤ N := by
      simpa using rpow_le_rpow_of_exponent_le hNr.le (by norm_num : (2 / 3 : ℝ) ≤ 1)
    have hlt : p * q < N := by exact_mod_cast hprod.trans_le hupper
    exact ⟨mem_range.mpr (show p * q < N + 1 by omega), p, hmem.1, q, hmem.2,
      hp, hq, rfl, hp1, hp2, hq1, hq2, hc⟩

/-- LEAF. Cai pages 603 to 604, display 4.13. Class MEDIUM.
The logarithm at the lower endpoint differs from the logarithm at the
upper endpoint by a bounded amount, uniformly over the product support. -/
theorem switched_lower_log816 (η : ℝ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ e : ℕ, 0 < e → (e : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) →
      0 < log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e) ∧
      log ((N : ℝ) / e) ≤ (1 + η) * log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e) := by
  obtain ⟨N0, hN0⟩ := switched_endpoint_large337
  have hpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.05)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop N0, eventually_ge_atTop (2 : ℕ),
    hpow.eventually_ge_atTop 2, hlog.eventually_ge_atTop (3 * ((1 + η) * log 2) / η)]
    with N hlarge hN hpowN hlogN
  intro e he hE
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hepos : (0 : ℝ) < e := Nat.cast_pos.mpr he
  let a := ((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e
  let b := (N : ℝ) / e
  have hap : 0 < log a := by
    have ha := hN0 N hlarge e he hE
    have h := log_le_log (exp_pos 1) ha
    rw [log_exp] at h
    exact zero_lt_one.trans_le h
  have hpowN' : (2 : ℝ) ≤ (N : ℝ) ^ (0.05 : ℝ) := hpowN
  have hhalf : 2 * (N : ℝ) ^ (0.95 : ℝ) ≤ N := by
    calc
      _ ≤ (N : ℝ) ^ (0.05 : ℝ) * (N : ℝ) ^ (0.95 : ℝ) :=
        mul_le_mul_of_nonneg_right hpowN' (by positivity)
      _ = _ := by rw [← rpow_add hNpos]; norm_num
  have hab : b / 2 ≤ a := by
    dsimp [a, b]
    rw [div_div, div_le_div_iff₀ (by positivity : 0 < (e : ℝ) * 2) hepos]
    nlinarith [mul_nonneg hepos.le (sub_nonneg.mpr hhalf)]
  have hthird : (N : ℝ) ^ (1 / 3 : ℝ) ≤ b := by
    apply (le_div_iff₀ hepos).mpr
    calc
      _ ≤ (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
      _ = _ := by rw [← rpow_add hNpos]; norm_num
  have hlogb := log_le_log (rpow_pos_of_pos hNpos _) hthird
  rw [log_rpow hNpos] at hlogb
  have hloga := log_le_log (show 0 < b / 2 by dsimp [b]; positivity) hab
  rw [log_div (by dsimp [b]; positivity) (by norm_num)] at hloga
  have hsmall := (div_le_iff₀ hη).mp
    (show 3 * ((1 + η) * log 2) / η ≤ log (N : ℝ) from hlogN)
  refine ⟨hap, ?_⟩
  change log b ≤ (1 + η) * log a
  nlinarith only [hloga, hsmall, mul_le_mul_of_nonneg_left hloga hη.le,
    mul_le_mul_of_nonneg_left hlogb hη.le]

/-- LEAF. Cai page 604, display 4.13. Class MEDIUM.
The mixed sum at the lower endpoints has the upper bound supplied by
partial summation with the integral in display 4.13. -/
theorem leaf118TwoH_prime_sum816 (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∑ e ∈ caiE118Two N, (N : ℝ) ^ (0.95 : ℝ) /
          ((e : ℝ) * log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)) ≤
        ((∫ s in (2.29 : ℝ)..10, log (2.29 - 3.29 / (s + 1)) / s) + δ) *
          ((N : ℝ) ^ (0.95 : ℝ) / log N) := by
  classical
  let I : ℝ := ∫ s in (2.29 : ℝ)..10, log (2.29 - 3.29 / (s + 1)) / s
  let c : ℝ := 8 / (2 * (0.95 : ℝ) - 1)
  have hc : 0 < c := by norm_num [c]
  obtain ⟨η, hη, hreserve⟩ := exists_pos_mul_lt (half_pos hδ) (I + δ / 2)
  obtain ⟨n1, hpair⟩ := leaf337_two_pair_sum (c * (δ / 2)) (by positivity)
  apply eventually_atTop.mp
  filter_upwards [switched_lower_log816 η hη, eventually_ge_atTop n1,
    eventually_ge_atTop (2 : ℕ)] with N hlogs hn1 hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hL : 0 < log (N : ℝ) := log_pos hN1
  let f : ℕ → ℝ := fun e => 1 / ((e : ℝ) * log ((N : ℝ) / e))
  let Y : ℝ := (N : ℝ) ^ (0.95 : ℝ)
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  let P := switchedPairs118 N
  have hmem (b : ℕ × ℕ) (hb : b ∈ P) :=
    (mem_switchedPairs118_iff N b.1 b.2 hN).mp hb
  have hrange (p q : ℕ) (hb : (p, q) ∈ P) :
      0 < p * q ∧ ((p * q : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by
    obtain ⟨hp, hq, hp1, hp2, hq1, hq2, _⟩ := hmem (p, q) hb
    exact ⟨Nat.mul_pos hp.pos hq.pos, by
      exact_mod_cast (switched_product_range118 (N : ℝ) p q hN1 hp1 hp2 hq1 hq2).2.le⟩
  have hinj : Set.InjOn (fun b : ℕ × ℕ => b.1 * b.2) P := by
    intro b hb b' hb' he
    obtain ⟨hp, hq, _, hp2, hq1, _, _⟩ := hmem b hb
    obtain ⟨hp', hq', _, hp2', hq1', _, _⟩ := hmem b' hb'
    obtain ⟨hfirst, hsecond⟩ := separated_prime_product_unique118 (z2 N)
      b.1 b.2 b'.1 b'.2 hp hq hp' hq' hp2 hq1 hp2' hq1' he
    exact Prod.ext hfirst hsecond
  have hf : log N * (∑ b ∈ P, f (b.1 * b.2)) ≤ I + δ / 2 := by
    have h := hpair N hn1
    change c * log N * (∑ b ∈ P, f (b.1 * b.2)) ≤ c * I + c * (δ / 2) at h
    apply le_of_mul_le_mul_left ?_ hc
    linarith only [h]
  have ht (e : ℕ) (he : e ∈ switchedE118 N) :
      Y / ((e : ℝ) * log (((N : ℝ) - Y) / e)) ≤ (1 + η) * (Y * f e) := by
    obtain ⟨⟨p, q⟩, hb, rfl⟩ := mem_image.mp he
    obtain ⟨hpq, hupper⟩ := hrange p q hb
    have hepos : (0 : ℝ) < (p * q : ℕ) := by exact_mod_cast hpq
    obtain ⟨hlow, hcomp⟩ := hlogs (p * q) hpq hupper
    have hbase : 1 < (N : ℝ) / (p * q : ℕ) := by
      apply (lt_div_iff₀ hepos).mpr
      have hlt : (N : ℝ) ^ (2 / 3 : ℝ) < N := by
        simpa using rpow_lt_rpow_of_exponent_lt hN1 (by norm_num : (2 / 3 : ℝ) < 1)
      simpa using hupper.trans_lt hlt
    have hhigh := log_pos hbase
    dsimp [f, Y] at *
    rw [mul_one_div, ← mul_div_assoc, div_le_div_iff₀ (mul_pos hepos hlow) (mul_pos hepos hhigh)]
    calc
      _ = ((N : ℝ) ^ (0.95 : ℝ) * (p * q : ℕ)) * log ((N : ℝ) / (p * q : ℕ)) := by ring
      _ ≤ ((N : ℝ) ^ (0.95 : ℝ) * (p * q : ℕ)) *
          ((1 + η) * log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / (p * q : ℕ))) :=
        mul_le_mul_of_nonneg_left hcomp (by positivity)
      _ = _ := by ring
  rw [caiE118Two_eq_switchedE816 N hN]
  calc
    _ ≤ ∑ e ∈ switchedE118 N, (1 + η) * (Y * f e) := sum_le_sum ht
    _ = (1 + η) * (Y * ∑ b ∈ P, f (b.1 * b.2)) := by
      rw [mul_sum, mul_sum, switchedE118, sum_image hinj]
    _ = ((1 + η) * (log N * ∑ b ∈ P, f (b.1 * b.2))) * (Y / log N) := by
      field_simp
    _ ≤ ((1 + η) * (I + δ / 2)) * (Y / log N) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by positivity)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (show (1 + η) * (I + δ / 2) ≤ I + δ by nlinarith only [hreserve]) (by positivity)


/-- LEAF. Cai page 604, display 4.13. Class EASY.
The mixed Li mass has the stated upper coefficient with every positive reserve. -/
theorem leaf118Two_huxley816 (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      caiX118Two N 0.95 ≤
        ((∫ s in (2.29 : ℝ)..10, log (2.29 - 3.29 / (s + 1)) / s) + δ) *
          ((N : ℝ) ^ (0.95 : ℝ) / log N) := by
  obtain ⟨n1, hEnd⟩ := leaf118TwoH_endpoint
  obtain ⟨n2, hsum⟩ := leaf118TwoH_prime_sum816 δ hδ
  refine ⟨max n1 n2, fun N hN => le_trans ?_ (hsum N (le_of_max_le_right hN))⟩
  unfold caiX118Two
  apply sum_le_sum
  intro e he
  obtain ⟨hepos, hlower⟩ := hEnd N (le_of_max_le_left hN) e he
  have heR : (0 : ℝ) < e := by exact_mod_cast hepos
  have hle : ((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e ≤ (N : ℝ) / e :=
    div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) heR.le
  refine (li118_inc_le_H _ _ hlower hle).trans_eq ?_
  rw [← sub_div, sub_sub_cancel, div_div]

/-- LEAF. Cai page 603, display 4.10. Class MEDIUM.
At cut sqrt D, the finite upper sieve uses the exact Li mass and
adds the absolute remainders with coefficient one. -/
theorem switched_jr_sqrt816 :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (E : Finset ℕ) (B X : ℝ),
      Even N → 2 ≤ sw2Cut337 N B → 0 ≤ X →
      let z := sw2Cut337 N B
      let D := sw2Level337 N B
      let P := LeanLab.ChenExplicit.primesBelowIn {p : ℕ | p.Prime ∧ p.Coprime N} z
      let T := switchedIndex306 N E
      (((T.filter fun b => (N - b.1 * b.2).Coprime (∏ p ∈ P, p)).card : ℕ) : ℝ) ≤
        X * (sw2V337 N B * (exp eulerMascheroniConstant + K * log D ^ (-(1 / 3 : ℝ)))) +
          ∑ d ∈ (Icc 1 ⌊D⌋₊).filter (fun d => Squarefree d ∧ d.Coprime N),
            |((T.filter (fun b => d ∣ N - b.1 * b.2)).card : ℝ) - X / d.totient| := by
  classical
  obtain ⟨Kdim, hKdim, hdim⟩ := cai_reciprocal_totient_dimension781
  obtain ⟨K, hK, hsieve⟩ := LeanLab.AlmostPrimeSums.Decomp1527b.jr_upper Kdim hKdim
  refine ⟨K, hK, ?_⟩
  intro N E B X hEven hz hX
  dsimp only
  let z := sw2Cut337 N B
  let D := sw2Level337 N B
  let P := LeanLab.ChenExplicit.primesBelowIn {p : ℕ | p.Prime ∧ p.Coprime N} z
  let PP : ℕ := ∏ p ∈ P, p
  let T := switchedIndex306 N E
  have hpP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p.Coprime N := by
    simp only [P, LeanLab.ChenExplicit.primesBelowIn, mem_filter] at hp
    exact hp.2
  have hPP : PP.primeFactors = P := Nat.primeFactors_prod fun p hp => (hpP p hp).1
  have hsquare : Squarefree PP :=
    squarefree_primesBelowIn306 (fun _ hp => hp.1) z
  have hPN : PP.Coprime N := by
    rw [Nat.coprime_prod_left_iff]
    exact fun p hp => (hpP p hp).2
  let A : BoundingSieve :=
    { support := switchedSupport306 N E
      prodPrimes := PP
      prodPrimes_squarefree := hsquare
      weights := fun l => switchedWeight306 N E l
      weights_nonneg := by intro l; positivity
      totalMass := X
      nu := caiDensity118
      nu_mult := caiDensity118_multiplicative
      nu_pos_of_prime := by
        intro p hp _
        exact one_div_pos.mpr (Nat.cast_pos.mpr (Nat.totient_pos.mpr hp.pos))
      nu_lt_one_of_prime := by
        intro p hp hd
        have hm := Nat.mem_primeFactors.mpr ⟨hp, hd, hsquare.ne_zero⟩
        rw [hPP] at hm
        exact (caiDensity118_prime N p hEven hp (hpP p hm).2).2 }
  have hlinear : LeanLab.AlmostPrimeSums.Decomp1527b.LinearDensity A Kdim := by
    intro y x hy hyx
    change (∏ p ∈ PP.primeFactors.filter (fun p : ℕ => y ≤ (p : ℝ) ∧ (p : ℝ) < x),
      (1 - caiDensity118 p)⁻¹) ≤ _
    rw [hPP]
    refine le_trans (le_of_eq ?_)
      (hdim P (fun p hp => cai_primes_odd306 N p hEven (hpP p hp).1 (hpP p hp).2) y x hy hyx)
    apply prod_congr rfl
    intro p hp
    have hp' := (hpP p (mem_filter.mp hp).1).1
    change (1 - 1 / (Nat.totient p : ℝ))⁻¹ = _
    rw [Nat.totient_prime hp', Nat.cast_sub hp'.one_lt.le, Nat.cast_one]
  have hPz : ∀ p ∈ A.prodPrimes.primeFactors, (p : ℝ) < z := by
    change ∀ p ∈ PP.primeFactors, (p : ℝ) < z
    rw [hPP]
    exact fun p hp => (mem_primesBelowIn306 (fun _ h => h.1) hp).2
  have hD : z ^ 2 = D := Real.sq_sqrt (by unfold sw2Level337; positivity)
  have hzD : z ≤ D := by linarith [show z ≤ z ^ 2 by nlinarith [show 2 ≤ z from hz]]
  have hDz : D ≤ z ^ 5 := by
    rw [← hD, show z ^ 5 = z ^ 2 * z ^ 3 by ring]
    have hz3 : 1 ≤ z ^ 3 := one_le_pow₀ (by linarith [show 2 ≤ z from hz])
    exact le_mul_of_one_le_right (sq_nonneg _) hz3
  have hlog : log D / log z = 2 := by
    rw [← hD, log_pow, Nat.cast_ofNat]
    rw [mul_div_assoc, div_self (ne_of_gt (log_pos (by linarith [show 2 ≤ z from hz]))), mul_one]
  have hsift : A.siftedSum = ((T.filter fun b =>
      (N - b.1 * b.2).Coprime PP).card : ℝ) := by
    change (∑ l ∈ switchedSupport306 N E, if PP.Coprime l then
      (switchedWeight306 N E l : ℝ) else 0) = _
    rw [← sum_filter]
    simp only [Nat.coprime_comm (n := PP)]
    exact_mod_cast switchedWeight_selection306 N E (fun l => l.Coprime PP)
  have hrem (d : ℕ) : A.rem d =
      ((T.filter (fun b => d ∣ N - b.1 * b.2)).card : ℝ) - X / d.totient := by
    change (∑ l ∈ switchedSupport306 N E, if d ∣ l then
      (switchedWeight306 N E l : ℝ) else 0) - (1 / (d.totient : ℝ)) * X = _
    rw [← sum_filter, one_div, mul_comm ((d.totient : ℝ)⁻¹) X, ← div_eq_mul_inv]
    have hh := switchedWeight_selection306 N E (fun l => d ∣ l)
    rw [← Nat.cast_sum, hh]
  have hh := hsieve A z D hz hzD hDz hPz hlinear hX
  rw [hsift, hlog, LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve_two] at hh
  simp only [hrem] at hh
  change _ ≤ X * ((∏ p ∈ PP.primeFactors, (1 - caiDensity118 p)) *
    (exp eulerMascheroniConstant + K * log D ^ (-(1 / 3 : ℝ)))) + _ at hh
  rw [hPP] at hh
  apply hh.trans
  apply add_le_add (le_refl _)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => abs_nonneg _)
  intro d hd
  obtain ⟨hdvd, hlt⟩ := mem_filter.mp hd
  have hdvd' := Nat.dvd_of_mem_divisors hdvd
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdvd, Nat.le_floor hlt.le⟩,
    hsquare.squarefree_of_dvd hdvd', hPN.coprime_dvd_left hdvd'⟩

/-- LEAF. Cai page 603, display 4.10. Class MEDIUM.
At the growing sieve level the Jurkat Richert main term is bounded
by the leading coefficient with any positive reserve. -/
theorem switched_jr_main816 (K B δ : ℝ) (_hK : 0 < K) (hB : 0 < B) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Even N →
      sw2V337 N B * (exp eulerMascheroniConstant +
        K * log (sw2Level337 N B) ^ (-(1 / 3 : ℝ))) ≤
      (8 / (2 * 0.95 - 1) + δ) * (C N / log N) := by
  let c : ℝ := 8 / (2 * (0.95 : ℝ) - 1)
  have hc : 0 < c := by norm_num [c]
  let η := min 1 (δ / (3 * c))
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hbudget : 3 * c * η ≤ δ := by
    have h := (le_div_iff₀ (show 0 < 3 * c by positivity)).mp
      (show η ≤ δ / (3 * c) from min_le_right _ _)
    nlinarith only [h]
  have hD : Tendsto (fun N : ℕ => sw2Level337 N B) atTop atTop :=
    tendsto_atTop_mono' atTop ((sw2_level_bounds337 B hB).mono (fun _ h => h.1))
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.25)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have herr := (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
    (tendsto_log_atTop.comp hD)).const_mul K)
  rw [mul_zero] at herr
  filter_upwards [sw2V_upper337 B hB η hη hη1,
    herr.eventually_le_const (show 0 < η * exp eulerMascheroniConstant by positivity),
    eventually_ge_atTop (2 : ℕ)] with N hV herror hN
  intro hEven
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hC : 0 < C N := LeanLab.ChenExplicit.twinC_pos.trans_le (twinC_le_C118Two N)
  have hcoef : (1 + η) ^ 2 * c ≤ c + δ := by
    have hsq := mul_nonneg (mul_nonneg hc.le hη.le) (sub_nonneg.mpr hη1)
    nlinarith only [hsq, hbudget]
  change (K * log (sw2Level337 N B) ^ (-(1 / 3 : ℝ))) ≤
    η * exp eulerMascheroniConstant at herror
  have hsV := (sw2V_bounds337 N B hEven).1
  calc
    _ ≤ sw2V337 N B * ((1 + η) * exp eulerMascheroniConstant) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [herror]) hsV.le
    _ ≤ ((1 + η) * (2 * exp (-eulerMascheroniConstant) * C N / (0.225 * log N))) *
        ((1 + η) * exp eulerMascheroniConstant) :=
      mul_le_mul_of_nonneg_right (hV hEven) (by positivity)
    _ = ((1 + η) ^ 2 * c) * (C N / log N) := by
      rw [exp_neg]
      dsimp [c]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (by positivity)

/-- LEAF. Cai page 602, display 4.9. Class EASY.
The strict switched index and the finite enumeration of L have
the same pairs and preserve multiplicities. -/
theorem caiLIdx118Two_eq_switchedIndex816 (N : ℕ) (hN : 2 ≤ N) :
    caiLIdx118Two N 0.95 = switchedIndex306 N (switchedE118 N) := by
  classical
  ext b
  simp only [caiLIdx118Two, switchedIndex306, caiE118Two_eq_switchedE816 N hN,
    mem_filter, mem_product, mem_range]
  constructor
  · rintro ⟨⟨he, _⟩, hp, hc, hlow, hhigh⟩
    have hepos := (switchedE_rough337 N b.1 hN he).1
    exact ⟨⟨he, (Nat.le_mul_of_pos_left b.2 hepos).trans_lt hhigh⟩, hp, hc, hlow, hhigh⟩
  · rintro ⟨⟨he, hb⟩, hp, hc, hlow, hhigh⟩
    exact ⟨⟨he, by omega⟩, hp, hc, hlow, hhigh⟩

/-- LEAF. Cai page 603, display 4.10. Class MEDIUM.
This is the upper linear sieve for the mixed support at the exact
square root cutoff with the absolute remainder centered at X. -/
theorem leaf118Two_linear_sieve816 (B : ℝ) (hB : 0 < B) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (caiSiftL118Two N 0.95 (sqrt (caiD118Two N 0.95 B)) : ℝ) ≤
        (8 / (2 * 0.95 - 1) + δ) * (C N * caiX118Two N 0.95 / log N) +
          caiRem118Two N 0.95 (caiD118Two N 0.95 B) := by
  classical
  obtain ⟨K, hK, hfinite⟩ := switched_jr_sqrt816
  obtain ⟨nE, hE⟩ := switched_endpoint_large337
  have hpower := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.25)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  suffices h : ∀ᶠ N : ℕ in atTop, Even N →
      (caiSiftL118Two N 0.95 (sqrt (caiD118Two N 0.95 B)) : ℝ) ≤
        (8 / (2 * 0.95 - 1) + δ) * (C N * caiX118Two N 0.95 / log N) +
          caiRem118Two N 0.95 (caiD118Two N 0.95 B) by
    obtain ⟨N0, h0⟩ := eventually_atTop.mp h
    exact ⟨N0, fun N he hN => h0 N hN he⟩
  filter_upwards [switched_jr_main816 K B δ hK hB hδ, sw2_level_bounds337 B hB,
    hpower.eventually_ge_atTop 4, eventually_ge_atTop nE, eventually_ge_atTop (2 : ℕ)]
    with N hmain hlevel hlarge hnE hN
  intro hEven
  let D := sw2Level337 N B
  let z := sw2Cut337 N B
  let X := caiX118Two N 0.95
  let E := switchedE118 N
  let T := switchedIndex306 N E
  let P := LeanLab.ChenExplicit.primesBelowIn {p : ℕ | p.Prime ∧ p.Coprime N} z
  let PP : ℕ := ∏ p ∈ P, p
  have hD : caiD118Two N 0.95 B = D := by
    unfold caiD118Two D sw2Level337
    rw [show (0.95 : ℝ) - 1 / 2 = 0.45 by norm_num]
  have hD4 := (show (4 : ℝ) ≤ (N : ℝ) ^ (0.25 : ℝ) from hlarge).trans hlevel.1
  have hz : 2 ≤ z := by
    change (2 : ℝ) ≤ sqrt (sw2Level337 N B)
    exact (Real.le_sqrt (by norm_num) (by linarith)).2 (by norm_num; exact hD4)
  have hX : 0 ≤ X := by
    unfold X caiX118Two
    rw [caiE118Two_eq_switchedE816 N hN]
    apply sum_nonneg
    intro e he
    obtain ⟨hepos, _⟩ := switchedE_rough337 N e hN he
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.mp he
    obtain ⟨_, _, hp1, hp2, hq1, hq2, _⟩ := (mem_switchedPairs118_iff N p q hN).mp hpq
    have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hr := (switched_product_range118 (N : ℝ) p q hN1 hp1 hp2 hq1 hq2).2.le
    exact (switchedLiTerm_bounds337 N (p * q) hepos
      (hE N hnE _ hepos (by exact_mod_cast hr))).1
  have hPP : PP.primeFactors = P := by
    apply Nat.primeFactors_prod
    intro p hp
    exact (mem_primesBelowIn306 (fun _ h => h.1) hp).1
  have hsq : Squarefree PP := squarefree_primesBelowIn306 (fun _ hp => hp.1) z
  have hsift : caiSiftL118Two N 0.95 z =
      (T.filter fun b => (N - b.1 * b.2).Coprime PP).card := by
    unfold caiSiftL118Two
    rw [caiLIdx118Two_eq_switchedIndex816 N hN]
    congr 1
    ext b
    simp only [mem_filter]
    refine and_congr_right (fun hb => ?_)
    have hbN := (mem_filter.mp hb).2.2.2.2
    have hpos : N - b.1 * b.2 ≠ 0 := by omega
    have hmem (p : ℕ) : p ∈ P ↔ (p : ℝ) < z ∧ (p.Prime ∧ p.Coprime N) := by
      simp only [P, LeanLab.ChenExplicit.primesBelowIn, mem_filter, mem_range,
        Nat.lt_ceil, Set.mem_ofPred_eq]
    constructor
    · intro hs
      apply Nat.Coprime.symm
      apply (Nat.disjoint_primeFactors hsq.ne_zero hpos).mp
      rw [hPP, Finset.disjoint_left]
      intro p hp hp'
      obtain ⟨hlt, _, hc⟩ := (hmem p).mp hp
      exact (not_lt_of_ge (hs p hp' hc)) hlt
    · intro hs p hp hc
      have hd := hs.symm.disjoint_primeFactors
      rw [hPP, Finset.disjoint_left] at hd
      apply le_of_not_gt
      intro hlt
      exact hd ((hmem p).mpr ⟨hlt, (Nat.mem_primeFactors.mp hp).1, hc⟩) hp
  have h := hfinite N E B X hEven hz hX
  rw [hD]
  change (caiSiftL118Two N 0.95 z : ℝ) ≤ _
  rw [hsift]
  refine h.trans ?_
  rw [caiRem118Two, caiLIdx118Two_eq_switchedIndex816 N hN]
  refine add_le_add ?_ le_rfl
  calc
    _ ≤ X * ((8 / (2 * 0.95 - 1) + δ) * (C N / log N)) :=
      mul_le_mul_of_nonneg_left (hmain hEven) hX
    _ = _ := by change _ = _ * (C N * X / log N); ring

/-- LEAF. Cai page 603, displays 4.11 and 4.12. Class MEDIUM.
The full absolute remainder is bounded by the coprime discrepancy
and a negligible noncoprime mass. The hypothesis is the one required
instance of the cited Wu estimate. -/
theorem switched_remainder_of_r1816 (B K : ℝ) (hB : 0 < B) (E : ℕ → Finset ℕ)
    (hE : ∀ N : ℕ, 2 ≤ N → ∀ e ∈ E N,
      0 < e ∧ (e : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) ∧
        ∀ p ∈ e.primeFactors, z1 N ≤ (p : ℝ))
    (hWu : ∀ᶠ N : ℕ in atTop, Even N →
      ∑ d ∈ (Icc 1 ⌊sw2Level337 N B⌋₊).filter (fun d => N.Coprime d),
        swWu337 N d (E N) ≤ K * ((N : ℝ) ^ (0.95 : ℝ) / log N ^ 5)) :
    ∀ᶠ N : ℕ in atTop, Even N →
      ∑ d ∈ (Icc 1 ⌊sw2Level337 N B⌋₊).filter (fun d => Squarefree d ∧ d.Coprime N),
        |(((switchedIndex306 N (E N)).filter (fun b => d ∣ N - b.1 * b.2)).card : ℝ) -
          (∑ e ∈ E N, switchedLiTerm337 N e) / d.totient| ≤
        (K + 1) * ((N : ℝ) ^ (0.95 : ℝ) / log N ^ 5) := by
  classical
  obtain ⟨n0, h0⟩ := switched_non_coprime_log_saving777 5
  filter_upwards [hWu, sw2_level_bounds337 B hB, eventually_ge_atTop n0,
    eventually_ge_atTop (2 : ℕ)] with N hwu hL hn0 hN
  intro hEven
  let D := ⌊sw2Level337 N B⌋₊
  let W := (Icc 1 D).filter (fun d => N.Coprime d)
  let U := (Icc 1 D).filter (fun d => Squarefree d ∧ d.Coprime N)
  let F : ℕ → ℝ := fun d =>
    |∑ e ∈ (E N).filter (fun e => ¬ e.Coprime d), switchedLiTerm337 N e / d.totient|
  have hsub : U ⊆ W := by
    intro d hd
    obtain ⟨hdD, _, hdc⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hdD, hdc.symm⟩
  have hDN : D ≤ N := by
    have hNp : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hpow : (N : ℝ) ^ (0.45 : ℝ) ≤ N := by
      simpa using rpow_le_rpow_of_exponent_le hNp (by norm_num : (0.45 : ℝ) ≤ 1)
    have hf := Nat.floor_le (show 0 ≤ sw2Level337 N B by unfold sw2Level337; positivity)
    exact_mod_cast hf.trans (hL.2.trans hpow)
  have hnc := h0 N hn0 (E N) (fun e he =>
    ⟨(hE N hN e he).1, (hE N hN e he).2.1.le, (hE N hN e he).2.2⟩) D hDN
  calc
    _ ≤ ∑ d ∈ U, (swWu337 N d (E N) + F d) :=
      sum_le_sum fun d hd =>
        switched_remainder_split337 N d (mem_filter.mp (hsub hd)).2 (E N)
    _ ≤ (∑ d ∈ W, swWu337 N d (E N)) + ∑ d ∈ Icc 1 D, F d := by
      rw [sum_add_distrib]
      exact add_le_add (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _))
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _))
    _ ≤ K * ((N : ℝ) ^ (0.95 : ℝ) / log N ^ 5) + (N : ℝ) ^ (0.95 : ℝ) / log N ^ 5 := by
      have hlogPow : log (N : ℝ) ^ (5 : ℝ) = log (N : ℝ) ^ (5 : ℕ) := by
        simpa only [Nat.cast_ofNat] using Real.rpow_natCast (log (N : ℝ)) 5
      rw [hlogPow] at hnc
      exact add_le_add (hwu hEven) hnc
    _ = _ := by ring

/-- LEAF. Cai pages 602 to 604, displays 4.9 to 4.15. Class MEDIUM.
For one rough support, the upper sieve bounds the switched prime count.
The hypothesis is the cited Wu estimate at log exponent five on that support. -/
theorem switched_prime_count_of_r1816 (B K : ℝ) (hB : 0 < B) (hK : 0 < K)
    (E : ℕ → Finset ℕ)
    (hE : ∀ N : ℕ, 2 ≤ N → ∀ e ∈ E N,
      0 < e ∧ (e : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) ∧
        ∀ p ∈ e.primeFactors, z1 N ≤ (p : ℝ))
    (hWu : ∀ᶠ N : ℕ in atTop, Even N →
      ∑ d ∈ (Icc 1 ⌊sw2Level337 N B⌋₊).filter (fun d => N.Coprime d),
        swWu337 N d (E N) ≤ K * ((N : ℝ) ^ (0.95 : ℝ) / log N ^ 5))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (((switchedClosedIndex337 N (E N)).filter (fun b => (N - b.1 * b.2).Prime)).card : ℝ) ≤
        (8 / (2 * 0.95 - 1) + δ) * (C N * (∑ e ∈ E N, switchedLiTerm337 N e) / log N) +
          δ * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) := by
  classical
  obtain ⟨J, hJ, hfinite⟩ := switched_jr_sqrt816
  obtain ⟨nE, hEnd⟩ := switched_endpoint_large337
  obtain ⟨nR, hR⟩ := log_five_small118Two (δ / (2 * (K + 1))) (by positivity)
  obtain ⟨nS, hS⟩ := switched_small_value_loss337 (δ / 2) (by positivity)
  have hpower := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.25)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [switched_jr_main816 J B δ hJ hB hδ, sw2_level_bounds337 B hB,
    hpower.eventually_ge_atTop 4, switched_remainder_of_r1816 B K hB E hE hWu,
    eventually_ge_atTop nE, eventually_ge_atTop nR,
    eventually_ge_atTop nS, eventually_ge_atTop (2 : ℕ)]
    with N hmain hlevel hlarge hrem hnE hnR hnS hN
  intro hEven
  let z := sw2Cut337 N B
  let X := ∑ e ∈ E N, switchedLiTerm337 N e
  let S := C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2
  have hD4 := (show (4 : ℝ) ≤ (N : ℝ) ^ (0.25 : ℝ) from hlarge).trans hlevel.1
  have hz : 2 ≤ z := by
    change (2 : ℝ) ≤ sqrt (sw2Level337 N B)
    exact (Real.le_sqrt (by norm_num) (by linarith)).2 (by norm_num; exact hD4)
  have hX : 0 ≤ X := sum_nonneg fun e he =>
    (switchedLiTerm_bounds337 N e (hE N hN e he).1
      (hEnd N hnE e (hE N hN e he).1 (hE N hN e he).2.1.le)).1
  have hzmax : z ≤ (N : ℝ) ^ (0.225 : ℝ) := by
    have hNpos : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    calc
      _ ≤ sqrt ((N : ℝ) ^ (0.45 : ℝ)) := sqrt_le_sqrt hlevel.2
      _ = _ := by rw [sqrt_eq_rpow, ← rpow_mul hNpos]; norm_num
  have hcard : (E N).card ≤ ⌈(N : ℝ) ^ (2 / 3 : ℝ)⌉₊ := by
    rw [← card_range ⌈(N : ℝ) ^ (2 / 3 : ℝ)⌉₊]
    exact card_le_card fun e he => mem_range.mpr (Nat.lt_ceil.mpr (hE N hN e he).2.1)
  have h0 := switched_closed_selection337 N hN (E N) Nat.Prime
  have h1 := switched_prime_sift337 N hN (E N) {p : ℕ | p.Prime ∧ p.Coprime N}
    (fun p hp => hp.1) z
  have hcomb := h0.trans (Nat.add_le_add_right h1 _)
  rw [Nat.add_assoc, ← Nat.mul_add_one] at hcomb
  let PP : ℕ := ∏ p ∈ LeanLab.ChenExplicit.primesBelowIn
    {p : ℕ | p.Prime ∧ p.Coprime N} z, p
  have hcombR :
      (((switchedClosedIndex337 N (E N)).filter (fun b => (N - b.1 * b.2).Prime)).card : ℝ) ≤
        (((switchedIndex306 N (E N)).filter (fun b => (N - b.1 * b.2).Coprime PP)).card : ℝ) +
          ((E N).card * (⌈z⌉₊ + 1) : ℝ) := by
    exact_mod_cast hcomb
  have hF := hfinite N (E N) B X hEven hz hX
  have hmain' := mul_le_mul_of_nonneg_left (hmain hEven) hX
  have hmain_eq : X * ((8 / (2 * 0.95 - 1) + δ) * (C N / log N)) =
      (8 / (2 * 0.95 - 1) + δ) * (C N * X / log N) := by ring
  rw [hmain_eq] at hmain'
  have hR' := mul_le_mul_of_nonneg_left (hR N hnR) (show 0 ≤ K + 1 by positivity)
  have hrw : (K + 1) * (δ / (2 * (K + 1)) * S) = δ / 2 * S := by
    field_simp [show K + 1 ≠ 0 by positivity]
  change _ ≤ (K + 1) * (δ / (2 * (K + 1)) * S) at hR'
  rw [hrw] at hR'
  have hSmall : ((E N).card * (⌈z⌉₊ + 1) : ℝ) ≤ δ / 2 * S := hS N hnS (E N) hcard z hzmax
  have hf := hrem hEven
  have hfinite' := hF.trans (add_le_add hmain' (hf.trans hR'))
  calc
    _ ≤ _ := hcombR
    _ ≤ _ := add_le_add hfinite' hSmall
    _ = _ := by ring

/-- LEAF. Cai page 604, displays 4.14 and 4.15. Class EASY.
The upper sieve coefficient, the Li bound, and the pair bound combine
with one reserve. -/
theorem switched_round_coefficient816 (N : ℕ) (hN : 2 ≤ N)
    (X P M T δ : ℝ) (hδ : 0 < δ)
    (hX : X ≤ (1 + δ) * ((N : ℝ) ^ (0.95 : ℝ) * P))
    (hPair : 8 / (2 * 0.95 - 1) * log N * P ≤ M + δ)
    (hround : (1 + δ) * (1 + δ / (8 / (2 * 0.95 - 1))) * (M + δ) + δ ≤ T) :
    (8 / (2 * 0.95 - 1) + δ) * (C N * X / log N) +
        δ * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) ≤
      T * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) := by
  let c : ℝ := 8 / (2 * (0.95 : ℝ) - 1)
  have hc : 0 < c := by norm_num [c]
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hC : 0 < C N := LeanLab.ChenExplicit.twinC_pos.trans_le (twinC_le_C118Two N)
  let Y : ℝ := (N : ℝ) ^ (0.95 : ℝ)
  let S : ℝ := C N * Y / log N ^ 2
  have hS : 0 ≤ S := (leaf118_scale_pos N hN).le
  have hmain : (c + δ) * (C N * X / log N) ≤
      (c + δ) * (C N * ((1 + δ) * (Y * P)) / log N) := by
    gcongr
  change _ ≤ T * S
  calc
    _ ≤ (c + δ) * (C N * ((1 + δ) * (Y * P)) / log N) + δ * S :=
      add_le_add hmain le_rfl
    _ = ((1 + δ) * (1 + δ / c) * (c * log N * P) + δ) * S := by
      dsimp [S]
      field_simp
    _ ≤ ((1 + δ) * (1 + δ / c) * (M + δ) + δ) * S := by
      gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right hround hS

/-- LEAF. Cai page 604, display 4.14. Class MEDIUM. The exact mixed upper bound is
CONDITIONAL ON the cited Wu estimate at log exponent five for the mixed support. -/
theorem leaf118_sieve_two_of_r1816
    (hWu : ∃ B K : ℝ, 0 < B ∧ 0 < K ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∑ d ∈ (Icc 1 ⌊sw2Level337 N B⌋₊).filter (fun d => N.Coprime d),
        swWu337 N d (switchedE118 N) ≤ K * ((N : ℝ) ^ (0.95 : ℝ) / log N ^ 5)) :
    ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (S2 N 0.95 : ℝ) ≤
        6.8086 * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) := by
  obtain ⟨B, K, hB, hK, hW⟩ := hWu
  have hE (N : ℕ) (hN : 2 ≤ N) (e : ℕ) (he : e ∈ switchedE118 N) :
      0 < e ∧ (e : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) ∧
        ∀ p ∈ e.primeFactors, z1 N ≤ (p : ℝ) := by
    obtain ⟨hepos, hrough⟩ := switchedE_rough337 N e hN he
    obtain ⟨b, hb, rfl⟩ := mem_image.mp he
    obtain ⟨_, _, hp1, hp2, hq1, hq2, _⟩ :=
      (mem_switchedPairs118_iff N b.1 b.2 hN).mp hb
    have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hb' := (switched_product_range118 (N : ℝ) b.1 b.2 hN1 hp1 hp2 hq1 hq2).2
    exact ⟨hepos, by exact_mod_cast hb', hrough⟩
  let δ : ℝ := 0.000001
  have hδ : 0 < δ := by norm_num [δ]
  have hcount := switched_prime_count_of_r1816 B K hB hK switchedE118 hE hW δ hδ
  obtain ⟨nP, hP⟩ := leaf337_two_pair_sum δ hδ
  have h : ∀ᶠ N : ℕ in atTop, Even N →
      (S2 N 0.95 : ℝ) ≤ 6.8086 * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) := by
    filter_upwards [hcount, sw2X_upper337 δ hδ, eventually_ge_atTop nP,
      eventually_ge_atTop (2 : ℕ)] with N hcountN hXN hnP hN
    intro hEven
    refine (Nat.cast_le.mpr (sieve_two_closed337 N hN)).trans
      ((hcountN hEven).trans ?_)
    apply switched_round_coefficient816 N hN _ _ 6.8085 _ δ hδ hXN
    · exact (hP N hnP).trans (add_le_add eq414_margin118 le_rfl)
    · norm_num [δ]
  obtain ⟨N0, h0⟩ := eventually_atTop.mp h
  exact ⟨N0, fun N he hN => h0 N hN he⟩

/-- LEAF. Cai page 604, display 4.15. Class MEDIUM. The exact all large upper bound is
CONDITIONAL ON the cited Wu estimate at log exponent five for the all large support. -/
theorem leaf118_sieve_three_of_r1816
    (hWu : ∃ B K : ℝ, 0 < B ∧ 0 < K ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∑ d ∈ (Icc 1 ⌊sw2Level337 N B⌋₊).filter (fun d => N.Coprime d),
        swWu337 N d (switchedThreeE306 N) ≤ K * ((N : ℝ) ^ (0.95 : ℝ) / log N ^ 5)) :
    ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (S3 N 0.95 : ℝ) ≤
        0.1564 * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) := by
  obtain ⟨B, K, hB, hK, hW⟩ := hWu
  have hE (N : ℕ) (hN : 2 ≤ N) (e : ℕ) (he : e ∈ switchedThreeE306 N) :
      0 < e ∧ (e : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) ∧
        ∀ p ∈ e.primeFactors, z1 N ≤ (p : ℝ) := by
    obtain ⟨hepos, hrange⟩ := switchedThreeE_range337 N e hN he
    exact ⟨hepos, hrange, switchedThreeE_rough337 N e hN he⟩
  let δ : ℝ := 0.000001
  have hδ : 0 < δ := by norm_num [δ]
  have hcount := switched_prime_count_of_r1816 B K hB hK switchedThreeE306 hE hW δ hδ
  obtain ⟨nP, hP⟩ := leaf337_three_pair_sum δ hδ
  have h : ∀ᶠ N : ℕ in atTop, Even N →
      (S3 N 0.95 : ℝ) ≤ 0.1564 * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) := by
    filter_upwards [hcount, sw3X_upper337 δ hδ, eventually_ge_atTop nP,
      eventually_ge_atTop (2 : ℕ)] with N hcountN hXN hnP hN
    intro hEven
    refine (Nat.cast_le.mpr (sieve_three_closed337 N hN)).trans
      ((hcountN hEven).trans ?_)
    apply switched_round_coefficient816 N hN _ _ 0.15635 _ δ hδ hXN
    · exact (hP N hnP).trans (add_le_add eq415_margin118 le_rfl)
    · norm_num [δ]
  obtain ⟨N0, h0⟩ := eventually_atTop.mp h
  exact ⟨N0, fun N he hN => h0 N hN he⟩

/-- LEAF. Cai page 603, display 4.12. Class EASY.
For any fixed logarithmic saving, the global endpoint error bound
at N / e eventually exceeds every fixed multiple of the local length. -/
theorem switched_global_error_exceeds_length816 (A K : ℝ) (hA : 0 ≤ A) (hK : 0 ≤ K) :
    ∀ᶠ N : ℝ in atTop, ∀ e : ℝ, 1 ≤ e → e ≤ N ^ (2 / 3 : ℝ) →
      K * (N ^ (0.95 : ℝ) / e) < (N / e) / log (N / e) ^ A := by
  have hratio := (isLittleO_log_rpow_rpow_atTop A
    (by norm_num : (0 : ℝ) < 0.05)).tendsto_div_nhds_zero
  have hK1 : 0 < K + 1 := by linarith
  filter_upwards [hratio.eventually_lt_const (one_div_pos.mpr hK1),
    eventually_gt_atTop (1 : ℝ)] with N hsmall hN e he hE
  have hNp : 0 < N := zero_lt_one.trans hN
  have hep : 0 < e := zero_lt_one.trans_le he
  have hpow : 0 < N ^ (0.05 : ℝ) := rpow_pos_of_pos hNp _
  have hL : 0 < log N := log_pos hN
  have hLA : 0 < log N ^ A := rpow_pos_of_pos hL _
  have hsmall' : (K + 1) * log N ^ A < N ^ (0.05 : ℝ) := by
    have h := (div_lt_iff₀ hpow).mp hsmall
    have h' := (lt_div_iff₀ hK1).mp (by rwa [one_div_mul_eq_div] at h)
    simpa only [mul_comm (K + 1)] using h'
  have hthird : N ^ (1 / 3 : ℝ) ≤ N / e := by
    apply (le_div_iff₀ hep).mpr
    calc
      _ ≤ N ^ (1 / 3 : ℝ) * N ^ (2 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
      _ = _ := by rw [← rpow_add hNp]; norm_num
  have hX : 1 < N / e := (one_lt_rpow hN (by norm_num)).trans_le hthird
  have hLX : 0 < log (N / e) := log_pos hX
  have hlog := log_le_log (zero_lt_one.trans hX) (div_le_self hNp.le he)
  have hKA := mul_le_mul_of_nonneg_left (rpow_le_rpow hLX.le hlog hA) hK
  have hKsmall : K * log (N / e) ^ A < N ^ (0.05 : ℝ) := hKA.trans_lt
    ((mul_le_mul_of_nonneg_right (by linarith : K ≤ K + 1) hLA.le).trans_lt hsmall')
  apply (lt_div_iff₀ (rpow_pos_of_pos hLX _)).mpr
  calc
    _ = (K * log (N / e) ^ A) * (N ^ (0.95 : ℝ) / e) := by ring
    _ < N ^ (0.05 : ℝ) * (N ^ (0.95 : ℝ) / e) :=
      mul_lt_mul_of_pos_right hKsmall (by positivity)
    _ = _ := by
      rw [← mul_div_assoc, ← rpow_add hNp]
      norm_num

/-- LEAF. Cai page 603, display 4.12, and Wu page 116, display 3.1. Class EASY.
For a fixed prime factor the number of possible products in the short
interval is bounded by the rescaled interval length plus one. -/
theorem switched_window_card816 (E : Finset ℕ) (p : ℕ) (hp : 0 < p)
    (x y : ℝ) (hy : 0 ≤ y) (hyx : y ≤ x) :
    (((E.filter (fun e => x - y < ((e * p : ℕ) : ℝ) ∧
      ((e * p : ℕ) : ℝ) ≤ x)).card : ℕ) : ℝ) ≤ y / p + 1 := by
  let a := (x - y) / (p : ℝ)
  let b := x / (p : ℝ)
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hyx) hpR.le
  have hab : a ≤ b := div_le_div_of_nonneg_right (sub_le_self _ hy) hpR.le
  have hsub : E.filter (fun e => x - y < ((e * p : ℕ) : ℝ) ∧
      ((e * p : ℕ) : ℝ) ≤ x) ⊆ Ioc ⌊a⌋₊ ⌊b⌋₊ := by
    intro e he
    obtain ⟨_, h1, h2⟩ := mem_filter.mp he
    push_cast at h1 h2
    exact mem_Ioc.mpr ⟨(Nat.floor_lt ha).mpr ((div_lt_iff₀ hpR).mpr h1),
      Nat.le_floor ((le_div_iff₀ hpR).mpr h2)⟩
  have hb := Nat.floor_le (ha.trans hab)
  have ha' := Nat.lt_floor_add_one a
  calc
    _ ≤ ((Ioc ⌊a⌋₊ ⌊b⌋₊).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ = (⌊b⌋₊ : ℝ) - ⌊a⌋₊ := by rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_le_floor hab)]
    _ ≤ b - a + 1 := by linarith
    _ = _ := by dsimp [a, b]; rw [← sub_div, sub_sub_cancel]



/-- LEAF. Cai page 603, display 4.12, and Wu pages 116 to 117, displays 3.1 to 3.3.
Class MEDIUM. The primes removed from the principal character count contribute
at most three times the rescaled window length plus three at one modulus. -/
theorem switched_principal_bad_prime_count816 (E : Finset ℕ) (d : ℕ) (hd : 0 < d)
    (x y T : ℝ) (hy : 0 ≤ y) (hyx : y ≤ x) (hT : 1 ≤ T) (hdT : (d : ℝ) < T ^ 4)
    (hlarge : ∀ e ∈ E, ∀ p : ℕ,
      x - y < ((e * p : ℕ) : ℝ) → T ≤ (p : ℝ)) :
    ∑ e ∈ E, ((d.primeFactors.filter (fun p =>
      x - y < ((e * p : ℕ) : ℝ) ∧ ((e * p : ℕ) : ℝ) ≤ x)).card : ℝ) ≤
      3 * (y / T + 1) := by
  let P := d.primeFactors.filter (fun p : ℕ => T ≤ (p : ℝ))
  let f : ℕ → ℕ → ℝ := fun e p =>
    if x - y < ((e * p : ℕ) : ℝ) ∧ ((e * p : ℕ) : ℝ) ≤ x then 1 else 0
  have hcard (e : ℕ) (he : e ∈ E) : ((d.primeFactors.filter (fun p =>
      x - y < ((e * p : ℕ) : ℝ) ∧ ((e * p : ℕ) : ℝ) ≤ x)).card : ℝ) =
      ∑ p ∈ P, f e p := by
    rw [show f e = (fun p => if x - y < ((e * p : ℕ) : ℝ) ∧
      ((e * p : ℕ) : ℝ) ≤ x then 1 else 0) by rfl, ← sum_filter]
    have heq : P.filter (fun p => x - y < ((e * p : ℕ) : ℝ) ∧ ((e * p : ℕ) : ℝ) ≤ x) =
        d.primeFactors.filter (fun p => x - y < ((e * p : ℕ) : ℝ) ∧
          ((e * p : ℕ) : ℝ) ≤ x) := by
      ext p
      simp only [P, mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hlarge e he p h.2.1⟩, h.2⟩⟩
    rw [heq, sum_const, nsmul_eq_mul, mul_one]
  have hp (p : ℕ) (hp : p ∈ P) : ∑ e ∈ E, f e p ≤ y / T + 1 := by
    have hp0 := (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1.pos
    have hbound := switched_window_card816 E p hp0 x y hy hyx
    simp only [f, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact hbound.trans (add_le_add (div_le_div_of_nonneg_left hy (by linarith)
      (mem_filter.mp hp).2) le_rfl)
  calc
    _ = ∑ e ∈ E, ∑ p ∈ P, f e p := sum_congr rfl hcard
    _ = ∑ p ∈ P, ∑ e ∈ E, f e p := sum_comm
    _ ≤ ∑ _p ∈ P, (y / T + 1) := sum_le_sum hp
    _ = (P.card : ℝ) * (y / T + 1) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast card_large_primeFactors_le d hd.ne' T hT hdT

/-- LEAF. Cai page 603, display 4.12, and Wu pages 116 to 117, displays 3.1 to 3.3.
Class MEDIUM. Removing the primes dividing the modulus from the principal
term costs a power saving, uniformly over the two switched supports. -/
theorem switched_principal_bad_primes816 :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ E : Finset ℕ,
      (∀ e ∈ E, (e : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ)) →
      ∀ Q : ℕ, (Q : ℝ) ≤ (N : ℝ) ^ (0.45 : ℝ) →
        ∑ d ∈ Icc 1 Q, (∑ e ∈ E, ((d.primeFactors.filter (fun p =>
          (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < ((e * p : ℕ) : ℝ) ∧ e * p ≤ N)).card : ℝ)) /
          d.totient ≤ K * (N : ℝ) ^ (0.65 : ℝ) * (1 + log N) := by
  obtain ⟨C0, hC0, htot⟩ := LeanLab.PNTPort.BV.sum_inv_totient_le
  refine ⟨6 * C0, by positivity, ?_⟩
  have h05 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.05)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  have h30 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 30)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  filter_upwards [h05, h30, eventually_ge_atTop (2 : ℕ)] with N h05N h30N hN
  intro E hE Q hQ
  let Y : ℝ := (N : ℝ) ^ (0.95 : ℝ)
  let T : ℝ := (N : ℝ) ^ (0.3 : ℝ)
  let W : ℝ := (N : ℝ) ^ (0.65 : ℝ)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hNpos : (0 : ℝ) < N := by linarith
  have hY0 : 0 ≤ Y := rpow_nonneg hNpos.le _
  have hT1 : 1 ≤ T := one_le_rpow hN1.le (by norm_num)
  have hW1 : 1 ≤ W := one_le_rpow hN1.le (by norm_num)
  have hY : 2 * Y ≤ N := by
    calc
      _ ≤ (N : ℝ) ^ (0.05 : ℝ) * Y := mul_le_mul_of_nonneg_right h05N hY0
      _ = _ := by dsimp [Y]; rw [← rpow_add hNpos]; norm_num
  have hN30 : 2 * (N : ℝ) ^ (29 / 30 : ℝ) ≤ N := by
    calc
      _ ≤ (N : ℝ) ^ (1 / 30 : ℝ) * (N : ℝ) ^ (29 / 30 : ℝ) :=
        mul_le_mul_of_nonneg_right h30N (by positivity)
      _ = _ := by rw [← rpow_add hNpos]; norm_num
  have hlarge (e : ℕ) (he : e ∈ E) (p : ℕ) (hp : (N : ℝ) - Y < ((e * p : ℕ) : ℝ)) :
      T ≤ (p : ℝ) := by
    by_contra! h
    have ha := mul_le_mul (hE e he) h.le (Nat.cast_nonneg _) (by positivity :
      0 ≤ (N : ℝ) ^ (2 / 3 : ℝ))
    have hb : (N : ℝ) ^ (2 / 3 : ℝ) * T = (N : ℝ) ^ (29 / 30 : ℝ) := by
      dsimp [T]; rw [← rpow_add hNpos]; norm_num
    push_cast at hp
    linarith only [ha, hb, hp, hY, hN30]
  have hfactor : Y / T = W := by
    dsimp [Y, T, W]
    rw [← rpow_sub hNpos]
    norm_num
  have hQt : log (Q : ℝ) ≤ log N := by
    have hQN : (Q : ℝ) ≤ N := hQ.trans (by
      simpa using rpow_le_rpow_of_exponent_le hN1.le (by norm_num : (0.45 : ℝ) ≤ 1))
    by_cases hQ0 : Q = 0
    · simpa [hQ0] using (log_pos hN1).le
    · exact log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hQ0)) hQN
  have hk (d : ℕ) (hd : d ∈ Icc 1 Q) : (d : ℝ) < T ^ 4 := by
    have hdQ : (d : ℝ) ≤ Q := by exact_mod_cast (mem_Icc.mp hd).2
    apply (hdQ.trans hQ).trans_lt
    dsimp [T]
    rw [← rpow_natCast, ← rpow_mul hNpos.le]
    apply rpow_lt_rpow_of_exponent_lt hN1
    norm_num
  have hf (d : ℕ) (hd : d ∈ Icc 1 Q) :
      (∑ e ∈ E, ((d.primeFactors.filter (fun p =>
        (N : ℝ) - Y < ((e * p : ℕ) : ℝ) ∧ e * p ≤ N)).card : ℝ)) ≤ 6 * W := by
    have h := switched_principal_bad_prime_count816 E d (mem_Icc.mp hd).1
      N Y T hY0 (by linarith) hT1 (hk d hd) hlarge
    have hh : 3 * (Y / T + 1) ≤ 6 * W := by rw [hfactor]; linarith
    refine le_trans (le_of_eq ?_) (h.trans hh)
    apply sum_congr rfl
    intro e he
    congr 2
    apply filter_congr
    intro p hp
    exact and_congr_right (fun _ => by exact_mod_cast
      (Iff.rfl : (e * p ≤ N) ↔ (e * p ≤ N)))
  calc
    _ ≤ ∑ d ∈ Icc 1 Q, 6 * W / (d.totient : ℝ) :=
      sum_le_sum fun d hd => div_le_div_of_nonneg_right (hf d hd) (Nat.cast_nonneg _)
    _ = 6 * W * ∑ d ∈ Icc 1 Q, (1 : ℝ) / d.totient := by simp [mul_sum, div_eq_mul_inv]
    _ ≤ 6 * W * (C0 * (1 + log Q)) := mul_le_mul_of_nonneg_left (htot Q) (by positivity)
    _ ≤ 6 * W * (C0 * (1 + log N)) := by gcongr
    _ = _ := by ring


/-- LEAF. Cai pages 602 to 604, displays 4.12 and 4.15, and Wu pages 119 and 125.
Class EASY. For epsilon one over twenty five, both supports omit the small
coefficient block in the split of Wu's estimate. -/
theorem switched_wu_small_block_empty816 (N : ℕ) (hN : 2 ≤ N) :
    (switchedE118 N).filter (fun e : ℕ => (e : ℝ) ≤ (N : ℝ) ^ (2 / 7 + 1 / 25 : ℝ)) = ∅ ∧
    (switchedThreeE306 N).filter (fun e : ℕ => (e : ℝ) ≤ (N : ℝ) ^ (2 / 7 + 1 / 25 : ℝ)) = ∅ := by
  classical
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0 : ℝ) < N := zero_lt_one.trans hN1
  have hsmall : (N : ℝ) ^ (2 / 7 + 1 / 25 : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) :=
    rpow_lt_rpow_of_exponent_lt hN1 (by norm_num)
  constructor
  · apply filter_eq_empty_iff.mpr
    intro e he h
    obtain ⟨b, hb, rfl⟩ := mem_image.mp he
    obtain ⟨_, _, hp1, hp2, hq1, hq2, _⟩ :=
      (mem_switchedPairs118_iff N b.1 b.2 hN).mp hb
    have he' : (N : ℝ) ^ (1 / 3 : ℝ) < (b.1 * b.2 : ℕ) := by
      exact_mod_cast (switched_product_range118 (N : ℝ) b.1 b.2 hN1 hp1 hp2 hq1 hq2).1
    exact (not_le.mpr (hsmall.trans he')) h
  · apply filter_eq_empty_iff.mpr
    intro e he h
    obtain ⟨b, hb, rfl⟩ := mem_image.mp he
    obtain ⟨_, _, hp, hpq, _, _⟩ :=
      (mem_switchedThreePairs306 N b.1 b.2 hN).mp hb
    have hq : z2 N ≤ (b.2 : ℝ) := hp.trans (by exact_mod_cast hpq.le)
    have hpow : (N : ℝ) ^ (1 / 3 : ℝ) ≤ z2 N * z2 N := by
      unfold z2
      rw [← rpow_add hN0]
      exact rpow_le_rpow_of_exponent_le hN1.le (by norm_num)
    have he' : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (b.1 * b.2 : ℕ) := by
      push_cast
      exact hpow.trans (mul_le_mul hp hq (by unfold z2; positivity) (Nat.cast_nonneg _))
    exact (not_le.mpr (hsmall.trans_le he')) h

/-- LEAF. Cai page 604, display 4.13. Class EASY.
At each rescaled endpoint the interval has length at least the
upper endpoint to the power 0.85. -/
theorem switched_rescaled_interval_exponent816 (N e : ℝ) (hN : 1 ≤ N)
    (he : 1 ≤ e) (hE : e ≤ N ^ (2 / 3 : ℝ)) :
    (N / e) ^ (0.85 : ℝ) ≤ N ^ (0.95 : ℝ) / e := by
  have hNp : 0 < N := zero_lt_one.trans_le hN
  have hep : 0 < e := zero_lt_one.trans_le he
  have h := rpow_le_rpow hep.le hE (by norm_num : (0 : ℝ) ≤ 0.15)
  rw [← rpow_mul hNp.le, show (2 / 3 : ℝ) * 0.15 = 0.1 by norm_num] at h
  have hepow : e ^ (0.15 : ℝ) * e ^ (0.85 : ℝ) = e := by
    rw [← rpow_add hep]
    norm_num
  apply (le_div_iff₀ hep).mpr
  rw [div_rpow hNp.le hep.le]
  have hep85 := (rpow_pos_of_pos hep (0.85 : ℝ)).ne'
  calc
    _ = N ^ (0.85 : ℝ) * e ^ (0.15 : ℝ) := by
      conv_lhs => rhs; rw [← hepow]
      field_simp [hep85]
    _ ≤ N ^ (0.85 : ℝ) * N ^ (0.1 : ℝ) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [← rpow_add hNp]; norm_num

/-- LEAF. Cai page 603, display 4.12, and Wu pages 116 and 117. Class MEDIUM.
A pointwise short interval principal error at log exponent A plus two
gives the totient weighted principal error at exponent A. -/
theorem switched_short_error_sum816 (A K : ℝ) (hK : 0 ≤ K)
    (E : ℕ → Finset ℕ) (f : ℕ → ℕ → ℝ)
    (hE : ∀ N : ℕ, E N ⊆ Icc 1 N)
    (hf : ∀ᶠ N : ℕ in atTop, ∀ e ∈ E N,
      |f N e| ≤ K * ((N : ℝ) ^ (0.95 : ℝ) / e / log N ^ (A + 2))) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ N : ℕ in atTop, ∀ Q : ℕ, Q ≤ N →
      ∑ d ∈ Icc 1 Q, |∑ e ∈ (E N).filter (fun e => e.Coprime d), f N e| / d.totient ≤
        C' * ((N : ℝ) ^ (0.95 : ℝ) / log N ^ A) := by
  obtain ⟨C0, hC0, htot⟩ := LeanLab.PNTPort.BV.sum_inv_totient_le
  refine ⟨4 * C0 * K, by positivity, ?_⟩
  have hlog := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  filter_upwards [hlog, hf] with N hL hfN
  intro Q hQ
  let L := log (N : ℝ)
  let M := K * ((N : ℝ) ^ (0.95 : ℝ) / L ^ (A + 2))
  have hL1 : 1 ≤ L := hL
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hlogQ : log (Q : ℝ) ≤ L := by
    by_cases hQ0 : Q = 0
    · simp [hQ0, hL0.le]
    · exact log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hQ0)) (Nat.cast_le.mpr hQ)
  have hH : ∑ e ∈ Icc 1 N, (1 : ℝ) / e ≤ 1 + L := by
    have h := harmonic_le_one_add_log N
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    simpa only [one_div] using h
  have hsingle (d : ℕ) :
      |∑ e ∈ (E N).filter (fun e => e.Coprime d), f N e| ≤ M * (2 * L) := by
    let G := (E N).filter (fun e => e.Coprime d)
    have hsub : G ⊆ Icc 1 N := (filter_subset _ _).trans (hE N)
    have ht (e : ℕ) (he : e ∈ G) : |f N e| ≤ M * (1 / (e : ℝ)) := by
      refine (hfN e (mem_filter.mp he).1).trans_eq ?_
      dsimp [M, L]
      ring
    calc
      _ ≤ ∑ e ∈ G, |f N e| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ e ∈ G, M * (1 / (e : ℝ)) := sum_le_sum ht
      _ = M * ∑ e ∈ G, (1 : ℝ) / e := (mul_sum ..).symm
      _ ≤ M * ∑ e ∈ Icc 1 N, (1 : ℝ) / e :=
        mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) hM
      _ ≤ _ := mul_le_mul_of_nonneg_left (hH.trans (by linarith)) hM
  calc
    _ ≤ ∑ d ∈ Icc 1 Q, M * (2 * L) / (d.totient : ℝ) :=
      sum_le_sum fun d _ => div_le_div_of_nonneg_right (hsingle d) (Nat.cast_nonneg _)
    _ = (M * (2 * L)) * ∑ d ∈ Icc 1 Q, (1 : ℝ) / d.totient := by
      simp [mul_sum, div_eq_mul_inv]
    _ ≤ (M * (2 * L)) * (C0 * (1 + log Q)) :=
      mul_le_mul_of_nonneg_left (htot Q) (by positivity)
    _ ≤ (M * (2 * L)) * (C0 * (2 * L)) := by
      have ht : 1 + log Q ≤ 2 * L := by linarith
      gcongr
    _ = _ := by
      change _ = (4 * C0 * K) * ((N : ℝ) ^ (0.95 : ℝ) / L ^ A)
      dsimp only [M]
      rw [rpow_add hL0, rpow_two]
      field_simp
      ring

/-- LEAF. Cai page 603, display 4.12, and Wu pages 116 and 117. Class MEDIUM.
The principal character contribution obeys the desired log saving
if the unfiltered prime counts have the local short interval error. -/
theorem switched_principal_of_short_pnt816 (A K : ℝ) (hK : 0 ≤ K)
    (E : ℕ → Finset ℕ) (P : ℕ → ℕ → Finset ℕ)
    (hE : ∀ N : ℕ, E N ⊆ Icc 1 N)
    (hupper : ∀ N : ℕ, ∀ e ∈ E N, (e : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ))
    (hP : ∀ N : ℕ, ∀ e ∈ E N, ∀ p ∈ P N e, p.Prime ∧
      (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < ((e * p : ℕ) : ℝ) ∧ e * p ≤ N)
    (hπ : ∀ᶠ N : ℕ in atTop, ∀ e ∈ E N,
      |((P N e).card : ℝ) - switchedLiTerm337 N e| ≤
        K * ((N : ℝ) ^ (0.95 : ℝ) / e / log N ^ (A + 2))) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ N : ℕ in atTop, ∀ Q : ℕ, (Q : ℝ) ≤ (N : ℝ) ^ (0.45 : ℝ) →
      ∑ d ∈ Icc 1 Q, |∑ e ∈ (E N).filter (fun e => e.Coprime d),
        ((((P N e).filter (fun p => p.Coprime d)).card : ℝ) - switchedLiTerm337 N e)| / d.totient ≤
        C' * ((N : ℝ) ^ (0.95 : ℝ) / log N ^ A) := by
  let f (N e : ℕ) := ((P N e).card : ℝ) - switchedLiTerm337 N e
  obtain ⟨C0, hC0, htotal⟩ := switched_short_error_sum816 A K hK E f hE hπ
  obtain ⟨C1, hC1, hbad⟩ := switched_principal_bad_primes816
  refine ⟨C0 + 2 * C1, by positivity, ?_⟩
  have hl := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  have hsmall := ((isLittleO_log_rpow_rpow_atTop (A + 1) (by norm_num : (0 : ℝ) < 0.3)).bound
    (by norm_num : (0 : ℝ) < 1))
  filter_upwards [htotal, hbad, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hsmall,
    hl, eventually_ge_atTop (2 : ℕ)] with N htotalN hbadN hsmallN hL hN
  intro Q hQ
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0 : ℝ) < N := zero_lt_one.trans hN1
  have hNQ : Q ≤ N := by
    have hQr : (Q : ℝ) ≤ (N : ℝ) := hQ.trans
      (by simpa using rpow_le_rpow_of_exponent_le hN1.le (by norm_num : (0.45 : ℝ) ≤ 1))
    exact_mod_cast hQr
  let L := log (N : ℝ)
  let Y := (N : ℝ) ^ (0.95 : ℝ)
  let W := (N : ℝ) ^ (0.65 : ℝ)
  have hL1 : 1 ≤ L := hL
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hscale : W * (1 + L) ≤ 2 * (Y / L ^ A) := by
    have h := hsmallN
    change ‖L ^ (A + 1)‖ ≤ 1 * ‖(N : ℝ) ^ (0.3 : ℝ)‖ at h
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hL0 _),
      abs_of_pos (rpow_pos_of_pos hN0 _), one_mul, rpow_add hL0, rpow_one] at h
    have hi : W * (N : ℝ) ^ (0.3 : ℝ) = Y := by
      dsimp [W, Y]
      rw [← rpow_add hN0]
      norm_num
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (rpow_pos_of_pos hL0 A)).mpr
    calc
      _ ≤ W * (2 * L) * L ^ A := by gcongr; linarith
      _ = 2 * (W * (L ^ A * L)) := by ring
      _ ≤ 2 * (W * (N : ℝ) ^ (0.3 : ℝ)) := by gcongr
      _ = _ := by rw [hi]
  let J (d e : ℕ) :=
    (d.primeFactors.filter (fun p =>
      (N : ℝ) - Y < ((e * p : ℕ) : ℝ) ∧ e * p ≤ N)).card
  let G (d : ℕ) := (E N).filter (fun e => e.Coprime d)
  let F (d e : ℕ) :=
    (((P N e).filter (fun p => p.Coprime d)).card : ℝ) - switchedLiTerm337 N e
  have hcount (d : ℕ) (hd : d ∈ Icc 1 Q) (e : ℕ) (he : e ∈ E N) :
      |F d e - f N e| ≤ (J d e : ℝ) := by
    let S := P N e
    let S₁ := S.filter (fun p => p.Coprime d)
    let S₂ := S.filter (fun p => ¬ p.Coprime d)
    have hpartition : S₁.card + S₂.card = S.card := card_filter_add_card_filter_not (s := S) (fun p => p.Coprime d)
    have hsub : S₂ ⊆ d.primeFactors.filter (fun p =>
        (N : ℝ) - Y < ((e * p : ℕ) : ℝ) ∧ e * p ≤ N) := by
      intro p hp
      obtain ⟨hpS, hnc⟩ := mem_filter.mp hp
      obtain ⟨hpP, hp1, hp2⟩ := hP N e he p hpS
      have hpd : p ∣ d := by
        by_contra h; exact hnc (hpP.coprime_iff_not_dvd.mpr h)
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpP, hpd,
        Nat.ne_of_gt (mem_Icc.mp hd).1⟩, hp1, hp2⟩
    have hr : (S₁.card : ℝ) + (S₂.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hpartition
    have hdiff : F d e - f N e = - (S₂.card : ℝ) := by
      change ((S₁.card : ℝ) - switchedLiTerm337 N e) -
        ((S.card : ℝ) - switchedLiTerm337 N e) = _
      linarith only [hr]
    rw [hdiff, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast card_le_card hsub
  have hterm (d : ℕ) (hd : d ∈ Icc 1 Q) :
      |∑ e ∈ G d, F d e| ≤ |∑ e ∈ G d, f N e| + ∑ e ∈ E N, (J d e : ℝ) := by
    calc
      _ = |(∑ e ∈ G d, f N e) + ∑ e ∈ G d, (F d e - f N e)| := by
        congr 1
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro e he
        ring
      _ ≤ |∑ e ∈ G d, f N e| + |∑ e ∈ G d, (F d e - f N e)| := abs_add_le ..
      _ ≤ |∑ e ∈ G d, f N e| + ∑ e ∈ G d, |F d e - f N e| :=
        add_le_add le_rfl (abs_sum_le_sum_abs _ _)
      _ ≤ |∑ e ∈ G d, f N e| + ∑ e ∈ G d, (J d e : ℝ) :=
        add_le_add le_rfl (sum_le_sum fun e he => hcount d hd e (mem_filter.mp he).1)
      _ ≤ _ := add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => Nat.cast_nonneg _))
  calc
    _ ≤ ∑ d ∈ Icc 1 Q, (|∑ e ∈ G d, f N e| + ∑ e ∈ E N, (J d e : ℝ)) / d.totient :=
      sum_le_sum fun d hd => div_le_div_of_nonneg_right (hterm d hd) (Nat.cast_nonneg _)
    _ = (∑ d ∈ Icc 1 Q, |∑ e ∈ G d, f N e| / d.totient) +
        ∑ d ∈ Icc 1 Q, (∑ e ∈ E N, (J d e : ℝ)) / d.totient := by
      simp only [add_div, sum_add_distrib]
    _ ≤ C0 * (Y / L ^ A) + C1 * W * (1 + L) :=
      add_le_add (htotalN Q hNQ) (hbadN (E N) (hupper N) Q hQ)
    _ ≤ C0 * (Y / L ^ A) + C1 * (2 * (Y / L ^ A)) := by
      rw [mul_assoc C1]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hscale hC1.le)
    _ = _ := by ring


example : (type_of% @leaf118Two_linear_sieve) = (type_of% @leaf118Two_linear_sieve816) := rfl
example : (type_of% @leaf118TwoH_prime_sum) = (type_of% @leaf118TwoH_prime_sum816) := rfl
example : (type_of% @leaf118Two_huxley) = (type_of% @leaf118Two_huxley816) := rfl

/-- LEAF. Cai pages 603 and 604, display 4.13. Class EASY.
The log at the right endpoint gives a lower bound for the Li increment. -/
theorem li118_inc_ge_right816 (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) :
    (b - a) / log b ≤ li118 b - li118 a := by
  let f : ℝ → ℝ := fun t => 1 / log t
  have hint (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v) :
      IntervalIntegrable f MeasureTheory.volume u v := by
    apply ContinuousOn.intervalIntegrable_of_Icc huv
    exact continuousOn_const.div
      (continuousOn_id.log (fun t ht => by change t ≠ 0; linarith [ht.1]))
      (fun t ht => ne_of_gt (log_pos (by linarith [ht.1])))
  have hI : li118 b - li118 a = ∫ t in a..b, f t := by
    change (∫ t in (2 : ℝ)..b, f t) - (∫ t in (2 : ℝ)..a, f t) = _
    have h := intervalIntegral.integral_add_adjacent_intervals (hint 2 a le_rfl ha) (hint a b ha hab)
    linarith only [h]
  rw [hI]
  have h := intervalIntegral.integral_mono_on hab
    (continuous_const.intervalIntegrable _ _ : IntervalIntegrable (fun _ : ℝ => 1 / log b)
      MeasureTheory.volume a b) (hint a b ha hab) (fun t ht =>
        one_div_le_one_div_of_le (log_pos (by linarith [ht.1]))
          (log_le_log (by linarith [ht.1]) ht.2))
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one_div] using h

/-- LEAF. Cai pages 603 and 604, displays 4.13 and 4.15. Class MEDIUM.
The Li mass of any admissible product support is between the right
endpoint mass and one plus any positive reserve times that mass. -/
theorem switched_li_compare816 (η : ℝ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ E : Finset ℕ,
      (∀ e ∈ E, 0 < e ∧ (e : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ)) →
      let Y := (N : ℝ) ^ (0.95 : ℝ)
      let M := ∑ e ∈ E, Y / ((e : ℝ) * log ((N : ℝ) / e))
      M ≤ (∑ e ∈ E, switchedLiTerm337 N e) ∧
        (∑ e ∈ E, switchedLiTerm337 N e) ≤ (1 + η) * M := by
  obtain ⟨N0, hN0⟩ := switched_endpoint_large337
  filter_upwards [eventually_ge_atTop N0, switched_lower_log816 η hη] with N hN hlogs
  intro E hE
  dsimp only
  let Y := (N : ℝ) ^ (0.95 : ℝ)
  let a (e : ℕ) := ((N : ℝ) - Y) / e
  let b (e : ℕ) := (N : ℝ) / e
  let M (e : ℕ) := Y / ((e : ℝ) * log (b e))
  have hpoint (e : ℕ) (he : e ∈ E) : M e ≤ switchedLiTerm337 N e ∧
      switchedLiTerm337 N e ≤ (1 + η) * M e := by
    obtain ⟨he0, heN⟩ := hE e he
    obtain ⟨hla, hlogs'⟩ := hlogs e he0 heN
    have heR : (0 : ℝ) < e := Nat.cast_pos.mpr he0
    have haa : 2 ≤ a e := (by linarith [add_one_le_exp (1 : ℝ)] : 2 ≤ exp 1).trans
      (hN0 N hN e he0 heN)
    have hab : a e ≤ b e := by
      dsimp [a, b]
      exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) heR.le
    have hlb : 0 < log (b e) := log_pos (by linarith)
    have hY : 0 ≤ Y := by dsimp [Y]; positivity
    have hlen : b e - a e = Y / e := by dsimp [a, b]; rw [← sub_div, sub_sub_cancel]
    have hi := li118_inc_ge_right816 _ _ haa hab
    rw [hlen, div_div] at hi
    refine ⟨hi, (li_diff_le337 _ _ haa hab).trans ?_⟩
    change (b e - a e) / log (a e) ≤ (1 + η) * (Y / ((e : ℝ) * log (b e)))
    rw [hlen, div_div, ← mul_div_assoc]
    apply (div_le_div_iff₀ (mul_pos heR hla) (mul_pos heR hlb)).mpr
    change log (b e) ≤ (1 + η) * log (a e) at hlogs'
    calc
      _ = (Y * (e : ℝ)) * log (b e) := by ring
      _ ≤ (Y * (e : ℝ)) * ((1 + η) * log (a e)) :=
        mul_le_mul_of_nonneg_left hlogs' (mul_nonneg hY heR.le)
      _ = _ := by ring
  constructor
  · exact sum_le_sum fun e he => (hpoint e he).1
  · rw [mul_sum]
    exact sum_le_sum fun e he => (hpoint e he).2

end LeanLab.Cai2002

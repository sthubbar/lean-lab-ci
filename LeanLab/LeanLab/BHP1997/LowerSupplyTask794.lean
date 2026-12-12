/-
P0069 pages 26 and 32 to 33. Elementary proof twins for the lower supply.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp312aCut1210
import LeanLab.BHP1997.Decomp528f
import LeanLab.BHP1997.Route512Moment

namespace LeanLab.BHP1997.Decomp312aCut1210
open Classical Filter DecompC165b Decomp312c Decomp312a
open LeanLab.BHP1997.MinorantDefs1208 LeanLab.BHP1997.Regions1209

/-- P0069 pages 32 and 33. The sifted minorant is below the prime indicator
on I for all sufficiently large x. -/
theorem minorant_le_prime_on_I_task794 : type_of% @leaf_minorant_le_prime_on_I := by
  intro d ε _ hε10
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (Decomp528a.short_width_eventually (show ε < 9 / 20 by linarith))
  refine ⟨max X 4, fun x hx k hk => ?_⟩
  have hx4 : 4 ≤ x := (le_max_right _ _).trans hx
  have hw := hX x ((le_max_left _ _).trans hx)
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hk
  have hk0 : k ≠ 0 := by omega
  have hklo : x - 2 * x ^ (11 / 20 + ε) < (k : ℝ) := (Nat.floor_lt' hk0).mp hlo
  have hkhi : (k : ℝ) ≤ x := (Nat.cast_le.mpr hhi).trans (Nat.floor_le (by linarith))
  have hk2 : 2 ≤ k := by
    have h : (2 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast h
  unfold section4SiftedFamily siftedWeight
  split_ifs
  · rw [mul_one, lowerC0, ite_eq_right hk0]
    exact lowerMinorant_le_primeWeight d.D4 lowerCut4 d.D6 d.z6 hk2 hkhi
  · rw [mul_zero]
    unfold Decomp132.primeWeight
    split_ifs <;> norm_num

/-- P0069 page 26. At positive indices the two finite divisor
enumerations of the same truncated Möbius coefficient agree. -/
private theorem truncatedMobiusWeight_eq_truncatedRough_task794 {n : ℕ} (hn : n ≠ 0) (z γ : ℝ) :
    truncatedMobiusWeight n z γ = Decomp528a.truncatedRough n z γ := by
  unfold truncatedMobiusWeight Decomp528a.truncatedRough
  apply Finset.sum_congr ?_ (by intros; rfl)
  ext a
  have hP : Thm2.primorialBelow z ≠ 0 := (primorial_squarefree z).ne_zero
  simp only [Finset.mem_filter, Nat.mem_divisors]
  tauto

/-- P0069 pages 26 and 32, display 4.25. The divisor envelope
holds with constant three and exponent eight for both coefficients. -/
theorem lower_divisor_bounds_task794 : type_of% @leaf_lower_divisor_bounds := by
  intro d
  have hpoint (x : ℝ) {k : ℕ} (hk : k ≠ 0) :
      |lowerC0 d x k| ≤ 3 * (k.divisors.card : ℝ) ^ (7 : ℕ) := by
    have hpos : (1 : ℝ) ≤ k.divisors.card := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd k, hk⟩⟩
    have hmono : Monotone (fun n : ℕ => (k.divisors.card : ℝ) ^ n) := pow_right_mono₀ hpos
    rw [lowerC0, ite_eq_right hk]
    have h := lowerMinorant_abs_le d.D4 lowerCut4 d.D6 d.z6 x k
    have h1 := hmono (show (0 : ℕ) ≤ 7 by decide)
    have h5 := hmono (show (5 : ℕ) ≤ 7 by decide)
    simp only [pow_zero] at h1
    exact h.trans (by norm_num at h ⊢; linarith)
  refine ⟨⟨3, fun x k => ?_⟩, ⟨3, fun x k => ?_⟩⟩
  · by_cases hk : k = 0
    · subst k
      simp [section4SiftedFamily, lowerC0]
    · have hpos : (1 : ℝ) ≤ k.divisors.card := by
        exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd k, hk⟩⟩
      rw [show (k.divisors.card : ℝ) ^ (8 : ℝ) = (k.divisors.card : ℝ) ^ (8 : ℕ)
        from Real.rpow_natCast _ 8]
      unfold section4SiftedFamily siftedWeight
      split_ifs
      · rw [mul_one]
        exact (hpoint x hk).trans (mul_le_mul_of_nonneg_left (pow_right_mono₀ hpos (by decide)) (by norm_num))
      · rw [mul_zero, abs_zero]
        positivity
  · by_cases hk : k = 0
    · subst k
      simp [lowerAux, lowerC0]
    · have ht := Decomp528a.taper_bounds x (k : ℝ)
      rw [lowerAux, show (k.divisors.card : ℝ) ^ (8 : ℝ) = (k.divisors.card : ℝ) ^ (8 : ℕ)
        from Real.rpow_natCast _ 8, abs_mul, abs_mul, abs_of_nonneg ht.1,
        truncatedMobiusWeight_eq_truncatedRough_task794 hk]
      calc _ ≤ 1 * ((3 * (k.divisors.card : ℝ) ^ (7 : ℕ)) * k.divisors.card) :=
        mul_le_mul ht.2 (mul_le_mul (hpoint x hk) (Decomp528a.truncatedRough_bound _ _ _)
          (abs_nonneg _) (by positivity)) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
      _ = _ := by ring


/-- P0069 page 26, intermediate band. A positive integer above the
truncation level with all prime factors below z has a divisor in the band. -/
private theorem exists_divisor_in_band_task794 (N : ℕ) {γ z : ℝ}
    (hγ : 1 ≤ γ) (hN : N ≠ 0) (hlarge : γ < (N : ℝ))
    (hprime : ∀ p : ℕ, p.Prime → p ∣ N → (p : ℝ) < z) :
    ∃ d : ℕ, d ∣ N ∧ γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * z := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    have hN1 : N ≠ 1 := by intro e; subst N; norm_num at hlarge; linarith
    let p := N.minFac
    have hp : p.Prime := Nat.minFac_prime hN1
    obtain ⟨a, ha⟩ := Nat.minFac_dvd N
    change N = p * a at ha
    have ha0 : a ≠ 0 := by intro e; subst a; exact hN (by simpa using ha)
    have haN : a < N := by
      rw [ha]
      exact (Nat.lt_mul_iff_one_lt_left (Nat.pos_of_ne_zero ha0)).mpr hp.one_lt
    by_cases hcut : γ < (a : ℝ)
    · have haD : a ∣ N := ⟨p, by rw [ha, mul_comm]⟩
      obtain ⟨d, hd, hlo, hhi⟩ := ih a haN ha0 hcut (fun q hq hqa => hprime q hq (hqa.trans haD))
      exact ⟨d, hd.trans haD, hlo, hhi⟩
    · refine ⟨N, dvd_rfl, hlarge.le, ?_⟩
      have hpz := hprime p hp (Nat.minFac_dvd N)
      rw [ha, Nat.cast_mul, mul_comm]
      exact (mul_le_mul_of_nonneg_right (le_of_not_gt hcut) (Nat.cast_nonneg p)).trans_lt
        (mul_lt_mul_of_pos_left hpz (by linarith))


/-- P0069 page 27, displays 4.12 and 4.13. The unweighted band on I
saves every log power for any fixed positive exponent at most one eighth. -/
private theorem lower_band_sum_task794 {ε g A : ℝ} (hε : 0 < ε) (hε10 : ε < 1 / 10)
    (hg : 0 < g) (hg8 : g ≤ 1 / 8) (hA : 0 < A) :
    ∀ᶠ x : ℝ in Filter.atTop,
      (∑ n ∈ leftInterval ε x, Decomp528a.roughBand n
        (Real.exp (Real.log x ^ (9 / 10 : ℝ))) (x ^ g)) ≤
        3 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  have htail := Real.tendsto_log_atTop.eventually
    (Decomp528e.primorial_reciprocal_tail_log_saving g A hg hA)
  have hz := Decomp528f.roughness_eventually_le_power (by norm_num : (0 : ℝ) < 1 / 4)
  have hw := Decomp528a.short_width_eventually (show ε < 9 / 20 by linarith)
  have hlogpow := (isLittleO_log_rpow_rpow_atTop A (by norm_num : (0 : ℝ) < 1 / 20)).bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [htail, hz, hw, hlogpow, Filter.eventually_ge_atTop (3 : ℝ)]
    with x htail hz hw hlogpow hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  let Y := x ^ (11 / 20 + ε)
  let w := Real.exp (Real.log x ^ (9 / 10 : ℝ))
  have hY : 0 < Y := Real.rpow_pos_of_pos hx0 _
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hrew : Real.exp (g * Real.log x) = x ^ g := by
    rw [Real.rpow_def_of_pos hx0, mul_comm]
  rw [hrew] at htail
  have hce : (⌈x ^ g * w⌉₊ : ℝ) ≤ 2 * x ^ (1 / 2 : ℝ) := by
    have hprod : x ^ g * w ≤ x ^ (1 / 2 : ℝ) := calc
      _ ≤ x ^ g * x ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hz (by positivity)
      _ = x ^ (g + 1 / 4) := (Real.rpow_add hx0 _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hs := Nat.ceil_lt_add_one (show 0 ≤ x ^ g * w by dsimp [w]; positivity)
    linarith [Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hsmall : 2 * x ^ (1 / 2 : ℝ) ≤ Y * Real.log x ^ (-A) := by
    have hp : Real.log x ^ A ≤ (1 / 2 : ℝ) * x ^ (1 / 20 : ℝ) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL.le _),
        abs_of_nonneg (Real.rpow_nonneg hx0.le _)] using hlogpow
    rw [Real.rpow_neg hL.le, ← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hL _)).mpr
    calc
      _ ≤ (2 * x ^ (1 / 2 : ℝ)) * ((1 / 2 : ℝ) * x ^ (1 / 20 : ℝ)) := by gcongr
      _ = x ^ (11 / 20 : ℝ) := by
        rw [show (2 * x ^ (1 / 2 : ℝ)) * ((1 / 2 : ℝ) * x ^ (1 / 20 : ℝ)) =
          x ^ (1 / 2 : ℝ) * x ^ (1 / 20 : ℝ) by ring, ← Real.rpow_add hx0]
        norm_num
      _ ≤ Y := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hcount := Decomp528f.roughBand_interval_le
    (show 0 ≤ x - 2 * Y by linarith) (show x - 2 * Y ≤ x by linarith) w (x ^ g)
  change (∑ n ∈ Finset.Ioc ⌊x - 2 * Y⌋₊ ⌊x⌋₊, _) ≤ _
  rw [sub_sub_cancel] at hcount
  have hm := mul_le_mul_of_nonneg_left htail (show 0 ≤ 2 * Y by positivity)
  unfold w at hce hcount
  linarith [hce.trans hsmall]

/-- P0069 pages 26 and 27. For the outer sift fixed by the lab cut, the
divisor count of the intermediate band bounds the size of the support
of the truncation error on the short interval. -/
private theorem lower_error_support_task794 {k : ℕ} (hk : k ≠ 0)
    {z γ Γ : ℝ} (hγ : 1 ≤ γ) (hγΓ : γ ≤ Γ) :
    |siftedWeight k ⌈z⌉₊ - truncatedMobiusWeight k z Γ| ≠ 0 →
      (1 : ℝ) ≤ Decomp528a.roughBand k z γ := by
  intro hne
  let N := Nat.gcd k (Thm2.primorialBelow z)
  have hN : N ≠ 0 := fun h => hk (Nat.gcd_eq_zero_iff.mp h).1
  have hlarge : Γ < (N : ℝ) := by
    by_contra! hle
    have he : (Thm2.primorialBelow z).divisors.filter
        (fun a : ℕ => a ∣ k ∧ (a : ℝ) ≤ Γ) =
        (Thm2.primorialBelow z).divisors.filter (fun a : ℕ => a ∣ k) := by
      ext a
      simp only [Finset.mem_filter]
      constructor
      · exact fun h => ⟨h.1, h.2.1⟩
      · intro h
        have hd : a ∣ N := Nat.dvd_gcd h.2 (Nat.mem_divisors.mp h.1).1
        exact ⟨h.1, h.2, (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hd)).trans hle⟩
    rw [sifted_mobius_expansion, truncatedMobiusWeight, he, sub_self, abs_zero] at hne
    exact hne rfl
  obtain ⟨a, ha, hlo, hhi⟩ := exists_divisor_in_band_task794 N hγ hN
    (hγΓ.trans_lt hlarge) (fun p hp hpd => prime_lt_of_dvd_primorial hp
      (hpd.trans (Nat.gcd_dvd_right _ _)))
  have hcard : 0 < (N.divisors.filter (fun b : ℕ => γ ≤ (b : ℝ) ∧ (b : ℝ) < γ * z)).card :=
    Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨ha, hN⟩, hlo, hhi⟩⟩
  change (1 : ℝ) ≤ ((N.divisors.filter (fun b : ℕ => γ ≤ (b : ℝ) ∧ (b : ℝ) < γ * z)).card : ℝ)
  exact_mod_cast hcard

/-- P0069 pages 26 and 27, displays 4.11 to 4.13. The precise outer sift
used by the lab cut has the required weighted truncation estimate on I. -/
theorem lower_truncation_411_412_task794 : type_of% @leaf_truncation_411_412 := by
  intro d hd ε hε hε10 A hA
  obtain ⟨C₀, hC₀⟩ := (lower_divisor_bounds_task794 d).1
  obtain ⟨C₁, hC₁⟩ := (lower_divisor_bounds_task794 d).2
  obtain ⟨c, M, hM⟩ := Route512.short_divisor_moment512 8 ε hε
  let g := min d.g (1 / 8)
  have hg : 0 < g := lt_min hd (by norm_num)
  let r := 2 * A + max c 0 + 1
  have hr : 0 < r := by dsimp [r]; linarith [le_max_right c 0]
  have hwindow := Decomp528a.taper_one_left (show ε < 9 / 20 by linarith)
  obtain ⟨X, hX⟩ := eventually_atTop.mp (lower_band_sum_task794 hε hε10 hg (min_le_right _ _) hr)
  obtain ⟨W, hW⟩ := eventually_atTop.mp hwindow
  let B := |C₀| + |C₁|
  let C := max 1 (3 * B ^ 2 * |M|)
  refine ⟨C, max (max X W) (max M (Real.exp 1)), ?_⟩
  intro x hx
  have hxX := ((le_max_left X W).trans (le_max_left _ _)).trans hx
  have hxW := ((le_max_right X W).trans (le_max_left _ _)).trans hx
  have hxM := ((le_max_left M (Real.exp 1)).trans (le_max_right _ _)).trans hx
  have hxe := ((le_max_right M (Real.exp 1)).trans (le_max_right _ _)).trans hx
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hxe
  have hx1 : 1 ≤ x := (Real.one_le_exp_iff.mpr (by norm_num)).trans hxe
  let Y := x ^ (11 / 20 + ε)
  let L := Real.log x
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le hx0).mpr hxe
  have hL0 : 0 < L := by linarith
  have hY : 0 < Y := Real.rpow_pos_of_pos hx0 _
  let S := leftInterval ε x
  let z := Real.exp (L ^ (9 / 10 : ℝ))
  let γ := x ^ g
  let Γ := x ^ d.g
  let e := fun n => |section4SiftedFamily (lowerC0 d) x n - lowerAux d x n|
  let w := fun n => if e n = 0 then (0 : ℝ) else 1
  have hw (n : ℕ) : w n * e n = e n := by
    by_cases h : e n = 0 <;> simp [w, h]
  have hw2 (n : ℕ) (hn : n ∈ S) : w n ^ 2 ≤ Decomp528a.roughBand n z γ := by
    have hn0 : n ≠ 0 := by have := (Finset.mem_Ioc.mp hn).1; omega
    by_cases he : e n = 0
    · simp only [w, he, ↓reduceIte, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact Nat.cast_nonneg _
    · simp only [w, he, ↓reduceIte, one_pow]
      apply lower_error_support_task794 hn0 (Real.one_le_rpow hx1 hg.le)
        (Real.rpow_le_rpow_of_exponent_le hx1 (min_le_left _ _))
      intro h
      apply he
      have h' := sub_eq_zero.mp (abs_eq_zero.mp h)
      change |lowerC0 d x n * siftedWeight n ⌈z⌉₊ -
        Decomp528a.taper x n * (lowerC0 d x n * truncatedMobiusWeight n z Γ)| = 0
      rw [hW x hxW n hn, one_mul, h', sub_self, abs_zero]
  have he2 (n : ℕ) : e n ^ 2 ≤ B ^ 2 * (n.divisors.card : ℝ) ^ (2 * (8 : ℝ)) := by
    let p := (n.divisors.card : ℝ) ^ (8 : ℝ)
    have hp : 0 ≤ p := by dsimp [p]; positivity
    have h0 := hC₀ x n
    have h1 := hC₁ x n
    have hterm : e n ≤ B * p := calc
      _ ≤ |section4SiftedFamily (lowerC0 d) x n| + |lowerAux d x n| := by simpa using abs_sub_le _ (0 : ℝ) _
      _ ≤ C₀ * p + C₁ * p := add_le_add h0 h1
      _ ≤ B * p := by dsimp [B]; rw [← add_mul]; gcongr <;> exact le_abs_self _
    calc
      _ ≤ (B * p) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hterm 2
      _ = _ := by
        rw [mul_pow]
        congr 1
        dsimp [p]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        norm_num
  have hsumw : (∑ n ∈ S, w n ^ 2) ≤ 3 * Y * L ^ (-r) :=
    (Finset.sum_le_sum hw2).trans (hX x hxX)
  have hsume : (∑ n ∈ S, e n ^ 2) ≤ B ^ 2 * (|M| * Y * L ^ c) := by
    calc
      _ ≤ ∑ n ∈ S, B ^ 2 * (n.divisors.card : ℝ) ^ (2 * (8 : ℝ)) :=
        Finset.sum_le_sum (fun n _ => he2 n)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact (hM x hxM).trans (by gcongr; exact le_abs_self _)
  have hs := Finset.sum_mul_sq_le_sq_mul_sq S w e
  simp only [hw] at hs
  have hb : (∑ n ∈ S, e n) ^ 2 ≤ (C * Y * L ^ (-A)) ^ 2 := calc
    _ ≤ (3 * Y * L ^ (-r)) * (B ^ 2 * (|M| * Y * L ^ c)) :=
      hs.trans (mul_le_mul hsumw hsume (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity))
    _ = (3 * B ^ 2 * |M|) * Y ^ 2 * L ^ (c - r) := by
      rw [Real.rpow_sub hL0, div_eq_mul_inv, ← Real.rpow_neg hL0.le]
      ring
    _ ≤ C * Y ^ 2 * L ^ ((-A) + (-A)) := by
      gcongr
      · exact le_max_right _ _
      · dsimp [r]
        linarith [le_max_left c 0]
    _ ≤ (C * Y * L ^ (-A)) ^ 2 := by
      rw [Real.rpow_add hL0]
      have hC1 : 1 ≤ C := by dsimp [C]; exact le_max_left _ _
      have hfac : C ≤ C * C := by nlinarith
      calc
        _ = C * (Y ^ 2 * (L ^ (-A) * L ^ (-A))) := by ring
        _ ≤ (C * C) * (Y ^ 2 * (L ^ (-A) * L ^ (-A))) :=
          mul_le_mul_of_nonneg_right hfac (by positivity)
        _ = _ := by ring
  exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by
    have : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
    positivity) hb

end LeanLab.BHP1997.Decomp312aCut1210

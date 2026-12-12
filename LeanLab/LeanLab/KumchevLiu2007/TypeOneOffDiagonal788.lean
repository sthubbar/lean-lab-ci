/-
Liu and Zhan 1997 pages 384 and 385 displays 17 through 20.
The finite argument follows CofactorTypeIFiniteBound628. The absolute
value is retained when passing from the oriented sum to its real part.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.CofactorTypeIGap628
import LeanLab.KumchevLiu2007.CofactorTypeIMultiplicity628

import LeanLab.KumchevLiu2007.CofactorWeightedResidues628
import LeanLab.KumchevLiu2007.SPLIT_type_one_offdiagonal

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Finset LeanLab.PNTPort.LargeSieve LeanLab.PNTPort.Vinogradov
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Liu and Zhan 1997 page 385 before display 20. Group by the positive
gap times the least common multiple. A frequency n has at most tau n cubed
representations from the two divisors and their least common multiple.
Two weights bounded by a fixed divisor power contribute that power twice. -/
theorem cofactor_typeI_frequency_multiplicity_power (power : ℕ) (M : Finset ℕ) (D N : ℕ)
    (c g : ℕ → ℝ) (hM : ∀ m ∈ M, 0 < m)
    (hc : ∀ m ∈ M, 0 ≤ c m ∧ c m ≤ (m.divisors.card : ℝ) ^ power) (hg : ∀ n, 0 ≤ g n)
    (hcap : ∀ r ∈ Icc 1 D, ∀ a ∈ M, ∀ b ∈ M, r * Nat.lcm a b ≤ N) :
    (∑ r ∈ Icc 1 D, ∑ a ∈ M, ∑ b ∈ M, c a * c b * g (r * Nat.lcm a b)) ≤
      ∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ (2 * power + 3) * g n := by
  let T : Finset (ℕ × ℕ × ℕ) := Icc 1 D ×ˢ (M ×ˢ M)
  let f (p : ℕ × ℕ × ℕ) := p.1 * Nat.lcm p.2.1 p.2.2
  let w (p : ℕ × ℕ × ℕ) := c p.2.1 * c p.2.2 * g (f p)
  have hmem (p : ℕ × ℕ × ℕ) (hp : p ∈ T) : p.1 ∈ Icc 1 D ∧ p.2.1 ∈ M ∧ p.2.2 ∈ M := by
    simpa [T] using hp
  have hmaps (p : ℕ × ℕ × ℕ) (hp : p ∈ T) : f p ∈ Icc 1 N := by
    obtain ⟨hr, ha, hb⟩ := hmem p hp
    exact mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp hr).1 (Nat.lcm_pos (hM _ ha) (hM _ hb)),
      hcap _ hr _ ha _ hb⟩
  calc
    _ = ∑ p ∈ T, w p := by simp only [T, w, f, Finset.sum_product]
    _ = ∑ n ∈ Icc 1 N, ∑ p ∈ T.filter (fun triple => f triple = n), w p :=
      (Finset.sum_fiberwise_of_maps_to hmaps w).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro n hn
      let U := T.filter (fun triple => f triple = n)
      have hn0 : n ≠ 0 := Nat.ne_zero_of_lt (mem_Icc.mp hn).1
      let F (p : ℕ × ℕ × ℕ) := (Nat.lcm p.2.1 p.2.2, p.2.1, p.2.2)
      have hd (p : ℕ × ℕ × ℕ) (hp : p ∈ U) :
          Nat.lcm p.2.1 p.2.2 ∈ n.divisors ∧ p.2.1 ∈ n.divisors ∧ p.2.2 ∈ n.divisors := by
        have he : f p = n := (mem_filter.mp hp).2
        have hl : Nat.lcm p.2.1 p.2.2 ∣ n := by rw [← he]; exact dvd_mul_left _ _
        exact ⟨Nat.mem_divisors.2 ⟨hl, hn0⟩,
          Nat.mem_divisors.2 ⟨(Nat.dvd_lcm_left _ _).trans hl, hn0⟩,
          Nat.mem_divisors.2 ⟨(Nat.dvd_lcm_right _ _).trans hl, hn0⟩⟩
      have hcard : U.card ≤ n.divisors.card ^ 3 := by
        calc
          _ ≤ (n.divisors ×ˢ (n.divisors ×ˢ n.divisors)).card := by
            apply Finset.card_le_card_of_injOn F
            · intro p hp
              have hd' := hd p hp
              simpa [F] using hd'
            · rintro ⟨r, a, b⟩ hp ⟨s, a', b'⟩ hp' he
              have hab : a = a' ∧ b = b' := by simpa [F] using Prod.mk.inj he |>.2
              obtain ⟨rfl, rfl⟩ := hab
              have he1 : r * Nat.lcm a b = n := (mem_filter.mp hp).2
              have he2 : s * Nat.lcm a b = n := (mem_filter.mp hp').2
              obtain ⟨_, ha, hb⟩ := hmem (r, a, b) (mem_filter.mp hp).1
              have hrs : r = s := Nat.eq_of_mul_eq_mul_right (Nat.lcm_pos (hM a ha) (hM b hb))
                (he1.trans he2.symm)
              subst s
              rfl
          _ = _ := by simp only [Finset.card_product]; ring
      have hpoint (p : ℕ × ℕ × ℕ) (hp : p ∈ U) :
          w p ≤ (n.divisors.card : ℝ) ^ (2 * power) * g n := by
        obtain ⟨_, ha, hb⟩ := hmem p (mem_filter.mp hp).1
        obtain ⟨_, hd1, hd2⟩ := hd p hp
        have h1 : (p.2.1.divisors.card : ℝ) ≤ n.divisors.card := by
          exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hn0 (Nat.dvd_of_mem_divisors hd1))
        have h2 : (p.2.2.divisors.card : ℝ) ≤ n.divisors.card := by
          exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hn0 (Nat.dvd_of_mem_divisors hd2))
        unfold w
        rw [show f p = n from (mem_filter.mp hp).2, two_mul, pow_add]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul ((hc _ ha).2.trans (pow_le_pow_left₀ (by positivity) h1 power))
            ((hc _ hb).2.trans (pow_le_pow_left₀ (by positivity) h2 power))
            (hc _ hb).1 (by positivity)) (hg n)
      calc
        _ ≤ ∑ _ ∈ U, (n.divisors.card : ℝ) ^ (2 * power) * g n := Finset.sum_le_sum hpoint
        _ ≤ (n.divisors.card : ℝ) ^ 3 * ((n.divisors.card : ℝ) ^ (2 * power) * g n) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity [hg n])
        _ = _ := by
          rw [← mul_assoc, ← pow_add, add_comm 3]


/-- Liu and Zhan 1997 pages 384 and 385 displays 17 through 20. Apply the
progression estimate at each positive gap and group by the gap times the
least common multiple. The modulus of the clipped off diagonal is
bounded by the resulting reciprocal distance sum for any integer support cap. -/
theorem cofactor_typeI_finite_abs_bound_power (power : ℕ) (N : ℕ) (x H α R : ℝ) (hx : 0 < x) (hH : 0 ≤ H)
    (hR : 1 ≤ R) (hRx : 4 * R ^ 2 ≤ Real.sqrt x)
    (c : ℕ → ℂ) (hc : ∀ m : ℕ, m ≠ 0 → ‖c m‖ ≤ (m.divisors.card : ℝ) ^ power) :
    |quadraticOffDiagonal (Finset.range N) H α x (2 * x) (cofactorTypeIWeight R c)| ≤
      8 * H * ∑ j ∈ Finset.Icc 1 ⌊2 * H * R ^ 2 / Real.sqrt x⌋₊,
        (j.divisors.card : ℝ) ^ (2 * power + 3) * G (H / j) (α * (2 * j)) := by
  let D := min N ⌊H / (2 * Real.sqrt x)⌋₊
  let T := ⌊2 * H * R ^ 2 / Real.sqrt x⌋₊
  let M := cofactorTypeIIBlock R
  let g (n : ℕ) := G (H / n) (α * (2 * n))
  let F (r n : ℕ) : ℂ := quadraticOverlap H x (2 * x) (n + r) n •
    (cofactorTypeIWeight R c (n + r) * (starRingEnd ℂ) (cofactorTypeIWeight R c n) *
      e (α * (((n + r : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2)))
  let W (r a b : ℕ) : ℂ :=
    ∑ n ∈ (Finset.range (N - r)).filter (fun n => a ∣ n + r ∧ b ∣ n),
      quadraticOverlap H x (2 * x) (n + r) n •
        e (α * (((n + r : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2))
  have hs := Real.sqrt_pos.2 hx
  have hM (a : ℕ) (ha : a ∈ M) : R ≤ (a : ℝ) ∧ (a : ℝ) < 2 * R := (Finset.mem_filter.mp ha).2
  have hM0 (a : ℕ) (ha : a ∈ M) : 0 < a := by
    have ha0 : (0 : ℝ) < a := zero_lt_one.trans_le (hR.trans (hM a ha).1)
    exact_mod_cast ha0
  have hDr (r : ℕ) (hr : r ∈ Finset.Icc 1 D) : (r : ℝ) ≤ H / (2 * Real.sqrt x) := by
    have hr' : r ≤ ⌊H / (2 * Real.sqrt x)⌋₊ := (Finset.mem_Icc.mp hr).2.trans (min_le_right _ _)
    exact (Nat.le_floor_iff (by positivity)).1 hr'
  have hfreq (r a b : ℕ) (hr : r ∈ Finset.Icc 1 D) (ha : a ∈ M) (hb : b ∈ M) :
      (r : ℝ) * Nat.lcm a b ≤ 2 * H * R ^ 2 / Real.sqrt x := by
    have hab : (Nat.lcm a b : ℝ) ≤ (a : ℝ) * b := by
      exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (hM0 a ha) (hM0 b hb)) (Nat.lcm_dvd_mul a b)
    have hab' : (a : ℝ) * b ≤ 4 * R ^ 2 := by
      have h := mul_le_mul (hM a ha).2.le (hM b hb).2.le (Nat.cast_nonneg b) (by positivity)
      nlinarith
    calc
      _ ≤ (H / (2 * Real.sqrt x)) * (4 * R ^ 2) :=
        mul_le_mul (hDr r hr) (hab.trans hab') (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hcap : 2 * H * R ^ 2 / Real.sqrt x ≤ H / 2 := by
    apply (div_le_iff₀ hs).2
    nlinarith [mul_le_mul_of_nonneg_left hRx hH]
  have hN : (∑ r ∈ Finset.Icc 1 N, ∑ n ∈ Finset.range (N - r), F r n) =
      ∑ r ∈ Finset.Icc 1 D, ∑ n ∈ Finset.range (N - r), F r n := by
    symm
    apply Finset.sum_subset
    · intro r hr
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2.trans (min_le_left _ _)⟩
    · intro r hr hr'
      apply Finset.sum_eq_zero
      intro n _
      have hW : quadraticOverlap H x (2 * x) (n + r) n = 0 := by
        refine le_antisymm (le_of_not_gt (fun h => ?_)) (le_max_left _ _)
        have rr := (cofactor_overlap_gap_support hx h).2.2
        exact hr' (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1,
          le_min (Finset.mem_Icc.mp hr).2 ((Nat.le_floor_iff (by positivity)).2 rr)⟩)
      simp [F, hW]
  have hExpand : (∑ r ∈ Finset.Icc 1 D, ∑ n ∈ Finset.range (N - r), F r n) =
      ∑ r ∈ Finset.Icc 1 D, ∑ a ∈ M, ∑ b ∈ M, (c a * (starRingEnd ℂ) (c b)) * W r a b := by
    refine Finset.sum_congr rfl (fun r hr => ?_)
    exact cofactor_typeI_gap_reindex x H α R hx c N r (Finset.mem_Icc.mp hr).1
  have hW (r a b : ℕ) (hr : r ∈ Finset.Icc 1 D) (ha : a ∈ M) (hb : b ∈ M) :
      ‖W r a b‖ ≤ 4 * H * g (r * Nat.lcm a b) := by
    have hp := cofactor_typeI_progression_row x H α hx hH a b r N
      (hM0 a ha) (hM0 b hb) (Finset.mem_Icc.mp hr).1 ((hfreq r a b hr ha hb).trans hcap)
    simpa only [W, g, Nat.cast_mul, mul_assoc] using hp
  have hterm (r a b : ℕ) (hr : r ∈ Finset.Icc 1 D) (ha : a ∈ M) (hb : b ∈ M) :
      ‖(c a * (starRingEnd ℂ) (c b)) * W r a b‖ ≤
        4 * H * (‖c a‖ * ‖c b‖ * g (r * Nat.lcm a b)) := by
    simp only [norm_mul, Complex.norm_conj]
    refine (mul_le_mul_of_nonneg_left (hW r a b hr ha hb) (by positivity)).trans_eq ?_
    ring
  have hsum : ‖∑ r ∈ Finset.Icc 1 D, ∑ a ∈ M, ∑ b ∈ M,
      (c a * (starRingEnd ℂ) (c b)) * W r a b‖ ≤
        4 * H * ∑ r ∈ Finset.Icc 1 D, ∑ a ∈ M, ∑ b ∈ M,
          ‖c a‖ * ‖c b‖ * g (r * Nat.lcm a b) := by
    simp only [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r hr => ?_))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a ha => ?_))
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun b hb => hterm r a b hr ha hb))
  have hg (n : ℕ) : 0 ≤ g n := G_nonneg (by positivity) _
  have hCount := cofactor_typeI_frequency_multiplicity_power power M D T (fun a => ‖c a‖) g hM0
    (fun a ha => ⟨norm_nonneg _, hc a (hM0 a ha).ne'⟩) hg (fun r hr a ha b hb => by
      apply (Nat.le_floor_iff (by positivity)).2
      push_cast
      exact hfreq r a b hr ha hb)
  rw [cofactor_offDiagonal_by_gap N H α x (2 * x), hN, hExpand]
  calc
    _ = 2 * |(∑ r ∈ Finset.Icc 1 D, ∑ a ∈ M, ∑ b ∈ M,
        (c a * (starRingEnd ℂ) (c b)) * W r a b).re| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ 2 * ‖∑ r ∈ Finset.Icc 1 D, ∑ a ∈ M, ∑ b ∈ M,
        (c a * (starRingEnd ℂ) (c b)) * W r a b‖ :=
      mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
    _ ≤ 2 * (4 * H * ∑ r ∈ Finset.Icc 1 D, ∑ a ∈ M, ∑ b ∈ M,
        ‖c a‖ * ‖c b‖ * g (r * Nat.lcm a b)) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc, show (2 : ℝ) * (4 * H) = 8 * H by ring]
      exact mul_le_mul_of_nonneg_left hCount (by positivity)


/-- Liu and Zhan 1997 pages 384 and 385 displays 17 through 20. Apply the
progression estimate at each positive gap and group by the gap times the
least common multiple. The modulus of the clipped off diagonal is
bounded by the resulting reciprocal distance sum for any integer support cap. -/
theorem cofactor_typeI_finite_abs_bound (N : ℕ) (x H α R : ℝ) (hx : 0 < x) (hH : 0 ≤ H)
    (hR : 1 ≤ R) (hRx : 4 * R ^ 2 ≤ Real.sqrt x)
    (c : ℕ → ℂ) (hc : ∀ m : ℕ, m ≠ 0 → ‖c m‖ ≤ (m.divisors.card : ℝ)) :
    |quadraticOffDiagonal (Finset.range N) H α x (2 * x) (cofactorTypeIWeight R c)| ≤
      8 * H * ∑ j ∈ Finset.Icc 1 ⌊2 * H * R ^ 2 / Real.sqrt x⌋₊,
        (j.divisors.card : ℝ) ^ 5 * G (H / j) (α * (2 * j)) := by
  simpa only [pow_one] using cofactor_typeI_finite_abs_bound_power 1 N x H α R hx hH hR hRx c
    (fun m hm => by simpa only [pow_one] using hc m hm)

/-- Liu and Zhan 1997 page 385 display 20. The absolute clipped off diagonal
allows the logarithm and the integration base point to have separate scales.
The reciprocal spacing estimate uses X, and the progression lengths use x. -/
theorem type_one_scaled_offdiagonal_power (power : ℕ) (A B X x H α R : ℝ) (T q : ℕ) (a : ℤ)
    (hA : 0 ≤ A) (hB : 2 * A + (2 ^ (2 * (2 * power + 3)) : ℕ) + 1 ≤ B) (hLX : 2 ≤ Real.log X)
    (hx : 0 < x) (hH : 0 ≤ H) (hHX : H ≤ X) (hR : 1 ≤ R)
    (hRcap : R ≤ x ^ (1 / 4 : ℝ) / Real.log X ^ B) (hcop : IsCoprime a (q : ℤ))
    (hqlo : Real.log X ^ B ≤ (q : ℝ)) (hqhi : (q : ℝ) ≤ H / Real.log X ^ B)
    (hα : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (w : ℕ → ℂ) (hw : ∀ m, m ≠ 0 → ‖w m‖ ≤ (m.divisors.card : ℝ) ^ power) :
    |quadraticOffDiagonal (Finset.range T) H α x (2 * x) (cofactorTypeIWeight R w)| ≤
      8 * Real.sqrt (240 * (2 : ℝ) ^ (2 ^ (2 * (2 * power + 3)) : ℕ)) * H ^ 2 / Real.log X ^ A := by
  let K : ℝ := 240 * (2 : ℝ) ^ (2 ^ (2 * (2 * power + 3)) : ℕ)
  let L := Real.log X
  have hK : 0 < K := by dsimp [K]; positivity
  have hs := Real.sqrt_pos.2 hx
  have hL1 : 1 ≤ L := by dsimp [L]; linarith
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hLP : 0 < L ^ B := Real.rpow_pos_of_pos hL0 _
  have hB1 : 1 ≤ B := by
    have hd : (0 : ℝ) ≤ ((2 ^ (2 * (2 * power + 3)) : ℕ) : ℝ) := by positivity
    linarith only [hB, hA, hd]
  have hL2 : 2 ≤ L ^ B :=
    hLX.trans ((Real.rpow_one L).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hL1 hB1))
  have hR2 : R ^ 2 * (L ^ B) ^ 2 ≤ Real.sqrt x := by
    have hr := pow_le_pow_left₀ (zero_le_one.trans hR) hRcap 2
    rw [div_pow, ← Real.rpow_mul_natCast hx.le,
      show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at hr
    exact (le_div_iff₀ (sq_pos_of_pos hLP)).1 hr
  have hRsmall : 4 * R ^ 2 ≤ Real.sqrt x := by
    have ht := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) hL2 2
    exact (show 4 * R ^ 2 ≤ R ^ 2 * (L ^ B) ^ 2 by
      nlinarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg R)]).trans hR2
  let N := ⌊2 * H * R ^ 2 / Real.sqrt x⌋₊
  have hN : (N : ℝ) ≤ H / L ^ B := by
    refine (Nat.floor_le (by positivity : 0 ≤ 2 * H * R ^ 2 / Real.sqrt x)).trans ?_
    have hh : 2 * R ^ 2 * L ^ B ≤ Real.sqrt x := by
      have hh' := mul_le_mul_of_nonneg_right hL2 (show 0 ≤ R ^ 2 * L ^ B by positivity)
      exact (show 2 * R ^ 2 * L ^ B ≤ R ^ 2 * (L ^ B) ^ 2 by nlinarith only [hh']).trans hR2
    apply (le_div_iff₀ hLP).2
    calc
      _ = H * ((2 * R ^ 2 * L ^ B) / Real.sqrt x) := by ring
      _ ≤ H * 1 := mul_le_mul_of_nonneg_left ((div_le_one hs).2 hh) hH
      _ = _ := mul_one _
  let S := ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ (2 * power + 3) * G (H / n) (α * (2 * n))
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun _ _ =>
    mul_nonneg (by positivity) (G_nonneg (by positivity) _))
  have hS2 : S ^ 2 ≤ K * H ^ 2 / (L ^ A) ^ 2 :=
    cofactor_weighted_reciprocal_residue_saving (2 * power + 3) N q a A B X H α hA hB hL1 hH hHX
      hN hqlo hqhi hcop hα
  have hS : S ≤ Real.sqrt K * (H / L ^ A) := by
    apply (sq_le_sq₀ hS0 (by positivity)).1
    rw [mul_pow, Real.sq_sqrt hK.le, div_pow, ← mul_div_assoc]
    exact hS2
  calc
    _ ≤ 8 * H * S := cofactor_typeI_finite_abs_bound_power power T x H α R hx hH hR hRsmall w hw
    _ ≤ 8 * H * (Real.sqrt K * (H / L ^ A)) := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = _ := by ring

/-- Liu and Zhan 1997 page 385 display 20. The absolute clipped off diagonal
allows the logarithm and the integration base point to have separate scales.
The reciprocal spacing estimate uses X, and the progression lengths use x. -/
theorem type_one_scaled_offdiagonal (A B X x H α R : ℝ) (T q : ℕ) (a : ℤ)
    (hA : 0 ≤ A) (hB : 2 * A + (2 ^ (2 * 5) : ℕ) + 1 ≤ B) (hLX : 2 ≤ Real.log X)
    (hx : 0 < x) (hH : 0 ≤ H) (hHX : H ≤ X) (hR : 1 ≤ R)
    (hRcap : R ≤ x ^ (1 / 4 : ℝ) / Real.log X ^ B) (hcop : IsCoprime a (q : ℤ))
    (hqlo : Real.log X ^ B ≤ (q : ℝ)) (hqhi : (q : ℝ) ≤ H / Real.log X ^ B)
    (hα : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (w : ℕ → ℂ) (hw : ∀ m, m ≠ 0 → ‖w m‖ ≤ (m.divisors.card : ℝ)) :
    |quadraticOffDiagonal (Finset.range T) H α x (2 * x) (cofactorTypeIWeight R w)| ≤
      8 * Real.sqrt (240 * (2 : ℝ) ^ (2 ^ (2 * 5) : ℕ)) * H ^ 2 / Real.log X ^ A := by
  simpa only [pow_one] using
    type_one_scaled_offdiagonal_power 1 A B X x H α R T q a hA hB hLX hx hH hHX hR
      hRcap hcop hqlo hqhi hα w (fun m hm => by simpa only [pow_one] using hw m hm)

/-- P0088 page 10 Lemma 3.1 and display 41. The absolute clipped off diagonal
has the logarithmic saving throughout the printed window range. The
diagonal is a separate contribution. This proves the exact lab leaf. -/
theorem type_one_offdiagonal_clean (A : ℝ) (hA : 0 < A) :
    type_of% (type_one_offdiagonal A hA) := by
  let B0 : ℝ := 2 * A + (2 ^ (2 * 5) : ℕ) + 1
  let C : ℝ := 8 * Real.sqrt (240 * (2 : ℝ) ^ (2 ^ (2 * 5) : ℕ))
  refine ⟨B0, by dsimp [B0]; positivity, fun B hB => ?_⟩
  refine ⟨C, Real.exp 2, by dsimp [C]; positivity, ?_, ?_⟩
  · linarith [Real.add_one_le_exp (2 : ℝ)]
  intro x H hx hH hHx α q a hcop hqlo hqhi hα w hw R hR hRcap c hc
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have hL : 2 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hx
  have hw' (m : ℕ) (hm : m ≠ 0) : ‖w m‖ ≤ (m.divisors.card : ℝ) := by
    have hcard : 1 ≤ m.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm⟩
    exact (hw m).trans (by exact_mod_cast hcard)
  have h := type_one_scaled_offdiagonal A B x x H α R (⌊Real.sqrt (3 * x)⌋₊ + 1) q a
    hA.le hB hL hx0 ((Real.sqrt_nonneg _).trans hH) hHx hR hRcap hcop hqlo hqhi hα.le w hw'
  simpa only [quadraticOffDiagonal, quadraticOverlap, cofactorTypeIWeight, hc] using h

end LeanLab.KumchevLiu2007.BlockSplit628

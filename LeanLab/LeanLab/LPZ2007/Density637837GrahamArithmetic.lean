import LeanLab.LPZ2007.GrahamFinite942
import LeanLab.LPZ2007.GrahamLogPrimitive942

/-!
A comparison between Graham's two product ranges and the exact
complementary divisor changes of variables.

AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007.SplitDensity837

open Finset ArithmeticFunction

/-- The floor replacement, including the removal of index one, for Graham's two logarithmic weights. -/
private theorem graham_rounding_error_from_two {z1 z2 : ℝ} (hz1 : 1 ≤ z1) (hz2 : 1 ≤ z2)
    {m : ℕ} (hm : 1 ≤ m) :
    |(∑ n ∈ Icc 2 m,
      (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z1),
        (moebius d : ℝ) * Real.log (z1 / (d : ℝ))) *
      (∑ e ∈ n.divisors.filter (fun e : ℕ => (e : ℝ) ≤ z2),
        (moebius e : ℝ) * Real.log (z2 / (e : ℝ)))) -
      (m : ℝ) * (∑ d ∈ Ioc 0 ⌊z1⌋₊, ∑ e ∈ Ioc 0 ⌊z2⌋₊,
        ((moebius d : ℝ) * Real.log (z1 / (d : ℝ))) *
        ((moebius e : ℝ) * Real.log (z2 / (e : ℝ))) / (d.lcm e : ℝ))| ≤
      2 * (z1 * z2) := by
  let a (d : ℕ) : ℝ := (moebius d : ℝ) * Real.log (z1 / (d : ℝ))
  let b (e : ℕ) : ℝ := (moebius e : ℝ) * Real.log (z2 / (e : ℝ))
  let F (n : ℕ) : ℝ :=
    (∑ d ∈ n.divisors.filter (fun d => d ≤ ⌊z1⌋₊), a d) *
    (∑ e ∈ n.divisors.filter (fun e => e ≤ ⌊z2⌋₊), b e)
  let Q : ℝ := (m : ℝ) * (∑ d ∈ Ioc 0 ⌊z1⌋₊, ∑ e ∈ Ioc 0 ⌊z2⌋₊,
    a d * b e / (d.lcm e : ℝ))
  simp only [← Nat.le_floor_iff (show 0 ≤ z1 by linarith),
    ← Nat.le_floor_iff (show 0 ≤ z2 by linarith)]
  change |(∑ n ∈ Icc 2 m, F n) - Q| ≤ _
  have hround : |(∑ n ∈ Ioc 0 m, F n) - Q| ≤ z1 * z2 := by
    have hQ :
        Q = ∑ d ∈ Ioc 0 ⌊z1⌋₊, ∑ e ∈ Ioc 0 ⌊z2⌋₊,
          a d * b e * ((m : ℝ) / d.lcm e) := by
      dsimp only [Q]
      simp_rw [mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [hQ]
    simpa only [F, a, b, ← Nat.le_floor_iff (show 0 ≤ z1 by linarith),
      ← Nat.le_floor_iff (show 0 ≤ z2 by linarith)] using
      graham_log_bilinear_rounding_le m hz1 hz2
  have hsplit : (∑ n ∈ Ioc 0 m, F n) = F 1 + ∑ n ∈ Icc 2 m, F n := by
    rw [← show Icc 1 m = Ioc 0 m from Icc_add_one_left_eq_Ioc 0 m,
      ← add_sum_Ioc_eq_sum_Icc hm, ← show Icc 2 m = Ioc 1 m from Icc_add_one_left_eq_Ioc 1 m]
  have hz1f : 1 ≤ ⌊z1⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hz1)
  have hz2f : 1 ≤ ⌊z2⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hz2)
  have hfirst : |F 1| ≤ z1 * z2 := by
    simp only [F, Nat.divisors_one, filter_singleton, hz1f, hz2f, ite_true, sum_singleton,
      a, b, moebius_apply_one, Int.cast_one, one_mul, Nat.cast_one, div_one, abs_mul,
      abs_of_nonneg (Real.log_nonneg hz1), abs_of_nonneg (Real.log_nonneg hz2)]
    exact mul_le_mul (Real.log_le_self (by linarith)) (Real.log_le_self (by linarith))
      (Real.log_nonneg hz2) (by linarith)
  have heq : (∑ n ∈ Icc 2 m, F n) - Q = ((∑ n ∈ Ioc 0 m, F n) - Q) + -F 1 := by
    rw [hsplit]
    ring
  rw [heq]
  calc
    _ ≤ |(∑ n ∈ Ioc 0 m, F n) - Q| + |F 1| := by
      simpa only [abs_neg] using abs_add_le ((∑ n ∈ Ioc 0 m, F n) - Q) (-F 1)
    _ ≤ _ := by linarith

/-- CONDITIONAL on the large-product form of Graham's bilinear theorem. -/
theorem graham_small_prod_of_large
    (hlarge : ∃ C : ℝ, 0 < C ∧ ∀ z1 z2 : ℝ, 1 < z1 → z1 ≤ z2 → ∀ m : ℕ,
      z2 ≤ (m : ℝ) → (m : ℝ) < z1 * z2 →
        |(∑ n ∈ Icc 2 m,
          (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z1),
            (moebius d : ℝ) * Real.log (z1 / (d : ℝ))) *
          (∑ e ∈ n.divisors.filter (fun e : ℕ => (e : ℝ) ≤ z2),
            (moebius e : ℝ) * Real.log (z2 / (e : ℝ)))) -
          (m : ℝ) * Real.log z1| ≤ C * (m : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z1 z2 : ℝ, 1 < z1 → z1 ≤ z2 → ∀ m : ℕ,
      z1 * z2 ≤ (m : ℝ) →
        |(∑ n ∈ Icc 2 m,
          (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z1),
            (moebius d : ℝ) * Real.log (z1 / (d : ℝ))) *
          (∑ e ∈ n.divisors.filter (fun e : ℕ => (e : ℝ) ≤ z2),
            (moebius e : ℝ) * Real.log (z2 / (e : ℝ)))) -
          (m : ℝ) * Real.log z1| ≤ C * (m : ℝ) := by
  let F (z : ℝ) (n : ℕ) : ℝ := ∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
    (moebius d : ℝ) * Real.log (z / (d : ℝ))
  let S (a b : ℝ) (m : ℕ) : ℝ := ∑ n ∈ Icc 2 m, F a n * F b n
  let Q (a b : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊a⌋₊, ∑ e ∈ Ioc 0 ⌊b⌋₊,
    ((moebius d : ℝ) * Real.log (a / (d : ℝ))) *
    ((moebius e : ℝ) * Real.log (b / (e : ℝ))) / (d.lcm e : ℝ)
  obtain ⟨C, hC, hlarge⟩ := hlarge
  change ∀ a b : ℝ, 1 < a → a ≤ b → ∀ m : ℕ,
    b ≤ (m : ℝ) → (m : ℝ) < a * b →
      |S a b m - (m : ℝ) * Real.log a| ≤ C * (m : ℝ) at hlarge
  have hbig (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) (m : ℕ) (hbm : b ≤ (m : ℝ)) :
      |S a b m - (m : ℝ) * Real.log a| ≤ (C + 6) * (m : ℝ) := by
    have ha1 : 1 < a := by linarith
    have hb : 2 ≤ b := ha.trans hab
    have hm : 1 ≤ m := by
      exact_mod_cast (show (1 : ℝ) ≤ (m : ℝ) by linarith)
    have hm0 := Nat.cast_nonneg (α := ℝ) m
    by_cases h : (m : ℝ) < a * b
    · exact (hlarge a b ha1 hab m hbm h).trans (by nlinarith)
    · have hprod : a * b ≤ (m : ℝ) := le_of_not_gt h
      let k := ⌊a * b / 2⌋₊ + 1
      have hk : 1 ≤ k := by dsimp [k]; omega
      have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hpk : a * b / 2 < (k : ℝ) := by
        simpa only [k, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (a * b / 2)
      have hkb : b ≤ (k : ℝ) := by nlinarith
      have hkp : (k : ℝ) < a * b := by
        have hf := Nat.floor_le (a := a * b / 2) (by positivity)
        have hp : 4 ≤ a * b := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
        dsimp [k]
        push_cast
        linarith
      have hroundk : |S a b k - (k : ℝ) * Q a b| ≤ 2 * (a * b) :=
        graham_rounding_error_from_two ha1.le (ha1.le.trans hab) hk
      have htargetk := hlarge a b ha1 hab k hkb hkp
      have hdiagk : |(k : ℝ) * (Q a b - Real.log a)| ≤ (C + 4) * (k : ℝ) := by
        rw [show (k : ℝ) * (Q a b - Real.log a) =
          ((k : ℝ) * Q a b - S a b k) + (S a b k - (k : ℝ) * Real.log a) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_sub_comm ((k : ℝ) * Q a b) (S a b k)]
        linarith
      rw [abs_mul, abs_of_nonneg hkpos.le, mul_comm (k : ℝ)] at hdiagk
      have hdiag : |Q a b - Real.log a| ≤ C + 4 := le_of_mul_le_mul_right hdiagk hkpos
      have hroundm : |S a b m - (m : ℝ) * Q a b| ≤ 2 * (a * b) :=
        graham_rounding_error_from_two ha1.le (ha1.le.trans hab) hm
      rw [show S a b m - (m : ℝ) * Real.log a =
        (S a b m - (m : ℝ) * Q a b) + (m : ℝ) * (Q a b - Real.log a) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hm0]
      linarith [mul_le_mul_of_nonneg_left hdiag hm0]
  refine ⟨C + 9, by linarith, ?_⟩
  intro a b ha hab m hprod
  change |S a b m - (m : ℝ) * Real.log a| ≤ _
  have hb0 : 0 ≤ b := by linarith
  have hbm : b ≤ (m : ℝ) := le_trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ha.le hb0) hprod
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  by_cases ha2 : 2 ≤ a
  · exact (hbig a b ha2 hab m hbm).trans (by nlinarith)
  · exact (graham_bilinear_lower_cutoff_below_two ha hab (lt_of_not_ge ha2) hbm).trans
      (by nlinarith)

/-- Graham's logarithmic divisor weight as a von Mangoldt term and a sum over short complementary divisors. -/
theorem graham_log_cutoff_eq_vonMangoldt_add {n : ℕ} (hn : 2 ≤ n) {z : ℝ} (hz : 0 < z) :
    (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
      (moebius d : ℝ) * Real.log (z / (d : ℝ))) =
    vonMangoldt n + ∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) * z < (n : ℝ)),
      (moebius (n / d) : ℝ) * Real.log ((n : ℝ) / ((d : ℝ) * z)) := by
  rw [graham_log_cutoff_complement hn hz]
  congr 1
  simp only [sum_filter]
  apply sum_congr rfl
  intro d hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
  have hmul : ((n / d : ℕ) : ℝ) * (d : ℝ) = n := by
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
  have hquotient : ((n / d : ℕ) : ℝ) = (n : ℝ) / (d : ℝ) :=
    (eq_div_iff hd0.ne').mpr hmul
  have hcut : z < ((n / d : ℕ) : ℝ) ↔ (d : ℝ) * z < (n : ℝ) := by
    rw [hquotient, lt_div_iff₀ hd0, mul_comm z]
  have hlog : ((n / d : ℕ) : ℝ) / z = (n : ℝ) / ((d : ℝ) * z) := by
    rw [hquotient, div_div]
  simp only [hcut, hlog]

/-- Switch the remaining logarithmic sum to the complementary-divisor range after averaging over the index. -/
theorem graham_complementary_tail_sum_eq (m : ℕ) {z : ℝ} (hz : 1 ≤ z) (f : ℕ → ℝ) :
    (∑ n ∈ Icc 2 m, f n *
      (∑ k ∈ n.divisors.filter (fun k : ℕ => (k : ℝ) * z < (n : ℝ)),
        (moebius (n / k) : ℝ) * Real.log ((n : ℝ) / ((k : ℝ) * z)))) =
      ∑ k ∈ Ioc 0 m, ∑ d ∈ (Ioc 0 (m / k)).filter (fun d : ℕ => z < (d : ℝ)),
        f (d * k) * (moebius d : ℝ) * Real.log ((d : ℝ) / z) := by
  classical
  let w (d k : ℕ) : ℝ :=
    if z < (d : ℝ) then f (d * k) * (moebius d : ℝ) * Real.log ((d : ℝ) / z) else 0
  calc
    _ = ∑ n ∈ Icc 2 m, ∑ p ∈ n.divisorsAntidiagonal, w p.1 p.2 := by
      apply sum_congr rfl
      intro n _
      simp only [sum_filter, mul_sum]
      rw [← Nat.sum_divisorsAntidiagonal' (f := fun d k =>
        f n * (if (k : ℝ) * z < (n : ℝ) then
          (moebius d : ℝ) * Real.log ((n : ℝ) / ((k : ℝ) * z)) else 0))]
      apply sum_congr rfl
      intro p hp
      have hprod := (Nat.mem_divisorsAntidiagonal.mp hp).1
      have hcast : (p.1 : ℝ) * (p.2 : ℝ) = (n : ℝ) := by exact_mod_cast hprod
      have hk : (0 : ℝ) < p.2 := by
        exact_mod_cast Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hp)
      have hcut : (p.2 : ℝ) * z < (n : ℝ) ↔ z < (p.1 : ℝ) := by
        rw [← hcast, mul_comm (p.1 : ℝ), mul_lt_mul_iff_right₀ hk]
      have hquot : (n : ℝ) / ((p.2 : ℝ) * z) = (p.1 : ℝ) / z := by
        rw [← hcast]
        field_simp [hk.ne', show z ≠ 0 by linarith]
      simp only [w, hcut, hquot, hprod, mul_ite, mul_zero, mul_assoc]
    _ = ∑ p ∈ Ioc 0 m ×ˢ Ioc 0 m,
        if p.1 * p.2 ∈ Icc 2 m then w p.1 p.2 else 0 := by
      calc
        _ = ∑ n ∈ Icc 2 m, ∑ p ∈ Ioc 0 m ×ˢ Ioc 0 m,
            if p.1 * p.2 = n then w p.1 p.2 else 0 := by
          apply sum_congr rfl
          intro n hn
          rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le (by have := (mem_Icc.mp hn).1; omega)
            (mem_Icc.mp hn).2, sum_filter]
        _ = _ := by
          rw [sum_comm]
          simp only [sum_ite_eq]
    _ = _ := by
      rw [sum_product, sum_comm]
      apply sum_congr rfl
      intro k hk
      simp only [w, ← ite_and, ← sum_filter]
      congr 1
      ext d
      have hk0 := (mem_Ioc.mp hk).1
      simp only [mem_filter, mem_Ioc, mem_Icc]
      constructor
      · rintro ⟨⟨hd0, _⟩, ⟨_, hdm⟩, hdz⟩
        exact ⟨⟨hd0, (Nat.le_div_iff_mul_le hk0).2 hdm⟩, hdz⟩
      · rintro ⟨⟨hd0, hdm⟩, hdz⟩
        have hd1 : 2 ≤ d := by
          have hcast : (1 : ℝ) < d := hz.trans_lt hdz
          exact_mod_cast hcast
        have hprod := (Nat.le_div_iff_mul_le hk0).1 hdm
        exact ⟨⟨hd0, hdm.trans (Nat.div_le_self _ _)⟩,
          ⟨hd1.trans (Nat.le_mul_of_pos_right _ hk0), hprod⟩, hdz⟩

/-- The two switched Möbius factors share a square and vanish if the common factor meets either quotient. -/
theorem graham_moebius_pair_factor (r d e : ℕ) :
    (moebius (r * d) : ℝ) * (moebius (r * e) : ℝ) =
      if r.Coprime (d * e) then (moebius r : ℝ) ^ 2 * (moebius d : ℝ) * (moebius e : ℝ)
      else 0 := by
  split_ifs with h
  · obtain ⟨hd, he⟩ := Nat.coprime_mul_iff_right.mp h
    rw [isMultiplicative_moebius.map_mul_of_coprime hd,
      isMultiplicative_moebius.map_mul_of_coprime he, Int.cast_mul, Int.cast_mul]
    ring
  · have hnot : ¬ (r.Coprime d ∧ r.Coprime e) :=
      fun hpair => h (Nat.coprime_mul_iff_right.mpr hpair)
    rcases not_and_or.mp hnot with hd | he
    · have hzero := moebius_eq_zero_of_not_squarefree
        (fun hs : Squarefree (r * d) => hd (Nat.coprime_of_squarefree_mul hs))
      simp [hzero]
    · have hzero := moebius_eq_zero_of_not_squarefree
        (fun hs : Squarefree (r * e) => he (Nat.coprime_of_squarefree_mul hs))
      simp [hzero]

end LeanLab.LPZ2007.SplitDensity837

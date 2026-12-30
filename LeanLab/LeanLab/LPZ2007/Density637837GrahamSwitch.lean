import LeanLab.LPZ2007.Density637837GrahamArithmetic

/-!
Graham 1978, page 91, display 21. The two complementary divisor
indices are reindexed by their greatest common divisor.

AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007.SplitDensity837

open Finset ArithmeticFunction

/-- Graham's double switch reindexes the complementary divisor pair by its greatest common divisor. -/
theorem graham_double_complementary_sum_eq (m : ℕ) {z1 z2 : ℝ}
    (hz1 : 1 ≤ z1) (hz2 : 0 < z2) :
    (∑ n ∈ Icc 2 m,
      (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) * z1 < (n : ℝ)),
        (moebius (n / d) : ℝ) * Real.log ((n : ℝ) / ((d : ℝ) * z1))) *
      (∑ e ∈ n.divisors.filter (fun e : ℕ => (e : ℝ) * z2 < (n : ℝ)),
        (moebius (n / e) : ℝ) * Real.log ((n : ℝ) / ((e : ℝ) * z2)))) =
      ∑ u ∈ ((Ioc 0 m ×ˢ (Ioc 0 m ×ˢ (Ioc 0 m ×ˢ Ioc 0 m))).filter
        (fun (q, r, t, k) => r.Coprime t ∧ q * r * t * k ≤ m ∧
          z1 < (k * t : ℕ) ∧ z2 < (k * r : ℕ))),
        (fun (_, r, t, k) => if k.Coprime (r * t) then
          (moebius k : ℝ) ^ 2 * (moebius r : ℝ) * (moebius t : ℝ) *
            Real.log (((k * t : ℕ) : ℝ) / z1) * Real.log (((k * r : ℕ) : ℝ) / z2)
          else 0) u := by
  classical
  let A := (Icc 2 m ×ˢ (Ioc 0 m ×ˢ Ioc 0 m)).filter
    fun (n, d, e) => d ∣ n ∧ e ∣ n ∧ (d : ℝ) * z1 < n ∧ (e : ℝ) * z2 < n
  let B := (Ioc 0 m ×ˢ (Ioc 0 m ×ˢ (Ioc 0 m ×ˢ Ioc 0 m))).filter
    fun (q, r, t, k) => r.Coprime t ∧ q * r * t * k ≤ m ∧
      z1 < (k * t : ℕ) ∧ z2 < (k * r : ℕ)
  let term (z : ℝ) (n d : ℕ) := (moebius (n / d) : ℝ) * Real.log ((n : ℝ) / ((d : ℝ) * z))
  let f : ℕ × ℕ × ℕ → ℝ := fun (n, d, e) => term z1 n d * term z2 n e
  let g : ℕ × ℕ × ℕ × ℕ → ℝ := fun (_, r, t, k) => if k.Coprime (r * t) then
    (moebius k : ℝ) ^ 2 * (moebius r : ℝ) * (moebius t : ℝ) *
      Real.log (((k * t : ℕ) : ℝ) / z1) * Real.log (((k * r : ℕ) : ℝ) / z2) else 0
  change (∑ n ∈ Icc 2 m,
    (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) * z1 < n), term z1 n d) *
    (∑ e ∈ n.divisors.filter (fun e : ℕ => (e : ℝ) * z2 < n), term z2 n e)) = ∑ u ∈ B, g u
  have hset (n : ℕ) (hn : n ∈ Icc 2 m) (z : ℝ) :
      n.divisors.filter (fun d : ℕ => (d : ℝ) * z < n) =
        (Ioc 0 m).filter (fun d : ℕ => d ∣ n ∧ (d : ℝ) * z < n) := by
    have hn0 : 0 < n := by have := (mem_Icc.mp hn).1; omega
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_Ioc]
    constructor
    · rintro ⟨⟨hdn, _⟩, hdz⟩
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn hn0
      exact ⟨⟨hd0, (Nat.le_of_dvd hn0 hdn).trans (mem_Icc.mp hn).2⟩, hdn, hdz⟩
    · rintro ⟨_, hdn, hdz⟩
      exact ⟨⟨hdn, hn0.ne'⟩, hdz⟩
  calc
    _ = ∑ u ∈ A, f u := by
      conv_rhs => simp only [A, sum_filter, sum_product, f]
      apply sum_congr rfl
      intro n hn
      rw [hset n hn z1, hset n hn z2]
      simp_rw [sum_filter, sum_mul, mul_sum, ite_mul, zero_mul, mul_ite, mul_zero, ← ite_and]
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro e _
      congr 1
      exact propext (by tauto)
    _ = _ := by
      symm
      let forward : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ :=
        fun (q, r, t, k) => (q * r * t * k, q * r, q * t)
      let backward : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ :=
        fun (n, d, e) => (d.gcd e, d / d.gcd e, e / d.gcd e, n / d.lcm e)
      refine sum_bij (fun u _ => forward u) ?_ ?_ ?_ ?_
      · rintro ⟨q, r, t, k⟩ hu
        simp only [B, mem_filter, mem_product, mem_Ioc] at hu
        obtain ⟨⟨⟨hq, _⟩, ⟨hr, _⟩, ⟨ht, _⟩, ⟨hk, _⟩⟩, _, hbound, hz1', hz2'⟩ := hu
        have hd0 : 0 < q * r := Nat.mul_pos hq hr
        have he0 : 0 < q * t := Nat.mul_pos hq ht
        have hn0 : 0 < q * r * t * k := by positivity
        have hdn : q * r ∣ q * r * t * k := ⟨k * t, by ring⟩
        have hen : q * t ∣ q * r * t * k := ⟨k * r, by ring⟩
        have hdR : (0 : ℝ) < (q * r : ℕ) := by exact_mod_cast hd0
        have heR : (0 : ℝ) < (q * t : ℕ) := by exact_mod_cast he0
        have hzd : (q * r : ℕ) * z1 < ((q * r * t * k : ℕ) : ℝ) := by
          have h := mul_lt_mul_of_pos_left hz1' hdR
          push_cast at h ⊢
          convert h using 1
          ring
        have hze : (q * t : ℕ) * z2 < ((q * r * t * k : ℕ) : ℝ) := by
          have h := mul_lt_mul_of_pos_left hz2' heR
          push_cast at h ⊢
          convert h using 1
          ring
        have hn2 : 2 ≤ q * r * t * k := by
          have hd1 : (1 : ℝ) ≤ (q * r : ℕ) := by exact_mod_cast hd0
          have hx : (1 : ℝ) < ((q * r * t * k : ℕ) : ℝ) := by
            have hh := mul_le_mul_of_nonneg_left hz1 hdR.le
            linarith
          exact_mod_cast hx
        simp only [forward, A, mem_filter, mem_product, mem_Icc, mem_Ioc]
        exact ⟨⟨⟨hn2, hbound⟩, ⟨hd0, (Nat.le_of_dvd hn0 hdn).trans hbound⟩,
          ⟨he0, (Nat.le_of_dvd hn0 hen).trans hbound⟩⟩, hdn, hen, hzd, hze⟩
      · intro u hu v hv huv
        have hinv : ∀ w ∈ B, backward (forward w) = w := by
          rintro ⟨q, r, t, k⟩ hw
          simp only [B, mem_filter, mem_product, mem_Ioc] at hw
          obtain ⟨⟨⟨hq, _⟩, ⟨hr, _⟩, ⟨ht, _⟩, _⟩, hrt, _⟩ := hw
          have hgcd : (q * r).gcd (q * t) = q := by
            rw [Nat.gcd_mul_left, hrt.gcd_eq_one, mul_one]
          have hlcm : (q * r).lcm (q * t) = q * r * t := by
            rw [Nat.lcm_mul_left, hrt.lcm_eq_mul, mul_assoc]
          simp [forward, backward, hgcd, hlcm, Nat.mul_div_cancel_left _ hq,
            Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.mul_pos hq hr) ht)]
        rw [← hinv u hu, ← hinv v hv, huv]
      · rintro ⟨n, d, e⟩ hu
        simp only [A, mem_filter, mem_product, mem_Icc, mem_Ioc] at hu
        obtain ⟨⟨⟨hn2, hnm⟩, ⟨hd, _⟩, ⟨he, _⟩⟩, hdn, hen, hdz, hez⟩ := hu
        let q := d.gcd e
        let r := d / q
        let t := e / q
        let k := n / d.lcm e
        have hn0 : 0 < n := by omega
        have hq : 0 < q := Nat.gcd_pos_of_pos_right d he
        have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left d e)) hq
        have ht : 0 < t := Nat.div_pos (Nat.le_of_dvd he (Nat.gcd_dvd_right d e)) hq
        have hld : d.lcm e ∣ n := Nat.lcm_dvd hdn hen
        have hk : 0 < k := Nat.div_pos (Nat.le_of_dvd hn0 hld) (Nat.lcm_pos hd he)
        have hrt : r.Coprime t := Nat.coprime_div_gcd_div_gcd hq
        have hqr : q * r = d := by simpa [Nat.mul_comm] using Nat.div_mul_cancel (Nat.gcd_dvd_left d e)
        have hqt : q * t = e := by simpa [Nat.mul_comm] using Nat.div_mul_cancel (Nat.gcd_dvd_right d e)
        have hlcm : q * r * t = d.lcm e := by
          rw [← hqr, ← hqt, Nat.lcm_mul_left, hrt.lcm_eq_mul, mul_assoc]
        have hn : q * r * t * k = n := by
          rw [hlcm]
          simpa [Nat.mul_comm] using Nat.div_mul_cancel hld
        have hnd : n = d * (k * t) := by rw [← hn, ← hqr]; ring
        have hne : n = e * (k * r) := by rw [← hn, ← hqt]; ring
        have hzd : z1 < (k * t : ℕ) := by
          have hd' : (0 : ℝ) < d := by exact_mod_cast hd
          rw [hnd, Nat.cast_mul] at hdz
          exact lt_of_mul_lt_mul_left hdz hd'.le
        have hze : z2 < (k * r : ℕ) := by
          have he' : (0 : ℝ) < e := by exact_mod_cast he
          rw [hne, Nat.cast_mul] at hez
          exact lt_of_mul_lt_mul_left hez he'.le
        refine ⟨(q, r, t, k), ?_, ?_⟩
        · have hqm : q ≤ m := (Nat.le_of_dvd hd (Nat.gcd_dvd_left d e)).trans
            ((Nat.le_of_dvd hn0 hdn).trans hnm)
          have hrm : r ≤ m := (Nat.div_le_self d q).trans ((Nat.le_of_dvd hn0 hdn).trans hnm)
          have htm : t ≤ m := (Nat.div_le_self e q).trans ((Nat.le_of_dvd hn0 hen).trans hnm)
          have hkm : k ≤ m := (Nat.div_le_self n (d.lcm e)).trans hnm
          simp only [B, mem_filter, mem_product, mem_Ioc]
          exact ⟨⟨⟨hq, hqm⟩, ⟨hr, hrm⟩, ⟨ht, htm⟩, ⟨hk, hkm⟩⟩, hrt, hn ▸ hnm, hzd, hze⟩
        · change (q * r * t * k, q * r, q * t) = (n, d, e)
          rw [hn, hqr, hqt]
      · rintro ⟨q, r, t, k⟩ hu
        simp only [B, mem_filter, mem_product, mem_Ioc] at hu
        obtain ⟨⟨⟨hq, _⟩, ⟨hr, _⟩, ⟨ht, _⟩, _⟩, _⟩ := hu
        have hd : 0 < q * r := Nat.mul_pos hq hr
        have he : 0 < q * t := Nat.mul_pos hq ht
        have hnd : q * r * t * k = q * r * (k * t) := by ring
        have hne : q * r * t * k = q * t * (k * r) := by ring
        have hdivd : q * r * t * k / (q * r) = k * t := by
          rw [hnd, Nat.mul_div_cancel_left _ hd]
        have hdR : ((q * r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
        have heR : ((q * t : ℕ) : ℝ) ≠ 0 := by exact_mod_cast he.ne'
        have hlogd : ((q * r * t * k : ℕ) : ℝ) / ((q * r : ℕ) * z1) =
            ((k * t : ℕ) : ℝ) / z1 := by
          rw [hnd, Nat.cast_mul]
          field_simp
        have hdive : q * r * t * k / (q * t) = k * r := by
          rw [hne, Nat.mul_div_cancel_left _ he]
        have hloge : ((q * r * t * k : ℕ) : ℝ) / ((q * t : ℕ) * z2) =
            ((k * r : ℕ) : ℝ) / z2 := by
          rw [hne, Nat.cast_mul]
          field_simp
        simp only [g, forward, f, term, hdivd, hdive, hlogd, hloge]
        rw [show (moebius (k * t) : ℝ) * Real.log (((k * t : ℕ) : ℝ) / z1) *
            ((moebius (k * r) : ℝ) * Real.log (((k * r : ℕ) : ℝ) / z2)) =
          ((moebius (k * t) : ℝ) * (moebius (k * r) : ℝ)) *
            Real.log (((k * t : ℕ) : ℝ) / z1) * Real.log (((k * r : ℕ) : ℝ) / z2) by ring,
          graham_moebius_pair_factor, mul_comm t r]
        split_ifs <;> ring

end LeanLab.LPZ2007.SplitDensity837

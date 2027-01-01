/-
P0069 pages 49 and 50. Audit of the order hypotheses in the lab Buchstab split.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_p04_g_lemma34_51_g5r8p

namespace LeanLab.BHP1997.DecompC165d
open Classical DecompC165b

/-- The unrestricted lab statement omits the order of the two upper cutoffs.
At epsilon one eighth, a sufficiently large prime sixteenth power refutes it.
The paper application on pages 49 and 50 has the ordered cutoffs. -/
theorem p04_buchstab_unordered_leaf_false : ¬ type_of% @g51split_buchstab_identity := by
  intro H
  let ε : ℝ := 1 / 8
  let θ : ℝ := 11 / 20 + ε
  let σ : ℝ := 1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε
  obtain ⟨X, hX⟩ := l34s_w_le (c := θ * (1 / 16)) (by norm_num [θ, ε])
  obtain ⟨N, hN⟩ := exists_nat_gt X
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes N
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpX : X ≤ (p : ℝ) := hN.le.trans (Nat.cast_le.mpr hpN)
  let k := p ^ 16
  let Y : ℝ := (k : ℝ) / 2
  let x := Y ^ (40 / 27 : ℝ)
  let w := Real.exp (Real.log x ^ (9 / 10 : ℝ))
  have hp0 : (0 : ℝ) < p := by linarith
  have hpk : (k : ℝ) = (p : ℝ) ^ 16 := by simp [k]
  have hYp : (p : ℝ) ≤ Y := by
    have hsq : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 16 := pow_le_pow_right₀ (by linarith) (by norm_num)
    dsimp only [Y]
    rw [hpk]
    nlinarith [mul_nonneg hp0.le (sub_nonneg.mpr hp2)]
  have hY : 2 ≤ Y := hp2.trans hYp
  have hY0 : 0 ≤ Y := by linarith
  have hYx : x ^ (11 / 20 + ε) = Y := by
    dsimp only [x]
    rw [← Real.rpow_mul hY0, show (40 / 27 : ℝ) * (11 / 20 + ε) = 1 by norm_num [ε], Real.rpow_one]
  have hxY : Y ≤ x := by
    calc
      Y = Y ^ (1 : ℝ) := (Real.rpow_one Y).symm
      _ ≤ x := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hroot (n : ℕ) (hn : n ≠ 0) : ((p : ℝ) ^ n) ^ ((n : ℝ)⁻¹) = p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, mul_inv_cancel₀ (by exact_mod_cast hn), Real.rpow_one]
  have hwp : w ≤ (p : ℝ) := by
    have hwY := hX x (hpX.trans (hYp.trans hxY))
    rw [Real.rpow_mul (by positivity : 0 ≤ x), show x ^ θ = Y from hYx] at hwY
    have hYk : Y ≤ (p : ℝ) ^ 16 := by
      change (k : ℝ) / 2 ≤ _
      rw [hpk]
      linarith [pow_nonneg hp0.le 16]
    calc
      w ≤ Y ^ (1 / 16 : ℝ) := hwY
      _ ≤ ((p : ℝ) ^ 16) ^ (1 / 16 : ℝ) := Real.rpow_le_rpow hY0 hYk (by norm_num)
      _ = p := by simpa only [Nat.cast_ofNat, one_div] using hroot 16 (by norm_num)
  have hpz : (p : ℝ) < Y ^ ε := by
    have h8 : 4 ≤ (p : ℝ) ^ 8 := by
      have hsq : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith [sq_nonneg ((p : ℝ) - 2)]
    have h8Y : (p : ℝ) ^ 8 < Y := by
      dsimp only [Y]
      rw [hpk, show (p : ℝ) ^ 16 = ((p : ℝ) ^ 8) ^ 2 by ring]
      nlinarith [mul_pos (show 0 < (p : ℝ) ^ 8 by positivity)
        (show 0 < (p : ℝ) ^ 8 - 2 by linarith)]
    calc
      (p : ℝ) = ((p : ℝ) ^ 8) ^ (1 / 8 : ℝ) := by
        simpa only [Nat.cast_ofNat, one_div] using (hroot 8 (by norm_num)).symm
      _ < Y ^ ε := Real.rpow_lt_rpow (pow_nonneg hp0.le 8) h8Y (by norm_num [ε])
  have hyp : Y ^ upperC1 ε ≤ (p : ℝ) :=
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num [upperC1, ε])).trans (by linarith)
  have hJ : k ∈ rightInterval ε x := by
    rw [rightInterval, hYx]
    apply Finset.mem_Ioc.mpr
    have hk0 : (0 : ℝ) < k := by rw [hpk]; positivity
    exact ⟨(Nat.floor_lt hY0).mpr (by dsimp [Y]; linarith),
      (Nat.le_floor_iff (by positivity)).mpr (by dsimp [Y]; linarith)⟩
  let a : ℝ → ℕ → ℝ := fun _ n => if n = 1 then 1 else 0
  let b : ℝ → ℕ → ℝ := fun t m =>
    ∑ n ∈ m.divisors.filter (fun n : ℕ => (n : ℝ) ≤ (t ^ (11 / 20 + ε)) ^ σ),
      a t n * upperRough (m / n) ((t ^ (11 / 20 + ε)) ^ upperC1 ε)
  have hw : w ≤ (x ^ (11 / 20 + ε)) ^ ε := by rw [hYx]; exact hwp.trans hpz.le
  have hx : 2 ≤ x ^ (11 / 20 + ε) := by rw [hYx]; exact hY
  have h := H (ε := ε) (by norm_num [ε]) a b (fun _ _ _ _ => rfl) (x := x) hx hw k hJ
  dsimp only [b] at h
  rw [hYx] at h
  have h1 (f : ℕ → ℝ) :
      (∑ n ∈ k.divisors.filter (fun n : ℕ => (n : ℝ) ≤ Y ^ σ), a x n * f n) = f 1 := by
    rw [Finset.sum_eq_single 1]
    · simp [a]
    · intro n _ hn
      simp [a, hn]
    · intro hn
      exact (hn (Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr (pow_ne_zero _ hp.ne_zero),
        by simpa using Real.one_le_rpow (by linarith) (show 0 ≤ σ by norm_num [σ, ε])⟩)).elim
  change (∑ n ∈ k.divisors.filter (fun n : ℕ => (n : ℝ) ≤ Y ^ σ),
      a x n * upperRough (k / n) (Y ^ upperC1 ε)) =
    (∑ n ∈ k.divisors.filter (fun n : ℕ => (n : ℝ) ≤ Y ^ σ), a x n * upperRough (k / n) w) -
      (∑ n ∈ k.divisors.filter (fun n : ℕ => (n : ℝ) ≤ Y ^ σ),
        a x n * ∑ r ∈ (k / n).primeFactors.filter (fun r : ℕ => Y ^ ε ≤ (r : ℝ) ∧ (r : ℝ) < Y ^ upperC1 ε),
          upperRough (k / n / r) (r : ℝ)) -
      (∑ n ∈ k.divisors.filter (fun n : ℕ => (n : ℝ) ≤ Y ^ σ),
        a x n * ∑ r ∈ (k / n).primeFactors.filter (fun r : ℕ => w ≤ (r : ℝ) ∧ (r : ℝ) < Y ^ ε),
          upperRough (k / n / r) (r : ℝ)) at h
  simp only [h1, Nat.div_one] at h
  have hpf : k.primeFactors = {p} := Nat.primeFactors_prime_pow (by norm_num) hp
  have hquot : k / p = p ^ 15 := by
    rw [show k = p ^ 15 * p from pow_succ p 15]
    exact Nat.mul_div_cancel _ hp.pos
  have hqpf : (k / p).primeFactors = {p} := by
    rw [hquot, Nat.primeFactors_prime_pow (by norm_num) hp]
  have hleft : upperRough k (Y ^ upperC1 ε) = 1 := by simp [upperRough, hpf, hyp]
  have hright : upperRough k w = 1 := by simp [upperRough, hpf, hwp]
  have hterm : upperRough (k / p) (p : ℝ) = 1 := by simp [upperRough, hqpf]
  rw [hleft, hright, hpf, Finset.filter_singleton, if_neg (fun h => (not_le.mpr hpz) h.1),
    Finset.filter_singleton, if_pos ⟨hwp, hpz⟩, Finset.sum_empty, Finset.sum_singleton, hterm] at h
  norm_num at h

end LeanLab.BHP1997.DecompC165d

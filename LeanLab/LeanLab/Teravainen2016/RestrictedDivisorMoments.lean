/-
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.HeathBrown1985.DivisorEps

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-- The mth moment of the restricted divisor count is bounded by grouping
ordered tuples by their least common multiple. Green and Tao, page 158. -/
theorem restricted_divisor_moment_finite (N Q m : ℕ) :
    (∑ n ∈ range N, ((Icc 1 Q).filter (fun d => d ∣ n + 1)).card ^ m) ≤
      ∑ u ∈ Icc 1 (Q ^ m), (N / u) * u.divisors.card ^ m := by
  classical
  let U := Icc 1 (Q ^ m)
  have hpoint (n : ℕ) :
      ((Icc 1 Q).filter (fun d => d ∣ n + 1)).card ^ m ≤
        ∑ u ∈ U, if u ∣ n + 1 then u.divisors.card ^ m else 0 := by
    let A := (Icc 1 Q).filter (fun d => d ∣ n + 1)
    let T := Fintype.piFinset (fun _ : Fin m => A)
    let L := fun f : Fin m → ℕ => univ.lcm f
    have hentry {f : Fin m → ℕ} (hf : f ∈ T) (i : Fin m) :
        1 ≤ f i ∧ f i ≤ Q ∧ f i ∣ n + 1 := by
      obtain ⟨hI, hd⟩ := mem_filter.mp (Fintype.mem_piFinset.mp hf i)
      exact ⟨(mem_Icc.mp hI).1, (mem_Icc.mp hI).2, hd⟩
    have hdiv {f : Fin m → ℕ} (hf : f ∈ T) : L f ∣ n + 1 :=
      lcm_dvd (fun i _ => (hentry hf i).2.2)
    have hU : Set.MapsTo L (T : Set (Fin m → ℕ)) U := by
      intro f hf
      have hp : 0 < ∏ i, f i := prod_pos fun i _ => (hentry hf i).1
      apply mem_Icc.mpr
      refine ⟨Nat.pos_of_dvd_of_pos (hdiv hf) (Nat.succ_pos _), ?_⟩
      calc
        L f ≤ ∏ i, f i := Nat.le_of_dvd hp (univ.lcm_dvd_prod f)
        _ ≤ ∏ _i : Fin m, Q := prod_le_prod (fun i _ => (hentry hf i).2.1)
        _ = Q ^ m := by simp
    calc
      _ = T.card := by simp [T, A]
      _ = _ := card_eq_sum_card_fiberwise hU
      _ ≤ _ := by
        apply sum_le_sum
        intro u hu
        by_cases hd : u ∣ n + 1
        · rw [ite_eq_left hd]
          have hsub : T.filter (fun f => L f = u) ⊆
              Fintype.piFinset (fun _ : Fin m => u.divisors) := by
            intro f hf
            apply Fintype.mem_piFinset.mpr
            intro i
            apply Nat.mem_divisors.mpr
            refine ⟨?_, Nat.ne_of_gt (mem_Icc.mp hu).1⟩
            rw [← (mem_filter.mp hf).2]
            exact dvd_lcm (mem_univ i)
          simpa using card_le_card hsub
        · rw [ite_eq_right hd]
          apply Nat.le_zero.mpr
          apply card_eq_zero.mpr
          exact filter_eq_empty_iff.mpr (fun f hf hl => hd (hl ▸ hdiv hf))
  calc
    _ ≤ ∑ n ∈ range N, ∑ u ∈ U, if u ∣ n + 1 then u.divisors.card ^ m else 0 :=
      sum_le_sum (fun n _ => hpoint n)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      rw [← sum_filter, sum_const, Nat.card_multiples, nsmul_eq_mul]
      simp

/-- The restricted divisor function has moments of arbitrarily small power
growth in its cutoff, uniformly in the interval length. Green and Tao, page 158,
in the proof of the restriction estimate used on page 14 of Teräväinen. -/
theorem restricted_divisor_moment (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ N Q : ℕ, 1 ≤ Q →
      ∑ n ∈ range N, ((((Icc 1 Q).filter (fun d => d ∣ n + 1)).card : ℝ) ^ m) ≤
        K * N * (Q : ℝ) ^ ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (2 * (m : ℝ)^2 / ε))
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) < k := (le_max_left _ _).trans_lt hk
    exact_mod_cast this.le
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hexp : (m : ℝ) * (k : ℝ)⁻¹ * m ≤ ε / 2 := by
    have h := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hk.le)
    calc
      _ = (m : ℝ)^2 / k := by ring
      _ ≤ _ := (div_le_iff₀ hkpos).mpr (by nlinarith)
  obtain ⟨C, hC, hτ⟩ := LeanLab.HeathBrown1985.card_divisors_le_rpow k hk1
  let t := ε / 2
  have ht : 0 < t := by dsimp [t]; positivity
  refine ⟨C^m * (1 + m / t), by positivity, ?_⟩
  intro N Q hQ
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hpower := Real.one_le_rpow hQR ht.le
  let U := Icc 1 (Q^m)
  have hweight (u : ℕ) (hu : u ∈ U) :
      (u.divisors.card : ℝ)^m ≤ C^m * (Q : ℝ)^t := calc
    _ ≤ (C * (u : ℝ)^(k : ℝ)⁻¹)^m :=
      pow_le_pow_left₀ (by positivity) (hτ u (mem_Icc.mp hu).1) m
    _ = C^m * ((u : ℝ)^(k : ℝ)⁻¹)^m := mul_pow _ _ _
    _ ≤ C^m * (((Q : ℝ)^m)^(k : ℝ)⁻¹)^m := by
      gcongr
      exact_mod_cast (mem_Icc.mp hu).2
    _ = C^m * (Q : ℝ)^((m : ℝ) * (k : ℝ)⁻¹ * m) := by
      rw [Real.rpow_mul_natCast (by positivity), Real.rpow_natCast_mul (by positivity)]
    _ ≤ _ := by exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQR hexp) (by positivity)
  have hh : ∑ u ∈ U, (u : ℝ)⁻¹ ≤ (1 + m/t) * (Q : ℝ)^t := calc
    _ ≤ 1 + Real.log ((Q : ℝ)^m) := by
      simpa [U, harmonic_eq_sum_Icc] using harmonic_le_one_add_log (Q^m)
    _ = 1 + (m : ℝ) * Real.log Q := by rw [Real.log_pow]
    _ ≤ 1 + (m : ℝ) * ((Q : ℝ)^t / t) := by
      gcongr; exact Real.log_le_rpow_div (by positivity) ht
    _ ≤ _ := by nlinarith [hpower, show (m : ℝ) * ((Q : ℝ)^t / t) = (m/t) * (Q : ℝ)^t by ring]
  calc
    _ ≤ ∑ u ∈ U, ((N / u : ℕ) : ℝ) * (u.divisors.card : ℝ)^m := by
      exact_mod_cast restricted_divisor_moment_finite N Q m
    _ ≤ ∑ u ∈ U, (N * (C^m * (Q : ℝ)^t)) * (u : ℝ)⁻¹ := by
      apply sum_le_sum
      intro u hu
      calc
        _ ≤ ((N : ℝ) / u) * (C^m * (Q : ℝ)^t) :=
          mul_le_mul Nat.cast_div_le (hweight u hu) (by positivity) (by positivity)
        _ = _ := by ring
    _ = _ := (mul_sum _ _ _).symm
    _ ≤ (N * (C^m * (Q : ℝ)^t)) * ((1 + m/t) * (Q : ℝ)^t) := by gcongr
    _ = _ := by
      rw [show ε = t+t by dsimp [t]; ring, Real.rpow_add (by positivity)]
      ring

/-- Green and Tao, display 4.6. A Fourier energy with the Parseval and
pointwise bounds can be weighted by the truncated divisor count at the cost
of any positive power of the size of the frequency set. -/
theorem restricted_divisor_energy {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N Q : ℕ, 1 ≤ Q → ∀ E : ℕ → ℝ,
      (∀ n < N, 0 ≤ E n) → (∀ n < N, E n ≤ (Q : ℝ)^2) →
      (∑ n ∈ range N, E n) ≤ N * (Q : ℝ) →
      ∑ n ∈ range N, E n * (((Icc 1 Q).filter (fun d => d ∣ n + 1)).card : ℝ) ≤
        C * N * (Q : ℝ)^(1 + ε) := by
  obtain ⟨r, hr⟩ := exists_nat_ge ε⁻¹
  have hpow : 1 ≤ ε * r := by
    have h := mul_le_mul_of_nonneg_left hr hε.le
    simpa [hε.ne'] using h
  obtain ⟨K, hK, H⟩ := restricted_divisor_moment (r+1) hε
  refine ⟨1+K, by positivity, ?_⟩
  intro N Q hQ E hE hmax htotal
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  let D := fun n : ℕ => (((Icc 1 Q).filter (fun d => d ∣ n+1)).card : ℝ)
  have hD (n : ℕ) : 0 ≤ D n := by dsimp [D]; positivity
  have split (n : ℕ) (hn : n ∈ range N) :
      E n * D n ≤ (Q : ℝ)^ε * E n + Q * (D n)^(r+1) := by
    have h₁ := hE n (mem_range.mp hn)
    by_cases h : D n ≤ (Q : ℝ)^ε
    · calc
        _ ≤ (Q : ℝ)^ε * E n := by simpa only [mul_comm] using mul_le_mul_of_nonneg_left h h₁
        _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hD _) _))
    · have hQr : (Q : ℝ) ≤ (D n)^r := calc
        _ = (Q : ℝ)^(1 : ℝ) := Real.rpow_one _ |>.symm
        _ ≤ (Q : ℝ)^(ε*r) := Real.rpow_le_rpow_of_exponent_le hQR hpow
        _ = ((Q : ℝ)^ε)^r := Real.rpow_mul_natCast (by positivity) _ _
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (le_of_not_ge h) _
      calc
        _ ≤ (Q : ℝ)^2 * D n := mul_le_mul_of_nonneg_right (hmax _ (mem_range.mp hn)) (hD _)
        _ ≤ (Q : ℝ) * (D n)^(r+1) := by
          rw [sq, pow_succ, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQr (hD _)) (by positivity)
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (by positivity) h₁)
  calc
    _ ≤ ∑ n ∈ range N, ((Q : ℝ)^ε * E n + Q * (D n)^(r+1)) := sum_le_sum split
    _ = (Q : ℝ)^ε * (∑ n ∈ range N, E n) + Q * ∑ n ∈ range N, (D n)^(r+1) := by
      rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ (Q : ℝ)^ε * (N * Q) + Q * (K * N * (Q : ℝ)^ε) :=
      add_le_add (mul_le_mul_of_nonneg_left htotal (by positivity))
        (mul_le_mul_of_nonneg_left (H N Q hQ) (by positivity))
    _ = _ := by rw [Real.rpow_add (by positivity), Real.rpow_one]; ring

end LeanLab.Teravainen2016

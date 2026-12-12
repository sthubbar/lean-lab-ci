/-
P0088 page 2 display 5 and page 10 Lemma 3.2.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.TypeTwoClippedScale788

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Liu and Zhan 1997 pages 382 and 383 with the square support of P0088
page 2 display 5. The signed off diagonal has the requisite saving at
the global logarithmic scale, with the exact clipped support. -/
theorem cofactor_typeII_clipped_offdiagonal (p Q q : ℕ) (a : ℤ) (A B X x H α R : ℝ)
    (hA : 0 < A) (hB : 2 * (2 * (2 * A + ((2 ^ (p * 2 * 2) - 1 : ℕ) : ℝ)) + 17) ≤ B)
    (hLX : 3 ≤ Real.log X) (hx : 0 < x) (hH : 0 ≤ H) (hHX : H ≤ X)
    (hscale : 4 * Real.sqrt x ≤ 3 * X) (hQcap : (Q : ℝ) ≤ 2 * Real.sqrt x)
    (hcop : IsCoprime a (q : ℤ)) (hqlo : Real.log X ^ B ≤ (q : ℝ))
    (hqhi : (q : ℝ) ≤ H / Real.log X ^ B)
    (hα : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (hRlo : Real.log X ^ B ≤ R) (hRhi : R ≤ H / Real.sqrt x / Real.log X ^ B)
    (d : ℕ → ℂ) (hd : ∀ n : ℕ, ‖d n‖ ≤ (n.divisors.card : ℝ) ^ p) :
    (∑ m ∈ cofactorTypeIIBlock R,
      quadraticOffDiagonal (Finset.range (Q + 1)) H α x (2 * x) (cofactorTypeIIFactor m d)) ≤
      Real.sqrt (8 * 4 ^ (2 ^ (p * 2 * 2) - 1 : ℕ) *
        (3 + 112 * Real.sqrt (240 * (2 : ℝ) ^ (16 : ℕ)))) *
      H ^ 2 / (R * Real.log X ^ A) := by
  let E : ℕ := 2 ^ (p * 2 * 2) - 1
  let C : ℝ := 3 + 112 * Real.sqrt (240 * (2 : ℝ) ^ (16 : ℕ))
  let K : ℝ := 8 * 4 ^ E * C
  let L := Real.log X
  have hX : 0 < X := by linarith [Real.sqrt_pos.2 hx]
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hR : 1 ≤ R := (Real.one_le_rpow hL (by linarith [Nat.cast_nonneg (α := ℝ) E])).trans hRlo
  have hK : 0 < K := by dsimp [K, C]; positivity
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL0 _
  let N := Q + 1
  let D := Finset.Icc 1 ⌊min (H / (2 * Real.sqrt x * R)) (2 * Real.sqrt x / R)⌋₊
  let U := Finset.Icc 1 ⌊2 * Real.sqrt x / R⌋₊
  let S := ∑ m ∈ cofactorTypeIIBlock R,
    quadraticOffDiagonal (Finset.range N) H α x (2 * x) (cofactorTypeIIFactor m d)
  let M := ∑ r ∈ D, ∑ n ∈ U, ‖d (n + r) * (starRingEnd ℂ) (d n)‖ ^ 2
  let V := ∑ r ∈ D, ∑ n ∈ U, ‖cofactorTypeIIRow N x H α R r n‖ ^ 2
  have hM : M ≤ 2 * H / R ^ 2 * (4 * L) ^ E :=
    cofactor_typeII_clipped_second_mass p X x H R hX hL hscale hx hH hR d hd
  have hV : V ≤ C * H ^ 3 / L ^ (2 * A + (E : ℝ)) :=
    cofactor_typeII_clipped_rows_saving (2 * A + E) B X x H α R N q a
      (by positivity) hB hLX hx hH hHX hcop hqlo hqhi hα hRlo hRhi
  have hV0 : 0 ≤ V := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hS : S ^ 2 ≤ K * (H ^ 2 / (R * L ^ A)) ^ 2 := by
    calc
      _ ≤ 4 * M * V := cofactor_typeII_clipped_rows_cauchy N x H α R hx hH hR
        (fun n hn => (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hn)).trans hQcap) d
      _ ≤ 4 * (2 * H / R ^ 2 * (4 * L) ^ E) * (C * H ^ 3 / L ^ (2 * A + (E : ℝ))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hM (by norm_num)) hV hV0
        positivity
      _ = _ := by
        have he : L ^ (2 * A + (E : ℝ)) = (L ^ A) ^ 2 * L ^ E := by
          rw [Real.rpow_add hL0, Real.rpow_natCast,
            show 2 * A = A * ((2 : ℕ) : ℝ) by norm_num; ring, Real.rpow_mul_natCast hL0.le]
        rw [he, mul_pow (4 : ℝ), div_pow, mul_pow]
        unfold K
        field_simp
        ring
  change S ≤ Real.sqrt K * H ^ 2 / (R * L ^ A)
  rw [mul_div_assoc]
  refine (le_abs_self S).trans ((sq_le_sq₀ (abs_nonneg _) (by positivity)).1 ?_)
  rw [sq_abs, mul_pow, Real.sq_sqrt hK.le]
  exact hS

/-- P0088 page 10 Lemma 3.2 with the exact support of page 2 display 5.
The clipped Type II estimate uses the logarithm at X and allows H above
the local integration base x. -/
theorem cofactor_typeII_clipped_energy (p : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ B0 C : ℝ, 0 < B0 ∧ 0 < C ∧ ∀ B : ℝ, B0 ≤ B → ∀ X x H α R : ℝ,
      3 ≤ Real.log X → 0 < x → 0 ≤ H → H ≤ X → 4 * Real.sqrt x ≤ 3 * X →
      ∀ Q q : ℕ, (Q : ℝ) ≤ 2 * Real.sqrt x → ∀ a : ℤ,
      IsCoprime a (q : ℤ) → Real.log X ^ B ≤ (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 →
      Real.log X ^ B ≤ R → R ≤ H / Real.sqrt x / Real.log X ^ B →
      ∀ c d : ℕ → ℂ, (∀ n : ℕ, ‖c n‖ ≤ (n.divisors.card : ℝ) ^ p) →
      (∀ n : ℕ, ‖d n‖ ≤ (n.divisors.card : ℝ) ^ p) →
      quadraticEnergy (Finset.range (Q + 1)) H α x (2 * x)
        (fun n => ∑ m ∈ n.divisors.filter (fun m : ℕ => R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R),
          c m * d (n / m)) ≤ C * H ^ 2 / Real.log X ^ A := by
  let F : ℕ := 2 ^ (p * 2) - 1
  let E : ℕ := 2 ^ (p * 2 * 2) - 1
  let K : ℝ := 4 ^ F
  let C : ℝ := Real.sqrt (8 * 4 ^ E * (3 + 112 * Real.sqrt (240 * (2 : ℝ) ^ (16 : ℕ))))
  refine ⟨max (2 * (2 * (2 * (A + F) + E) + 17)) (A + 2 * F), 12 * K ^ 2 + 2 * K * C,
    by positivity, by dsimp [C, K]; positivity, ?_⟩
  intro B hB X x H α R hLX hx hH hHX hscale Q q hQcap a hcop hq1 hq2 happ hRB hRU c d hc hd
  have hX : 0 < X := by linarith [Real.sqrt_pos.2 hx]
  have hlog : 1 ≤ Real.log X := by linarith
  have hlogpos : 0 < Real.log X := zero_lt_one.trans_le hlog
  have hBpos : 0 < B := by
    have h := (le_max_right (2 * (2 * (2 * (A + F) + E) + 17)) (A + 2 * F)).trans hB
    linarith [Nat.cast_nonneg (α := ℝ) F]
  have hlogB : 1 ≤ Real.log X ^ B := Real.one_le_rpow hlog hBpos.le
  have hR := hlogB.trans hRB
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hsx := Real.sqrt_pos.2 hx
  by_cases hRR : R ≤ 2 * Real.sqrt x
  swap
  · let w : ℕ → ℂ := fun n => ∑ m ∈ n.divisors.filter
        (fun m : ℕ => R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R), c m * d (n / m)
    have hcoef (n : ℕ) (hn : n ∈ Finset.range (Q + 1)) : w n = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      obtain ⟨hmd, hlo, _⟩ := Finset.mem_filter.mp hm
      have hmn : (m : ℝ) ≤ n := by exact_mod_cast Nat.divisor_le hmd
      have hnQ : (n : ℝ) ≤ Q := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      exact False.elim (hRR (hlo.trans (hmn.trans (hnQ.trans hQcap))))
    have he : quadraticEnergy (Finset.range (Q + 1)) H α x (2 * x) w = 0 := by
      unfold quadraticEnergy
      have hz (t : ℝ) : (∑ n ∈ (Finset.range (Q + 1)).filter
          (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H),
          w n * fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) = 0 := by
        apply Finset.sum_eq_zero
        intro n hn
        rw [hcoef n (Finset.mem_filter.mp hn).1, zero_mul]
      simp only [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), intervalIntegral.integral_zero]
    change quadraticEnergy _ H α x (2 * x) w ≤ _
    rw [he]
    dsimp [K, C]
    positivity
  have hcapacity : R * Real.sqrt x * Real.log X ^ B ≤ H := by
    rw [mul_assoc, mul_comm (Real.sqrt x), ← mul_assoc]
    exact (le_div_iff₀ hsx).1 ((le_div_iff₀ (zero_lt_one.trans_le hlogB)).1 hRU)
  have hpow : Real.log X ^ (2 * F : ℕ) * Real.log X ^ A ≤ Real.log X ^ B := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hlogpos]
    apply Real.rpow_le_rpow_of_exponent_le hlog
    have hB' := (le_max_right (2 * (2 * (2 * (A + F) + E) + 17)) (A + 2 * F)).trans hB
    push_cast
    linarith
  have hbudget : R * Real.sqrt x * (Real.log X ^ (2 * F : ℕ) * Real.log X ^ A) ≤ H :=
    (mul_le_mul_of_nonneg_left hpow (by positivity)).trans hcapacity
  let U : ℝ := 2 * K * R * Real.log X ^ F
  let V : ℝ := 6 * K * Real.sqrt x * Real.log X ^ F
  have hU0 : 0 ≤ U := by dsimp [U, K]; positivity
  have hdiag : U * (H * V) ≤ 12 * K ^ 2 * H ^ 2 / Real.log X ^ A := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hlogpos _)).2
    calc
      _ = (12 * K ^ 2 * H) * (R * Real.sqrt x * (Real.log X ^ (2 * F : ℕ) * Real.log X ^ A)) := by
        unfold U V
        ring
      _ ≤ (12 * K ^ 2 * H) * H := mul_le_mul_of_nonneg_left hbudget (by positivity)
      _ = _ := by ring
  have hoffAbs : U * (C * H ^ 2 / (R * Real.log X ^ (A + F))) =
      (2 * K * C) * H ^ 2 / Real.log X ^ A := by
    rw [Real.rpow_add hlogpos, Real.rpow_natCast]
    unfold U
    field_simp
  let S := Finset.range (Q + 1)
  let M := cofactorTypeIIBlock R
  let g := fun m => cofactorTypeIIFactor m d
  let T := fun m => quadraticEnergy S H α x (2 * x) (g m)
  let W := fun m => quadraticOffDiagonal S H α x (2 * x) (g m)
  obtain ⟨hm1, hm2⟩ := cofactor_typeII_clipped_diagonal_masses p Q X x R hX hlog hscale hQcap hR hRR c d hc hd
  have hmass1 : (∑ m ∈ M, ‖c m‖ ^ 2) ≤ U := by
    convert hm1 using 1
    unfold U K
    ring
  have hmass2 : (∑ m ∈ M, ∑ n ∈ S, ‖g m n‖ ^ 2) ≤ V := by
    convert hm2 using 1
    unfold V K
    ring
  have hT0 : 0 ≤ ∑ m ∈ M, T m := Finset.sum_nonneg (fun m _ => by
    unfold T quadraticEnergy
    exact intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _))
  have hT : (∑ m ∈ M, T m) ≤ H * V + C * H ^ 2 / (R * Real.log X ^ (A + F)) := by
    calc
      _ ≤ ∑ m ∈ M, (H * (∑ n ∈ S, ‖g m n‖ ^ 2) + W m) := Finset.sum_le_sum (fun m _ =>
        cofactor_energy_le_offDiagonal S H α x (2 * x) (g m) (by linarith) hH)
      _ = H * (∑ m ∈ M, ∑ n ∈ S, ‖g m n‖ ^ 2) + ∑ m ∈ M, W m := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hmass2 hH)
        (cofactor_typeII_clipped_offdiagonal p Q q a (A + F) B X x H α R
          (by positivity) ((le_max_left _ _).trans hB) hLX hx hH hHX hscale hQcap
          hcop hq1 hq2 happ hRB hRU d hd)
  change quadraticEnergy S H α x (2 * x)
    (fun n => ∑ m ∈ n.divisors.filter (fun m : ℕ => R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R), c m * d (n / m)) ≤ _
  simp_rw [cofactor_typeII_reindex]
  calc
    _ ≤ (∑ m ∈ M, ‖c m‖ ^ 2) * ∑ m ∈ M, T m :=
      cofactor_typeII_cauchy S M H α x (2 * x) (by linarith) c g
    _ ≤ U * ∑ m ∈ M, T m := mul_le_mul_of_nonneg_right hmass1 hT0
    _ ≤ U * (H * V + C * H ^ 2 / (R * Real.log X ^ (A + F))) := mul_le_mul_of_nonneg_left hT hU0
    _ ≤ _ := by
      rw [mul_add, hoffAbs]
      calc
        _ ≤ 12 * K ^ 2 * H ^ 2 / Real.log X ^ A + (2 * K * C) * H ^ 2 / Real.log X ^ A :=
          add_le_add hdiag le_rfl
        _ = _ := by ring


end LeanLab.KumchevLiu2007.BlockSplit628

/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_cofactor_typeII_offDiagonal628

namespace LeanLab.KumchevLiu2007.BlockSplit628

open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 10 Lemma 3.2 and display 41. Cauchy Schwarz separates
one divisor coefficient. The divisor moments and the upper bound on the
first factor absorb the diagonal. The off-diagonal proof follows
Liu and Zhan 1997 pages 382 and 383. -/
theorem cofactor_typeII628 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ x H : ℝ, x0 ≤ x →
        Real.sqrt x ≤ H → H ≤ x → ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ,
        IsCoprime a (q : ℤ) → Real.log x ^ B ≤ (q : ℝ) →
        (q : ℝ) ≤ H / Real.log x ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        ∀ R : ℝ, Real.log x ^ B ≤ R → R ≤ H / Real.sqrt x / Real.log x ^ B →
        ∀ c d : ℕ → ℂ, (∀ m : ℕ, ‖c m‖ ≤ (m.divisors.card : ℝ) ^ 2) →
        (∀ k : ℕ, ‖d k‖ ≤ (k.divisors.card : ℝ) ^ 2) →
        quadraticEnergy (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)) H α x (2 * x)
          (fun n => ∑ m ∈ n.divisors.filter (fun m : ℕ => R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R),
            c m * d (n / m)) ≤ C * H ^ 2 / Real.log x ^ A := by
  obtain ⟨B0, hB0, hoff⟩ := cofactor_typeII_offDiagonal628 (A + 15) (by linarith)
  refine ⟨max B0 (A + 30), hB0.trans_le (le_max_left _ _), ?_⟩
  intro B hB
  obtain ⟨C, x0, hC, hx0, hoff⟩ := hoff B ((le_max_left _ _).trans hB)
  let K : ℝ := 4 ^ 15
  refine ⟨12 * K ^ 2 + 2 * K * C, max x0 (Real.exp 1), by dsimp [K]; positivity,
    hx0.trans (le_max_left _ _), ?_⟩
  intro x H hx hsH hHx α q a hcop hq1 hq2 happ R hRB hRU c d hc hd
  have hx1 : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := (Real.exp_pos _).trans_le hx1
  have hlog : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).2 hx1
  have hlogpos : 0 < Real.log x := zero_lt_one.trans_le hlog
  have hBpos : 0 < B := hB0.trans_le ((le_max_left _ _).trans hB)
  have hlogB : 1 ≤ Real.log x ^ B := Real.one_le_rpow hlog hBpos.le
  have hR := hlogB.trans hRB
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hsx := Real.sqrt_pos.2 hxpos
  have hH : 0 ≤ H := hsx.le.trans hsH
  have hRR : R ≤ Real.sqrt x := by
    apply (le_div_iff₀ (zero_lt_one.trans_le hlogB)).1 at hRU
    have ht : R ≤ R * Real.log x ^ B := by nlinarith [mul_nonneg hRpos.le (sub_nonneg.mpr hlogB)]
    have hdiv : H / Real.sqrt x ≤ Real.sqrt x := by
      rw [div_le_iff₀ hsx, ← pow_two, Real.sq_sqrt hxpos.le]
      exact hHx
    exact ht.trans (hRU.trans hdiv)
  have hcapacity : R * Real.sqrt x * Real.log x ^ B ≤ H := by
    rw [mul_assoc, mul_comm (Real.sqrt x), ← mul_assoc]
    exact (le_div_iff₀ hsx).1 ((le_div_iff₀ (zero_lt_one.trans_le hlogB)).1 hRU)
  have hpow : Real.log x ^ (30 : ℕ) * Real.log x ^ A ≤ Real.log x ^ B := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hlogpos]
    apply Real.rpow_le_rpow_of_exponent_le hlog
    have hB' := (le_max_right B0 (A + 30)).trans hB
    norm_num
    linarith
  have hbudget : R * Real.sqrt x * (Real.log x ^ (30 : ℕ) * Real.log x ^ A) ≤ H :=
    (mul_le_mul_of_nonneg_left hpow (by positivity)).trans hcapacity
  let U : ℝ := 2 * K * R * Real.log x ^ (15 : ℕ)
  let V : ℝ := 6 * K * Real.sqrt x * Real.log x ^ (15 : ℕ)
  have hU0 : 0 ≤ U := by dsimp [U, K]; positivity
  have hdiag : U * (H * V) ≤ 12 * K ^ 2 * H ^ 2 / Real.log x ^ A := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hlogpos _)).2
    calc
      _ = (12 * K ^ 2 * H) * (R * Real.sqrt x * (Real.log x ^ (30 : ℕ) * Real.log x ^ A)) := by
        unfold U V
        ring
      _ ≤ (12 * K ^ 2 * H) * H := mul_le_mul_of_nonneg_left hbudget (by positivity)
      _ = _ := by ring
  have hoffAbs : U * (C * H ^ 2 / (R * Real.log x ^ (A + 15))) =
      (2 * K * C) * H ^ 2 / Real.log x ^ A := by
    rw [Real.rpow_add hlogpos, show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    unfold U
    field_simp
  let S := Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)
  let M := cofactorTypeIIBlock R
  let F := fun m => cofactorTypeIIFactor m d
  let T := fun m => quadraticEnergy S H α x (2 * x) (F m)
  let W := fun m => quadraticOffDiagonal S H α x (2 * x) (F m)
  obtain ⟨hm1, hm2⟩ := cofactor_typeII_diagonal_masses x R hxpos hlog hR hRR c d hc hd
  have hmass1 : (∑ m ∈ M, ‖c m‖ ^ 2) ≤ U := by
    convert hm1 using 1
    unfold U K
    ring
  have hmass2 : (∑ m ∈ M, ∑ n ∈ S, ‖F m n‖ ^ 2) ≤ V := by
    convert hm2 using 1
    unfold V K
    ring
  have hT0 : 0 ≤ ∑ m ∈ M, T m := Finset.sum_nonneg (fun m _ => by
    unfold T quadraticEnergy
    exact intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _))
  have hT : (∑ m ∈ M, T m) ≤ H * V + C * H ^ 2 / (R * Real.log x ^ (A + 15)) := by
    calc
      _ ≤ ∑ m ∈ M, (H * (∑ n ∈ S, ‖F m n‖ ^ 2) + W m) := Finset.sum_le_sum (fun m _ =>
        cofactor_energy_le_offDiagonal S H α x (2 * x) (F m) (by linarith) hH)
      _ = H * (∑ m ∈ M, ∑ n ∈ S, ‖F m n‖ ^ 2) + ∑ m ∈ M, W m := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hmass2 hH)
        (hoff x H ((le_max_left _ _).trans hx) hsH hHx α q a hcop hq1 hq2 happ R hRB hRU d hd)
  change quadraticEnergy S H α x (2 * x)
    (fun n => ∑ m ∈ n.divisors.filter (fun m : ℕ => R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R), c m * d (n / m)) ≤ _
  simp_rw [cofactor_typeII_reindex]
  calc
    _ ≤ (∑ m ∈ M, ‖c m‖ ^ 2) * ∑ m ∈ M, T m :=
      cofactor_typeII_cauchy S M H α x (2 * x) (by linarith) c F
    _ ≤ U * ∑ m ∈ M, T m := mul_le_mul_of_nonneg_right hmass1 hT0
    _ ≤ U * (H * V + C * H ^ 2 / (R * Real.log x ^ (A + 15))) := mul_le_mul_of_nonneg_left hT hU0
    _ ≤ _ := by
      rw [mul_add, hoffAbs]
      calc
        _ ≤ 12 * K ^ 2 * H ^ 2 / Real.log x ^ A + (2 * K * C) * H ^ 2 / Real.log x ^ A :=
          add_le_add hdiag le_rfl
        _ = _ := by ring

end LeanLab.KumchevLiu2007.BlockSplit628

/-
P0088 page 10 Lemma 3.2 and Liu and Zhan 1997 pages 381 to 383.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.TypeTwoDivisorMoments788
import LeanLab.KumchevLiu2007.Prep1122KLLemma31Cases
import LeanLab.KumchevLiu2007.SPLIT_upper_half_bilinear_reindex

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory LeanLab.HeathBrown1985
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 10 Lemma 3.2 and display 41. Group the distinct products
into phase rows and apply the second Cauchy Schwarz step and the
row bound of Liu and Zhan 1997 pages 382 and 383. -/
theorem cofactor_typeII_offDiagonal_divisor_power (p : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ x H : ℝ, x0 ≤ x →
        Real.sqrt x ≤ H → H ≤ x → ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ,
        IsCoprime a (q : ℤ) → Real.log x ^ B ≤ (q : ℝ) →
        (q : ℝ) ≤ H / Real.log x ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        ∀ R : ℝ, Real.log x ^ B ≤ R → R ≤ H / Real.sqrt x / Real.log x ^ B →
        ∀ d : ℕ → ℂ, (∀ n : ℕ, ‖d n‖ ≤ (n.divisors.card : ℝ) ^ p) →
        (∑ m ∈ cofactorTypeIIBlock R,
          quadraticOffDiagonal (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)) H α x (2 * x)
            (cofactorTypeIIFactor m d)) ≤ C * H ^ 2 / (R * Real.log x ^ A) := by
  let E : ℕ := 2 ^ (p * 2 * 2) - 1
  have hA' : 0 < 2 * A + (E : ℝ) := by linarith
  obtain ⟨B0, hB0, hrow⟩ := cofactor_typeII_rows_square628 (2 * A + (E : ℝ)) hA'
  refine ⟨B0, hB0, ?_⟩
  intro B hB
  obtain ⟨C, x0, hC, hx0, hrow⟩ := hrow B hB
  let K : ℝ := 8 * (4 : ℝ) ^ E * C
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨Real.sqrt K, max x0 (Real.exp 1), Real.sqrt_pos.2 hK, hx0.trans (le_max_left _ _), ?_⟩
  intro x H hx hsH hHx α q a hcop hqlo hqhi hα R hRlo hRhi d hd
  have hx1 : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := (Real.exp_pos _).trans_le hx1
  let L := Real.log x
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le hxpos).2 hx1
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hH : 0 ≤ H := (Real.sqrt_nonneg _).trans hsH
  have hR : 1 ≤ R := (Real.one_le_rpow hL (hB0.trans_le hB).le).trans hRlo
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL0 _
  let N := ⌊Real.sqrt (3 * x)⌋₊ + 1
  let D := Finset.Icc 1 ⌊H / (2 * Real.sqrt x * R)⌋₊
  let U := Finset.Icc 1 ⌊Real.sqrt (3 * x) / R⌋₊
  let S := ∑ m ∈ cofactorTypeIIBlock R,
    quadraticOffDiagonal (Finset.range N) H α x (2 * x) (cofactorTypeIIFactor m d)
  let M := ∑ r ∈ D, ∑ n ∈ U, ‖d (n + r) * (starRingEnd ℂ) (d n)‖ ^ 2
  let V := ∑ r ∈ D, ∑ n ∈ U, ‖cofactorTypeIIRow N x H α R r n‖ ^ 2
  have hM : M ≤ 2 * H / R ^ 2 * (4 * L) ^ E :=
    cofactor_typeII_second_divisor_mass p x H R hxpos hL hH hHx hR d hd
  have hV : V ≤ C * H ^ 3 / L ^ (2 * A + (E : ℝ)) :=
    hrow x H ((le_max_left _ _).trans hx) hsH hHx α q a hcop hqlo hqhi hα R hRlo hRhi
  have hV0 : 0 ≤ V := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hS : S ^ 2 ≤ K * (H ^ 2 / (R * L ^ A)) ^ 2 := by
    calc
      _ ≤ 4 * M * V := cofactor_typeII_rows_cauchy x H α R hxpos hH hR d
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

/-- P0088 page 10 Lemma 3.2 and display 41. Cauchy Schwarz separates
one divisor coefficient. The divisor moments and the upper bound on the
first factor absorb the diagonal. The off-diagonal proof follows
Liu and Zhan 1997 pages 382 and 383. -/
theorem cofactor_typeII_divisor_power (p : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ x H : ℝ, x0 ≤ x →
        Real.sqrt x ≤ H → H ≤ x → ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ,
        IsCoprime a (q : ℤ) → Real.log x ^ B ≤ (q : ℝ) →
        (q : ℝ) ≤ H / Real.log x ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        ∀ R : ℝ, Real.log x ^ B ≤ R → R ≤ H / Real.sqrt x / Real.log x ^ B →
        ∀ c d : ℕ → ℂ, (∀ m : ℕ, ‖c m‖ ≤ (m.divisors.card : ℝ) ^ p) →
        (∀ k : ℕ, ‖d k‖ ≤ (k.divisors.card : ℝ) ^ p) →
        quadraticEnergy (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)) H α x (2 * x)
          (fun n => ∑ m ∈ n.divisors.filter (fun m : ℕ => R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R),
            c m * d (n / m)) ≤ C * H ^ 2 / Real.log x ^ A := by
  let F : ℕ := 2 ^ (p * 2) - 1
  obtain ⟨B0, hB0, hoff⟩ := cofactor_typeII_offDiagonal_divisor_power p (A + F) (by positivity)
  refine ⟨max B0 (A + 2 * F), hB0.trans_le (le_max_left _ _), ?_⟩
  intro B hB
  obtain ⟨C, x0, hC, hx0, hoff⟩ := hoff B ((le_max_left _ _).trans hB)
  let K : ℝ := 4 ^ F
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
  have hpow : Real.log x ^ (2 * F : ℕ) * Real.log x ^ A ≤ Real.log x ^ B := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hlogpos]
    apply Real.rpow_le_rpow_of_exponent_le hlog
    have hB' := (le_max_right B0 (A + 2 * F)).trans hB
    push_cast
    linarith
  have hbudget : R * Real.sqrt x * (Real.log x ^ (2 * F : ℕ) * Real.log x ^ A) ≤ H :=
    (mul_le_mul_of_nonneg_left hpow (by positivity)).trans hcapacity
  let U : ℝ := 2 * K * R * Real.log x ^ F
  let V : ℝ := 6 * K * Real.sqrt x * Real.log x ^ F
  have hU0 : 0 ≤ U := by dsimp [U, K]; positivity
  have hdiag : U * (H * V) ≤ 12 * K ^ 2 * H ^ 2 / Real.log x ^ A := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hlogpos _)).2
    calc
      _ = (12 * K ^ 2 * H) * (R * Real.sqrt x * (Real.log x ^ (2 * F : ℕ) * Real.log x ^ A)) := by
        unfold U V
        ring
      _ ≤ (12 * K ^ 2 * H) * H := mul_le_mul_of_nonneg_left hbudget (by positivity)
      _ = _ := by ring
  have hoffAbs : U * (C * H ^ 2 / (R * Real.log x ^ (A + F))) =
      (2 * K * C) * H ^ 2 / Real.log x ^ A := by
    rw [Real.rpow_add hlogpos, Real.rpow_natCast]
    unfold U
    field_simp
  let S := Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)
  let M := cofactorTypeIIBlock R
  let g := fun m => cofactorTypeIIFactor m d
  let T := fun m => quadraticEnergy S H α x (2 * x) (g m)
  let W := fun m => quadraticOffDiagonal S H α x (2 * x) (g m)
  obtain ⟨hm1, hm2⟩ := cofactor_typeII_diagonal_divisor_masses p x R hxpos hlog hR hRR c d hc hd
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
  have hT : (∑ m ∈ M, T m) ≤ H * V + C * H ^ 2 / (R * Real.log x ^ (A + F)) := by
    calc
      _ ≤ ∑ m ∈ M, (H * (∑ n ∈ S, ‖g m n‖ ^ 2) + W m) := Finset.sum_le_sum (fun m _ =>
        cofactor_energy_le_offDiagonal S H α x (2 * x) (g m) (by linarith) hH)
      _ = H * (∑ m ∈ M, ∑ n ∈ S, ‖g m n‖ ^ 2) + ∑ m ∈ M, W m := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hmass2 hH)
        (hoff x H ((le_max_left _ _).trans hx) hsH hHx α q a hcop hq1 hq2 happ R hRB hRU d hd)
  change quadraticEnergy S H α x (2 * x)
    (fun n => ∑ m ∈ n.divisors.filter (fun m : ℕ => R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R), c m * d (n / m)) ≤ _
  simp_rw [cofactor_typeII_reindex]
  calc
    _ ≤ (∑ m ∈ M, ‖c m‖ ^ 2) * ∑ m ∈ M, T m :=
      cofactor_typeII_cauchy S M H α x (2 * x) (by linarith) c g
    _ ≤ U * ∑ m ∈ M, T m := mul_le_mul_of_nonneg_right hmass1 hT0
    _ ≤ U * (H * V + C * H ^ 2 / (R * Real.log x ^ (A + F))) := mul_le_mul_of_nonneg_left hT hU0
    _ ≤ _ := by
      rw [mul_add, hoffAbs]
      calc
        _ ≤ 12 * K ^ 2 * H ^ 2 / Real.log x ^ A + (2 * K * C) * H ^ 2 / Real.log x ^ A :=
          add_le_add hdiag le_rfl
        _ = _ := by ring

/-- P0088 page 10 Lemma 3.2 and display 41 for every positive real
divisor exponent. A natural exponent dominating the real exponent
reduces the estimate to divisor moments of finite order. -/
theorem lemma32_divisor_exponent_clean (A c : ℝ) (hA : 0 < A) (hc : 0 < c) :
    type_of% (Prep1122KLLemma31Cases.lemma32 A c hA hc) := by
  let p : ℕ := ⌈c⌉₊
  have hcp : c ≤ p := Nat.le_ceil c
  obtain ⟨B0, hB0, h⟩ := cofactor_typeII_divisor_power p A hA
  refine ⟨B0, hB0, fun B hB => ?_⟩
  obtain ⟨C, x0, hC, hx0, h⟩ := h B hB
  refine ⟨C, x0, hC, hx0, ?_⟩
  intro x y hx hy hyx α q a hcop hqlo hqhi hα am bk ham hbk M hM hMcap
  have hxpos : 0 < x := by linarith
  have hxx : x ≤ 2 * x := by linarith
  have hMpos : 0 < M := (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _).trans_le hM
  let trim (w : ℕ → ℂ) (n : ℕ) : ℂ := if n = 0 then 0 else w n
  have htrim (w : ℕ → ℂ) (hw : ∀ n, n ≠ 0 → ‖w n‖ ≤ (n.divisors.card : ℝ) ^ c) (n : ℕ) :
      ‖trim w n‖ ≤ (n.divisors.card : ℝ) ^ p := by
    by_cases hn : n = 0
    · simp [trim, hn]
    have hcard : 1 ≤ n.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩
    simp only [trim, hn, ite_false]
    rw [← Real.rpow_natCast]
    exact (hw n hn).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hcard) hcp)
  have henergy := h x y hx hy hyx α q a hcop hqlo hqhi hα M hM hMcap
    (trim am) (trim bk) (htrim am ham) (htrim bk hbk)
  unfold quadraticEnergy at henergy
  refine (le_of_eq (intervalIntegral.integral_congr fun t ht => ?_)).trans henergy
  rw [Set.uIcc_of_le hxx] at ht
  let R := (Finset.range (⌊2 * M⌋₊ + 1)).filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M)
  let N := ⌊Real.sqrt (3 * x)⌋₊
  let P (n : ℕ) : Prop := t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y
  let g (n : ℕ) : ℂ := fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  have hR (m : ℕ) : m ∈ R ↔ M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M := by
    refine ⟨fun hm => (Finset.mem_filter.mp hm).2, fun hm => Finset.mem_filter.mpr ⟨?_, hm⟩⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hm.2.le))
  have hR0 (m : ℕ) (hm : m ∈ R) : 0 < m := by
    exact_mod_cast hMpos.trans_le (hR m |>.mp hm).1
  have hP (n : ℕ) (hn : P n) : 0 < n ∧ n ≤ N := by
    have h2 : (n : ℝ) ^ 2 ≤ 3 * x := by dsimp [P] at hn; linarith only [hn.2, ht.2, hyx]
    refine ⟨?_, Nat.le_floor (Real.le_sqrt_of_sq_le h2)⟩
    by_contra! hn0
    have hnz : n = 0 := by omega
    have hlt := hn.1
    rw [hnz] at hlt
    norm_num at hlt
    linarith only [hlt, ht.1, hxpos]
  change ‖∑ m ∈ R, ∑ k ∈ (Finset.range (N + 1)).filter (fun k => P (m * k)),
      am m * bk k * g (m * k)‖ ^ 2 =
    ‖∑ n ∈ (Finset.range (N + 1)).filter P,
      (∑ m ∈ n.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
        trim am m * trim bk (n / m)) * g n‖ ^ 2
  apply congrArg (fun z : ℂ => ‖z‖ ^ (2 : ℕ))
  rw [upper_half_bilinear_reindex R N am bk g P hR0 hP]
  simp only [hR]
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd := (Finset.mem_filter.mp hm).1
  have hm0 := Nat.pos_of_mem_divisors hd
  have hquot := Nat.div_pos (Nat.divisor_le hd) hm0
  simp only [trim, ite_eq_right hm0.ne', ite_eq_right hquot.ne']

end LeanLab.KumchevLiu2007.BlockSplit628

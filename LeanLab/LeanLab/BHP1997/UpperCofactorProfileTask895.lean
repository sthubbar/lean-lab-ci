/-
P0069 pages 51 and 53, display 5.17 and the cofactor sums for h and j.
The local profile keeps the outer primes discrete.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Route1129DeletedDensitySplit
import LeanLab.PNTSieve.MertensUpper

namespace LeanLab.BHP1997.DecompC165d
open Classical DecompC165b Filter

/-- P0069 page 53. A finite family of rough cofactors with bounded
reciprocal mass has a local Buchstab profile. The condition that the
product times the level is at most Y puts the profile on the Lipschitz
side of the Buchstab cutoff throughout the right interval. -/
theorem upper_cofactor_density_of_family {ι : Type} {ε : ℝ}
    (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (f : ℝ → ℕ → ℝ) (S : ℝ → Finset ι) (d : ι → ℕ) (Z : ℝ → ι → ℕ)
    {Y₀ M : ℝ} (hY₀ : Real.exp 1 ≤ Y₀) (hM : 0 ≤ M)
    (hsize : ∀ Y : ℝ, Y₀ ≤ Y → ∀ i ∈ S Y, 2 ≤ d i ∧ 2 ≤ Z Y i ∧
      Y ^ upperC1 ε ≤ (Z Y i : ℝ) ∧ (d i : ℝ) * Z Y i ≤ Y)
    (hmass : ∀ Y : ℝ, Y₀ ≤ Y → ∑ i ∈ S Y, (d i : ℝ)⁻¹ ≤ M)
    (hrep : ∀ Y : ℝ, Y₀ ≤ Y → ∀ m : ℕ, m ≠ 0 →
      f Y m = ∑ i ∈ S Y, if d i ∣ m then upperRough (m / d i) (Z Y i : ℝ) else 0) :
    ∃ (D : ℝ → ℕ → ℝ) (K : ℝ),
      (∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ n ∈ rightInterval ε x,
        |D x m - D x n| ≤ K * |(m : ℝ) - n| / x ^ (11 / 20 + ε)) ∧
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (f (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  obtain ⟨ω, hω, hz⟩ := Task308.buchstab_model_exists
  let θ : ℝ := 11 / 20 + ε
  let φ (Y : ℝ) (i : ι) (m : ℕ) :=
    ω (Real.log ((m : ℝ) / d i) / Real.log (Z Y i : ℝ)) /
      Real.log (Z Y i : ℝ) / (d i : ℝ)
  let D (x : ℝ) (m : ℕ) :=
    if Y₀ ≤ x ^ θ then Real.log (x ^ θ) * ∑ i ∈ S (x ^ θ), φ (x ^ θ) i m else 0
  have hc1 : (1 / 9 : ℝ) ≤ upperC1 ε := by unfold upperC1; linarith
  have hlog (Y : ℝ) (hY : Y₀ ≤ Y) : 1 ≤ Real.log Y :=
    (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le (hY₀.trans hY))).mpr (hY₀.trans hY)
  have hone (Y : ℝ) (hY : Y₀ ≤ Y) : 1 ≤ Y :=
    (Real.one_le_exp (by norm_num)).trans (hY₀.trans hY)
  refine ⟨D, 81 * M, ?_, ?_⟩
  · intro x m hm n hn
    let Y := x ^ θ
    have hmY : Y ≤ (m : ℝ) := (upslack_del_mem_bounds hm).1.le
    have hnY : Y ≤ (n : ℝ) := (upslack_del_mem_bounds hn).1.le
    have hYpos : 0 < Y := lt_of_lt_of_le (by norm_num) (upslack_del_mem_bounds hm).2.2
    by_cases hY : Y₀ ≤ Y
    · have hL : 1 ≤ Real.log Y := hlog Y hY
      have hLpos : 0 < Real.log Y := zero_lt_one.trans_le hL
      change |(if Y₀ ≤ Y then Real.log Y * ∑ i ∈ S Y, φ Y i m else 0) -
        (if Y₀ ≤ Y then Real.log Y * ∑ i ∈ S Y, φ Y i n else 0)| ≤ 81 * M * |(m : ℝ) - n| / Y
      simp only [ite_eq_left hY, Finset.mul_sum, ← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ i ∈ S Y, |Real.log Y * φ Y i m - Real.log Y * φ Y i n| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ S Y, (81 * (|(m : ℝ) - n| / Y)) * (d i : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun i hi => ?_
          obtain ⟨hd, hZ, hZlo, hprod⟩ := hsize Y hY i hi
          have hdpos : 0 < (d i : ℝ) := Nat.cast_pos.mpr (by omega)
          have hZpos : 0 < (Z Y i : ℝ) := Nat.cast_pos.mpr (by omega)
          have hLZ : 0 < Real.log (Z Y i : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Z Y i by omega))
          have hLZlo : Real.log Y / 9 ≤ Real.log (Z Y i : ℝ) := by
            have h := Real.log_le_log (Real.rpow_pos_of_pos hYpos _) hZlo
            rw [Real.log_rpow hYpos] at h
            have hc := mul_le_mul_of_nonneg_right hc1 hLpos.le
            linarith
          have hscale : Real.log Y / (Real.log (Z Y i : ℝ)) ^ 2 ≤ 81 := by
            apply (div_le_iff₀ (sq_pos_of_pos hLZ)).mpr
            have hs := pow_le_pow_left₀ (show 0 ≤ Real.log Y / 9 by positivity) hLZlo 2
            nlinarith [mul_nonneg (sub_nonneg.mpr hL) hLpos.le]
          have harg (k : ℕ) (hk : Y ≤ (k : ℝ)) :
              1 ≤ Real.log ((k : ℝ) / d i) / Real.log (Z Y i : ℝ) := by
            rw [le_div_iff₀ hLZ, one_mul]
            exact Real.log_le_log hZpos ((le_div_iff₀ hdpos).mpr (by
              rw [mul_comm]; exact hprod.trans hk))
          have hlip := LowerShortC165.buchstab_lipschitz_abs hω hz (harg m hmY) (harg n hnY)
          have hdiff : |Real.log ((m : ℝ) / d i) / Real.log (Z Y i : ℝ) -
              Real.log ((n : ℝ) / d i) / Real.log (Z Y i : ℝ)| ≤
              (|(m : ℝ) - n| / Y) / Real.log (Z Y i : ℝ) := by
            rw [div_sub_div_same, abs_div, abs_of_pos hLZ,
              Real.log_div (hYpos.trans_le hmY).ne' hdpos.ne',
              Real.log_div (hYpos.trans_le hnY).ne' hdpos.ne',
              show Real.log (m : ℝ) - Real.log ↑(d i) -
                (Real.log (n : ℝ) - Real.log ↑(d i)) = Real.log (m : ℝ) - Real.log (n : ℝ) by ring]
            exact div_le_div_of_nonneg_right
              (upslack_del_abs_log_sub_le hYpos hmY hnY) hLZ.le
          let u := Real.log ((m : ℝ) / d i) / Real.log (Z Y i : ℝ)
          let v := Real.log ((n : ℝ) / d i) / Real.log (Z Y i : ℝ)
          have he : Real.log Y * φ Y i m - Real.log Y * φ Y i n =
              (Real.log Y / (Real.log (Z Y i : ℝ) * (d i : ℝ))) * (ω u - ω v) := by
            dsimp [φ, u, v]
            field_simp [hLZ.ne', hdpos.ne']
          rw [he, abs_mul, abs_of_pos (by positivity)]
          calc
            _ ≤ (Real.log Y / (Real.log (Z Y i : ℝ) * (d i : ℝ))) *
                ((|(m : ℝ) - n| / Y) / Real.log (Z Y i : ℝ)) :=
              mul_le_mul_of_nonneg_left (hlip.trans hdiff) (by positivity)
            _ = (Real.log Y / (Real.log (Z Y i : ℝ)) ^ 2) *
                (|(m : ℝ) - n| / Y) * (d i : ℝ)⁻¹ := by
              field_simp [hLZ.ne', hdpos.ne']
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hscale (by positivity)) (by positivity)
        _ = (81 * (|(m : ℝ) - n| / Y)) * ∑ i ∈ S Y, (d i : ℝ)⁻¹ := by rw [Finset.mul_sum]
        _ ≤ (81 * (|(m : ℝ) - n| / Y)) * M :=
          mul_le_mul_of_nonneg_left (hmass Y hY) (by positivity)
        _ = _ := by ring
    · change |(if Y₀ ≤ Y then Real.log Y * ∑ i ∈ S Y, φ Y i m else 0) -
        (if Y₀ ≤ Y then Real.log Y * ∑ i ∈ S Y, φ Y i n else 0)| ≤ 81 * M * |(m : ℝ) - n| / Y
      simp only [ite_eq_right hY, sub_zero, abs_zero]
      positivity
  · intro A hA
    obtain ⟨B, hB, hrough⟩ := upslack_deleted_cofactor_windows (ι := ι) hω hz hε hε8 hA
    obtain ⟨V, hV⟩ := LowerShortC165.log_rpow_lt_rpow A
    obtain ⟨X, hX⟩ := eventually_atTop.mp
      ((tendsto_rpow_atTop (show 0 < θ by dsimp [θ]; linarith)).eventually_ge_atTop
        (max Y₀ (max B V)))
    let K := (B + 14) * M
    let C := max (max X (Real.exp 2)) (2 ^ A * K)
    refine ⟨C, fun x hx t htop => ?_⟩
    let Y := x ^ θ
    have hx2 : Real.exp 2 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
    obtain ⟨hxpos, -, hloghalf⟩ := upslack_logY_bounds hε hx2
    have hlogx : 0 < Real.log x := by
      exact Real.log_pos ((Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)).trans_le hx2)
    have hXY : max Y₀ (max B V) ≤ Y :=
      hX x (((le_max_left _ _).trans (le_max_left _ _)).trans hx)
    have hY : Y₀ ≤ Y := (le_max_left _ _).trans hXY
    have hY1 := hone Y hY
    have hYpos : 0 < Y := zero_lt_one.trans_le hY1
    have hLpos : 0 < Real.log Y := zero_lt_one.trans_le (hlog Y hY)
    have hsave : Real.log Y ^ (-A) ≤ 2 ^ A * Real.log x ^ (-A) := by
      calc
        _ ≤ (Real.log x / 2) ^ (-A) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hloghalf (by linarith)
        _ = _ := by
          rw [Real.div_rpow hlogx.le (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv, inv_inv]
          ring
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hC : 0 ≤ C := (Real.exp_pos 2).le.trans ((le_max_right _ _).trans (le_max_left _ _))
    by_cases ht : Y ≤ t
    · have hls : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) =
          Finset.Ioc ⌊Y⌋₊ ⌊t⌋₊ := by
        ext m
        simp only [Finset.mem_filter, rightInterval, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨hm, _⟩, hmt⟩
          exact ⟨hm, Nat.le_floor hmt⟩
        · rintro ⟨hm, hmt⟩
          exact ⟨⟨hm, hmt.trans (Nat.floor_mono htop)⟩, (Nat.le_floor_iff (hYpos.le.trans ht)).mp hmt⟩
      have hD (m : ℕ) : D x m / Real.log Y = ∑ i ∈ S Y, φ Y i m := by
        change (if Y₀ ≤ Y then Real.log Y * ∑ i ∈ S Y, φ Y i m else 0) / Real.log Y = _
        rw [ite_eq_left hY]
        field_simp [hLpos.ne']
      have hdata : ∀ i ∈ S Y, 2 ≤ d i ∧ (d i : ℝ) ≤ Y ∧ Y ^ upperC1 ε ≤ (Z Y i : ℝ) := by
        intro i hi
        obtain ⟨hd, hZ, hZlo, hprod⟩ := hsize Y hY i hi
        have hZ₁ : (1 : ℝ) ≤ Z Y i := by exact_mod_cast (show 1 ≤ Z Y i by omega)
        exact ⟨hd, (le_mul_of_one_le_right (Nat.cast_nonneg _) hZ₁).trans hprod, hZlo⟩
      let N := ⌊Y⌋₊
      let U := ⌊t⌋₊
      let r (i : ι) (n : ℕ) := upperRough n (Z Y i : ℝ)
      let w (i : ι) (n : ℕ) := ω (Real.log (n : ℝ) / Real.log (Z Y i : ℝ)) / Real.log (Z Y i : ℝ)
      have h1 := hrough Y (((le_max_left _ _).trans (le_max_right _ _)).trans hXY)
        (S Y) d (Z Y) hdata t ht htop
      simp only [Nat.floor_div_natCast, Finset.sum_sub_distrib] at h1
      change |(∑ i ∈ S Y, ∑ n ∈ Finset.Ioc (N / d i) (U / d i), r i n) -
        (∑ i ∈ S Y, ∑ n ∈ Finset.Ioc (N / d i) (U / d i), w i n)| ≤ _ at h1
      have h1' := h1.trans (mul_le_mul_of_nonneg_left (hmass Y hY) (by positivity))
      have h2 : |∑ i ∈ S Y, ((∑ n ∈ Finset.Ioc (N / d i) (U / d i), w i n) -
          ∑ m ∈ Finset.Ioc N U, φ Y i m)| ≤ 14 * Y * Real.log Y ^ (-A) * M := by
        have hU : (U : ℝ) ≤ 2 * Y := (Nat.floor_le (hYpos.le.trans ht)).trans htop
        calc
          _ ≤ ∑ i ∈ S Y, |(∑ n ∈ Finset.Ioc (N / d i) (U / d i), w i n) -
              ∑ m ∈ Finset.Ioc N U, φ Y i m| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ S Y, (14 * Y * Real.log Y ^ (-A)) * (d i : ℝ)⁻¹ := by
            refine Finset.sum_le_sum fun i hi => ?_
            obtain ⟨hd, hZ, hZlo, _⟩ := hsize Y hY i hi
            have hZpow : Real.log Y ^ A ≤ (Z Y i : ℝ) :=
              (hV Y (((le_max_right _ _).trans (le_max_right _ _)).trans hXY)).le.trans
                ((Real.rpow_le_rpow_of_exponent_le hY1 (by linarith [hc1])).trans hZlo)
            have hinv : (Z Y i : ℝ)⁻¹ ≤ Real.log Y ^ (-A) := by
              rw [Real.rpow_neg hLpos.le]
              exact inv_anti₀ (Real.rpow_pos_of_pos hLpos _) hZpow
            calc
              _ ≤ 7 * (U : ℝ) / ((d i : ℝ) * (Z Y i : ℝ)) :=
                LowerShortC165.four_cofactor_block hω hz (by omega) hZ N U
              _ = (7 * (U : ℝ) * (Z Y i : ℝ)⁻¹) * (d i : ℝ)⁻¹ := by
                rw [div_eq_mul_inv, mul_inv_rev]
                ring
              _ ≤ _ := mul_le_mul_of_nonneg_right
                (mul_le_mul (by linarith) hinv (inv_nonneg.mpr (Nat.cast_nonneg _)) (by positivity))
                (by positivity)
          _ ≤ _ := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (hmass Y hY) (by positivity)
      have h3 : |∑ i ∈ S Y, ((∑ n ∈ Finset.Ioc (N / d i) (U / d i), r i n) -
          ∑ m ∈ Finset.Ioc N U, φ Y i m)| ≤ K * Y * Real.log Y ^ (-A) := by
        rw [Finset.sum_sub_distrib] at h2 ⊢
        calc
          _ ≤ _ := abs_sub_le _ (∑ i ∈ S Y, ∑ n ∈ Finset.Ioc (N / d i) (U / d i), w i n) _
          _ ≤ _ := add_le_add h1' h2
          _ = _ := by dsimp [K]; ring
      have hs := LowerShortC165.four_density_swap_combine (S Y) d
        (fun i hi => (show 1 ≤ d i by have := (hdata i hi).1; omega))
        r (φ Y) (fun m => ∑ i ∈ S Y, φ Y i m) N U 0 _ le_rfl h3
        (fun m _ => by simp)
      simp only [mul_zero, add_zero] at hs
      rw [hls]
      change |∑ m ∈ Finset.Ioc N U, (f Y m - D x m / Real.log Y)| ≤ C * Y * Real.log x ^ (-A)
      simp only [hD]
      have heq : (∑ m ∈ Finset.Ioc N U, (f Y m - ∑ i ∈ S Y, φ Y i m)) =
          ∑ m ∈ Finset.Ioc N U, ((∑ i ∈ S Y, if d i ∣ m then r i (m / d i) else 0) -
            ∑ i ∈ S Y, φ Y i m) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm0 : m ≠ 0 := by have := (Finset.mem_Ioc.mp hm).1; omega
        rw [hrep Y hY m hm0]
      change |∑ m ∈ Finset.Ioc N U, (f Y m - ∑ i ∈ S Y, φ Y i m)| ≤
        C * Y * Real.log x ^ (-A)
      rw [heq]
      calc
        _ ≤ K * Y * Real.log Y ^ (-A) := hs
        _ ≤ (2 ^ A * K) * Y * Real.log x ^ (-A) := by
          calc
            _ ≤ K * Y * (2 ^ A * Real.log x ^ (-A)) :=
              mul_le_mul_of_nonneg_left hsave (by positivity)
            _ = _ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hYpos.le)
          (Real.rpow_nonneg hlogx.le _)
    · have hempty : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        exact fun m hm hmt => ht ((upslack_del_mem_bounds hm).1.le.trans hmt)
      rw [hempty, Finset.sum_empty, abs_zero]
      positivity

/-- P0069 pages 47 and 53. The reciprocal mass of primes between
Y to the power c1 and Y is bounded uniformly for Y at least 32. -/
theorem upper_cofactor_prime_mass {ε Y : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) (hY : 32 ≤ Y)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) ≤ Y) :
    ∑ p ∈ S, (p : ℝ)⁻¹ ≤ 72 := by
  have hYpos : 0 < Y := by linarith
  have hL : 1 ≤ Real.log Y := (Real.le_log_iff_exp_le hYpos).mpr
    (Real.exp_one_lt_d9.le.trans (by linarith))
  have hL9 : 0 < Real.log Y / 9 := by linarith
  have hc1 : (1 / 9 : ℝ) ≤ upperC1 ε := by unfold upperC1; linarith
  let N := ⌊Y⌋₊
  have hN : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hSsub : S ⊆ Nat.primesLE N := by
    intro p hp
    obtain ⟨hp, _, hpY⟩ := hS p hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hpY, hp⟩
  calc
    _ = (∑ p ∈ S, (Real.log Y / 9) * (p : ℝ)⁻¹) / (Real.log Y / 9) := by
      rw [← Finset.mul_sum]
      field_simp
    _ ≤ (∑ p ∈ S, Real.log (p : ℝ) / p) / (Real.log Y / 9) := by
      apply div_le_div_of_nonneg_right _ hL9.le
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨-, hpLo, -⟩ := hS p hp
      have hpLog := Real.log_le_log (Real.rpow_pos_of_pos hYpos _) hpLo
      rw [Real.log_rpow hYpos] at hpLog
      have hprod := mul_le_mul_of_nonneg_right hc1 (show 0 ≤ Real.log Y by linarith)
      rw [div_eq_mul_inv (Real.log (p : ℝ))]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ LeanLab.PNTSieve.Mertens.C N / (Real.log Y / 9) := by
      rw [LeanLab.PNTSieve.Mertens.C_eq]
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum_of_subset_of_nonneg hSsub fun p hp _ =>
          div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le))
            (Nat.cast_nonneg _)) hL9.le
    _ ≤ 72 := by
      have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hlogN := Real.log_le_log (zero_lt_one.trans_le hNreal) (Nat.floor_le hYpos.le)
      apply (div_le_iff₀ hL9).mpr
      linarith [LeanLab.PNTSieve.Mertens.C_le N hN]

/-- P0069 pages 47 and 53. At scale at least 32, an outer product of
size at most Y to the power three fifths stays below Y after
multiplication by the integer roughness cutoff. -/
theorem upper_cofactor_rounded_level {ε Y : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8)
    (hc : upperC1 ε ≤ 1 / 5) (hY : 32 ≤ Y) {d : ℕ} (hd : (d : ℝ) ≤ Y ^ (3 / 5 : ℝ)) :
    2 ≤ ⌈Y ^ upperC1 ε⌉₊ ∧ Y ^ upperC1 ε ≤ (⌈Y ^ upperC1 ε⌉₊ : ℝ) ∧
      (d : ℝ) * (⌈Y ^ upperC1 ε⌉₊ : ℝ) ≤ Y := by
  have hYpos : 0 < Y := by linarith
  have hY1 : 1 < Y := by linarith
  have hcp : 0 < upperC1 ε := by unfold upperC1; linarith
  have hbase : 1 < Y ^ upperC1 ε := Real.one_lt_rpow hY1 hcp
  have hceil : Y ^ upperC1 ε ≤ (⌈Y ^ upperC1 ε⌉₊ : ℝ) := Nat.le_ceil _
  have hZ : (1 : ℝ) < (⌈Y ^ upperC1 ε⌉₊ : ℝ) := hbase.trans_le hceil
  refine ⟨by exact_mod_cast hZ, hceil, ?_⟩
  have hYpow : 2 ≤ Y ^ (1 / 5 : ℝ) := by
    calc
      2 = ((2 : ℝ) ^ (5 : ℝ)) ^ (1 / 5 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity)
        (by rw [show (2 : ℝ) ^ (5 : ℝ) = 32 by norm_num]; exact hY) (by norm_num)
  have hround : (⌈Y ^ upperC1 ε⌉₊ : ℝ) ≤ 2 * Y ^ (1 / 5 : ℝ) := by
    have hcut := Real.rpow_le_rpow_of_exponent_le hY1.le hc
    have hgap := Nat.ceil_lt_add_one (Real.rpow_nonneg hYpos.le (upperC1 ε))
    linarith
  calc
    _ ≤ Y ^ (3 / 5 : ℝ) * (2 * Y ^ (1 / 5 : ℝ)) :=
      mul_le_mul hd hround (Nat.cast_nonneg _) (by positivity)
    _ = 2 * Y ^ (4 / 5 : ℝ) := by
      rw [← mul_left_comm, ← Real.rpow_add hYpos]
      norm_num
    _ ≤ Y ^ (1 / 5 : ℝ) * Y ^ (4 / 5 : ℝ) := mul_le_mul_of_nonneg_right hYpow (by positivity)
    _ = Y := by rw [← Real.rpow_add hYpos]; norm_num

end LeanLab.BHP1997.DecompC165d

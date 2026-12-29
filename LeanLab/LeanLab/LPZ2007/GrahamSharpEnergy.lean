import LeanLab.LPZ2007.GrahamSharpMoebius
import LeanLab.LPZ2007.GrahamSmallProduct

/-!
The reciprocal form and the sharp cutoff energy below the square root.
AI wrote this Lean code. Goldbach is open.
-/

open Finset
open scoped ArithmeticFunction.Moebius

namespace LeanLab.LPZ2007.SplitDensity837

/-- A sharp coprime reciprocal Möbius estimate for the reciprocal least
common multiple form. This follows from Graham 1978 display 10 by a
finite difference at nearby logarithmic cutoffs. -/
theorem graham_coprime_moebius_reciprocal_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ q : ℕ, q ≠ 0 → ∀ X : ℝ, 1 ≤ X →
      |∑ n ∈ (Icc 1 ⌊X⌋₊).filter (fun n => n.Coprime q), (μ n : ℝ) / n| ≤
        A * (∑ d ∈ q.divisors, (Real.sqrt (d : ℝ))⁻¹) / Real.log (2 * X) := by
  obtain ⟨C, hC, hbase⟩ := graham_coprime_moebius_log_power_error 2 (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A := 4 * C * (1 + (Real.log 2)⁻¹) + 3
  refine ⟨A, by dsimp [A]; positivity, ?_⟩
  intro q hq X hX
  let V := ∑ d ∈ q.divisors, (Real.sqrt (d : ℝ))⁻¹
  have hV : 1 ≤ V := by
    have h1 : 1 ∈ q.divisors := Nat.mem_divisors.mpr ⟨one_dvd q, hq⟩
    have h := single_le_sum (f := fun d : ℕ => (Real.sqrt (d : ℝ))⁻¹)
      (fun _ _ => by positivity) h1
    simpa [V] using h
  have hXP : 0 < X := by linarith
  let L := Real.log (2 * X)
  have hL₂ : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
  have hL : 0 < L := hlog2.trans_le hL₂
  let δ := (1 + L)⁻¹
  have hδ : 0 < δ := inv_pos.mpr (by linarith)
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hδL : δ ≤ L⁻¹ := inv_anti₀ hL (by linarith)
  let Y := X * (1 + δ)
  have hXY : X < Y := by dsimp [Y]; nlinarith [mul_pos hXP hδ]
  have hYP : 0 < Y := hXP.trans hXY
  have hLdiff : δ / 2 ≤ Real.log (Y / X) := by
    have heq : Y / X = 1 + δ := by dsimp [Y]; field_simp
    rw [heq]
    refine (show δ / 2 ≤ 1 - (1 + δ)⁻¹ from ?_).trans
      (Real.one_sub_inv_le_log_of_pos (by positivity))
    rw [show 1 - (1 + δ)⁻¹ = δ / (1 + δ) by field_simp; ring]
    exact div_le_div_of_nonneg_left hδ.le (by positivity) (by linarith)
  have ha (n : ℕ) (_hn : 1 ≤ n) : |(if n.Coprime q then (μ n : ℝ) / n else 0)| ≤ (n : ℝ)⁻¹ := by
    split_ifs
    · rw [abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), div_eq_mul_inv]
      apply mul_le_of_le_one_left (by positivity)
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
    · simp only [abs_zero]
      positivity
  have hb (Z : ℝ) (hZ : 1 ≤ Z) :
      |(∑ n ∈ Icc 1 ⌊Z⌋₊, (if n.Coprime q then (μ n : ℝ) / n else 0) *
          Real.log (Z / n)) - (q : ℝ) / q.totient| ≤ C * V / Real.log (2 * Z) ^ 2 := by
    simp_rw [ite_mul, zero_mul, ← sum_filter]
    simpa [V, Real.rpow_natCast] using hbase q hq Z hZ
  have hYlog : L ≤ Real.log (2 * Y) :=
    Real.log_le_log (by positivity) (by linarith)
  have hYbound := (hb Y (by linarith)).trans
    (show C * V / Real.log (2 * Y) ^ 2 ≤ C * V / L ^ 2 from by gcongr)
  have hdiff := graham_sharp_sum_of_log_cutoff_diff ha hX hXY (hb X hX) hYbound
  rw [← sum_filter] at hdiff
  have hfirst : (C * V / L ^ 2 + C * V / L ^ 2) / Real.log (Y / X) ≤
      (4 * C * (1 + (Real.log 2)⁻¹)) * V / L := by
    calc
      _ ≤ (C * V / L ^ 2 + C * V / L ^ 2) / (δ / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hLdiff
      _ = (4 * C * (1 + L⁻¹)) * V / L := by
        dsimp only [δ]
        have hp : 0 < 1 + L := by linarith
        field_simp
        ring
      _ ≤ _ := by gcongr
  have hsecond : (Y - X + 1) / X ≤ 3 * V / L := by
    have hLL : L ≤ 2 * X := (Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * X)).trans (by linarith)
    have hi : X⁻¹ ≤ 2 / L := (inv_le_iff_one_le_mul₀ hXP).mpr (by
      rw [div_mul_eq_mul_div, le_div_iff₀ hL, one_mul]
      exact hLL)
    calc
      _ = δ + X⁻¹ := by dsimp [Y]; field_simp; ring
      _ ≤ L⁻¹ + 2 / L := add_le_add hδL hi
      _ = 3 / L := by ring
      _ ≤ _ := by gcongr; linarith
  exact hdiff.trans ((add_le_add hfirst hsecond).trans_eq (by dsimp [A]; ring))

/-- The sharp reciprocal Möbius sum over multiples separates the
common divisor and a coprime sharp sum. -/
theorem graham_sharp_reciprocal_multiples {r t : ℕ} (hr : 0 < r) :
    (∑ d ∈ (Icc 1 t).filter (fun d => r ∣ d), (μ d : ℝ) / d) =
      ((μ r : ℝ) / r) *
        ∑ j ∈ (Icc 1 (t / r)).filter (fun j => j.Coprime r), (μ j : ℝ) / j := by
  calc
    _ = ∑ j ∈ Icc 1 (t / r), (μ (r * j) : ℝ) / (r * j : ℕ) := by
      refine sum_nbij' (fun d => d / r) (fun j => r * j) ?_ ?_ ?_ ?_ ?_
      · intro d hd
        obtain ⟨hdI, hdr⟩ := mem_filter.mp hd
        have hdpos := (mem_Icc.mp hdI).1
        exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hdpos hdr) hr,
          Nat.div_le_div_right (mem_Icc.mp hdI).2⟩
      · intro j hj
        obtain ⟨hj₀, hjm⟩ := mem_Icc.mp hj
        have hu := (Nat.le_div_iff_mul_le hr).mp hjm
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hr hj₀, by simpa [Nat.mul_comm] using hu⟩,
          dvd_mul_right _ _⟩
      · intro d hd
        rw [Nat.mul_comm, Nat.div_mul_cancel (mem_filter.mp hd).2]
      · intro j _
        exact Nat.mul_div_cancel_left _ hr
      · intro d hd
        rw [Nat.mul_comm, Nat.div_mul_cancel (mem_filter.mp hd).2]
    _ = _ := by
      rw [mul_sum, sum_filter]
      refine sum_congr rfl fun j _ => ?_
      by_cases hc : j.Coprime r
      · rw [ite_eq_left hc, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc.symm,
          Int.cast_mul, Nat.cast_mul, mul_div_mul_comm]
      · have hz : μ (r * j) = 0 :=
          ArithmeticFunction.moebius_eq_zero_of_not_squarefree
            (fun h => hc (Nat.coprime_of_squarefree_mul h).symm)
        simp [hc, hz]

/-- The sharp reciprocal least common multiple form is uniformly bounded.
Compare Dress, Iwaniec and Tenenbaum 1983, page 53, theorem on the
reciprocal least common multiple sum. -/
theorem graham_sharp_reciprocal_lcm_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ,
      (∑ d ∈ Icc 1 t, ∑ e ∈ Icc 1 t, (μ d : ℝ) * (μ e : ℝ) / (d.lcm e : ℕ)) ≤ C := by
  obtain ⟨A, hA, hsharp⟩ := graham_coprime_moebius_reciprocal_bound
  let V (r : ℕ) := ∑ d ∈ r.divisors, (Real.sqrt (d : ℝ))⁻¹
  let P := (∑' n : ℕ, (n : ℝ) ^ (-(1 / 2 : ℝ) - 1)) ^ 3
  have hP : 0 ≤ P := pow_nonneg (tsum_nonneg fun _ => by positivity) _
  let D := (2 * P / Real.log 2 ^ 2) * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ)⁻¹ ^ 2
  have hD : 0 ≤ D := mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
  refine ⟨A ^ 2 * D, mul_nonneg (sq_nonneg _) hD, ?_⟩
  intro t
  by_cases hzero : t = 0
  · simp [hzero, mul_nonneg (sq_nonneg A) hD]
  have ht : (1 : ℝ) ≤ t := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hzero
  rw [reciprocal_lcm_bilinear_eq_totient, min_self]
  have hpoint (r : ℕ) (hr : r ∈ Icc 1 t) :
      (r.totient : ℝ) * (∑ d ∈ (Icc 1 t).filter (fun d => r ∣ d), (μ d : ℝ) / d) *
          (∑ d ∈ (Icc 1 t).filter (fun d => r ∣ d), (μ d : ℝ) / d) ≤
        A ^ 2 * (V r ^ 2 / ((r : ℝ) * Real.log (2 * (t : ℝ) / r) ^ 2)) := by
    obtain ⟨hr₁, hrt⟩ := mem_Icc.mp hr
    have hrP : (0 : ℝ) < r := by exact_mod_cast hr₁
    let Y := (t : ℝ) / r
    have hY : 1 ≤ Y := (le_div_iff₀ hrP).mpr (by simpa using (show (r : ℝ) ≤ t by exact_mod_cast hrt))
    let F := ∑ j ∈ (Icc 1 (t / r)).filter (fun j => j.Coprime r), (μ j : ℝ) / j
    have hF : |F| ≤ A * V r / Real.log (2 * Y) := by
      have hh := hsharp r (Nat.ne_of_gt hr₁) Y hY
      simpa [F, V, Y, Nat.floor_div_natCast, Nat.floor_natCast] using hh
    have hF₂ : F ^ 2 ≤ (A * V r / Real.log (2 * Y)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hF 2
    have hμ : |(μ r : ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := r))
    have hμ₂ : (μ r : ℝ) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      simpa using (pow_le_pow_left₀ (abs_nonneg _) hμ 2)
    have hφ : (r.totient : ℝ) ≤ r := by exact_mod_cast Nat.totient_le r
    have hcoef : (r.totient : ℝ) * (((μ r : ℝ) / r) ^ 2) ≤ (r : ℝ)⁻¹ := by
      rw [div_pow]
      calc
        _ ≤ (r : ℝ) * (1 / (r : ℝ) ^ 2) := by gcongr
        _ = _ := by field_simp
    rw [graham_sharp_reciprocal_multiples hr₁]
    change (r.totient : ℝ) * (((μ r : ℝ) / r) * F) * (((μ r : ℝ) / r) * F) ≤ _
    calc
      _ = ((r.totient : ℝ) * ((μ r : ℝ) / r) ^ 2) * F ^ 2 := by ring
      _ ≤ (r : ℝ)⁻¹ * (A * V r / Real.log (2 * Y)) ^ 2 := by gcongr
      _ = _ := by dsimp [Y]; rw [mul_div_assoc]; ring
  have hpartial (m : ℕ) : (∑ n ∈ Icc 1 m, V n ^ 2) ≤ P * m := by
    have h := graham_divisor_power_second_moment (a := -(1 / 2 : ℝ)) (by norm_num) m
    have hs : Icc 1 m = Ioc 0 m := by
      ext n
      simp only [mem_Icc, mem_Ioc]
      omega
    rw [hs, mul_comm]
    simpa only [V, Real.sqrt_eq_rpow, ← Real.rpow_neg (Nat.cast_nonneg _), neg_div] using h
  have hdyadic := graham_dyadic_log_weight (f := fun r => V r ^ 2) hP
    (fun _ => sq_nonneg _) hpartial ht
  rw [Nat.floor_natCast] at hdyadic
  calc
    _ ≤ ∑ r ∈ Icc 1 t, A ^ 2 * (V r ^ 2 / ((r : ℝ) * Real.log (2 * (t : ℝ) / r) ^ 2)) :=
      sum_le_sum hpoint
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hdyadic (sq_nonneg _)

/-- The uniform sharp cutoff energy bound in the range where the cutoff
squared is at most the sample size. Dress, Iwaniec and Tenenbaum 1983,
pages 53 to 54, reciprocal least common multiple reduction. -/
theorem graham_sharp_energy_below_sqrt :
    ∃ C : ℝ, 0 < C ∧ ∀ t m : ℕ, t ^ 2 ≤ m →
      (∑ n ∈ Icc 2 m, (∑ d ∈ n.divisors.filter (fun d => d ≤ t), (μ d : ℝ)) ^ 2) ≤ C * (m : ℝ) := by
  obtain ⟨B, hB, hmain⟩ := graham_sharp_reciprocal_lcm_bound
  exact ⟨B + 1, by positivity, fun t _ htm => moebius_energy_of_reciprocal_lcm_bound htm (hmain t)⟩

end LeanLab.LPZ2007.SplitDensity837

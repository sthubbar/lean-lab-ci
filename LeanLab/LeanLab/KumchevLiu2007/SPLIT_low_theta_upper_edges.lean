/-
Kumchev and Liu 2007, P0088. The two low theta2 Lemma 3.4 LEAFs that carry
the upper edge of the t range, Task768g.leaf_upper_half_low_theta and
Task768h.leaf_prime_cofactor_dyadic_low_theta, split as
BlockSplit628.block_rough_upper_half_with_edge and
block_prime_cofactor_dyadic_with_edge split them: the core Lemma 3.4 range
up to Y - H, a LEAF each, and the terminal interval from Y - H to Y, bounded
trivially by BlockRoughEdge628.square_energy_with_upper_edge once the block
is longer than the square root of Y.

No paper error is claimed. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Block628
import LeanLab.KumchevLiu2007.CofactorWrittenEnergy874
import LeanLab.KumchevLiu2007.PrimeShortIntervalCharacter_Leaves

namespace LeanLab.KumchevLiu2007.Task768i

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d Eq33RouteD BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

private theorem low_theta_margins (K B ε η : ℝ) (hK : 0 ≤ K) (hB : 1 ≤ B)
    (hε : 0 < ε) (hε' : ε ≤ 5 / 6) (hη : 0 < η) :
    ∀ᶠ X : ℝ in Filter.atTop,
      3 ≤ X ∧ 4 ≤ Real.log X ∧ 1 ≤ windowY X ε ∧ windowY X ε ≤ X ∧
      ∀ H : ℝ, windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        Real.sqrt (windowY X ε) * Real.log X ^ K ≤ H ∧
        Real.sqrt (windowY X ε) * windowY X ε ^ (1 / 6 + min ε (η / 2) / 2) *
          Real.log X ^ (2 * B) ≤ H ∧ H ≤ windowY X ε / 4 := by
  let θ : ℝ := 7 / 12 + ε / 2
  let δ : ℝ := min ε (η / 2)
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  have hδ : δ ≤ η / 2 := min_le_right _ _
  have hKmargin : 0 < θ * (1 / 6 + η) := by positivity
  have hZmargin : 0 < θ * (η - δ / 2) := mul_pos hθ (by linarith)
  filter_upwards [Filter.eventually_ge_atTop (Real.exp 4),
    psc_eventually_logpow_le (θ * (1 / 6 + η)) (K + 4 * B) 1 hKmargin,
    psc_eventually_logpow_le (θ * (η - δ / 2)) (6 * B) 1 hZmargin]
      with X hx hk hz
  have hX0 : 0 < X := (Real.exp_pos _).trans_le hx
  have hX3 : 3 ≤ X := by linarith [Real.add_one_le_exp (4 : ℝ)]
  let L := Real.log X
  let Y := windowY X ε
  have hL : 4 ≤ L := (Real.le_log_iff_exp_le hX0).mpr hx
  have hL0 : 0 < L := by linarith
  have hY1 : 1 ≤ Y := Real.one_le_rpow (by linarith) hθ.le
  have hYX : Y ≤ X := by
    change X ^ θ ≤ X
    calc
      X ^ θ ≤ X ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp only [θ]; linarith)
      _ = X := Real.rpow_one _
  refine ⟨hX3, hL, hY1, hYX, ?_⟩
  intro H hlow hhigh
  have hLp : 0 < L ^ (4 * B) := Real.rpow_pos_of_pos hL0 _
  have hpow : (L ^ B) ^ (-4 : ℤ) = (L ^ (4 * B))⁻¹ := by
    rw [← Real.rpow_mul_intCast hL0.le, show B * ((-4 : ℤ) : ℝ) = -(4 * B) by norm_num; ring,
      Real.rpow_neg hL0.le]
  rw [hpow, ← div_eq_mul_inv] at hlow hhigh
  have hbase : X ^ (θ * (2 / 3 + η)) ≤ H * L ^ (4 * B) := by
    have h := (div_le_iff₀ hLp).mp hlow
    rw [show windowY X ε = X ^ θ from rfl, ← Real.rpow_mul hX0.le] at h
    exact h
  have hroot : Real.sqrt Y = X ^ (θ / 2) := by
    rw [Real.sqrt_eq_rpow, show Y = X ^ θ from rfl, ← Real.rpow_mul hX0.le, mul_one_div]
  have hcut : Y ^ (1 / 6 + min ε (η / 2) / 2) = X ^ (θ * (1 / 6 + δ / 2)) := by
    rw [show Y = X ^ θ from rfl, ← Real.rpow_mul hX0.le]
  have hK' : L ^ (K + 4 * B) ≤ X ^ (θ * (1 / 6 + η)) := by simpa only [one_mul] using hk
  have hZ' : L ^ (6 * B) ≤ X ^ (θ * (η - δ / 2)) := by simpa only [one_mul] using hz
  refine ⟨?_, ?_, ?_⟩
  · apply le_of_mul_le_mul_right _ hLp
    calc
      _ = X ^ (θ / 2) * L ^ (K + 4 * B) := by rw [hroot, mul_assoc, ← Real.rpow_add hL0]
      _ ≤ X ^ (θ / 2) * X ^ (θ * (1 / 6 + η)) :=
        mul_le_mul_of_nonneg_left hK' (by positivity)
      _ = X ^ (θ * (2 / 3 + η)) := by rw [← Real.rpow_add hX0]; congr 1; ring
      _ ≤ _ := hbase
  · apply le_of_mul_le_mul_right _ hLp
    calc
      _ = X ^ (θ * (2 / 3 + δ / 2)) * L ^ (6 * B) := by
        rw [hroot, hcut, ← Real.rpow_add hX0, mul_assoc, ← Real.rpow_add hL0]
        congr 2 <;> ring
      _ ≤ X ^ (θ * (2 / 3 + δ / 2)) * X ^ (θ * (η - δ / 2)) :=
        mul_le_mul_of_nonneg_left hZ' (by positivity)
      _ = X ^ (θ * (2 / 3 + η)) := by rw [← Real.rpow_add hX0]; congr 1; ring
      _ ≤ _ := hbase
  · exact hhigh.trans (div_le_div_of_nonneg_left (by linarith) (by norm_num)
      (calc 4 ≤ L := hL
            _ = L ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ L ^ (4 * B) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)))

/-- LEAF: P0088 page 11 Lemma 3.4 on page 15 for lambda0', t from Y/2 to Y - H, low theta2 slice. Class HARD.
CITED. z from 2 to z1 = Y ^ (1/6 + delta/2), delta the smaller of eps and
eta/2. Same body as BlockSplit628.block_rough_upper_half on the low slice. -/
theorem leaf_upper_half_core_low_theta (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + min ε (η / 2) / 2) →
        (∫ t in windowY X ε / 2..(windowY X ε - H),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            roughWeight z m *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B1, hB1, h⟩ := Prep1122KLRoughLemma34.lemma34_unit A hA
  refine ⟨max B1 1, by positivity, fun B hB ε hε hε' η hη => ?_⟩
  obtain ⟨C, x0, hC, hx0, hk⟩ := h B ((le_max_left _ _).trans hB)
  let θ : ℝ := 7 / 12 + ε / 2
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  have hBpos : 1 ≤ B := (le_max_right _ _).trans hB
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp
    ((low_theta_margins 0 B ε η (by norm_num) hBpos hε hε' hη).and
      ((tendsto_rpow_atTop hθ).eventually_ge_atTop (2 * x0)))
  refine ⟨C * (4 : ℝ) ^ A, max R 2, by positivity, le_max_right _ _, ?_⟩
  intro X H hX hlo _ hhi α q a hcop hqlo hqhi happ z hz2 hz
  let Y := windowY X ε
  let x := Y / 2
  let L := Real.log X
  let l := Real.log x
  let Z := Y ^ (1 / 6 + min ε (η / 2) / 2)
  obtain ⟨⟨hX3, hL4, hY1, hYX, hh⟩, hYx0⟩ := hR X ((le_max_left _ _).trans hX)
  obtain ⟨hroot, hcut, hH⟩ := hh H hlo hhi
  have hX0 : 0 < X := by linarith
  have hL : 0 < L := by linarith
  have hx : x0 ≤ x := by change 2 * x0 ≤ Y at hYx0; dsimp only [x]; linarith
  have hx0' : 0 < x := by linarith
  have hl : 0 < l := Real.log_pos (by linarith)
  have hlL : l ≤ L := Real.log_le_log hx0' (by dsimp only [x]; linarith)
  have hlower : L / 4 ≤ l := by
    have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_iff_le_exp (by norm_num : 0 < (2 : ℝ))).mpr
      (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have he : l = θ * L - Real.log 2 := by
      change Real.log (X ^ θ / 2) = _
      rw [Real.log_div (Real.rpow_pos_of_pos hX0 _).ne' (by norm_num), Real.log_rpow hX0]
    rw [he]
    have hθlo : (7 / 12 : ℝ) ≤ θ := by dsimp [θ]; linarith
    nlinarith [mul_le_mul_of_nonneg_right hθlo hL.le]
  have hP : 0 < L ^ B := Real.rpow_pos_of_pos hL _
  have hp : 0 < l ^ B := Real.rpow_pos_of_pos hl _
  have hpL : l ^ B ≤ L ^ B := Real.rpow_le_rpow hl.le hlL (by linarith)
  have hq0 : 0 < q := by exact_mod_cast hP.trans hqlo
  have hHroot : Real.sqrt Y ≤ H := by simpa only [Real.rpow_zero, mul_one] using hroot
  have hHx : H ≤ x := by dsimp only [x]; linarith
  have hH0 : 0 ≤ H := (Real.sqrt_nonneg _).trans hHroot
  have hqhi' : (q : ℝ) ≤ H / l ^ B :=
    hqhi.trans (div_le_div_of_nonneg_left hH0 hp hpL)
  have hzcut : z ≤ H / Real.sqrt x / l ^ (2 * B) := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hl _)).mpr
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hx0')).mpr
    have hpos : 0 ≤ z := by linarith
    have hz' : z ≤ Z := hz
    have hZ0 : 0 ≤ Z := hpos.trans hz'
    have ha := mul_le_mul hz' (Real.rpow_le_rpow hl.le hlL (by linarith : 0 ≤ 2 * B))
      (Real.rpow_nonneg hl.le _) hZ0
    have hsqrt : Real.sqrt x ≤ Real.sqrt Y :=
      Real.sqrt_le_sqrt (by dsimp only [x]; linarith)
    calc
      _ ≤ Z * L ^ (2 * B) * Real.sqrt Y := mul_le_mul ha hsqrt (Real.sqrt_nonneg _) (by positivity)
      _ = Real.sqrt Y * Z * L ^ (2 * B) := by ring
      _ ≤ H := hcut
  have hsqrt : Real.sqrt x ≤ Real.sqrt Y :=
    Real.sqrt_le_sqrt (by dsimp only [x]; linarith)
  have he := hk x H hx (hsqrt.trans hHroot)
    hHx α q a hcop (hpL.trans hqlo.le) hqhi' (display41_of_minor hq0 hqhi happ) z
    (by linarith) hzcut
  have hEnd : x ≤ Y - H := by dsimp only [x]; linarith
  have hEnd2 : Y - H ≤ 2 * x := by dsimp only [x]; linarith
  let S := Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)
  let c (n : ℕ) := roughWeight z n * fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let f (t : ℝ) := ‖∑ n ∈ S.filter (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H), c n‖ ^ 2
  have hf : IntervalIntegrable f volume x (2 * x) := short_sum_sq_intervalIntegrable S c H x (2 * x)
  have hsub := intervalIntegral.integral_mono_interval (c := x) (d := 2 * x)
    (a := x) (b := Y - H) le_rfl hEnd hEnd2
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) hf
  have hbottom : Real.sqrt Y / 2 = Real.sqrt (Y / 4) := by
    rw [Real.sqrt_div (by linarith : 0 ≤ Y), show Real.sqrt (4 : ℝ) = 2 by norm_num]
  have hEq : (∫ t in x..(Y - H), ‖∑ n ∈ (squareWindow Y).filter
      (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H), c n‖ ^ 2) =
        ∫ t in x..(Y - H), f t := by
    apply intervalIntegral.integral_congr_Ioo_of_le hEnd
    intro t ht
    have hS : (squareWindow Y).filter
        (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H) =
        S.filter (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H) := by
      ext n
      simp only [squareWindow, S, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
      constructor
      · rintro ⟨_, h1, h2⟩
        refine ⟨Nat.le_floor ?_, h1, h2⟩
        rw [← Real.sqrt_sq (Nat.cast_nonneg n)]
        have htupper : t < Y - H := ht.2
        have hYx : Y ≤ 3 * x := by
          have hY0 : 0 ≤ Y := zero_le_one.trans hY1
          change Y ≤ 3 * (Y / 2)
          calc
            Y = 2 * (Y / 2) := by ring
            _ ≤ 3 * (Y / 2) :=
              mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hY0 (by norm_num))
        exact Real.sqrt_le_sqrt ((h2.trans (by linarith : t + H ≤ Y)).trans hYx)
      · rintro ⟨_, hlo, hhi⟩
        have hupper : (n : ℝ) < Real.sqrt Y := by
          rw [← Real.sqrt_sq (Nat.cast_nonneg n)]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [ht.2])
        have hlow' : Real.sqrt Y / 2 ≤ (n : ℝ) := by
          rw [hbottom]
          exact (Real.sqrt_le_left (Nat.cast_nonneg n)).mpr (by dsimp only [x] at ht; linarith [ht.1])
        exact ⟨⟨Nat.le_floor hupper.le, hlow', hupper⟩, hlo, hhi⟩
    dsimp only [f]
    rw [hS]
  change (∫ t in x..(Y - H), ‖∑ n ∈ (squareWindow Y).filter
    (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H), c n‖ ^ 2) ≤ _
  rw [hEq]
  refine (hsub.trans he).trans ?_
  calc
    _ ≤ C * H ^ 2 / (L / 4) ^ A := div_le_div_of_nonneg_left (by positivity)
      (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_le_rpow (by positivity) hlower hA.le)
    _ = _ := by
      rw [Real.div_rpow hL.le (by norm_num : (0 : ℝ) ≤ 4)]
      field_simp [((Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) A).ne')]
      <;> ring

/-- LEAF: P0088 page 11 Lemma 3.4 on page 15 for lambda0'' on one dyadic prime range, t from Y/4 to Y - H, low theta2 slice. Class HARD.
CITED. Cutoff z1 = Y ^ (1/6 + delta/2). Same body as
BlockSplit628.block_prime_cofactor_dyadic on the low slice. -/
theorem leaf_prime_cofactor_core_low_theta (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, 1 ≤ M →
        (∫ t in windowY X ε / 4..(windowY X ε - H),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + min ε (η / 2) / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (windowY X ε ^ (1 / 6 + min ε (η / 2) / 2)) (m / p)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B1, C, hB1, hC, h⟩ := cofactor_dyadic_energy_of_cutoff (A + 2) (by linarith)
  refine ⟨max B1 1, by positivity, fun B hB ε hε hε' η hη => ?_⟩
  have hBpos : 1 ≤ B := (le_max_right _ _).trans hB
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp
    (low_theta_margins ((A + 2) + 2 + 15) B ε η (by positivity) hBpos hε hε' hη)
  refine ⟨9 * C, max R 2, by positivity, le_max_right _ _, ?_⟩
  intro X H hX hlow _ hhigh α q a hcop hqlo hqhi happ M _
  let Y := windowY X ε
  let z := Y ^ (1 / 6 + min ε (η / 2) / 2)
  let P := Real.log X ^ B
  let Z := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  obtain ⟨hX3, hL, hY1, hYX, hh⟩ := hR X ((le_max_left _ _).trans hX)
  obtain ⟨hmargin, hcut, hH⟩ := hh H hlow hhigh
  have hz1 : 1 ≤ z := Real.one_le_rpow hY1 (by positivity)
  have hPpos : 0 < P := Real.rpow_pos_of_pos (by linarith) _
  have hcap : P * z ≤ H / (Real.sqrt Y * P) := by
    apply (le_div_iff₀ (by positivity : 0 < Real.sqrt Y * P)).mpr
    have hP2 : P ^ 2 = Real.log X ^ (2 * B) := by
      change (Real.log X ^ B) ^ (2 : ℕ) = _
      rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ Real.log X)]
      norm_num
      rw [mul_comm]
    change Real.sqrt Y * z * Real.log X ^ (2 * B) ≤ H at hcut
    rw [← hP2] at hcut
    convert hcut using 1 <;> ring
  have hEnd : Y / 4 ≤ Y - H := by linarith
  have hH0 : 0 ≤ H := (by positivity : 0 ≤ Real.sqrt Y * Real.log X ^ ((A + 2) + 2 + 15)).trans hmargin
  have e := cofactorEnergy_of_dyadic (A := A) hX3 hYX (by linarith : Y / 4 ≤ Y) hC.le
    (fun j => h B ((le_max_left _ _).trans hB) X Y H z hX3 hL hY1 hYX hmargin
      (by linarith) hz1 hcap α q a hcop hqlo hqhi happ M j)
  let f (t : ℝ) := ‖∑ n ∈ (squareWindow Y).filter
      (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H),
      (∑ p ∈ cofactorPrimes z Z M n, roughWeight z (n / p)) *
        fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2
  have hf : IntervalIntegrable f volume (Y / 4) Y :=
    short_sum_sq_intervalIntegrable _ _ H _ _
  have hsub := intervalIntegral.integral_mono_interval (a := Y / 4) (b := Y - H)
    (c := Y / 4) (d := Y) le_rfl hEnd (by linarith)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) hf
  exact hsub.trans e

/-- Page 15 Lemma 3.4 parameter margin on the low slice, the same statement
and proof as Task768d.block_root_eventually_theta, repeated here because that
file imports this one. -/
theorem root_eventually_theta (B ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ X0 : ℝ, 3 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        Real.sqrt (windowY X ε) ≤ H := by
  have hd : 0 < 7 / 72 + ε / 12 + η * (7 / 12 + ε / 2) := by positivity
  have ht := (isLittleO_log_rpow_rpow_atTop (4 * B) hd).bound one_pos
  obtain ⟨X0, ht⟩ := Filter.eventually_atTop.mp ht
  refine ⟨max 3 X0, le_max_left _ _, ?_⟩
  intro X H hX hH
  have hX3 : 3 ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hP : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hL _
  have h := ht X ((le_max_right _ _).trans hX)
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at h
  have he : (Real.log X ^ B) ^ (4 : ℕ) = Real.log X ^ (4 * B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    congr 1
    norm_num
    ring
  have hroot : Real.sqrt (windowY X ε) = X ^ (7 / 24 + ε / 4) := by
    rw [Real.sqrt_eq_rpow, windowY, ← Real.rpow_mul hX0.le]
    congr 1
    ring
  have hlow : windowY X ε ^ (2 / 3 + η) =
      X ^ (7 / 18 + (ε / 3 + η * (7 / 12 + ε / 2))) := by
    unfold windowY
    rw [← Real.rpow_mul hX0.le]
    congr 1
    ring
  refine le_trans ?_ hH
  rw [hroot, hlow, zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hP 4), he]
  calc X ^ (7 / 24 + ε / 4) * Real.log X ^ (4 * B) ≤
      X ^ (7 / 24 + ε / 4) * X ^ (7 / 72 + ε / 12 + η * (7 / 12 + ε / 2)) := by gcongr
    _ = X ^ (7 / 18 + (ε / 3 + η * (7 / 12 + ε / 2))) := by
      rw [← Real.rpow_add hX0]
      congr 1
      ring

/-- P0088 page 15, lambda0' from Y/2 to Y on the low slice: the core LEAF
plus the terminal interval, by the proof of
BlockSplit628.block_rough_upper_half_with_edge. Exact twin of
Task768g.leaf_upper_half_low_theta. -/
theorem upper_half_low_theta_of_core (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + min ε (η / 2) / 2) →
        (∫ t in windowY X ε / 2..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            roughWeight z m *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, hleaf⟩ := leaf_upper_half_core_low_theta A hA
  refine ⟨max B0 (max 1 (A / 4)), hB0.trans_le (le_max_left _ _), ?_⟩
  intro B hB ε hε hε' η hη
  obtain ⟨C, X0, hC, hX0, hcore⟩ := hleaf B ((le_max_left _ _).trans hB) ε hε hε' η hη
  obtain ⟨X1, hX1, hroot⟩ := root_eventually_theta B ε η hε hη
  refine ⟨C + 4, max X0 (max X1 (Real.exp 2)), by positivity,
    hX0.trans (le_max_left _ _), ?_⟩
  intro X H hX hlo hmid hhi α q a hcop hqP hqQ hclose z hz2 hz
  have hX0' : X0 ≤ X := (le_max_left _ _).trans hX
  have hX1' : X1 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXe : Real.exp 2 ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hX3 := hX1.trans hX1'
  have hY1 : 1 ≤ windowY X ε := Real.one_le_rpow (by linarith) (by linarith)
  have hB1 : 1 ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans hB)
  obtain ⟨hL, hH2, hsmall⟩ := upper_edge_parameters hXe (by linarith [hY1]) hB1 hhi
  have hB4 : A / 4 ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans hB)
  have henergy := hcore X H hX0' hlo hmid hhi α q a hcop hqP hqQ hclose z hz2 hz

  have h := square_energy_with_upper_edge (squareWindow (windowY X ε))
    (fun m => roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)))
    (by linarith [hY1]) (hroot X H hX1' hlo) hH2 hsmall hL hB4 zero_le_one
    (fun m _ => by
      rw [norm_mul, show ‖fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ = 1 from
        Circle.norm_coe _, mul_one]
      exact roughWeight_norm_le_one z m) henergy
  convert h using 1
  ring

/-- P0088 page 15, lambda0'' on one dyadic range from Y/4 to Y on the low
slice: the core LEAF plus the terminal interval, by the proof of
BlockSplit628.block_prime_cofactor_dyadic_with_edge. Exact twin of
Task768h.leaf_prime_cofactor_dyadic_low_theta. -/
theorem prime_cofactor_dyadic_low_theta_of_core (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, 1 ≤ M →
        (∫ t in windowY X ε / 4..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + min ε (η / 2) / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (windowY X ε ^ (1 / 6 + min ε (η / 2) / 2)) (m / p)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, hleaf⟩ := leaf_prime_cofactor_core_low_theta A hA
  refine ⟨max B0 (max 1 (A / 4)), hB0.trans_le (le_max_left _ _), ?_⟩
  intro B hB ε hε hε' η hη
  obtain ⟨C, X0, hC, hX0, hcore⟩ := hleaf B ((le_max_left _ _).trans hB) ε hε hε' η hη
  obtain ⟨X1, hX1, hroot⟩ := root_eventually_theta B ε η hε hη
  refine ⟨C + 16, max X0 (max X1 (Real.exp 2)), by positivity,
    hX0.trans (le_max_left _ _), ?_⟩
  intro X H hX hlo hmid hhi α q a hcop hqP hqQ hclose M hM
  have hX0' : X0 ≤ X := (le_max_left _ _).trans hX
  have hX1' : X1 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXe : Real.exp 2 ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hX3 := hX1.trans hX1'
  have hY1 : 1 ≤ windowY X ε := Real.one_le_rpow (by linarith) (by linarith)
  have hB1 : 1 ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans hB)
  obtain ⟨hL, hH2, hsmall⟩ := upper_edge_parameters hXe (by linarith [hY1]) hB1 hhi
  have hB4 : A / 4 ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans hB)
  have henergy := hcore X H hX0' hlo hmid hhi α q a hcop hqP hqQ hclose M hM

  let c : ℕ → ℂ := fun m =>
    (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
        windowY X ε ^ (1 / 6 + min ε (η / 2) / 2) ≤ (p : ℝ) ∧
        (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
        p ∣ m)).filter (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
      roughWeight (windowY X ε ^ (1 / 6 + min ε (η / 2) / 2)) (m / p)) *
      fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  have hc : ∀ m ∈ squareWindow (windowY X ε), ‖c m‖ ≤ 2 := by
    intro m hm
    dsimp only [c]
    rw [norm_mul, show ‖fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ = 1 from
      Circle.norm_coe _, mul_one]
    exact interior_coeff_norm_le_two _ (min ε (η / 2)) _ M _ hY1 (le_min hε.le (by linarith)) m hm
  have hi := square_energy_with_upper_edge (squareWindow (windowY X ε)) c
    (by linarith [hY1]) (hroot X H hX1' hlo) hH2 hsmall hL hB4 (by norm_num) hc henergy
  convert hi using 1
  ring

end LeanLab.KumchevLiu2007.Task768i

#print axioms LeanLab.KumchevLiu2007.Task768i.root_eventually_theta
#print axioms LeanLab.KumchevLiu2007.Task768i.upper_half_low_theta_of_core
#print axioms LeanLab.KumchevLiu2007.Task768i.prime_cofactor_dyadic_low_theta_of_core

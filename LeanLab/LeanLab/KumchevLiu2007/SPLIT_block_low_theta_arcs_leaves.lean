/-
Kumchev and Liu 2007, P0088. Low theta2 block estimates for displays 28 and 52.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.BlockInputs628

namespace LeanLab.KumchevLiu2007.Task800

open Real Complex Filter MeasureTheory Task556a Task556d Eq33RouteD BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF. Class EASY. P0088 pages 4 and 15, displays 14 and 52.
Every fixed logarithmic loss fits between two distinct powers of Y.
The lower end of the lab block has the additional factor P to the minus four. -/
theorem low_theta_log_slack (B ε η r D K : ℝ)
    (hε : 0 < ε) (hr : r < 2 / 3 + η) (hK : 0 < K) :
    ∀ᶠ X : ℝ in atTop, 3 ≤ X ∧
      K * windowY X ε ^ r * Real.log X ^ D ≤
        windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) := by
  let s : ℝ := 7 / 12 + ε / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hgap : 0 < s * (2 / 3 + η - r) := mul_pos hs (sub_pos.mpr hr)
  have hsmall := (isLittleO_log_rpow_rpow_atTop (D + 4 * B) hgap).bound (inv_pos.mpr hK)
  filter_upwards [eventually_ge_atTop (3 : ℝ), hsmall] with X hX hbound
  have hX0 : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hP : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hL _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at hbound
  have hpow : (Real.log X ^ B) ^ (4 : ℕ) = Real.log X ^ (4 * B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    congr 1
    push_cast
    ring
  refine ⟨hX, ?_⟩
  rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hP 4), hpow]
  change K * (X ^ s) ^ r * Real.log X ^ D * Real.log X ^ (4 * B) ≤
    (X ^ s) ^ (2 / 3 + η)
  rw [← Real.rpow_mul hX0.le, ← Real.rpow_mul hX0.le]
  calc
    _ = X ^ (s * r) * (K * Real.log X ^ (D + 4 * B)) := by
      rw [Real.rpow_add hL]
      ring
    _ ≤ X ^ (s * r) * X ^ (s * (2 / 3 + η - r)) := by
      have h := mul_le_mul_of_nonneg_left hbound hK.le
      rw [← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul] at h
      exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hX0.le _)
    _ = _ := by
      rw [← Real.rpow_add hX0]
      congr 1
      ring

/-- LEAF. Class EASY. P0088 pages 4, 15 and 16, display 14 and the range
preceding display 53. These two power comparisons characterize when the
lab's low slice contains a block. The lower end itself supplies a block. -/
theorem low_theta_range_iff {X ε η B : ℝ} (hX : 1 < X) (hε : 0 < ε) :
    (∃ H : ℝ,
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H ∧
      H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ∧
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ)) ↔
        η ≤ 1 / 3 ∧ η * (7 / 12 + ε / 2) < 2 * ε / 3 := by
  let s : ℝ := 7 / 12 + ε / 2
  let p := (Real.log X ^ B) ^ (-4 : ℤ)
  have hs : 0 < s := by dsimp [s]; positivity
  have hp : 0 < p := zpow_pos (Real.rpow_pos_of_pos (Real.log_pos hX) _) _
  have hY : windowY X ε = X ^ s := rfl
  have hth : windowY X ε ^ (2 / 3 + η) = X ^ (s * (2 / 3 + η)) := by
    rw [hY, ← Real.rpow_mul (by linarith : 0 ≤ X)]
  have hUpper : (X ^ (s * (2 / 3 + η)) * p ≤ X ^ s * p) ↔ η ≤ 1 / 3 := by
    rw [mul_le_mul_iff_left₀ hp, Real.rpow_le_rpow_left_iff hX]
    calc
      _ ↔ s * (2 / 3 + η) ≤ s * 1 := by rw [mul_one]
      _ ↔ 2 / 3 + η ≤ 1 := mul_le_mul_iff_right₀ hs
      _ ↔ _ := by constructor <;> intro h <;> linarith
  have hStrict : (X ^ (s * (2 / 3 + η)) * p < X ^ (7 / 18 + ε) * p) ↔
      η * s < 2 * ε / 3 := by
    rw [mul_lt_mul_iff_left₀ hp, Real.rpow_lt_rpow_left_iff hX]
    dsimp [s]
    constructor <;> intro h <;> nlinarith
  constructor
  · rintro ⟨H, hlo, hmid, hhi⟩
    rw [hth] at hlo
    rw [hY] at hhi
    exact ⟨hUpper.mp (hlo.trans hhi), hStrict.mp (hlo.trans_lt hmid)⟩
  · rintro ⟨hhi, hmid⟩
    exact ⟨X ^ (s * (2 / 3 + η)) * p, by rw [hth],
      hStrict.mpr hmid, hY.symm ▸ hUpper.mpr hhi⟩

/-- LEAF. Class MEDIUM. P0088 page 15 after display 52 and page 11 Lemma 3.4.
Choose the auxiliary cutoff with a positive rho below both twice the block
margin and one sixth. The logarithmic discount in H leaves room for the
required square root and two logarithmic powers. -/
theorem low_theta_cutoff_parameters (B ε η ρ : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hρ : 0 < ρ)
    (hρη : ρ / 2 < η) (hρ6 : ρ < 1 / 6) :
    ∀ᶠ X : ℝ in atTop, 3 ≤ X ∧ 2 ≤ Real.log X ^ B ∧
      2 ≤ windowY X ε ^ (1 / 6 + ρ / 2) ∧
      windowY X ε ^ (1 / 6 + ρ / 2) ≤
        windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
      windowY X ε ^ (1 / 6 + ρ / 2) * Real.sqrt (windowY X ε) *
          (Real.log X ^ B) ^ (2 : ℕ) ≤
        windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) := by
  have hP2 := ((tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop).eventually
    (eventually_ge_atTop (2 : ℝ))
  have hz2 := (tendsto_rpow_atTop (show
      0 < (7 / 12 + ε / 2) * (1 / 6 + ρ / 2) by positivity)).eventually
    (eventually_ge_atTop (2 : ℝ))
  have horder := low_theta_log_slack 0 ε (1 / 4 - 2 / 3) (1 / 6 + ρ / 2)
    (2 * B) 1 hε (by linarith) one_pos
  have hcut := low_theta_log_slack B ε η (2 / 3 + ρ / 2) (2 * B) 1
    hε (by linarith) one_pos
  filter_upwards [hP2, hz2, horder, hcut] with X hP2 hz2 horder hcut
  have hX := hcut.1
  have hX0 : 0 < X := by linarith
  have hY : 0 < windowY X ε := Real.rpow_pos_of_pos hX0 _
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hP : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hL _
  have hpow : (Real.log X ^ B) ^ (2 : ℕ) = Real.log X ^ (2 * B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    congr 1
    push_cast
    ring
  refine ⟨hX, hP2, ?_, ?_, ?_⟩
  · rwa [windowY, ← Real.rpow_mul hX0.le]
  · rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hP 2), hpow]
    simpa only [one_mul, Real.rpow_zero, one_zpow, mul_one,
      add_sub_cancel] using horder.2
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY, hpow,
      show 1 / 6 + ρ / 2 + 1 / 2 = 2 / 3 + ρ / 2 by ring]
    simpa only [one_mul] using hcut.2

/-- LEAF. Class EASY. P0088 page 15 after display 52.
At the low slice's lower end, using the window epsilon for the cutoff
fails the Lemma 3.4 size condition whenever eta is at most half epsilon. -/
theorem fixed_cutoff_exceeds_low_end {X ε η B : ℝ}
    (hX : Real.exp 1 < X) (hε : 0 < ε) (hη : η ≤ ε / 2) (hB : 0 < B) :
    windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) <
      windowY X ε ^ (1 / 6 + ε / 2) * Real.sqrt (windowY X ε) *
        (Real.log X ^ B) ^ (2 : ℕ) := by
  have hX1 : 1 < X := (by linarith [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) < Real.exp 1).trans hX
  have hY : 1 ≤ windowY X ε := Real.one_le_rpow hX1.le (by positivity)
  have hY0 : 0 < windowY X ε := lt_of_lt_of_le zero_lt_one hY
  have hL : 1 < Real.log X := (Real.lt_log_iff_exp_lt (zero_lt_one.trans hX1)).2 hX
  have hP : 1 < Real.log X ^ B := Real.one_lt_rpow hL hB
  have hNeg : (Real.log X ^ B) ^ (-4 : ℤ) ≤ 1 := by
    rw [zpow_neg]
    exact inv_le_one_of_one_le₀ (one_le_zpow₀ hP.le (by norm_num))
  have hPos : 1 < (Real.log X ^ B) ^ (2 : ℕ) := one_lt_pow₀ hP (by norm_num)
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY0,
    show 1 / 6 + ε / 2 + 1 / 2 = 2 / 3 + ε / 2 by ring]
  calc
    _ ≤ windowY X ε ^ (2 / 3 + η) * 1 :=
      mul_le_mul_of_nonneg_left hNeg (Real.rpow_nonneg hY0.le _)
    _ ≤ windowY X ε ^ (2 / 3 + ε / 2) * 1 :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hY (by linarith)) zero_le_one
    _ < _ := mul_lt_mul_of_pos_left hPos (Real.rpow_pos_of_pos hY0 _)


/-- LEAF. Class EASY. P0088 pages 4 and 15, display 14 and Lemma 3.4.
The two starting points Y over four and Y over two have logarithms between
half the logarithm of X and the logarithm of X. -/
theorem block_quarter_log_bounds {X Y x : ℝ} (hX : 3 ≤ X)
    (hLarge : Real.exp (12 * Real.log 4 + 4) ≤ X)
    (hYlo : X ^ (7 / 12 : ℝ) ≤ Y) (hYX : Y ≤ X)
    (hxlo : Y / 4 ≤ x) (hxhi : x ≤ Y) :
    0 < x ∧ Real.sqrt X ≤ x ∧ Real.log X / 2 ≤ Real.log x ∧ Real.log x ≤ Real.log X := by
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := (Real.rpow_pos_of_pos hX0 _).trans_le hYlo
  have hx0 : 0 < x := (div_pos hY0 (by norm_num)).trans_le hxlo
  have hL := (Real.le_log_iff_exp_le hX0).2 hLarge
  have hcomp : Real.log X / 2 ≤ Real.log x := by
    refine le_trans ?_ (Real.log_le_log (by positivity) hxlo)
    rw [Real.log_div hY0.ne' (by norm_num)]
    have hYlog := Real.log_le_log (Real.rpow_pos_of_pos hX0 (7 / 12)) hYlo
    rw [Real.log_rpow hX0] at hYlog
    linarith
  have hs : Real.sqrt X ≤ x := by
    apply (Real.log_le_log_iff (Real.sqrt_pos.2 hX0) hx0).1
    rw [Real.sqrt_eq_rpow, Real.log_rpow hX0]
    linarith
  exact ⟨hx0, hs, hcomp, Real.log_le_log hx0 (hxhi.trans hYX)⟩

/-- LEAF. Class EASY. P0088 pages 11 and 15, Lemma 3.4 and the check after
display 52. On a low block the two half-window applications fit below Y
over four and above the square root. Dirichlet's Q is at least one. -/
theorem low_theta_rough_geometry {X ε B H z : ℝ} (hX : 3 ≤ X) (hε : 0 < ε)
    (hP : 2 ≤ Real.log X ^ B) (hz : 2 ≤ z)
    (hcut : z * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (2 : ℕ) ≤ H)
    (hhi : H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ)) :
    Real.sqrt (windowY X ε) ≤ H ∧ H ≤ windowY X ε / 4 ∧ Real.log X ^ B ≤ H := by
  let Y := windowY X ε
  let P := Real.log X ^ B
  have hP0 : 0 < P := by linarith
  have hY1 : 1 ≤ Y := Real.one_le_rpow (by linarith) (by positivity)
  have hs : 1 ≤ Real.sqrt Y := by
    rw [Real.le_sqrt zero_le_one (by linarith)]
    norm_num
    exact hY1
  have hP1 : 1 ≤ P := by linarith
  have hp2 : P ≤ P ^ (2 : ℕ) := by nlinarith [mul_nonneg hP0.le (sub_nonneg.mpr hP1)]
  have hs' : 0 ≤ Real.sqrt Y := by linarith
  have hprod : Real.sqrt Y ≤ z * Real.sqrt Y := by
    nlinarith [mul_nonneg (show 0 ≤ z - 1 by linarith) hs']
  have hprod1 : 1 ≤ z * Real.sqrt Y := hs.trans hprod
  have hb : z * Real.sqrt Y ≤ z * Real.sqrt Y * P ^ (2 : ℕ) := by
    exact le_mul_of_one_le_right (by positivity) (hP1.trans hp2)
  have hquarter : H ≤ Y / 4 := by
    have hh : H ≤ Y / P ^ (4 : ℕ) := by
      simpa only [zpow_neg, zpow_ofNat, div_eq_mul_inv] using hhi
    have hpow : 4 ≤ P ^ (4 : ℕ) :=
      (by norm_num : (4 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ)).trans
        (pow_le_pow_left₀ (by norm_num) hP 4)
    exact hh.trans (div_le_div_of_nonneg_left (by linarith) (by norm_num) hpow)
  exact ⟨hprod.trans (hb.trans hcut), hquarter,
    hp2.trans ((le_mul_of_one_le_left (sq_nonneg P) hprod1).trans hcut)⟩

/-- LEAF. Class EASY. P0088 pages 4 and 6, displays 14 and 23.
On the low block the inner width fits inside the outer width. Their
sum is small enough to identify the reduced rational on either arc.
The outer width also fits the range of the square model decay bound. -/
theorem low_theta_major_widths (B ε η : ℝ) (hB : 0 ≤ B) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, 3 ≤ X ∧ ∀ H : ℝ,
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      let Y := windowY X ε
      let P := Real.log X ^ B
      (Y * P ^ (-2 : ℤ) / P)⁻¹ ≤ (H / P)⁻¹ ∧
        P * ((Y * P ^ (-2 : ℤ) / P)⁻¹ + (H / P)⁻¹) < 1 ∧
        0 ≤ (Y * P ^ (-2 : ℤ) / P)⁻¹ ∧
        2 * P ^ (2 : ℕ) < H ∧ P / H ≤ 1 / (4 * Real.sqrt Y) := by
  filter_upwards [low_theta_log_slack B ε η (1 / 2) (2 * B) 8 hε
    (by linarith) (by norm_num)] with X hx
  refine ⟨hx.1, fun H hlo hhi => ?_⟩
  let Y := windowY X ε
  let P := Real.log X ^ B
  let K := Y ^ (2 / 3 + η)
  have hX0 : 0 < X := by linarith [hx.1]
  have hY1 : 1 ≤ Y := Real.one_le_rpow (by linarith [hx.1]) (by positivity)
  have hY0 : 0 < Y := by linarith
  have hL1 := (Real.le_log_iff_exp_le hX0).2 (Real.exp_one_lt_three.le.trans hx.1)
  have hL : 0 < Real.log X := zero_lt_one.trans_le hL1
  have hP1 : 1 ≤ P := Real.one_le_rpow hL1 hB
  have hP0 : 0 < P := by linarith
  have hKY : K ≤ Y := (mul_le_mul_iff_left₀ (zpow_pos hP0 _)).1 (hlo.trans hhi)
  have hPpow : P ^ (2 : ℕ) = Real.log X ^ (2 * B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    congr 1
    push_cast
    ring
  have hmargin : 8 * Real.sqrt Y * P ^ (2 : ℕ) ≤ K * P ^ (-4 : ℤ) := by
    rw [Real.sqrt_eq_rpow, hPpow]
    exact hx.2
  have hroot1 : 1 ≤ Real.sqrt Y := by
    simpa using Real.sqrt_le_sqrt hY1
  have hK : 4 * P ^ (6 : ℕ) ≤ K := by
    have h := hmargin
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hP0 4)] at h
    calc
      4 * P ^ (6 : ℕ) ≤ 8 * Real.sqrt Y * P ^ (2 : ℕ) * P ^ (4 : ℕ) := by
        calc
          _ ≤ (8 * Real.sqrt Y) * P ^ (6 : ℕ) := by gcongr; linarith
          _ = _ := by ring
      _ ≤ K := h
  obtain ⟨hw, hsum, hw0⟩ := BlockSplit628.widths_small hP1 hK hKY hlo hhi
  have hlarge : 8 * Real.sqrt Y * P ^ (2 : ℕ) ≤ H := hmargin.trans hlo
  have hH : 2 * P ^ (2 : ℕ) < H := by
    refine lt_of_lt_of_le ?_ hlarge
    exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
  have hP2 : P ≤ P ^ (2 : ℕ) := by
    nlinarith [mul_nonneg hP0.le (sub_nonneg.mpr hP1)]
  have hdecay : P / H ≤ 1 / (4 * Real.sqrt Y) := by
    rw [div_le_div_iff₀ (by linarith : 0 < H) (by positivity : 0 < 4 * Real.sqrt Y), one_mul]
    calc
      _ = 4 * Real.sqrt Y * P := by ring
      _ ≤ 8 * Real.sqrt Y * P ^ (2 : ℕ) := by
        gcongr
        norm_num
      _ ≤ H := hlarge
  exact ⟨hw, hsum, hw0, hH, hdecay⟩

/-- LEAF. Class EASY. P0088 page 7 display 28.
The major error on the low block has the four terms of the printed
decomposition. This step uses only the inclusion of the inner arcs. -/
theorem low_theta_major_decomposition (B ε η : ℝ) (hB : 0 ≤ B) (hε : 0 < ε)
    (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ H : ℝ,
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ n : ℕ,
        let Y := windowY X ε
        let P := Real.log X ^ B
        majorError X Y H P n =
          (termA X Y H P n - series2 n P * (singInt X Y P n : ℂ)) +
            termB X Y H P n + termC X Y H P n + termD X Y H P n := by
  filter_upwards [low_theta_major_widths B ε η hB hε hη] with X hwidth
  intro H hlo hhi n
  let Y := windowY X ε
  let P := Real.log X ^ B
  have hrad := (hwidth.2 H hlo hhi).1
  have hsub : majorArcs (Y * P ^ (-2 : ℤ)) P ⊆ majorArcs H P := by
    rintro α ⟨q, hq1, hqP, a, hcop, hclose⟩
    exact ⟨q, hq1, hqP, a, hcop, hclose.trans hrad⟩
  let I := Set.Ioc (0 : ℝ) 1
  let M := I ∩ majorArcs H P
  let M0 := I ∩ majorArcs (Y * P ^ (-2 : ℤ)) P
  let e (α : ℝ) := fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ))
  let p := primeSum X Y
  let r := roughSum Y P
  let s := S1star X Y H P
  let t := S2star Y H P
  have hFourier (k : ℤ) (c : ℝ) :
      MemLp (fun α : ℝ => fourier k ((α - c : ℝ) : AddCircle (1 : ℝ))) ⊤ volume := by
    apply memLp_top_of_bound (by fun_prop) 1
    exact Filter.Eventually.of_forall (fun α => by simp [fourier_apply, Circle.norm_coe])
  have he : MemLp e ⊤ volume := by simpa only [sub_zero] using hFourier (-(n : ℤ)) 0
  have hp : MemLp p ⊤ volume := by
    unfold p primeSum
    simpa only [sub_zero] using
      memLp_finsetSum ((primeWindow X Y).filter Nat.Prime) (fun m _ => hFourier (m : ℤ) 0)
  have hr : MemLp r ⊤ volume := roughSum_memLp_top Y P
  have hs : MemLp s ⊤ volume := by
    unfold s S1star
    refine memLp_finsetSum _ fun v _ => ?_
    have ht1 : MemLp (fun α : ℝ => T1 X Y (α - v.2 / v.1)) ⊤ volume := by
      unfold T1
      exact memLp_finsetSum _ (fun m _ => (hFourier (m : ℤ) (v.2 / v.1)).const_mul _)
    have hm : MeasurableSet (arc (H / P) v) := by
      unfold arc
      exact measurableSet_le (by fun_prop) measurable_const
    exact (ht1.const_mul _).indicator hm.nullMeasurableSet
  have ht : MemLp t ⊤ volume := S2star_memLp_top Y H P
  have hInt (f : ℝ → ℂ) (hf : MemLp f ⊤ volume) (U : Set ℝ)
      (hU : U ⊆ I) : IntegrableOn f U := by
    have hper : IntegrableOn f I :=
      MemLp.integrable (by simp) (hf.mono_measure Measure.restrict_le_self)
    exact hper.mono_set hU
  have hBint : IntegrableOn (fun α => e α * (p α * (r α - t α))) M :=
    hInt _ (he.mul (r := ⊤) (hp.mul (r := ⊤) (hr.sub ht))) _ Set.inter_subset_left
  have hPT : IntegrableOn (fun α => e α * (p α * t α)) M :=
    hInt _ (he.mul (r := ⊤) (hp.mul (r := ⊤) ht)) _ Set.inter_subset_left
  have hAint : IntegrableOn (fun α => e α * (s α * t α)) M0 :=
    hInt _ (he.mul (r := ⊤) (hs.mul (r := ⊤) ht)) _ Set.inter_subset_left
  have hDint : IntegrableOn (fun α => e α * ((p α - s α) * t α)) M0 :=
    hInt _ (he.mul (r := ⊤) ((hp.sub hs).mul (r := ⊤) ht)) _ Set.inter_subset_left
  have hsplit := integral_inter_add_sdiff (measurableSet_majorArcs (Y * P ^ (-2 : ℤ)) P) hPT
  have hInner : M ∩ majorArcs (Y * P ^ (-2 : ℤ)) P = M0 := by
    ext α
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hsub h.2⟩, h.2⟩⟩
  have hOuter : M \ majorArcs (Y * P ^ (-2 : ℤ)) P =
      I ∩ (majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) := by
    ext α
    simp only [M, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  rw [hInner, hOuter] at hsplit
  have hWhole : (∫ α in M, e α * (p α * r α)) =
      (∫ α in M, e α * (p α * (r α - t α))) + ∫ α in M, e α * (p α * t α) := by
    rw [← integral_add hBint hPT]
    congr 1
    ext α
    ring
  have hSmall : (∫ α in M0, e α * (p α * t α)) =
      (∫ α in M0, e α * (s α * t α)) + ∫ α in M0, e α * ((p α - s α) * t α) := by
    rw [← integral_add hAint hDint]
    congr 1
    ext α
    ring
  have hE := majorError_eq_major_integral X Y H P n
  simp_rw [Task556d.representationPolynomial_eq_prime_mul_rough] at hE
  change majorError X Y H P n = (∫ α in M, e α * (p α * r α)) - _ at hE
  change majorError X Y H P n = _
  rw [hE, hWhole, ← hsplit, hSmall]
  unfold termA termB termC termD
  change _ =
    ((∫ α in M0, e α * (s α * t α)) - series2 n P * (singInt X Y P n : ℂ)) +
      (∫ α in M, e α * (p α * (r α - t α))) +
      (∫ α in I ∩ (majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P), e α * (p α * t α)) +
      (∫ α in M0, e α * ((p α - s α) * t α))
  ring

/-- LEAF. Class MEDIUM. P0088 page 7 display 27.
For epsilon at most seven eighteenths, the low block's two smooth models
on the inner arcs have the same integral as on the already bounded block
of length Y times P to the minus four. -/
theorem low_theta_inner_model_tail (B ε η : ℝ) (hB : 0 < B) (hε : 0 < ε)
    (hεmax : ε ≤ 7 / 18) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ H : ℝ,
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ n : ℕ,
        let Y := windowY X ε
        let P := Real.log X ^ B
        ‖termA X Y H P n - series2 n P * (singInt X Y P n : ℂ)‖ ≤
          C * Real.sqrt Y * P ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C, X0, hC, htail⟩ := BlockSplit628.block_inner_model_tail B hB ε hε hεmax
  refine ⟨C, hC, ?_⟩
  filter_upwards [low_theta_major_widths B ε η hB.le hε hη, eventually_ge_atTop X0]
    with X hwidth hX0
  intro H hlo hhi n
  let Y := windowY X ε
  let P := Real.log X ^ B
  let H' := Y * P ^ (-4 : ℤ)
  have hX3 := hwidth.1
  have hXpos : 0 < X := by linarith
  have hL1 : 1 ≤ Real.log X :=
    (Real.le_log_iff_exp_le hXpos).2 (Real.exp_one_lt_three.le.trans hX3)
  have hP1 : 1 ≤ P := Real.one_le_rpow hL1 hB.le
  obtain ⟨hWidth, hSum, hNonneg, _, _⟩ := hwidth.2 H hlo hhi
  obtain ⟨hWidth', hSum', hNonneg', _, _⟩ := hwidth.2 H' (hlo.trans hhi) le_rfl
  have hSame : termA X Y H P n = termA X Y H' P n := by
    rw [BlockSplit628.termA_eq_general X Y H P n hP1 hWidth hSum hNonneg,
      BlockSplit628.termA_eq_general X Y H' P n hP1 hWidth' hSum' hNonneg']
  have hOld : X ^ (7 / 18 + ε) * P ^ (-4 : ℤ) ≤ H' := by
    refine mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (show
        7 / 18 + ε ≤ 7 / 12 + ε / 2 by linarith)) (by positivity)
  change ‖termA X Y H P n - series2 n P * (singInt X Y P n : ℂ)‖ ≤
    C * Real.sqrt Y * P ^ (-(1 / 4 : ℝ))
  rw [hSame]
  exact htail X H' hX0 hOld le_rfl n


/-- LEAF. Class MEDIUM. P0088 page 6 display 24.
The square model on the outer part of the major arcs has mean square
at most a constant times P to the minus one half on the low block. -/
theorem low_theta_outer_model_mean_square (B ε η : ℝ) (hB : 0 < B) (hε : 0 < ε)
    (hεmax : ε ≤ 7 / 18) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ H : ℝ,
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      let Y := windowY X ε
      let P := Real.log X ^ B
      (∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P),
        ‖S2star Y H P α‖ ^ 2) ≤ C * P ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C, X0, hC, hT⟩ := t2_bound_prop B hB ε hε hεmax
  obtain ⟨Cg, hCg, hG⟩ := b24_gms
  refine ⟨2 * C ^ 2 * (Cg + 1), by positivity, ?_⟩
  filter_upwards [low_theta_major_widths B ε η hB.le hε hη, eventually_ge_atTop X0]
    with X hWidth hX0
  intro H hlo hhi
  let Y := windowY X ε
  let P := Real.log X ^ B
  have hX3 := hWidth.1
  have hXpos : 0 < X := by linarith
  have hlog1 := (Real.le_log_iff_exp_le hXpos).2 (Real.exp_one_lt_three.le.trans hX3)
  have hP1 : 1 ≤ P := Real.one_le_rpow hlog1 hB.le
  have hP : 0 < P := by linarith
  have hY : 0 < Y := Real.rpow_pos_of_pos hXpos _
  obtain ⟨_, _, _, hH, hPH⟩ := hWidth.2 H hlo hhi
  have hRP : 2 * P < H / P := by
    rw [lt_div_iff₀ hP]
    nlinarith
  have hT2 : ∀ β : ℝ, |β| ≤ P / H → ‖T2 Y P β‖ ≤ C * Real.sqrt Y / (1 + Y * |β|) :=
    fun β hβ => hT X hX0 β (hβ.trans hPH)
  -- the majorant
  set g : ℕ × ℕ → ℝ → ℝ := fun v => Set.indicator
    {x : ℝ | P ^ 3 / ((v.1 : ℝ) * Y) < |x - (v.2 : ℝ) / v.1|}
    (fun x => ‖U1534.gaussS v.1 v.2‖ ^ 2 / (Nat.totient v.1 : ℝ) ^ 2 * (C ^ 2 / Y) /
      (x - (v.2 : ℝ) / v.1) ^ 2) with hgdef
  have hr : ∀ v ∈ arcPairs P, 0 < P ^ 3 / ((v.1 : ℝ) * Y) := fun v hv => by
    have : (1 : ℝ) ≤ v.1 := by exact_mod_cast b24_one_le hv
    positivity
  have hgi : ∀ v ∈ arcPairs P, Integrable (g v) := fun v hv =>
    (b24_tail_int (hr v hv) _).1
  have hGi : Integrable (fun x => ∑ v ∈ arcPairs P, g v x) := integrable_finsetSum _ hgi
  have hg0 : ∀ v x, 0 ≤ g v x := fun v x =>
    Set.indicator_nonneg (fun x _ => by positivity) x
  set S : Set ℝ := Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P)
  have hSm : MeasurableSet S := measurableSet_Ioc.inter
    ((measurableSet_majorArcs H P).diff (measurableSet_majorArcs _ P))
  have hSI : S ⊆ Set.Ioc (0 : ℝ) 1 := Set.inter_subset_left
  have : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hSI).trans_lt measure_Ioc_lt_top).ne
  obtain ⟨m2, c2, b2⟩ := b24_S2star_props Y H P
  have hfi : IntegrableOn (fun α => ‖S2star Y H P α‖ ^ 2) S := by
    refine (MemLp.of_bound (m2.norm.pow_const 2).aestronglyMeasurable (c2 ^ 2)
      (Filter.Eventually.of_forall fun α => ?_)).integrable le_rfl
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (b2 α) 2
  -- step 1: pointwise majorant on S
  have step1 : (∫ α in S, ‖S2star Y H P α‖ ^ 2) ≤ ∫ α in S, ∑ v ∈ arcPairs P, g v α :=
    setIntegral_mono_on hfi hGi.integrableOn hSm fun α hα =>
      b24_pw hY hP hC hRP hT2 α hα.2.2
  -- step 2: enlarge to the whole line
  have step2 : (∫ α in S, ∑ v ∈ arcPairs P, g v α) ≤ ∫ α, ∑ v ∈ arcPairs P, g v α :=
    setIntegral_le_integral hGi
      (Filter.Eventually.of_forall fun x => Finset.sum_nonneg fun v _ => hg0 v x)
  -- step 3: the tail integrals
  have step3 : (∫ α, ∑ v ∈ arcPairs P, g v α) =
      2 * C ^ 2 / P ^ 3 * ∑ v ∈ arcPairs P,
        (v.1 : ℝ) * (‖U1534.gaussS v.1 v.2‖ ^ 2 / (Nat.totient v.1 : ℝ) ^ 2) := by
    rw [integral_finsetSum _ hgi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [(b24_tail_int (hr v hv) _).2]
    have hq : (0 : ℝ) < v.1 := by
      have : (1 : ℝ) ≤ v.1 := by exact_mod_cast b24_one_le hv
      linarith
    field_simp
  -- step 4: the arithmetic of display 24
  have step4 := b24_asb hP1 hCg.le hG
  have hP3 : P ^ (5 / 2 : ℝ) / P ^ 3 = P ^ (-(1 / 2 : ℝ)) := by
    rw [show (P ^ 3 : ℝ) = P ^ (3 : ℝ) by norm_cast, ← Real.rpow_sub hP]
    norm_num
  calc (∫ α in S, ‖S2star Y H P α‖ ^ 2)
      ≤ 2 * C ^ 2 / P ^ 3 * ∑ v ∈ arcPairs P,
        (v.1 : ℝ) * (‖U1534.gaussS v.1 v.2‖ ^ 2 / (Nat.totient v.1 : ℝ) ^ 2) :=
        step1.trans (step2.trans step3.le)
    _ ≤ 2 * C ^ 2 / P ^ 3 * ((Cg + 1) * P ^ (5 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left step4 (by positivity)
    _ = 2 * C ^ 2 * (Cg + 1) * (P ^ (5 / 2 : ℝ) / P ^ 3) := by ring
    _ = 2 * C ^ 2 * (Cg + 1) * P ^ (-(1 / 2 : ℝ)) := by rw [hP3]

/-- LEAF. Class EASY. P0088 pages 6 and 7, displays 20, 24, 26, 27 and 28.
CONDITIONAL ON the four normalized major-arc bounds h20, h24, h26 and h27.
Squaring their sum pays for the logarithmic saving when B is at least 2 A. -/
theorem major_square_of_display28_bounds {X Y H L A B C : ℝ} (n : ℕ)
    (hL : 1 ≤ L) (hY : 0 ≤ Y) (hBA : 2 * A ≤ B)
    (h28 : majorError X Y H (L ^ B) n =
      (termA X Y H (L ^ B) n - series2 n (L ^ B) * (singInt X Y (L ^ B) n : ℂ)) +
        termB X Y H (L ^ B) n + termC X Y H (L ^ B) n + termD X Y H (L ^ B) n)
    (h20 : ‖termB X Y H (L ^ B) n‖ ≤ C * Real.sqrt Y * (L ^ B) ^ (-(1 / 4 : ℝ)))
    (h24 : ‖termC X Y H (L ^ B) n‖ ≤ C * Real.sqrt Y * (L ^ B) ^ (-(1 / 4 : ℝ)))
    (h26 : ‖termD X Y H (L ^ B) n‖ ≤ C * Real.sqrt Y * (L ^ B) ^ (-(1 / 4 : ℝ)))
    (h27 : ‖termA X Y H (L ^ B) n - series2 n (L ^ B) * (singInt X Y (L ^ B) n : ℂ)‖ ≤
      C * Real.sqrt Y * (L ^ B) ^ (-(1 / 4 : ℝ))) :
    ‖majorError X Y H (L ^ B) n‖ ^ 2 ≤ (4 * C) ^ 2 * Y / L ^ A := by
  let R := (L ^ B) ^ (-(1 / 4 : ℝ))
  have hL0 : 0 < L := by linarith
  have hbound : ‖majorError X Y H (L ^ B) n‖ ≤ 4 * C * Real.sqrt Y * R := by
    rw [h28]
    calc
      _ ≤ ‖termA X Y H (L ^ B) n - series2 n (L ^ B) * (singInt X Y (L ^ B) n : ℂ)‖ +
          ‖termB X Y H (L ^ B) n‖ + ‖termC X Y H (L ^ B) n‖ + ‖termD X Y H (L ^ B) n‖ :=
        (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _ ≤ _ := by dsimp [R]; linarith
  have hR : R ^ (2 : ℕ) ≤ L ^ (-A) := by
    calc
      R ^ (2 : ℕ) = L ^ (-(B / 2)) := by
        dsimp [R]
        rw [← Real.rpow_mul hL0.le, ← Real.rpow_mul_natCast hL0.le]
        congr 1
        push_cast
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  calc
    _ ≤ (4 * C * Real.sqrt Y * R) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbound 2
    _ = (4 * C) ^ 2 * Y * R ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hY]
    _ ≤ (4 * C) ^ 2 * Y * L ^ (-A) := mul_le_mul_of_nonneg_left hR (by positivity)
    _ = _ := by rw [Real.rpow_neg hL0.le, div_eq_mul_inv]


/-- LEAF. Class MEDIUM. P0088 page 6 displays 23 and 26.
The prime correction on the inner arcs is the same for the low block
and the maximal block. The two models select the same reduced fraction. -/
theorem low_theta_inner_prime_transfer (B ε η : ℝ) (hB : 0 < B) (hε : 0 < ε)
    (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ H : ℝ,
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ n : ℕ,
        let Y := windowY X ε
        let P := Real.log X ^ B
        termD X Y H P n = termD X Y (Y * P ^ (-4 : ℤ)) P n := by
  filter_upwards [low_theta_major_widths B ε η hB.le hε hη] with X hwidth
  intro H hlo hhi n
  let Y := windowY X ε
  let P := Real.log X ^ B
  let H' := Y * P ^ (-4 : ℤ)
  let R0 := Y * P ^ (-2 : ℤ)
  have hX3 := hwidth.1
  have hXpos : 0 < X := by linarith
  have hL1 : 1 ≤ Real.log X :=
    (Real.le_log_iff_exp_le hXpos).2 (Real.exp_one_lt_three.le.trans hX3)
  have hP1 : 1 ≤ P := Real.one_le_rpow hL1 hB.le
  obtain ⟨hw, hsum, hw0, _, _⟩ := hwidth.2 H hlo hhi
  obtain ⟨hw', hsum', _, _, _⟩ := hwidth.2 H' (hlo.trans hhi) le_rfl
  have hs0 : (R0 / P)⁻¹ < 1 := by
    refine lt_of_le_of_lt ?_ hsum
    calc
      _ ≤ (R0 / P)⁻¹ + (H / P)⁻¹ := le_add_of_nonneg_right (hw0.trans hw)
      _ ≤ P * ((R0 / P)⁻¹ + (H / P)⁻¹) :=
        le_mul_of_one_le_left (add_nonneg hw0 (hw0.trans hw)) hP1
  change termD X Y H P n = termD X Y H' P n
  unfold termD
  refine setIntegral_congr_fun (measurableSet_Ioc.inter (measurableSet_majorArcs R0 P))
    fun α hα => ?_
  rw [BlockSplit628.Ioc_inter_majorArcs_eq hP1 hs0] at hα
  obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hα
  obtain ⟨hv, hα⟩ := Set.mem_iUnion.mp hv
  rw [BlockSplit628.S1star_on_arc hv hw hsum hα.2,
    BlockSplit628.S1star_on_arc hv hw' hsum' hα.2,
    BlockSplit628.S2star_on_arc hv hw hsum hα.2,
    BlockSplit628.S2star_on_arc hv hw' hsum' hα.2]


/-- LEAF. Class EASY. P0088 pages 5 and 6, displays 16, 19 and 20.
CONDITIONAL ON h19, the mean square of the square discrepancy on the
major arcs. Cauchy's inequality gives the contribution in display 20. -/
theorem major_termB_of_square_mean_square {X Y H P D : ℝ} (hXY : Y ≤ X)
    (hY : 1 ≤ Y) (hP : 0 < P) (hD : 0 ≤ D) (n : ℕ)
    (h19 : (∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs H P,
      ‖roughSum Y P α - S2star Y H P α‖ ^ 2) ≤ D * P ^ (-(1 / 2 : ℝ))) :
    ‖termB X Y H P n‖ ≤ Real.sqrt (2 * D) * Real.sqrt Y * P ^ (-(1 / 4 : ℝ)) :=
  prime_pair_integral_le (sub_nonneg.mpr hXY) hY Set.inter_subset_left
    (fun α => roughSum Y P α - S2star Y H P α)
    ((roughSum_memLp_top Y P).sub (S2star_memLp_top Y H P)) hD h19 hP n

/-- LEAF. Class MEDIUM. P0088 pages 6 and 7, displays 20, 24, 26, 27 and 28.
For epsilon at most seven eighteenths, the low block major bound is
CONDITIONAL ON h19 and h26. These are the square mean square and prime
character correction. The prime correction is needed only at the maximal length. -/
theorem low_theta_major_of_character_corrections (A B ε η C20 C26 : ℝ)
    (hB : 0 < B) (hBA : 2 * A ≤ B) (hε : 0 < ε) (hεmax : ε ≤ 7 / 18) (hη : 0 < η)
    (hC20 : 0 ≤ C20)
    (h19 : ∀ᶠ X : ℝ in atTop, ∀ H : ℝ,
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      let Y := windowY X ε
      let P := Real.log X ^ B
      (∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs H P,
        ‖roughSum Y P α - S2star Y H P α‖ ^ 2) ≤ C20 * P ^ (-(1 / 2 : ℝ)))
    (h26 : ∀ᶠ X : ℝ in atTop, ∀ n : ℕ,
      let Y := windowY X ε
      let P := Real.log X ^ B
      ‖termD X Y (Y * P ^ (-4 : ℤ)) P n‖ ≤
        C26 * Real.sqrt Y * P ^ (-(1 / 4 : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ H : ℝ,
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) → ∀ n : ℕ,
        ‖majorError X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2 ≤
          C * windowY X ε / Real.log X ^ A := by
  obtain ⟨C27, hC27, h27⟩ := low_theta_inner_model_tail B ε η hB hε hεmax hη
  obtain ⟨D, hD, h24⟩ := low_theta_outer_model_mean_square B ε η hB hε hεmax hη
  let C := max (max (Real.sqrt (2 * C20)) C26) (max C27 (Real.sqrt (2 * D)))
  have hC : 0 < C := hC27.trans_le ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨(4 * C) ^ 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℝ), low_theta_major_decomposition B ε η hB.le hε hη,
    h19, h24, h26, h27, low_theta_inner_prime_transfer B ε η hB hε hη]
    with X hX h28 h19 h24 h26 h27 hprime
  intro H hlo hhi n
  let Y := windowY X ε
  let L := Real.log X
  let P := L ^ B
  have hX0 : 0 < X := by linarith
  have hL1 : 1 ≤ L := (Real.le_log_iff_exp_le hX0).2 (Real.exp_one_lt_three.le.trans hX)
  have hP : 0 < P := Real.rpow_pos_of_pos (by linarith) _
  have hY1 : 1 ≤ Y := Real.one_le_rpow (by linarith) (by positivity)
  have hYX : Y ≤ X := by
    change X ^ (7 / 12 + ε / 2 : ℝ) ≤ X
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X)
        (by linarith : 7 / 12 + ε / 2 ≤ 1)
  have h24' : ‖termC X Y H P n‖ ≤ Real.sqrt (2 * D) * Real.sqrt Y * P ^ (-(1 / 4 : ℝ)) :=
    prime_pair_integral_le (sub_nonneg.mpr hYX) hY1 Set.inter_subset_left
      (S2star Y H P) (S2star_memLp_top Y H P) hD.le (h24 H hlo hhi) hP n
  have hMono {c : ℝ} (hc : c ≤ C) :
      c * Real.sqrt Y * P ^ (-(1 / 4 : ℝ)) ≤ C * Real.sqrt Y * P ^ (-(1 / 4 : ℝ)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _))
      (Real.rpow_nonneg hP.le _)
  exact major_square_of_display28_bounds n hL1 (by linarith) hBA (h28 H hlo hhi n)
    ((major_termB_of_square_mean_square hYX hY1 hP hC20 n (h19 H hlo hhi)).trans
      (hMono ((le_max_left _ _).trans (le_max_left _ _))))
    (h24'.trans (hMono ((le_max_right _ _).trans (le_max_right _ _))))
    (by
      rw [hprime H hlo hhi n]
      exact (h26 n).trans (hMono ((le_max_right _ _).trans (le_max_left _ _))))
    ((h27 H hlo hhi n).trans (hMono ((le_max_left _ _).trans (le_max_right _ _))))


/-- LEAF. Class EASY. P0088 page 4 display 14 and page 5 hypothesis A2.2.
The low block supplies the same short square windows as the higher block.
The frequency width qQ lies between Y to the five eighths and the block
ceiling. The lower power absorbs the additional logarithmic division. -/
theorem low_theta_square_widths (B ε η : ℝ) (hB : 0 < B) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, 3 ≤ X ∧ (Real.log X ^ B) ^ (4 : ℕ) ≤ windowY X ε ^ (1 / 20 : ℝ) ∧
      ∀ H : ℝ,
        windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
          windowY X ε ^ (5 / 8 : ℝ) ≤ (q : ℝ) * (H / Real.log X ^ B) ∧
          (q : ℝ) * (H / Real.log X ^ B) ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) := by
  filter_upwards [blockSquareWidth_eventually B ε hB hε,
    low_theta_log_slack B ε η (5 / 8) B 1 hε (by linarith) one_pos] with X hwidth hlo'
  refine ⟨hwidth.1, hwidth.2.1, ?_⟩
  intro H hlo hhi q hq hqP
  have hlog : 0 < Real.log X := Real.log_pos (by linarith [hwidth.1])
  have hP : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hlog _
  have h₁ : windowY X ε ^ (5 / 8 : ℝ) ≤ H / Real.log X ^ B := by
    apply (le_div_iff₀ hP).2
    simpa only [one_mul] using hlo'.2.trans hlo
  have hH : 0 ≤ H / Real.log X ^ B :=
    (Real.rpow_nonneg (Real.rpow_nonneg (by linarith [hwidth.1]) _) _).trans h₁
  refine ⟨h₁.trans (le_mul_of_one_le_left hH (by exact_mod_cast hq)), ?_⟩
  calc
    _ ≤ Real.log X ^ B * (H / Real.log X ^ B) := mul_le_mul_of_nonneg_right hqP hH
    _ = H := by field_simp
    _ ≤ _ := hhi


/-- LEAF. Class EASY. P0088 pages 5 and 15, hypothesis A2.2.
On the low block the character defect has the required square bound
for the short relative windows whose length is at most Y to the three fifths. -/
theorem low_theta_a22_short_relative (B ε η : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hεmax : ε ≤ 7 / 18) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ H : ℝ,
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ χ : DirichletCharacter ℂ q, ∀ δ : ℝ, 0 ≤ δ →
          δ * windowY X ε ≤ windowY X ε ^ (3 / 5 : ℝ) →
          let Y := windowY X ε
          let P := Real.log X ^ B
          let z0 := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
          relativeSquareEnergy Y δ
            (squareCharacterCoefficient χ (roughWeight z0)
              (fun m => (f2Weight z0 (m : ℝ) : ℂ))) ≤
            36 * ((q : ℝ) * (H / P)) ^ 2 * P ^ (-4 : ℤ) := by
  obtain ⟨X0, hcoeff⟩ := eventual_square_defect_bound B ε hB hε hεmax
  filter_upwards [low_theta_square_widths B ε η hB hε hη, eventually_ge_atTop X0]
    with X hX hX0
  intro H hlo hhi q hq hqP χ δ hδ hshort
  have hY : 1 ≤ windowY X ε := Real.one_le_rpow (by linarith [hX.1]) (by positivity)
  have hP : 0 < Real.log X ^ B := Real.rpow_pos_of_pos (Real.log_pos (by linarith [hX.1])) _
  refine relativeSquareEnergy_short_le hY hδ hshort ((hX.2.2 H hlo hhi q hq hqP).1)
    hP hX.2.1 ?_
  intro m hm
  exact hcoeff X hX0 χ m hm


/-- LEAF. Class EASY. P0088 page 15, the short interval input A1.2.
When the window exponent is below one, the global Siegel Walfisz error
scale exceeds every fixed multiple of the required window error.
This compares the bounds supplied by the two estimates. -/
theorem global_sw_scale_exceeds_short_interval {ε A c K C : ℝ}
    (hε : ε < 5 / 6) (hA : 0 ≤ A) (hc : 0 < c) (hK : 0 < K) (hC : 0 < C) :
    ∀ᶠ X : ℝ in atTop,
      C * windowY X ε / Real.log X ^ A <
        K * (X * Real.exp (-c * Real.sqrt (Real.log X))) := by
  let s : ℝ := 7 / 12 + ε / 2
  let d : ℝ := 1 - s
  have hd : 0 < d := by dsimp [d, s]; linarith
  have hGain := (tendsto_rpow_atTop (half_pos hd)).eventually
    (eventually_ge_atTop (C / K))
  filter_upwards [hGain, eventually_ge_atTop (3 : ℝ),
    eventually_ge_atTop (Real.exp ((2 * c / d) ^ 2 + 1))] with X hGain hX hXL
  have hX0 : 0 < X := by linarith
  have hLog := (Real.le_log_iff_exp_le hX0).2 hXL
  have hL1 : 1 ≤ Real.log X := by linarith [sq_nonneg (2 * c / d)]
  have hL : 0 < Real.log X := by linarith
  have hroot : 2 * c / d < Real.sqrt (Real.log X) :=
    (Real.lt_sqrt (by positivity)).2 (by linarith)
  have hcost : c * Real.sqrt (Real.log X) < d / 2 * Real.log X := by
    have hp := (div_lt_iff₀ hd).1 hroot
    have h := mul_lt_mul_of_pos_right hp (Real.sqrt_pos.2 hL)
    nlinarith [Real.sq_sqrt hL.le]
  have hglobal : X ^ (s + d / 2) < X * Real.exp (-c * Real.sqrt (Real.log X)) := by
    calc
      _ = Real.exp (Real.log X * (s + d / 2)) := Real.rpow_def_of_pos hX0 _
      _ < Real.exp (Real.log X + -c * Real.sqrt (Real.log X)) := by
        apply Real.exp_lt_exp.mpr
        dsimp only [d] at hcost ⊢
        nlinarith
      _ = _ := by rw [Real.exp_add, Real.exp_log hX0]
  have hY : windowY X ε = X ^ s := rfl
  have hYP : 0 ≤ X ^ s := Real.rpow_nonneg hX0.le _
  have hlogA : 1 ≤ Real.log X ^ A := Real.one_le_rpow hL1 hA
  calc
    _ ≤ C * X ^ s := by rw [hY]; exact div_le_self (by positivity) hlogA
    _ ≤ (K * X ^ (d / 2)) * X ^ s :=
      mul_le_mul_of_nonneg_right (by simpa [mul_comm] using (div_le_iff₀ hK).1 hGain) hYP
    _ = K * X ^ (s + d / 2) := by rw [Real.rpow_add hX0 s (d / 2)]; ring
    _ < _ := mul_lt_mul_of_pos_left hglobal hK


/-- LEAF. Class EASY. P0088 page 15 display 52.
The Buchstab identity uses a cutoff exponent independent of the exponent
defining Y. The lower bound of the square window supplies the size test on m. -/
theorem display52_with_auxiliary_cutoff {Y P ρ : ℝ}
    (hY : 1 ≤ Y) (hP : 2 ≤ P) (hρ : 0 < ρ)
    (hz : Y ^ (1 / 6 + ρ / 2) ≤ Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) :
    ∀ m ∈ squareWindow Y,
      roughWeight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) m =
        roughWeight (Y ^ (1 / 6 + ρ / 2)) m -
          ∑ p ∈ (Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
              Y ^ (1 / 6 + ρ / 2) ≤ (p : ℝ) ∧
              (p : ℝ) < Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) ∧ p ∣ m),
            roughWeight (Y ^ (1 / 6 + ρ / 2)) (m / p) := by
  intro m hm
  have hY0 : 0 < Y := by linarith
  have hP0 : 0 < P := by linarith
  have hmwin := (Finset.mem_filter.mp hm).2
  have hroot := Real.sqrt_pos.2 hY0
  apply Eq33RouteD.buchstab_core _ _ m (Real.rpow_nonneg hY0.le _) hz
  · refine hmwin.2.trans_le ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hY (by push_cast; linarith)
  · have hPow : (Y ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = Real.sqrt Y := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le, Real.sqrt_eq_rpow]
      norm_num
    have hInv : P ^ (-2 : ℤ) ≤ 1 / 4 := by
      rw [zpow_neg, zpow_ofNat, one_div]
      apply inv_anti₀ (by norm_num)
      nlinarith
    have hInv0 : 0 ≤ P ^ (-2 : ℤ) := (zpow_pos hP0 _).le
    have hsq : (P ^ (-2 : ℤ)) ^ (2 : ℕ) ≤ 1 / 2 :=
      (pow_le_pow_left₀ hInv0 hInv 2).trans (by norm_num)
    rw [mul_pow, hPow]
    exact (mul_le_mul_of_nonneg_left hsq hroot.le).trans (by linarith [hmwin.1])
  · exact_mod_cast ((half_pos hroot).trans_le hmwin.1)

/-- LEAF. Class EASY. P0088 pages 4 and 15, displays 10 and 52.
The literal upper endpoint in display 52 changes the finite identity
under the roughness convention of display 10. At m equal to nine, a
cutoff of three retains its prime factor three. -/
theorem display52_literal_upper_endpoint_witness :
    roughWeight 3 9 ≠ roughWeight (5 / 2) 9 -
      ∑ p ∈ (Finset.range 10).filter (fun p : ℕ =>
        p.Prime ∧ (5 / 2 : ℝ) < p ∧ (p : ℝ) ≤ 3 ∧ p ∣ 9),
        roughWeight (5 / 2) (9 / p) := by
  have hdiv9 {p : ℕ} (hp : p.Prime) (hd : p ∣ 9) : p = 3 := by
    have hp' : p ∣ 3 * 3 := hd
    rcases hp.dvd_mul.mp hp' with h | h
    all_goals exact (Nat.dvd_prime (by decide : Nat.Prime 3)).mp h |>.resolve_left hp.ne_one
  have hdiv3 {p : ℕ} (hp : p.Prime) (hd : p ∣ 3) : p = 3 :=
    (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd |>.resolve_left hp.ne_one
  have h9 : roughWeight 3 9 = 1 := by
    unfold roughWeight
    split_ifs with h
    · rfl
    · exact False.elim (h (fun p hp hd => by rw [hdiv9 hp hd]; norm_num))
  have h9' : roughWeight (5 / 2) 9 = 1 := by
    unfold roughWeight
    split_ifs with h
    · rfl
    · exact False.elim (h (fun p hp hd => by rw [hdiv9 hp hd]; norm_num))
  have h3 : roughWeight (5 / 2) 3 = 1 := by
    unfold roughWeight
    split_ifs with h
    · rfl
    · exact False.elim (h (fun p hp hd => by rw [hdiv3 hp hd]; norm_num))
  have hS : ((Finset.range 10).filter (fun p : ℕ =>
      p.Prime ∧ (5 / 2 : ℝ) < p ∧ (p : ℝ) ≤ 3 ∧ p ∣ 9)) = {3} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hp, _, _, hd⟩
      exact hdiv9 hp hd
    · rintro rfl
      norm_num
  rw [h9, h9', hS, Finset.sum_singleton, show (9 / 3 : ℕ) = 3 by decide, h3]
  norm_num

set_option maxHeartbeats 1100000 in
/-- LEAF. Class MEDIUM. P0088 pages 10 to 12 and page 15 display 52.
The second sum on one dyadic prime block uses the same three divisor ranges
with the independent auxiliary cutoff. Only the square-root margin, the
relative log bounds and the cutoff product enter the three estimates. -/
theorem low_theta_prime_cofactor_dyadic (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∀ η ρ : ℝ, 0 < ρ → ρ / 2 < η → ρ < 1 / 6 →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, 1 ≤ M →
        (∫ t in windowY X ε / 4..(windowY X ε - H),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + ρ / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (windowY X ε ^ (1 / 6 + ρ / 2)) (m / p)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  have hA4 : 0 < A + 4 := by linarith
  have hA12 : 0 < A + 12 := by linarith
  obtain ⟨B1, _, t1⟩ := cofactor_typeI628 (A + 4) hA4
  obtain ⟨B2, _, t2⟩ := cofactor_typeII628 (A + 12) hA12
  let B0 : ℝ := max B1 (max B2 1)
  have hB01 : 1 ≤ B0 := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨2 * B0, by linarith, ?_⟩
  intro B hB ε hε hεmax η ρ hρ hρη hρ6
  have hb : B0 ≤ B / 2 := by linarith
  have hBtwo : 2 ≤ B := by linarith
  have hb1 : B1 ≤ B / 2 := (le_max_left _ _).trans hb
  have hb2 : B2 ≤ B / 2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
  obtain ⟨C1, x1, hC1, hx1, k1⟩ := t1 (B / 2) hb1
  obtain ⟨C2, x2, hC2, hx2, k2⟩ := t2 (B / 2) hb2
  obtain ⟨T, hbulk⟩ := Filter.eventually_atTop.mp
    (low_theta_cutoff_parameters B ε η ρ (by linarith) hε hρ hρη hρ6)
  have hT : 3 ≤ T := (hbulk T le_rfl).1
  let K1 : ℝ := 2 * (2 : ℝ) ^ (A + 4) * C1
  let K2 : ℝ := 2 * (2 : ℝ) ^ (A + 12) * C2
  let K3 : ℝ := (9 * 5 ^ (8 : ℕ)) * K2
  let C : ℝ := max (9 * K1) (max K2 K3)
  let T0 : ℝ := max x1 x2
  let T1 : ℝ := Real.exp (12 * Real.log 4 + 4)
  let X0 : ℝ := max T (max (T0 ^ 2) T1)
  have hK1 : 0 < K1 := by dsimp [K1]; positivity
  have hK2 : 0 < K2 := by dsimp [K2]; positivity
  have hC : 0 < C := lt_of_lt_of_le (mul_pos (by norm_num) hK1) (le_max_left _ _)
  refine ⟨9 * C, X0, by positivity, (by linarith [hT.trans (le_max_left T (max (T0 ^ 2) T1))]), ?_⟩
  intro X H hX hlo hhi α q a hcop hqP hqQ hclose M _
  have hXT : T ≤ X := (le_max_left _ _).trans hX
  have hX3 : 3 ≤ X := hT.trans hXT
  have hX0 : 0 < X := by linarith
  have hX1 : 1 < X := by linarith
  have hT0 : T0 ^ 2 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hT1 : T1 ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
  have ht0 : 0 ≤ T0 := by dsimp [T0]; linarith [hx1.trans (le_max_left x1 x2)]
  have hx0 : T0 ≤ Real.sqrt X := (Real.le_sqrt ht0 hX0.le).2 hT0
  obtain ⟨_, hP2, hz2, _, hcut⟩ := hbulk X hXT
  have hcut := hcut.trans hlo
  obtain ⟨hroot, hH4, _⟩ := low_theta_rough_geometry hX3 hε hP2 hz2 hcut hhi
  have hH := (Real.sqrt_pos.2 (Real.rpow_pos_of_pos (by linarith : 0 < X) _)).trans_le hroot
  let Y := windowY X ε
  let z : ℝ := Y ^ (1 / 6 + ρ / 2)
  let P : ℝ := Real.log X ^ B
  let P' : ℝ := Real.log X ^ (B / 2)
  let Z : ℝ := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  let U : ℝ := 2 * Y ^ (1 / 4 : ℝ) / P
  let V : ℝ := H / (Real.sqrt Y * P)
  let EI : ℝ := K1 * H ^ 2 / Real.log X ^ (A + 4)
  let EII : ℝ := K2 * H ^ 2 / Real.log X ^ (A + 12)
  have hL : 0 < Real.log X := Real.log_pos hX1
  have hL4 : 4 ≤ Real.log X := by
    have hh := (Real.le_log_iff_exp_le hX0).2 hT1
    linarith [Real.log_pos (show (1 : ℝ) < 4 by norm_num)]
  have hL1 : 1 ≤ Real.log X := by linarith
  have hP'4 : 4 ≤ P' := by
    refine hL4.trans ?_
    rw [← Real.rpow_one (Real.log X)]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hP'0 : 0 < P' := by linarith
  have hP0 : 0 < P := Real.rpow_pos_of_pos hL _
  have hPmargin : 4 * P' ≤ P := by
    have hP2 : P' ^ 2 = P := by
      dsimp [P', P]
      rw [← Real.rpow_two, ← Real.rpow_mul hL.le, show (B / 2) * 2 = B by ring]
    rw [← hP2, pow_two]
    exact mul_le_mul_of_nonneg_right hP'4 hP'0.le
  have hPP' : P' ≤ P := by linarith
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1.le (by linarith)
  have hY0 : 0 < Y := zero_lt_one.trans_le hY1
  have hab : Y / 4 ≤ Y - H := by linarith
  have hYX : Y ≤ X := by
    change X ^ (7 / 12 + ε / 2) ≤ X
    calc _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith)
      _ = X := Real.rpow_one X
  have hz1 : 1 ≤ z := (by norm_num : (1 : ℝ) ≤ 2).trans hz2
  have hZ0 : 0 ≤ Z := by dsimp [Z]; positivity
  have hs : 0 < Real.sqrt Y := Real.sqrt_pos.2 hY0
  have hPz : P * z ≤ V := by
    refine (le_div_iff₀ (mul_pos hs hP0)).2 ?_
    convert hcut using 1
    ring
  have hV1 : 1 < V := by
    have hP2 : 2 ≤ P := by linarith
    have hh : 2 * 1 ≤ P * z := mul_le_mul hP2 hz1 zero_le_one hP0.le
    linarith
  have hsH : Real.sqrt Y ≤ H := hroot
  have hq0 : 0 < q := by exact_mod_cast hP0.trans hqP
  have happ := display41_of_minor hq0 hqQ hclose
  have hEI : 0 ≤ EI := by dsimp [EI]; positivity
  have hEII : 0 ≤ EII := by dsimp [EII]; positivity
  have hbase (x : ℝ) (hxl : Y / 4 ≤ x) (hxu : x ≤ Y) :
      0 < x ∧ x1 ≤ x ∧ x2 ≤ x ∧ Real.sqrt x ≤ H ∧ H ≤ x ∧
      Real.log X / 2 ≤ Real.log x ∧
      0 < Real.log x ^ (B / 2) ∧ Real.log x ^ (B / 2) ≤ P' ∧
      Real.log x ^ (B / 2) ≤ (q : ℝ) ∧ (q : ℝ) ≤ H / Real.log x ^ (B / 2) := by
    have hYlo : X ^ (7 / 12 : ℝ) ≤ Y :=
      Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith)
    obtain ⟨hx, hxx, hlog1, hlog2⟩ :=
      block_quarter_log_bounds hX3 hT1 hYlo hYX hxl hxu
    have hlog : 0 < Real.log x := lt_of_lt_of_le (by linarith) hlog1
    have hp : 0 < Real.log x ^ (B / 2) := Real.rpow_pos_of_pos hlog _
    have hp' : Real.log x ^ (B / 2) ≤ P' :=
      Real.rpow_le_rpow hlog.le hlog2 (by linarith)
    have hqQ' := hqQ.trans (div_le_div_of_nonneg_left hH.le hp (hp'.trans hPP'))
    exact ⟨hx, (le_max_left _ _).trans (hx0.trans hxx), (le_max_right _ _).trans (hx0.trans hxx),
      (Real.sqrt_le_sqrt hxu).trans hsH, hH4.trans hxl, hlog1, hp, hp',
      hp'.trans (hPP'.trans hqP.le), hqQ'⟩
  have hhalfI (x R : ℝ) (hxl : Y / 4 ≤ x) (hxu : x ≤ Y) (hR : 1 ≤ R) (hRU : R ≤ U)
      (c : ℕ → ℂ) (hc : ∀ n : ℕ, ‖c n‖ ≤ (n.divisors.card : ℝ)) :
      quadraticEnergy (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)) H α x (2 * x)
        (fun n => ∑ m ∈ n.divisors.filter (fun m : ℕ => R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R), c m) ≤
        (2 : ℝ) ^ (A + 4) * C1 * H ^ 2 / Real.log X ^ (A + 4) := by
    obtain ⟨hx, hx1', _, _, hHx, hlog, hp0, hp', hq1, hq2⟩ := hbase x hxl hxu
    have hsh : Real.sqrt x * Real.log x ^ (B / 2) ≤ H := by
      have hP1 : 1 ≤ P := by linarith
      have hPP2 : P ≤ P ^ 2 := by nlinarith [mul_nonneg hP0.le (sub_nonneg.mpr hP1)]
      calc
        _ ≤ Real.sqrt Y * P ^ 2 :=
          mul_le_mul (Real.sqrt_le_sqrt hxu) ((hp'.trans hPP').trans hPP2) hp0.le hs.le
        _ ≤ z * Real.sqrt Y * P ^ 2 := by
          simpa only [one_mul] using
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz1 hs.le) (sq_nonneg P))
        _ ≤ H := hcut
    have hquarter : Y ^ (1 / 4 : ℝ) ≤ 2 * x ^ (1 / 4 : ℝ) := by
      have h4 : (4 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
        calc _ ≤ (4 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = _ := by rw [← Real.sqrt_eq_rpow]; norm_num
      calc
        _ ≤ (4 * x) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hY0.le (by linarith) (by norm_num)
        _ = (4 : ℝ) ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) hx.le
        _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by positivity)
    have hU : U ≤ x ^ (1 / 4 : ℝ) / Real.log x ^ (B / 2) := by
      apply (le_div_iff₀ hp0).2
      dsimp only [U]
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hP0).2
      calc
        _ ≤ (4 * x ^ (1 / 4 : ℝ)) * Real.log x ^ (B / 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hp0.le
        _ ≤ (4 * x ^ (1 / 4 : ℝ)) * P' :=
          mul_le_mul_of_nonneg_left hp' (by positivity)
        _ = x ^ (1 / 4 : ℝ) * (4 * P') := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hPmargin (by positivity)
    exact (k1 x H hx1' hsh hHx α q a hcop hq1 hq2 happ R hR (hRU.trans hU) c hc).trans
      (cofactor_log_bound hX1 hA4.le hC1.le hlog)
  have hTypeI (R : ℝ) (hR : 1 ≤ R) (hRU : R ≤ U) (c : ℕ → ℂ)
      (hc : ∀ n : ℕ, ‖c n‖ ≤ (n.divisors.card : ℝ)) :
      cofactorEnergy Y H α (Y / 4) (Y - H)
        (fun n => ∑ m ∈ n.divisors.filter (fun m : ℕ => R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R), c m) ≤ EI := by
    refine (cofactorEnergy_of_halves _ hY0 hH.le hH4
      (hhalfI (Y / 4) R le_rfl (by linarith) hR hRU c hc)
      (hhalfI (Y / 2) R (by linarith) (by linarith) hR hRU c hc)).trans_eq ?_
    dsimp [EI, K1]
    ring
  have hhalfII (x R : ℝ) (hxl : Y / 4 ≤ x) (hxu : x ≤ Y) (hRP : P' ≤ R) (hRV : R ≤ V)
      (c d : ℕ → ℂ) (hc : ∀ n : ℕ, ‖c n‖ ≤ (n.divisors.card : ℝ) ^ 2)
      (hd : ∀ n : ℕ, ‖d n‖ ≤ (n.divisors.card : ℝ) ^ 2) :
      quadraticEnergy (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)) H α x (2 * x)
        (fun n => ∑ m ∈ n.divisors.filter (fun m : ℕ => R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R),
          c m * d (n / m)) ≤ (2 : ℝ) ^ (A + 12) * C2 * H ^ 2 / Real.log X ^ (A + 12) := by
    obtain ⟨hx, _, hx2', hsh, hHx, hlog, hp0, hp', hq1, hq2⟩ := hbase x hxl hxu
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
    have hR0 : 0 ≤ R := (hP'0.trans_le hRP).le
    have hr : R ≤ H / Real.sqrt x / Real.log x ^ (B / 2) := by
      rw [le_div_iff₀ hp0, le_div_iff₀ hsx]
      calc
        _ ≤ (R * P) * Real.sqrt Y :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hp'.trans hPP') hR0)
            (Real.sqrt_le_sqrt hxu) hsx.le (by positivity)
        _ ≤ (V * P) * Real.sqrt Y :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRV hP0.le) hs.le
        _ = H := by dsimp [V]; field_simp
    exact (k2 x H hx2' hsh hHx α q a hcop hq1 hq2 happ R (hp'.trans hRP) hr c d hc hd).trans
      (cofactor_log_bound hX1 hA12.le hC2.le hlog)
  have hTypeII (R : ℝ) (hRP : P' ≤ R) (hRV : R ≤ V) (c d : ℕ → ℂ)
      (hc : ∀ n : ℕ, ‖c n‖ ≤ (n.divisors.card : ℝ) ^ 2)
      (hd : ∀ n : ℕ, ‖d n‖ ≤ (n.divisors.card : ℝ) ^ 2) :
      cofactorEnergy Y H α (Y / 4) (Y - H)
        (fun n => ∑ m ∈ n.divisors.filter (fun m : ℕ => R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R),
          c m * d (n / m)) ≤ EII := by
    refine (cofactorEnergy_of_halves _ hY0 hH.le hH4
      (hhalfII (Y / 4) R le_rfl (by linarith) hRP hRV c d hc hd)
      (hhalfII (Y / 2) R (by linarith) (by linarith) hRP hRV c d hc hd)).trans_eq ?_
    dsimp [EII, K2]
    ring
  have hcase1 (j : ℕ) (hj : (2 : ℝ) ^ j ≤ P) :
      cofactorEnergy Y H α (Y / 4) (Y - H) (cofactorMoebiusWeight z Z M ((2 : ℝ) ^ j)) ≤
        (9 * K1) * H ^ 2 / Real.log X ^ (A + 2) := by
    have hU : Z * (2 * (2 : ℝ) ^ j) ≤ U := by
      calc
        _ ≤ Z * (2 * P) := mul_le_mul_of_nonneg_left (by linarith) hZ0
        _ = U := by
          dsimp [Z, U]
          rw [zpow_neg, zpow_ofNat]
          field_simp
    have he := cofactor_small_divisor628 Y H α z Z M U (9 * Real.log X ^ 2 * EI) j hY0 hU
      (fun c hc hcs => cofactor_typeI_initial c hX3 hYX hab hEI
        (fun n hn => (hcs n hn).2) (fun R hR hr => hTypeI R hR hr c hc))
    refine he.trans_eq ?_
    dsimp [EI]
    rw [show A + 4 = (A + 2) + 2 by ring, Real.rpow_add hL, Real.rpow_two]
    have hn := (Real.rpow_pos_of_pos hL (A + 2)).ne'
    field_simp
  have htau (c : ℕ → ℂ) (hc : ∀ n : ℕ, ‖c n‖ ≤ (n.divisors.card : ℝ)) (n : ℕ) :
      ‖c n‖ ≤ (n.divisors.card : ℝ) ^ 2 := by
    by_cases hn : n = 0
    · simpa [hn] using hc n
    · have h1 : (1 : ℝ) ≤ n.divisors.card := by
        exact_mod_cast Finset.card_pos.mpr (Nat.nonempty_divisors.mpr hn)
      exact (hc n).trans (by nlinarith)
  have hcase2 (j : ℕ) (hjP : P < (2 : ℝ) ^ j) (hjV : (2 : ℝ) ^ j ≤ V) :
      cofactorEnergy Y H α (Y / 4) (Y - H) (cofactorMoebiusWeight z Z M ((2 : ℝ) ^ j)) ≤
        K2 * H ^ 2 / Real.log X ^ (A + 2) := by
    refine (cofactor_middle_divisor628 Y H α z Z M EII j hY0 ?_).trans ?_
    · intro c d hc hcs hd
      refine Eq.trans_le ?_ (hTypeII _ (hPP'.trans hjP.le) hjV c d (htau c hc) (htau d hd))
      congr 1
      funext n
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hh : (2 : ℝ) ^ j ≤ (m : ℝ) ∧ (m : ℝ) < 2 * 2 ^ j
      · simp [hh]
      · have h0 : c m = 0 := by by_contra h; exact hh (hcs m h)
        simp [hh, h0]
    · exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hL _)
        (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
  have hcase3 (D : ℝ) (hD : V ≤ D) :
      cofactorEnergy Y H α (Y / 4) (Y - H) (cofactorMoebiusWeight z Z M D) ≤
        K3 * H ^ 2 / Real.log X ^ (A + 2) := by
    have hc := cofactor_large_divisor628 (α := α) (Z := Z) (M := M) hX3 hY1 hab hYX
      (zero_lt_one.trans_le hz1)
      hV1 hD hPz (show 2 * P' ≤ P by linarith) hEII
    refine (hc ?_).trans_eq ?_
    · intro R hRP hRV c d hc0 hc hd
      have hc' (n : ℕ) : ‖c n‖ ≤ (n.divisors.card : ℝ) ^ 2 := by
        by_cases hn : n = 0
        · simp [hn, hc0]
        · have hn1 : (1 : ℝ) ≤ n.divisors.card := by
            exact_mod_cast Finset.card_pos.mpr (Nat.nonempty_divisors.mpr hn)
          exact (hc n).trans (by nlinarith)
      exact hTypeII R hRP.le hRV c d hc' hd
    · dsimp [EII, K3]
      rw [show A + 12 = (A + 2) + (↑(10 : ℕ) : ℝ) by norm_num; ring,
        Real.rpow_add hL, Real.rpow_natCast]
      have hn := (Real.rpow_pos_of_pos hL (A + 2)).ne'
      field_simp
  have hfactor : 0 ≤ H ^ 2 / Real.log X ^ (A + 2) := by positivity
  have hmono {c : ℝ} (hc : c ≤ C) :
      c * H ^ 2 / Real.log X ^ (A + 2) ≤ C * H ^ 2 / Real.log X ^ (A + 2) := by
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_right hc hfactor
  have hcase (j : ℕ) :
      cofactorEnergy Y H α (Y / 4) (Y - H) (cofactorMoebiusWeight z Z M ((2 : ℝ) ^ j)) ≤
        C * H ^ 2 / Real.log X ^ (A + 2) := by
    by_cases hjP : (2 : ℝ) ^ j ≤ P
    · exact (hcase1 j hjP).trans (hmono (le_max_left _ _))
    · by_cases hjV : (2 : ℝ) ^ j ≤ V
      · exact (hcase2 j (lt_of_not_ge hjP) hjV).trans
          (hmono ((le_max_left _ _).trans (le_max_right _ _)))
      · exact (hcase3 _ (le_of_lt (lt_of_not_ge hjV))).trans
          (hmono ((le_max_right _ _).trans (le_max_right _ _)))
  exact cofactorEnergy_of_dyadic hX3 hYX hab hC.le hcase


/-- LEAF. Class MEDIUM. P0088 page 11 Lemma 3.4 and page 15 display 52.
The first sum uses the established unit estimates at Y over four and
Y over two. The upper endpoint uses the bounded coefficient estimate. -/
theorem low_theta_rough_first_sum (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∀ η ρ : ℝ, 0 < ρ → ρ / 2 < η → ρ < 1 / 6 →
      ∃ C X0 : ℝ, 0 < C ∧ 3 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X →
        windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        cofactorEnergy (windowY X ε) H α (windowY X ε / 4) (windowY X ε)
          (roughWeight (windowY X ε ^ (1 / 6 + ρ / 2))) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨b, hb, hUnit⟩ := lower_half_unit_from_cases A hA
  obtain ⟨C, x0, hC, hx0, hUnit⟩ := hUnit b le_rfl
  let B0 : ℝ := max (4 * b + A + 12) (max 1 (A / 4))
  refine ⟨B0, zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro B hB ε hε hεmax η ρ hρ hρη hρ6
  have hB1 : 1 ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans hB
  have hBPhase : 4 * b + A + 12 ≤ B := (le_max_left _ _).trans hB
  have hBA : A / 4 ≤ B := ((le_max_right _ _).trans (le_max_right _ _)).trans hB
  obtain ⟨T, hparams⟩ := Filter.eventually_atTop.mp
    (low_theta_cutoff_parameters B ε η ρ (by linarith) hε hρ hρη hρ6)
  obtain ⟨S, hpow⟩ := Filter.eventually_atTop.mp
    (low_theta_log_slack B ε η (3 / 5) 0 1 hε (by linarith) one_pos)
  let E : ℝ := Real.exp (12 * Real.log 4 + 4)
  let X0 : ℝ := max (max T S) (max (x0 ^ 2) E)
  have hX0 : 3 ≤ X0 := (hparams T le_rfl).1.trans
    ((le_max_left T S).trans (le_max_left _ _))
  refine ⟨2 * ((2 : ℝ) ^ A * C) + 4, X0, by positivity, hX0, ?_⟩
  intro X H hX hlo hhi α q a hcop hqlo hqhi hclose
  let Y := windowY X ε
  let P := Real.log X ^ B
  let z := Y ^ (1 / 6 + ρ / 2)
  have hX3 := hX0.trans hX
  have hX1 : 1 < X := by linarith
  have hXpos : 0 < X := by linarith
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hXpos _
  have hYlo : X ^ (7 / 12 : ℝ) ≤ Y :=
    Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith)
  have hYX : Y ≤ X := by
    change X ^ (7 / 12 + ε / 2 : ℝ) ≤ X
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith : 7 / 12 + ε / 2 ≤ 1)
  have hE : E ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
  have hW : x0 ^ 2 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hWs : x0 ≤ Real.sqrt X := (Real.le_sqrt (by linarith) hXpos.le).2 hW
  have hT : T ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hS : S ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  obtain ⟨_, hP2, hz2, _, hz⟩ := hparams X hT
  have hzH := hz.trans hlo
  obtain ⟨hroot, hH4, _⟩ := low_theta_rough_geometry hX3 hε hP2 hz2 hzH hhi
  have hH0 : 0 ≤ H := (Real.sqrt_nonneg Y).trans hroot
  have hY35 : Y ^ (3 / 5 : ℝ) ≤ H := by
    simpa only [one_mul, Real.rpow_zero, mul_one] using (hpow X hS).2.trans hlo
  have hqpos : 0 < q := by exact_mod_cast (by linarith : (0 : ℝ) < (q : ℝ))
  have hdir := display41_of_minor hqpos hqhi hclose
  have hbase (x : ℝ) (hxl : Y / 4 ≤ x) (hxu : x ≤ Y) :
      0 < x ∧ x0 ≤ x ∧ 0 < Real.log x ∧ Real.log X / 2 ≤ Real.log x ∧
        Real.log x ≤ Real.log X ∧ H ≤ x := by
    obtain ⟨hx, hxs, hlog, hlogs⟩ := block_quarter_log_bounds hX3 hE hYlo hYX hxl hxu
    exact ⟨hx, hWs.trans hxs, (half_pos (Real.log_pos hX1)).trans_le hlog,
      hlog, hlogs, hH4.trans hxl⟩
  have hphase (x D : ℝ) (hlog : 0 < Real.log x) (hle : Real.log x ≤ Real.log X)
      (hD : 0 ≤ D) (hDB : D ≤ B) :
      Real.log x ^ D ≤ (q : ℝ) ∧ (q : ℝ) ≤ H / Real.log x ^ D := by
    have hP' : Real.log x ^ D ≤ P := (Real.rpow_le_rpow hlog.le hle hD).trans
      (Real.rpow_le_rpow_of_exponent_le
        ((Real.le_log_iff_exp_le hXpos).2 (Real.exp_one_lt_three.le.trans hX3)) hDB)
    exact ⟨hP'.trans hqlo.le, hqhi.trans
      (div_le_div_of_nonneg_left hH0 (Real.rpow_pos_of_pos hlog _) hP')⟩
  have hcut (x D : ℝ) (hx : 0 < x) (hxY : x ≤ Y)
      (hlog : 0 < Real.log x) (hle : Real.log x ≤ Real.log X)
      (hD : 0 ≤ D) (hDB : D ≤ B) :
      z ≤ H / Real.sqrt x / Real.log x ^ (2 * D) := by
    have hL : 0 < Real.log X := Real.log_pos hX1
    have hL1 : 1 ≤ Real.log X :=
      (Real.le_log_iff_exp_le hXpos).2 (Real.exp_one_lt_three.le.trans hX3)
    have hpow : Real.log x ^ (2 * D) ≤ P ^ (2 : ℕ) := by
      have hr := (Real.rpow_le_rpow hlog.le hle (by positivity : 0 ≤ 2 * D)).trans
        (Real.rpow_le_rpow_of_exponent_le hL1 (show 2 * D ≤ 2 * B by linarith))
      rwa [mul_comm (2 : ℝ) B, Real.rpow_mul hL.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast] at hr
    have hz0 : 0 ≤ z := by positivity
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog _), le_div_iff₀ (Real.sqrt_pos.2 hx)]
    calc z * Real.log x ^ (2 * D) * Real.sqrt x =
        z * Real.sqrt x * Real.log x ^ (2 * D) := by ring
      _ ≤ z * Real.sqrt Y * P ^ (2 : ℕ) := by gcongr
      _ ≤ H := hzH
  have hhalf (x : ℝ) (hxl : Y / 4 ≤ x) (hxu : x ≤ Y) :
      quadraticEnergy (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)) H α x (2 * x)
        (roughWeight z) ≤ (2 : ℝ) ^ A * C * H ^ 2 / Real.log X ^ A := by
    obtain ⟨hx, hx0', hlog, hcomp, hlogle, hHx⟩ := hbase x hxl hxu
    obtain ⟨hq1, hq2⟩ := hphase x (4 * b + A + 12) hlog hlogle
      (by positivity) hBPhase
    have hxH := (Real.rpow_le_rpow hx.le hxu (by norm_num : (0 : ℝ) ≤ 3 / 5)).trans hY35
    exact (hUnit x H hx0' hxH hHx α q a hcop hq1 hq2 hdir z hz2
      (hcut x b hx hxu hlog hlogle hb.le (by linarith))).trans
      (cofactor_log_bound hX1 hA.le hC.le hcomp)
  have hInterior := cofactorEnergy_of_halves (roughWeight z) hY0 hH0 hH4
    (hhalf (Y / 4) le_rfl (by linarith)) (hhalf (Y / 2) (by linarith) (by linarith))
  have hInterior' : cofactorEnergy Y H α (Y / 4) (Y - H) (roughWeight z) ≤
      2 * ((2 : ℝ) ^ A * C) * H ^ 2 / Real.log X ^ A := by
    convert hInterior using 1
    ring
  have hXe : Real.exp 2 ≤ X := (Real.exp_le_exp.mpr (by
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)])).trans hE
  obtain ⟨hL1, hH2, hHsmall⟩ := upper_edge_parameters hXe hY0.le hB1 hhi
  have hEdge := square_energy_with_upper_edge (squareWindow Y)
    (fun m => roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)))
    hY0 hroot hH2 hHsmall hL1 hBA (show (0 : ℝ) ≤ 1 by norm_num)
    (fun m _ => by
      rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
      exact roughWeight_norm_le_one z m) hInterior'
  simp only [one_pow, mul_one] at hEdge
  exact hEdge


/-- LEAF. Class MEDIUM. P0088 page 15 display 52.
Combine the dyadic prime cofactor blocks in the interior and use the
two-prime coefficient bound at the upper edge. -/
theorem low_theta_rough_second_sum (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∀ η ρ : ℝ, 0 < ρ → ρ / 2 < η → ρ < 1 / 6 →
      ∃ C X0 : ℝ, 0 < C ∧ 3 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X →
        windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        cofactorEnergy (windowY X ε) H α (windowY X ε / 4) (windowY X ε)
          (fun m =>
            ∑ p ∈ (Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + ρ / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m),
              roughWeight (windowY X ε ^ (1 / 6 + ρ / 2)) (m / p)) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B', hB', hd⟩ := low_theta_prime_cofactor_dyadic (A + 2) (by linarith)
  let B0 : ℝ := max B' (max 1 (A / 4))
  refine ⟨B0, hB'.trans_le (le_max_left _ _), ?_⟩
  intro B hB ε hε hεmax η ρ hρ hρη hρ6
  have hB1 : 1 ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans hB
  have hBA : A / 4 ≤ B := ((le_max_right _ _).trans (le_max_right _ _)).trans hB
  obtain ⟨C, X1, hC, _, hd⟩ := hd B ((le_max_left _ _).trans hB) ε hε hεmax η ρ hρ hρη hρ6
  obtain ⟨X2, hp⟩ := Filter.eventually_atTop.mp
    (low_theta_cutoff_parameters B ε η ρ (by linarith) hε hρ hρη hρ6)
  let X0 : ℝ := max (max X1 X2) (Real.exp 2)
  have hX0 : 3 ≤ X0 := (hp X2 le_rfl).1.trans
    ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨9 * C + 16, X0, by positivity, hX0, ?_⟩
  intro X H hX hlo hhi α q a hcop hqlo hqhi hclose
  have hX1 : X1 ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hX2 : X2 ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hXe : Real.exp 2 ≤ X := (le_max_right _ _).trans hX
  have hX3 := hX0.trans hX
  have hXgt : 1 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos hXgt
  let Y := windowY X ε
  let P := Real.log X ^ B
  let z := Y ^ (1 / 6 + ρ / 2)
  let Z := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  let S (m : ℕ) := (Finset.range (m + 1)).filter
    (fun p : ℕ => p.Prime ∧ z ≤ (p : ℝ) ∧ (p : ℝ) < Z ∧ p ∣ m)
  let c (m : ℕ) := ∑ p ∈ S m, roughWeight z (m / p)
  have hY : 1 ≤ Y := Real.one_le_rpow hXgt.le (by positivity)
  have hY0 : 0 < Y := by linarith
  obtain ⟨_, hP2, hz2, _, hcut⟩ := hp X hX2
  obtain ⟨hroot, hH4, _⟩ := low_theta_rough_geometry hX3 hε hP2 hz2 (hcut.trans hlo) hhi
  obtain ⟨hL1, hH2, hHsmall⟩ := upper_edge_parameters hXe hY0.le hB1 hhi
  have hYX : Y ≤ X := by
    change X ^ (7 / 12 + ε / 2 : ℝ) ≤ X
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hXgt.le (by linarith : 7 / 12 + ε / 2 ≤ 1)
  have hZX : Z ≤ X := by
    have hInv : P ^ (-2 : ℤ) ≤ 1 := by
      rw [zpow_neg]
      exact inv_le_one_of_one_le₀ (one_le_zpow₀ (by linarith) (by norm_num))
    calc
      Z ≤ Y ^ (1 / 4 : ℝ) * 1 := mul_le_mul_of_nonneg_left hInv (Real.rpow_nonneg hY0.le _)
      _ = Y ^ (1 / 4 : ℝ) := mul_one _
      _ ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
      _ = Y := Real.rpow_one _
      _ ≤ X := hYX
  obtain ⟨J, hJ, hJL⟩ := cofactor_dyadic_count hX3
  let w (j m : ℕ) := ∑ p ∈ (S m).filter
    (fun p : ℕ => (2 : ℝ) ^ j ≤ (p : ℝ) ∧ (p : ℝ) < 2 * 2 ^ j), roughWeight z (m / p)
  have hpart (m : ℕ) : c m = ∑ j ∈ Finset.range J, w j m := by
    refine dyadic_partition _ J _ fun p hp => ?_
    obtain ⟨_, hprime, _, hpZ, _⟩ := Finset.mem_filter.mp hp
    exact ⟨hprime.ne_zero, by exact_mod_cast (hpZ.trans_le hZX).trans hJ⟩
  have hsum : cofactorEnergy Y H α (Y / 4) (Y - H) c ≤
      (J : ℝ) ^ 2 * (C * H ^ 2 / Real.log X ^ (A + 2)) := by
    unfold cofactorEnergy quadraticEnergy
    simp_rw [hpart]
    refine dyadic_mean_square_le _ J w _ H _ _ _ (by linarith) fun j _ => ?_
    exact hd X H hX1 hlo hhi α q a hcop hqlo hqhi hclose ((2 : ℝ) ^ j)
      (one_le_pow₀ (by norm_num))
  have hJsq : (J : ℝ) ^ 2 ≤ 9 * Real.log X ^ 2 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg J) hJL 2
    nlinarith
  have hi : cofactorEnergy Y H α (Y / 4) (Y - H) c ≤ 9 * C * H ^ 2 / Real.log X ^ A := by
    refine hsum.trans ?_
    rw [Real.rpow_add hL, Real.rpow_two]
    calc
      _ ≤ 9 * Real.log X ^ 2 * (C * H ^ 2 / (Real.log X ^ A * Real.log X ^ 2)) :=
        mul_le_mul_of_nonneg_right hJsq (by positivity)
      _ = _ := by field_simp
  have hzCube : Real.sqrt Y ≤ z ^ (3 : ℕ) := by
    dsimp [z]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
    exact Real.rpow_le_rpow_of_exponent_le hY (by push_cast; linarith)
  have hc : ∀ m ∈ squareWindow Y,
      ‖c m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ≤ 2 := by
    intro m hm
    rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
    have hmw := (Finset.mem_filter.mp hm).2
    have hm0 : 0 < m := by
      exact_mod_cast (half_pos (Real.sqrt_pos.2 hY0)).trans_le hmw.1
    refine second_sum_coeff_norm_le_two z z m ((by norm_num : (1 : ℝ) ≤ 2).trans hz2)
      hm0 (hmw.2.trans_le hzCube) (S m) fun p hp => ?_
    obtain ⟨_, hprime, hpz, _, hpm⟩ := Finset.mem_filter.mp hp
    exact ⟨hprime, hpz, hpm⟩
  have hEdge := square_energy_with_upper_edge (squareWindow Y)
    (fun m => c m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)))
    hY0 hroot hH2 hHsmall hL1 hBA (show (0 : ℝ) ≤ 2 by norm_num) hc hi
  rw [show 4 * (2 : ℝ) ^ (2 : ℕ) = 16 by norm_num] at hEdge
  change cofactorEnergy Y H α (Y / 4) Y c ≤ _
  exact hEdge


/-- LEAF. Class MEDIUM. P0088 pages 7, 8 and 15, hypothesis A2.3 and
display 52. Apply the two energy bounds after choosing the auxiliary
cutoff. Add the initial interval required by Gallagher's lemma. -/
theorem rough_block_energy_low_theta_from_display52 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∀ η : ℝ, 0 < η →
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
          ∀ α : ℝ, α ∉ majorArcs H (Real.log X ^ B) →
          ((∫ t in (windowY X ε / 4 - H)..(windowY X ε / 4),
            ‖roughShortSum (windowY X ε) (Real.log X ^ B) H α t‖ ^ 2) +
            ∫ t in (windowY X ε / 4)..windowY X ε,
            ‖roughShortSum (windowY X ε) (Real.log X ^ B) H α t‖ ^ 2) ≤
              C * H ^ 2 / Real.log X ^ (A + 2) := by
  obtain ⟨B1, hB1, hf⟩ := low_theta_rough_first_sum (A + 2) (by linarith)
  obtain ⟨B2, hB2, hs⟩ := low_theta_rough_second_sum (A + 2) (by linarith)
  let B0 : ℝ := max (max B1 B2) ((A + 2) / 4)
  refine ⟨B0, hB1.trans_le ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro B hB ε hε hεmax η hη
  have hB1' : B1 ≤ B := ((le_max_left _ _).trans (le_max_left _ _)).trans hB
  have hB2' : B2 ≤ B := ((le_max_right _ _).trans (le_max_left _ _)).trans hB
  have hBA : A + 2 ≤ 4 * B := by linarith [((le_max_right _ _).trans hB : (A + 2) / 4 ≤ B)]
  let ρ : ℝ := min ε (min η (1 / 12))
  have hρ : 0 < ρ := lt_min hε (lt_min hη (by norm_num))
  have hρη : ρ / 2 < η := by
    linarith [(min_le_right ε (min η (1 / 12))).trans (min_le_left η (1 / 12))]
  have hρ6 : ρ < 1 / 6 := by
    linarith [(min_le_right ε (min η (1 / 12))).trans (min_le_right η (1 / 12))]
  obtain ⟨C1, X1, hC1, hX1, hf⟩ := hf B hB1' ε hε hεmax η ρ hρ hρη hρ6
  obtain ⟨C2, X2, hC2, _, hs⟩ := hs B hB2' ε hε hεmax η ρ hρ hρη hρ6
  obtain ⟨X3, hp⟩ := Filter.eventually_atTop.mp
    (low_theta_cutoff_parameters B ε η ρ (hB1.trans_le hB1') hε hρ hρη hρ6)
  refine ⟨4 + 2 * C1 + 2 * C2, max (max X1 X2) X3, by positivity,
    (by linarith [hX1.trans ((le_max_left X1 X2).trans (le_max_left (max X1 X2) X3))]), ?_⟩
  intro X H hX hlo _ hhi α hα
  have hx1 : X1 ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hx2 : X2 ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hx3 : X3 ≤ X := (le_max_right _ _).trans hX
  obtain ⟨hX3, hP, hz, horder, hcut⟩ := hp X hx3
  have hY : 1 ≤ windowY X ε := Real.one_le_rpow (by linarith) (by positivity)
  obtain ⟨hroot, _, hPH⟩ := low_theta_rough_geometry hX3 hε hP hz (hcut.trans hlo) hhi
  obtain ⟨q, a, hcop, hqlo, hqhi, hclose⟩ := minor_arc_dirichlet (by linarith) hPH hα
  have e1 := hf X H hx1 hlo hhi α q a hcop hqlo hqhi hclose
  have e2 := hs X H hx2 hlo hhi α q a hcop hqlo hqhi hclose
  have hbulk := short_sum_sub_mean_square_le (squareWindow (windowY X ε)) _ _ _
    (fun m : ℕ => fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)))
    H (windowY X ε / 4) (windowY X ε) _ _ (by linarith)
    (display52_with_auxiliary_cutoff hY hP hρ horder) e1 e2
  have hi := Task628.block_initial_energy (α := α) hX3 (by linarith : 0 < windowY X ε)
    hroot hBA hhi
  refine (add_le_add hi hbulk).trans (le_of_eq ?_)
  ring


/-- LEAF. Class EASY. P0088 pages 4 and 6, displays 15 and 23.
The number of reduced fractions meeting the period is at most twice P squared. -/
theorem major_arc_pair_card_bound {P : ℝ} (hP : 1 ≤ P) :
    ((arcPairs P).card : ℝ) ≤ 2 * P ^ 2 := by
  have h : (arcPairs P).card ≤ ⌊P⌋₊ * (⌊P⌋₊ + 1) := by
    unfold arcPairs
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, Finset.card_range]
  have hf : (⌊P⌋₊ : ℝ) ≤ P := Nat.floor_le (by linarith)
  calc
    _ ≤ ((⌊P⌋₊ * (⌊P⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast h
    _ ≤ P * (P + 1) := by push_cast; gcongr
    _ ≤ _ := by nlinarith

/-- LEAF. Class EASY. P0088 pages 4 and 6, displays 15 and 23.
The volume in one period is at most the number of arcs times twice
the width at denominator one. -/
theorem major_arc_volume_bound {H P : ℝ} (hP : 1 ≤ P)
    (hQ0 : 0 ≤ (H / P)⁻¹) (hQ1 : (H / P)⁻¹ < 1) :
    volume.real (Set.Ioc (0 : ℝ) 1 ∩ majorArcs H P) ≤ 4 * P ^ 2 * (H / P)⁻¹ := by
  let Q := H / P
  let I := Set.Ioc (0 : ℝ) 1
  have harc (v : ℕ × ℕ) (hv : v ∈ arcPairs P) :
      volume.real (I ∩ arc Q v) ≤ 2 * Q⁻¹ := by
    obtain ⟨q, a⟩ := v
    have hq : 1 ≤ q := (Finset.mem_Icc.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp hv).1).1).1
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hq0 : 0 < q := by omega
    have hr : 0 ≤ Q⁻¹ / (q : ℝ) := div_nonneg hQ0 (Nat.cast_nonneg _)
    have hinterval := Set.ext (mem_arc_iff Q q a hq0)
    have hmeasure : volume (arc Q (q, a)) ≠ ⊤ := by
      rw [hinterval, Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    calc
      _ ≤ volume.real (arc Q (q, a)) := measureReal_mono Set.inter_subset_right hmeasure
      _ = 2 * (Q⁻¹ / q) := by rw [hinterval, Real.volume_real_Icc_of_le (by linarith)]; ring
      _ ≤ _ := by gcongr; exact div_le_self hQ0 hq'
  rw [Ioc_inter_majorArcs_eq hP hQ1]
  calc
    _ ≤ ∑ v ∈ arcPairs P, volume.real (I ∩ arc Q v) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _v ∈ arcPairs P, 2 * Q⁻¹ := Finset.sum_le_sum harc
    _ = ((arcPairs P).card : ℝ) * (2 * Q⁻¹) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * P ^ 2) * (2 * Q⁻¹) :=
      mul_le_mul_of_nonneg_right (major_arc_pair_card_bound hP) (by positivity)
    _ = _ := by dsimp [Q]; ring

/-- LEAF. Class MEDIUM. P0088 page 6, displays 22, 25 and 26.
CONDITIONAL ON h25, the pointwise prime discrepancy after partial
summation using A1.2, and h22, the square model bound. Bound the
prime contribution by integrating the product over the inner arcs. -/
theorem inner_prime_correction_of_pointwise {X Y H P D E : ℝ} (n : ℕ)
    (hY : 0 < Y) (hP : 1 ≤ P) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hsub : (Y * P ^ (-2 : ℤ) / P)⁻¹ ≤ (H / P)⁻¹)
    (hsum : P * ((Y * P ^ (-2 : ℤ) / P)⁻¹ + (H / P)⁻¹) < 1)
    (h25 : ∀ v ∈ arcPairs P, ∀ α ∈ arc (Y * P ^ (-2 : ℤ) / P) v,
      ‖primeSum X Y α - S1star X Y H P α‖ ≤
        D * Y * P ^ (-9 : ℤ) * (1 + Y * |α - (v.2 : ℝ) / v.1|))
    (h22 : ∀ β : ℝ, |β| ≤ (Y * P ^ (-2 : ℤ) / P)⁻¹ →
      ‖T2 Y P β‖ ≤ E * Real.sqrt Y / (1 + Y * |β|)) :
    ‖termD X Y H P n‖ ≤ 4 * D * E * Real.sqrt Y * P ^ (-(1 / 4 : ℝ)) := by
  let R0 := Y * P ^ (-2 : ℤ)
  let r := (R0 / P)⁻¹
  let I := Set.Ioc (0 : ℝ) 1 ∩ majorArcs R0 P
  let K := D * E * Y * Real.sqrt Y * P ^ (-9 : ℤ)
  let f (α : ℝ) := fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) *
    ((primeSum X Y α - S1star X Y H P α) * S2star Y H P α)
  have hP0 : 0 < P := by linarith
  have hR0 : 0 < R0 := by dsimp [R0]; positivity
  have hr : 0 ≤ r := inv_nonneg.mpr (div_nonneg hR0.le hP0.le)
  have hr1 : r < 1 := by
    change P * (r + (H / P)⁻¹) < 1 at hsum
    have hmul : r ≤ P * r := le_mul_of_one_le_left hr hP
    have houter : 0 ≤ (H / P)⁻¹ := hr.trans hsub
    nlinarith [mul_nonneg hP0.le houter]
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hpw (α : ℝ) (hα : α ∈ I) : ‖f α‖ ≤ K := by
    change α ∈ Set.Ioc (0 : ℝ) 1 ∩ majorArcs R0 P at hα
    rw [Ioc_inter_majorArcs_eq hP hr1] at hα
    obtain ⟨v, hv, hα⟩ := Set.mem_iUnion₂.mp hα
    have hv1 : 1 ≤ v.1 := (Finset.mem_Icc.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp hv).1).1).1
    have hv1' : (1 : ℝ) ≤ v.1 := by exact_mod_cast hv1
    let β := α - (v.2 : ℝ) / v.1
    have hβ : |β| ≤ r := by
      have hβn := (mem_arc_iff (R0 / P) v.1 v.2 (by omega) α).1 hα.2
      have hdiv : r / (v.1 : ℝ) ≤ r := div_le_self hr hv1'
      exact abs_le.mpr ⟨by dsimp [β]; linarith [hβn.1], by dsimp [β]; linarith [hβn.2]⟩
    have htot : (0 : ℝ) < Nat.totient v.1 := by
      exact_mod_cast (Nat.totient_pos.mpr (show 0 < v.1 by omega))
    have hcoef : ‖U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)‖ ≤ 1 := by
      rw [norm_div, Complex.norm_natCast, div_le_one htot]
      exact gaussS_norm_le _ _
    have hmod : ‖S2star Y H P α‖ ≤ E * Real.sqrt Y / (1 + Y * |β|) := by
      rw [S2star_on_arc hv hsub hsum hα.2, norm_mul]
      exact (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)).trans (by simpa using h22 β hβ)
    have hden : 0 < 1 + Y * |β| := by positivity
    change ‖fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) *
      ((primeSum X Y α - S1star X Y H P α) * S2star Y H P α)‖ ≤ _
    rw [norm_mul, show ‖fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ))‖ = 1 from Circle.norm_coe _,
      one_mul, norm_mul]
    calc
      _ ≤ (D * Y * P ^ (-9 : ℤ) * (1 + Y * |β|)) *
          (E * Real.sqrt Y / (1 + Y * |β|)) :=
        mul_le_mul (h25 v hv α hα.2) hmod (norm_nonneg _) (by positivity)
      _ = _ := by dsimp [K]; field_simp
  have hI : MeasurableSet I := measurableSet_Ioc.inter (measurableSet_majorArcs _ _)
  have hIvol : volume I ≠ ⊤ :=
    ((measure_mono Set.inter_subset_left).trans_lt measure_Ioc_lt_top).ne
  have hInt : (∫ α in I, ‖f α‖) ≤ volume.real I * K := by
    by_cases hfi : IntegrableOn (fun α => ‖f α‖) I
    · have h := setIntegral_mono_on hfi (integrableOn_const hIvol) hI hpw
      simpa only [setIntegral_const, smul_eq_mul] using h
    · rw [integral_undef hfi]
      exact mul_nonneg ENNReal.toReal_nonneg hK
  have hscale : r = P ^ 3 / Y := by
    dsimp [r, R0]
    rw [zpow_neg, zpow_ofNat]
    field_simp
  change ‖∫ α in I, f α‖ ≤ _
  calc
    _ ≤ ∫ α in I, ‖f α‖ := norm_integral_le_integral_norm _
    _ ≤ volume.real I * K := hInt
    _ ≤ (4 * P ^ 2 * r) * K :=
      mul_le_mul_of_nonneg_right (major_arc_volume_bound hP hr hr1) hK
    _ = 4 * D * E * Real.sqrt Y * P ^ (-(4 : ℝ)) := by
      dsimp [K]
      rw [hscale, Real.rpow_neg hP0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, zpow_neg, zpow_ofNat]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP (by norm_num))
      (by positivity)

/-- LEAF. Class MEDIUM. P0088 pages 5 and 6, hypothesis A2.2 and the
step before display 20. CONDITIONAL ON hA22, the named relative square
energy at widths at most R over Y. The fixed-width integral includes
the initial interval at the lower edge of the square window. -/
theorem square_short_energy_of_relative {Y R P D : ℝ} (c : ℕ → ℂ)
    (hY : 0 < Y) (hP : 1 ≤ P) (hR : Real.sqrt Y ≤ R)
    (hRY : R ≤ Y * P ^ (-4 : ℤ)) (hD : 0 ≤ D)
    (hc : ∀ m ∈ squareWindow Y, ‖c m‖ ≤ 3)
    (hA22 : ∀ δ : ℝ, 0 < δ → δ ≤ R / Y →
      relativeSquareEnergy Y δ c ≤ D * R ^ 2 * P ^ (-4 : ℤ)) :
    (∫ t in (Y / 4 - R / 2)..Y, ‖∑ m ∈ (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + R / 2), c m‖ ^ 2) ≤
      (81 + 1728 * D) * R ^ 2 * P ^ (-4 : ℤ) := by
  let w := R / 2
  have hs := Real.sqrt_pos.2 hY
  have hR0 := hs.trans_le hR
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hwR : w ≤ R := by dsimp [w]; linarith
  have hP0 : 0 < P := by linarith
  have hp : P ^ (-4 : ℤ) ≤ 1 := by
    rw [zpow_neg, zpow_ofNat]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hP)
  have hRY' : R ≤ Y := hRY.trans (by simpa using mul_le_mul_of_nonneg_left hp hY.le)
  have hS (m : ℕ) (hm : m ∈ squareWindow Y) :
      Real.sqrt Y / 2 ≤ (m : ℝ) ∧ (m : ℝ) ^ 2 ≤ Y := by
    have h := (Finset.mem_filter.mp hm).2
    exact ⟨h.1, (pow_le_pow_left₀ (Nat.cast_nonneg m) h.2.le 2).trans
      (Real.sq_sqrt hY.le).le⟩
  have hEdge := square_lower_edge (squareWindow Y) c hY hw (by norm_num : (0 : ℝ) ≤ 3)
    (fun m hm => (hS m hm).1) hc
  have hEdgeScale : w * ((w / Real.sqrt Y + 2) * 3) ^ 2 ≤ 81 * R ^ 2 * P ^ (-4 : ℤ) := by
    have hRs : 1 ≤ R / Real.sqrt Y := (one_le_div hs).2 hR
    have hws : w / Real.sqrt Y ≤ R / Real.sqrt Y :=
      div_le_div_of_nonneg_right hwR hs.le
    have hsize : (w / Real.sqrt Y + 2) * 3 ≤ 9 * (R / Real.sqrt Y) := by linarith
    calc
      _ ≤ R * (9 * (R / Real.sqrt Y)) ^ 2 :=
        mul_le_mul hwR (pow_le_pow_left₀ (by positivity) hsize 2) (sq_nonneg _) hR0.le
      _ = 81 * R ^ 2 * (R / Y) := by rw [mul_pow, div_pow, Real.sq_sqrt hY.le]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hY).2 (by linarith [hRY])) (by positivity)
  have hinterior := finite_square_window_interior_transfer (squareWindow Y) c hY hR0 hRY'
    (show 0 ≤ D * R ^ 2 * P ^ (-4 : ℤ) by positivity) (fun m hm => (hS m hm).2) hA22
  change (∫ t in (Y / 4 - w)..Y, ‖∑ m ∈ (squareWindow Y).filter
    (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m‖ ^ 2) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (short_sum_sq_intervalIntegrable (squareWindow Y) c w (Y / 4 - w) (Y / 4))
    (short_sum_sq_intervalIntegrable (squareWindow Y) c w (Y / 4) Y)]
  exact (add_le_add (hEdge.trans hEdgeScale) hinterior).trans_eq (by ring)

/-- LEAF. Class MEDIUM. P0088 page 6 before display 20.
CONDITIONAL ON hA22, the relative square energy from page 5.
Gallagher smoothing controls the Fourier energy on the interval
from minus one over R to one over R. -/
theorem square_fourier_energy_of_relative {Y R P D : ℝ} (c : ℕ → ℂ)
    (hY : 0 < Y) (hP : 1 ≤ P) (hR : Real.sqrt Y ≤ R)
    (hRY : R ≤ Y * P ^ (-4 : ℤ)) (hD : 0 ≤ D)
    (hc : ∀ m ∈ squareWindow Y, ‖c m‖ ≤ 3)
    (hA22 : ∀ δ : ℝ, 0 < δ → δ ≤ R / Y →
      relativeSquareEnergy Y δ c ≤ D * R ^ 2 * P ^ (-4 : ℤ)) :
    (∫ β in -R⁻¹..R⁻¹, ‖∑ m ∈ squareWindow Y,
      c m * fourier ((m ^ 2 : ℕ) : ℤ) (β : AddCircle (1 : ℝ))‖ ^ 2) ≤
        π ^ 2 * (81 + 1728 * D) * P ^ (-4 : ℤ) := by
  have hR0 := (Real.sqrt_pos.2 hY).trans_le hR
  let f (m : ℕ) : ℝ := (m : ℝ) ^ 2
  have hf (m : ℕ) (hm : m ∈ squareWindow Y) : Y / 4 ≤ f m ∧ f m ≤ Y := by
    have hwin := (Finset.mem_filter.mp hm).2
    dsimp [f]
    constructor <;> nlinarith [Real.sq_sqrt hY.le, Real.sqrt_nonneg Y, hwin.1, hwin.2,
      sq_nonneg (m : ℝ)]
  have hwindow : (R / 2) * R⁻¹ ≤ 1 / 2 := by
    apply le_of_eq
    field_simp [hR0.ne']
  have h := LeanLab.BHP1997.Gallagher605.gallagher_window_smoothing
    (squareWindow Y) c f (show 0 < R / 2 by positivity) (T := R⁻¹)
    (inv_pos.mpr hR0).le hwindow
  rw [Task634.frequencyWindow_energy_interval (squareWindow Y) c f (R / 2)
    (Y / 4) Y (by positivity) (by linarith) hf] at h
  have he (β : ℝ) (m : ℕ) : LeanLab.PNTPort.LargeSieve.e (f m * β) =
      (fourier ((m ^ 2 : ℕ) : ℤ) (β : AddCircle (1 : ℝ)) : ℂ) := by
    rw [Task556d.fourier_nat_eq_e, Nat.cast_pow]
  simp_rw [he] at h
  have hscale : π ^ 2 / (4 * (R / 2) ^ 2) = (π / R) ^ 2 := by
    field_simp [hR0.ne']
    norm_num
  rw [hscale] at h
  calc
    _ ≤ _ := h
    _ ≤ (π / R) ^ 2 * ((81 + 1728 * D) * R ^ 2 * P ^ (-4 : ℤ)) :=
      mul_le_mul_of_nonneg_left (square_short_energy_of_relative c hY hP hR hRY hD hc hA22)
        (sq_nonneg _)
    _ = _ := by field_simp [hR0.ne']

/-- LEAF. Class MEDIUM. P0088 pages 5 and 6, displays 18 and 19.
CONDITIONAL ON hchar, the Fourier energy of each character on the
centered arc. Character orthogonality bounds the square discrepancy
on the shifted arc by the sum of these individual bounds. -/
theorem square_arc_energy_of_character_energy {Y P R D : ℝ} (q a : ℕ)
    (hq : 1 ≤ q) (ha : Nat.Coprime a q) (hR : 0 < R)
    (hcop : ∀ m : ℕ, roughWeight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) m ≠ 0 →
      Nat.Coprime m q)
    (hchar : ∀ χ : DirichletCharacter ℂ q,
      let z := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
      (∫ β in -R⁻¹..R⁻¹, ‖∑ m ∈ squareWindow Y,
        squareCharacterCoefficient χ (roughWeight z) (fun m => (f2Weight z (m : ℝ) : ℂ)) m *
          fourier ((m ^ 2 : ℕ) : ℤ) (β : AddCircle (1 : ℝ))‖ ^ 2) ≤ D) :
    (∫ β in -R⁻¹..R⁻¹,
      ‖roughSum Y P ((a : ℝ) / q + β) - U1534.gaussS q a / (Nat.totient q : ℂ) *
        T2 Y P β‖ ^ 2) ≤ (Nat.totient q : ℝ) * D := by
  let z := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  let L (β : ℝ) := ‖roughSum Y P ((a : ℝ) / q + β) -
    U1534.gaussS q a / (Nat.totient q : ℂ) * T2 Y P β‖ ^ 2
  let E (χ : DirichletCharacter ℂ q) (β : ℝ) := ‖∑ m ∈ squareWindow Y,
    squareCharacterCoefficient χ (roughWeight z) (fun m => (f2Weight z (m : ℝ) : ℂ)) m *
      fourier ((m ^ 2 : ℕ) : ℤ) (β : AddCircle (1 : ℝ))‖ ^ 2
  have : NeZero q := ⟨by omega⟩
  have hT (w : ℕ → ℂ) : Continuous (fun β : ℝ => ∑ m ∈ squareWindow Y, w m *
      fourier ((m ^ 2 : ℕ) : ℤ) (β : AddCircle (1 : ℝ))) :=
    continuous_finsetSum _ fun m _ =>
      continuous_const.mul ((fourier ((m ^ 2 : ℕ) : ℤ)).continuous.comp (AddCircle.continuous_mk' 1))
  have hrough : Continuous (roughSum Y P) := hT _
  have hmodel : Continuous (T2 Y P) := hT _
  have hL : Continuous L := ((hrough.comp (continuous_const.add continuous_id)).sub
    (continuous_const.mul hmodel)).norm.pow 2
  have hE (χ : DirichletCharacter ℂ q) : Continuous (E χ) := (hT _).norm.pow 2
  have hcard : Fintype.card (DirichletCharacter ℂ q) = Nat.totient q := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hb : -R⁻¹ ≤ R⁻¹ := by have := inv_pos.mpr hR; linarith
  calc
    _ ≤ ∫ β in -R⁻¹..R⁻¹, ∑ χ : DirichletCharacter ℂ q, E χ β := by
      refine intervalIntegral.integral_mono_on hb (hL.intervalIntegrable _ _)
        ((continuous_finsetSum _ fun χ _ => hE χ).intervalIntegrable _ _) fun β _ => ?_
      exact char_orthogonality_18 Y P q a hq ha hcop β
    _ = ∑ χ : DirichletCharacter ℂ q, ∫ β in -R⁻¹..R⁻¹, E χ β :=
      intervalIntegral.integral_finsetSum fun χ _ => (hE χ).intervalIntegrable _ _
    _ ≤ ∑ _χ : DirichletCharacter ℂ q, D := Finset.sum_le_sum fun χ _ => hchar χ
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]

/-- LEAF. Class MEDIUM. P0088 pages 5 and 6, displays 18 and 19.
CONDITIONAL ON hchar, the individual character bounds. Sum the
localized square discrepancy over all major arcs. The number of
arcs is at most twice P squared. -/
theorem square_major_energy_of_character_energy {Y H P D : ℝ}
    (hP : 1 ≤ P) (hH : 2 * P ^ 2 < H) (hD : 0 ≤ D)
    (hcop : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ P → ∀ m : ℕ,
      roughWeight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) m ≠ 0 → Nat.Coprime m q)
    (hchar : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ P → ∀ χ : DirichletCharacter ℂ q,
      let R := (q : ℝ) * (H / P)
      let z := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
      (∫ β in -R⁻¹..R⁻¹, ‖∑ m ∈ squareWindow Y,
        squareCharacterCoefficient χ (roughWeight z) (fun m => (f2Weight z (m : ℝ) : ℂ)) m *
          fourier ((m ^ 2 : ℕ) : ℤ) (β : AddCircle (1 : ℝ))‖ ^ 2) ≤ D * P ^ (-4 : ℤ)) :
    (∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs H P,
      ‖roughSum Y P α - S2star Y H P α‖ ^ 2) ≤ 2 * D * P ^ (-(1 / 2 : ℝ)) := by
  let Q := H / P
  let I := Set.Ioc (0 : ℝ) 1
  let f (α : ℝ) := ‖roughSum Y P α - S2star Y H P α‖ ^ 2
  have hP0 : 0 < P := by linarith
  have hQ : 2 * P < Q := (lt_div_iff₀ hP0).2 (by nlinarith)
  have hQ0 : 0 < Q := by linarith
  have hwidth : P * (Q⁻¹ + Q⁻¹) < 1 := by
    rw [← two_mul, ← mul_assoc, ← div_eq_mul_inv]
    exact (div_lt_one hQ0).2 (by linarith)
  have hwidth1 : Q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hmeas (v : ℕ × ℕ) : MeasurableSet (arc Q v) := by
    unfold arc
    exact measurableSet_le (by fun_prop) measurable_const
  have hdisj : Set.Pairwise (↑(arcPairs P)) (Function.onFun Disjoint fun v => I ∩ arc Q v) := by
    intro v hv w hw hne
    rw [Function.onFun, Set.disjoint_left]
    intro α hαv hαw
    exact hne (arcPairs_unique hv hw hαv.2 hαw.2 hwidth)
  have hcard := major_arc_pair_card_bound hP
  have harc (v : ℕ × ℕ) (hv : v ∈ arcPairs P) :
      IntegrableOn f (I ∩ arc Q v) ∧
        (∫ α in I ∩ arc Q v, f α) ≤ P * (D * P ^ (-4 : ℤ)) := by
    obtain ⟨q, a⟩ := v
    obtain ⟨hprod, _, ha⟩ := Finset.mem_filter.mp hv
    obtain ⟨hq, hqfloor⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hprod).1
    have hqP : (q : ℝ) ≤ P := (Nat.cast_le.mpr hqfloor).trans (Nat.floor_le hP0.le)
    have hq0 : 0 < q := by omega
    let R := (q : ℝ) * Q
    let C := (a : ℝ) / q
    let g (β : ℝ) :=
      ‖roughSum Y P (C + β) - U1534.gaussS q a / (Nat.totient q : ℂ) * T2 Y P β‖ ^ 2
    have hR : 0 < R := mul_pos (Nat.cast_pos.mpr hq0) hQ0
    have heq : Set.EqOn f (fun α => g (α - C)) (arc Q (q, a)) := by
      intro α hα
      have ht := S2star_on_arc (Y := Y) hv (show Q⁻¹ ≤ Q⁻¹ from le_rfl) hwidth hα
      have hsum : C + (α - C) = α := by ring
      simp only [f, g, hsum, ht, C]
    have hinterval : arc Q (q, a) = Set.Icc (C - R⁻¹) (C + R⁻¹) := by
      ext α
      rw [mem_arc_iff Q q a hq0]
      simp [R, C, div_eq_mul_inv, mul_comm]
    have hg : Continuous g := by
      have hT (w : ℕ → ℂ) : Continuous (fun β : ℝ => ∑ m ∈ squareWindow Y, w m *
          fourier ((m ^ 2 : ℕ) : ℤ) (β : AddCircle (1 : ℝ))) :=
        continuous_finsetSum _ fun m _ =>
          continuous_const.mul ((fourier ((m ^ 2 : ℕ) : ℤ)).continuous.comp (AddCircle.continuous_mk' 1))
      exact (((hT _).comp (continuous_const.add continuous_id)).sub
        (continuous_const.mul (hT _))).norm.pow 2
    have hgint : IntegrableOn (fun α => g (α - C)) (arc Q (q, a)) := by
      rw [hinterval]
      exact (hg.comp (continuous_id.sub continuous_const)).integrableOn_Icc
    have he : (∫ α in arc Q (q, a), g (α - C)) = ∫ β in -R⁻¹..R⁻¹, g β := by
      rw [hinterval, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
        (by linarith [inv_pos.mpr hR]), intervalIntegral.integral_comp_sub_right]
      have hl : C - R⁻¹ - C = -R⁻¹ := by ring
      have hu : C + R⁻¹ - C = R⁻¹ := by ring
      rw [hl, hu]
    have htot : (Nat.totient q : ℝ) ≤ P := (Nat.cast_le.mpr (Nat.totient_le q)).trans hqP
    refine ⟨(hgint.mono_set Set.inter_subset_right).congr_fun
      (fun α hα => (heq hα.2).symm) (measurableSet_Ioc.inter (hmeas _)), ?_⟩
    calc
      _ = ∫ α in I ∩ arc Q (q, a), g (α - C) :=
        setIntegral_congr_fun (measurableSet_Ioc.inter (hmeas _))
          (fun α hα => heq hα.2)
      _ ≤ ∫ α in arc Q (q, a), g (α - C) :=
        setIntegral_mono_set hgint (Filter.Eventually.of_forall fun α => by simp [g])
          (Filter.Eventually.of_forall Set.inter_subset_right)
      _ = _ := he
      _ ≤ Nat.totient q * (D * P ^ (-4 : ℤ)) :=
        square_arc_energy_of_character_energy q a hq ha hR (hcop q hq hqP) (hchar q hq hqP)
      _ ≤ _ := mul_le_mul_of_nonneg_right htot (by positivity)
  change (∫ α in I ∩ majorArcs H P, f α) ≤ _
  rw [Ioc_inter_majorArcs_eq hP hwidth1]
  calc
    _ = ∑ v ∈ arcPairs P, ∫ α in I ∩ arc Q v, f α :=
      integral_biUnion_finset _ (fun v _ => measurableSet_Ioc.inter (hmeas v)) hdisj
        (fun v hv => (harc v hv).1)
    _ ≤ ∑ _v ∈ arcPairs P, P * (D * P ^ (-4 : ℤ)) := Finset.sum_le_sum fun v hv => (harc v hv).2
    _ = ((arcPairs P).card : ℝ) * (P * (D * P ^ (-4 : ℤ))) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * P ^ 2) * (P * (D * P ^ (-4 : ℤ))) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * D * P ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one, zpow_neg, zpow_ofNat]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP (by norm_num))
      (by positivity)

/-- LEAF. Class MEDIUM. P0088 pages 5, 6 and 15, hypothesis A2.2 and
displays 18 to 20. CONDITIONAL ON hA22Long, the relative square energy
above length Y to the three fifths. Counting handles the shorter
windows. Gallagher smoothing and character orthogonality give the
major arc square discrepancy. -/
theorem low_theta_square_major_of_long_relative (B ε η D : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hεmax : ε ≤ 7 / 18) (hη : 0 < η)
    (hA22Long : ∀ᶠ X : ℝ in atTop, ∀ H : ℝ,
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ χ : DirichletCharacter ℂ q, ∀ δ : ℝ, 0 < δ →
          let Y := windowY X ε
          let P := Real.log X ^ B
          let R := (q : ℝ) * (H / P)
          let z := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
          δ ≤ R / Y → Y ^ (3 / 5 : ℝ) < δ * Y →
            relativeSquareEnergy Y δ
              (squareCharacterCoefficient χ (roughWeight z)
                (fun m => (f2Weight z (m : ℝ) : ℂ))) ≤ D * R ^ 2 * P ^ (-4 : ℤ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ H : ℝ,
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      let Y := windowY X ε
      let P := Real.log X ^ B
      (∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs H P,
        ‖roughSum Y P α - S2star Y H P α‖ ^ 2) ≤ C * P ^ (-(1 / 2 : ℝ)) := by
  let K := max (36 : ℝ) D
  have hK : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 36).trans (le_max_left _ _)
  refine ⟨2 * (π ^ 2 * (81 + 1728 * K)), by positivity, ?_⟩
  obtain ⟨X0, hcoeff⟩ := eventual_square_defect_bound B ε hB hε hεmax
  filter_upwards [low_theta_major_widths B ε η hB.le hε hη,
    low_theta_square_widths B ε η hB hε hη, low_theta_a22_short_relative B ε η hB hε hεmax hη,
    hA22Long, roughWeight_eventually_coprime B ε hε, eventually_ge_atTop X0]
    with X hwidth hRbounds hshort hlong hcop hX0
  intro H hlo hhi
  let Y := windowY X ε
  let P := Real.log X ^ B
  let z := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  have hX : 3 ≤ X := hwidth.1
  have hXpos : 0 < X := by linarith
  have hY : 0 < Y := Real.rpow_pos_of_pos hXpos _
  have hY1 : 1 ≤ Y := Real.one_le_rpow (by linarith) (by positivity)
  have hP : 1 ≤ P := Real.one_le_rpow
    ((Real.le_log_iff_exp_le hXpos).2 (Real.exp_one_lt_three.le.trans hX)) hB.le
  have hH := (hwidth.2 H hlo hhi).2.2.2.1
  refine square_major_energy_of_character_energy hP hH (by positivity)
    (fun q hq hqP => hcop q (by omega) hqP) fun q hq hqP χ => ?_
  let R := (q : ℝ) * (H / P)
  let c := squareCharacterCoefficient χ (roughWeight z) (fun m => (f2Weight z (m : ℝ) : ℂ))
  obtain ⟨hRlo, hRhi⟩ := hRbounds.2.2 H hlo hhi q hq hqP
  have hR : Real.sqrt Y ≤ R := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (1 / 2 : ℝ) ≤ 5 / 8)).trans hRlo
  have hc : ∀ m ∈ squareWindow Y, ‖c m‖ ≤ 3 := hcoeff X hX0 χ
  refine square_fourier_energy_of_relative c hY hP hR hRhi hK hc fun δ hδ hδR => ?_
  have hmono {d : ℝ} (hd : d ≤ K) :
      d * R ^ 2 * P ^ (-4 : ℤ) ≤ K * R ^ 2 * P ^ (-4 : ℤ) := by
    gcongr
  by_cases hs : δ * Y ≤ Y ^ (3 / 5 : ℝ)
  · exact (hshort H hlo hhi q hq hqP χ δ hδ.le hs).trans (hmono (le_max_left _ _))
  · exact (hlong H hlo hhi q hq hqP χ δ hδ hδR (lt_of_not_ge hs)).trans (hmono (le_max_right _ _))

end LeanLab.KumchevLiu2007.Task800

/-
Split of the mean square of the rough short interval character defect.

Four LEAF theorems isolate the steps of the per-t to mean-square argument:

  * `split_principal_pointwise`: the squared defect at one value of t, for the
    principal character, is at most C (q Q)^2 P^(-4) / Y. This is the sieve
    estimate comparing the rough indicator with the displayed smooth weight f2.
  * `split_nonprincipal_pointwise`: the same per-t bound for a non-principal
    character, through the short interval character sum estimate.
  * `split_defect_sq_intervalIntegrable`: the squared defect is a bounded step
    function of t, so the interval integral is a genuine one.
  * `split_integral_le_length_mul_of_pointwise`: a nonnegative constant that
    bounds an integrand above on the t range bounds its integral by Y times it.

The assembly `rough_short_interval_character_split` splits on whether the
character is principal, inserts the corresponding per-t bound, integrates the
constant over the range of length at most Y, and cancels the single factor Y.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Decomp556a
import LeanLab.KumchevLiu2007.SquareWindowBounds
import LeanLab.PNTSieve.BrunTitchmarsh

namespace LeanLab.KumchevLiu2007.Task556a

open Real Complex MeasureTheory LeanLab.KumchevLiu2007
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF. The per-t sieve estimate for the principal character: at every t in
the second window, the squared defect of the rough indicator against the
displayed smooth weight f2 is at most C (q Q)^2 P^(-4) / Y, uniformly in the
modulus q at most P and in the window length parameter delta at most q Q / Y.
This carries the rough number count on the short square window. -/
theorem split_principal_pointwise (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
      X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ δ : ℝ,
        0 < δ → δ ≤ (q : ℝ) * (H / Real.log X ^ B) / windowY X ε →
        ∀ t ∈ Set.Icc (windowY X ε / 4) (windowY X ε),
          ‖roughCharacterDefect (1 : DirichletCharacter ℂ q)
            (windowY X ε) (Real.log X ^ B) δ t‖ ^ 2 ≤
            C * ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 *
              (Real.log X ^ B) ^ (-4 : ℤ) / windowY X ε := by
  sorry

/-- P0088 page 5 hypothesis A2.2: for a nonprincipal character the defect is
the character sum over the rough integers of the short square window. -/
theorem nonprincipal_defect_eq_t12892 {q : ℕ} (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (Y P δ t : ℝ) :
    roughCharacterDefect χ Y P δ t =
      ∑ m ∈ ((squareWindow Y).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t)).filter
            (fun m : ℕ => roughWeight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) m ≠ 0), χ m := by
  unfold roughCharacterDefect
  rw [Finset.sum_filter (fun m : ℕ => roughWeight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) m ≠ 0)]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [hχ, ↓reduceIte, sub_zero]
  unfold roughWeight
  split_ifs <;> simp_all

/-- P0088 page 5 hypothesis A2.2: the norm of the nonprincipal defect is at
most the number of rough integers in the short square window. -/
theorem nonprincipal_defect_norm_le_card_t12892 {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (Y P δ t : ℝ) :
    ‖roughCharacterDefect χ Y P δ t‖ ≤
      ((((squareWindow Y).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t)).filter
            (fun m : ℕ => roughWeight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) m ≠ 0)).card : ℝ) := by
  rw [nonprincipal_defect_eq_t12892 χ hχ]
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
    norm_sum_le_of_le _ (fun (m : ℕ) _ => DirichletCharacter.norm_le_one χ (m : ZMod q))

/-- P0088 page 5 hypothesis A2.2, the upper sieve of Selberg on an interval:
for large Z, an interval of length U at least Z^(1/8) holds at most
257 U / log Z integers free of prime factors up to Z^(1/128). -/
theorem sifted_interval_t12892 :
    ∀ᶠ Z : ℝ in Filter.atTop, ∀ a U : ℝ, 0 < a → Z ^ (1 / 8 : ℝ) ≤ U →
      (((Finset.Icc ⌈a⌉₊ ⌊a + U⌋₊).filter fun k =>
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Z ^ (1 / 128 : ℝ) → ¬p ∣ k).card : ℝ) ≤
        257 * U / Real.log Z := by
  have hlog := (isLittleO_log_rpow_rpow_atTop 4 (by norm_num : (0 : ℝ) < 1 / 16)).bound
    (by norm_num : (0 : ℝ) < 1 / 48)
  filter_upwards [hlog, Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop 1),
    Filter.eventually_gt_atTop (1 : ℝ)] with Z hlog hL hZ
  let L := Real.log Z
  let z := Z ^ (1 / 128 : ℝ)
  have hZ0 : 0 < Z := zero_lt_one.trans hZ
  have hL0 : 0 < L := Real.log_pos hZ
  have hz : 1 < z := Real.one_lt_rpow hZ (by norm_num)
  have hzl : Real.log z = L / 128 := by dsimp [z, L]; rw [Real.log_rpow hZ0]; ring
  have hlog' : L ^ (4 : ℕ) ≤ (1 / 48 : ℝ) * Z ^ (1 / 16 : ℝ) := by
    change ‖L ^ (4 : ℝ)‖ ≤ _ at hlog
    simpa only [Real.rpow_ofNat, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hL0.le 4),
      abs_of_nonneg (Real.rpow_nonneg hZ0.le _)] using hlog
  have herror : 6 * z * (1 + Real.log z) ^ 3 * L ≤ Z ^ (1 / 8 : ℝ) := by
    have hsum : 1 + Real.log z ≤ 2 * L := by
      rw [hzl]
      change 1 ≤ L at hL
      linarith
    calc
      _ ≤ 6 * z * (2 * L) ^ 3 * L := by
        gcongr
        positivity [Real.log_pos hz]
      _ = z * (48 * L ^ (4 : ℕ)) := by ring
      _ ≤ z * Z ^ (1 / 16 : ℝ) := by gcongr; linarith
      _ = Z ^ (1 / 128 + 1 / 16 : ℝ) := (Real.rpow_add hZ0 _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hZ.le (by norm_num)
  intro a U ha hU
  have hU0 : 0 < U := (Real.rpow_pos_of_pos hZ0 _).trans_le hU
  have htail : 6 * z * (1 + Real.log z) ^ 3 ≤ U / L :=
    (le_div_iff₀ hL0).mpr (herror.trans hU)
  have htail' : 5 * z * (1 + Real.log z) ^ 3 ≤ U / L := by
    nlinarith only [htail, show 0 ≤ z * (1 + Real.log z) ^ 3 by
      positivity [Real.log_pos hz]]
  have hs := PNTSieve.BrunTitchmarsh.siftedSum_le a U z ha hU0 hz
  have hmain : 2 * U / Real.log z = 256 * U / L := by rw [hzl]; ring
  rw [PNTSieve.BrunTitchmarsh.siftedSum_eq_card, hmain] at hs
  exact hs.trans ((add_le_add_right htail' _).trans_eq (by ring))

/-- P0088 page 5 hypothesis A2.2: every integer of the short square window
lies in the interval from sqrt t of length W / sqrt Y when δ Y ≤ W. -/
theorem short_window_subset_Icc_t12892 {Y W δ t : ℝ} (hY : 0 < Y) (hδ : 0 ≤ δ)
    (hδW : δ * Y ≤ W) (ht : t ∈ Set.Icc (Y / 4) Y) :
    (squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t) ⊆
      Finset.Icc ⌈Real.sqrt t⌉₊ ⌊Real.sqrt t + W / Real.sqrt Y⌋₊ := by
  intro m hm
  have hmSq := (Finset.mem_filter.mp hm).2
  have hpos : 0 < t := (by positivity : 0 < Y / 4).trans_le ht.1
  have hS : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY
  have hhalf : Real.sqrt Y / 2 ≤ Real.sqrt t := by
    have hle := Real.sqrt_le_sqrt ht.1
    have h4 : Real.sqrt 4 = 2 := by norm_num
    rwa [Real.sqrt_div hY.le, h4] at hle
  have hmLeft : Real.sqrt t ≤ (m : ℝ) :=
    (Real.sqrt_le_left (Nat.cast_nonneg m)).mpr hmSq.1.le
  have hprod : ((m : ℝ) - Real.sqrt t) * Real.sqrt Y ≤ W := calc
    _ ≤ ((m : ℝ) - Real.sqrt t) * ((m : ℝ) + Real.sqrt t) :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hmLeft)
    _ = (m : ℝ) ^ 2 - t := by nlinarith only [Real.sq_sqrt hpos.le]
    _ ≤ W := by linarith [hmSq.2, mul_le_mul_of_nonneg_left ht.2 hδ]
  have h := (le_div_iff₀ hS).mpr hprod
  exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hmLeft, Nat.le_floor (by linarith)⟩

/-- P0088 page 5 hypothesis A2.2: the squared per-t budget equals C times the
square of W / (sqrt Y P^2). -/
theorem pointwise_budget_eq_t12892 {C W P Y : ℝ} (hY : 0 < Y) :
    C * W ^ 2 * P ^ (-4 : ℤ) / Y = C * (W / Real.sqrt Y / P ^ 2) ^ 2 := by
  rw [div_pow, div_pow, Real.sq_sqrt hY.le, zpow_neg, zpow_ofNat]
  ring

/-- P0088 page 5 hypothesis A2.2 and page 15: for B at most one half the upper
sieve bound on the number of rough integers in the short square window gives
the per-t nonprincipal estimate with no cancellation. -/
theorem nonprincipal_pointwise_small_B_t12892 (B ε : ℝ) (hB : 0 < B) (hB' : B ≤ 1 / 2)
    (hε : 0 < ε) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
      X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ δ : ℝ,
        0 < δ → δ ≤ (q : ℝ) * (H / Real.log X ^ B) / windowY X ε →
        ∀ t ∈ Set.Icc (windowY X ε / 4) (windowY X ε),
          ‖roughCharacterDefect χ (windowY X ε) (Real.log X ^ B) δ t‖ ^ 2 ≤
            C * ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 *
              (Real.log X ^ B) ^ (-4 : ℤ) / windowY X ε := by
  have hZev := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually
    sifted_interval_t12892
  have hLev := Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (1 : ℝ))
  have hPev := (isLittleO_log_rpow_rpow_atTop B (by norm_num : (0 : ℝ) < 1 / 40)).bound
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp (hZev.and (hLev.and hPev))
  refine ⟨514 ^ 2, max 2 X1, by norm_num, le_max_left _ _, ?_⟩
  intro X H hX hHl _ q hq hqP χ hχ δ hδ hδW t ht
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  obtain ⟨hsieve, hL1, hPsmall⟩ := hX1 X ((le_max_right _ _).trans hX)
  have hXpos : 0 < X := by linarith
  have hXgt : 1 < X := by linarith
  set L := Real.log X with hLdef
  set P := L ^ B with hPdef
  set Y := windowY X ε with hYdef
  set W := (q : ℝ) * (H / P) with hWdef
  set Z := X ^ (1 / 2 : ℝ) with hZdef
  have hL : 0 < L := by linarith
  have hP : 0 < P := Real.rpow_pos_of_pos hL _
  have hY : 0 < Y := Real.rpow_pos_of_pos hXpos _
  have hS : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hH : 0 < H := (Real.rpow_pos_of_pos hXpos _).trans_le hHl
  have hW : 0 < W := by positivity
  have hδY : δ * Y ≤ W := (le_div_iff₀ hY).mp hδW
  have hP1 : 1 ≤ P := hq1.trans hqP
  have hP4 : P ^ 4 ≤ L ^ 2 := by
    change (L ^ B) ^ (4 : ℕ) ≤ _
    rw [← Real.rpow_mul_natCast hL.le, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith)
  have hP2 : P ^ 2 ≤ L := by
    have : (P ^ 2) ^ 2 ≤ L ^ 2 := by rw [← pow_mul]; exact hP4
    exact (pow_le_pow_iff_left₀ (by positivity) hL.le two_ne_zero).mp this
  have hPle : P ≤ X ^ (1 / 40 : ℝ) := by
    rw [one_mul, Real.norm_of_nonneg hP.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _)] at hPsmall
    exact hPsmall
  have hSeq : Real.sqrt Y = X ^ ((7 / 12 + ε / 2) * (1 / 2)) := by
    rw [Real.sqrt_eq_rpow, hYdef, windowY, ← Real.rpow_mul hXpos.le]
  have hU : Z ^ (1 / 8 : ℝ) ≤ W / Real.sqrt Y := by
    rw [le_div_iff₀ hS]
    have hZW : Z ^ (1 / 8 : ℝ) * Real.sqrt Y * P ≤ X ^ (7 / 18 + ε) := calc
      _ ≤ Z ^ (1 / 8 : ℝ) * Real.sqrt Y * X ^ (1 / 40 : ℝ) := by gcongr
      _ = X ^ ((1 / 2) * (1 / 8) + (7 / 12 + ε / 2) * (1 / 2) + 1 / 40) := by
        rw [hSeq, hZdef, ← Real.rpow_mul hXpos.le, ← Real.rpow_add hXpos,
          ← Real.rpow_add hXpos]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hXgt.le (by linarith)
    calc
      _ ≤ H / P := (le_div_iff₀ hP).mpr (hZW.trans hHl)
      _ ≤ W := le_mul_of_one_le_left (by positivity) hq1
  -- The sieve cutoff lies below the rough cutoff.
  have hcutZ : Z ^ (1 / 128 : ℝ) < Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, lt_div_iff₀ (by positivity)]
    have hP2le : P ^ 2 ≤ X ^ (1 / 20 : ℝ) := calc
      _ ≤ (X ^ (1 / 40 : ℝ)) ^ 2 := pow_le_pow_left₀ hP.le hPle 2
      _ = _ := by rw [← Real.rpow_mul_natCast hXpos.le]; norm_num
    calc
      _ ≤ Z ^ (1 / 128 : ℝ) * X ^ (1 / 20 : ℝ) := by gcongr
      _ = X ^ ((1 / 2) * (1 / 128) + 1 / 20 : ℝ) := by
        rw [hZdef, ← Real.rpow_mul hXpos.le, ← Real.rpow_add hXpos]
      _ < X ^ ((7 / 12 + ε / 2) * (1 / 4) : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt hXgt (by linarith)
      _ = _ := by rw [hYdef, windowY, ← Real.rpow_mul hXpos.le]
  have htpos : 0 < t := (by positivity : 0 < Y / 4).trans_le ht.1
  have hsub : ((squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t)).filter
        (fun m : ℕ => roughWeight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) m ≠ 0) ⊆
      (Finset.Icc ⌈Real.sqrt t⌉₊ ⌊Real.sqrt t + W / Real.sqrt Y⌋₊).filter fun k =>
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Z ^ (1 / 128 : ℝ) → ¬p ∣ k := by
    intro m hm
    obtain ⟨hmT, hmr⟩ := Finset.mem_filter.mp hm
    refine Finset.mem_filter.mpr ⟨short_window_subset_Icc_t12892 hY hδ.le hδY ht hmT, ?_⟩
    intro p hp hpz hd
    exact hmr (roughWeight_eq_zero_of_small_prime hp hd (hpz.trans_lt hcutZ))
  have hlogZ : Real.log Z = (1 / 2) * L := Real.log_rpow hXpos _
  have hnorm : ‖roughCharacterDefect χ Y P δ t‖ ≤ 514 * (W / Real.sqrt Y / P ^ 2) := calc
    _ ≤ _ := nonprincipal_defect_norm_le_card_t12892 χ hχ Y P δ t
    _ ≤ _ := Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤ 257 * (W / Real.sqrt Y) / Real.log Z := hsieve _ _ (Real.sqrt_pos.mpr htpos) hU
    _ = 514 * (W / Real.sqrt Y / L) := by rw [hlogZ]; ring
    _ ≤ _ := by gcongr
  rw [pointwise_budget_eq_t12892 hY, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- P0088 page 5 hypothesis A2.2: the trivial bound on the nonprincipal defect
by the number of squares in the short window, and by the size of the whole
square window. -/
theorem nonprincipal_defect_trivial_t12892 {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {Y P δ t : ℝ} (hY : 0 < Y) (hδ : 0 ≤ δ) (ht : t ∈ Set.Icc (Y / 4) Y) :
    ‖roughCharacterDefect χ Y P δ t‖ ≤ δ * Real.sqrt Y + 1 ∧
      ‖roughCharacterDefect χ Y P δ t‖ ≤ Real.sqrt Y + 1 := by
  have hcard := nonprincipal_defect_norm_le_card_t12892 χ hχ Y P δ t
  have hS : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY
  have htpos : 0 < t := (by positivity : 0 < Y / 4).trans_le ht.1
  have hsub : ((((squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t)).filter
        (fun m : ℕ => roughWeight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) m ≠ 0)).card : ℝ) ≤
      (((squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t)).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_filter_le _ _)
  constructor
  · have h := Split1122KLLemma34M1.card_short_squares_le (squareWindow Y) Y t (δ * t) hY ht.1
      (by positivity)
    have hle : δ * t / Real.sqrt Y ≤ δ * Real.sqrt Y := by
      rw [div_le_iff₀ hS, mul_assoc, Real.mul_self_sqrt hY.le]
      exact mul_le_mul_of_nonneg_left ht.2 hδ
    linarith
  · have h1 : ((squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t)).card ≤
        ⌊Real.sqrt Y⌋₊ + 1 := by
      refine (Finset.card_filter_le _ _).trans ?_
      unfold squareWindow
      exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    have h2 : (((squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t)).card : ℝ) ≤
        (⌊Real.sqrt Y⌋₊ : ℝ) + 1 := by exact_mod_cast h1
    linarith [Nat.floor_le hS.le]

/-- P0088 page 5 hypothesis A2.2: when ε exceeds 11/36 the range of H is empty
for X at least 2. -/
theorem empty_H_range_t12892 {ε X H : ℝ} (hε : 11 / 36 < ε) (hX : 2 ≤ X)
    (hHl : X ^ (7 / 18 + ε) ≤ H) (hHu : H ≤ X ^ (1 - ε)) : False := by
  have := Real.rpow_lt_rpow_of_exponent_lt (by linarith : 1 < X)
    (by linarith : 1 - ε < 7 / 18 + ε)
  linarith

/-- LEAF. The per-t character sum estimate for a non-principal character: at
every t in the second window the squared defect of the rough indicator is at
most C (q Q)^2 P^(-4) / Y, uniformly in the modulus q at most P, in the
character and in the window length parameter delta at most q Q / Y. The smooth
weight f2 does not occur here because its coefficient vanishes off the
principal character. -/
theorem split_nonprincipal_pointwise (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
      X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ δ : ℝ,
        0 < δ → δ ≤ (q : ℝ) * (H / Real.log X ^ B) / windowY X ε →
        ∀ t ∈ Set.Icc (windowY X ε / 4) (windowY X ε),
          ‖roughCharacterDefect χ (windowY X ε) (Real.log X ^ B) δ t‖ ^ 2 ≤
            C * ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 *
              (Real.log X ^ B) ^ (-4 : ℤ) / windowY X ε := by
  by_cases hB' : B ≤ 1 / 2
  · exact nonprincipal_pointwise_small_B_t12892 B ε hB hB' hε
  by_cases hε' : 11 / 36 < ε
  · exact ⟨1, 2, one_pos, le_rfl, fun X H hX hHl hHu =>
      (empty_H_range_t12892 hε' hX hHl hHu).elim⟩
  -- The remaining case needs cancellation in a short interval character sum.
  obtain ⟨C, X0, hC, hX0, hcancel⟩ : ∃ C X0 : ℝ, 1 ≤ C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
      X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ δ : ℝ,
        0 < δ → δ ≤ (q : ℝ) * (H / Real.log X ^ B) / windowY X ε →
        ∀ t ∈ Set.Icc (windowY X ε / 4) (windowY X ε),
          (q : ℝ) * (H / Real.log X ^ B) / Real.sqrt (windowY X ε) /
              (Real.log X ^ B) ^ 2 < δ * Real.sqrt (windowY X ε) + 1 →
          (q : ℝ) * (H / Real.log X ^ B) / Real.sqrt (windowY X ε) /
              (Real.log X ^ B) ^ 2 < Real.sqrt (windowY X ε) + 1 →
          ‖roughCharacterDefect χ (windowY X ε) (Real.log X ^ B) δ t‖ ^ 2 ≤
            C * ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 *
              (Real.log X ^ B) ^ (-4 : ℤ) / windowY X ε := by
    sorry
  refine ⟨C, X0, by linarith, hX0, ?_⟩
  intro X H hX hHl hHu q hq hqP χ hχ δ hδ hδW t ht
  have hXpos : 0 < X := by linarith
  have hY : 0 < windowY X ε := Real.rpow_pos_of_pos hXpos _
  obtain ⟨h1, h2⟩ := nonprincipal_defect_trivial_t12892 χ hχ (P := Real.log X ^ B) hY hδ.le ht
  have htriv : ‖roughCharacterDefect χ (windowY X ε) (Real.log X ^ B) δ t‖ ≤
      (q : ℝ) * (H / Real.log X ^ B) / Real.sqrt (windowY X ε) / (Real.log X ^ B) ^ 2 →
      ‖roughCharacterDefect χ (windowY X ε) (Real.log X ^ B) δ t‖ ^ 2 ≤
        C * ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 *
          (Real.log X ^ B) ^ (-4 : ℤ) / windowY X ε := fun h => by
    rw [pointwise_budget_eq_t12892 hY]
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) hC)
  rcases le_or_gt (δ * Real.sqrt (windowY X ε) + 1)
    ((q : ℝ) * (H / Real.log X ^ B) / Real.sqrt (windowY X ε) / (Real.log X ^ B) ^ 2)
    with hs | hs
  · exact htriv (h1.trans hs)
  rcases le_or_gt (Real.sqrt (windowY X ε) + 1)
    ((q : ℝ) * (H / Real.log X ^ B) / Real.sqrt (windowY X ε) / (Real.log X ^ B) ^ 2)
    with hl | hl
  · exact htriv (h2.trans hl)
  exact hcancel X H hX hHl hHu q hq hqP χ hχ δ hδ hδW t ht hs hl

/-- P0088 page 5 hypothesis A2.2: a sum over a filtered window is bounded in
norm by the full sum of norms, uniformly in the filter. -/
private theorem filter_sum_norm_le_k7q2 (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p]
    (c : ℕ → ℂ) :
    ‖∑ m ∈ s.filter p, c m‖ ≤ ∑ m ∈ s, ‖c m‖ :=
  (norm_sum_le _ _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => norm_nonneg _)

/-- LEAF. The regularity step: the squared defect is a finite sum of real step
functions, hence a bounded measurable function of t, so it is interval
integrable on the second window. This makes the integral in the sealed
statement a genuine integral rather than a default value. -/
theorem split_defect_sq_intervalIntegrable {q : ℕ} (χ : DirichletCharacter ℂ q)
    (Y P δ : ℝ) :
    IntervalIntegrable (fun t : ℝ => ‖roughCharacterDefect χ Y P δ t‖ ^ 2) volume
      (Y / 4) Y := by
  have hmeas : Measurable (fun t : ℝ => ‖roughCharacterDefect χ Y P δ t‖ ^ 2) := by
    unfold roughCharacterDefect
    simp only [Finset.sum_filter]
    refine (Measurable.norm (Finset.measurable_sum _ fun m _ => ?_)).pow_const 2
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_lt (f := fun t : ℝ => t) (g := fun _ : ℝ => (m : ℝ) ^ 2)
      measurable_id measurable_const).inter
      (measurableSet_le (f := fun _ : ℝ => (m : ℝ) ^ 2) (g := fun t : ℝ => t + δ * t)
        measurable_const (by fun_prop))
  have hb : ∀ t, ‖roughCharacterDefect χ Y P δ t‖ ≤
      ∑ m ∈ squareWindow Y, ‖(roughWeight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) m -
        (if χ = 1 then (f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℂ)
         else 0)) * χ m‖ := fun t => by
    unfold roughCharacterDefect
    exact filter_sum_norm_le_k7q2 (squareWindow Y)
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t) _
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := (∑ m ∈ squareWindow Y,
      ‖(roughWeight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) m -
        (if χ = 1 then (f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℂ)
         else 0)) * χ m‖) ^ 2) ?_ hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  · rw [Set.uIoc]
    exact measure_Ioc_lt_top.ne
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb t) 2

/-- LEAF. The integration step: a nonnegative constant K bounding a function
above on the second window bounds its interval integral over that window by Y
times K, since the window has length three quarters of Y. -/
theorem split_integral_le_length_mul_of_pointwise (f : ℝ → ℝ) (Y K : ℝ)
    (hY : 0 ≤ Y) (hK : 0 ≤ K) (hint : IntervalIntegrable f volume (Y / 4) Y)
    (hbound : ∀ t ∈ Set.Icc (Y / 4) Y, f t ≤ K) :
    (∫ t in Y / 4..Y, f t) ≤ Y * K := by
  have hle : Y / 4 ≤ Y := by linarith
  have h1 : (∫ t in Y / 4..Y, f t) ≤ ∫ _t in Y / 4..Y, K :=
    intervalIntegral.integral_mono_on hle hint intervalIntegrable_const hbound
  have h2 : (∫ _t in Y / 4..Y, K) = K * (Y - Y / 4) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [h2] at h1
  nlinarith

/-- The sealed statement of `rough_short_interval_character`, proved from the
four leaves above with no sorry: split on whether the character is principal,
use the corresponding per-t bound on every t of the second window, integrate
the constant over a range of length at most Y, and cancel the factor Y against
the division by Y in the per-t bound. -/
theorem rough_short_interval_character_split (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
      X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, ∀ δ : ℝ,
        0 < δ → δ ≤ (q : ℝ) * (H / Real.log X ^ B) / windowY X ε →
        (∫ t in windowY X ε / 4..windowY X ε,
          ‖roughCharacterDefect χ (windowY X ε) (Real.log X ^ B) δ t‖ ^ 2) ≤
            C * ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 *
              (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨C₁, X₁, hC₁, hX₁, h₁⟩ := split_principal_pointwise B ε hB hε
  obtain ⟨C₂, X₂, hC₂, hX₂, h₂⟩ := split_nonprincipal_pointwise B ε hB hε
  refine ⟨max C₁ C₂, max X₁ X₂, lt_of_lt_of_le hC₁ (le_max_left _ _),
    le_trans hX₁ (le_max_left _ _), ?_⟩
  intro X H hX hHl hHu q hq hqP χ δ hδ hδq
  set Y : ℝ := windowY X ε with hY
  set P : ℝ := Real.log X ^ B with hP
  set Q : ℝ := (q : ℝ) * (H / Real.log X ^ B) with hQ
  have hX₁' : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX₂' : X₂ ≤ X := le_trans (le_max_right _ _) hX
  have hX2 : (2 : ℝ) ≤ X := le_trans hX₁ hX₁'
  have hXpos : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hHpos : 0 < H :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hXpos _) hHl
  have hPpos : 0 < P := by rw [hP]; exact Real.rpow_pos_of_pos hL _
  have hPpow : (0 : ℝ) < P ^ (-4 : ℤ) := zpow_pos hPpos _
  have hYpos : 0 < Y := by rw [hY]; exact Real.rpow_pos_of_pos hXpos _
  have hQ2 : (0 : ℝ) ≤ Q ^ 2 := sq_nonneg Q
  have hK : (0 : ℝ) ≤ max C₁ C₂ * Q ^ 2 * P ^ (-4 : ℤ) / Y :=
    div_nonneg (mul_nonneg (mul_nonneg (lt_of_lt_of_le hC₁ (le_max_left _ _)).le hQ2)
      hPpow.le) hYpos.le
  have hbound : ∀ t ∈ Set.Icc (Y / 4) Y,
      ‖roughCharacterDefect χ Y P δ t‖ ^ 2 ≤ max C₁ C₂ * Q ^ 2 * P ^ (-4 : ℤ) / Y := by
    intro t ht
    have ht' : t ∈ Set.Icc (windowY X ε / 4) (windowY X ε) := by
      rw [← hY]; exact ht
    rcases eq_or_ne χ 1 with hχ1 | hχ1
    · subst hχ1
      have hp := h₁ X H hX₁' hHl hHu q hq hqP δ hδ hδq t ht'
      rw [← hY, ← hP, ← hQ] at hp
      refine hp.trans ?_
      apply div_le_div_of_nonneg_right _ hYpos.le
      apply mul_le_mul_of_nonneg_right _ hPpow.le
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hQ2
    · have hp := h₂ X H hX₂' hHl hHu q hq hqP χ hχ1 δ hδ hδq t ht'
      rw [← hY, ← hP, ← hQ] at hp
      refine hp.trans ?_
      apply div_le_div_of_nonneg_right _ hYpos.le
      apply mul_le_mul_of_nonneg_right _ hPpow.le
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hQ2
  have hint := split_defect_sq_intervalIntegrable χ Y P δ
  have hle := split_integral_le_length_mul_of_pointwise
    (fun t : ℝ => ‖roughCharacterDefect χ Y P δ t‖ ^ 2) Y
    (max C₁ C₂ * Q ^ 2 * P ^ (-4 : ℤ) / Y) hYpos.le hK hint hbound
  refine hle.trans ?_
  have hcancel : Y * (max C₁ C₂ * Q ^ 2 * P ^ (-4 : ℤ) / Y) =
      max C₁ C₂ * Q ^ 2 * P ^ (-4 : ℤ) := by
    field_simp
  rw [hcancel]

end LeanLab.KumchevLiu2007.Task556a

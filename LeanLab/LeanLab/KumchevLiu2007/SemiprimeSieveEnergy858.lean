/-
Kumchev and Liu, hypothesis A2.2 on the semiprime square window.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SemiprimeGlobalCount858
import LeanLab.KumchevLiu2007.SemiprimeDistinctShort858
import LeanLab.KumchevLiu2007.EndpointThreshold768

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a

/-- The upper sieve bounds the number of semiprime indices in each relative
square window by the corresponding root-scale length over the logarithm. -/
theorem semiprime_relative_window_card_le (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ δ : ℝ,
      windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
      ∀ t ∈ Icc (windowY X ε / 4) (windowY X ε),
        (((Task506b.semiprimes X B ε).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t)).card : ℝ) ≤
            580 * (δ * Real.sqrt (windowY X ε)) / Real.log X := by
  classical
  let η : ℝ := 7 / 15
  filter_upwards [(tendsto_rpow_atTop (by norm_num : 0 < η)).eventually
      Task768.uniform_sifted_interval, Task506b.prime_window_parameters B ε hB hε,
      eventually_gt_atTop (1 : ℝ)] with X hSieve hp Xbig δ hδ t ht
  let Y := windowY X ε
  let Z := X ^ η
  let R := Real.sqrt Y
  let U := δ * R
  let z := Task506b.z0 X B ε
  let L := Real.log X
  have hX : 0 < X := zero_lt_one.trans Xbig
  have hY : 0 < Y := Real.rpow_pos_of_pos hX _
  have hR : 0 < R := Real.sqrt_pos.mpr hY
  have hL : 0 < L := Real.log_pos Xbig
  have hδ0 : 0 < δ := pos_of_mul_pos_left
    ((Real.rpow_pos_of_pos hY _).trans_le hδ) hY.le
  obtain ⟨_, _, hfloor, _, hlogfloor, _, _⟩ := hp
  change 2 ≤ ⌊z / 2⌋₊ at hfloor
  have hfloorN : 0 < ⌊z / 2⌋₊ := by omega
  have hfloorR : 0 < (⌊z / 2⌋₊ : ℝ) := by exact_mod_cast hfloorN
  have hz0 : 0 < z := by
    by_contra! h
    have := Nat.floor_of_nonpos (show z / 2 ≤ 0 by linarith)
    omega
  have hzlog : L / 32 ≤ Real.log z := hlogfloor.trans (Real.log_le_log hfloorR
    ((Nat.floor_le (by positivity : 0 ≤ z / 2)).trans (by linarith)))
  have hzsieve : Z ^ (1 / 128 : ℝ) < z := by
    by_contra! h
    have h' := Real.log_le_log hz0 h
    change Real.log z ≤ Real.log ((X ^ η) ^ (1 / 128 : ℝ)) at h'
    rw [Real.log_rpow (Real.rpow_pos_of_pos hX _), Real.log_rpow hX] at h'
    norm_num [η] at h'
    linarith
  have hUeq : U * R = δ * Y := by
    rw [show U = δ * R from rfl, mul_assoc, Real.mul_self_sqrt hY.le]
  have hU : Y ^ (1 / 10 : ℝ) ≤ U := by
    apply le_of_mul_le_mul_right _ hR
    rw [hUeq, show R = Y ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow Y, ← Real.rpow_add hY]
    convert hδ using 2
    norm_num
  have hZU : Z ^ (1 / 8 : ℝ) ≤ U := by
    refine le_trans ?_ hU
    dsimp only [Z, Y, windowY]
    rw [← Real.rpow_mul hX.le, ← Real.rpow_mul hX.le]
    exact Real.rpow_le_rpow_of_exponent_le Xbig.le (by dsimp [η]; linarith)
  have ht0 : 0 < t := (by positivity : 0 < Y / 4).trans_le ht.1
  have hroot : R / 2 ≤ Real.sqrt t := by
    have h := Real.sqrt_le_sqrt ht.1
    rwa [Real.sqrt_div hY.le, show Real.sqrt 4 = 2 by norm_num] at h
  let T := (Task506b.semiprimes X B ε).filter
    (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t)
  have hset : T ⊆ (Finset.Icc ⌈Real.sqrt t⌉₊ ⌊Real.sqrt t + U⌋₊).filter
      (fun m => ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Z ^ (1 / 128 : ℝ) → ¬p ∣ m) := by
    intro m hm
    obtain ⟨hmSemi, hmSq⟩ := Finset.mem_filter.mp hm
    obtain ⟨_, hmLow, _, a, ha, b, hb, hab, hprod⟩ := Finset.mem_filter.mp hmSemi
    have hml : Real.sqrt t ≤ (m : ℝ) := (Real.sqrt_le_left (Nat.cast_nonneg m)).2 hmSq.1.le
    have hmu : (m : ℝ) ≤ Real.sqrt t + U := by
      have hc : ((m : ℝ) - Real.sqrt t) * R ≤ U * R := calc
        _ ≤ ((m : ℝ) - Real.sqrt t) * ((m : ℝ) + Real.sqrt t) :=
          mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hml)
        _ = (m : ℝ) ^ 2 - t := by nlinarith only [Real.sq_sqrt ht0.le]
        _ ≤ _ := by linarith [hmSq.2, mul_le_mul_of_nonneg_left ht.2 hδ0.le, hUeq]
      linarith [le_of_mul_le_mul_right hc hR]
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.ceil_le.mpr hml, Nat.le_floor hmu⟩, ?_⟩
    intro p hp hpz hd
    have ha' := (Finset.mem_filter.mp ha).2
    rw [hprod] at hd
    have hzle : z ≤ (p : ℝ) := by
      rcases hp.dvd_mul.mp hd with hpa | hpb
      · rw [(Nat.prime_dvd_prime_iff_eq hp ha'.1).mp hpa]
        exact ha'.2.1
      · rw [(Nat.prime_dvd_prime_iff_eq hp hb).mp hpb]
        exact ha'.2.1.trans (by exact_mod_cast hab)
    exact (not_lt_of_ge (hzle.trans hpz)) hzsieve
  have h := (hSieve (Real.sqrt t) U (Real.sqrt_pos.mpr ht0) hZU).1
  have hZlog : Real.log Z = η * L := Real.log_rpow hX η
  refine (show (T.card : ℝ) ≤ _ by exact_mod_cast Finset.card_le_card hset).trans (h.trans ?_)
  rw [hZlog]
  calc
    257 * U / (η * L) = U * ((257 / η) / L) := by ring
    _ ≤ U * (580 / L) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by norm_num [η]) hL.le) (by dsimp [U]; positivity)
    _ = _ := by ring

/-- The upper sieve and the total support size bound the distinct-semiprime
energy by the squared width times log log X over log X cubed. -/
theorem distinct_semiprime_energy_le_sieve_scale (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
      ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
        relativeSquareEnergy (windowY X ε) δ
          (squareCharacterCoefficient χ (fun m =>
            if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m)
            (fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
              1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤
          C * (δ * windowY X ε) ^ 2 * Real.log (Real.log X) / (Real.log X) ^ 3 := by
  classical
  obtain ⟨C, X0, hC, hGlobal⟩ := semiprime_window_card_le_mass_scale B ε hB hε
  let D : ℝ := 2048 * B
  obtain ⟨X1, hX1⟩ := eventually_atTop.mp
    ((semiprime_relative_window_card_le B ε hB hε).and
      ((eventual_semiprime_model_norm_log_span B ε hB hε hε').and
        ((Task506b.prime_window_parameters B ε hB hε).and
          (eventually_gt_atTop (1 : ℝ)))))
  refine ⟨2 * (580 * C + 4 * D ^ 2), max X0 X1, by positivity, ?_⟩
  intro X hX q χ δ hδ hδlo
  obtain ⟨hLocal, hModel, hp, hXbig⟩ := hX1 X ((le_max_right _ _).trans hX)
  obtain ⟨hL0, hLL, _, _, _, _, _⟩ := hp
  let Y := windowY X ε
  let R := Real.sqrt Y
  let L := Real.log X
  let V := δ * Y
  let S := (Task506b.semiprimes X B ε).filter (fun m => ¬ IsSquare m)
  let model (m : ℕ) : ℂ :=
    ((f2Weight (Task506b.z0 X B ε) (m : ℝ) - 1 / Real.log (m : ℝ) : ℝ) : ℂ)
  let a (m : ℕ) : ℂ := if m ∈ S then χ m else 0
  let b (m : ℕ) : ℂ := -(if χ = 1 then model m else 0)
  have hY1 : 1 ≤ Y := Real.one_le_rpow hXbig.le (by linarith)
  have hY : 0 < Y := zero_lt_one.trans_le hY1
  have hV : 0 < V := mul_pos hδ hY
  have hL : 0 < L := hL0
  have hS : S ⊆ squareWindow Y := by
    intro m hm
    obtain ⟨hrange, hlo, hhi, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hm).1
    exact Finset.mem_filter.mpr ⟨hrange, hlo, hhi⟩
  have hSize : (S.card : ℝ) ≤ C * (R * (L ^ 2)⁻¹ * Real.log L) := by
    have h := hGlobal X ((le_max_left _ _).trans hX)
    rw [Task506b.massScale, ← Real.sqrt_eq_rpow,
      show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hL.le, Real.rpow_two] at h
    exact (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ (Task506b.semiprimes X B ε)) :
      (S.card : ℝ) ≤ ((Task506b.semiprimes X B ε).card : ℝ)).trans h
  have hCount (t : ℝ) (ht : t ∈ Icc (Y / 4) Y) :
      (((S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t)).card) : ℝ) ≤
        580 * (δ * R) / L := by
    refine le_trans ?_ (hLocal δ hδlo t ht)
    exact_mod_cast Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.filter_subset _ (Task506b.semiprimes X B ε)))
  have hRV : R ≤ V := calc
    _ ≤ Y ^ (3 / 5 : ℝ) := by
      rw [show R = Y ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow Y]
      exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    _ ≤ V := hδlo
  have hUR : (δ * R) * R = V := by
    rw [mul_assoc, show R * R = Y from Real.mul_self_sqrt hY.le]
  have hA : relativeSquareEnergy Y δ a ≤ 580 * C * V ^ 2 * Real.log L / L ^ 3 := calc
    _ ≤ (580 * (δ * R) / L) * (S.card : ℝ) * V :=
      relative_square_energy_le_of_support_count hY.le hδ.le (by positivity) S hS
        (fun m _ => DirichletCharacter.norm_le_one χ _) hCount
    _ ≤ (580 * (δ * R) / L) * (C * (R * (L ^ 2)⁻¹ * Real.log L)) * V :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSize (by positivity)) hV.le
    _ = 580 * C * (((δ * R) * R) * V) * (Real.log L / L ^ 3) := by ring
    _ = _ := by rw [hUR]; ring
  let K := D * Real.log L / L ^ 2
  have hK : 0 ≤ K := by dsimp [K, D]; positivity
  have hBnorm (m : ℕ) (hm : m ∈ squareWindow Y) : ‖b m‖ ≤ K := by
    rw [show b m = -(if χ = 1 then model m else 0) from rfl, norm_neg]
    split_ifs
    · exact hModel m hm
    · simpa only [norm_zero] using hK
  have hLogDiv : Real.log L ^ 2 / L ^ 4 ≤ Real.log L / L ^ 3 := by
    have hlog := Real.log_le_sub_one_of_pos hL
    have hlog0 : 0 ≤ Real.log L := by linarith
    calc
      _ ≤ (Real.log L * L) / L ^ 4 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (by linarith) hlog0
      _ = _ := by field_simp
  have hBnd : relativeSquareEnergy Y δ b ≤ 4 * D ^ 2 * V ^ 2 * Real.log L / L ^ 3 := calc
    _ ≤ 4 * K ^ 2 * V ^ 2 := by
      simpa only [pow_one, one_pow, div_one, one_mul, mul_one, one_zpow] using
        (relative_square_energy_le_of_scaled_width (c := b) (P := 1) (W := V)
          hY hδ.le (by norm_num) hK (by simp [V]) (by simpa [R] using hRV) hBnorm)
    _ = (4 * D ^ 2 * V ^ 2) * (Real.log L ^ 2 / L ^ 4) := by dsimp [K]; ring
    _ ≤ (4 * D ^ 2 * V ^ 2) * (Real.log L / L ^ 3) :=
      mul_le_mul_of_nonneg_left hLogDiv (by positivity)
    _ = _ := by ring
  have hident (m : ℕ) :
      squareCharacterCoefficient χ
        (fun m => if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) model m =
          a m + b m := by
    by_cases hm : m ∈ Task506b.semiprimes X B ε <;> by_cases hs : IsSquare m <;>
      simp [squareCharacterCoefficient, blockSquareSemiprimeWeight, a, b, S, hm, hs, sub_eq_add_neg]
  change relativeSquareEnergy Y δ _ ≤ _
  rw [relativeSquareEnergy_congr (fun m _ => hident m)]
  calc
    _ ≤ 2 * relativeSquareEnergy Y δ a + 2 * relativeSquareEnergy Y δ b :=
      relativeSquareEnergy_add_le hY.le a b
    _ ≤ 2 * (580 * C * V ^ 2 * Real.log L / L ^ 3) +
        2 * (4 * D ^ 2 * V ^ 2 * Real.log L / L ^ 3) := by gcongr
    _ = _ := by ring

/-- At full width the sieve scale exceeds every fixed multiple of the
target logarithmic scale once the cutoff exponent reaches three quarters. -/
theorem three_log_powers_with_loglog_eventually_exceed_target {B C : ℝ}
    (hB : 3 / 4 ≤ B) (hC : 0 < C) :
    ∀ᶠ X : ℝ in atTop,
      C * (Real.log X ^ B) ^ (-4 : ℤ) <
        Real.log (Real.log X) / Real.log X ^ (3 : ℕ) := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
      (eventually_gt_atTop C)] with X hL hlog
  let L := Real.log X
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hscale : L ^ (3 : ℕ) ≤ (L ^ B) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul_natCast hL0.le]
    apply Real.rpow_le_rpow_of_exponent_le hL
    push_cast
    linarith
  calc
    C * (L ^ B) ^ (-4 : ℤ) = C * (1 / (L ^ B) ^ (4 : ℕ)) := by
      rw [zpow_neg, zpow_ofNat, one_div]
    _ ≤ C * (1 / L ^ (3 : ℕ)) :=
      mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (pow_pos hL0 _) hscale) hC.le
    _ < _ := by
      rw [mul_one_div]
      exact div_lt_div_of_pos_right hlog (pow_pos hL0 _)

/-- The target energy scale holds for every positive cutoff exponent when
the relative width is at most W times the logarithmic width factor. -/
theorem distinct_semiprime_energy_logarithmic_width (B ε η : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) (hη : 0 < η) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
      ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
        δ * windowY X ε * (Real.log X ^ B) ^ 2 ≤ W * Real.log X ^ (3 / 2 - η) →
        relativeSquareEnergy (windowY X ε) δ
          (squareCharacterCoefficient χ (fun m =>
            if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m)
            (fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
              1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨C, X0, hC, h⟩ := distinct_semiprime_energy_le_sieve_scale B ε hB hε hε'
  obtain ⟨X1, hX1⟩ := eventually_atTop.mp ((Real.tendsto_log_atTop.eventually
    (Eq33RouteC.log_rpow_le_eventually 1 (2 * η) 1 (by positivity) one_pos)).and
      (eventually_gt_atTop (1 : ℝ)))
  refine ⟨C, max X0 X1, hC, ?_⟩
  intro X hX W q χ δ hδ hδlo hwidth
  obtain ⟨hlog, hX1'⟩ := hX1 X ((le_max_right _ _).trans hX)
  let L := Real.log X
  let P := L ^ B
  let V := δ * windowY X ε
  have hL : 0 < L := Real.log_pos hX1'
  have hV : 0 ≤ V := mul_nonneg hδ.le (Real.rpow_nonneg (zero_lt_one.trans hX1').le _)
  have hG : Real.log L ≤ L ^ (2 * η) := by simpa only [Real.rpow_one, one_mul] using hlog
  have hwidth' : V * P ^ 2 ≤ W * L ^ (3 / 2 - η) := hwidth
  have hpowers : (L ^ (3 / 2 - η)) ^ (2 : ℕ) * L ^ (2 * η) = L ^ (3 : ℕ) := by
    rw [← Real.rpow_mul_natCast hL.le, ← Real.rpow_add hL, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have hscale : V ^ 2 * Real.log L / L ^ 3 ≤ W ^ 2 * P ^ (-4 : ℤ) := by
    have hP : 0 < P := Real.rpow_pos_of_pos hL _
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv,
      div_le_div_iff₀ (pow_pos hL _) (pow_pos hP _)]
    calc
      _ = (V * P ^ 2) ^ 2 * Real.log L := by ring
      _ ≤ (V * P ^ 2) ^ 2 * L ^ (2 * η) :=
        mul_le_mul_of_nonneg_left hG (sq_nonneg _)
      _ ≤ (W * L ^ (3 / 2 - η)) ^ 2 * L ^ (2 * η) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hwidth' 2)
          (Real.rpow_nonneg hL.le _)
      _ = _ := by rw [mul_pow, mul_assoc, hpowers]
  exact (h X ((le_max_left _ _).trans hX) χ δ hδ hδlo).trans (by
    rw [mul_assoc C, mul_div_assoc, mul_assoc C]
    exact mul_le_mul_of_nonneg_left hscale hC.le)

/-- The full relative-width bound for cutoff exponent B strictly below three quarters. -/
theorem distinct_semiprime_energy_log_power_lt_three_quarters (B ε : ℝ)
    (hB : 0 < B) (hBhi : B < 3 / 4) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
      ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
        δ ≤ W / windowY X ε →
        relativeSquareEnergy (windowY X ε) δ
          (squareCharacterCoefficient χ (fun m =>
            if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m)
            (fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
              1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  let η : ℝ := 3 / 2 - 2 * B
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨C, X0, hC, h⟩ := distinct_semiprime_energy_logarithmic_width B ε η hB hε hε' hη
  refine ⟨C, max X0 2, hC, ?_⟩
  intro X hX W q χ δ hδ hδlo hδhi
  have hX' : 1 < X := lt_of_lt_of_le one_lt_two ((le_max_right _ _).trans hX)
  have hL := Real.log_pos hX'
  have hY : 0 < windowY X ε := Real.rpow_pos_of_pos (zero_lt_one.trans hX') _
  refine h X ((le_max_left _ _).trans hX) W χ δ hδ hδlo ?_
  have hpower : (Real.log X ^ B) ^ (2 : ℕ) = Real.log X ^ (3 / 2 - η) := by
    rw [← Real.rpow_mul_natCast hL.le]
    congr 1
    push_cast
    dsimp [η]
    ring
  rw [← hpower]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hY).1 hδhi) (sq_nonneg _)

/-- The exact sealed distinct-semiprime estimate on the full relative-width
range when the cutoff exponent lies strictly between one half and three quarters. -/
theorem leaf_block_square_distinct_semiprime_primitive_energy_of_B_lt_three_quarters
    (B ε : ℝ) (hB : 0 < B) (hBig : 1 / 2 < B) (hBhi : B < 3 / 4)
    (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    type_of% (leaf_block_square_distinct_semiprime_primitive_energy B ε hB hBig hε hε') := by
  obtain ⟨C, X0, hC, h⟩ :=
    distinct_semiprime_energy_log_power_lt_three_quarters B ε hB hBhi hε hε'
  refine ⟨C, X0, hC, ?_⟩
  intro X hX W _ _ q hq _ χ hχ δ hδ hδlo hδhi
  refine le_of_eq_of_le (relativeSquareEnergy_congr ?_) (h X hX W χ δ hδ hδlo hδhi)
  intro m _
  exact (squareCharacterCoefficient_eq_paper_of_isPrimitive hq χ hχ
    (fun m => if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m)
    (fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
      1 / Real.log (m : ℝ) : ℝ) : ℂ)) m).symm

end LeanLab.KumchevLiu2007.BlockSplit628

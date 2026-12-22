import LeanLab.BHP1997.Upper312RouteExcess

/-!
P0069 pages 3 and 53. A rising density profile forces excess mass at the
constant center of display 1.8.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.BHP1997.Upper312Route

open DecompC165b
open scoped BigOperators

/-- Pages 3 and 53, display 1.8 and the local density of the raw upper weight.
A positive slope from exponent one implies a positive mass excess on the dyadic
interval. The top half alone supplies the lower bound. -/
theorem upper_profile_mass_excess {Y κ : ℝ} {F : ℝ → ℝ} (hY : 4 ≤ Y)
    (hL : 1 ≤ Real.log Y) (hκ : 0 ≤ κ)
    (hgrowth : ∀ u ∈ Set.Icc (1 : ℝ) (1 + 1 / Real.log Y),
      κ * (u - 1) ≤ F u - F 1) :
    κ * Real.log (3 / 2) * Y / (4 * (Real.log Y) ^ 2) ≤
      ∑ m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
        (F (Real.log (m : ℝ) / Real.log Y) / Real.log Y - F 1 / Real.log Y) := by
  let J := Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊
  let T := Finset.Ioc ⌊3 * Y / 2⌋₊ ⌊2 * Y⌋₊
  let L := Real.log Y
  let D (m : ℕ) := F (Real.log (m : ℝ) / L) / L - F 1 / L
  have hY0 : 0 < Y := by linarith
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hTJ : T ⊆ J :=
    Finset.Ioc_subset_Ioc (Nat.floor_le_floor (by linarith)) le_rfl
  have hcard : Y / 4 ≤ (T.card : ℝ) := by
    have hfloor : ⌊3 * Y / 2⌋₊ ≤ ⌊2 * Y⌋₊ := Nat.floor_le_floor (by linarith)
    rw [show T.card = ⌊2 * Y⌋₊ - ⌊3 * Y / 2⌋₊ by simp [T, Nat.card_Ioc],
      Nat.cast_sub hfloor]
    linarith [Nat.floor_le (show 0 ≤ 3 * Y / 2 by positivity),
      Nat.lt_floor_add_one (2 * Y)]
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hdiff (m : ℕ) (hm : m ∈ J) :
      κ * (Real.log (m : ℝ) / L - 1) / L ≤ D m := by
    obtain ⟨hmlo, hmhi⟩ := Finset.mem_Ioc.mp hm
    have hlo : Y < (m : ℝ) := Nat.lt_of_floor_lt hmlo
    have hhi : (m : ℝ) ≤ 2 * Y := (Nat.le_floor_iff (by positivity)).mp hmhi
    have hmL : L ≤ Real.log (m : ℝ) := Real.log_le_log hY0 hlo.le
    have hLm : Real.log (m : ℝ) ≤ L + 1 := by
      have h := Real.log_le_log (hY0.trans hlo) hhi
      rw [Real.log_mul (by norm_num) hY0.ne'] at h
      linarith
    have hexp : Real.log (m : ℝ) / L ∈ Set.Icc (1 : ℝ) (1 + 1 / L) := by
      constructor
      · rw [le_div_iff₀ hL0, one_mul]; exact hmL
      · rw [div_le_iff₀ hL0]
        convert hLm using 1
        field_simp
    dsimp only [D]
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (hgrowth _ hexp) hL0.le
  have hnonneg (m : ℕ) (hm : m ∈ J) : 0 ≤ D m := by
    have hlo : Y < (m : ℝ) := Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hm).1
    have hratio : 1 ≤ Real.log (m : ℝ) / L := by
      rw [le_div_iff₀ hL0, one_mul]
      exact Real.log_le_log hY0 hlo.le
    exact (div_nonneg (mul_nonneg hκ (sub_nonneg.mpr hratio)) hL0.le).trans (hdiff m hm)
  have htail (m : ℕ) (hm : m ∈ T) :
      κ * Real.log (3 / 2) / L ^ 2 ≤ D m := by
    have hlo : 3 * Y / 2 < (m : ℝ) := Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hm).1
    have hlog := Real.log_le_log (show 0 < (3 / 2 : ℝ) * Y by positivity)
      (show (3 / 2 : ℝ) * Y ≤ (m : ℝ) by linarith)
    rw [Real.log_mul (by norm_num) hY0.ne'] at hlog
    have hratio : Real.log (3 / 2) / L ≤ Real.log (m : ℝ) / L - 1 := by
      rw [show Real.log (m : ℝ) / L - 1 = (Real.log (m : ℝ) - L) / L by
        rw [sub_div, div_self hL0.ne']]
      exact div_le_div_of_nonneg_right (by linarith) hL0.le
    calc
      _ = κ * (Real.log (3 / 2) / L) / L := by ring
      _ ≤ κ * (Real.log (m : ℝ) / L - 1) / L :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hκ) hL0.le
      _ ≤ _ := hdiff m (hTJ hm)
  have hconst : 0 ≤ κ * Real.log (3 / 2) / L ^ 2 :=
    div_nonneg (mul_nonneg hκ (Real.log_nonneg (by norm_num))) (sq_nonneg L)
  change _ ≤ ∑ m ∈ J, D m
  calc
    _ = (Y / 4) * (κ * Real.log (3 / 2) / L ^ 2) := by dsimp [L]; ring
    _ ≤ (T.card : ℝ) * (κ * Real.log (3 / 2) / L ^ 2) :=
      mul_le_mul_of_nonneg_right hcard hconst
    _ = ∑ _m ∈ T, κ * Real.log (3 / 2) / L ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ m ∈ T, D m := Finset.sum_le_sum htail
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hTJ (fun m hm _ => hnonneg m hm)

/-- A positive profile slope creates recurring mass excess on the full
reference interval. Its size is a positive constant times Y divided by
the square of the logarithm. -/
theorem upper_profile_cofinal_mass_excess
    {F : ℝ → ℝ} {f : ℝ → ℕ → ℝ} {ε κ η : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hκ : 0 < κ) (hη : 0 < η)
    (hgrowth : ∀ u ∈ Set.Icc (1 : ℝ) (1 + η), κ * (u - 1) ≤ F u - F 1)
    (hprofile : ∃ C : ℝ, ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧
      |∑ m ∈ rightInterval ε x,
          (f x m - F (Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε))) /
              Real.log (x ^ (11 / 20 + ε)))| ≤
        C * x ^ (11 / 20 + ε) * Real.log x ^ (-3 : ℝ)) :
    ∃ d : ℝ, 0 < d ∧ ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧
      d * x ^ (11 / 20 + ε) / (Real.log x) ^ 2 ≤
        ∑ m ∈ rightInterval ε x, f x m -
          ((rightInterval ε x).card : ℝ) * F 1 / Real.log (x ^ (11 / 20 + ε)) := by
  let d : ℝ := κ * Real.log (3 / 2) / 4
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨C, hC⟩ := hprofile
  have hex : ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧
      (d / 2) * x ^ (11 / 20 + ε) / (Real.log x) ^ 2 ≤
        ∑ m ∈ rightInterval ε x, f x m -
          ((rightInterval ε x).card : ℝ) * F 1 / Real.log (x ^ (11 / 20 + ε)) := by
    intro X
    let R : ℝ := max 8 (max (2 / η) (2 * |C| / d))
    obtain ⟨x, hx, hprefix⟩ := hC (max X (Real.exp R))
    let Y : ℝ := x ^ (11 / 20 + ε)
    let L : ℝ := Real.log Y
    refine ⟨x, (le_max_left _ _).trans hx, ?_⟩
    have hxExp : Real.exp R ≤ x := (le_max_right _ _).trans hx
    have hx0 : 0 < x := (Real.exp_pos R).trans_le hxExp
    have hR : R ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hxExp
    have hlogx : 8 ≤ Real.log x := (le_max_left _ _).trans hR
    have hlogx0 : 0 < Real.log x := by linarith
    have hLform : L = (11 / 20 + ε) * Real.log x := Real.log_rpow hx0 _
    have hLhalf : Real.log x / 2 ≤ L := by rw [hLform]; nlinarith
    have hLle : L ≤ Real.log x := by
      rw [hLform]
      calc
        _ ≤ 1 * Real.log x := mul_le_mul_of_nonneg_right (by linarith) hlogx0.le
        _ = _ := one_mul _
    have hL4 : 4 ≤ L := by linarith
    have hL0 : 0 < L := by linarith
    have hY0 : 0 < Y := Real.rpow_pos_of_pos hx0 _
    have hY4 : 4 ≤ Y := by
      have h := (Real.le_log_iff_exp_le hY0).1 hL4
      linarith [Real.add_one_le_exp (4 : ℝ)]
    have hRη : 2 / η ≤ Real.log x :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hR
    have hLη : 1 / L ≤ η := by
      apply (div_le_iff₀ hL0).2
      have h := (div_le_iff₀ hη).1 hRη
      have h' := mul_le_mul_of_nonneg_right hLhalf hη.le
      linarith
    have hmass := upper_profile_mass_excess (F := F) (Y := Y) hY4 (by linarith) hκ.le
      (fun u hu => hgrowth u ⟨hu.1, hu.2.trans (by simpa [add_comm] using add_le_add_left hLη 1)⟩)
    have hmass' : d * Y / L ^ 2 ≤
        ∑ m ∈ rightInterval ε x, (F (Real.log (m : ℝ) / L) / L - F 1 / L) := by
      calc
        _ = κ * Real.log (3 / 2) * Y / (4 * L ^ 2) := by dsimp [d]; ring
        _ ≤ _ := hmass
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
      at hmass'
    have hpre := (abs_le.mp hprefix).1
    change -(C * Y * Real.log x ^ (-3 : ℝ)) ≤
      ∑ m ∈ rightInterval ε x, (f x m - F (Real.log (m : ℝ) / L) / L) at hpre
    rw [Finset.sum_sub_distrib] at hpre
    have hmain : d * Y / (Real.log x) ^ 2 ≤ d * Y / L ^ 2 :=
      div_le_div_of_nonneg_left (mul_nonneg hd.le hY0.le) (pow_pos hL0 2)
        (pow_le_pow_left₀ hL0.le hLle 2)
    have hRerr : 2 * |C| / d ≤ Real.log x :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hR
    have hCupper : C ≤ d / 2 * Real.log x := by
      have h := (div_le_iff₀ hd).1 hRerr
      linarith [le_abs_self C]
    have hpow : Real.log x ^ (-3 : ℝ) = ((Real.log x) ^ (3 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hlogx0.le]
      norm_cast
    have herr : C * Y * Real.log x ^ (-3 : ℝ) ≤ (d / 2) * Y / (Real.log x) ^ 2 := by
      calc
        _ ≤ (d / 2 * Real.log x) * Y * Real.log x ^ (-3 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCupper hY0.le)
            (Real.rpow_nonneg hlogx0.le _)
        _ = _ := by rw [hpow]; field_simp
    change (d / 2) * Y / (Real.log x) ^ 2 ≤
      ∑ m ∈ rightInterval ε x, f x m -
        ((rightInterval ε x).card : ℝ) * F 1 / L
    have hdiv : d * Y / (Real.log x) ^ 2 = 2 * ((d / 2) * Y / (Real.log x) ^ 2) := by ring
    linarith only [hmass', hpre, hmain, herr, hdiv]
  exact ⟨d / 2, half_pos hd, hex⟩

/-- Page 3, display 1.8, and page 53, the local density of the upper short weight.
If a weight tracks a profile that rises from its left endpoint at a positive
rate, no eventual majorant obeys the prefix estimate at the left endpoint density. -/
theorem short_majorant_false_of_growing_profile
    {F : ℝ → ℝ} {f : ℝ → ℕ → ℝ} {ε κ η : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hκ : 0 < κ) (hη : 0 < η)
    (hgrowth : ∀ u ∈ Set.Icc (1 : ℝ) (1 + η), κ * (u - 1) ≤ F u - F 1)
    (hprofile : ∃ C : ℝ, ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧
      |∑ m ∈ rightInterval ε x,
          (f x m - F (Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε))) /
              Real.log (x ^ (11 / 20 + ε)))| ≤
        C * x ^ (11 / 20 + ε) * Real.log x ^ (-3 : ℝ)) :
    ¬ ∃ b : ℝ → ℕ → ℝ, Task308.ShortDistribution ε (F 1) b ∧
      ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, f x m ≤ b x m := by
  obtain ⟨d, hd, hex⟩ :=
    upper_profile_cofinal_mass_excess hε hε8 hκ hη hgrowth hprofile
  exact short_majorant_false_of_excess hd hex

end LeanLab.BHP1997.Upper312Route

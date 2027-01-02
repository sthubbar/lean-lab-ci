/-
P0069 pages 43 to 45. The G2 contribution to the weighted estimate of Lemma 30.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.DecompC165dBase312
import LeanLab.BHP1997.Prep1122Lemma34Split51
import LeanLab.BHP1997.P04WeightedHybrid
import LeanLab.BHP1997.P04DivisorSupportEnergy
import LeanLab.BHP1997.Decomp528e
import LeanLab.BHP1997.S64PerronBase

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b MeasureTheory Finset Set
open LeanLab.BHP1997.EnergyLogC165

/-- P0069 page 45, the G2 remainder in displays 5.1 and 5.2.
The weighted bound holds on any subfamily of characters and on any
subinterval of the full height range. CONDITIONAL on the finite
Möbius truncation inequality from page 44. -/
theorem l30s_G2_weighted_subinterval_of_band
    (hBand : ∀ (l : ℕ) (_hl : 1 ≤ l) (w γ : ℝ) (_hγ : 1 ≤ γ),
    |upperRough l w - ∑ d ∈ (Thm2.primorialBelow w).divisors.filter
        (fun d : ℕ => d ∣ l ∧ (d : ℝ) ≤ γ), (ArithmeticFunction.moebius d : ℝ)| ≤
      (((Thm2.primorialBelow w).divisors.filter
        (fun d : ℕ => d ∣ l ∧ γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w)).card : ℝ))
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (U : ℝ → ℕ → ℕ → Finset ℕ) (hU : ∀ x j m, U x j m ⊆ m.divisors) :
    ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ j : ℕ, ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x → ∀ X : Finset (DirichletCharacter ℂ q), ∀ lo hi : ℝ,
      -x ^ (11 / 20 + ε) ≤ lo → hi ≤ x ^ (11 / 20 + ε) →
      (∑ χ ∈ X,
        ∫ t in lo..hi,
          ‖∑ m ∈ rightInterval ε x,
              ((∑ n ∈ U x j m,
                a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) -
                  ∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
                      (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)),
                    (ArithmeticFunction.moebius d : ℝ)) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ Thm4.half t‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A') := by
  intro A' hA'
  obtain ⟨C₀, hC₀⟩ := ha
  let C := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  let k₀ := ⌈B⌉₊
  let k := k₀ + 2
  let P : ℕ := 2 ^ (4 * k)
  let Y (x : ℝ) := x ^ (11 / 20 + ε)
  let w (x : ℝ) := Real.exp (Real.log x ^ (9 / 10 : ℝ))
  let γ (x : ℝ) := x ^ (ε / 2)
  let D (x : ℝ) := (Thm2.primorialBelow (w x)).divisors.filter (fun d : ℕ => γ x ≤ (d : ℝ))
  let r (x : ℝ) (l : ℕ) := upperRough l (w x) -
    ∑ d ∈ (Thm2.primorialBelow (w x)).divisors.filter (fun d : ℕ => d ∣ l ∧ (d : ℝ) ≤ γ x),
      (ArithmeticFunction.moebius d : ℝ)
  let c (x : ℝ) (j m : ℕ) := ∑ n ∈ U x j m, a x n * r x (m / n)
  let F := (2 * Real.pi ^ 3) * (Real.pi / 2 + 3)
  let H : ℝ := F * (C ^ 2 * (2 + (3 : ℝ) ^ P))
  have hA₀ : 0 < 2 * A' + (P : ℝ) := by positivity
  have ht := Decomp528e.primorial_reciprocal_tail_log_saving (ε / 2) (2 * A' + (P : ℝ))
    (by positivity) hA₀
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (Real.tendsto_log_atTop.eventually ht)
  refine ⟨max (Real.exp 1) (max X H), fun x hx j q hq hqQ => ?_⟩
  have hx_exp : Real.exp 1 ≤ x := (le_max_left _ _).trans hx
  have hxX : X ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hH : 0 ≤ H := by dsimp [H, F]; positivity
  have hCx : H ≤ max (Real.exp 1) (max X H) := (le_max_right _ _).trans (le_max_right _ _)
  have hx1 : 1 ≤ x := (Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 1)).trans hx_exp
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  let L := Real.log x
  have hL : 1 ≤ L := by simpa [L] using Real.log_le_log (Real.exp_pos 1) hx_exp
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hY : 1 ≤ Y x := Real.one_le_rpow hx1 (by positivity)
  have hYpos : 0 < Y x := zero_lt_one.trans_le hY
  have hYx : Y x ≤ x := by
    dsimp [Y]
    conv_rhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num at hε8 ⊢; linarith)
  have hγ : 1 ≤ γ x := Real.one_le_rpow hx1 (by positivity)
  have hγeq : γ x = Real.exp ((ε / 2) * L) := by
    rw [show γ x = x ^ (ε / 2) from rfl, Real.rpow_def_of_pos hx0, mul_comm]
  have htail : (∑ d ∈ D x, 1 / (d : ℝ)) ≤ L ^ (-(2 * A' + (P : ℝ))) := by
    dsimp [D, w]
    rw [hγeq]
    exact hX x hxX
  let S := rightInterval ε x
  let N := ⌊2 * Y x⌋₊
  have hSN : S ⊆ Finset.Icc 1 N := by
    intro m hm
    have hs := Finset.mem_Ioc.mp hm
    exact Finset.mem_Icc.mpr ⟨by omega, hs.2⟩
  have hSlo (m : ℕ) (hm : m ∈ S) : Y x ≤ (m : ℝ) :=
    (Nat.floor_lt hYpos.le |>.mp (Finset.mem_Ioc.mp hm).1).le
  have hu (j m n : ℕ) (hn : n ∈ U x j m) : n ∣ m :=
    Nat.dvd_of_mem_divisors (hU x j m hn)
  let V (m n : ℕ) := (Thm2.primorialBelow (w x)).divisors.filter
    (fun d : ℕ => d ∣ m / n ∧ γ x ≤ (d : ℝ) ∧ (d : ℝ) < γ x * w x)
  have hVbound (m n : ℕ) (hm : m ∈ S) (hn : n ∣ m) :
      |r x (m / n)| ≤ ((V m n).card : ℝ) := by
    have hmpos : 0 < m := (Finset.mem_Icc.mp (hSN hm)).1
    have hnpos : 0 < n := Nat.pos_of_dvd_of_pos hn hmpos
    exact hBand (m / n) (Nat.div_pos (Nat.le_of_dvd hmpos hn) hnpos) (w x) (γ x) hγ
  have hVmem (m n d : ℕ) (hn : n ∣ m) (hd : d ∈ V m n) : d ∈ D x ∧ d ∣ m := by
    obtain ⟨hdP, hdq, hdγ, _⟩ := Finset.mem_filter.mp hd
    have hnd := (Nat.dvd_div_iff_mul_dvd hn).mp hdq
    exact ⟨Finset.mem_filter.mpr ⟨hdP, hdγ⟩, (dvd_mul_left d n).trans hnd⟩
  have hc (m : ℕ) (hm : m ∈ S) : |c x j m| ≤ C * (m.divisors.card : ℝ) ^ k := by
    have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp (hSN hm)).1; omega
    let τ := (m.divisors.card : ℝ)
    have hτ : 0 ≤ τ := by dsimp [τ]; positivity
    have hcount : ((U x j m).card : ℝ) ≤ τ := by
      apply Nat.cast_le.mpr (Finset.card_le_card ?_)
      exact hU x j m
    have haτ (n : ℕ) (hn : n ∈ U x j m) : |a x n| ≤ C * τ ^ k₀ := by
      have hnD := hU x j m hn
      have hn0 : n ≠ 0 := (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hnD) (Nat.pos_of_ne_zero hm0)).ne'
      have hb : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn0⟩
      have hτn : (n.divisors.card : ℝ) ≤ τ := by
        apply Nat.cast_le.mpr (Finset.card_le_card ?_)
        intro d hd
        exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans (hu j m n hn), hm0⟩
      have hrpow := Real.rpow_le_rpow_of_exponent_le hb (Nat.le_ceil B)
      rw [Real.rpow_natCast] at hrpow
      exact (hC₀ x n).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans
          (mul_le_mul_of_nonneg_left (hrpow.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hτn _)) hC))
    have hrτ (n : ℕ) (hn : n ∈ U x j m) : |r x (m / n)| ≤ τ := by
      apply (hVbound m n hm (hu j m n hn)).trans
      apply Nat.cast_le.mpr (Finset.card_le_card ?_)
      intro d hd
      exact Nat.mem_divisors.mpr ⟨(hVmem m n d (hu j m n hn) hd).2, hm0⟩
    calc
      _ ≤ ∑ n ∈ U x j m, |a x n * r x (m / n)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ U x j m, (C * τ ^ k₀) * τ := by
        apply Finset.sum_le_sum
        intro n hn
        rw [abs_mul]
        exact mul_le_mul (haτ n hn) (hrτ n hn) (abs_nonneg _) (by positivity)
      _ = ((U x j m).card : ℝ) * ((C * τ ^ k₀) * τ) := by simp
      _ ≤ τ * ((C * τ ^ k₀) * τ) := mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = _ := by dsimp [k, τ]; rw [pow_add]; ring
  have hsupp (m : ℕ) (hm : m ∈ S) (hnz : c x j m ≠ 0) : ∃ d ∈ D x, d ∣ m := by
    by_contra! hnone
    apply hnz
    unfold c
    apply Finset.sum_eq_zero
    intro n hn
    have hv : V m n = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun d hd => by
      have hd' := hVmem m n d (hu j m n hn) hd
      exact hnone d hd'.1 hd'.2)
    have hb := hVbound m n hm (hu j m n hn)
    rw [hv, Finset.card_empty, Nat.cast_zero] at hb
    simp [abs_nonpos_iff.mp hb]
  let M := L ^ (A' + (P : ℝ))
  have hM : 0 < M := Real.rpow_pos_of_pos hL0 _
  have hN : (N : ℝ) ≤ 2 * Y x := Nat.floor_le (by positivity)
  have hN1 : 1 ≤ N := by
    apply Nat.le_floor
    norm_num
    linarith
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN1
  have hlogN : 1 + Real.log N ≤ 3 * L := by
    have hN2 := Real.log_le_log hNpos (hN.trans (by linarith : 2 * Y x ≤ 2 * x))
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx0.ne'] at hN2
    have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    dsimp [L] at hL ⊢
    linarith
  have he := p04_energy_of_divisor_support S (D x) (c x j) hYpos hM hSN hSlo hc hsupp
  have hrecip : M * ((N : ℝ) / Y x) * (∑ d ∈ D x, 1 / (d : ℝ)) ≤ 2 * L ^ (-A') := by
    have hdiv := (div_le_iff₀ hYpos).mpr hN
    calc
      _ ≤ M * 2 * L ^ (-(2 * A' + (P : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hdiv hM.le) htail
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = _ := by
        rw [mul_right_comm M, show M = L ^ (A' + (P : ℝ)) from rfl, ← Real.rpow_add hL0,
          show A' + (P : ℝ) + -(2 * A' + (P : ℝ)) = -A' by ring]
        ring
  have hhar : harmonicDivisorMoment (4 * k) N / M ≤ (3 : ℝ) ^ P * L ^ (-A') := by
    have hnlog : 0 ≤ 1 + Real.log N := by
      have : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by exact_mod_cast hNpos)
      linarith [Real.log_nonneg this]
    calc
      _ ≤ (3 * L) ^ P / M := div_le_div_of_nonneg_right
        ((harmonicDivisorMoment_le (4 * k) N).trans (pow_le_pow_left₀ hnlog hlogN P)) hM.le
      _ = _ := by
        rw [mul_pow, mul_div_assoc, ← Real.rpow_natCast L P, show M = L ^ (A' + (P : ℝ)) from rfl,
          ← Real.rpow_sub hL0, show (P : ℝ) - (A' + (P : ℝ)) = -A' by ring]
  have henergy : (∑ m ∈ S, (c x j m) ^ 2 / (m : ℝ)) ≤ C ^ 2 * (2 + (3 : ℝ) ^ P) * L ^ (-A') := by
    refine he.trans ((mul_le_mul_of_nonneg_left (add_le_add hrecip hhar) (sq_nonneg C)).trans_eq ?_)
    ring
  let _ : NeZero q := ⟨by omega⟩
  let T := Y x / ((q : ℝ) * sieveQ ε x)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hQR : (1 : ℝ) ≤ sieveQ ε x := by exact_mod_cast hq.trans hqQ
  have hT : 0 < T := by dsimp [T]; positivity
  have hqY : (q : ℝ) ≤ Y x := by
    exact (Nat.cast_le.mpr hqQ).trans ((S64LowExcCharNP.sieveQ_le_sixteenth hY).trans
      (by simpa using Real.rpow_le_rpow_of_exponent_le hY (show (1 / 16 : ℝ) ≤ 1 by norm_num)))
  have hqT : (q : ℝ) * T ≤ Y x := by
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    dsimp [T]
    rw [show (q : ℝ) * (Y x / ((q : ℝ) * sieveQ ε x)) = Y x / sieveQ ε x by field_simp]
    exact div_le_self hYpos.le hQR
  have hw := p04_right_interval_weighted_energy (c x j) hY hT hqY hqT
  intro Xχ lo hi hlo hhi
  let W (χ : DirichletCharacter ℂ q) (t : ℝ) :=
    ‖∑ m ∈ S, (c x j m : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ Thm4.half t‖ ^ 2 /
      (T ^ 2 + t ^ 2)
  have hw₀ (χ : DirichletCharacter ℂ q) (t : ℝ) : 0 ≤ W χ t :=
    div_nonneg (sq_nonneg _) (by positivity)
  have hW (χ : DirichletCharacter ℂ q) : Continuous (W χ) :=
    l34s_cont ε x q χ (c x j) hT
  have hwhole (χ : DirichletCharacter ℂ q) :
      0 ≤ ∫ t in (-Y x)..(Y x), W χ t :=
    intervalIntegral.integral_nonneg_of_forall (by linarith) (hw₀ χ)
  have hinterval (χ : DirichletCharacter ℂ q) :
      (∫ t in lo..hi, W χ t) ≤ ∫ t in (-Y x)..(Y x), W χ t := by
    rcases le_total lo hi with hle | hge
    · exact intervalIntegral.integral_mono_interval hlo hle hhi
        (Filter.Eventually.of_forall (hw₀ χ)) ((hW χ).intervalIntegrable _ _)
    · rw [intervalIntegral.integral_symm hi lo]
      exact (neg_nonpos.mpr (intervalIntegral.integral_nonneg_of_forall hge (hw₀ χ))).trans (hwhole χ)
  change (∑ χ ∈ Xχ, ∫ t in lo..hi, W χ t) ≤ max (Real.exp 1) (max X H) * (Y x / T ^ 2) * L ^ (-A')
  calc
    _ ≤ ∑ χ ∈ Xχ, ∫ t in (-Y x)..(Y x), W χ t :=
      Finset.sum_le_sum (fun χ _ => hinterval χ)
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ∫ t in (-Y x)..(Y x), W χ t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun χ _ _ => hwhole χ)
    _ ≤ F * (Y x / T ^ 2) * (∑ m ∈ S, (c x j m) ^ 2 / (m : ℝ)) := hw
    _ ≤ F * (Y x / T ^ 2) * (C ^ 2 * (2 + (3 : ℝ) ^ P) * L ^ (-A')) :=
      mul_le_mul_of_nonneg_left henergy (by dsimp [F]; positivity)
    _ = H * (Y x / T ^ 2) * L ^ (-A') := by dsimp [H]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCx (by positivity)) (Real.rpow_nonneg hL0.le _)

/-- P0069 page 45, the G2 remainder of Lemma 30 in display 5.1.
The estimate is uniform over any choice of a subset of divisors in the outer sum.
CONDITIONAL on the finite Möbius truncation inequality from page 44. -/
theorem l30s_G2_weighted_bound_of_band
    (hBand : ∀ (l : ℕ) (_hl : 1 ≤ l) (w γ : ℝ) (_hγ : 1 ≤ γ),
    |upperRough l w - ∑ d ∈ (Thm2.primorialBelow w).divisors.filter
        (fun d : ℕ => d ∣ l ∧ (d : ℝ) ≤ γ), (ArithmeticFunction.moebius d : ℝ)| ≤
      (((Thm2.primorialBelow w).divisors.filter
        (fun d : ℕ => d ∣ l ∧ γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w)).card : ℝ))
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (U : ℝ → ℕ → ℕ → Finset ℕ) (hU : ∀ x j m, U x j m ⊆ m.divisors) :
    ∃ E : ℕ → ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ j : ℕ, ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E j A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E j A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ U x j m,
                  a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) -
                  ∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
                      (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)),
                    (ArithmeticFunction.moebius d : ℝ)) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  refine ⟨fun _ _ _ _ => ∅, fun A _ A' hA' => ?_⟩
  obtain ⟨C, hC⟩ := l30s_G2_weighted_subinterval_of_band hBand hε hε8 a ha U hU A' hA'
  refine ⟨max C 1, fun x hx j q hq hqQ => ?_⟩
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hY : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
  simp only [Finset.card_empty, Nat.cast_zero, Finset.sdiff_empty]
  refine ⟨by positivity, ?_⟩
  refine (hC x ((le_max_left _ _).trans hx) j q hq hqQ _ _ _ le_rfl le_rfl).trans ?_
  gcongr
  exact le_max_left C 1

end LeanLab.BHP1997.DecompC165d

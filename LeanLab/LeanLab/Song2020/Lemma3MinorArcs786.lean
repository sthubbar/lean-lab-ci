/-
AI wrote the Lean code. CODEX task786.
Source: https://arxiv.org/pdf/2012.06322v1, page 3, Lemma 3.
Binary Goldbach is open.
-/
import LeanLab.Song2020.RouteS1Abel
import LeanLab.Zhan1991.Decomp110

namespace LeanLab.Song2020.Lemma3MinorArcs786

open Filter Asymptotics LeanLab.Song2020.State1562

noncomputable section

/-- Song page 3, Lemma 3. To remove log weights in a prime sum on an integer
interval, it suffices to bound all the log-weighted prefixes. -/
theorem norm_prime_sum_of_log_prefix786 (a b : ℕ) (ha : 2 ≤ a) (α D : ℝ)
    (hD : ∀ m ≤ b,
      ‖∑ p ∈ (Finset.Ico a m).filter Nat.Prime, (Real.log p : ℂ) * eC (α * p)‖ ≤ D) :
    ‖∑ p ∈ (Finset.Ico a b).filter Nat.Prime, eC (α * p)‖ ≤ D / Real.log a := by
  let w (x : ℕ) := 1 / Real.log (x : ℝ)
  let c (x : ℕ) : ℂ := if x.Prime then (Real.log x : ℂ) * eC (α * x) else 0
  have hℓ (x : ℕ) (hx : a ≤ x) : 0 < Real.log (x : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hw0 (x : ℕ) (hx : a ≤ x) : 0 ≤ w x := (one_div_pos.mpr (hℓ x hx)).le
  have hw (x : ℕ) (hx : a ≤ x) : w (x + 1) ≤ w x :=
    one_div_le_one_div_of_le (hℓ x hx) (Real.log_le_log
      (by exact_mod_cast (show 0 < x by omega)) (by exact_mod_cast Nat.le_succ x))
  have hprefix (m : ℕ) (hm : m ≤ b) : ‖∑ x ∈ Finset.Ico a m, c x‖ ≤ D := by
    simpa only [Finset.sum_filter, c] using hD m hm
  by_cases hab : b ≤ a
  · have hD0 := (norm_nonneg _).trans (hprefix 0 (Nat.zero_le b))
    simp only [Finset.Ico_eq_empty_of_le hab, Finset.filter_empty, Finset.sum_empty, norm_zero]
    exact div_nonneg hD0 (hℓ a le_rfl).le
  have had : a ≤ b - 1 := by omega
  have hbound := LeanLab.Song2020.RouteS1Abel.norm_sum_Ico_mul_le
    (fun x => (w x : ℂ)) c a b D hprefix
  have htel :
      ∑ x ∈ Finset.Ico a (b - 1), ‖((w (x + 1) : ℝ) : ℂ) - (w x : ℂ)‖ =
        w a - w (b - 1) := by
    calc
      _ = ∑ x ∈ Finset.Ico a (b - 1), -(w (x + 1) - w x) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr (hw x (Finset.mem_Ico.mp hx).1))]
      _ = _ := by
        rw [Finset.sum_neg_distrib, Finset.sum_Ico_eq_sub _ had,
          Finset.sum_range_sub, Finset.sum_range_sub]
        ring
  have he :
      ∑ x ∈ Finset.Ico a b, (w x : ℂ) * c x =
        ∑ x ∈ (Finset.Ico a b).filter Nat.Prime, eC (α * x) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hp : x.Prime
    · simp only [c, ite_eq_left hp, ← mul_assoc, ← Complex.ofReal_mul]
      rw [show w x * Real.log x = 1 from div_mul_cancel₀ 1 (hℓ x (Finset.mem_Ico.mp hx).1).ne']
      simp
    · simp [c, hp]
  rw [he, htel, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 _ had)] at hbound
  have hcoef : w (b - 1) + (w a - w (b - 1)) = w a := by ring
  rwa [hcoef, show w a * D = D / Real.log a by unfold w; ring] at hbound

/-- Song page 3, Lemma 3. At exponent seven eighths, shortening the
window by four logarithms keeps the Zhan length and Dirichlet conditions. -/
theorem seven_eighths_log_budget786 (u v : ℝ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, 2 ≤ n ∧ 1 ≤ Real.log (n : ℝ) ∧
      (n : ℝ) ^ ((5 : ℝ) / 8) * Real.log (n : ℝ) ^ u ≤
        (n : ℝ) ^ ((7 : ℝ) / 8) / Real.log (n : ℝ) ^ 4 ∧
      (n : ℝ) * Real.log (n : ℝ) ^ v ≤
        ((n : ℝ) ^ ((7 : ℝ) / 8) / Real.log (n : ℝ) ^ 4) ^ 2 ∧
      Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 4 ≤ (n : ℝ) ^ ((7 : ℝ) / 8) := by
  let E := max (u + 4) (max (v + 8) 4)
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, h₁⟩ := eventually_atTop.mp (hlog.eventually_ge_atTop 1)
  have hsmall := (isLittleO_log_rpow_rpow_atTop E (by norm_num : (0 : ℝ) < 1 / 4)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N₂, h₂⟩ := eventually_atTop.mp (hsmall.bound zero_lt_one)
  refine ⟨max 2 (max N₁ N₂), fun n hn => ?_⟩
  have hn2 : 2 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  let L := Real.log (n : ℝ)
  have hL1 : 1 ≤ L := h₁ n (by omega)
  have hL0 : 0 < L := by linarith
  have hE (k : ℝ) (hk : k ≤ E) : L ^ k ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
    have hb := h₂ n (by omega)
    change ‖L ^ E‖ ≤ 1 * ‖(n : ℝ) ^ ((1 : ℝ) / 4)‖ at hb
    have hEL : L ^ E ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL0.le E),
        abs_of_nonneg (Real.rpow_nonneg hn0.le _), one_mul] using hb
    exact (Real.rpow_le_rpow_of_exponent_le hL1 hk).trans hEL
  have he4 : L ^ 4 ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
    simpa only [← Real.rpow_natCast, Nat.cast_ofNat] using
      hE 4 ((le_max_right _ _).trans (le_max_right _ _))
  have h4 : L ^ (4 : ℝ) = L ^ (4 : ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast L 4
  have h8 : L ^ (8 : ℝ) = L ^ (8 : ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast L 8
  refine ⟨hn2, hL1, ?_, ?_, ?_⟩
  · apply (le_div_iff₀ (pow_pos hL0 4)).mpr
    calc
      _ = (n : ℝ) ^ ((5 : ℝ) / 8) * L ^ (u + 4) := by
        change (n : ℝ) ^ ((5 : ℝ) / 8) * L ^ u * L ^ 4 = _
        rw [Real.rpow_add hL0, h4, mul_assoc]
      _ ≤ (n : ℝ) ^ ((5 : ℝ) / 8) * (n : ℝ) ^ ((1 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_left (hE _ (le_max_left _ _)) (by positivity)
      _ = _ := by rw [← Real.rpow_add hn0]; norm_num
  · rw [div_pow, le_div_iff₀ (by positivity : 0 < (L ^ 4) ^ 2)]
    calc
      _ = (n : ℝ) * L ^ (v + 8) := by
        change (n : ℝ) * L ^ v * (L ^ 4) ^ 2 = _
        rw [Real.rpow_add hL0, h8]
        ring
      _ ≤ (n : ℝ) ^ ((1 : ℝ) + 1 / 4) := by
        rw [Real.rpow_add hn0, Real.rpow_one]
        exact mul_le_mul_of_nonneg_left
          (hE _ ((le_max_left _ _).trans (le_max_right _ _))) hn0.le
      _ ≤ (n : ℝ) ^ (((7 : ℝ) / 8) * 2) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = _ := by
        rw [Real.rpow_mul hn0.le]
        simpa only [Nat.cast_ofNat] using Real.rpow_natCast ((n : ℝ) ^ ((7 : ℝ) / 8)) 2
  · rw [Real.sqrt_eq_rpow]
    calc
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_left he4 (by positivity)
      _ = (n : ℝ) ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_add hn0]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)

/-- Song page 3, Lemma 3. Prefix bounds for the log-weighted primes above
the square root give a bound for the full unweighted window, with the
primes below the square root charged to the error. -/
theorem gS_of_log_prefixes786 (n : ℕ) (hn : 4 ≤ n) (y α B : ℝ)
    (hy : 1 ≤ y) (hy3 : y ≤ (n : ℝ) / 3) (hB0 : 0 ≤ B)
    (hB : ∀ M a : ℕ, Real.sqrt (n : ℝ) ≤ a → a ≤ M → M ≤ n →
      ((M + 1 - a : ℕ) : ℝ) ≤ 3 * y →
      ‖∑ p ∈ (Finset.Ico a (M + 1)).filter Nat.Prime,
        (Real.log p : ℂ) * eC (α * p)‖ ≤ B) :
    ‖gS n y α‖ ≤ 2 * Real.sqrt (n : ℝ) + 2 * B / Real.log (n : ℝ) := by
  let W := (Finset.range (Nat.ceil ((n : ℝ) / 3 + y) + 1)).filter
    (fun x : ℕ => |(x : ℝ) - (n : ℝ) / 3| < y)
  obtain ⟨a, b, hw⟩ := LeanLab.Song2020.RouteS1Abel.window_eq_Ico n y
  change W = Finset.Ico a b at hw
  let c := ⌈Real.sqrt (n : ℝ)⌉₊
  let a' := max a c
  let large := (Finset.Ico a' b).filter Nat.Prime
  have hset : windowPrimes n y = (Finset.Ico a b).filter Nat.Prime := by
    rw [← hw]
    simp only [W, windowPrimes, Finset.filter_filter, and_comm]
  have hsub : large ⊆ windowPrimes n y := by
    intro p hp
    rw [hset]
    obtain ⟨hp, hprime⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpa, hpb⟩ := Finset.mem_Ico.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(le_max_left _ _).trans hpa, hpb⟩, hprime⟩
  have hlow : (windowPrimes n y \ large) ⊆ Finset.range c := by
    intro p hp
    obtain ⟨hpwin, hplarge⟩ := Finset.mem_sdiff.mp hp
    rw [hset] at hpwin
    obtain ⟨hp, hprime⟩ := Finset.mem_filter.mp hpwin
    obtain ⟨hpa, hpb⟩ := Finset.mem_Ico.mp hp
    refine Finset.mem_range.mpr (lt_of_not_ge fun hc => hplarge ?_)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨max_le hpa hc, hpb⟩, hprime⟩
  have hroot : Real.sqrt (n : ℝ) ≤ a' :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right a c)
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hs2 : (2 : ℝ) ≤ Real.sqrt (n : ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).mpr
    (by linarith)
  have ha2 : 2 ≤ a' := by exact_mod_cast hs2.trans hroot
  have hL0 : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlog : Real.log (n : ℝ) ≤ 2 * Real.log (a' : ℝ) := by
    have hn_le : (n : ℝ) ≤ (a' : ℝ) ^ 2 := (Real.sqrt_le_left (by positivity)).mp hroot
    have h := Real.log_le_log (by positivity : (0 : ℝ) < n) hn_le
    rw [Real.log_pow] at h
    exact h
  have hpref (m : ℕ) (hm : m ≤ b) :
      ‖∑ p ∈ (Finset.Ico a' m).filter Nat.Prime, (Real.log p : ℂ) * eC (α * p)‖ ≤ B := by
    by_cases hma : m ≤ a'
    · simpa [Finset.Ico_eq_empty_of_le hma] using hB0
    let M := m - 1
    have hm_eq : M + 1 = m := by dsimp [M]; omega
    have ha'M : a' ≤ M := by dsimp [M]; omega
    have hMin : M ∈ W := by
      rw [hw, Finset.mem_Ico]
      exact ⟨(le_max_left _ _).trans ha'M, by omega⟩
    have hain : a' ∈ W := by
      rw [hw, Finset.mem_Ico]
      exact ⟨le_max_left _ _, by omega⟩
    have hMN := (LeanLab.Song2020.RouteS1Abel.window_mem_bounds n y hy3 M hMin).2
    have hMwin := abs_lt.mp (Finset.mem_filter.mp hMin).2
    have hawin := abs_lt.mp (Finset.mem_filter.mp hain).2
    have hwidth : ((M + 1 - a' : ℕ) : ℝ) ≤ 3 * y := by
      rw [Nat.cast_sub (by omega : a' ≤ M + 1)]
      push_cast
      linarith only [hMwin.2, hawin.1, hy]
    simpa only [hm_eq] using hB M a' hroot ha'M hMN hwidth
  have hlarge : ‖∑ p ∈ large, eC (α * p)‖ ≤ 2 * B / Real.log (n : ℝ) := by
    calc
      _ ≤ B / Real.log (a' : ℝ) := norm_prime_sum_of_log_prefix786 a' b ha2 α B hpref
      _ ≤ B / (Real.log (n : ℝ) / 2) :=
        div_le_div_of_nonneg_left hB0 (by positivity) (by linarith)
      _ = _ := by ring
  have htail : ‖∑ p ∈ windowPrimes n y \ large, eC (α * p)‖ ≤
        2 * Real.sqrt (n : ℝ) := by
    have hcard : (windowPrimes n y \ large).card ≤ c :=
      (Finset.card_le_card hlow).trans_eq (Finset.card_range c)
    calc
      _ ≤ ∑ p ∈ windowPrimes n y \ large, ‖eC (α * p)‖ := norm_sum_le _ _
      _ = ((windowPrimes n y \ large).card : ℝ) := by
        simp [eC, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
      _ ≤ c := by exact_mod_cast hcard
      _ ≤ _ := by
        have hc := Nat.ceil_lt_add_one (Real.sqrt_nonneg (n : ℝ))
        change (c : ℝ) < Real.sqrt (n : ℝ) + 1 at hc
        linarith
  rw [gS, ← Finset.sum_sdiff hsub]
  exact (norm_add_le _ _).trans (add_le_add htail hlarge)

/-- Song page 3, Lemma 3. CONDITIONAL ON Zhan 1991 Theorems 2 and 3.
The logarithmically widened rational arcs give a log-weighted prime sum
estimate on each integer prefix in the seven-eighths range. -/
theorem log_prime_prefix_off_rational_arcs786
    (h2 : LeanLab.Zhan1991.Theorem2) (h3 : LeanLab.Zhan1991.Theorem3) :
    ∃ d K : ℝ, 0 < d ∧ 0 ≤ K ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ y : ℝ,
      (n : ℝ) ^ ((7 : ℝ) / 8) ≤ y →
      ∀ α : ℝ, α ∉ LeanLab.Zhan1991.majorArcs110 n (y / Real.log (n : ℝ) ^ 4) d →
      ∀ M a : ℕ, Real.sqrt (n : ℝ) ≤ M → M ≤ n → 1 ≤ a → a ≤ M + 1 →
        ((M + 1 - a : ℕ) : ℝ) ≤ 3 * y →
        ‖∑ p ∈ (Finset.Ico a (M + 1)).filter Nat.Prime,
          (Real.log p : ℂ) * eC (α * p)‖ ≤ K * (y / Real.log (n : ℝ) ^ 3) := by
  open LeanLab.Zhan1991 in
  obtain ⟨v, d, u, K, M₀, hv, hd, hu, hK, hcancel⟩ := Sexp_off_major226 h2 h3
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  obtain ⟨N₁, hN₁⟩ := seven_eighths_log_budget786 u v
  have hlim : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop (max 2 M₀))
  refine ⟨d, max 1 (24 * K) + |C|, hd, by positivity, max N₁ N₂, ?_⟩
  intro n hn y hy α hα M a hroot hMN ha haM hwidth
  obtain ⟨hn2, hL1, hlen, hsq, hrs⟩ := hN₁ n (by omega)
  have hMmin : max 2 M₀ ≤ (M : ℝ) := (hN₂ n (by omega)).trans hroot
  have hM2 : (2 : ℝ) ≤ M := (le_max_left _ _).trans hMmin
  have hMM₀ : M₀ ≤ (M : ℝ) := (le_max_right _ _).trans hMmin
  let L := Real.log (n : ℝ)
  let l := Real.log (M : ℝ)
  let U := y / L ^ 4
  let A := (M : ℝ) - a + 1
  have hL0 : 0 < L := by linarith
  have hl0 : 0 < l := Real.log_pos (by linarith)
  have hM0 : (0 : ℝ) < M := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hy0 : 0 < y := (Real.rpow_pos_of_pos hn0 _).trans_le hy
  have hU : 0 < U := by positivity
  have hAcast : ((M + 1 - a : ℕ) : ℝ) = A := by
    dsimp [A]
    rw [Nat.cast_sub haM]
    push_cast
    ring
  have hA0 : 0 ≤ A := by rw [← hAcast]; positivity
  have hA : A ≤ 3 * y := by rwa [← hAcast]
  have hlL : l ≤ L := Real.log_le_log hM0 (by exact_mod_cast hMN)
  have hLl : L ≤ 2 * l := by
    have hMsq : (n : ℝ) ≤ (M : ℝ) ^ 2 := (Real.sqrt_le_left hM0.le).mp hroot
    have hlog := Real.log_le_log hn0 hMsq
    rw [Real.log_pow] at hlog
    exact hlog
  have hwin : LeanLab.Zhan1991.shortWin M A = Finset.Ico a (M + 1) := by
    rw [LeanLab.Zhan1991.shortWin_integer226 M a ha, Finset.Ico_add_one_right_eq_Icc]
  have hsqrt : Real.sqrt (M : ℝ) ≤ y / L ^ 3 := by
    apply (le_div_iff₀ (pow_pos hL0 3)).mpr
    calc
      _ ≤ Real.sqrt (n : ℝ) * L ^ 3 :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hMN)) (by positivity)
      _ ≤ Real.sqrt (n : ℝ) * L ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by decide)) (Real.sqrt_nonneg _)
      _ ≤ y := hrs.trans hy
  have hweighted :
      ‖LeanLab.Zhan1991.Sexp α M A‖ ≤ max 1 (24 * K) * (y / L ^ 3) := by
    by_cases hlarge : U ≤ A
    · have hlen' : (M : ℝ) ^ ((5 : ℝ) / 8) * l ^ u ≤ A := by
        calc
          _ ≤ (n : ℝ) ^ ((5 : ℝ) / 8) * L ^ u :=
            mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hMN)
              (by norm_num)) (Real.rpow_le_rpow hl0.le hlL hu.le) (by positivity) (by positivity)
          _ ≤ (n : ℝ) ^ ((7 : ℝ) / 8) / L ^ 4 := hlen
          _ ≤ U := div_le_div_of_nonneg_right hy (by positivity)
          _ ≤ _ := hlarge
      have hAM : A ≤ M := by
        have h : (1 : ℝ) ≤ a := by exact_mod_cast ha
        dsimp [A]
        linarith
      have hsq' : (n : ℝ) * L ^ v ≤ U ^ 2 :=
        hsq.trans (pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right hy (by positivity)) 2)
      have hτ := LeanLab.Zhan1991.tau_ge_one226 n M U A v
        (by linarith : 1 < (M : ℝ)) hMN hv.le hU.le hlarge hsq'
      have hh := hcancel n M U A d α hMM₀ hMN hU hlarge le_rfl hlen' hAM hτ hα
      have hl' : l ^ (-3 : ℝ) ≤ 8 * (1 / L ^ 3) := by
        have := LeanLab.Zhan1991.log_inverse_cube226 L l hL0 hl0 hLl
        have h3 : L ^ (3 : ℝ) = L ^ (3 : ℕ) := by
          simpa only [Nat.cast_ofNat] using Real.rpow_natCast L 3
        simpa only [Real.rpow_neg hL0.le, h3, one_div] using this
      calc
        _ ≤ K * A * l ^ (-3 : ℝ) := hh
        _ ≤ K * (3 * y) * (8 * (1 / L ^ 3)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA hK) hl'
            (Real.rpow_nonneg hl0.le _) (by positivity)
        _ = (24 * K) * (y / L ^ 3) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    · have htriv : ‖LeanLab.Zhan1991.Sexp α M A‖ ≤ A * l := by
        unfold LeanLab.Zhan1991.Sexp
        rw [hwin]
        calc
          _ ≤ ∑ p ∈ Finset.Ico a (M + 1),
              ‖(ArithmeticFunction.vonMangoldt p : ℂ) * LeanLab.Zhan1991.ee ((p : ℝ) * α)‖ :=
            norm_sum_le _ _
          _ ≤ ∑ _p ∈ Finset.Ico a (M + 1), l := by
            apply Finset.sum_le_sum
            intro p hp
            have hpM : p ≤ M := by have := (Finset.mem_Ico.mp hp).2; omega
            have hp0 : (0 : ℝ) < p := by
              exact_mod_cast (show 0 < p from ha.trans (Finset.mem_Ico.mp hp).1)
            rw [norm_mul, LeanLab.Zhan1991.ee_norm110, mul_one, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact ArithmeticFunction.vonMangoldt_le_log.trans
              (Real.log_le_log hp0 (by exact_mod_cast hpM))
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, hAcast]
      calc
        _ ≤ A * l := htriv
        _ ≤ U * L := mul_le_mul (le_of_not_ge hlarge) hlL hl0.le hU.le
        _ = 1 * (y / L ^ 3) := by dsimp [U]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hpowers := LeanLab.Zhan1991.Sexp_prime_error226 M A α
  rw [hwin] at hpowers
  have hP :
      ‖LeanLab.Zhan1991.Sexp α M A - ∑ p ∈ (Finset.Ico a (M + 1)).filter Nat.Prime,
        (Real.log p : ℂ) * eC (α * p)‖ ≤ |C| * (y / L ^ 3) := by
    have hP := hpowers.trans (hC M)
    have hP' := (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg (M : ℝ))).trans
      (mul_le_mul_of_nonneg_left hsqrt (abs_nonneg C))
    simpa only [eC, LeanLab.Zhan1991.ee, mul_comm (α : ℝ)] using hP.trans hP'
  let P := ∑ p ∈ (Finset.Ico a (M + 1)).filter Nat.Prime, (Real.log p : ℂ) * eC (α * p)
  change ‖P‖ ≤ _
  calc
    _ ≤ ‖LeanLab.Zhan1991.Sexp α M A‖ + ‖LeanLab.Zhan1991.Sexp α M A - P‖ := by
      simpa only [norm_sub_rev P (LeanLab.Zhan1991.Sexp α M A)] using
        norm_le_norm_add_norm_sub (LeanLab.Zhan1991.Sexp α M A) P
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add hweighted hP

/-- Song page 3, Lemma 3. CONDITIONAL ON Zhan 1991 Theorems 2 and 3.
On the complement of the widened rational arcs, the ordinary prime
supremum has the required inverse fourth power of log n. -/
theorem gS_off_rational_arcs_of_zhan786
    (h2 : LeanLab.Zhan1991.Theorem2) (h3 : LeanLab.Zhan1991.Theorem3) :
    ∃ d B : ℝ, 0 < d ∧ 0 ≤ B ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ y : ℝ,
      (n : ℝ) ^ ((7 : ℝ) / 8) ≤ y → y ≤ (n : ℝ) / 3 →
      ∀ α : ℝ, α ∉ LeanLab.Zhan1991.majorArcs110 n (y / Real.log (n : ℝ) ^ 4) d →
        ‖gS n y α‖ ≤ B * (y / Real.log (n : ℝ) ^ 4) := by
  obtain ⟨d, K, hd, hK, N₁, hlog⟩ := log_prime_prefix_off_rational_arcs786 h2 h3
  obtain ⟨N₂, hN₂⟩ := seven_eighths_log_budget786 0 0
  refine ⟨d, 2 * K + 2, hd, by positivity, max 4 (max N₁ N₂), ?_⟩
  intro n hn y hy hy3 α hα
  obtain ⟨hn2, hL1, _, _, hroot⟩ := hN₂ n (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hy1 : 1 ≤ y := (Real.one_le_rpow hn1 (by norm_num)).trans hy
  have hL0 : 0 < Real.log (n : ℝ) := by linarith
  have hD0 : 0 ≤ K * (y / Real.log (n : ℝ) ^ 3) := by positivity
  have hroot' : Real.sqrt (n : ℝ) ≤ y / Real.log (n : ℝ) ^ 4 :=
    (le_div_iff₀ (by positivity)).mpr (hroot.trans hy)
  have hroot1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) :=
    (Real.le_sqrt zero_le_one (by positivity)).mpr (by simpa using hn1)
  have hp := gS_of_log_prefixes786 n (by omega) y α _ hy1 hy3 hD0
    (fun M a ha haM hMN hwidth =>
      have ha1 : (1 : ℝ) ≤ a := hroot1.trans ha
      hlog n (by omega) y hy α hα M a (ha.trans (by exact_mod_cast haM)) hMN
        (by exact_mod_cast ha1) (by omega) hwidth)
  calc
    _ ≤ 2 * Real.sqrt (n : ℝ) + 2 * (K * (y / Real.log (n : ℝ) ^ 3)) / Real.log (n : ℝ) := hp
    _ ≤ 2 * (y / Real.log (n : ℝ) ^ 4) +
        2 * (K * (y / Real.log (n : ℝ) ^ 3)) / Real.log (n : ℝ) := by linarith
    _ = _ := by
      field_simp
      ring

end

end LeanLab.Song2020.Lemma3MinorArcs786

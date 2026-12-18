/-
P0069 pages 33 and 42. Nonprincipal prime-window estimates for the
ordered C7 cofactor branches.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp312bFeed1122UpperSupply

namespace LeanLab.BHP1997.T131C7Nonprincipal866

open Filter

/-- P0069 pages 33 and 42. A nonprincipal prime window with a
power-size lower endpoint has a uniform stretched exponential saving. -/
theorem nonprincipal_prime_window_reference_saving {a A : ℝ} (ha : 0 < a) (hA : 0 < A)
    (M : ℝ) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ m n : ℕ,
      x ^ a ≤ (m : ℝ) → m ≤ n → (n : ℝ) ≤ x →
      ‖∑ p ∈ (Finset.Ioc m n).filter Nat.Prime, χ (p : ZMod q)‖ ≤
        C * n * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) * Real.log x ^ (-M) := by
  obtain ⟨c, K, hc, hK, hsw⟩ :=
    Task792UpperSupply.c5_nonprincipal_prime_window (2 * A) (by positivity)
  let d := c * Real.sqrt a
  have hd : 0 < d := mul_pos hc (Real.sqrt_pos.mpr ha)
  let C := 2 * K + 4 * Real.exp (c ^ 2 / 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hroot : Tendsto (fun x : ℝ => Real.log x ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop
  have hsixth : Tendsto (fun x : ℝ => Real.log x ^ (1 / 6 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop
  have hexp : ∀ᶠ x : ℝ in atTop,
      Real.log x ^ (M + 1) * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤ 1 := by
    have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 * (M + 1)) 3
      (by norm_num)).comp hroot
    filter_upwards [he.eventually (ge_mem_nhds zero_lt_one), eventually_gt_atTop (1 : ℝ)]
      with x hx hx1
    change (Real.log x ^ (1 / 3 : ℝ)) ^ (3 * (M + 1)) *
      Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤ 1 at hx
    rwa [← Real.rpow_mul (Real.log_pos hx1).le,
      show (1 / 3 : ℝ) * (3 * (M + 1)) = M + 1 by ring] at hx
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hexp.and
    ((hsixth.eventually_ge_atTop (6 / d)).and
      ((Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (max (1 / a) (1 / a ^ 2)))).and
      (((tendsto_rpow_atTop ha).eventually_ge_atTop 2).and (eventually_gt_atTop (1 : ℝ))))))
  refine ⟨C, X, hC, fun x hx q hq hqA χ hχ m n hm hmn hn => ?_⟩
  obtain ⟨hex, hsix, hlog, hlarge, hx1⟩ := hX x hx
  let L := Real.log x
  let R := L ^ (1 / 3 : ℝ)
  let E := Real.exp (-d * Real.sqrt L)
  let η := Real.exp (-3 * R)
  have hL : 0 < L := Real.log_pos hx1
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hlog
  have hm2 : 2 ≤ m := by exact_mod_cast hlarge.trans hm
  have hn2 := hm2.trans hmn
  have hm0 : (0 : ℝ) < m := by positivity
  have hn0 : (0 : ℝ) < n := by positivity
  have hlm : a * L ≤ Real.log (m : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hx1) _) hm
    rw [Real.log_rpow (zero_lt_one.trans hx1)] at h
    exact h
  have hlm1 : 1 ≤ Real.log (m : ℝ) := by
    have h := (le_max_left _ _).trans ((le_max_right _ _).trans hlog)
    have hm' := (div_le_iff₀ ha).mp h
    exact (by simpa only [mul_comm] using hm' : 1 ≤ a * L).trans hlm
  have hqa : (q : ℝ) ≤ Real.log (m : ℝ) ^ (2 * A) := by
    have h := (le_max_right _ _).trans ((le_max_right _ _).trans hlog)
    have hsq : L ≤ (a * L) ^ (2 : ℕ) := by
      have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos ha)).mp h) hL.le
      nlinarith
    have hcomp : L ≤ Real.log (m : ℝ) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      exact hsq.trans (pow_le_pow_left₀ (mul_nonneg ha.le hL.le) hlm 2)
    rw [Real.rpow_mul (by linarith : 0 ≤ Real.log (m : ℝ))]
    exact hqA.trans (Real.rpow_le_rpow hL.le hcomp hA.le)
  have hEm : Real.exp (-c * Real.sqrt (Real.log (m : ℝ))) ≤ E := by
    have hs := Real.sqrt_le_sqrt hlm
    rw [Real.sqrt_mul ha.le] at hs
    apply Real.exp_le_exp.mpr
    dsimp [E, d]
    nlinarith [mul_le_mul_of_nonneg_left hs hc.le]
  have hEn : Real.exp (-c * Real.sqrt (Real.log (n : ℝ))) ≤ E := by
    refine (Real.exp_le_exp.mpr ?_).trans hEm
    have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have h := Real.sqrt_le_sqrt (Real.log_le_log hm0 hmnR)
    nlinarith [mul_le_mul_of_nonneg_left h hc.le]
  have hSn : Real.sqrt (n : ℝ) ≤ Real.exp (c ^ 2 / 2) * ((n : ℝ) * E) := by
    refine (LeanLab.PNTPort.PsiChi.sqrt_le_exp_sqrt_log (c := c) ?_).trans ?_
    · exact_mod_cast (by omega : 1 ≤ n)
    · gcongr
  have hlN : Real.log (n : ℝ) ≤ L := Real.log_le_log hn0 hn
  have hden : 1 ≤ Real.log ((m : ℝ) + 1) :=
    hlm1.trans (Real.log_le_log hm0 (by linarith))
  haveI : NeZero q := ⟨by omega⟩
  have hprime := hsw m n hm2 hmn q χ hχ hqa
  have hnum : 2 * K * (n : ℝ) * Real.exp (-c * Real.sqrt (Real.log (m : ℝ))) +
      4 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ C * n * (L * E) := by
    calc
      _ ≤ 2 * K * (n : ℝ) * E + 4 * (Real.exp (c ^ 2 / 2) * ((n : ℝ) * E)) * L := by gcongr
      _ ≤ 2 * K * (n : ℝ) * E * L + 4 * (Real.exp (c ^ 2 / 2) * ((n : ℝ) * E)) * L := by
        refine add_le_add ?_ le_rfl
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hL1
          (by positivity : 0 ≤ 2 * K * (n : ℝ) * E)
      _ = _ := by dsimp [C]; ring
  have hη2 : E ≤ η * η := by
    have hmul := mul_le_mul_of_nonneg_left ((div_le_iff₀ hd).mp hsix) (by positivity : 0 ≤ R)
    have heq : L ^ (1 / 6 : ℝ) * R = Real.sqrt L := by
      rw [show R = L ^ (1 / 3 : ℝ) by rfl, ← Real.rpow_add hL, Real.sqrt_eq_rpow]
      congr 1
      norm_num
    have hthreshold : 6 * R ≤ d * Real.sqrt L := by
      calc
        6 * R = R * 6 := by ring
        _ ≤ R * (L ^ (1 / 6 : ℝ) * d) := hmul
        _ = d * (L ^ (1 / 6 : ℝ) * R) := by ring
        _ = _ := by rw [heq]
    dsimp [E, η]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by change -d * Real.sqrt L ≤ -3 * R + -3 * R; linarith only [hthreshold])
  have hsmall : L * η ≤ L ^ (-M) := by
    calc
      _ = L ^ (-M) * (L ^ (M + 1) * η) := by
        rw [← mul_assoc, ← Real.rpow_add hL, show -M + (M + 1) = 1 by ring, Real.rpow_one]
      _ ≤ _ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hex (by positivity : 0 ≤ L ^ (-M))
  have hscale : L * E ≤ η * L ^ (-M) := by
    calc
      _ ≤ L * (η * η) := mul_le_mul_of_nonneg_left hη2 hL.le
      _ = η * (L * η) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsmall (by positivity)
  refine (hprime.trans ((div_le_self (by positivity) hden).trans hnum)).trans ?_
  change C * (n : ℝ) * (L * E) ≤ C * (n : ℝ) * η * L ^ (-M)
  calc
    _ ≤ (C * (n : ℝ)) * (η * L ^ (-M)) :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = _ := by ring

/-- P0069 pages 33 and 42. A finite union of final-prime windows
with logarithmically bounded total upper endpoints has every
logarithmic saving relative to the reference width. -/
theorem nonprincipal_prime_window_sum_saving {ι : Type*} {a A : ℝ} (ha : 0 < a) (hA : 0 < A)
    (D : ℝ) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ (S : Finset ι) (lo hi : ι → ℕ) (c : ι → ℂ),
      (∀ i ∈ S, ‖c i‖ ≤ 1) →
      (∀ i ∈ S, lo i ≤ hi i → x ^ a ≤ (lo i : ℝ) ∧ (hi i : ℝ) ≤ x) →
      (∑ i ∈ S, (hi i : ℝ)) ≤ x * Real.log x ^ D →
      ‖∑ i ∈ S, c i * ∑ p ∈ (Finset.Ioc (lo i) (hi i)).filter Nat.Prime, χ (p : ZMod q)‖ ≤
        C * Decomp312c.referenceWidth x * Real.log x ^ (-A) := by
  obtain ⟨C, X, hC, hX⟩ := nonprincipal_prime_window_reference_saving ha hA (A + D)
  refine ⟨C, max X 2, hC, fun x hx q hq hqA χ hχ S lo hi c hc hdata hmass => ?_⟩
  have hx1 : 1 < x := (by norm_num : (1 : ℝ) < 2).trans_le ((le_max_right _ _).trans hx)
  let L := Real.log x
  let E := Real.exp (-3 * L ^ (1 / 3 : ℝ))
  let N := L ^ (-(A + D))
  have hL : 0 < L := Real.log_pos hx1
  have hcoef (i : ι) (hiS : i ∈ S) :
      ‖c i * ∑ p ∈ (Finset.Ioc (lo i) (hi i)).filter Nat.Prime, χ (p : ZMod q)‖ ≤
        (C * E * N) * (hi i : ℝ) := by
    by_cases h : lo i ≤ hi i
    · obtain ⟨hlo, hu⟩ := hdata i hiS h
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hc _ hiS)).trans ?_
      have hw := hX x ((le_max_left _ _).trans hx) q hq hqA χ hχ (lo i) (hi i) hlo h hu
      exact hw.trans_eq (by dsimp [E, N, L]; ring)
    · rw [Finset.Ioc_eq_empty (by omega : ¬lo i < hi i), Finset.filter_empty, Finset.sum_empty, mul_zero, norm_zero]
      dsimp [N]
      positivity
  have hsum := (norm_sum_le _ _).trans (Finset.sum_le_sum hcoef)
  rw [← Finset.mul_sum] at hsum
  have hpow : N * L ^ D = L ^ (-A) := by
    dsimp [N]
    rw [← Real.rpow_add hL, show -(A + D) + D = -A by ring]
  calc
    _ ≤ (C * E * N) * ∑ i ∈ S, (hi i : ℝ) := hsum
    _ ≤ (C * E * N) * (x * L ^ D) := mul_le_mul_of_nonneg_left hmass (by dsimp [E, N]; positivity)
    _ = C * ((E * x) * (N * L ^ D)) := by ring
    _ = _ := by rw [hpow]; dsimp [Decomp312c.referenceWidth, E, L]; ring

/-- P0069 pages 33 and 42. Completing any family of short products
by a final prime has every logarithmic saving for a nonprincipal
character. The lower endpoint can include any ordering cutoff. -/
theorem nonprincipal_prime_completion_saving (d : ℕ) {β A : ℝ} (hβ : β < 1) (hA : 0 < A) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ S : Finset (Fin d → ℕ),
      S ⊆ Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 ⌊x⌋₊) →
      (∀ p ∈ S, (∏ i, (p i : ℝ)) ≤ x ^ β) →
      ∀ z : (Fin d → ℕ) → ℕ,
        let P (p : Fin d → ℕ) := ∏ i, p i
        ‖∑ p ∈ S, χ ((P p : ℕ) : ZMod q) *
            ∑ n ∈ (Finset.Ioc (max (⌊x - Decomp312c.referenceWidth x⌋₊ / P p) (z p))
                (⌊x⌋₊ / P p)).filter Nat.Prime, χ (n : ZMod q)‖ ≤
          C * Decomp312c.referenceWidth x * Real.log x ^ (-A) := by
  classical
  let a := (1 - β) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  obtain ⟨C, X₀, hC, hX₀⟩ := nonprincipal_prime_window_sum_saving
    (ι := Fin d → ℕ) ha hA ((d : ℝ) + 1)
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop ha).eventually_ge_atTop (8 : ℝ)).and
      (Real.tendsto_log_atTop.eventually_ge_atTop (2 ^ d : ℝ)))
  refine ⟨C, max (max X₀ X₁) 4, hC, fun x hx q hq hqA χ hχ S hS hprod z => ?_⟩
  intro P
  have hx4 : 4 ≤ x := (le_max_right _ _).trans hx
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := zero_lt_one.trans hx1
  let L := Real.log x
  let U := ⌊x⌋₊
  let V := ⌊x - Decomp312c.referenceWidth x⌋₊
  obtain ⟨ha8, hL2⟩ := hX₁ x ((le_max_right X₀ X₁).trans ((le_max_left _ _).trans hx))
  have hL1 : 1 ≤ L := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hL2
  have hLp : 0 < L := zero_lt_one.trans_le hL1
  have hUle : (U : ℝ) ≤ x := Nat.floor_le hx0.le
  have hUpos : 0 < U := Nat.floor_pos.mpr hx1.le
  have hV : x / 4 ≤ (V : ℝ) := by
    have hY := Decomp312c.referenceWidth_lt_half_x (x := x) (by linarith)
    have hf := Nat.lt_floor_add_one (x - Decomp312c.referenceWidth x)
    change x - Decomp312c.referenceWidth x < (V : ℝ) + 1 at hf
    linarith
  let lo (p : Fin d → ℕ) := max (V / P p) (z p)
  let hi (p : Fin d → ℕ) := U / P p
  have hp_pos (p : Fin d → ℕ) (hp : p ∈ S) : ∀ i, 0 < p i :=
    fun i => (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (hS hp) i)).1
  have hPpos (p : Fin d → ℕ) (hp : p ∈ S) : 0 < P p :=
    Finset.prod_pos fun i _ => hp_pos p hp i
  have hUpper (p : Fin d → ℕ) (hp : p ∈ S) : (hi p : ℝ) ≤ x / (P p : ℝ) := by
    have hP0 : (0 : ℝ) < P p := by exact_mod_cast hPpos p hp
    apply (le_div_iff₀ hP0).2
    have h := Nat.div_mul_le_self U (P p)
    exact (show (hi p : ℝ) * (P p : ℝ) ≤ U by exact_mod_cast h).trans hUle
  have hdata (p : Fin d → ℕ) (hp : p ∈ S) (hl : lo p ≤ hi p) :
      x ^ a ≤ (lo p : ℝ) ∧ (hi p : ℝ) ≤ x := by
    have hP0 : (0 : ℝ) < P p := by exact_mod_cast hPpos p hp
    have hp1 : (1 : ℝ) ≤ P p := by exact_mod_cast hPpos p hp
    have hPx : (P p : ℝ) ≤ x ^ β := by simpa only [P, Nat.cast_prod] using hprod p hp
    refine ⟨?_, (hUpper p hp).trans (div_le_self hx0.le hp1)⟩
    have hr : V < (lo p + 1) * P p := (Nat.div_lt_iff_lt_mul (hPpos p hp)).mp
      ((le_max_left _ _).trans_lt (Nat.lt_succ_self (lo p)))
    have hmR : (V : ℝ) < ((lo p : ℝ) + 1) * P p := by exact_mod_cast hr
    have hb : x / 4 < ((lo p : ℝ) + 1) * x ^ β :=
      (hV.trans_lt hmR).trans_le (mul_le_mul_of_nonneg_left hPx (by positivity))
    have he : x ^ β * (x ^ a) ^ (2 : ℕ) = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0,
        show β + a * (↑(2 : ℕ) : ℝ) = 1 by push_cast; dsimp [a]; ring, Real.rpow_one]
    have hβp : 0 < x ^ β := Real.rpow_pos_of_pos hx0 _
    have hq : (x ^ a) ^ (2 : ℕ) / 4 < (lo p : ℝ) + 1 := by
      apply lt_of_mul_lt_mul_right _ hβp.le
      calc
        _ = x / 4 := by linear_combination he / 4
        _ < _ := hb
    nlinarith only [hq, ha8, mul_nonneg (sub_nonneg.mpr ha8)
      (show 0 ≤ x ^ a by positivity)]
  have hsumRecip : ∑ p ∈ S, (∏ i, (p i : ℝ))⁻¹ ≤ (1 + L) ^ d := by
    have hsumU : (∑ n ∈ Finset.Icc 1 U, (n : ℝ)⁻¹) ≤ 1 + Real.log (U : ℝ) := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        using harmonic_le_one_add_log U
    have hlogU : Real.log (U : ℝ) ≤ L :=
      Real.log_le_log (by exact_mod_cast hUpos) hUle
    calc
      _ ≤ ∑ p ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 U), (∏ i, (p i : ℝ))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => by positivity
      _ = (∑ n ∈ Finset.Icc 1 U, (n : ℝ)⁻¹) ^ d := by
        simp only [← Finset.prod_inv_distrib]
        rw [Finset.sum_prod_piFinset (Finset.Icc 1 U) (fun _ : Fin d => fun n : ℕ => (n : ℝ)⁻¹)]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
        (hsumU.trans (add_le_add le_rfl hlogU)) d
  have hsumU : ∑ p ∈ S, (hi p : ℝ) ≤ x * L ^ ((d : ℝ) + 1) := by
    refine (Finset.sum_le_sum hUpper).trans ?_
    simp only [div_eq_mul_inv, ← Finset.mul_sum, P, Nat.cast_prod]
    refine mul_le_mul_of_nonneg_left (hsumRecip.trans ?_) hx0.le
    calc
      _ ≤ (2 * L) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ L ^ ((d : ℝ) + 1) := by
        rw [mul_pow, Real.rpow_add hLp, Real.rpow_natCast, Real.rpow_one, mul_comm (L ^ d) L]
        exact mul_le_mul_of_nonneg_right hL2 (by positivity)
  exact hX₀ x ((le_max_left X₀ X₁).trans ((le_max_left _ _).trans hx)) q hq hqA χ hχ
    S lo hi (fun p => χ ((P p : ℕ) : ZMod q))
    (fun p _ => DirichletCharacter.norm_le_one χ _) hdata hsumU

end LeanLab.BHP1997.T131C7Nonprincipal866

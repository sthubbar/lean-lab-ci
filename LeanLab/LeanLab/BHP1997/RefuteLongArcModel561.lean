import LeanLab.BHP1997.SPLIT_leaf_long_prefix_replacement561

namespace LeanLab.BHP1997.Decomp561n

open Complex Thm2 MeasureTheory Set Decomp561d Decomp561e

set_option maxHeartbeats 800000 in
/-- P0069 page 7 fixes the major arc cutoff before taking x large. The
sealed auxiliary bound puts the threshold before the cutoff. A long prime
spike and a short spike give a constant Fourier integrand at modulus one. -/
theorem leaf_long_arc_model_replacement561_false :
    ¬ (type_of% @leaf_long_arc_model_replacement561) := by
  classical
  rintro ⟨ε₀, hε₀, h⟩
  let ε := min (ε₀ / 2) (1 / 10)
  let θ : ℝ := 11 / 20 + ε
  have hε : 0 < ε := lt_min (half_pos hε₀) (by norm_num)
  have hεlt : ε < ε₀ := (min_le_left _ _).trans_lt (by linarith)
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hθ1 : θ < 1 := by dsimp [θ]; linarith [show ε ≤ 1 / 10 from min_le_right _ _]
  let Y (x : ℝ) := x ^ θ
  let H (x : ℝ) := x ^ (θ * (2 * (1 / 16 - 1 / 10 ^ 5)))
  let f (x : ℝ) := x - (3 / 2) * Y x
  let p (x : ℝ) : ℕ := ⌊f x⌋₊
  let N (x : ℝ) : ℕ := 2 * ⌈x / 2⌉₊
  let m (x : ℝ) : ℕ := N x - p x
  let a (x : ℝ) (n : ℕ) : ℂ := if n = p x ∧ (p x).Prime then 1 else 0
  let b (x : ℝ) (n : ℕ) : ℂ := if n = m x then 1 else 0
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (show 0 < 1 - θ by linarith)).eventually_ge_atTop 4)
  have hFour (x : ℝ) (hxS : S ≤ x) (hx0 : 0 < x) : 4 * Y x ≤ x := by
    calc
      _ ≤ x ^ (1 - θ) * Y x := mul_le_mul_of_nonneg_right (hS x hxS) (Real.rpow_nonneg hx0.le _)
      _ = x := by
        change x ^ (1 - θ) * x ^ θ = x
        rw [← Real.rpow_add hx0, sub_add_cancel, Real.rpow_one]
  have hfLarge (x : ℝ) (hxS : S ≤ x) (hx0 : 0 < x) : x / 2 ≤ f x := by
    have h₁ := hFour x hxS hx0
    dsimp only [f]
    linarith
  have hdist := h ε hε hεlt a b 0 (by
    intro A _hA
    obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp
      ((isLittleO_log_rpow_rpow_atTop A hθ).bound (show (0 : ℝ) < 1 by norm_num))
    refine ⟨max B 2, fun y hy q _hq _hql χ t _ht => ?_⟩
    have hy2 := (le_max_right B (2 : ℝ)).trans hy
    have hy0 : 0 < y := by linarith
    have hlog : 0 < Real.log y := Real.log_pos (by linarith)
    have hpow := hB y ((le_max_left _ _).trans hy)
    change ‖Real.log y ^ A‖ ≤ 1 * ‖Y y‖ at hpow
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _), one_mul] at hpow
    have hsav : 1 ≤ Y y * Real.log y ^ (-A) := by
      rw [Real.rpow_neg hlog.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hlog _), one_mul]
      exact hpow
    let I := (Finset.Ioc ⌊y - 2 * Y y⌋₊ ⌊y⌋₊).filter (fun n : ℕ => (n : ℝ) ≤ t)
    change ‖∑ n ∈ I, (a y n * χ (n : ZMod q) - delta χ * ((0 : ℝ) : ℂ) / Real.log y)‖ ≤
      max B 2 * Y y * Real.log y ^ (-A)
    simp only [Complex.ofReal_zero, mul_zero, zero_div, sub_zero]
    have hn : ‖∑ n ∈ I, a y n * χ (n : ZMod q)‖ ≤ 1 := by
      by_cases hp : (p y).Prime
      · simp only [a, hp, and_true, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq']
        split_ifs
        · exact DirichletCharacter.norm_le_one χ _
        · simp
      · simp [a, hp]
    refine hn.trans (hsav.trans ?_)
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _)))
  have hrough := hdist (by
    intro A _hA
    obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp
      ((isLittleO_log_rpow_rpow_atTop A zero_lt_one).bound (show (0 : ℝ) < 1 / 8 by norm_num))
    refine ⟨max (max B S) 8, fun x hx n hn => ?_⟩
    have hxB := (le_max_left B S).trans ((le_max_left _ _).trans hx)
    have hxS := (le_max_right B S).trans ((le_max_left _ _).trans hx)
    have hx8 := (le_max_right _ _).trans hx
    have hx0 : 0 < x := by linarith
    by_cases hp : n = p x ∧ (p x).Prime
    · exfalso
      obtain ⟨rfl, hp⟩ := hp
      have hpow := hB x hxB
      rw [Real.rpow_one, Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _),
        Real.norm_of_nonneg hx0.le] at hpow
      have hpgt : Real.log x ^ A < (p x : ℝ) := by
        have hf := hfLarge x hxS hx0
        have hfl := Nat.lt_floor_add_one (f x)
        change f x < (p x : ℝ) + 1 at hfl
        linarith
      have hd : p x ∣ primorialBelow (Real.log x ^ A) := by
        by_contra hd
        exact hn (hp.coprime_iff_not_dvd.mpr hd)
      unfold primorialBelow at hd
      obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hd
      have hqdata := (Finset.mem_filter.mp hq).2
      have hpq' : (p x : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.le_of_dvd hqdata.1.pos hpq)
      linarith [hqdata.2]
    · simp [a, hp])
  obtain ⟨C, hC⟩ := hrough 1 zero_lt_one
  obtain ⟨V, hV⟩ := Filter.eventually_atTop.mp ((tendsto_rpow_atTop hθ).eventually_ge_atTop 8)
  have hθH : 0 < θ * (2 * (1 / 16 - 1 / 10 ^ 5)) := mul_pos hθ (by norm_num)
  obtain ⟨W, hW⟩ := Filter.eventually_atTop.mp ((tendsto_rpow_atTop hθH).eventually_ge_atTop 2)
  let X := max (max C S) (max (max V W) (Real.exp 2))
  have hXe : Real.exp 2 ≤ X := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨prime, hpceil, hp⟩ := Nat.exists_infinite_primes ⌈f X⌉₊
  have hpX : f X ≤ (prime : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hpceil)
  let U := max X (max S (2 * (prime : ℝ)))
  have hXU : X ≤ U := le_max_left _ _
  have hU0 : 0 < U := (Real.exp_pos _).trans_le (hXe.trans hXU)
  have hpU : (prime : ℝ) ≤ f U := by
    have hp2 : 2 * (prime : ℝ) ≤ U := (le_max_right _ _).trans (le_max_right _ _)
    exact (by linarith : (prime : ℝ) ≤ U / 2).trans
      (hfLarge U ((le_max_left _ _).trans (le_max_right _ _)) hU0)
  have hfc : Continuous f := continuous_id.sub (continuous_const.mul
    (continuous_id.rpow_const (fun _ => Or.inr hθ.le)))
  obtain ⟨x, hx, hpx⟩ := intermediate_value_Icc hXU hfc.continuousOn
    (show (prime : ℝ) ∈ Icc (f X) (f U) from ⟨hpX, hpU⟩)
  have hxC : C ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx.1
  have hxS : S ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx.1
  have hxV : V ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hx.1)
  have hxW : W ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hx.1)
  have hx0 := (Real.exp_pos _).trans_le (hXe.trans hx.1)
  have hY : 8 ≤ Y x := hV x hxV
  have hH : 2 ≤ H x := hW x hxW
  have hpx' : p x = prime := by simp [p, hpx]
  have hprime : (p x).Prime := hpx' ▸ hp
  have hpRx : (p x : ℝ) = x - (3 / 2) * Y x := by rw [hpx']; exact hpx.symm
  have hNlo : x ≤ (N x : ℝ) := by
    have hc := Nat.le_ceil (x / 2)
    dsimp [N]
    push_cast
    linarith
  have hNhi : (N x : ℝ) < x + 2 := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ x / 2 by positivity)
    dsimp [N]
    push_cast
    linarith
  have hpN : p x ≤ N x := by
    exact_mod_cast (show (p x : ℝ) ≤ (N x : ℝ) by linarith)
  have hmp : (m x : ℝ) = (N x : ℝ) - (p x : ℝ) := Nat.cast_sub hpN
  have hN : N x ∈ frequencies512 ε x := by
    unfold frequencies512
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hNlo, Nat.le_floor ?_⟩, ?_⟩
    · change (N x : ℝ) ≤ x + H x
      linarith
    · exact ⟨⌈x / 2⌉₊, by dsimp [N]; omega⟩
  let I := Finset.Ioc ⌊x - 2 * Y x⌋₊ ⌊x⌋₊
  let J := Finset.Ioc ⌊Y x⌋₊ ⌊2 * Y x⌋₊
  have hpI : p x ∈ I := Finset.mem_Ioc.mpr
    ⟨(Nat.floor_lt (by linarith [hFour x hxS hx0])).2 (by linarith),
      Nat.le_floor (by linarith)⟩
  have hmJ : m x ∈ J := Finset.mem_Ioc.mpr
    ⟨(Nat.floor_lt (by linarith)).2 (by linarith), Nat.le_floor (by linarith)⟩
  have haPoly (s : ℝ) : polynomial512 I (a x) s =
      @fourier 1 (p x : ℤ) (s : AddCircle (1 : ℝ)) := by
    simp only [polynomial512, a, hprime, and_true, ite_mul, zero_mul, one_mul,
      Finset.sum_ite_eq', ite_eq_left hpI]
  have hbPoly (s : ℝ) : polynomial512 J (b x) s =
      @fourier 1 (m x : ℤ) (s : AddCircle (1 : ℝ)) := by
    simp only [polynomial512, b, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', ite_eq_left hmJ]
  have hbMass : ∑ n ∈ J, ‖b x n‖ = 1 := by
    simp [b, apply_ite, Finset.sum_ite_eq', hmJ]
  have hphase (s : ℝ) : integrand512 ε x (a x) (b x) (N x) s = 1 := by
    change polynomial512 I (a x) s * polynomial512 J (b x) s *
      @fourier 1 (-(N x : ℤ)) (s : AddCircle (1 : ℝ)) = 1
    rw [haPoly, hbPoly, ← fourier_add, ← fourier_add]
    have hsum : (p x : ℤ) + (m x : ℤ) + -(N x : ℤ) = 0 := by
      dsimp [m]
      omega
    rw [hsum, fourier_zero]
  let L := Real.log x
  have hlog : 2 ≤ L := (Real.le_log_iff_exp_le hx0).mpr (hXe.trans hx.1)
  have hL : 0 < L := by linarith
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
  let D := max C 0 / Real.log L
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hq : (1 : ℝ) ≤ Real.log x ^ (2 * D) := Real.one_le_rpow (by linarith) (by positivity)
  have h1 := hC x hxC D hD (N x) hN 1 (by norm_num) (by simpa using hq) 1 (by simp)
  let w := L ^ (4 * D) / Y x
  have hw : 0 < w := div_pos (Real.rpow_pos_of_pos hL _) (by linarith)
  simp only [ofReal_zero, zero_div, zero_mul, sub_zero, hphase, Nat.cast_one, one_mul] at h1
  change ‖(∫ _s in -w..w, (1 : ℂ))‖ ≤
    C * L ^ (-(1 + 6 * D + 3)) * w * (∑ n ∈ J, ‖b x n‖) at h1
  simp only [intervalIntegral.integral_const, hbMass, mul_one, Complex.real_smul,
    Complex.norm_real, Real.norm_eq_abs] at h1
  have h₂ : 2 ≤ C * L ^ (-(1 + 6 * D + 3)) := by
    apply (le_of_mul_le_mul_right _ hw)
    rw [abs_of_nonneg (show 0 ≤ w - -w by linarith), show w - -w = 2 * w by ring] at h1
    exact h1
  have hDlog : D * Real.log L = max C 0 := div_mul_cancel₀ _ hlogL.ne'
  have hCe : C ≤ Real.exp (max C 0) := by linarith [Real.add_one_le_exp (max C 0), le_max_left C 0]
  have hsmall : C * L ^ (-(1 + 6 * D + 3)) ≤ 1 := calc
    _ ≤ Real.exp (max C 0) * L ^ (-(1 + 6 * D + 3)) :=
      mul_le_mul_of_nonneg_right hCe (Real.rpow_nonneg hL.le _)
    _ = Real.exp (max C 0 + Real.log L * (-(1 + 6 * D + 3))) := by
      rw [Real.rpow_def_of_pos hL, Real.exp_add]
    _ ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      rw [Real.exp_zero]
      have h₀ : 0 ≤ max C 0 := le_max_right _ _
      calc
        _ = max C 0 - 6 * (D * Real.log L) - 4 * Real.log L := by ring
        _ ≤ 0 := by rw [hDlog]; linarith
  linarith

end LeanLab.BHP1997.Decomp561n

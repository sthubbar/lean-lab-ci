import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_lower_window_mid

namespace LeanLab.HelfgottMajor.Decomp431a

open Real Complex MeasureTheory Set LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp389b

section SmallDeltaAux
open Real Complex MeasureTheory Filter Set
open scoped BigOperators Topology
open P2MP1.GaussSmallBridge


namespace TestSD

lemma ndiv_eq (a b : ℕ) : Nat.div a b = a / b := rfl

lemma ite_false_eq_true_loc {c : Prop} [Decidable c] {b : Bool}
    (h : (if c then b else false) = true) : c ∧ b = true := by
  by_cases hc : c
  · exact ⟨hc, by simpa [if_pos hc] using h⟩
  · simp [if_neg hc] at h

lemma norm_le_of_re_im_sq {w : ℂ} {ar ai u : ℝ}
    (har : |w.re| ≤ ar) (hai : |w.im| ≤ ai) (hu : 0 ≤ u)
    (hsq : ar ^ 2 + ai ^ 2 ≤ u ^ 2) : ‖w‖ ≤ u := by
  have hw2 : ‖w‖ ^ 2 ≤ u ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hr2 : w.re * w.re ≤ ar ^ 2 := by
      have : |w.re| ^ 2 ≤ ar ^ 2 := pow_le_pow_left₀ (abs_nonneg _) har 2
      rwa [sq_abs, sq] at this
    have hi2 : w.im * w.im ≤ ai ^ 2 := by
      have : |w.im| ^ 2 ≤ ai ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hai 2
      rwa [sq_abs, sq] at this
    linarith
  nlinarith [norm_nonneg w]

lemma norm_ge_of_re_im_sq {w : ℂ} {lr li l : ℝ}
    (hlr : 0 ≤ lr) (hli : 0 ≤ li) (hr : lr ≤ |w.re|) (hi : li ≤ |w.im|)
    (_hl : 0 ≤ l) (hsq : l ^ 2 ≤ lr ^ 2 + li ^ 2) : l ≤ ‖w‖ := by
  have hw2 : l ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hr2 : lr ^ 2 ≤ w.re * w.re := by
      have : lr ^ 2 ≤ |w.re| ^ 2 := pow_le_pow_left₀ hlr hr 2
      rw [sq_abs] at this; nlinarith [this]
    have hi2 : li ^ 2 ≤ w.im * w.im := by
      have : li ^ 2 ≤ |w.im| ^ 2 := pow_le_pow_left₀ hli hi 2
      rw [sq_abs] at this; nlinarith [this]
    linarith
  nlinarith [norm_nonneg w]

lemma onatMulDiv_zero_num (z u : Nat) (neg : Bool) (den : Nat) :
    onatMulDiv z u neg 0 den = z := by
  have hdiv : Nat.div 0 den = 0 := by
    rw [ndiv_eq, Nat.div_eq_zero_iff]
    omega
  unfold onatMulDiv
  split_ifs <;> simp [Nat.mul_zero, hdiv]

lemma onatAdd_zero_right (z u : Nat) : onatAdd z u z = u := by
  unfold onatAdd
  exact Nat.add_sub_cancel u z

theorem strip23_q_bounds_p1
    {bt : BTree} {ω : ℝ} {shD denLo : Nat}
    {v0r v0i vdr vdi vtr vti vt2r vt2i udMSum up udp uvt2 : Nat}
    (hω : |ω| ≤ 19)
    (hshape : checkBShape bt 0 96 = true)
    (hb : ∀ n < 96,
      |valZ Z_nat (btreeGet bt 0 96 n) - (S_nat : ℝ) * bEx ω n| ≤ uSeq n ∧
      |valZ Z_nat (btreeGet bt 0 96 n)| ≤ (S_nat : ℝ) * 3 ^ 22 + 20000 * 3 ^ 22)
    (hchk : checkStrip S_nat Z_nat W6_HI_nat ERR0_nat ERRD_nat ERRT_nat ERRT2_nat shD (shD * shD) denLo bt 23
      (.M v0r v0i vdr vdi vtr vti vt2r vt2i udMSum (.Q up udp uvt2)) = true) :
    let s₀ : ℂ := (1 / 2 : ℂ) + ((((-((23 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I)
    ‖polyJ0 ω s₀‖ ≤ (up : ℝ) / (S_nat : ℝ) ∧
    ‖polyJt ω s₀‖ ≤ (udp : ℝ) / (S_nat : ℝ) ∧
    ‖polyJt2 ω s₀‖ ≤ (uvt2 : ℝ) / (S_nat : ℝ) ∧
    ‖polyJdRaw ω s₀‖ ≤ (udMSum : ℝ) / (S_nat : ℝ) := by
  intro s₀
  simp only [checkStrip, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.mul_eq, Nat.add_eq, ndiv_eq] at hchk
  obtain ⟨⟨ev0r, ev0i, evdr, evdi, evtr, evti, evt2r, evt2i⟩, hokUd, hqt⟩ := hchk
  -- hqt is checkQTree ... false 0 4 = true
  simp only [checkQTree, Bool.and_eq_true, Nat.ble_eq, Nat.pow_eq, Nat.mul_eq, Nat.add_eq,
    ndiv_eq, Nat.mul_zero, Nat.zero_mul, onatMulDiv_zero_num, onatAdd_zero_right] at hqt
  obtain ⟨_, hok1, hok2, hok3, _⟩ := hqt
  obtain ⟨s0r, s0i, sdr, sdi, str, sti, st2r, st2i⟩ :=
    all_strip_sums_sound hω hshape hb 23 16 (by norm_num)
  rw [← ev0r] at s0r; rw [← ev0i] at s0i; rw [← evdr] at sdr; rw [← evdi] at sdi
  rw [← evtr] at str; rw [← evti] at sti; rw [← evt2r] at st2r; rw [← evt2i] at st2i
  have s0r' : |valZ Z_nat v0r - (S_nat : ℝ) * (polyJ0 ω s₀).re| ≤ E_SUM := by simpa [s₀] using s0r
  have s0i' : |valZ Z_nat v0i - (S_nat : ℝ) * (polyJ0 ω s₀).im| ≤ E_SUM := by simpa [s₀] using s0i
  have sdr' : |valZ Z_nat vdr - (S_nat : ℝ) * (polyJdRaw ω s₀).re| ≤ E_SUM := by simpa [s₀] using sdr
  have sdi' : |valZ Z_nat vdi - (S_nat : ℝ) * (polyJdRaw ω s₀).im| ≤ E_SUM := by simpa [s₀] using sdi
  have str' : |valZ Z_nat vtr - (S_nat : ℝ) * (polyJt ω s₀).re| ≤ E_SUM := by simpa [s₀] using str
  have sti' : |valZ Z_nat vti - (S_nat : ℝ) * (polyJt ω s₀).im| ≤ E_SUM := by simpa [s₀] using sti
  have st2r' : |valZ Z_nat vt2r - (S_nat : ℝ) * (polyJt2 ω s₀).re| ≤ E_SUM := by simpa [s₀] using st2r
  have st2i' : |valZ Z_nat vt2i - (S_nat : ℝ) * (polyJt2 ω s₀).im| ≤ E_SUM := by simpa [s₀] using st2i
  -- helper: bound S*complex from sum info and ok1/2/3
  have bound_of (c : ℂ) (vr vi : Nat) (u : Nat)
      (hv_r : |valZ Z_nat vr - (S_nat : ℝ) * c.re| ≤ E_SUM)
      (hv_i : |valZ Z_nat vi - (S_nat : ℝ) * c.im| ≤ E_SUM)
      (hok : (onatAbs Z_nat vr + PAD_nat : ℕ) * (onatAbs Z_nat vr + PAD_nat : ℕ) +
        (onatAbs Z_nat vi + PAD_nat : ℕ) * (onatAbs Z_nat vi + PAD_nat : ℕ) ≤ u * u) :
      ‖c‖ ≤ (u : ℝ) / (S_nat : ℝ) := by
    have hre : |(S_nat : ℝ) * c.re| ≤ (onatAbs Z_nat vr + PAD_nat : ℕ) := by
      rw [Nat.cast_add, onatAbs_eq_abs]
      have := abs_le_abs_add_err ((S_nat : ℝ) * c.re) (valZ Z_nat vr)
      rw [abs_sub_comm] at this
      linarith [E_SUM_le_PAD]
    have him : |(S_nat : ℝ) * c.im| ≤ (onatAbs Z_nat vi + PAD_nat : ℕ) := by
      rw [Nat.cast_add, onatAbs_eq_abs]
      have := abs_le_abs_add_err ((S_nat : ℝ) * c.im) (valZ Z_nat vi)
      rw [abs_sub_comm] at this
      linarith [E_SUM_le_PAD]
    have hnormS : ‖((S_nat : ℝ) : ℂ) * c‖ ≤ (u : ℝ) := by
      refine norm_le_of_re_im_sq
        (w := ((S_nat : ℝ) : ℂ) * c)
        (ar := ((onatAbs Z_nat vr + PAD_nat : ℕ) : ℝ))
        (ai := ((onatAbs Z_nat vi + PAD_nat : ℕ) : ℝ))
        (u := (u : ℝ)) ?_ ?_ (Nat.cast_nonneg _) ?_
      · simpa [Complex.mul_re] using hre
      · simpa [Complex.mul_im] using him
      · have hok' : (onatAbs Z_nat vr + PAD_nat : ℕ) ^ 2 +
            (onatAbs Z_nat vi + PAD_nat : ℕ) ^ 2 ≤ u ^ 2 := by
          simpa [sq] using hok
        exact_mod_cast hok'
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg S_nat_pos.le] at hnormS
    rw [le_div_iff₀ S_nat_pos]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact bound_of (polyJ0 ω s₀) v0r v0i up s0r' s0i' (by simpa [PAD_nat] using hok1)
  · exact bound_of (polyJt ω s₀) vtr vti udp str' sti' (by simpa [PAD_nat] using hok2)
  · exact bound_of (polyJt2 ω s₀) vt2r vt2i uvt2 st2r' st2i' (by simpa [PAD_nat] using hok3)
  · have hre : |valZ Z_nat vdr - (S_nat : ℝ) * (polyJdRaw ω s₀).re| ≤ E_SUM := sdr'
    have him : |valZ Z_nat vdi - (S_nat : ℝ) * (polyJdRaw ω s₀).im| ≤ E_SUM := sdi' 
    exact bound_of (polyJdRaw ω s₀) vdr vdi udMSum hre him (by simpa [PAD_nat] using hokUd)

end TestSD

namespace TestSD

theorem poly_integrals_eq_p1 (ω t₀ : ℝ) :
    let s₀ : ℂ := (1 / 2 : ℂ) + (t₀ : ℝ) * Complex.I
    let P : ℝ → ℂ := odePoly ω 95
    (IntegrableOn (fun w : ℝ => (w : ℂ) ^ (s₀ - 1) * P w) (Ioc (0 : ℝ) 1) ∧
      ∫ w : ℝ in Ioc (0 : ℝ) 1, (w : ℂ) ^ (s₀ - 1) * P w = polyJ0 ω s₀) ∧
    (IntegrableOn (fun w : ℝ => (w : ℂ) ^ s₀ * P w) (Ioc (0 : ℝ) 1) ∧
      ∫ w : ℝ in Ioc (0 : ℝ) 1, (w : ℂ) ^ s₀ * P w = polyJdRaw ω s₀) ∧
    (IntegrableOn (fun w : ℝ => Complex.I * (Real.log w : ℂ) * (w : ℂ) ^ (s₀ - 1) * P w) (Ioc (0 : ℝ) 1) ∧
      ∫ w : ℝ in Ioc (0 : ℝ) 1, Complex.I * (Real.log w : ℂ) * (w : ℂ) ^ (s₀ - 1) * P w = polyJt ω s₀) ∧
    (IntegrableOn (fun w : ℝ => -(1 / 2 : ℂ) * ((Real.log w : ℂ) * (Real.log w : ℂ)) * (w : ℂ) ^ (s₀ - 1) * P w) (Ioc (0 : ℝ) 1) ∧
      ∫ w : ℝ in Ioc (0 : ℝ) 1, -(1 / 2 : ℂ) * ((Real.log w : ℂ) * (Real.log w : ℂ)) * (w : ℂ) ^ (s₀ - 1) * P w = polyJt2 ω s₀) := by
  -- local copies of the two private lemmas used below
  have odePoly_95_eq_sum (ω w : ℝ) :
      odePoly ω 95 w = ∑ n ∈ Finset.range 96, Complex.I ^ n * (bEx ω n : ℂ) * (w : ℂ) ^ n := by
    have hgen : ∀ m : ℕ, odePoly ω m w =
        ∑ n ∈ Finset.range (m + 1), Complex.I ^ n * (bEx ω n : ℂ) * (w : ℂ) ^ n := by
      intro m
      induction m with
      | zero => simp [odePoly.eq_1, bEx]
      | succ k ih =>
        rw [Finset.sum_range_succ]
        rw [odePoly.eq_2, ih]
    exact hgen 95

  have integrableOn_sum_range {s : Set ℝ}
      (N : ℕ) (term : ℕ → ℝ → ℂ) (h : ∀ n, IntegrableOn (term n) s) :
      IntegrableOn (fun w => ∑ n ∈ Finset.range N, term n w) s := by
    induction N with
    | zero => simp
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (h k)

  intro s₀ P
  have hre : ∀ n : ℕ, 0 < (s₀ + (n : ℂ)).re := fun n => by
    simp [s₀]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hre1 : ∀ n : ℕ, 0 < (s₀ + (n : ℂ) + 1).re := fun n => by
    simp [s₀]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hw_pow : ∀ (w : ℝ), 0 < w → ∀ (z : ℂ) (n : ℕ), (w : ℂ) ^ (z - 1) * (w : ℂ) ^ n = (w : ℂ) ^ (z + (n : ℂ) - 1) := by
    intro w hw z n
    have hw_ne : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
    rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hw_ne]
    congr 1; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- J0
    let term : ℕ → ℝ → ℂ := fun n w => Complex.I ^ n * (bEx ω n : ℂ) * (w : ℂ) ^ (s₀ + (n : ℂ) - 1)
    have hterm : ∀ n, IntegrableOn (term n) (Ioc (0 : ℝ) 1) ∧ ∫ w : ℝ in Ioc (0 : ℝ) 1, term n w =
        Complex.I ^ n * (bEx ω n : ℂ) * (1 / (s₀ + (n : ℂ))) := by
      intro n
      obtain ⟨⟨hi, hv⟩, _, _⟩ := complex_integral_cpow_log_Ioc (hre n)
      exact ⟨hi.const_mul _, by dsimp [term]; rw [integral_const_mul, hv]⟩
    have hcongr : EqOn (fun w : ℝ => (w : ℂ) ^ (s₀ - 1) * P w) (fun w : ℝ => ∑ n ∈ Finset.range 96, term n w) (Ioc (0 : ℝ) 1) := by
      intro w hw
      dsimp [P, term]
      rw [odePoly_95_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have := hw_pow w hw.1 s₀ n
      calc
        ↑w ^ (s₀ - 1) * (Complex.I ^ n * ↑(bEx ω n) * ↑w ^ n)
          = Complex.I ^ n * ↑(bEx ω n) * (↑w ^ (s₀ - 1) * ↑w ^ n) := by ring
        _ = Complex.I ^ n * ↑(bEx ω n) * ↑w ^ (s₀ + ↑n - 1) := by rw [this]
    have hint_sum := integrableOn_sum_range 96 term fun n => (hterm n).1
    refine ⟨hint_sum.congr_fun hcongr.symm measurableSet_Ioc, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_finsetSum _ fun n _ => (hterm n).1]
    rw [polyJ0.eq_1]
    exact Finset.sum_congr rfl fun n _ => (hterm n).2
  · -- JdRaw
    let term : ℕ → ℝ → ℂ := fun n w => Complex.I ^ n * (bEx ω n : ℂ) * (w : ℂ) ^ (s₀ + (n : ℂ) + 1 - 1)
    have hterm : ∀ n, IntegrableOn (term n) (Ioc (0 : ℝ) 1) ∧ ∫ w : ℝ in Ioc (0 : ℝ) 1, term n w =
        Complex.I ^ n * (bEx ω n : ℂ) * (1 / (s₀ + (n : ℂ) + 1)) := by
      intro n
      obtain ⟨⟨hi, hv⟩, _, _⟩ := complex_integral_cpow_log_Ioc (hre1 n)
      exact ⟨hi.const_mul _, by dsimp [term]; rw [integral_const_mul, hv]⟩
    have hcongr : EqOn (fun w : ℝ => (w : ℂ) ^ s₀ * P w) (fun w : ℝ => ∑ n ∈ Finset.range 96, term n w) (Ioc (0 : ℝ) 1) := by
      intro w hw
      dsimp [P, term]
      rw [odePoly_95_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have := hw_pow w hw.1 (s₀ + 1) n
      have hs01 : s₀ + 1 - 1 = s₀ := by ring
      have hs02 : s₀ + 1 + (n : ℂ) - 1 = s₀ + (n : ℂ) + 1 - 1 := by ring
      rw [hs01, hs02] at this
      calc
        ↑w ^ s₀ * (Complex.I ^ n * ↑(bEx ω n) * ↑w ^ n)
          = Complex.I ^ n * ↑(bEx ω n) * (↑w ^ s₀ * ↑w ^ n) := by ring
        _ = Complex.I ^ n * ↑(bEx ω n) * ↑w ^ (s₀ + ↑n + 1 - 1) := by rw [this]
    have hint_sum := integrableOn_sum_range 96 term fun n => (hterm n).1
    refine ⟨hint_sum.congr_fun hcongr.symm measurableSet_Ioc, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_finsetSum _ fun n _ => (hterm n).1]
    rw [polyJdRaw.eq_1]
    exact Finset.sum_congr rfl fun n _ => (hterm n).2
  · -- Jt
    let term : ℕ → ℝ → ℂ := fun n w =>
      (Complex.I ^ n * (bEx ω n : ℂ) * Complex.I) * ((Real.log w : ℂ) * (w : ℂ) ^ (s₀ + (n : ℂ) - 1))
    have hterm : ∀ n, IntegrableOn (term n) (Ioc (0 : ℝ) 1) ∧ ∫ w : ℝ in Ioc (0 : ℝ) 1, term n w =
        Complex.I ^ n * (bEx ω n : ℂ) * (-Complex.I / (s₀ + (n : ℂ)) ^ 2) := by
      intro n
      obtain ⟨_, ⟨hi, hv⟩, _⟩ := complex_integral_cpow_log_Ioc (hre n)
      refine ⟨hi.const_mul _, ?_⟩
      dsimp [term]; rw [integral_const_mul, hv]; ring
    have hcongr : EqOn (fun w : ℝ => Complex.I * (Real.log w : ℂ) * (w : ℂ) ^ (s₀ - 1) * P w)
        (fun w : ℝ => ∑ n ∈ Finset.range 96, term n w) (Ioc (0 : ℝ) 1) := by
      intro w hw
      dsimp [P, term]
      rw [odePoly_95_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have := hw_pow w hw.1 s₀ n
      calc
        Complex.I * ↑(Real.log w) * ↑w ^ (s₀ - 1) * (Complex.I ^ n * ↑(bEx ω n) * ↑w ^ n)
          = (Complex.I ^ n * ↑(bEx ω n) * Complex.I) * (↑(Real.log w) * (↑w ^ (s₀ - 1) * ↑w ^ n)) := by ring
        _ = (Complex.I ^ n * ↑(bEx ω n) * Complex.I) * (↑(Real.log w) * ↑w ^ (s₀ + ↑n - 1)) := by rw [this]
    have hint_sum := integrableOn_sum_range 96 term fun n => (hterm n).1
    refine ⟨hint_sum.congr_fun hcongr.symm measurableSet_Ioc, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_finsetSum _ fun n _ => (hterm n).1]
    rw [polyJt.eq_1]
    exact Finset.sum_congr rfl fun n _ => (hterm n).2
  · -- Jt2
    let term : ℕ → ℝ → ℂ := fun n w =>
      (Complex.I ^ n * (bEx ω n : ℂ) * (-(1 / 2 : ℂ))) *
        (((Real.log w : ℂ) * (Real.log w : ℂ)) * (w : ℂ) ^ (s₀ + (n : ℂ) - 1))
    have hterm : ∀ n, IntegrableOn (term n) (Ioc (0 : ℝ) 1) ∧ ∫ w : ℝ in Ioc (0 : ℝ) 1, term n w =
        Complex.I ^ n * (bEx ω n : ℂ) * (-1 / (s₀ + (n : ℂ)) ^ 3) := by
      intro n
      obtain ⟨_, _, ⟨hi, hv⟩⟩ := complex_integral_cpow_log_Ioc (hre n)
      refine ⟨hi.const_mul _, ?_⟩
      dsimp [term]; rw [integral_const_mul, hv]; ring
    have hcongr : EqOn (fun w : ℝ => -(1 / 2 : ℂ) * ((Real.log w : ℂ) * (Real.log w : ℂ)) * (w : ℂ) ^ (s₀ - 1) * P w)
        (fun w : ℝ => ∑ n ∈ Finset.range 96, term n w) (Ioc (0 : ℝ) 1) := by
      intro w hw
      dsimp [P, term]
      rw [odePoly_95_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have := hw_pow w hw.1 s₀ n
      calc
        -(1 / 2 : ℂ) * (↑(Real.log w) * ↑(Real.log w)) * ↑w ^ (s₀ - 1) *
            (Complex.I ^ n * ↑(bEx ω n) * ↑w ^ n)
          = (Complex.I ^ n * ↑(bEx ω n) * -(1 / 2 : ℂ)) *
              ((↑(Real.log w) * ↑(Real.log w)) * (↑w ^ (s₀ - 1) * ↑w ^ n)) := by ring
        _ = (Complex.I ^ n * ↑(bEx ω n) * -(1 / 2 : ℂ)) *
              ((↑(Real.log w) * ↑(Real.log w)) * ↑w ^ (s₀ + ↑n - 1)) := by rw [this]
    have hint_sum := integrableOn_sum_range 96 term fun n => (hterm n).1
    refine ⟨hint_sum.congr_fun hcongr.symm measurableSet_Ioc, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_finsetSum _ fun n _ => (hterm n).1]
    rw [polyJt2.eq_1]
    exact Finset.sum_congr rfl fun n _ => (hterm n).2



lemma exp_I_quad_bound_le (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - 1 - Complex.I * (x : ℂ)‖ ≤ x ^ 2 / 2 := by
  have hderiv : ∀ (y t : ℝ),
      HasDerivAt (fun t : ℝ => -(((y - t : ℝ) : ℂ) * Complex.I + 1) * Complex.exp (Complex.I * (t : ℂ)))
        ((((y - t : ℝ) : ℂ)) * Complex.exp (Complex.I * (t : ℂ))) t := by
    intro y t
    have hlinC : HasDerivAt (fun t : ℝ => ((y - t : ℝ) : ℂ)) (-1 : ℂ) t := by
      have h : HasDerivAt (fun t : ℝ => y - t) (-1 : ℝ) t := by
        have := (hasDerivAt_id t).const_sub y
        simpa using this
      simpa using h.ofReal_comp
    have hfac : HasDerivAt (fun t : ℝ => -(((y - t : ℝ) : ℂ) * Complex.I + 1)) Complex.I t := by
      have h1 : HasDerivAt (fun t : ℝ => ((y - t : ℝ) : ℂ) * Complex.I) ((-1 : ℂ) * Complex.I) t :=
        hlinC.mul_const Complex.I
      have h2 : HasDerivAt (fun t : ℝ => -(((y - t : ℝ) : ℂ) * Complex.I + 1)) (-((-1 : ℂ) * Complex.I)) t :=
        (h1.add_const 1).neg
      convert h2 using 1
      ring
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ)))
        (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
      have h : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I t := by
        have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) t := by
          simpa using (hasDerivAt_id t).ofReal_comp
        simpa using hid.const_mul Complex.I
      simpa [mul_comm] using h.cexp
    have hmul := hfac.mul hexp
    convert hmul using 1
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination ((↑(y - t)) * Complex.exp (Complex.I * (t : ℂ))) * hI
  have hFTC : ∀ x0 : ℝ, 0 ≤ x0 →
      Complex.exp (Complex.I * (x0 : ℂ)) - 1 - Complex.I * (x0 : ℂ) =
        -∫ t in (0)..x0, ((((x0 - t : ℝ) : ℂ)) * Complex.exp (Complex.I * (t : ℂ))) := by
    intro x0 hx0
    have hcont : Continuous fun t : ℝ =>
        (((x0 - t : ℝ) : ℂ)) * Complex.exp (Complex.I * (t : ℂ)) := by
      fun_prop
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := x0)
      (fun t _ => hderiv x0 t) (hcont.intervalIntegrable 0 x0)
    rw [h]
    simp only [sub_zero, Complex.ofReal_zero, mul_zero, Complex.I_mul_I, zero_add, mul_one,
      Complex.exp_zero]
    push_cast
    ring
  have hbound0 : ∀ x0 : ℝ, 0 ≤ x0 →
      ‖Complex.exp (Complex.I * (x0 : ℂ)) - 1 - Complex.I * (x0 : ℂ)‖ ≤ x0 ^ 2 / 2 := by
    intro x0 hx0
    rw [hFTC x0 hx0, norm_neg]
    have h : ‖∫ t in (0)..x0, ((((x0 - t : ℝ) : ℂ)) * Complex.exp (Complex.I * (t : ℂ)))‖ ≤
        |∫ t in (0)..x0, ‖((((x0 - t : ℝ) : ℂ)) * Complex.exp (Complex.I * (t : ℂ)))‖| :=
      intervalIntegral.norm_integral_le_abs_integral_norm
    refine h.trans ?_
    have hnorm : ∀ t ∈ Set.uIcc (0 : ℝ) x0,
        ‖((((x0 - t : ℝ) : ℂ)) * Complex.exp (Complex.I * (t : ℂ)))‖ = x0 - t := by
      intro t ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [mul_comm Complex.I ((t : ℝ) : ℂ), Complex.norm_exp_ofReal_mul_I]
      rw [Set.uIcc_of_le hx0] at ht
      have : 0 ≤ x0 - t := by linarith [ht.2]
      rw [abs_of_nonneg this, mul_one]
    have hint : ∫ t in (0)..x0, ‖((((x0 - t : ℝ) : ℂ)) * Complex.exp (Complex.I * (t : ℂ)))‖ =
        ∫ t in (0)..x0, (x0 - t) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hEq : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) x0 → t ∈ Set.uIcc (0 : ℝ) x0 := by
        filter_upwards with t
        intro ht
        exact Set.Ioc_subset_Icc_self ht
      filter_upwards [hEq] with t ht_mem
      intro ht
      exact hnorm t (ht_mem ht)
    rw [hint, abs_of_nonneg]
    · have hcalc : ∫ t in (0)..x0, (x0 - t) = x0 ^ 2 / 2 := by
        have hintconst : IntervalIntegrable (fun _ : ℝ => x0) volume (0 : ℝ) x0 :=
          continuous_const.intervalIntegrable _ _
        have hintid : IntervalIntegrable (fun t : ℝ => t) volume (0 : ℝ) x0 :=
          continuous_id.intervalIntegrable _ _
        have := intervalIntegral.integral_sub hintconst hintid
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at this
        rw [this]
        have hid : ∫ t in (0 : ℝ)..x0, t = x0 ^ 2 / 2 := by
          have hd : ∀ t : ℝ, HasDerivAt (fun y : ℝ => y ^ 2 / 2) t t := by
            intro t
            have hpow := (hasDerivAt_pow 2 t).div_const 2
            simpa [pow_one] using hpow
          have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := x0)
            (fun t _ => hd t) (continuous_id.intervalIntegrable 0 x0)
          simpa [pow_two] using h
        rw [hid]; ring
      rw [hcalc]
    · exact intervalIntegral.integral_nonneg hx0 (fun t ht => by linarith [ht.2])
  by_cases hx : 0 ≤ x
  · exact hbound0 x hx
  · have hx' : 0 ≤ -x := by linarith
    have h := hbound0 (-x) hx'
    have h1 : star (Complex.exp (Complex.I * ((-x : ℝ) : ℂ))) =
        Complex.exp (Complex.I * (x : ℂ)) := by
      have he := Complex.exp_conj (x := Complex.I * ((-x : ℝ) : ℂ))
      have harg : starRingEnd ℂ (Complex.I * ((-x : ℝ) : ℂ)) = Complex.I * (x : ℂ) := by
        simp [Complex.star_def]
      rw [harg] at he
      exact he.symm
    have hconj : Complex.exp (Complex.I * (x : ℂ)) - 1 - Complex.I * (x : ℂ) =
        star (Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) - 1 - Complex.I * ((-x : ℝ) : ℂ)) := by
      have harg2 : star (Complex.I * ((-x : ℝ) : ℂ)) = Complex.I * (x : ℂ) := by
        simp
      rw [star_sub, star_sub, star_one, h1, harg2]
    rw [hconj, norm_star]
    simpa [neg_sq] using h


lemma cexp_I_cubic_diff_le (a b : ℝ) :
    ‖(Complex.exp (Complex.I * (a : ℂ)) - 1 - Complex.I * (a : ℂ) + (a : ℂ) ^ 2 / 2) -
      (Complex.exp (Complex.I * (b : ℂ)) - 1 - Complex.I * (b : ℂ) + (b : ℂ) ^ 2 / 2)‖
    ≤ |a - b| * (max |a| |b|) ^ 2 / 2 := by
  let F : ℝ → ℂ := fun x =>
    Complex.exp (Complex.I * (x : ℂ)) - 1 - Complex.I * (x : ℂ) + (x : ℂ) ^ 2 / 2
  have hFderiv : ∀ x : ℝ,
      HasDerivAt F (Complex.I * (Complex.exp (Complex.I * (x : ℂ)) - 1 - Complex.I * (x : ℂ))) x := by
    intro x
    have hlin : HasDerivAt (fun y : ℝ => (y : ℂ)) (1 : ℂ) x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    have hexp : HasDerivAt (fun y : ℝ => Complex.exp (Complex.I * (y : ℂ)))
        (Complex.I * Complex.exp (Complex.I * (x : ℂ))) x := by
      have h : HasDerivAt (fun y : ℝ => Complex.I * (y : ℂ)) Complex.I x := by
        simpa using hlin.const_mul Complex.I
      simpa [mul_comm] using h.cexp
    have hlinI : HasDerivAt (fun y : ℝ => Complex.I * (y : ℂ)) Complex.I x := by
      simpa using hlin.const_mul Complex.I
    have hsq : HasDerivAt (fun y : ℝ => (y : ℂ) ^ 2 / 2) (x : ℂ) x := by
      have hp : HasDerivAt (fun y : ℝ => (y : ℂ) ^ 2) (2 * (x : ℂ)) x := by
        have h := (hasDerivAt_pow 2 (x : ℂ)).comp x hlin
        simp only [Function.comp_def] at h ⊢
        convert h using 1
        norm_num
      have h2 := hp.div_const 2
      convert h2 using 1
      ring
    have hcomb := ((hexp.sub_const 1).sub hlinI).add hsq
    convert hcomb using 1
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (-(x : ℂ)) * hI
  have hM_nonneg : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _)
  have hdiff : ∀ x ∈ Set.Icc (min a b) (max a b), DifferentiableAt ℝ F x :=
    fun x _ => (hFderiv x).differentiableAt
  have hbound : ∀ x ∈ Set.Icc (min a b) (max a b),
      ‖deriv F x‖ ≤ (max |a| |b|) ^ 2 / 2 := by
    intro x hx
    rw [(hFderiv x).deriv]
    have hxabs : |x| ≤ max |a| |b| := by
      rw [abs_le]
      constructor
      · have h1 : min a b ≤ x := hx.1
        have h2 : -max |a| |b| ≤ min a b := by
          have hma : -max |a| |b| ≤ a := by
            have ha : -|a| ≤ a := neg_abs_le a
            have hm : |a| ≤ max |a| |b| := le_max_left _ _
            linarith
          have hmb : -max |a| |b| ≤ b := by
            have hb : -|b| ≤ b := neg_abs_le b
            have hm : |b| ≤ max |a| |b| := le_max_right _ _
            linarith
          exact le_min hma hmb
        linarith
      · have h1 : x ≤ max a b := hx.2
        have h2 : max a b ≤ max |a| |b| := max_le_max (le_abs_self a) (le_abs_self b)
        linarith
    have hq : ‖Complex.I * (Complex.exp (Complex.I * (x : ℂ)) - 1 - Complex.I * (x : ℂ))‖
        ≤ (max |a| |b|) ^ 2 / 2 := by
      rw [norm_mul, Complex.norm_I, one_mul]
      have := exp_I_quad_bound_le x
      have hsq : x ^ 2 ≤ (max |a| |b|) ^ 2 := by
        rw [← sq_abs x]
        exact pow_le_pow_left₀ (abs_nonneg _) hxabs 2
      linarith
    exact hq
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (s := Set.Icc (min a b) (max a b)) (f := F) hdiff hbound (convex_Icc _ _)
    (Set.left_mem_Icc.mpr (min_le_max)) (Set.right_mem_Icc.mpr (min_le_max))
  have hmvt' : ‖F (max a b) - F (min a b)‖ ≤
      (max |a| |b|) ^ 2 / 2 * |a - b| := by
    have hspan : |max a b - min a b| = |a - b| := by
      rcases le_total a b with h | h
      · rw [max_eq_right h, min_eq_left h]
        rw [abs_of_nonneg (by linarith : 0 ≤ b - a), abs_of_nonpos (by linarith : a - b ≤ 0)]
        ring
      · rw [max_eq_left h, min_eq_right h]
    simpa [Real.norm_eq_abs, hspan] using hmvt
  have hFnorm : ‖F a - F b‖ = ‖F (max a b) - F (min a b)‖ := by
    rcases le_total a b with h | h
    · rw [max_eq_right h, min_eq_left h, norm_sub_rev]
    · rw [max_eq_left h, min_eq_right h]
  rw [hFnorm]
  calc ‖F (max a b) - F (min a b)‖ ≤ (max |a| |b|) ^ 2 / 2 * |a - b| := hmvt'
    _ = |a - b| * (max |a| |b|) ^ 2 / 2 := by ring


lemma tail_majorant_integrable_and_le :
    IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / 2) * |Real.log u|)
        (Ioi (3 : ℝ)) ∧
      ∫ u : ℝ in Ioi (3 : ℝ), u ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / 2) * |Real.log u| ≤ 1 / 4 := by
  have hprim : ∀ u : ℝ, HasDerivAt (fun x : ℝ => -Real.exp (-x ^ 2 / 2))
      (u * Real.exp (-u ^ 2 / 2)) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-u) u := by
      have := (hasDerivAt_pow 2 u).neg.div_const 2
      exact this.congr_deriv (by ring)
    exact (h1.exp.neg).congr_deriv (by ring)
  have htend_top : Tendsto (fun x : ℝ => -Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ 2 / 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)
    have h2 : Tendsto (fun x : ℝ => Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).congr fun x => by
        dsimp [Function.comp]; ring_nf
    simpa using h2.neg
  have hcont3 : ContinuousWithinAt (fun x : ℝ => -Real.exp (-x ^ 2 / 2)) (Ici 3) 3 :=
    (Continuous.continuousAt (by fun_prop)).continuousWithinAt
  have h_u_int : IntegrableOn (fun u : ℝ => u * Real.exp (-u ^ 2 / 2)) (Ioi 3) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (Real.exp (-9 / 2)) 3
      (fun b => Continuous.integrableOn_Ioc (by fun_prop)) tendsto_id ?_
    filter_upwards [Ici_mem_atTop (3 : ℝ)] with b hb
    dsimp only [id]
    have heq : ∫ x in (3)..b, ‖x * Real.exp (-x ^ 2 / 2)‖ =
        ∫ x in (3)..b, x * Real.exp (-x ^ 2 / 2) := by
      rw [intervalIntegral.integral_of_le hb, intervalIntegral.integral_of_le hb]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      exact Real.norm_of_nonneg (mul_nonneg (by linarith [hx.1]) (Real.exp_nonneg _))
    rw [heq]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hprim x)
      (Continuous.intervalIntegrable (by fun_prop) 3 b)
    rw [hftc]
    have h3 : -(Real.exp (-(3 : ℝ) ^ 2 / 2)) = -Real.exp (-9 / 2) := by norm_num
    linarith [Real.exp_pos (-b ^ 2 / 2), h3]
  have h_u_val : ∫ u : ℝ in Ioi 3, u * Real.exp (-u ^ 2 / 2) = Real.exp (-9 / 2) := by
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont3 (fun u _ => hprim u) h_u_int htend_top
    norm_num at hftc ⊢
    linarith
  have hmajor_meas : AEStronglyMeasurable
      (fun u : ℝ => u ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / 2) * |Real.log u|)
      (volume.restrict (Ioi (3 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul (ContinuousOn.mul ?_ (Continuous.continuousOn (by fun_prop))) ?_
    · exact ContinuousOn.rpow_const continuousOn_id (fun u hu => Or.inl (by have : (3:ℝ) < u := hu; linarith))
    · refine ContinuousOn.abs (Real.continuousOn_log.mono ?_)
      intro u hu
      have h3 : (3:ℝ) < u := hu
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith
  have hpt : ∀ᵐ u ∂volume.restrict (Ioi (3 : ℝ)),
      ‖u ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / 2) * |Real.log u|‖ ≤ u * Real.exp (-u ^ 2 / 2) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with u hu
    have hu3 : (3 : ℝ) < u := hu
    have hu0 : 0 < u := by linarith
    have hnn : 0 ≤ u ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / 2) * |Real.log u| := by
      have : 0 ≤ u ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hu0.le _
      positivity
    rw [Real.norm_of_nonneg hnn]
    have hlog : |Real.log u| = Real.log u := abs_of_pos (Real.log_pos (by linarith))
    rw [hlog]
    have hlog_le : Real.log u ≤ u := by
      have h1 := Real.log_le_sub_one_of_pos hu0
      linarith
    have hrp : u ^ (-(1 / 2 : ℝ)) = (Real.sqrt u)⁻¹ := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hu0.le]
    have hfac : u ^ (-(1 / 2 : ℝ)) * Real.log u ≤ u := by
      rw [hrp]
      have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
      have hsq : Real.sqrt u ≤ u := by
        rw [Real.sqrt_le_iff]
        constructor <;> nlinarith
      have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt u := by
        nlinarith [Real.sq_sqrt hu0.le, Real.sqrt_nonneg u, hu3]
      have hmul : Real.log u ≤ u * Real.sqrt u := by
        have hu_le : u ≤ u * Real.sqrt u := by nlinarith
        linarith
      rw [inv_mul_eq_div, div_le_iff₀ hsu]
      linarith
    have hexpnn : 0 ≤ Real.exp (-u ^ 2 / 2) := Real.exp_nonneg _
    calc u ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / 2) * Real.log u
        = (u ^ (-(1 / 2 : ℝ)) * Real.log u) * Real.exp (-u ^ 2 / 2) := by ring
      _ ≤ u * Real.exp (-u ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hfac hexpnn
  have h_int : IntegrableOn
      (fun u : ℝ => u ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / 2) * |Real.log u|) (Ioi 3) :=
    h_u_int.mono' hmajor_meas hpt
  refine ⟨h_int, ?_⟩
  have hpt_le : ∀ᵐ u ∂volume.restrict (Ioi (3 : ℝ)),
      u ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / 2) * |Real.log u| ≤ u * Real.exp (-u ^ 2 / 2) := by
    filter_upwards [hpt, ae_restrict_mem measurableSet_Ioi] with u hu hmem
    have hu3 : (3:ℝ) < u := hmem
    have hu0 : 0 < u := by linarith
    have hnn : 0 ≤ u ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / 2) * |Real.log u| := by
      have : 0 ≤ u ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hu0.le _
      positivity
    rwa [Real.norm_of_nonneg hnn] at hu
  have hle : ∫ u : ℝ in Ioi (3 : ℝ), u ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / 2) * |Real.log u| ≤
      ∫ u : ℝ in Ioi (3 : ℝ), u * Real.exp (-u ^ 2 / 2) :=
    integral_mono_ae h_int h_u_int hpt_le
  rw [h_u_val] at hle
  have hexp_le : Real.exp (-9 / 2) ≤ (1 / 4 : ℝ) := by
    have h9 : (4 : ℝ) ≤ Real.exp (9 / 2) := by
      have := Real.add_one_le_exp (9 / 2 : ℝ)
      norm_num at this ⊢
      linarith
    have hrew : Real.exp (-9 / 2) = (Real.exp (9 / 2))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      ring
    rw [hrew]
    calc (Real.exp (9 / 2))⁻¹ ≤ (4 : ℝ)⁻¹ := by
          exact inv_anti₀ (by norm_num) h9
      _ = 1 / 4 := by norm_num
  linarith


lemma tail_diff_le (δ t1 t2 : ℝ) :
    ‖(∫ u : ℝ in Ioi (3 : ℝ),
        (u : ℂ) ^ (((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) - 1) *
          ((Real.exp (-u ^ 2 / 2) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((δ * u : ℝ) : ℂ)))) -
      (∫ u : ℝ in Ioi (3 : ℝ),
        (u : ℂ) ^ (((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I) - 1) *
          ((Real.exp (-u ^ 2 / 2) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((δ * u : ℝ) : ℂ))))‖ ≤
      (1 / 4) * |t1 - t2| := by
  let F : ℝ → ℝ → ℂ := fun t u =>
    (u : ℂ) ^ (((1 / 2 : ℂ) + (t : ℝ) * Complex.I) - 1) *
      ((Real.exp (-u ^ 2 / 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((δ * u : ℝ) : ℂ)))
  have h1 : IntegrableOn (F t1) (Ioi 3) := by
    simpa [F] using (tail3_int_and_bound δ t1).1
  have h2 : IntegrableOn (F t2) (Ioi 3) := by
    simpa [F] using (tail3_int_and_bound δ t2).1
  have hpt : ∀ᵐ u ∂volume.restrict (Ioi (3 : ℝ)),
      ‖F t1 u - F t2 u‖ ≤
        |t1 - t2| * (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / 2) * |Real.log u|) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with u hu
    have hu3 : (3 : ℝ) < u := hu
    have hu0 : 0 < u := by linarith
    have hne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
    let s1 : ℂ := (1 / 2 : ℂ) + (t1 : ℝ) * Complex.I
    let s2 : ℂ := (1 / 2 : ℂ) + (t2 : ℝ) * Complex.I
    let θ : ℝ := (t1 - t2) * Real.log u
    have hsplit : (u : ℂ) ^ (s1 - 1) =
        (u : ℂ) ^ (s2 - 1) * Complex.exp (Complex.I * (θ : ℂ)) := by
      have hsum : s1 - 1 = (s2 - 1) + ((((t1 - t2 : ℝ) : ℂ)) * Complex.I) := by
        dsimp [s1, s2]; push_cast; ring
      rw [hsum, Complex.cpow_add _ _ hne]
      congr 1
      rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log hu0.le]
      congr 1
      dsimp [θ]; push_cast; ring
    have hdiff_eq : F t1 u - F t2 u =
        ((u : ℂ) ^ (s2 - 1) * (Complex.exp (Complex.I * (θ : ℂ)) - 1)) *
          ((Real.exp (-u ^ 2 / 2) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((δ * u : ℝ) : ℂ))) := by
      dsimp [F]
      rw [← sub_mul]
      congr 2
      rw [hsplit]
      ring
    rw [hdiff_eq, norm_mul, norm_mul]
    have hcpow_norm : ‖(u : ℂ) ^ (s2 - 1)‖ = u ^ (-(1 / 2 : ℝ)) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0]
      have hre : (s2 - 1).re = -(1 / 2 : ℝ) := by dsimp [s2]; simp; ring
      rw [hre]
    have hexp_norm : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
      simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
    have hE_norm : ‖(Real.exp (-u ^ 2 / 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((δ * u : ℝ) : ℂ))‖ =
        Real.exp (-u ^ 2 / 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      have hce : ‖Complex.exp (2 * Real.pi * Complex.I * ((δ * u : ℝ) : ℂ))‖ = 1 := by
        have harg : 2 * Real.pi * Complex.I * ((δ * u : ℝ) : ℂ) =
            ((2 * Real.pi * (δ * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      rw [hce, mul_one]
    rw [hcpow_norm, hE_norm]
    have hθabs : |θ| = |t1 - t2| * |Real.log u| := by
      dsimp [θ]; rw [abs_mul]
    have hbound : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |t1 - t2| * |Real.log u| := by
      rw [← hθabs]; exact hexp_norm
    calc u ^ (-(1 / 2 : ℝ)) * ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ * Real.exp (-u ^ 2 / 2)
        ≤ u ^ (-(1 / 2 : ℝ)) * (|t1 - t2| * |Real.log u|) * Real.exp (-u ^ 2 / 2) := by
          gcongr
      _ = |t1 - t2| * (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / 2) * |Real.log u|) := by
          ring
  obtain ⟨hmaj_int, hmaj_le⟩ := tail_majorant_integrable_and_le
  have hdiff_int : IntegrableOn (fun u : ℝ => F t1 u - F t2 u) (Ioi 3) := h1.sub h2
  have hint_le : ‖∫ u : ℝ in Ioi (3 : ℝ), (F t1 u - F t2 u)‖ ≤
      ∫ u : ℝ in Ioi (3 : ℝ), ‖F t1 u - F t2 u‖ := norm_integral_le_integral_norm _
  have hmono : ∫ u : ℝ in Ioi (3 : ℝ), ‖F t1 u - F t2 u‖ ≤
      ∫ u : ℝ in Ioi (3 : ℝ),
        |t1 - t2| * (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / 2) * |Real.log u|) :=
    integral_mono_ae hdiff_int.norm (hmaj_int.const_mul _) hpt
  have hval : ∫ u : ℝ in Ioi (3 : ℝ),
      |t1 - t2| * (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / 2) * |Real.log u|) =
      |t1 - t2| * ∫ u : ℝ in Ioi (3 : ℝ),
        u ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / 2) * |Real.log u| :=
    integral_const_mul _ _
  have hsub := integral_sub h1 h2
  rw [← hsub]
  calc ‖∫ u : ℝ in Ioi (3 : ℝ), (F t1 u - F t2 u)‖
      ≤ ∫ u : ℝ in Ioi (3 : ℝ), ‖F t1 u - F t2 u‖ := hint_le
    _ ≤ ∫ u : ℝ in Ioi (3 : ℝ),
          |t1 - t2| * (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / 2) * |Real.log u|) := hmono
    _ = |t1 - t2| * ∫ u : ℝ in Ioi (3 : ℝ),
          u ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / 2) * |Real.log u| := hval
    _ ≤ |t1 - t2| * (1 / 4) := mul_le_mul_of_nonneg_left hmaj_le (abs_nonneg _)
    _ = (1 / 4) * |t1 - t2| := by ring


lemma mellinVal_eq_G3_add_tail (δ t : ℝ) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℝ) * Complex.I
    mellinVal δ s = (3 : ℂ) ^ s * G3 δ t +
      ∫ u : ℝ in Ioi (3 : ℝ),
        (u : ℂ) ^ (s - 1) * ((Real.exp (-u ^ 2 / 2) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((δ * u : ℝ) : ℂ))) := by
  intro s
  let f : ℝ → ℂ := fun u =>
    (u : ℂ) ^ (s - 1) * ((Real.exp (-u ^ 2 / 2) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((δ * u : ℝ) : ℂ)))
  obtain ⟨hf_int3, htail_le⟩ := tail3_int_and_bound δ t
  have hf_int03 : IntegrableOn f (Ioc (0 : ℝ) 3) := by
    have hgam_ioi : IntegrableOn (fun u : ℝ => Real.exp (1 / 2) * (Real.exp (-u) * u ^ (1 / 2 - 1 : ℝ))) (Ioi 0) :=
      (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (Real.exp (1 / 2))
    have hgam : IntegrableOn (fun u : ℝ => Real.exp (1 / 2) * (Real.exp (-u) * u ^ (1 / 2 - 1 : ℝ))) (Ioc (0 : ℝ) 3) :=
      hgam_ioi.mono_set Ioc_subset_Ioi_self
    have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioc (0 : ℝ) 3)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine ContinuousOn.mul (fun u hu => (continuousAt_ofReal_cpow_const _ _ (Or.inr hu.1.ne')).continuousWithinAt)
        (Continuous.continuousOn (by fun_prop))
    refine hgam.mono' hf_meas ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with u hu
    dsimp [f]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu.1, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hcexp : ‖Complex.exp (2 * Real.pi * Complex.I * ((δ * u : ℝ) : ℂ))‖ = 1 := by
      have : 2 * Real.pi * Complex.I * ((δ * u : ℝ) : ℂ) =
          ((2 * Real.pi * (δ * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hs1 : (s - 1).re = 1 / 2 - 1 := by simp [s]
    rw [hcexp, mul_one, hs1]
    have hexp_le : Real.exp (-u ^ 2 / 2) ≤ Real.exp (1 / 2) * Real.exp (-u) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : 0 ≤ (u - 1) ^ 2 := sq_nonneg (u - 1)
      linarith
    calc
      u ^ (1 / 2 - 1 : ℝ) * Real.exp (-u ^ 2 / 2)
        ≤ u ^ (1 / 2 - 1 : ℝ) * (Real.exp (1 / 2) * Real.exp (-u)) :=
          mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hu.1.le _)
      _ = Real.exp (1 / 2) * (Real.exp (-u) * u ^ (1 / 2 - 1 : ℝ)) := by ring
  have hmellin_eq : mellinVal δ s = (∫ u : ℝ in Ioc (0 : ℝ) 3, f u) + (∫ u : ℝ in Ioi (3 : ℝ), f u) := by
    dsimp [mellinVal]
    unfold mellin
    have h_f : (fun u : ℝ => (u : ℂ) ^ (s - 1) •
        ((Real.exp (-u ^ 2 / 2) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((δ * u : ℝ) : ℂ)))) = f := by
      ext u; simp [f, smul_eq_mul]
    change ∫ u : ℝ in Ioi (0 : ℝ), _ = _
    rw [h_f, ← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 3)]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hf_int03 hf_int3
  have h03_eq : (∫ u : ℝ in Ioc (0 : ℝ) 3, f u) = (3 : ℂ) ^ s * G3 δ t := by
    have hiv := intervalIntegral.integral_comp_mul_left (f := f) (c := (3 : ℝ)) (by norm_num : (3 : ℝ) ≠ 0) (a := 0) (b := 1)
    simp only [mul_zero, mul_one] at hiv
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3)]
    have h3_smul : ∫ u in (0)..3, f u = (3 : ℂ) * ∫ w in (0)..1, f (3 * w) := by
      have := congrArg ((3 : ℝ) • ·) hiv
      rw [smul_smul, mul_inv_cancel₀ (by norm_num : (3 : ℝ) ≠ 0), one_smul] at this
      rw [← this, Complex.real_smul, Complex.ofReal_ofNat]
    rw [h3_smul, intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
    dsimp [G3]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun w hw => ?_
    have hw0 : 0 < w := hw.1
    dsimp [f]
    have hcpow : ((3 * w : ℝ) : ℂ) ^ (s - 1) = (3 : ℂ) ^ (s - 1) * (w : ℂ) ^ (s - 1) := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by norm_num) hw0.le, Complex.ofReal_ofNat]
    have h3s : (3 : ℂ) * (3 : ℂ) ^ (s - 1) = (3 : ℂ) ^ s := by
      calc
        (3 : ℂ) * (3 : ℂ) ^ (s - 1) = (3 : ℂ) ^ (1 : ℂ) * (3 : ℂ) ^ (s - 1) := by rw [Complex.cpow_one]
        _ = (3 : ℂ) ^ s := by rw [← Complex.cpow_add _ _ (by norm_num)]; congr 1; ring
    have hexp : ((Real.exp (-(3 * w) ^ 2 / 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((δ * (3 * w) : ℝ) : ℂ))) =
        Complex.exp (-(9 / 2 : ℂ) * (w : ℂ) ^ 2 + 6 * Real.pi * Complex.I * (δ : ℂ) * (w : ℂ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hcpow, hexp]
    calc
      (3 : ℂ) * ((3 : ℂ) ^ (s - 1) * ↑w ^ (s - 1) *
          cexp (-(9 / 2) * ↑w ^ 2 + 6 * ↑Real.pi * Complex.I * ↑δ * ↑w))
        = ((3 : ℂ) * (3 : ℂ) ^ (s - 1)) *
            (↑w ^ (s - 1) * cexp (-(9 / 2) * ↑w ^ 2 + 6 * ↑Real.pi * Complex.I * ↑δ * ↑w)) := by ring
      _ = (3 : ℂ) ^ s *
            (↑w ^ (s - 1) * cexp (-(9 / 2) * ↑w ^ 2 + 6 * ↑Real.pi * Complex.I * ↑δ * ↑w)) := by rw [h3s]
  rw [hmellin_eq, h03_eq]


lemma phi_diff_bound (ht1 ht2 hδ w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1)
    (h1 : |ht1| ≤ 1 / 16) (h2 : |ht2| ≤ 1 / 16) :
    ‖( (Complex.exp (Complex.I * ((ht1 * Real.log w : ℝ) : ℂ)) - 1 -
          Complex.I * ((ht1 * Real.log w : ℝ) : ℂ) +
          ((ht1 * Real.log w : ℝ) : ℂ) ^ 2 / 2) +
        (Complex.exp (Complex.I * ((ht1 * Real.log w : ℝ) : ℂ)) - 1) *
          (Complex.exp (Complex.I * ((6 * Real.pi * hδ * w : ℝ) : ℂ)) - 1) +
        (Complex.exp (Complex.I * ((6 * Real.pi * hδ * w : ℝ) : ℂ)) - 1 -
          Complex.I * ((6 * Real.pi * hδ * w : ℝ) : ℂ))) -
      ( (Complex.exp (Complex.I * ((ht2 * Real.log w : ℝ) : ℂ)) - 1 -
          Complex.I * ((ht2 * Real.log w : ℝ) : ℂ) +
          ((ht2 * Real.log w : ℝ) : ℂ) ^ 2 / 2) +
        (Complex.exp (Complex.I * ((ht2 * Real.log w : ℝ) : ℂ)) - 1) *
          (Complex.exp (Complex.I * ((6 * Real.pi * hδ * w : ℝ) : ℂ)) - 1) +
        (Complex.exp (Complex.I * ((6 * Real.pi * hδ * w : ℝ) : ℂ)) - 1 -
          Complex.I * ((6 * Real.pi * hδ * w : ℝ) : ℂ)))‖
      ≤ |ht1 - ht2| * (|Real.log w| ^ 3 / 512 +
          |Real.log w| * |6 * Real.pi * hδ * w|) := by
  let L := Real.log w
  let A1 := ht1 * L
  let A2 := ht2 * L
  let B := 6 * Real.pi * hδ * w
  let F : ℝ → ℂ := fun A =>
    Complex.exp (Complex.I * (A : ℂ)) - 1 - Complex.I * (A : ℂ) + (A : ℂ) ^ 2 / 2
  let G : ℝ → ℂ := fun A => Complex.exp (Complex.I * (A : ℂ)) - 1
  let φ : ℝ → ℂ := fun A => F A + G A * (Complex.exp (Complex.I * (B : ℂ)) - 1) +
    (Complex.exp (Complex.I * (B : ℂ)) - 1 - Complex.I * (B : ℂ))
  have hφ : ( (Complex.exp (Complex.I * ((ht1 * Real.log w : ℝ) : ℂ)) - 1 -
          Complex.I * ((ht1 * Real.log w : ℝ) : ℂ) +
          ((ht1 * Real.log w : ℝ) : ℂ) ^ 2 / 2) +
        (Complex.exp (Complex.I * ((ht1 * Real.log w : ℝ) : ℂ)) - 1) *
          (Complex.exp (Complex.I * ((6 * Real.pi * hδ * w : ℝ) : ℂ)) - 1) +
        (Complex.exp (Complex.I * ((6 * Real.pi * hδ * w : ℝ) : ℂ)) - 1 -
          Complex.I * ((6 * Real.pi * hδ * w : ℝ) : ℂ))) -
      ( (Complex.exp (Complex.I * ((ht2 * Real.log w : ℝ) : ℂ)) - 1 -
          Complex.I * ((ht2 * Real.log w : ℝ) : ℂ) +
          ((ht2 * Real.log w : ℝ) : ℂ) ^ 2 / 2) +
        (Complex.exp (Complex.I * ((ht2 * Real.log w : ℝ) : ℂ)) - 1) *
          (Complex.exp (Complex.I * ((6 * Real.pi * hδ * w : ℝ) : ℂ)) - 1) +
        (Complex.exp (Complex.I * ((6 * Real.pi * hδ * w : ℝ) : ℂ)) - 1 -
          Complex.I * ((6 * Real.pi * hδ * w : ℝ) : ℂ))) = φ A1 - φ A2 := by
    simp only [φ, F, G, A1, A2, B, L]
  rw [hφ]
  have hFdiff : ‖F A1 - F A2‖ ≤ |ht1 - ht2| * |L| ^ 3 / 512 := by
    have hc := cexp_I_cubic_diff_le A1 A2
    have hmax : max |A1| |A2| ≤ |L| / 16 := by
      have ha1 : |A1| ≤ |L| / 16 := by
        dsimp [A1]
        rw [abs_mul]
        have := mul_le_mul_of_nonneg_right h1 (abs_nonneg L)
        linarith [show (1 / 16) * |L| = |L| / 16 by ring]
      have ha2 : |A2| ≤ |L| / 16 := by
        dsimp [A2]
        rw [abs_mul]
        have := mul_le_mul_of_nonneg_right h2 (abs_nonneg L)
        linarith [show (1 / 16) * |L| = |L| / 16 by ring]
      exact max_le ha1 ha2
    have hA_diff : |A1 - A2| = |ht1 - ht2| * |L| := by
      dsimp [A1, A2]; rw [← sub_mul, abs_mul]
    have hmax_nonneg : 0 ≤ max |A1| |A2| := le_trans (abs_nonneg A1) (le_max_left _ _)
    have hsq : (max |A1| |A2|) ^ 2 ≤ (|L| / 16) ^ 2 :=
      pow_le_pow_left₀ hmax_nonneg hmax 2
    calc ‖F A1 - F A2‖ ≤ |A1 - A2| * (max |A1| |A2|) ^ 2 / 2 := hc
      _ ≤ (|ht1 - ht2| * |L|) * (|L| / 16) ^ 2 / 2 := by
          rw [hA_diff]
          gcongr
      _ = |ht1 - ht2| * |L| ^ 3 / 512 := by ring
  have hGdiff : ‖(G A1 - G A2) * (Complex.exp (Complex.I * (B : ℂ)) - 1)‖ ≤
      |ht1 - ht2| * |L| * |B| := by
    rw [norm_mul]
    have hG : ‖G A1 - G A2‖ ≤ |A1 - A2| := by
      have hfac : G A1 - G A2 = Complex.exp (Complex.I * (A2 : ℂ)) *
          (Complex.exp (Complex.I * ((A1 - A2 : ℝ) : ℂ)) - 1) := by
        dsimp [G]
        have hsum : Complex.I * (A1 : ℂ) = Complex.I * (A2 : ℂ) +
            Complex.I * ((A1 - A2 : ℝ) : ℂ) := by push_cast; ring
        rw [hsum, Complex.exp_add]
        ring
      rw [hfac, norm_mul]
      have hunit : ‖Complex.exp (Complex.I * (A2 : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]
        simp
      rw [hunit, one_mul]
      have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := A1 - A2)
      simpa [Real.norm_eq_abs] using this
    have hB : ‖Complex.exp (Complex.I * (B : ℂ)) - 1‖ ≤ |B| := by
      have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := B)
      simpa [Real.norm_eq_abs] using this
    have hA_diff : |A1 - A2| = |ht1 - ht2| * |L| := by
      dsimp [A1, A2]; rw [← sub_mul, abs_mul]
    calc ‖G A1 - G A2‖ * ‖Complex.exp (Complex.I * (B : ℂ)) - 1‖
        ≤ |A1 - A2| * |B| := mul_le_mul hG hB (norm_nonneg _) (abs_nonneg _)
      _ = |ht1 - ht2| * |L| * |B| := by rw [hA_diff]
  have hphi_split : φ A1 - φ A2 = (F A1 - F A2) + (G A1 - G A2) * (Complex.exp (Complex.I * (B : ℂ)) - 1) := by
    dsimp [φ]; ring
  rw [hphi_split]
  calc ‖(F A1 - F A2) + (G A1 - G A2) * (Complex.exp (Complex.I * (B : ℂ)) - 1)‖
      ≤ ‖F A1 - F A2‖ + ‖(G A1 - G A2) * (Complex.exp (Complex.I * (B : ℂ)) - 1)‖ := norm_add_le _ _
    _ ≤ |ht1 - ht2| * |L| ^ 3 / 512 + |ht1 - ht2| * |L| * |B| := add_le_add hFdiff hGdiff
    _ = |ht1 - ht2| * (|L| ^ 3 / 512 + |L| * |B|) := by ring


lemma exp_neg_92_le_one_local (w : ℝ) : Real.exp (-(9 / 2) * w ^ 2) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  nlinarith [sq_nonneg w]

lemma gTrue_odePoly_diff {δ₀ : ℝ} (hδ₀ : |δ₀| ≤ 1) (w : ℝ) (hw : w ∈ Ioc (0 : ℝ) 1) :
    ‖Complex.exp (-(9 / 2 : ℂ) * (w : ℂ) ^ 2 + 6 * Real.pi * Complex.I * (δ₀ : ℂ) * (w : ℂ)) -
      odePoly (6 * pi0R * δ₀) 95 w‖ ≤ 121 / 10000000 := by
  obtain ⟨hpi_le_pi0, hpi_diff, hpi_lt_315, h6pi0_le19⟩ := pi_approx_pi0R
  let ω : ℝ := 6 * pi0R * δ₀
  have hω : |ω| ≤ 19 := by
    dsimp [ω]
    have h6_pos : (0 : ℝ) < 6 * pi0R := by unfold pi0R; norm_num
    rw [abs_mul, abs_of_pos h6_pos]
    have := mul_le_mul_of_nonneg_left hδ₀ h6_pos.le
    linarith
  let gTrue : ℝ → ℂ := fun w =>
    Complex.exp (-(9 / 2 : ℂ) * (w : ℂ) ^ 2 + 6 * Real.pi * Complex.I * (δ₀ : ℂ) * (w : ℂ))
  let g0 : ℝ → ℂ := fun w =>
    Complex.exp (-(9 / 2 : ℂ) * (w : ℂ) ^ 2 + Complex.I * (ω : ℂ) * (w : ℂ))
  let P : ℝ → ℂ := odePoly ω 95
  have h1 : ‖gTrue w - g0 w‖ ≤ 6 / 10 ^ 11 := by
    dsimp [gTrue, g0]
    have hfac : cexp (-(9 / 2) * ↑w ^ 2 + 6 * ↑Real.pi * Complex.I * ↑δ₀ * ↑w) -
        cexp (-(9 / 2) * ↑w ^ 2 + Complex.I * ↑ω * ↑w) =
        cexp (-(9 / 2) * ↑w ^ 2 + Complex.I * ↑ω * ↑w) *
          (cexp (Complex.I * ↑(6 * (Real.pi - pi0R) * δ₀ * w)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2; dsimp [ω]; push_cast; ring
    rw [hfac, norm_mul, Complex.norm_exp]
    have hre : (-(9 / 2 : ℂ) * (w : ℂ) ^ 2 + Complex.I * (ω : ℂ) * (w : ℂ)).re = -(9 / 2) * w ^ 2 := by
      simp [sq]
    rw [hre]
    have hexp1 : Real.exp (-(9 / 2) * w ^ 2) ≤ 1 := exp_neg_92_le_one_local w
    have hsub := norm_cexp_I_sub_T0 (6 * (Real.pi - pi0R) * δ₀ * w)
    have habs : |6 * (Real.pi - pi0R) * δ₀ * w| ≤ 6 / 10 ^ 11 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_pos hw.1]
      have hdw : |δ₀| * w ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hw.2 (abs_nonneg _)) (by linarith only [hδ₀])
      have hp_dw := mul_le_mul hpi_diff hdw (mul_nonneg (abs_nonneg _) hw.1.le) (by norm_num)
      linarith only [hp_dw]
    exact le_trans (mul_le_mul hexp1 (le_trans hsub habs) (norm_nonneg _) zero_le_one) (one_mul _).le
  have h2 := norm_g0_sub_odePoly_95_le hω hw.1.le hw.2
  calc
    ‖gTrue w - P w‖ ≤ ‖gTrue w - g0 w‖ + ‖g0 w - P w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 6 / 10 ^ 11 + 12 / 1000000 := add_le_add h1 h2
    _ ≤ 121 / 10000000 := by norm_num

lemma integral_ft_sub_polyJt_le {δ₀ : ℝ} (hδ₀ : |δ₀| ≤ 1) (t₀ : ℝ) :
    ‖(∫ w : ℝ in Ioc (0 : ℝ) 1,
        Complex.I * (Real.log w : ℂ) * (w : ℂ) ^ (((1 / 2 : ℂ) + (t₀ : ℝ) * Complex.I) - 1) *
          Complex.exp (-(9 / 2 : ℂ) * (w : ℂ) ^ 2 + 6 * Real.pi * Complex.I * (δ₀ : ℂ) * (w : ℂ))) -
      polyJt (6 * pi0R * δ₀) ((1 / 2 : ℂ) + (t₀ : ℝ) * Complex.I)‖ ≤ 1 / 20000 := by
  let ω : ℝ := 6 * pi0R * δ₀
  let s₀ : ℂ := (1 / 2 : ℂ) + (t₀ : ℝ) * Complex.I
  let gTrue : ℝ → ℂ := fun w =>
    Complex.exp (-(9 / 2 : ℂ) * (w : ℂ) ^ 2 + 6 * Real.pi * Complex.I * (δ₀ : ℂ) * (w : ℂ))
  obtain ⟨⟨hP0_int, hP0_val⟩, ⟨hPd_int, hPd_val⟩, ⟨hPt_int, hPt_val⟩, ⟨hPt2_int, hPt2_val⟩⟩ :=
    poly_integrals_eq_p1 ω t₀
  obtain ⟨⟨hr0_int, hr0_val⟩, ⟨hr1_int, hr1_val⟩, ⟨hr2_int, hr2_val⟩, ⟨hr3_int, hr3_val⟩⟩ :=
    real_integral_rpow_neg_log_pow_Ioc (by norm_num : (0 : ℝ) < 1 / 2)
  have hw_norm : ∀ w ∈ Ioc (0 : ℝ) 1, ‖(w : ℂ) ^ (s₀ - 1)‖ = w ^ (1 / 2 - 1 : ℝ) := by
    intro w hw
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hw.1]
    have : (s₀ - 1).re = 1 / 2 - 1 := by simp [s₀]
    rw [this]
  have hgTrue_norm : ∀ w : ℝ, ‖gTrue w‖ = Real.exp (-(9 / 2) * w ^ 2) := by
    intro w
    dsimp [gTrue]
    rw [Complex.norm_exp]
    have : (-(9 / 2 : ℂ) * (w : ℂ) ^ 2 + 6 * Real.pi * Complex.I * (δ₀ : ℂ) * (w : ℂ)).re =
        -(9 / 2) * w ^ 2 := by
      have h6 : (6 : ℂ) * ↑Real.pi * Complex.I * ↑δ₀ * ↑w = ↑(6 * Real.pi * δ₀ * w) * Complex.I := by
        push_cast; ring
      rw [h6]; simp [sq]
    rw [this]
  have hg_diff : ∀ w ∈ Ioc (0 : ℝ) 1, ‖gTrue w - odePoly ω 95 w‖ ≤ 121 / 10000000 := by
    intro w hw
    exact gTrue_odePoly_diff hδ₀ w hw
  have hc_wp : ContinuousOn (fun w : ℝ => (w : ℂ) ^ (s₀ - 1)) (Ioc (0 : ℝ) 1) :=
    fun w hw => (continuousAt_ofReal_cpow_const _ _ (Or.inr hw.1.ne')).continuousWithinAt
  have hc_log : ContinuousOn (fun w : ℝ => (Real.log w : ℂ)) (Ioc (0 : ℝ) 1) :=
    Complex.continuous_ofReal.continuousOn.comp (Real.continuousOn_log.mono fun w hw => hw.1.ne') (mapsTo_univ _ _)
  have hc_gT : ContinuousOn gTrue (Ioc (0 : ℝ) 1) := Continuous.continuousOn (by dsimp [gTrue]; fun_prop)
  have hi1 : IntegrableOn (fun w : ℝ => Complex.I * ↑(Real.log w) * ↑w ^ (s₀ - 1) * gTrue w) (Ioc (0 : ℝ) 1) := by
    refine hr1_int.mono'
      ((((continuousOn_const.mul hc_log).mul hc_wp).mul hc_gT).aestronglyMeasurable measurableSet_Ioc) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with w hw
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (Real.log_nonpos hw.1.le hw.2), hw_norm w hw, hgTrue_norm]
    have hexp1 : Real.exp (-(9 / 2) * w ^ 2) ≤ 1 := exp_neg_92_le_one_local w
    calc
      -Real.log w * w ^ (1 / 2 - 1 : ℝ) * Real.exp (-(9 / 2) * w ^ 2)
        ≤ -Real.log w * w ^ (1 / 2 - 1 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hexp1
            (mul_nonneg (neg_nonneg.mpr (Real.log_nonpos hw.1.le hw.2)) (Real.rpow_nonneg hw.1.le _))
      _ = w ^ (1 / 2 - 1 : ℝ) * -Real.log w := by ring
  have hsub_eq : (∫ w : ℝ in Ioc (0 : ℝ) 1,
        Complex.I * ↑(Real.log w) * ↑w ^ (s₀ - 1) * gTrue w) -
      (∫ w : ℝ in Ioc (0 : ℝ) 1,
        Complex.I * ↑(Real.log w) * ↑w ^ (s₀ - 1) * odePoly ω 95 w) =
      ∫ w : ℝ in Ioc (0 : ℝ) 1,
        (Complex.I * ↑(Real.log w) * ↑w ^ (s₀ - 1) * (gTrue w - odePoly ω 95 w)) := by
    rw [← integral_sub hi1 hPt_int]
    exact setIntegral_congr_fun measurableSet_Ioc fun w _ => by ring
  have hbound : ‖∫ w : ℝ in Ioc (0 : ℝ) 1,
        (Complex.I * ↑(Real.log w) * ↑w ^ (s₀ - 1) * (gTrue w - odePoly ω 95 w))‖ ≤ 1 / 20000 := by
    have hpt : ∀ᵐ w ∂volume.restrict (Ioc (0 : ℝ) 1),
        ‖Complex.I * (Real.log w : ℂ) * (w : ℂ) ^ (s₀ - 1) * (gTrue w - odePoly ω 95 w)‖ ≤
          (121 / 10000000) * (w ^ (1 / 2 - 1 : ℝ) * (-Real.log w)) := by
      rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with w hw
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (Real.log_nonpos hw.1.le hw.2), hw_norm w hw]
      have hmul := mul_le_mul_of_nonneg_left (hg_diff w hw)
        (mul_nonneg (neg_nonneg.mpr (Real.log_nonpos hw.1.le hw.2)) (Real.rpow_nonneg hw.1.le (1 / 2 - 1 : ℝ)))
      linarith only [hmul]
    calc
      ‖∫ w : ℝ in Ioc (0 : ℝ) 1,
          Complex.I * ↑(Real.log w) * ↑w ^ (s₀ - 1) * (gTrue w - odePoly ω 95 w)‖
        ≤ ∫ w : ℝ in Ioc (0 : ℝ) 1, (121 / 10000000 : ℝ) * (w ^ (1 / 2 - 1 : ℝ) * (-Real.log w)) :=
          le_trans (norm_integral_le_integral_norm _)
            (integral_mono_ae ((hi1.sub hPt_int).congr_fun (fun w _ => by
              change Complex.I * ↑(Real.log w) * ↑w ^ (s₀ - 1) * gTrue w -
                Complex.I * ↑(Real.log w) * ↑w ^ (s₀ - 1) * odePoly ω 95 w = _
              ring) measurableSet_Ioc).norm
              (hr1_int.const_mul _) hpt)
      _ = (121 / 10000000) * ∫ w : ℝ in Ioc (0 : ℝ) 1, w ^ (1 / 2 - 1 : ℝ) * (-Real.log w) := integral_const_mul _ _
      _ ≤ 1 / 20000 := by rw [hr1_val]; norm_num
  calc ‖(∫ w : ℝ in Ioc (0 : ℝ) 1,
        Complex.I * ↑(Real.log w) * ↑w ^ (s₀ - 1) * gTrue w) -
      polyJt (6 * pi0R * δ₀) ((1 / 2 : ℂ) + (t₀ : ℝ) * Complex.I)‖
      = ‖(∫ w : ℝ in Ioc (0 : ℝ) 1,
          Complex.I * ↑(Real.log w) * ↑w ^ (s₀ - 1) * gTrue w) -
        (∫ w : ℝ in Ioc (0 : ℝ) 1,
          Complex.I * ↑(Real.log w) * ↑w ^ (s₀ - 1) * odePoly ω 95 w)‖ := by
          dsimp [ω, s₀]; rw [hPt_val]
    _ ≤ 1 / 20000 := by rw [hsub_eq]; exact hbound


lemma integral_ft2_sub_polyJt2_le {δ₀ : ℝ} (hδ₀ : |δ₀| ≤ 1) (t₀ : ℝ) :
    ‖(∫ w : ℝ in Ioc (0 : ℝ) 1,
        -(1 / 2 : ℂ) * ((Real.log w : ℂ) * (Real.log w : ℂ)) *
          (w : ℂ) ^ (((1 / 2 : ℂ) + (t₀ : ℝ) * Complex.I) - 1) *
          Complex.exp (-(9 / 2 : ℂ) * (w : ℂ) ^ 2 + 6 * Real.pi * Complex.I * (δ₀ : ℂ) * (w : ℂ))) -
      polyJt2 (6 * pi0R * δ₀) ((1 / 2 : ℂ) + (t₀ : ℝ) * Complex.I)‖ ≤ 1 / 10000 := by
  let ω : ℝ := 6 * pi0R * δ₀
  let s₀ : ℂ := (1 / 2 : ℂ) + (t₀ : ℝ) * Complex.I
  let gTrue : ℝ → ℂ := fun w =>
    Complex.exp (-(9 / 2 : ℂ) * (w : ℂ) ^ 2 + 6 * Real.pi * Complex.I * (δ₀ : ℂ) * (w : ℂ))
  obtain ⟨⟨hP0_int, hP0_val⟩, ⟨hPd_int, hPd_val⟩, ⟨hPt_int, hPt_val⟩, ⟨hPt2_int, hPt2_val⟩⟩ :=
    poly_integrals_eq_p1 ω t₀
  obtain ⟨⟨hr0_int, hr0_val⟩, ⟨hr1_int, hr1_val⟩, ⟨hr2_int, hr2_val⟩, ⟨hr3_int, hr3_val⟩⟩ :=
    real_integral_rpow_neg_log_pow_Ioc (by norm_num : (0 : ℝ) < 1 / 2)
  have hw_norm : ∀ w ∈ Ioc (0 : ℝ) 1, ‖(w : ℂ) ^ (s₀ - 1)‖ = w ^ (1 / 2 - 1 : ℝ) := by
    intro w hw
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hw.1]
    have : (s₀ - 1).re = 1 / 2 - 1 := by simp [s₀]
    rw [this]
  have hgTrue_norm : ∀ w : ℝ, ‖gTrue w‖ = Real.exp (-(9 / 2) * w ^ 2) := by
    intro w
    dsimp [gTrue]
    rw [Complex.norm_exp]
    have : (-(9 / 2 : ℂ) * (w : ℂ) ^ 2 + 6 * Real.pi * Complex.I * (δ₀ : ℂ) * (w : ℂ)).re =
        -(9 / 2) * w ^ 2 := by
      have h6 : (6 : ℂ) * ↑Real.pi * Complex.I * ↑δ₀ * ↑w = ↑(6 * Real.pi * δ₀ * w) * Complex.I := by
        push_cast; ring
      rw [h6]; simp [sq]
    rw [this]
  have hg_diff : ∀ w ∈ Ioc (0 : ℝ) 1, ‖gTrue w - odePoly ω 95 w‖ ≤ 121 / 10000000 := by
    intro w hw
    exact gTrue_odePoly_diff hδ₀ w hw
  have hc_wp : ContinuousOn (fun w : ℝ => (w : ℂ) ^ (s₀ - 1)) (Ioc (0 : ℝ) 1) :=
    fun w hw => (continuousAt_ofReal_cpow_const _ _ (Or.inr hw.1.ne')).continuousWithinAt
  have hc_log : ContinuousOn (fun w : ℝ => (Real.log w : ℂ)) (Ioc (0 : ℝ) 1) :=
    Complex.continuous_ofReal.continuousOn.comp (Real.continuousOn_log.mono fun w hw => hw.1.ne') (mapsTo_univ _ _)
  have hc_gT : ContinuousOn gTrue (Ioc (0 : ℝ) 1) := Continuous.continuousOn (by dsimp [gTrue]; fun_prop)
  have hi2 : IntegrableOn (fun w : ℝ =>
      -(1 / 2 : ℂ) * ((Real.log w : ℂ) * (Real.log w : ℂ)) * (w : ℂ) ^ (s₀ - 1) * gTrue w) (Ioc (0 : ℝ) 1) := by
    refine (hr2_int.const_mul (1 / 2)).mono'
      ((((continuousOn_const.mul (hc_log.mul hc_log)).mul hc_wp).mul hc_gT).aestronglyMeasurable measurableSet_Ioc) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with w hw
    rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, hw_norm w hw, hgTrue_norm]
    have hexp1 : Real.exp (-(9 / 2) * w ^ 2) ≤ 1 := exp_neg_92_le_one_local w
    have hll : |Real.log w| * |Real.log w| = (Real.log w) ^ 2 := by
      rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]; ring
    rw [hll]
    calc
      1 / 2 * (Real.log w) ^ 2 * w ^ (1 / 2 - 1 : ℝ) * Real.exp (-(9 / 2) * w ^ 2)
        ≤ 1 / 2 * (Real.log w) ^ 2 * w ^ (1 / 2 - 1 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hexp1
            (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Real.rpow_nonneg hw.1.le _))
      _ = 1 / 2 * (w ^ (1 / 2 - 1 : ℝ) * (Real.log w) ^ 2) := by ring
  have hsub_eq : (∫ w : ℝ in Ioc (0 : ℝ) 1,
        -(1 / 2 : ℂ) * (↑(Real.log w) * ↑(Real.log w)) * ↑w ^ (s₀ - 1) * gTrue w) -
      (∫ w : ℝ in Ioc (0 : ℝ) 1,
        -(1 / 2 : ℂ) * (↑(Real.log w) * ↑(Real.log w)) * ↑w ^ (s₀ - 1) * odePoly ω 95 w) =
      ∫ w : ℝ in Ioc (0 : ℝ) 1,
        (-(1 / 2 : ℂ) * (↑(Real.log w) * ↑(Real.log w)) * ↑w ^ (s₀ - 1) *
          (gTrue w - odePoly ω 95 w)) := by
    rw [← integral_sub hi2 hPt2_int]
    exact setIntegral_congr_fun measurableSet_Ioc fun w _ => by
      change -(1 / 2 : ℂ) * (↑(Real.log w) * ↑(Real.log w)) * ↑w ^ (s₀ - 1) * gTrue w -
        -(1 / 2 : ℂ) * (↑(Real.log w) * ↑(Real.log w)) * ↑w ^ (s₀ - 1) * odePoly ω 95 w = _
      ring
  have hbound : ‖∫ w : ℝ in Ioc (0 : ℝ) 1,
        (-(1 / 2 : ℂ) * (↑(Real.log w) * ↑(Real.log w)) * ↑w ^ (s₀ - 1) *
          (gTrue w - odePoly ω 95 w))‖ ≤ 1 / 10000 := by
    have hpt : ∀ᵐ w ∂volume.restrict (Ioc (0 : ℝ) 1),
        ‖-(1 / 2 : ℂ) * ((Real.log w : ℂ) * (Real.log w : ℂ)) * (w : ℂ) ^ (s₀ - 1) *
            (gTrue w - odePoly ω 95 w)‖ ≤
          ((1 / 2) * (121 / 10000000)) * (w ^ (1 / 2 - 1 : ℝ) * (Real.log w) ^ 2) := by
      rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with w hw
      rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, hw_norm w hw]
      have hll : |Real.log w| * |Real.log w| = (Real.log w) ^ 2 := by
        rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]; ring
      rw [hll]
      have hmul := mul_le_mul_of_nonneg_left (hg_diff w hw)
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg (Real.log w)))
          (Real.rpow_nonneg hw.1.le (1 / 2 - 1 : ℝ)))
      linarith only [hmul]
    calc
      ‖∫ w : ℝ in Ioc (0 : ℝ) 1,
          (-(1 / 2 : ℂ) * (↑(Real.log w) * ↑(Real.log w)) * ↑w ^ (s₀ - 1) *
            (gTrue w - odePoly ω 95 w))‖
        ≤ ∫ w : ℝ in Ioc (0 : ℝ) 1,
            ((1 / 2) * (121 / 10000000) : ℝ) * (w ^ (1 / 2 - 1 : ℝ) * (Real.log w) ^ 2) :=
          le_trans (norm_integral_le_integral_norm _)
            (integral_mono_ae ((hi2.sub hPt2_int).congr_fun (fun w _ => by
              change -(1 / 2 : ℂ) * (↑(Real.log w) * ↑(Real.log w)) * ↑w ^ (s₀ - 1) * gTrue w -
                -(1 / 2 : ℂ) * (↑(Real.log w) * ↑(Real.log w)) * ↑w ^ (s₀ - 1) * odePoly ω 95 w = _
              ring) measurableSet_Ioc).norm
              (hr2_int.const_mul _) hpt)
      _ = ((1 / 2) * (121 / 10000000)) * ∫ w : ℝ in Ioc (0 : ℝ) 1, w ^ (1 / 2 - 1 : ℝ) * (Real.log w) ^ 2 :=
            integral_const_mul _ _
      _ ≤ 1 / 10000 := by rw [hr2_val]; norm_num
  calc ‖(∫ w : ℝ in Ioc (0 : ℝ) 1,
        -(1 / 2 : ℂ) * (↑(Real.log w) * ↑(Real.log w)) * ↑w ^ (s₀ - 1) * gTrue w) -
      polyJt2 (6 * pi0R * δ₀) ((1 / 2 : ℂ) + (t₀ : ℝ) * Complex.I)‖
      = ‖(∫ w : ℝ in Ioc (0 : ℝ) 1,
          -(1 / 2 : ℂ) * (↑(Real.log w) * ↑(Real.log w)) * ↑w ^ (s₀ - 1) * gTrue w) -
        (∫ w : ℝ in Ioc (0 : ℝ) 1,
          -(1 / 2 : ℂ) * (↑(Real.log w) * ↑(Real.log w)) * ↑w ^ (s₀ - 1) * odePoly ω 95 w)‖ := by
          dsimp [ω, s₀]; rw [hPt2_val]
    _ ≤ 1 / 10000 := by rw [hsub_eq]; exact hbound


lemma G3_diff_le {δ₀ : ℝ} (hδ₀ : |δ₀| ≤ 1) (hδ t₀ ht1 ht2 : ℝ)
    (h1 : |ht1| ≤ 1 / 16) (h2 : |ht2| ≤ 1 / 16) :
    ‖G3 (δ₀ + hδ) (t₀ + ht1) - G3 (δ₀ + hδ) (t₀ + ht2)‖ ≤
      |ht1 - ht2| * (
        (‖polyJt (6 * pi0R * δ₀) ((1 / 2 : ℂ) + (t₀ : ℝ) * Complex.I)‖ + 1 / 20000) +
        (1 / 8) * (‖polyJt2 (6 * pi0R * δ₀) ((1 / 2 : ℂ) + (t₀ : ℝ) * Complex.I)‖ + 1 / 10000) +
        3 / 16 + 9 * |hδ|) := by
  let ω : ℝ := 6 * pi0R * δ₀
  let s₀ : ℂ := (1 / 2 : ℂ) + (t₀ : ℝ) * Complex.I
  let gTrue : ℝ → ℂ := fun w =>
    Complex.exp (-(9 / 2 : ℂ) * (w : ℂ) ^ 2 + 6 * Real.pi * Complex.I * (δ₀ : ℂ) * (w : ℂ))
  let base : ℝ → ℂ := fun w => (w : ℂ) ^ (s₀ - 1) * gTrue w
  let Ft : ℝ → ℂ := fun w =>
    Complex.I * (Real.log w : ℂ) * (w : ℂ) ^ (s₀ - 1) * gTrue w
  let Ft2 : ℝ → ℂ := fun w =>
    -(1 / 2 : ℂ) * ((Real.log w : ℂ) * (Real.log w : ℂ)) * (w : ℂ) ^ (s₀ - 1) * gTrue w
  let fd : ℝ → ℂ := fun w => (hδ : ℂ) * (6 * Real.pi * Complex.I * ((w : ℂ) ^ s₀ * gTrue w))
  let fFull : ℝ → ℝ → ℂ := fun ht w =>
    (w : ℂ) ^ (((1 / 2 : ℂ) + ((t₀ + ht : ℝ) : ℂ) * Complex.I) - 1) *
      Complex.exp (-(9 / 2 : ℂ) * (w : ℂ) ^ 2 + 6 * Real.pi * Complex.I * ((δ₀ + hδ : ℝ) : ℂ) * (w : ℂ))
  let φ : ℝ → ℝ → ℂ := fun ht w =>
    let A := ht * Real.log w
    let B := 6 * Real.pi * hδ * w
    (Complex.exp (Complex.I * (A : ℂ)) - 1 - Complex.I * (A : ℂ) + (A : ℂ) ^ 2 / 2) +
      (Complex.exp (Complex.I * (A : ℂ)) - 1) * (Complex.exp (Complex.I * (B : ℂ)) - 1) +
      (Complex.exp (Complex.I * (B : ℂ)) - 1 - Complex.I * (B : ℂ))
  obtain ⟨⟨hr0_int, hr0_val⟩, ⟨hr1_int, hr1_val⟩, ⟨hr2_int, hr2_val⟩, ⟨hr3_int, hr3_val⟩⟩ :=
    real_integral_rpow_neg_log_pow_Ioc (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨⟨hr32_0_int, hr32_0_val⟩, ⟨hr32_1_int, hr32_1_val⟩, _, _⟩ :=
    real_integral_rpow_neg_log_pow_Ioc (by norm_num : (0 : ℝ) < 3 / 2)
  obtain ⟨hpi_le_pi0, hpi_diff, hpi_lt_315, h6pi0_le19⟩ := pi_approx_pi0R
  have hw_norm : ∀ w ∈ Ioc (0 : ℝ) 1, ‖(w : ℂ) ^ (s₀ - 1)‖ = w ^ (1 / 2 - 1 : ℝ) := by
    intro w hw
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hw.1]
    have : (s₀ - 1).re = 1 / 2 - 1 := by simp [s₀]
    rw [this]
  have hgTrue_norm : ∀ w : ℝ, ‖gTrue w‖ = Real.exp (-(9 / 2) * w ^ 2) := by
    intro w
    dsimp [gTrue]
    rw [Complex.norm_exp]
    have : (-(9 / 2 : ℂ) * (w : ℂ) ^ 2 + 6 * Real.pi * Complex.I * (δ₀ : ℂ) * (w : ℂ)).re =
        -(9 / 2) * w ^ 2 := by
      have h6 : (6 : ℂ) * ↑Real.pi * Complex.I * ↑δ₀ * ↑w = ↑(6 * Real.pi * δ₀ * w) * Complex.I := by
        push_cast; ring
      rw [h6]; simp [sq]
    rw [this]
  have hc_wp : ContinuousOn (fun w : ℝ => (w : ℂ) ^ (s₀ - 1)) (Ioc (0 : ℝ) 1) :=
    fun w hw => (continuousAt_ofReal_cpow_const _ _ (Or.inr hw.1.ne')).continuousWithinAt
  have hc_log : ContinuousOn (fun w : ℝ => (Real.log w : ℂ)) (Ioc (0 : ℝ) 1) :=
    Complex.continuous_ofReal.continuousOn.comp (Real.continuousOn_log.mono fun w hw => hw.1.ne') (mapsTo_univ _ _)
  have hc_gT : ContinuousOn gTrue (Ioc (0 : ℝ) 1) := Continuous.continuousOn (by dsimp [gTrue]; fun_prop)
  have hbase_int : IntegrableOn base (Ioc (0 : ℝ) 1) := by
    refine hr0_int.mono' ((hc_wp.mul hc_gT).aestronglyMeasurable measurableSet_Ioc) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with w hw
    dsimp [base]; rw [norm_mul, hw_norm w hw, hgTrue_norm]
    exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg w]))
      (Real.rpow_nonneg hw.1.le _)) (mul_one _).le
  have hFt_int : IntegrableOn Ft (Ioc (0 : ℝ) 1) := by
    refine hr1_int.mono'
      ((((continuousOn_const.mul hc_log).mul hc_wp).mul hc_gT).aestronglyMeasurable measurableSet_Ioc) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with w hw
    dsimp [Ft]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (Real.log_nonpos hw.1.le hw.2), hw_norm w hw, hgTrue_norm]
    have hexp1 : Real.exp (-(9 / 2) * w ^ 2) ≤ 1 := exp_neg_92_le_one_local w
    calc
      -Real.log w * w ^ (1 / 2 - 1 : ℝ) * Real.exp (-(9 / 2) * w ^ 2)
        ≤ -Real.log w * w ^ (1 / 2 - 1 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hexp1
            (mul_nonneg (neg_nonneg.mpr (Real.log_nonpos hw.1.le hw.2)) (Real.rpow_nonneg hw.1.le _))
      _ = w ^ (1 / 2 - 1 : ℝ) * -Real.log w := by ring
  have hFt2_int : IntegrableOn Ft2 (Ioc (0 : ℝ) 1) := by
    refine (hr2_int.const_mul (1 / 2)).mono'
      ((((continuousOn_const.mul (hc_log.mul hc_log)).mul hc_wp).mul hc_gT).aestronglyMeasurable measurableSet_Ioc) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with w hw
    dsimp [Ft2]
    rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, hw_norm w hw, hgTrue_norm]
    have hexp1 : Real.exp (-(9 / 2) * w ^ 2) ≤ 1 := exp_neg_92_le_one_local w
    have hll : |Real.log w| * |Real.log w| = (Real.log w) ^ 2 := by
      rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]; ring
    rw [hll]
    calc
      1 / 2 * (Real.log w) ^ 2 * w ^ (1 / 2 - 1 : ℝ) * Real.exp (-(9 / 2) * w ^ 2)
        ≤ 1 / 2 * (Real.log w) ^ 2 * w ^ (1 / 2 - 1 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hexp1
            (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Real.rpow_nonneg hw.1.le _))
      _ = 1 / 2 * (w ^ (1 / 2 - 1 : ℝ) * (Real.log w) ^ 2) := by ring
  have hws0_gT_int : IntegrableOn (fun w : ℝ => (w : ℂ) ^ s₀ * gTrue w) (Ioc (0 : ℝ) 1) := by
    have hc_ws0 : ContinuousOn (fun w : ℝ => (w : ℂ) ^ s₀) (Ioc (0 : ℝ) 1) :=
      fun w hw => (continuousAt_ofReal_cpow_const _ _ (Or.inr hw.1.ne')).continuousWithinAt
    refine hr32_0_int.mono' ((hc_ws0.mul hc_gT).aestronglyMeasurable measurableSet_Ioc) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with w hw
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hw.1, hgTrue_norm]
    have : s₀.re = 3 / 2 - 1 := by simp [s₀]; norm_num
    rw [this]
    exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg w]))
      (Real.rpow_nonneg hw.1.le _)) (mul_one _).le
  have hfd_int : IntegrableOn fd (Ioc (0 : ℝ) 1) :=
    (hws0_gT_int.const_mul (6 * Real.pi * Complex.I)).const_mul (hδ : ℂ)
  have hfull_int : ∀ ht : ℝ, IntegrableOn (fFull ht) (Ioc (0 : ℝ) 1) := by
    intro ht
    refine hr0_int.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine ContinuousOn.mul (fun w hw => (continuousAt_ofReal_cpow_const _ _ (Or.inr hw.1.ne')).continuousWithinAt)
        (Continuous.continuousOn (by fun_prop))
    · rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with w hw
      dsimp [fFull]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hw.1, Complex.norm_exp]
      have hre1 : (((1 / 2 : ℂ) + ((t₀ + ht : ℝ) : ℂ) * Complex.I) - 1).re = 1 / 2 - 1 := by simp
      have hre2 : (-(9 / 2 : ℂ) * (w : ℂ) ^ 2 + 6 * (Real.pi : ℂ) * Complex.I *
            ((δ₀ + hδ : ℝ) : ℂ) * (w : ℂ)).re = -(9 / 2) * w ^ 2 := by
        have h6 : (6 : ℂ) * (Real.pi : ℂ) * Complex.I * ((δ₀ + hδ : ℝ) : ℂ) * (w : ℂ) =
            ((6 * Real.pi * (δ₀ + hδ) * w : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [h6]; simp [sq]
      rw [hre1, hre2]
      exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg w]))
        (Real.rpow_nonneg hw.1.le _)) (mul_one _).le
  have hfull_eq : ∀ ht : ℝ, ∀ w ∈ Ioc (0 : ℝ) 1,
      fFull ht w = base w + (ht : ℂ) * Ft w + ((ht ^ 2 : ℝ) : ℂ) * Ft2 w + fd w +
        base w * φ ht w := by
    intro ht w hw
    have hw0 : 0 < w := hw.1
    have hw_ne : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw0.ne'
    let A : ℝ := ht * Real.log w
    let B : ℝ := 6 * Real.pi * hδ * w
    have hw_split : (w : ℂ) ^ (((1 / 2 : ℂ) + ((t₀ + ht : ℝ) : ℂ) * Complex.I) - 1) =
        (w : ℂ) ^ (s₀ - 1) * Complex.exp (Complex.I * (A : ℂ)) := by
      have hexp_ht : Complex.exp (Complex.I * (A : ℂ)) = (w : ℂ) ^ ((ht : ℂ) * Complex.I) := by
        dsimp [A]
        rw [Complex.cpow_def_of_ne_zero hw_ne, ← Complex.ofReal_log hw0.le]
        congr 1; push_cast; ring
      rw [hexp_ht, ← Complex.cpow_add _ _ hw_ne]
      congr 1; dsimp [s₀]; push_cast; ring
    have hg_split : Complex.exp (-(9 / 2 : ℂ) * (w : ℂ) ^ 2 + 6 * Real.pi * Complex.I *
          ((δ₀ + hδ : ℝ) : ℂ) * (w : ℂ)) = gTrue w * Complex.exp (Complex.I * (B : ℂ)) := by
      dsimp [gTrue, B]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hws0_split : (w : ℂ) ^ s₀ = (w : ℂ) ^ (s₀ - 1) * (w : ℂ) := by
      conv_lhs => rw [show s₀ = (s₀ - 1) + 1 by ring, Complex.cpow_add _ _ hw_ne, Complex.cpow_one]
    dsimp only [fFull, base, Ft, Ft2, fd, φ]
    rw [hw_split, hg_split, hws0_split]
    dsimp only [A, B]
    push_cast
    ring
  have hG3_decomp : ∀ ht : ℝ, G3 (δ₀ + hδ) (t₀ + ht) =
      (∫ w : ℝ in Ioc (0 : ℝ) 1, base w) + (ht : ℂ) * (∫ w : ℝ in Ioc (0 : ℝ) 1, Ft w) +
        ((ht ^ 2 : ℝ) : ℂ) * (∫ w : ℝ in Ioc (0 : ℝ) 1, Ft2 w) +
        (∫ w : ℝ in Ioc (0 : ℝ) 1, fd w) + (∫ w : ℝ in Ioc (0 : ℝ) 1, base w * φ ht w) := by
    intro ht
    have hφint : IntegrableOn (fun w => base w * φ ht w) (Ioc (0 : ℝ) 1) := by
      have hlin : IntegrableOn (fun w => base w + (ht : ℂ) * Ft w + ((ht ^ 2 : ℝ) : ℂ) * Ft2 w + fd w)
          (Ioc (0 : ℝ) 1) :=
        (((hbase_int.add (hFt_int.const_mul _)).add (hFt2_int.const_mul _)).add hfd_int)
      have hsub := (hfull_int ht).sub hlin
      refine hsub.congr_fun ?_ measurableSet_Ioc
      intro w hw
      change fFull ht w - (base w + (ht : ℂ) * Ft w + ((ht ^ 2 : ℝ) : ℂ) * Ft2 w + fd w) =
        base w * φ ht w
      rw [hfull_eq ht w hw]
      ring
    have hcongr : ∫ w : ℝ in Ioc (0 : ℝ) 1, fFull ht w =
        ∫ w : ℝ in Ioc (0 : ℝ) 1, (base w + (ht : ℂ) * Ft w + ((ht ^ 2 : ℝ) : ℂ) * Ft2 w + fd w +
          base w * φ ht w) :=
      setIntegral_congr_fun measurableSet_Ioc (fun w hw => hfull_eq ht w hw)
    have h1 : IntegrableOn (fun w => base w + (ht : ℂ) * Ft w) (Ioc (0 : ℝ) 1) :=
      hbase_int.add (hFt_int.const_mul _)
    have h2 : IntegrableOn (fun w => base w + (ht : ℂ) * Ft w + ((ht ^ 2 : ℝ) : ℂ) * Ft2 w)
        (Ioc (0 : ℝ) 1) := h1.add (hFt2_int.const_mul _)
    have h3 : IntegrableOn (fun w => base w + (ht : ℂ) * Ft w + ((ht ^ 2 : ℝ) : ℂ) * Ft2 w + fd w)
        (Ioc (0 : ℝ) 1) := h2.add hfd_int
    change ∫ w : ℝ in Ioc (0 : ℝ) 1, fFull ht w = _
    rw [hcongr]
    rw [integral_add h3 hφint, integral_add h2 hfd_int, integral_add h1 (hFt2_int.const_mul _),
      integral_add hbase_int (hFt_int.const_mul _), integral_const_mul, integral_const_mul]
  -- bound the three parts
  have hFt_bd : ‖∫ w : ℝ in Ioc (0 : ℝ) 1, Ft w‖ ≤
      ‖polyJt ω s₀‖ + 1 / 20000 := by
    have := integral_ft_sub_polyJt_le hδ₀ t₀
    have h := norm_sub_norm_le (∫ w : ℝ in Ioc (0 : ℝ) 1, Ft w) (polyJt ω s₀)
    -- h : ‖∫Ft‖ - ‖polyJt‖ ≤ ‖∫Ft - polyJt‖
    dsimp [Ft, ω, s₀] at h ⊢
    linarith [this, h]
  have hFt2_bd : ‖∫ w : ℝ in Ioc (0 : ℝ) 1, Ft2 w‖ ≤
      ‖polyJt2 ω s₀‖ + 1 / 10000 := by
    have := integral_ft2_sub_polyJt2_le hδ₀ t₀
    have h := norm_sub_norm_le (∫ w : ℝ in Ioc (0 : ℝ) 1, Ft2 w) (polyJt2 ω s₀)
    dsimp [Ft2, ω, s₀] at h ⊢
    linarith [this, h]
  have hφ_bd : ‖∫ w : ℝ in Ioc (0 : ℝ) 1, base w * (φ ht1 w - φ ht2 w)‖ ≤
      |ht1 - ht2| * (3 / 16 + 9 * |hδ|) := by
    let maj : ℝ → ℝ := fun w =>
      |ht1 - ht2| * ((1 / 512 : ℝ) * (w ^ (1 / 2 - 1 : ℝ) * (-Real.log w) ^ 3) +
        6 * Real.pi * |hδ| * (w ^ (3 / 2 - 1 : ℝ) * (-Real.log w)))
    have hbase_norm : ∀ w ∈ Ioc (0 : ℝ) 1, ‖base w‖ =
        w ^ (1 / 2 - 1 : ℝ) * Real.exp (-(9 / 2) * w ^ 2) := by
      intro w hw
      dsimp [base]
      rw [norm_mul, hw_norm w hw, hgTrue_norm]
    have hpt : ∀ᵐ w ∂volume.restrict (Ioc (0 : ℝ) 1),
        ‖base w * (φ ht1 w - φ ht2 w)‖ ≤ maj w := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with w hw
      have hw0 : 0 < w := hw.1
      have hw1 : w ≤ 1 := hw.2
      have hphi := phi_diff_bound ht1 ht2 hδ w hw0 hw1 h1 h2
      have hφeq : ( (Complex.exp (Complex.I * ((ht1 * Real.log w : ℝ) : ℂ)) - 1 -
            Complex.I * ((ht1 * Real.log w : ℝ) : ℂ) +
            ((ht1 * Real.log w : ℝ) : ℂ) ^ 2 / 2) +
          (Complex.exp (Complex.I * ((ht1 * Real.log w : ℝ) : ℂ)) - 1) *
            (Complex.exp (Complex.I * ((6 * Real.pi * hδ * w : ℝ) : ℂ)) - 1) +
          (Complex.exp (Complex.I * ((6 * Real.pi * hδ * w : ℝ) : ℂ)) - 1 -
            Complex.I * ((6 * Real.pi * hδ * w : ℝ) : ℂ))) -
        ( (Complex.exp (Complex.I * ((ht2 * Real.log w : ℝ) : ℂ)) - 1 -
            Complex.I * ((ht2 * Real.log w : ℝ) : ℂ) +
            ((ht2 * Real.log w : ℝ) : ℂ) ^ 2 / 2) +
          (Complex.exp (Complex.I * ((ht2 * Real.log w : ℝ) : ℂ)) - 1) *
            (Complex.exp (Complex.I * ((6 * Real.pi * hδ * w : ℝ) : ℂ)) - 1) +
          (Complex.exp (Complex.I * ((6 * Real.pi * hδ * w : ℝ) : ℂ)) - 1 -
            Complex.I * ((6 * Real.pi * hδ * w : ℝ) : ℂ))) = φ ht1 w - φ ht2 w := by
        dsimp [φ]
      rw [norm_mul, hbase_norm w hw, hφeq]
      have hLnonpos : Real.log w ≤ 0 := Real.log_nonpos hw0.le hw1
      have hLnn : 0 ≤ -Real.log w := by linarith
      have hLabs : |Real.log w| = -Real.log w := abs_of_nonpos hLnonpos
      have hL3 : |Real.log w| ^ 3 = (-Real.log w) ^ 3 := by rw [hLabs]
      have hBabs : |6 * Real.pi * hδ * w| = 6 * Real.pi * |hδ| * w := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
          abs_of_pos Real.pi_pos, abs_of_pos hw0]
      have hphi' := hphi
      rw [hL3, hLabs, hBabs] at hphi'
      have hexp_le : Real.exp (-(9 / 2) * w ^ 2) ≤ 1 := exp_neg_92_le_one_local w
      have hbrnn : 0 ≤ |ht1 - ht2| * ((-Real.log w) ^ 3 / 512 +
          (-Real.log w) * (6 * Real.pi * |hδ| * w)) := by positivity
      calc (w ^ (1 / 2 - 1 : ℝ) * Real.exp (-(9 / 2) * w ^ 2)) * ‖φ ht1 w - φ ht2 w‖
          ≤ (w ^ (1 / 2 - 1 : ℝ) * Real.exp (-(9 / 2) * w ^ 2)) *
              (|ht1 - ht2| * ((-Real.log w) ^ 3 / 512 +
                (-Real.log w) * (6 * Real.pi * |hδ| * w))) := by
              exact mul_le_mul_of_nonneg_left hphi' (by positivity)
        _ ≤ (w ^ (1 / 2 - 1 : ℝ) * 1) *
              (|ht1 - ht2| * ((-Real.log w) ^ 3 / 512 +
                (-Real.log w) * (6 * Real.pi * |hδ| * w))) := by
              gcongr
        _ = maj w := by
              dsimp [maj]
              have hpow : w ^ (1 / 2 - 1 : ℝ) * w = w ^ (3 / 2 - 1 : ℝ) := by
                calc w ^ (1 / 2 - 1 : ℝ) * w = w ^ (1 / 2 - 1 : ℝ) * w ^ (1 : ℝ) := by rw [Real.rpow_one]
                  _ = w ^ ((1 / 2 - 1) + 1 : ℝ) := by rw [← Real.rpow_add hw0]
                  _ = w ^ (3 / 2 - 1 : ℝ) := by congr 1; ring
              rw [← hpow]
              ring
    have hlin12 : IntegrableOn (fun w : ℝ => (ht1 - ht2 : ℂ) * Ft w +
        ((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ) * Ft2 w) (Ioc (0 : ℝ) 1) :=
      (hFt_int.const_mul (ht1 - ht2 : ℂ)).add (hFt2_int.const_mul ((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ))
    have hcomb := ((hfull_int ht1).sub (hfull_int ht2)).sub hlin12
    have hφint : IntegrableOn (fun w : ℝ => base w * (φ ht1 w - φ ht2 w)) (Ioc (0 : ℝ) 1) := by
      refine hcomb.congr_fun ?_ measurableSet_Ioc
      intro w hw
      have hh1 := hfull_eq ht1 w hw
      have hh2 := hfull_eq ht2 w hw
      change (fFull ht1 w - fFull ht2 w) - ((ht1 - ht2 : ℂ) * Ft w +
        ((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ) * Ft2 w) = base w * (φ ht1 w - φ ht2 w)
      rw [hh1, hh2]
      push_cast
      ring
    have hmaj_eq : maj = fun w : ℝ => |ht1 - ht2| *
        ((1 / 512 : ℝ) * (w ^ (1 / 2 - 1 : ℝ) * (-Real.log w) ^ 3) +
          6 * Real.pi * |hδ| * (w ^ (3 / 2 - 1 : ℝ) * (-Real.log w))) := by
      funext w; dsimp [maj]
    have hmaj_int : IntegrableOn maj (Ioc (0 : ℝ) 1) := by
      have h1int : IntegrableOn (fun w : ℝ => (1 / 512 : ℝ) *
          (w ^ (1 / 2 - 1 : ℝ) * (-Real.log w) ^ 3)) (Ioc (0 : ℝ) 1) :=
        hr3_int.const_mul _
      have h2int : IntegrableOn (fun w : ℝ => (6 * Real.pi * |hδ|) *
          (w ^ (3 / 2 - 1 : ℝ) * (-Real.log w))) (Ioc (0 : ℝ) 1) :=
        hr32_1_int.const_mul _
      have hsum : IntegrableOn (fun w : ℝ =>
          (1 / 512 : ℝ) * (w ^ (1 / 2 - 1 : ℝ) * (-Real.log w) ^ 3) +
            6 * Real.pi * |hδ| * (w ^ (3 / 2 - 1 : ℝ) * (-Real.log w))) (Ioc (0 : ℝ) 1) :=
        h1int.add h2int
      have hsm : IntegrableOn (fun w : ℝ => |ht1 - ht2| *
          ((1 / 512 : ℝ) * (w ^ (1 / 2 - 1 : ℝ) * (-Real.log w) ^ 3) +
            6 * Real.pi * |hδ| * (w ^ (3 / 2 - 1 : ℝ) * (-Real.log w)))) (Ioc (0 : ℝ) 1) :=
        hsum.const_mul |ht1 - ht2|
      rw [hmaj_eq]
      exact hsm
    have hmaj_val : ∫ w : ℝ in Ioc (0 : ℝ) 1, maj w =
        |ht1 - ht2| * ((1 / 512 : ℝ) * 96 + 6 * Real.pi * |hδ| * (4 / 9)) := by
      have h1int : IntegrableOn (fun w : ℝ => (1 / 512 : ℝ) *
          (w ^ (1 / 2 - 1 : ℝ) * (-Real.log w) ^ 3)) (Ioc (0 : ℝ) 1) :=
        hr3_int.const_mul _
      have h2int : IntegrableOn (fun w : ℝ => (6 * Real.pi * |hδ|) *
          (w ^ (3 / 2 - 1 : ℝ) * (-Real.log w))) (Ioc (0 : ℝ) 1) :=
        hr32_1_int.const_mul _
      have hsum_int : ∫ w : ℝ in Ioc (0 : ℝ) 1,
          ((1 / 512 : ℝ) * (w ^ (1 / 2 - 1 : ℝ) * (-Real.log w) ^ 3) +
            6 * Real.pi * |hδ| * (w ^ (3 / 2 - 1 : ℝ) * (-Real.log w))) =
          (1 / 512 : ℝ) * 96 + 6 * Real.pi * |hδ| * (4 / 9) := by
        rw [integral_add h1int h2int, integral_const_mul, integral_const_mul, hr3_val, hr32_1_val]
        ring
      rw [hmaj_eq, integral_const_mul, hsum_int]
    calc ‖∫ w : ℝ in Ioc (0 : ℝ) 1, base w * (φ ht1 w - φ ht2 w)‖
        ≤ ∫ w : ℝ in Ioc (0 : ℝ) 1, ‖base w * (φ ht1 w - φ ht2 w)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ w : ℝ in Ioc (0 : ℝ) 1, maj w := integral_mono_ae hφint.norm hmaj_int hpt
      _ = |ht1 - ht2| * ((1 / 512 : ℝ) * 96 + 6 * Real.pi * |hδ| * (4 / 9)) := hmaj_val
      _ ≤ |ht1 - ht2| * (3 / 16 + 9 * |hδ|) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hpi : Real.pi ≤ 315 / 100 := le_of_lt hpi_lt_315
          have hpi_pos : 0 ≤ Real.pi := Real.pi_pos.le
          nlinarith [abs_nonneg hδ]
  -- assemble difference
  have hpoint : ∀ w ∈ Ioc (0 : ℝ) 1, fFull ht1 w - fFull ht2 w =
      (ht1 - ht2 : ℂ) * Ft w + ((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ) * Ft2 w +
        base w * (φ ht1 w - φ ht2 w) := by
    intro w hw
    have h1e := hfull_eq ht1 w hw
    have h2e := hfull_eq ht2 w hw
    rw [h1e, h2e]
    push_cast
    ring
  have hG3_diff_eq : G3 (δ₀ + hδ) (t₀ + ht1) - G3 (δ₀ + hδ) (t₀ + ht2) =
      (ht1 - ht2 : ℂ) * (∫ w : ℝ in Ioc (0 : ℝ) 1, Ft w) +
        ((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ) * (∫ w : ℝ in Ioc (0 : ℝ) 1, Ft2 w) +
        (∫ w : ℝ in Ioc (0 : ℝ) 1, base w * (φ ht1 w - φ ht2 w)) := by
    have hlin1 : IntegrableOn (fun w : ℝ => (ht1 - ht2 : ℂ) * Ft w) (Ioc (0 : ℝ) 1) :=
      hFt_int.const_mul (ht1 - ht2 : ℂ)
    have hlin2 : IntegrableOn (fun w : ℝ => ((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ) * Ft2 w)
        (Ioc (0 : ℝ) 1) :=
      hFt2_int.const_mul ((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ)
    have hlin12 : IntegrableOn (fun w : ℝ => (ht1 - ht2 : ℂ) * Ft w +
        ((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ) * Ft2 w) (Ioc (0 : ℝ) 1) :=
      hlin1.add hlin2
    have hφint : IntegrableOn (fun w : ℝ => base w * (φ ht1 w - φ ht2 w)) (Ioc (0 : ℝ) 1) := by
      have hcomb := ((hfull_int ht1).sub (hfull_int ht2)).sub hlin12
      refine hcomb.congr_fun ?_ measurableSet_Ioc
      intro w hw
      have hh := hpoint w hw
      change (fFull ht1 w - fFull ht2 w) - ((ht1 - ht2 : ℂ) * Ft w +
        ((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ) * Ft2 w) = base w * (φ ht1 w - φ ht2 w)
      rw [hh]; ring
    have hG3_eq (ht : ℝ) : G3 (δ₀ + hδ) (t₀ + ht) =
        ∫ w : ℝ in Ioc (0 : ℝ) 1, fFull ht w := by
      simp only [G3, fFull]
    rw [hG3_eq ht1, hG3_eq ht2, ← integral_sub (hfull_int ht1) (hfull_int ht2)]
    have hcongr : ∫ w : ℝ in Ioc (0 : ℝ) 1, (fFull ht1 w - fFull ht2 w) =
        ∫ w : ℝ in Ioc (0 : ℝ) 1, ((ht1 - ht2 : ℂ) * Ft w +
          ((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ) * Ft2 w + base w * (φ ht1 w - φ ht2 w)) :=
      setIntegral_congr_fun measurableSet_Ioc hpoint
    have hsum12 : (fun w : ℝ => (ht1 - ht2 : ℂ) * Ft w +
          ((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ) * Ft2 w + base w * (φ ht1 w - φ ht2 w)) =
        ((fun w : ℝ => (ht1 - ht2 : ℂ) * Ft w + ((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ) * Ft2 w) +
          fun w : ℝ => base w * (φ ht1 w - φ ht2 w)) := by
      funext w; simp
    rw [hcongr, hsum12]
    change (∫ w : ℝ in Ioc (0 : ℝ) 1, ((ht1 - ht2 : ℂ) * Ft w +
        ((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ) * Ft2 w) + base w * (φ ht1 w - φ ht2 w)) =
      (((ht1 - ht2 : ℂ) * ∫ w : ℝ in Ioc (0 : ℝ) 1, Ft w) +
        ((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ) * ∫ w : ℝ in Ioc (0 : ℝ) 1, Ft2 w) +
        ∫ w : ℝ in Ioc (0 : ℝ) 1, base w * (φ ht1 w - φ ht2 w)
    rw [integral_add hlin12 hφint, integral_add hlin1 hlin2, integral_const_mul, integral_const_mul]
  have hsq_diff : |ht1 ^ 2 - ht2 ^ 2| ≤ |ht1 - ht2| / 8 := by
    rw [show ht1 ^ 2 - ht2 ^ 2 = (ht1 - ht2) * (ht1 + ht2) by ring, abs_mul]
    have hsum : |ht1 + ht2| ≤ 1 / 8 := by
      calc |ht1 + ht2| ≤ |ht1| + |ht2| := abs_add_le _ _
        _ ≤ 1 / 16 + 1 / 16 := add_le_add h1 h2
        _ = 1 / 8 := by norm_num
    have := mul_le_mul_of_nonneg_left hsum (abs_nonneg (ht1 - ht2))
    linarith
  have hA_bd : ‖(ht1 - ht2 : ℂ) * (∫ w : ℝ in Ioc (0 : ℝ) 1, Ft w)‖ ≤
      |ht1 - ht2| * (‖polyJt ω s₀‖ + 1 / 20000) := by
    have hcast : ((ht1 - ht2 : ℝ) : ℂ) = (ht1 : ℂ) - (ht2 : ℂ) := by push_cast; ring
    have hnorm : ‖((ht1 - ht2 : ℝ) : ℂ)‖ = |ht1 - ht2| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [norm_mul, ← hcast, hnorm]
    exact mul_le_mul_of_nonneg_left hFt_bd (abs_nonneg _)
  have hB_bd : ‖((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ) * (∫ w : ℝ in Ioc (0 : ℝ) 1, Ft2 w)‖ ≤
      |ht1 - ht2| * ((1 / 8) * (‖polyJt2 ω s₀‖ + 1 / 10000)) := by
    have hnorm : ‖(((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ))‖ = |ht1 ^ 2 - ht2 ^ 2| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [norm_mul, hnorm]
    have := mul_le_mul hsq_diff hFt2_bd (norm_nonneg _) (div_nonneg (abs_nonneg _) (by norm_num))
    calc |ht1 ^ 2 - ht2 ^ 2| * ‖∫ w : ℝ in Ioc (0 : ℝ) 1, Ft2 w‖
        ≤ (|ht1 - ht2| / 8) * (‖polyJt2 ω s₀‖ + 1 / 10000) := this
      _ = |ht1 - ht2| * ((1 / 8) * (‖polyJt2 ω s₀‖ + 1 / 10000)) := by ring
  have hC_bd := hφ_bd
  rw [hG3_diff_eq]
  have htri : ‖(ht1 - ht2 : ℂ) * (∫ w : ℝ in Ioc (0 : ℝ) 1, Ft w) +
        ((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ) * (∫ w : ℝ in Ioc (0 : ℝ) 1, Ft2 w) +
        (∫ w : ℝ in Ioc (0 : ℝ) 1, base w * (φ ht1 w - φ ht2 w))‖
      ≤ ‖(ht1 - ht2 : ℂ) * (∫ w : ℝ in Ioc (0 : ℝ) 1, Ft w)‖ +
        ‖((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ) * (∫ w : ℝ in Ioc (0 : ℝ) 1, Ft2 w)‖ +
        ‖∫ w : ℝ in Ioc (0 : ℝ) 1, base w * (φ ht1 w - φ ht2 w)‖ := by
    have h1 := norm_add_le
      ((ht1 - ht2 : ℂ) * (∫ w : ℝ in Ioc (0 : ℝ) 1, Ft w) +
        ((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ) * (∫ w : ℝ in Ioc (0 : ℝ) 1, Ft2 w))
      (∫ w : ℝ in Ioc (0 : ℝ) 1, base w * (φ ht1 w - φ ht2 w))
    have h2 := norm_add_le
      ((ht1 - ht2 : ℂ) * (∫ w : ℝ in Ioc (0 : ℝ) 1, Ft w))
      (((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ) * (∫ w : ℝ in Ioc (0 : ℝ) 1, Ft2 w))
    linarith
  calc ‖(ht1 - ht2 : ℂ) * (∫ w : ℝ in Ioc (0 : ℝ) 1, Ft w) +
        ((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ) * (∫ w : ℝ in Ioc (0 : ℝ) 1, Ft2 w) +
        (∫ w : ℝ in Ioc (0 : ℝ) 1, base w * (φ ht1 w - φ ht2 w))‖
      ≤ |ht1 - ht2| * (‖polyJt ω s₀‖ + 1 / 20000) +
        |ht1 - ht2| * ((1 / 8) * (‖polyJt2 ω s₀‖ + 1 / 10000)) +
        |ht1 - ht2| * (3 / 16 + 9 * |hδ|) := by linarith [hA_bd, hB_bd, hC_bd]
    _ = |ht1 - ht2| * (
        (‖polyJt ω s₀‖ + 1 / 20000) +
        (1 / 8) * (‖polyJt2 ω s₀‖ + 1 / 10000) +
        3 / 16 + 9 * |hδ|) := by ring
    _ = |ht1 - ht2| * (
        (‖polyJt (6 * pi0R * δ₀) ((1 / 2 : ℂ) + (t₀ : ℝ) * Complex.I)‖ + 1 / 20000) +
        (1 / 8) * (‖polyJt2 (6 * pi0R * δ₀) ((1 / 2 : ℂ) + (t₀ : ℝ) * Complex.I)‖ + 1 / 10000) +
        3 / 16 + 9 * |hδ|) := by rfl


lemma nat_div_add_one_ge_local (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((a / b + 1 : ℕ) : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hbR]
  have hlt : a < (a / b + 1) * b := by
    have h1 := Nat.div_add_mod a b
    have h2 := Nat.mod_lt a hb
    calc
      a = b * (a / b) + a % b := h1.symm
      _ < b * (a / b) + b := Nat.add_lt_add_left h2 _
      _ = (a / b + 1) * b := by ring
  exact_mod_cast hlt.le

lemma den_flow_lower {δ₀ hδ : ℝ} (hδ₀ : |δ₀| ≤ 1)
    (shD : ℕ) (hshD : 0 < shD) (hhδ : |hδ| ≤ 1 / (shD : ℝ))
    (lDen udDenSum denLo : ℕ)
    (hdenLo : denLo + (((W6_HI_nat * udDenSum / S_nat + 1 + ERRD_nat) / shD + 1) +
      (ERR0_nat + (40 * S_nat / (shD * shD) + 1))) = lDen)
    (hlDen : (lDen : ℝ) ≤ (S_nat : ℝ) *
      ‖polyJ0 (6 * pi0R * δ₀) ((1 / 2 : ℂ) - Complex.I)‖)
    (hudDen : (S_nat : ℝ) *
      ‖polyJdRaw (6 * pi0R * δ₀) ((1 / 2 : ℂ) - Complex.I)‖ ≤ (udDenSum : ℝ)) :
    Real.sqrt 3 * ((denLo : ℝ) / (S_nat : ℝ)) ≤
      ‖mellinVal (δ₀ + hδ) ((1 / 2 : ℂ) - Complex.I)‖ := by
  let ω : ℝ := 6 * pi0R * δ₀
  let sm1 : ℂ := (1 / 2 : ℂ) - Complex.I
  let udDen : ℕ := W6_HI_nat * udDenSum / S_nat + 1
  let subDen : ℕ := ((udDen + ERRD_nat) / shD + 1) + (ERR0_nat + (40 * S_nat / (shD * shD) + 1))
  have hsub_eq : subDen = (((W6_HI_nat * udDenSum / S_nat + 1 + ERRD_nat) / shD + 1) +
      (ERR0_nat + (40 * S_nat / (shD * shD) + 1))) := rfl
  have hdenLo' : denLo + subDen = lDen := by rw [hsub_eq]; exact hdenLo
  have hsub_le_l : subDen ≤ lDen := by omega
  have h6pi0_pos : (0 : ℝ) < 6 * pi0R := by unfold pi0R; norm_num
  obtain ⟨hpi_le_pi0, hpi_diff, hpi_lt_315, h6pi0_le19⟩ := pi_approx_pi0R
  have hsub_le : (S_nat : ℝ) * ((1 / 780 : ℝ) +
      |hδ| * ((6 * pi0R) * ‖polyJdRaw ω sm1‖ + (1 / 6000 : ℝ)) + 40 * hδ ^ 2) ≤ (subDen : ℝ) := by
    have hudDen_le : (S_nat : ℝ) * ((6 * pi0R) * ‖polyJdRaw ω sm1‖) ≤ (udDen : ℝ) := by
      dsimp only [udDen]
      calc
        (S_nat : ℝ) * ((6 * pi0R) * ‖polyJdRaw ω sm1‖)
          = (6 * pi0R) * ((S_nat : ℝ) * ‖polyJdRaw ω sm1‖) := by ring
        _ ≤ ((W6_HI_nat : ℝ) / (S_nat : ℝ)) * (udDenSum : ℝ) :=
            mul_le_mul w6_pi0_le (by simpa [ω, sm1] using hudDen)
              (mul_nonneg S_nat_pos.le (norm_nonneg _))
              (div_nonneg (Nat.cast_nonneg _) S_nat_pos.le)
        _ = ((W6_HI_nat * udDenSum : ℕ) : ℝ) / (S_nat : ℝ) := by push_cast; ring
        _ ≤ ((W6_HI_nat * udDenSum / S_nat + 1 : ℕ) : ℝ) :=
            nat_div_add_one_ge_local _ _ S_nat_pos_nat
    have hterm_d : (S_nat : ℝ) * (|hδ| * ((6 * pi0R) * ‖polyJdRaw ω sm1‖ + 1 / 6000)) ≤
        (((udDen + ERRD_nat) / shD + 1 : ℕ) : ℝ) := by
      have hnn_inner : 0 ≤ (S_nat : ℝ) * ((6 * pi0R) * ‖polyJdRaw ω sm1‖) + (S_nat : ℝ) * (1 / 6000) :=
        add_nonneg (mul_nonneg S_nat_pos.le (mul_nonneg h6pi0_pos.le (norm_nonneg _)))
          (mul_nonneg S_nat_pos.le (by norm_num))
      calc
        (S_nat : ℝ) * (|hδ| * ((6 * pi0R) * ‖polyJdRaw ω sm1‖ + 1 / 6000))
          = |hδ| * ((S_nat : ℝ) * ((6 * pi0R) * ‖polyJdRaw ω sm1‖) + (S_nat : ℝ) * (1 / 6000)) := by ring
        _ ≤ (1 / (shD : ℝ)) * ((udDen : ℝ) + (ERRD_nat : ℝ)) :=
            mul_le_mul hhδ (add_le_add hudDen_le S_errD_le) hnn_inner (by positivity)
        _ = ((udDen + ERRD_nat : ℕ) : ℝ) / (shD : ℝ) := by push_cast; ring
        _ ≤ (((udDen + ERRD_nat) / shD + 1 : ℕ) : ℝ) := nat_div_add_one_ge_local _ _ hshD
    have hhδ2 : hδ ^ 2 ≤ 1 / ((shD * shD : ℕ) : ℝ) := by
      have h1 : |hδ| ^ 2 ≤ (1 / (shD : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hhδ 2
      rw [sq_abs, div_pow] at h1; simpa [sq] using h1
    have hterm_40 : (S_nat : ℝ) * (40 * hδ ^ 2) ≤ ((40 * S_nat / (shD * shD) + 1 : ℕ) : ℝ) := by
      calc
        (S_nat : ℝ) * (40 * hδ ^ 2) = (40 * (S_nat : ℝ)) * hδ ^ 2 := by ring
        _ ≤ (40 * (S_nat : ℝ)) * (1 / ((shD * shD : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hhδ2 (mul_nonneg (by norm_num) S_nat_pos.le)
        _ = ((40 * S_nat : ℕ) : ℝ) / ((shD * shD : ℕ) : ℝ) := by push_cast; ring
        _ ≤ ((40 * S_nat / (shD * shD) + 1 : ℕ) : ℝ) :=
            nat_div_add_one_ge_local _ _ (Nat.mul_pos hshD hshD)
    have hsub_cast : (subDen : ℝ) =
        (((udDen + ERRD_nat) / shD + 1 : ℕ) : ℝ) + ((ERR0_nat : ℝ) + ((40 * S_nat / (shD * shD) + 1 : ℕ) : ℝ)) := by
      dsimp only [subDen]; push_cast; ring
    rw [hsub_cast]
    linarith only [S_err0_le, hterm_d, hterm_40]
  let baseReal : ℝ := (1 / 780 : ℝ) + |hδ| * ((6 * pi0R) * ‖polyJdRaw ω sm1‖ + (1 / 6000 : ℝ)) +
    40 * hδ ^ 2
  have hden_le : (denLo : ℝ) / (S_nat : ℝ) ≤ ‖polyJ0 ω sm1‖ - baseReal := by
    rw [div_le_iff₀ S_nat_pos]
    have hcast : (lDen : ℝ) = (denLo : ℝ) + (subDen : ℝ) := by
      rw [← hdenLo']; push_cast; ring
    have h1 : (denLo : ℝ) ≤ (lDen : ℝ) := by
      have : (subDen : ℝ) ≥ 0 := Nat.cast_nonneg _
      linarith
    have h2 : (lDen : ℝ) ≤ (S_nat : ℝ) * ‖polyJ0 ω sm1‖ := by simpa [ω, sm1] using hlDen
    rw [show (‖polyJ0 ω sm1‖ - baseReal) * (S_nat : ℝ) =
      (S_nat : ℝ) * ‖polyJ0 ω sm1‖ - (S_nat : ℝ) * baseReal by ring]
    have hsub_le' : (S_nat : ℝ) * baseReal ≤ (subDen : ℝ) := by
      simpa [baseReal] using hsub_le
    have h3 : (denLo : ℝ) + (S_nat : ℝ) * baseReal ≤ (S_nat : ℝ) * ‖polyJ0 ω sm1‖ := by
      linarith only [h2, hcast, hsub_le']
    linarith only [h3]
  have hden_val := mellin_den_jet_ge hδ₀ hδ
  have hden_val' : Real.sqrt 3 * (‖polyJ0 ω sm1‖ - baseReal) ≤
      ‖mellinVal (δ₀ + hδ) sm1‖ := by
    simpa [ω, sm1, baseReal] using hden_val
  have hsqrt3_nonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  calc Real.sqrt 3 * ((denLo : ℝ) / (S_nat : ℝ))
      ≤ Real.sqrt 3 * (‖polyJ0 ω sm1‖ - baseReal) :=
        mul_le_mul_of_nonneg_left hden_le hsqrt3_nonneg
    _ ≤ ‖mellinVal (δ₀ + hδ) sm1‖ := hden_val'


theorem leaf_core_p1
    (δ₀ hδ : ℝ) (hδ₀ : |δ₀| ≤ 1) (shD : ℕ) (hshD : 0 < shD)
    (hhδ : |hδ| ≤ 1 / (shD : ℝ))
    (up udp uvt2 udMSum lDen udDenSum denLo : ℕ)
    (hup : ‖polyJ0 (6 * pi0R * δ₀) ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ ≤
      (up : ℝ) / (S_nat : ℝ))
    (hudp : ‖polyJt (6 * pi0R * δ₀) ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ ≤
      (udp : ℝ) / (S_nat : ℝ))
    (huvt2 : ‖polyJt2 (6 * pi0R * δ₀) ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ ≤
      (uvt2 : ℝ) / (S_nat : ℝ))
    (hudM : ‖polyJdRaw (6 * pi0R * δ₀) ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ ≤
      (udMSum : ℝ) / (S_nat : ℝ))
    (hlDen : (lDen : ℝ) ≤ (S_nat : ℝ) *
      ‖polyJ0 (6 * pi0R * δ₀) ((1 / 2 : ℂ) - Complex.I)‖)
    (hudDen : (S_nat : ℝ) *
      ‖polyJdRaw (6 * pi0R * δ₀) ((1 / 2 : ℂ) - Complex.I)‖ ≤ (udDenSum : ℝ))
    (hdenLo : denLo + (((W6_HI_nat * udDenSum / S_nat + 1 + ERRD_nat) / shD + 1) +
      (ERR0_nat + (40 * S_nat / (shD * shD) + 1))) = lDen)
    (hnum : ((udp : ℝ) / (S_nat : ℝ)) + 1 / 20000 +
        (1 / 8) * (((uvt2 : ℝ) / (S_nat : ℝ)) + 1 / 10000) +
        3 / 16 + 9 / (shD : ℝ) +
        2 * (((up : ℝ) / (S_nat : ℝ)) + (1 / 16) * ((udp : ℝ) / (S_nat : ℝ)) +
          (1 / 256) * ((uvt2 : ℝ) / (S_nat : ℝ)) +
          (242 / 10000000 + (1 / (shD : ℝ)) * (19 * ((udMSum : ℝ) / (S_nat : ℝ)) + 1 / 6000) +
            40 / (shD : ℝ) ^ 2 + 1 / 320000 + 1 / 2560000 + 10 / (16 * (shD : ℝ)) + 1 / 256)) +
        1 / 6 ≤ 24 * ((denLo : ℝ) / (S_nat : ℝ)))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖mellinVal (δ₀ + hδ) ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        mellinVal (δ₀ + hδ) ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖mellinVal (δ₀ + hδ) ((1 / 2 : ℂ) - Complex.I)‖ := by
  let ω : ℝ := 6 * pi0R * δ₀
  let s23 : ℂ := (1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I
  let s1c : ℂ := (1 / 2 : ℂ) + (t1 : ℝ) * Complex.I
  let s2c : ℂ := (1 / 2 : ℂ) + (t2 : ℝ) * Complex.I
  let shR : ℝ := (shD : ℝ)
  have hshR_pos : 0 < shR := by dsimp [shR]; exact_mod_cast hshD
  have hshR_ne : shR ≠ 0 := hshR_pos.ne'
  have hS_pos : (0 : ℝ) < (S_nat : ℝ) := S_nat_pos
  obtain ⟨hpi_le_pi0, hpi_diff, hpi_lt_315, h6pi0_le19⟩ := pi_approx_pi0R
  have h6pi0_pos : (0 : ℝ) < 6 * pi0R := by unfold pi0R; norm_num
  -- G3 uniform bound on the window
  let E0 : ℝ := 242 / 10000000 + (1 / shR) * (19 * ((udMSum : ℝ) / (S_nat : ℝ)) + 1 / 6000) +
    40 / shR ^ 2 + 1 / 320000 + 1 / 2560000 + 10 / (16 * shR) + 1 / 256
  let G3max : ℝ := ((up : ℝ) / (S_nat : ℝ)) + (1 / 16) * ((udp : ℝ) / (S_nat : ℝ)) +
    (1 / 256) * ((uvt2 : ℝ) / (S_nat : ℝ)) + E0
  let D3 : ℝ := ((udp : ℝ) / (S_nat : ℝ)) + 1 / 20000 +
    (1 / 8) * (((uvt2 : ℝ) / (S_nat : ℝ)) + 1 / 10000) + 3 / 16 + 9 / shR
  have hup' : ‖polyJ0 ω s23‖ ≤ (up : ℝ) / (S_nat : ℝ) := by simpa [ω, s23] using hup
  have hudp' : ‖polyJt ω s23‖ ≤ (udp : ℝ) / (S_nat : ℝ) := by simpa [ω, s23] using hudp
  have huvt2' : ‖polyJt2 ω s23‖ ≤ (uvt2 : ℝ) / (S_nat : ℝ) := by simpa [ω, s23] using huvt2
  have hudM' : ‖polyJdRaw ω s23‖ ≤ (udMSum : ℝ) / (S_nat : ℝ) := by simpa [ω, s23] using hudM
  have hG3_uniform : ∀ t : ℝ, -(67 / 48) ≤ t → t ≤ -(11 / 8) →
      ‖G3 (δ₀ + hδ) t‖ ≤ G3max := by
    intro t htlo hthi
    let ht : ℝ := t + 23 / 16
    have hht_lo : (1 / 24 : ℝ) ≤ ht := by dsimp [ht]; linarith
    have hht_hi : ht ≤ 1 / 16 := by dsimp [ht]; linarith
    have hht_abs : |ht| ≤ 1 / 16 := by
      rw [abs_le]; constructor <;> linarith
    have hjet := G3_jet_approx hδ₀ hδ (-(23 / 16)) ht
    have ht_eq : (-(23 / 16 : ℝ)) + ht = t := by dsimp [ht]; ring
    rw [ht_eq] at hjet
    have hpoly : ‖polyJ0 ω s23 + (ht : ℂ) * polyJt ω s23 + ((ht ^ 2 : ℝ) : ℂ) * polyJt2 ω s23‖ ≤
        ((up : ℝ) / (S_nat : ℝ)) + (1 / 16) * ((udp : ℝ) / (S_nat : ℝ)) +
          (1 / 256) * ((uvt2 : ℝ) / (S_nat : ℝ)) := by
      have htri1 := norm_add_le (polyJ0 ω s23 + (ht : ℂ) * polyJt ω s23)
        (((ht ^ 2 : ℝ) : ℂ) * polyJt2 ω s23)
      have htri2 := norm_add_le (polyJ0 ω s23) ((ht : ℂ) * polyJt ω s23)
      have hht1 : ‖(ht : ℂ) * polyJt ω s23‖ ≤ (1 / 16) * ((udp : ℝ) / (S_nat : ℝ)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul hht_abs hudp' (norm_nonneg _) (by norm_num)
      have hht2 : ‖((ht ^ 2 : ℝ) : ℂ) * polyJt2 ω s23‖ ≤
          (1 / 256) * ((uvt2 : ℝ) / (S_nat : ℝ)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hsq : |ht ^ 2| ≤ 1 / 256 := by
          have := pow_le_pow_left₀ (abs_nonneg ht) hht_abs 2
          rw [sq_abs] at this
          norm_num at this ⊢
          linarith [sq_nonneg ht]
        exact mul_le_mul hsq huvt2' (norm_nonneg _) (by norm_num)
      have h1 := norm_add_le (polyJ0 ω s23) ((ht : ℂ) * polyJt ω s23)
      have h2 := norm_add_le (polyJ0 ω s23 + (ht : ℂ) * polyJt ω s23)
        (((ht ^ 2 : ℝ) : ℂ) * polyJt2 ω s23)
      linarith only [h1, h2, hup', hht1, hht2]
    have herr : 242 / 10000000 +
        |hδ| * ((6 * pi0R) * ‖polyJdRaw ω s23‖ + (1 / 6000 : ℝ)) +
        |ht| * (1 / 20000 : ℝ) + ht ^ 2 * (1 / 10000 : ℝ) +
        40 * hδ ^ 2 + 10 * |ht| * |hδ| + 16 * |ht| ^ 3 ≤ E0 := by
      have hδabs : |hδ| ≤ 1 / shR := by simpa [shR] using hhδ
      have htermD : |hδ| * ((6 * pi0R) * ‖polyJdRaw ω s23‖ + (1 / 6000 : ℝ)) ≤
          (1 / shR) * (19 * ((udMSum : ℝ) / (S_nat : ℝ)) + 1 / 6000) := by
        have h1 : (6 * pi0R) * ‖polyJdRaw ω s23‖ ≤ 19 * ((udMSum : ℝ) / (S_nat : ℝ)) := by
          have hnn : 0 ≤ ‖polyJdRaw ω s23‖ := norm_nonneg _
          have h6 : 6 * pi0R ≤ 19 := h6pi0_le19
          calc (6 * pi0R) * ‖polyJdRaw ω s23‖ ≤ 19 * ‖polyJdRaw ω s23‖ :=
                mul_le_mul_of_nonneg_right h6 hnn
            _ ≤ 19 * ((udMSum : ℝ) / (S_nat : ℝ)) :=
                mul_le_mul_of_nonneg_left hudM' (by norm_num)
        have hinner : 0 ≤ (6 * pi0R) * ‖polyJdRaw ω s23‖ + 1 / 6000 := by positivity
        calc |hδ| * ((6 * pi0R) * ‖polyJdRaw ω s23‖ + 1 / 6000)
            ≤ (1 / shR) * ((6 * pi0R) * ‖polyJdRaw ω s23‖ + 1 / 6000) :=
              mul_le_mul_of_nonneg_right hδabs hinner
          _ ≤ (1 / shR) * (19 * ((udMSum : ℝ) / (S_nat : ℝ)) + 1 / 6000) := by
              gcongr
      have hht_t : |ht| * (1 / 20000 : ℝ) ≤ 1 / 320000 := by
        calc |ht| * (1 / 20000 : ℝ) ≤ (1 / 16) * (1 / 20000) :=
              mul_le_mul_of_nonneg_right hht_abs (by norm_num)
          _ = 1 / 320000 := by norm_num
      have hht_t2 : ht ^ 2 * (1 / 10000 : ℝ) ≤ 1 / 2560000 := by
        have hsq : ht ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg ht) hht_abs 2
          rwa [sq_abs] at this
        calc ht ^ 2 * (1 / 10000 : ℝ) ≤ (1 / 16) ^ 2 * (1 / 10000) :=
              mul_le_mul_of_nonneg_right hsq (by norm_num)
          _ = 1 / 2560000 := by norm_num
      have hδ2 : 40 * hδ ^ 2 ≤ 40 / shR ^ 2 := by
        have h1 : hδ ^ 2 ≤ 1 / shR ^ 2 := by
          have h2 : |hδ| ^ 2 ≤ (1 / shR) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (by simpa [shR] using hhδ) 2
          rw [sq_abs, div_pow] at h2
          simpa [div_pow] using h2
        calc 40 * hδ ^ 2 ≤ 40 * (1 / shR ^ 2) := mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ = 40 / shR ^ 2 := by ring
      have hcross : 10 * |ht| * |hδ| ≤ 10 / (16 * shR) := by
        have hδabs : |hδ| ≤ 1 / shR := by simpa [shR] using hhδ
        calc 10 * |ht| * |hδ| ≤ 10 * (1 / 16) * (1 / shR) := by
              gcongr
          _ = 10 / (16 * shR) := by ring
      have hcube : 16 * |ht| ^ 3 ≤ 1 / 256 := by
        have h1 : |ht| ^ 3 ≤ (1 / 16 : ℝ) ^ 3 := pow_le_pow_left₀ (abs_nonneg ht) hht_abs 3
        calc 16 * |ht| ^ 3 ≤ 16 * (1 / 16) ^ 3 := mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ = 1 / 256 := by norm_num
      dsimp [E0]
      linarith only [htermD, hht_t, hht_t2, hδ2, hcross, hcube]
    have hG3_le : ‖G3 (δ₀ + hδ) t‖ ≤
        ‖polyJ0 ω s23 + (ht : ℂ) * polyJt ω s23 + ((ht ^ 2 : ℝ) : ℂ) * polyJt2 ω s23‖ +
          (242 / 10000000 +
            |hδ| * ((6 * pi0R) * ‖polyJdRaw ω s23‖ + (1 / 6000 : ℝ)) +
            |ht| * (1 / 20000 : ℝ) + ht ^ 2 * (1 / 10000 : ℝ) +
            40 * hδ ^ 2 + 10 * |ht| * |hδ| + 16 * |ht| ^ 3) := by
      have := norm_sub_norm_le (G3 (δ₀ + hδ) t)
        (polyJ0 ω s23 + (ht : ℂ) * polyJt ω s23 + ((ht ^ 2 : ℝ) : ℂ) * polyJt2 ω s23)
      linarith only [this, hjet]
    have : ‖G3 (δ₀ + hδ) t‖ ≤ G3max := by
      dsimp [G3max]
      linarith only [hG3_le, hpoly, herr]
    exact this
  -- G3 difference bound
  have hG3_diff : ‖G3 (δ₀ + hδ) t1 - G3 (δ₀ + hδ) t2‖ ≤ D3 * |t1 - t2| := by
    let ht1 : ℝ := t1 + 23 / 16
    let ht2 : ℝ := t2 + 23 / 16
    have h1a : |ht1| ≤ 1 / 16 := by
      dsimp [ht1]; rw [abs_le]; constructor <;> linarith
    have h2a : |ht2| ≤ 1 / 16 := by
      dsimp [ht2]; rw [abs_le]; constructor <;> linarith
    have hdiff := G3_diff_le hδ₀ hδ (-(23 / 16)) ht1 ht2 h1a h2a
    have ht_eq1 : (-(23 / 16 : ℝ)) + ht1 = t1 := by dsimp [ht1]; ring
    have ht_eq2 : (-(23 / 16 : ℝ)) + ht2 = t2 := by dsimp [ht2]; ring
    rw [ht_eq1, ht_eq2] at hdiff
    have hdt : |ht1 - ht2| = |t1 - t2| := by dsimp [ht1, ht2]; ring_nf
    rw [hdt] at hdiff
    have hJt_eq : ‖polyJt (6 * pi0R * δ₀) ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ = ‖polyJt ω s23‖ := by
      rfl
    have hJt2_eq : ‖polyJt2 (6 * pi0R * δ₀) ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ = ‖polyJt2 ω s23‖ := by
      rfl
    have hinside : (‖polyJt (6 * pi0R * δ₀) ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ + 1 / 20000) +
        (1 / 8) * (‖polyJt2 (6 * pi0R * δ₀) ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ + 1 / 10000) +
        3 / 16 + 9 * |hδ| ≤ D3 := by
      rw [hJt_eq, hJt2_eq]
      have hδabs : |hδ| ≤ 1 / shR := by simpa [shR] using hhδ
      dsimp [D3]
      have h9 : 9 * |hδ| ≤ 9 / shR := by
        calc 9 * |hδ| ≤ 9 * (1 / shR) := mul_le_mul_of_nonneg_left hδabs (by norm_num)
          _ = 9 / shR := by ring
      linarith only [hudp', huvt2', h9]
    calc ‖G3 (δ₀ + hδ) t1 - G3 (δ₀ + hδ) t2‖
        ≤ |t1 - t2| * ((‖polyJt (6 * pi0R * δ₀) ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ + 1 / 20000) +
          (1 / 8) * (‖polyJt2 (6 * pi0R * δ₀) ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ + 1 / 10000) +
          3 / 16 + 9 * |hδ|) := hdiff
      _ ≤ |t1 - t2| * D3 := mul_le_mul_of_nonneg_left hinside (abs_nonneg _)
      _ = D3 * |t1 - t2| := by ring
  -- reference lower bound
  have hFlow : Real.sqrt 3 * ((denLo : ℝ) / (S_nat : ℝ)) ≤
      ‖mellinVal (δ₀ + hδ) ((1 / 2 : ℂ) - Complex.I)‖ :=
    den_flow_lower hδ₀ shD hshD hhδ lDen udDenSum denLo hdenLo hlDen hudDen
  -- split Mellin value into G3 and tail
  let T : ℝ → ℂ := fun t => ∫ u : ℝ in Ioi (3 : ℝ),
    (u : ℂ) ^ (((1 / 2 : ℂ) + (t : ℝ) * Complex.I) - 1) *
      ((Real.exp (-u ^ 2 / 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((δ₀ + hδ) * u : ℝ) : ℂ)))
  have hsplit1 : mellinVal (δ₀ + hδ) s1c = (3 : ℂ) ^ s1c * G3 (δ₀ + hδ) t1 + T t1 := by
    dsimp [s1c, T]
    simpa only using mellinVal_eq_G3_add_tail (δ₀ + hδ) t1
  have hsplit2 : mellinVal (δ₀ + hδ) s2c = (3 : ℂ) ^ s2c * G3 (δ₀ + hδ) t2 + T t2 := by
    dsimp [s2c, T]
    simpa only using mellinVal_eq_G3_add_tail (δ₀ + hδ) t2
  have htail : ‖T t1 - T t2‖ ≤ (1 / 4) * |t1 - t2| := by
    dsimp [T]
    simpa only using tail_diff_le (δ₀ + hδ) t1 t2
  -- bounds on the three pieces
  have hnorm3 : ‖(3 : ℂ) ^ s1c‖ = Real.sqrt 3 := by
    have hbase : (3 : ℂ) = ((3 : ℝ) : ℂ) := by norm_num
    rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hre : s1c.re = (1 / 2 : ℝ) := by simp [s1c]
    rw [hre, ← Real.sqrt_eq_rpow]
  have h3diff : ‖(3 : ℂ) ^ s1c - (3 : ℂ) ^ s2c‖ ≤ 2 * Real.sqrt 3 * |t1 - t2| := by
    have hne3 : (3 : ℂ) ≠ 0 := by norm_num
    have hfac : (3 : ℂ) ^ s1c - (3 : ℂ) ^ s2c =
        (3 : ℂ) ^ s2c * ((3 : ℂ) ^ (s1c - s2c) - 1) := by
      rw [mul_sub, mul_one, ← Complex.cpow_add _ _ hne3]
      congr 2; ring
    have hsub : s1c - s2c = ((t1 - t2 : ℝ) : ℂ) * Complex.I := by
      dsimp [s1c, s2c]; push_cast; ring
    rw [hfac, norm_mul, hsub]
    have hnorm3s2 : ‖(3 : ℂ) ^ s2c‖ = Real.sqrt 3 := by
      have hbase : (3 : ℂ) = ((3 : ℝ) : ℂ) := by norm_num
      rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 3)]
      have hre : s2c.re = (1 / 2 : ℝ) := by simp [s2c]
      rw [hre, ← Real.sqrt_eq_rpow]
    rw [hnorm3s2]
    have hcpowI : (3 : ℂ) ^ (((t1 - t2 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (Complex.I * ((((t1 - t2) * Real.log 3 : ℝ) : ℂ))) := by
      rw [Complex.cpow_def_of_ne_zero hne3]
      have hlog3 : Complex.log (3 : ℂ) = ((Real.log 3 : ℝ) : ℂ) := by
        simpa using (Complex.ofReal_log (x := (3 : ℝ)) (by norm_num : (0 : ℝ) ≤ 3)).symm
      rw [hlog3]
      congr 1; push_cast; ring
    rw [hcpowI]
    have hexp := Real.norm_exp_I_mul_ofReal_sub_one_le (x := (t1 - t2) * Real.log 3)
    have hexp' : ‖Complex.exp (Complex.I * ((((t1 - t2) * Real.log 3 : ℝ) : ℂ))) - 1‖ ≤
        |t1 - t2| * Real.log 3 := by
      have := hexp
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 3))] at this
      exact this
    have hlog3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      norm_num at this ⊢
      linarith
    have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hmul : |t1 - t2| * Real.log 3 ≤ |t1 - t2| * 2 :=
      mul_le_mul_of_nonneg_left hlog3 (abs_nonneg _)
    calc Real.sqrt 3 * ‖Complex.exp (Complex.I * ((((t1 - t2) * Real.log 3 : ℝ) : ℂ))) - 1‖
        ≤ Real.sqrt 3 * (|t1 - t2| * Real.log 3) :=
          mul_le_mul_of_nonneg_left hexp' (Real.sqrt_nonneg 3)
      _ ≤ Real.sqrt 3 * (|t1 - t2| * 2) :=
          mul_le_mul_of_nonneg_left hmul (Real.sqrt_nonneg 3)
      _ = 2 * Real.sqrt 3 * |t1 - t2| := by ring
  -- assemble
  have hG3_t2 := hG3_uniform t2 h2lo h2hi
  have hG3_t1 := hG3_uniform t1 h1lo h1hi
  have hdiff_eq : mellinVal (δ₀ + hδ) ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
      mellinVal (δ₀ + hδ) ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I) =
      (3 : ℂ) ^ s1c * (G3 (δ₀ + hδ) t1 - G3 (δ₀ + hδ) t2) +
        ((3 : ℂ) ^ s1c - (3 : ℂ) ^ s2c) * G3 (δ₀ + hδ) t2 + (T t1 - T t2) := by
    have hs1 : s1c = (1 / 2 : ℂ) + (t1 : ℝ) * Complex.I := rfl
    have hs2 : s2c = (1 / 2 : ℂ) + (t2 : ℝ) * Complex.I := rfl
    rw [hs1, hs2, hsplit1, hsplit2]
    ring
  have hA : ‖(3 : ℂ) ^ s1c * (G3 (δ₀ + hδ) t1 - G3 (δ₀ + hδ) t2)‖ ≤
      Real.sqrt 3 * (D3 * |t1 - t2|) := by
    rw [norm_mul, hnorm3]
    exact mul_le_mul_of_nonneg_left hG3_diff (Real.sqrt_nonneg 3)
  have hB : ‖((3 : ℂ) ^ s1c - (3 : ℂ) ^ s2c) * G3 (δ₀ + hδ) t2‖ ≤
      (2 * Real.sqrt 3 * |t1 - t2|) * G3max := by
    rw [norm_mul]
    exact mul_le_mul h3diff hG3_t2 (norm_nonneg _) (by positivity)
  have htri : ‖(3 : ℂ) ^ s1c * (G3 (δ₀ + hδ) t1 - G3 (δ₀ + hδ) t2) +
        ((3 : ℂ) ^ s1c - (3 : ℂ) ^ s2c) * G3 (δ₀ + hδ) t2 + (T t1 - T t2)‖ ≤
      Real.sqrt 3 * (D3 * |t1 - t2|) + (2 * Real.sqrt 3 * |t1 - t2|) * G3max +
        (1 / 4) * |t1 - t2| := by
    have h12 := norm_add_le
      ((3 : ℂ) ^ s1c * (G3 (δ₀ + hδ) t1 - G3 (δ₀ + hδ) t2) +
        ((3 : ℂ) ^ s1c - (3 : ℂ) ^ s2c) * G3 (δ₀ + hδ) t2) (T t1 - T t2)
    have h1 := norm_add_le
      ((3 : ℂ) ^ s1c * (G3 (δ₀ + hδ) t1 - G3 (δ₀ + hδ) t2))
      (((3 : ℂ) ^ s1c - (3 : ℂ) ^ s2c) * G3 (δ₀ + hδ) t2)
    linarith only [h12, h1, hA, hB, htail]
  have hsqrt3_ge : (3 / 2 : ℝ) ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hconst : Real.sqrt 3 * (D3 + 2 * G3max) + 1 / 4 ≤ 24 * (Real.sqrt 3 * ((denLo : ℝ) / (S_nat : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_left hnum (Real.sqrt_nonneg 3)
    have h1 : (1 / 4 : ℝ) ≤ Real.sqrt 3 * (1 / 6) := by
      have hm := mul_le_mul_of_nonneg_left hsqrt3_ge (by norm_num : (0 : ℝ) ≤ 1 / 6)
      norm_num at hm ⊢
      linarith
    have h2 : Real.sqrt 3 * (D3 + 2 * G3max + 1 / 6) =
        Real.sqrt 3 * (D3 + 2 * G3max) + Real.sqrt 3 * (1 / 6) := by ring
    have h3 : Real.sqrt 3 * (D3 + 2 * G3max + 1 / 6) ≤
        Real.sqrt 3 * (24 * ((denLo : ℝ) / (S_nat : ℝ))) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 3)
      simpa [D3, G3max, E0, shR] using hnum
    nlinarith only [h1, h2, h3]
  have htarget_mul : |t1 - t2| * (Real.sqrt 3 * (D3 + 2 * G3max) + 1 / 4) ≤
      24 * |t1 - t2| * ‖mellinVal (δ₀ + hδ) ((1 / 2 : ℂ) - Complex.I)‖ := by
    have hstep : |t1 - t2| * (Real.sqrt 3 * (D3 + 2 * G3max) + 1 / 4) ≤
        |t1 - t2| * (24 * (Real.sqrt 3 * ((denLo : ℝ) / (S_nat : ℝ)))) :=
      mul_le_mul_of_nonneg_left hconst (abs_nonneg _)
    have hflow' : |t1 - t2| * (24 * (Real.sqrt 3 * ((denLo : ℝ) / (S_nat : ℝ)))) ≤
        |t1 - t2| * (24 * ‖mellinVal (δ₀ + hδ) ((1 / 2 : ℂ) - Complex.I)‖) := by
      have h24 : 24 * (Real.sqrt 3 * ((denLo : ℝ) / (S_nat : ℝ))) ≤
          24 * ‖mellinVal (δ₀ + hδ) ((1 / 2 : ℂ) - Complex.I)‖ :=
        mul_le_mul_of_nonneg_left hFlow (by norm_num)
      exact mul_le_mul_of_nonneg_left h24 (abs_nonneg _)
    calc |t1 - t2| * (Real.sqrt 3 * (D3 + 2 * G3max) + 1 / 4)
        ≤ |t1 - t2| * (24 * (Real.sqrt 3 * ((denLo : ℝ) / (S_nat : ℝ)))) := hstep
      _ ≤ |t1 - t2| * (24 * ‖mellinVal (δ₀ + hδ) ((1 / 2 : ℂ) - Complex.I)‖) := hflow'
      _ = 24 * |t1 - t2| * ‖mellinVal (δ₀ + hδ) ((1 / 2 : ℂ) - Complex.I)‖ := by ring
  calc ‖mellinVal (δ₀ + hδ) ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        mellinVal (δ₀ + hδ) ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖
      = ‖(3 : ℂ) ^ s1c * (G3 (δ₀ + hδ) t1 - G3 (δ₀ + hδ) t2) +
          ((3 : ℂ) ^ s1c - (3 : ℂ) ^ s2c) * G3 (δ₀ + hδ) t2 + (T t1 - T t2)‖ := by rw [hdiff_eq]
    _ ≤ Real.sqrt 3 * (D3 * |t1 - t2|) + (2 * Real.sqrt 3 * |t1 - t2|) * G3max +
          (1 / 4) * |t1 - t2| := htri
    _ = |t1 - t2| * (Real.sqrt 3 * (D3 + 2 * G3max) + 1 / 4) := by ring
    _ ≤ 24 * |t1 - t2| * ‖mellinVal (δ₀ + hδ) ((1 / 2 : ℂ) - Complex.I)‖ := htarget_mul


theorem leaf_extract_p1
    {bt : P2MP1.GaussSmallBridge.BTree}
    {dv0r dv0i dvdr dvdi lDen udDenSum : ℕ}
    {s17 s19 s21 : P2MP1.GaussSmallBridge.StripCert}
    {sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum up udp uvt2 : ℕ}
    {kAbs qD : ℕ} {dNeg : Bool}
    (hk_inv : kAbs < 2 ^ qD)
    (hchk : P2MP1.GaussSmallBridge.checkFastDTree P2MP1.GaussSmallBridge.S_nat
      P2MP1.GaussSmallBridge.Z_nat P2MP1.GaussSmallBridge.PI0_DEN_nat
      P2MP1.GaussSmallBridge.W6_NUM_nat P2MP1.GaussSmallBridge.W6_HI_nat
      P2MP1.GaussSmallBridge.ERR0_nat P2MP1.GaussSmallBridge.ERRD_nat
      P2MP1.GaussSmallBridge.ERRT_nat P2MP1.GaussSmallBridge.ERRT2_nat dNeg
      (P2MP1.GaussSmallBridge.FastDTree.dleaf bt dv0r dv0i dvdr dvdi lDen udDenSum s17 s19 s21
        (P2MP1.GaussSmallBridge.StripCert.M sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum
          (P2MP1.GaussSmallBridge.QTree.Q up udp uvt2))) kAbs qD = true)
    (hnum : let shD : ℕ := 2 ^ (qD + 1)
            let subDen : ℕ := ((W6_HI_nat * udDenSum / S_nat + 1 + ERRD_nat) / shD + 1) +
              (ERR0_nat + (40 * S_nat / (shD * shD) + 1))
            let denLo : ℕ := lDen - subDen
            (((udp : ℝ) / (S_nat : ℝ)) + 1 / 20000 +
              (1 / 8) * (((uvt2 : ℝ) / (S_nat : ℝ)) + 1 / 10000) +
              3 / 16 + 9 / (shD : ℝ) +
              2 * (((up : ℝ) / (S_nat : ℝ)) + (1 / 16) * ((udp : ℝ) / (S_nat : ℝ)) +
                (1 / 256) * ((uvt2 : ℝ) / (S_nat : ℝ)) +
                (242 / 10000000 + (1 / (shD : ℝ)) *
                    (19 * ((sudMSum : ℝ) / (S_nat : ℝ)) + 1 / 6000) +
                  40 / (shD : ℝ) ^ 2 + 1 / 320000 + 1 / 2560000 +
                  10 / (16 * (shD : ℝ)) + 1 / 256)) +
              1 / 6 ≤ 24 * ((denLo : ℝ) / (S_nat : ℝ))))
    (δ : ℝ)
    (hδbox : |δ - P2MP1.GaussSmallBridge.signB dNeg *
        ((2 * kAbs + 1 : ℕ) : ℝ) / ((2 ^ (qD + 1) : ℕ) : ℝ)| ≤
      1 / ((2 ^ (qD + 1) : ℕ) : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| *
        ‖P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  set dNum := 2 * kAbs + 1
  set dq1 := qD + 1
  set shD := 2 ^ dq1
  have hshD_pos : 0 < shD := Nat.pos_of_ne_zero (pow_ne_zero dq1 (by norm_num))
  have hshDR_pos : (0 : ℝ) < (shD : ℝ) := Nat.cast_pos.mpr hshD_pos
  have hdNum_le : dNum ≤ shD := by dsimp [dNum, shD, dq1]; rw [pow_succ]; omega
  let δMid : ℝ := P2MP1.GaussSmallBridge.signB dNeg * ((2 * kAbs + 1 : ℕ) : ℝ) /
    ((2 ^ (qD + 1) : ℕ) : ℝ)
  let δRad : ℝ := 1 / ((2 ^ (qD + 1) : ℕ) : ℝ)
  have hδMid_abs : |δMid| ≤ 1 := by
    dsimp [δMid]
    rw [abs_div, abs_mul, P2MP1.GaussSmallBridge.abs_signB, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hshDR_pos]
    exact (div_le_one hshDR_pos).mpr (Nat.cast_le.mpr hdNum_le)
  unfold P2MP1.GaussSmallBridge.checkFastDTree at hchk
  rw [← P2MP1.GaussSmallBridge.PAD_nat_eq] at hchk
  simp only [Nat.add_eq, Nat.mul_eq, Nat.pow_eq, Nat.sub_eq, P2MP1.GaussSmallBridge.nat_div_def] at hchk
  obtain ⟨hB_and_den, hchk⟩ := ite_false_eq_true_loc hchk
  obtain ⟨hDen_checks, hchk⟩ := ite_false_eq_true_loc hchk
  simp only [Bool.and_eq_true, Nat.beq_eq] at hB_and_den
  obtain ⟨hBTree, edv0r, edv0i, edvdr, edvdi⟩ := hB_and_den
  simp only [Bool.and_eq_true, Nat.ble_eq] at hDen_checks
  obtain ⟨hokL, hokUd, hsub_lt_l⟩ := hDen_checks
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨hs17, hs19, hs21, hs23⟩ := hchk
  let denBase := P2MP1.GaussSmallBridge.PI0_DEN_nat * shD
  let numW := P2MP1.GaussSmallBridge.W6_NUM_nat * dNum
  have hdenBase_pos : 0 < denBase := Nat.mul_pos P2MP1.GaussSmallBridge.PI0_DEN_nat_pos hshD_pos
  have hPI0R_ne : (P2MP1.GaussSmallBridge.PI0_DEN_nat : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr P2MP1.GaussSmallBridge.PI0_DEN_nat_pos).ne'
  have hω_eq : P2MP1.GaussSmallBridge.signB dNeg * (numW : ℝ) / (denBase : ℝ) =
      6 * P2MP1.GaussSmallBridge.pi0R * δMid := by
    dsimp only [numW, denBase, δMid, shD, dq1, dNum]
    push_cast; rw [P2MP1.GaussSmallBridge.w6_num_eq_pi0]
    field_simp [hPI0R_ne, hshDR_pos.ne']
  have h6pi0_pos : (0 : ℝ) < 6 * P2MP1.GaussSmallBridge.pi0R := by
    unfold P2MP1.GaussSmallBridge.pi0R; norm_num
  have hω_le19 : |P2MP1.GaussSmallBridge.signB dNeg * (numW : ℝ) / (denBase : ℝ)| ≤ 19 := by
    rw [hω_eq]
    obtain ⟨_, _, _, h6⟩ := P2MP1.GaussSmallBridge.pi_approx_pi0R
    rw [abs_mul, abs_of_pos h6pi0_pos]
    linarith [mul_le_mul_of_nonneg_left hδMid_abs h6pi0_pos.le]
  obtain ⟨hshape, hb⟩ := P2MP1.GaussSmallBridge.checkBTree_sound hdenBase_pos hω_le19 hBTree
  rw [hω_eq] at hb
  let ω : ℝ := 6 * P2MP1.GaussSmallBridge.pi0R * δMid
  have hω : |ω| ≤ 19 := by dsimp [ω]; rwa [← hω_eq]
  obtain ⟨sd0r, sd0i, sddr, sddi, _, _, _, _⟩ :=
    P2MP1.GaussSmallBridge.all_strip_sums_sound hω hshape hb 1 1 (by norm_num)
  have hsm1_eq : ((1 / 2 : ℂ) + ((-((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) =
      (1 / 2 : ℂ) - Complex.I := by
    norm_num; ring
  rw [hsm1_eq] at sd0r sd0i sddr sddi
  rw [← edv0r] at sd0r; rw [← edv0i] at sd0i
  rw [← edvdr] at sddr; rw [← edvdi] at sddi
  let sm1 : ℂ := (1 / 2 : ℂ) - Complex.I
  have hlDen_le : (lDen : ℝ) ≤ (P2MP1.GaussSmallBridge.S_nat : ℝ) *
      ‖P2MP1.GaussSmallBridge.polyJ0 ω sm1‖ := by
    let rLo := P2MP1.GaussSmallBridge.onatAbs P2MP1.GaussSmallBridge.Z_nat dv0r -
      P2MP1.GaussSmallBridge.PAD_nat
    let iLo := P2MP1.GaussSmallBridge.onatAbs P2MP1.GaussSmallBridge.Z_nat dv0i -
      P2MP1.GaussSmallBridge.PAD_nat
    have hr_ge : (rLo : ℝ) ≤
        |(((P2MP1.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP1.GaussSmallBridge.polyJ0 ω sm1).re| := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      by_cases hge : P2MP1.GaussSmallBridge.PAD_nat ≤
          P2MP1.GaussSmallBridge.onatAbs P2MP1.GaussSmallBridge.Z_nat dv0r
      · dsimp [rLo]; rw [Nat.cast_sub hge, P2MP1.GaussSmallBridge.onatAbs_eq_abs]
        have := abs_ge_abs_sub_err ((P2MP1.GaussSmallBridge.S_nat : ℝ) *
          (P2MP1.GaussSmallBridge.polyJ0 ω sm1).re)
          (P2MP1.GaussSmallBridge.valZ P2MP1.GaussSmallBridge.Z_nat dv0r)
        linarith [P2MP1.GaussSmallBridge.E_SUM_le_PAD]
      · have h0 : rLo = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hge)
        rw [h0, Nat.cast_zero]; exact abs_nonneg _
    have hi_ge : (iLo : ℝ) ≤
        |(((P2MP1.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP1.GaussSmallBridge.polyJ0 ω sm1).im| := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      by_cases hge : P2MP1.GaussSmallBridge.PAD_nat ≤
          P2MP1.GaussSmallBridge.onatAbs P2MP1.GaussSmallBridge.Z_nat dv0i
      · dsimp [iLo]; rw [Nat.cast_sub hge, P2MP1.GaussSmallBridge.onatAbs_eq_abs]
        have := abs_ge_abs_sub_err ((P2MP1.GaussSmallBridge.S_nat : ℝ) *
          (P2MP1.GaussSmallBridge.polyJ0 ω sm1).im)
          (P2MP1.GaussSmallBridge.valZ P2MP1.GaussSmallBridge.Z_nat dv0i)
        linarith [P2MP1.GaussSmallBridge.E_SUM_le_PAD]
      · have h0 : iLo = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hge)
        rw [h0, Nat.cast_zero]; exact abs_nonneg _
    have h1 : (lDen : ℝ) ≤
        ‖((P2MP1.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP1.GaussSmallBridge.polyJ0 ω sm1‖ := by
      refine norm_ge_of_re_im_sq
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) hr_ge hi_ge (Nat.cast_nonneg _) ?_
      have hsq : ((lDen * lDen : ℕ) : ℝ) ≤ ((rLo * rLo + iLo * iLo : ℕ) : ℝ) := by
        exact_mod_cast hokL
      push_cast at hsq; simpa [sq] using hsq
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg P2MP1.GaussSmallBridge.S_nat_pos.le] at h1
  have hudDen_sum : (P2MP1.GaussSmallBridge.S_nat : ℝ) *
      ‖P2MP1.GaussSmallBridge.polyJdRaw ω sm1‖ ≤ (udDenSum : ℝ) := by
    have hre : |(((P2MP1.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP1.GaussSmallBridge.polyJdRaw ω sm1).re| ≤
        ((P2MP1.GaussSmallBridge.onatAbs P2MP1.GaussSmallBridge.Z_nat dvdr +
          P2MP1.GaussSmallBridge.PAD_nat : ℕ) : ℝ) := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Nat.cast_add, P2MP1.GaussSmallBridge.onatAbs_eq_abs]
      have := abs_le_abs_add_err ((P2MP1.GaussSmallBridge.S_nat : ℝ) *
        (P2MP1.GaussSmallBridge.polyJdRaw ω sm1).re)
        (P2MP1.GaussSmallBridge.valZ P2MP1.GaussSmallBridge.Z_nat dvdr)
      rw [abs_sub_comm] at this
      linarith [P2MP1.GaussSmallBridge.E_SUM_le_PAD]
    have him : |(((P2MP1.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP1.GaussSmallBridge.polyJdRaw ω sm1).im| ≤
        ((P2MP1.GaussSmallBridge.onatAbs P2MP1.GaussSmallBridge.Z_nat dvdi +
          P2MP1.GaussSmallBridge.PAD_nat : ℕ) : ℝ) := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Nat.cast_add, P2MP1.GaussSmallBridge.onatAbs_eq_abs]
      have := abs_le_abs_add_err ((P2MP1.GaussSmallBridge.S_nat : ℝ) *
        (P2MP1.GaussSmallBridge.polyJdRaw ω sm1).im)
        (P2MP1.GaussSmallBridge.valZ P2MP1.GaussSmallBridge.Z_nat dvdi)
      rw [abs_sub_comm] at this
      linarith [P2MP1.GaussSmallBridge.E_SUM_le_PAD]
    have h1 : ‖((P2MP1.GaussSmallBridge.S_nat : ℝ) : ℂ) *
        P2MP1.GaussSmallBridge.polyJdRaw ω sm1‖ ≤ (udDenSum : ℝ) := by
      refine norm_le_of_re_im_sq hre him (Nat.cast_nonneg _) ?_
      rw [sq, sq, sq]; exact_mod_cast hokUd
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg P2MP1.GaussSmallBridge.S_nat_pos.le] at h1
  -- extract strip bounds at s23
  have hstrip := strip23_q_bounds_p1 (bt := bt) (ω := ω) (shD := shD)
    (denLo := lDen - (((W6_HI_nat * udDenSum / S_nat + 1 + ERRD_nat) / shD + 1) +
      (ERR0_nat + (40 * S_nat / (shD * shD) + 1))))
    (v0r := sv0r) (v0i := sv0i) (vdr := svdr) (vdi := svdi)
    (vtr := svtr) (vti := svti) (vt2r := svt2r) (vt2i := svt2i)
    (udMSum := sudMSum) (up := up) (udp := udp) (uvt2 := uvt2)
    hω hshape hb hs23
  obtain ⟨hup, hudp, huvt2, hudM⟩ := hstrip
  let s23 : ℂ := (1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I
  have hup' : ‖P2MP1.GaussSmallBridge.polyJ0 ω s23‖ ≤ (up : ℝ) /
      (P2MP1.GaussSmallBridge.S_nat : ℝ) := by
    convert hup using 2 <;> dsimp [s23] <;> push_cast <;> ring
  have hudp' : ‖P2MP1.GaussSmallBridge.polyJt ω s23‖ ≤ (udp : ℝ) /
      (P2MP1.GaussSmallBridge.S_nat : ℝ) := by
    convert hudp using 2 <;> dsimp [s23] <;> push_cast <;> ring
  have huvt2' : ‖P2MP1.GaussSmallBridge.polyJt2 ω s23‖ ≤ (uvt2 : ℝ) /
      (P2MP1.GaussSmallBridge.S_nat : ℝ) := by
    convert huvt2 using 2 <;> dsimp [s23] <;> push_cast <;> ring
  have hudM' : ‖P2MP1.GaussSmallBridge.polyJdRaw ω s23‖ ≤ (sudMSum : ℝ) /
      (P2MP1.GaussSmallBridge.S_nat : ℝ) := by
    convert hudM using 2 <;> dsimp [s23] <;> push_cast <;> ring
  let subDen : ℕ := ((P2MP1.GaussSmallBridge.W6_HI_nat * udDenSum /
      P2MP1.GaussSmallBridge.S_nat + 1 + P2MP1.GaussSmallBridge.ERRD_nat) / shD + 1) +
    (P2MP1.GaussSmallBridge.ERR0_nat + (40 * P2MP1.GaussSmallBridge.S_nat / (shD * shD) + 1))
  let denLo : ℕ := lDen - subDen
  have hsub_le_l : subDen ≤ lDen := by
    dsimp [subDen, shD, dq1] at hsub_lt_l ⊢
    omega
  have hdenLo : denLo + (((W6_HI_nat * udDenSum / S_nat + 1 + ERRD_nat) / shD + 1) +
      (ERR0_nat + (40 * S_nat / (shD * shD) + 1))) = lDen := by
    dsimp [denLo, subDen]
    have := Nat.sub_add_cancel hsub_le_l
    omega
  let hδ : ℝ := δ - δMid
  have hhδ : |hδ| ≤ 1 / (shD : ℝ) := by
    simpa [hδ, δMid, δRad, shD, dq1, dNum] using hδbox
  have hδeq : δMid + hδ = δ := by dsimp [hδ]; ring
  rw [← hδeq]
  refine leaf_core_p1 δMid hδ hδMid_abs shD hshD_pos hhδ
    up udp uvt2 sudMSum lDen udDenSum denLo hup' hudp' huvt2' hudM'
    hlDen_le hudDen_sum hdenLo ?_ h1lo h1hi h2lo h2hi
  dsimp [subDen, denLo, shD, dq1]
  simpa [subDen, denLo, shD, dq1] using hnum



end TestSD

end SmallDeltaAux

end LeanLab.HelfgottMajor.Decomp431a

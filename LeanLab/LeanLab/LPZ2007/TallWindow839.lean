/-
Pintz 2018 page 33, displays 10.7 to 10.11.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.LPZ2007.SPLIT_Eq25_major_to_R3_836

namespace LeanLab.LPZ2007

open Finset Real
open LeanLab.BhowmikGrimmelt2026

/-- A logarithmic phase below the sampling frequency has inverse height
cancellation on every integer interval above its height. -/
theorem eq25_log_mode_window839 {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    {γ : ℝ} (hγ : γ ≠ 0) (hheight : |γ| ≤ a) :
    ‖∑ n ∈ Icc a b, ee (γ / (2 * π) * log n)‖ ≤ 2 * π * (b + 1) / |γ| := by
  let lam := |γ| / (2 * π)
  let δ := lam / ((b : ℝ) + 1)
  have hlam : 0 < lam := div_pos (abs_pos.mpr hγ) (by positivity [Real.pi_pos])
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hlama : lam ≤ (a : ℝ) / 2 := by
    dsimp [lam]
    rw [div_le_iff₀ (by positivity [Real.pi_pos])]
    have hπ : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
    have hprod := mul_le_mul_of_nonneg_left hπ (Nat.cast_nonneg (α := ℝ) a)
    nlinarith only [hheight, hprod]
  have hδhalf : δ ≤ 1 / 2 := by
    unfold δ
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  let f (n : ℕ) := -lam * log n
  have hdiff (n : ℕ) (hn : a - 1 < n) (hnb : n ≤ b) :
      -(1 / 2 : ℝ) ≤ f (n + 1) - f n ∧ f (n + 1) - f n ≤ -δ := by
    have han : (a : ℝ) ≤ n := by exact_mod_cast (show a ≤ n by omega)
    have hnbR : (n : ℝ) ≤ b := by exact_mod_cast hnb
    have hn0 : (0 : ℝ) < n := by linarith
    have hlo : 1 / ((n : ℝ) + 1) ≤ log ((n : ℝ) + 1) - log n := by
      rw [← Real.log_div (by positivity) hn0.ne']
      have hpos : 0 < ((n : ℝ) + 1) / n := div_pos (by positivity) hn0
      convert Real.one_sub_inv_le_log_of_pos hpos using 1
      field_simp
      ring
    have hup := (log_first_diff508 hn0).2
    have hright : lam * (log ((n : ℝ) + 1) - log n) ≤ 1 / 2 := by
      calc
        _ ≤ lam * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hup hlam.le
        _ = lam / n := by ring
        _ ≤ _ := (div_le_iff₀ hn0).mpr (by linarith)
    have hleft : δ ≤ lam * (log ((n : ℝ) + 1) - log n) := by
      unfold δ
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left ((one_div_le_one_div_of_le (by positivity)
        (show (n : ℝ) + 1 ≤ (b : ℝ) + 1 by linarith)).trans hlo) hlam.le
    dsimp [f]
    push_cast
    constructor <;> linarith only [hright, hleft]
  have hmono (n : ℕ) (hn : a - 1 < n) (_hb : n < b) :
      f (n + 1) - f n ≤ f (n + 2) - f (n + 1) := by
    have hnr : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hd := (log_second_diff508 hnr).1
    have hh := mul_nonneg hlam.le ((show 0 ≤ 1 / ((n : ℝ) + 1) ^ 2 by positivity).trans hd)
    dsimp [f]
    push_cast
    linarith only [hh]
  have hkl := LeanLab.BakerHarmanPintz1997.PortedVanDerCorput.kusmin_landau
    (f := f) (a := a - 1) (b := b) (m := -1) hδ hδhalf
    (fun n hn hb => by have := (hdiff n hn hb).1; push_cast; linarith)
    (fun n hn hb => by simpa using (hdiff n hn hb).2) hmono
  have hneg : ‖∑ n ∈ Icc a b, ee (f n)‖ ≤ 1 / δ := by
    simpa only [Icc_eq_Ioc_pred508 ha, ee_eq_eK508] using hkl
  have hsize : 1 / δ = 2 * π * ((b : ℝ) + 1) / |γ| := by
    dsimp [δ, lam]
    field_simp [Real.pi_ne_zero, (abs_pos.mpr hγ).ne']
  rw [← hsize]
  rcases le_or_gt γ 0 with hγ0 | hγ0
  · have heq (n : ℕ) : γ / (2 * π) * log n = f n := by
      simp only [f, lam, abs_of_nonpos hγ0]
      ring
    simpa only [heq] using hneg
  · have heq (n : ℕ) : γ / (2 * π) * log n = -(f n) := by
      simp only [f, lam, abs_of_pos hγ0]
      ring
    simp_rw [heq]
    rw [norm_sum_ee_neg508]
    exact hneg


/-- The inverse-height bound persists for a power mode with real part at
most one. This is the discrete short-window input of display 10.9. -/
theorem eq25_cpow_mode_window839 {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (ρ : ℂ) (hρ : ρ.re ≤ 1) (hγ : ρ.im ≠ 0) (hheight : |ρ.im| ≤ a) :
    ‖∑ n ∈ Icc a b, (n : ℂ) ^ (ρ - 1)‖ ≤
      4 * π * (b + 1) * (a : ℝ) ^ (ρ.re - 1) / |ρ.im| := by
  let w (n : ℕ) : ℝ := (n : ℝ) ^ (ρ.re - 1)
  let u (n : ℕ) : ℂ := ee (ρ.im / (2 * π) * log n)
  let V := 2 * π * ((b : ℝ) + 1) / |ρ.im|
  have hV : 0 ≤ V := by dsimp [V]; positivity [Real.pi_pos]
  have hsplit (n : ℕ) (hn : n ∈ Icc a b) : (n : ℂ) ^ (ρ - 1) = (w n : ℂ) * u n := by
    have hee : ee 0 = 1 := by simp [ee]
    simpa only [w, u, mul_zero, add_zero, hee, mul_one,
      Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] using
      cpow_twist_phase508 (ha.trans (mem_Icc.mp hn).1) (ρ - 1) 0
  have hw (n : ℕ) : 0 ≤ w n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hstep (n : ℕ) (hn : n ∈ Ico a b) : w (n + 1) ≤ w n := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast ha.trans (mem_Ico.mp hn).1
    exact Real.rpow_le_rpow_of_nonpos hn0 (by exact_mod_cast Nat.le_succ n) (sub_nonpos.mpr hρ)
  have ht (m : ℕ) (hm : m ∈ Icc a b) : ‖∑ n ∈ Ico m (b + 1), u n‖ ≤ V := by
    rw [show Ico m (b + 1) = Icc m b by ext n; simp]
    obtain ⟨ham, hmb⟩ := mem_Icc.mp hm
    exact eq25_log_mode_window839 (ha.trans ham) hmb hγ
      (hheight.trans (by exact_mod_cast ham))
  have hmain : ‖(w a : ℂ) * ∑ n ∈ Ico a (b + 1), u n‖ ≤ w a * V := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw a)]
    exact mul_le_mul_of_nonneg_left (ht a (mem_Icc.mpr ⟨le_rfl, hab⟩)) (hw a)
  have herr : ‖∑ m ∈ Ico a b, ((w (m + 1) : ℂ) - (w m : ℂ)) *
      ∑ n ∈ Ico (m + 1) (b + 1), u n‖ ≤ (w a - w b) * V := by
    calc
      _ ≤ ∑ m ∈ Ico a b, (w m - w (m + 1)) * V := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
        have hm' := mem_Ico.mp hm
        rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr (hstep m hm)), neg_sub]
        exact mul_le_mul_of_nonneg_left (ht (m + 1) (mem_Icc.mpr ⟨by omega, by omega⟩))
          (sub_nonneg.mpr (hstep m hm))
      _ = (w a - w b) * V := by
        rw [← sum_mul]
        congr 1
        calc
          (∑ m ∈ Ico a b, (w m - w (m + 1))) =
              -(∑ m ∈ Ico a b, (w (m + 1) - w m)) := by
            rw [← sum_neg_distrib]
            exact sum_congr rfl fun m _ => (neg_sub _ _).symm
          _ = w a - w b := by rw [telescope_aux508 w a b hab, neg_sub]
  rw [sum_congr rfl hsplit, show Icc a b = Ico a (b + 1) by ext n; simp,
    abel_identity_aux508 w u (b + 1) (b - a) a (by omega), Nat.add_sub_cancel]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ w a * V + (w a - w b) * V := add_le_add hmain herr
    _ ≤ w a * V + w a * V := add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (sub_le_self _ (hw b)) hV)
    _ = _ := by dsimp [w, V]; ring


/-- Gallagher's finite mean-square bound turns the inverse-height
short-window estimate into a power saving for a tall zero mode. -/
theorem eq25_tall_zero_mode_energy839 (X L : ℕ) (hL : 0 < L) (hLX : L ≤ X)
    (ε κ : ℝ) (ρ : ℂ) (hρ : ρ.re ≤ 1) (hγ : ρ.im ≠ 0)
    (hheight : |ρ.im| ≤ (⌊(X : ℝ) ^ (1 - ε)⌋₊ : ℝ) + 1)
    (hprod : (X : ℝ) ^ (1 + κ) ≤ (L : ℝ) * |ρ.im|)
    {δ : ℝ} (hδ : 0 ≤ δ) (hwidth : δ ≤ 1 / (2 * (L : ℝ))) :
    (∫ η in -δ..δ, ‖eq25ZeroMode836 X ε ρ η‖ ^ 2) ≤
      48 * π ^ 4 * (X : ℝ) ^ (1 - 2 * κ) := by
  let a := ⌊(X : ℝ) ^ (1 - ε)⌋₊ + 1
  let v (m : ℕ) : ℂ := if a ≤ m then (m : ℂ) ^ (ρ - 1) else 0
  have ha : 1 ≤ a := by dsimp [a]; omega
  have hX : 0 < (X : ℝ) := by exact_mod_cast hL.trans_le hLX
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hL0 : 0 < (L : ℝ) := by exact_mod_cast hL
  have hγ0 : 0 < |ρ.im| := abs_pos.mpr hγ
  have hwin (m : ℕ) :
      ‖LeanLab.PNTPort.Gallagher.win v (X + 1) L m‖ ≤ 8 * π * X / |ρ.im| := by
    let p := max a (m + 1 - L)
    let q := min X m
    have hset : ((range (X + 1)).filter fun n => n ≤ m ∧ m < n + L).filter (fun n => a ≤ n) =
        Icc p q := by
      ext n
      simp only [mem_filter, mem_range, mem_Icc, p, q, max_le_iff, le_min_iff]
      omega
    have hp : 1 ≤ p := ha.trans (le_max_left _ _)
    have hq : (q : ℝ) ≤ X := by exact_mod_cast min_le_left X m
    have hpγ : |ρ.im| ≤ p := by
      have haγ : |ρ.im| ≤ (a : ℝ) := by simpa [a] using hheight
      exact haγ.trans (by exact_mod_cast le_max_left a (m + 1 - L))
    unfold LeanLab.PNTPort.Gallagher.win v
    rw [← sum_filter, hset]
    by_cases hpq : p ≤ q
    · refine (eq25_cpow_mode_window839 hp hpq ρ hρ hγ hpγ).trans ?_
      have hw : (p : ℝ) ^ (ρ.re - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp) (sub_nonpos.mpr hρ)
      apply div_le_div_of_nonneg_right _ hγ0.le
      calc
        _ ≤ (4 * π * ((q : ℝ) + 1)) * 1 :=
          mul_le_mul_of_nonneg_left hw (by positivity [Real.pi_pos])
        _ ≤ _ := by
          nlinarith only [mul_le_mul_of_nonneg_left (show (q : ℝ) + 1 ≤ 2 * X by linarith)
            Real.pi_pos.le]
    · rw [Icc_eq_empty_of_lt (lt_of_not_ge hpq), sum_empty, norm_zero]
      positivity [Real.pi_pos]
  have he (η : ℝ) : e η = LeanLab.PNTPort.LargeSieve.e η := by
    unfold e LeanLab.PNTPort.LargeSieve.e
    congr 1
    push_cast
    ring
  have hm (η : ℝ) : eq25ZeroMode836 X ε ρ η =
      ∑ m ∈ range (X + 1), v m * LeanLab.PNTPort.LargeSieve.e (m * η) := by
    have hset : Ico a (X + 1) = (range (X + 1)).filter (fun m => a ≤ m) := by
      ext m
      simp [and_comm]
    unfold eq25ZeroMode836
    change (∑ m ∈ Ico a (X + 1), _) = _
    rw [hset, sum_filter]
    apply sum_congr rfl
    intro m _
    rw [he]
    dsimp [v]
    split_ifs <;> simp
  have hcont : Continuous (eq25ZeroMode836 X ε ρ) := by unfold eq25ZeroMode836 e; fun_prop
  have hE : (∫ η in -δ..δ, ‖eq25ZeroMode836 X ε ρ η‖ ^ 2) ≤
      (π / (2 * (L : ℝ))) ^ 2 *
        ∑ m ∈ range (X + 1 + L), ‖LeanLab.PNTPort.Gallagher.win v (X + 1) L m‖ ^ 2 := by
    calc
      _ ≤ ∫ η in -(1 / (2 * (L : ℝ)))..(1 / (2 * (L : ℝ))), ‖eq25ZeroMode836 X ε ρ η‖ ^ 2 :=
        intervalIntegral.integral_mono_interval (neg_le_neg hwidth) (by linarith) hwidth
          (Filter.Eventually.of_forall fun _ => sq_nonneg _) ((hcont.norm.pow 2).intervalIntegrable _ _)
      _ ≤ _ := by simpa only [hm] using LeanLab.PNTPort.Gallagher.gallagher v (X + 1) L hL
  have hLXR : (L : ℝ) ≤ X := by exact_mod_cast hLX
  have hlen : ((X + 1 + L : ℕ) : ℝ) ≤ 3 * X := by push_cast; linarith
  have hsq : ((X : ℝ) ^ (1 + κ)) ^ (2 : ℕ) ≤ ((L : ℝ) * |ρ.im|) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hprod 2
  have hsaving : (X : ℝ) ^ (3 : ℕ) / ((L : ℝ) * |ρ.im|) ^ 2 ≤ X ^ (1 - 2 * κ) := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq).trans_eq ?_
    rw [← Real.rpow_mul_natCast hX.le, ← Real.rpow_natCast, ← Real.rpow_sub hX]
    congr 1
    push_cast
    ring
  calc
    _ ≤ _ := hE
    _ ≤ (π / (2 * (L : ℝ))) ^ 2 *
        ∑ m ∈ range (X + 1 + L), (8 * π * X / |ρ.im|) ^ 2 := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun m _ => ?_) (sq_nonneg _)
      exact pow_le_pow_left₀ (norm_nonneg _) (hwin m) 2
    _ ≤ (π / (2 * (L : ℝ))) ^ 2 * ((3 * (X : ℝ)) * (8 * π * X / |ρ.im|) ^ 2) := by
      rw [sum_const, card_range, nsmul_eq_mul]
      gcongr
    _ = 48 * π ^ 4 * ((X : ℝ) ^ (3 : ℕ) / ((L : ℝ) * |ρ.im|) ^ 2) := by
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsaving (by positivity)

end LeanLab.LPZ2007

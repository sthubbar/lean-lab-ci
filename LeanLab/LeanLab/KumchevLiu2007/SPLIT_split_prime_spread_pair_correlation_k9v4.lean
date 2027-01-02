/-
Split of the spread prime root pair correlation statement into three leaves.
The spread root pair sum is partitioned by the size of the root gap at the
one quarter power and the one third power of the window, and each regime
satisfies the same bound with its own constant. The assembly adds the three
constants and takes the minimum of the three saving exponents.
-/
import LeanLab.KumchevLiu2007.SPLIT_prime_root_correlation

namespace LeanLab.KumchevLiu2007.Recut932

open MeasureTheory Real Task556a Task556d
open scoped BigOperators Classical
attribute [local instance] Classical.propDecidable
noncomputable section

private theorem card_close_le_z7w4 (R : Finset ℕ) (T : ℝ) (hT : 1 ≤ T) (m : ℕ) :
    (R.filter (fun r : ℕ => |(m : ℝ) - (r : ℝ)| ≤ T)).card ≤ 2 * Nat.ceil T + 1 := by
  classical
  have hCT : T ≤ (Nat.ceil T : ℝ) := Nat.le_ceil T
  have hsub : R.filter (fun r : ℕ => |(m : ℝ) - (r : ℝ)| ≤ T) ⊆
      Finset.Icc (m - Nat.ceil T) (m + Nat.ceil T) := by
    intro r hr
    have habs : |(m : ℝ) - (r : ℝ)| ≤ T := (Finset.mem_filter.mp hr).2
    have h1 : (m : ℤ) - (r : ℤ) ≤ (Nat.ceil T : ℤ) := by
      have hle : (m : ℝ) - (r : ℝ) ≤ (Nat.ceil T : ℝ) :=
        ((abs_le.mp habs).2).trans hCT
      exact_mod_cast hle
    have h2 : (r : ℤ) - (m : ℤ) ≤ (Nat.ceil T : ℤ) := by
      have hle : (r : ℝ) - (m : ℝ) ≤ T := by
        have := (abs_le.mp habs).1
        linarith
      have hle2 : (r : ℝ) - (m : ℝ) ≤ (Nat.ceil T : ℝ) := hle.trans hCT
      exact_mod_cast hle2
    simp only [Finset.mem_Icc]
    omega
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  omega

private theorem card_close_le_five_mul_z7w4 (R : Finset ℕ) (T : ℝ) (hT : 1 ≤ T) (m : ℕ) :
    ((R.filter (fun r : ℕ => |(m : ℝ) - (r : ℝ)| ≤ T)).card : ℝ) ≤ 5 * T := by
  have h := card_close_le_z7w4 R T hT m
  have hcast : ((R.filter (fun r : ℕ => |(m : ℝ) - (r : ℝ)| ≤ T)).card : ℝ) ≤
      ((2 * Nat.ceil T + 1 : ℕ) : ℝ) := by exact_mod_cast h
  have hceil : (Nat.ceil T : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith)
  have hcast' : ((2 * Nat.ceil T + 1 : ℕ) : ℝ) = 2 * (Nat.ceil T : ℝ) + 1 := by
    push_cast
    ring
  rw [hcast'] at hcast
  nlinarith

private theorem sum_pair_close_le_z7w4 (R : Finset ℕ) (T : ℝ) (hT : 1 ≤ T)
    (A : ℕ → ℝ) (hA : ∀ m, 0 ≤ A m) :
    (∑ m ∈ R, ∑ r ∈ R,
        if m ≠ r ∧ |(m : ℝ) - (r : ℝ)| ≤ T then A m else 0) ≤
      5 * T * ∑ m ∈ R, A m := by
  classical
  have hterm : ∀ m ∈ R,
      (∑ r ∈ R, if m ≠ r ∧ |(m : ℝ) - (r : ℝ)| ≤ T then A m else 0)
        ≤ 5 * T * A m := by
    intro m hm
    let Q := R.filter (fun r : ℕ => m ≠ r ∧ |(m : ℝ) - (r : ℝ)| ≤ T)
    let Q0 := R.filter (fun r : ℕ => |(m : ℝ) - (r : ℝ)| ≤ T)
    have hsub : Q ⊆ Q0 := by
      intro r hr
      have hr' := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨hr'.1, hr'.2.2⟩
    have hcardQ : (Q.card : ℝ) ≤ 5 * T :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
        (card_close_le_five_mul_z7w4 R T hT m)
    have hsum : (∑ r ∈ R, if m ≠ r ∧ |(m : ℝ) - (r : ℝ)| ≤ T then A m else 0)
        = (Q.card : ℝ) * A m := by
      rw [← Finset.sum_filter]
      change (∑ r ∈ Q, A m) = (Q.card : ℝ) * A m
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    exact mul_le_mul_of_nonneg_right hcardQ (hA m)
  calc
    (∑ m ∈ R, ∑ r ∈ R,
        if m ≠ r ∧ |(m : ℝ) - (r : ℝ)| ≤ T then A m else 0)
        ≤ ∑ m ∈ R, 5 * T * A m := Finset.sum_le_sum hterm
    _ = 5 * T * ∑ m ∈ R, A m := by rw [Finset.mul_sum]

private theorem interval_fourier_norm_le_z7w4 (a b : ℝ) (h : ℤ) (hh : h ≠ 0) :
    ‖∫ x in a..b, fourier h (x : AddCircle (1 : ℝ))‖ ≤ 1 / (π * |(h : ℝ)|) := by
  have hpi := Real.pi_pos
  have hc : (2 * π * Complex.I * (h : ℂ) : ℂ) ≠ 0 := by
    have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh
    have hpiC : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [hpiC, hhC, Complex.I_ne_zero]
  have hfun : (fun x : ℝ => fourier h (x : AddCircle (1 : ℝ))) =
      fun x : ℝ => Complex.exp ((2 * π * Complex.I * (h : ℂ)) * (x : ℂ)) := by
    funext x
    rw [fourier_coe_apply]
    congr 1
    push_cast
    ring
  rw [hfun, integral_exp_mul_complex hc]
  have hexp (z : ℝ) :
      ‖Complex.exp ((2 * π * Complex.I * (h : ℂ)) * (z : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : ((2 * π * Complex.I * (h : ℂ)) * (z : ℂ)).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre, Real.exp_zero]
  have hc_norm : ‖(2 * π * Complex.I * (h : ℂ) : ℂ)‖ = 2 * π * |(h : ℝ)| := by
    rw [show (2 * π * Complex.I * (h : ℂ) : ℂ) = ((2 * π : ℝ) : ℂ) * Complex.I * (h : ℂ) by
      push_cast; ring]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Complex.norm_intCast]
    rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * π)]
  rw [norm_div]
  have hnum : ‖Complex.exp ((2 * π * Complex.I * (h : ℂ)) * (b : ℂ)) -
      Complex.exp ((2 * π * Complex.I * (h : ℂ)) * (a : ℂ))‖ ≤ 2 := by
    calc _ ≤ ‖Complex.exp ((2 * π * Complex.I * (h : ℂ)) * (b : ℂ))‖ +
          ‖Complex.exp ((2 * π * Complex.I * (h : ℂ)) * (a : ℂ))‖ := norm_sub_le _ _
      _ = 2 := by rw [hexp b, hexp a]; norm_num
  rw [hc_norm]
  have hden : 0 < 2 * π * |(h : ℝ)| := by positivity
  calc ‖_‖ / (2 * π * |(h : ℝ)|) ≤ 2 / (2 * π * |(h : ℝ)|) :=
        div_le_div_of_nonneg_right hnum hden.le
    _ = 1 / (π * |(h : ℝ)|) := by field_simp [hden.ne']


private theorem Ioc_zero_one_inter_Icc_ae_eq_z7w4 (c d : ℝ) :
    (Set.Ioc (0 : ℝ) 1 ∩ Set.Icc c d) =ᵐ[volume] Set.Ioc (max 0 c) (min 1 d) := by
  rw [MeasureTheory.ae_eq_set]
  constructor
  · apply measure_mono_null (t := {max 0 c}) ?_ (measure_singleton (max 0 c))
    intro x hx
    rw [Set.mem_sdiff] at hx
    obtain ⟨hxL, hxR⟩ := hx
    rw [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc] at hxL
    obtain ⟨⟨hx0, hx1⟩, hxc, hxd⟩ := hxL
    rw [Set.mem_Ioc] at hxR
    have hle : max 0 c ≤ x := max_le hx0.le hxc
    have hlemin : x ≤ min 1 d := le_min hx1 hxd
    have hxm : x = max 0 c := by
      by_contra hne
      have hlt : max 0 c < x := lt_of_le_of_ne hle (Ne.symm hne)
      exact hxR ⟨hlt, hlemin⟩
    simpa [Set.mem_singleton_iff] using hxm
  · apply measure_mono_null (t := (∅ : Set ℝ)) ?_ (by simp)
    intro x hx
    rw [Set.mem_sdiff] at hx
    obtain ⟨hxR, hxnot⟩ := hx
    rw [Set.mem_Ioc] at hxR
    obtain ⟨hlt, hlemin⟩ := hxR
    have hx0 : (0 : ℝ) < x := lt_of_le_of_lt (le_max_left 0 c) hlt
    have hx1 : x ≤ 1 := le_trans hlemin (min_le_left 1 d)
    have hxc : c ≤ x := le_trans (le_max_right 0 c) hlt.le
    have hxd : x ≤ d := le_trans hlemin (min_le_right 1 d)
    exact hxnot ⟨⟨hx0, hx1⟩, hxc, hxd⟩

private theorem setIntegral_Ioc_fourier_norm_le_z7w4 (l u : ℝ) (h : ℤ) (hh : h ≠ 0) :
    ‖∫ x in Set.Ioc l u, fourier h (x : AddCircle (1 : ℝ))‖ ≤ 1 / (π * |(h : ℝ)|) := by
  have hbound_nonneg : 0 ≤ 1 / (π * |(h : ℝ)|) := by positivity
  rcases lt_or_ge l u with hlu | hul
  · rw [← intervalIntegral.integral_of_le hlu.le]
    exact interval_fourier_norm_le_z7w4 l u h hh
  · have hempty : Set.Ioc l u = ∅ := by
      rw [Set.Ioc_eq_empty_iff]
      exact not_lt.mpr hul
    rw [hempty, setIntegral_empty, norm_zero]
    exact hbound_nonneg

private theorem setIntegral_Ioc0_inter_Icc_fourier_norm_le_z7w4 (c d : ℝ) (h : ℤ) (hh : h ≠ 0) :
    ‖∫ x in Set.Ioc (0 : ℝ) 1 ∩ Set.Icc c d, fourier h (x : AddCircle (1 : ℝ))‖ ≤
      1 / (π * |(h : ℝ)|) := by
  rw [setIntegral_congr_set (Ioc_zero_one_inter_Icc_ae_eq_z7w4 c d)]
  exact setIntegral_Ioc_fourier_norm_le_z7w4 (max 0 c) (min 1 d) h hh


private theorem majorArcs_eq_iUnion_reduced_z7w4
    (H P : ℝ) (hP1 : 1 ≤ P) (hH : 0 < H) (hsmall : 2 * P * (P / H) < 1) :
    Set.Ioc (0 : ℝ) 1 ∩ majorArcs H P =
      ⋃ v ∈ ((Finset.Icc 1 ⌊P⌋₊).product (Finset.range (⌊P⌋₊ + 1))).filter
          (fun v : ℕ × ℕ => v.2 ≤ v.1 ∧ Nat.Coprime v.2 v.1),
        (Set.Ioc (0 : ℝ) 1 ∩
          Set.Icc (((v.2 : ℝ) - P / H) / (v.1 : ℝ)) (((v.2 : ℝ) + P / H) / (v.1 : ℝ))) := by
  classical
  have hP0 : 0 < P := by linarith
  have hδ1 : P / H < 1 := by
    have hδ0 : 0 < P / H := div_pos hP0 hH
    have hlt : P / H < 1 / (2 * P) := by
      rw [lt_div_iff₀ (by positivity)]
      calc (P / H) * (2 * P) = 2 * P * (P / H) := by ring
        _ < 1 := hsmall
    have hge : (1 : ℝ) ≤ 2 * P := by linarith
    have hle : (1 : ℝ) / (2 * P) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact hge
    linarith
  ext α
  constructor
  · rintro ⟨hα, q, hq1, hqP, a, hcop, habs⟩
    rw [inv_div] at habs
    obtain ⟨hα0, hα1⟩ := hα
    have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hqαpos : 0 < (q : ℝ) * α := mul_pos hq0 hα0
    have hqαle : (q : ℝ) * α ≤ (q : ℝ) := by nlinarith
    have hab := abs_le.mp habs
    have ha0' : (-1 : ℝ) < (a : ℝ) := by
      have : (a : ℝ) ≥ (q : ℝ) * α - P / H := by linarith [hab.2]
      linarith
    have haq' : (a : ℝ) < (q : ℝ) + 1 := by
      have : (a : ℝ) ≤ (q : ℝ) * α + P / H := by linarith [hab.1]
      linarith
    have ha0i : (-1 : ℤ) < a := by exact_mod_cast ha0'
    have haqi : a < (q : ℤ) + 1 := by exact_mod_cast haq'
    lift a to ℕ using (by omega : 0 ≤ a)
    have hqfl : q ≤ ⌊P⌋₊ := Nat.le_floor hqP
    have haq : a ≤ q := by exact_mod_cast (by omega : (a : ℤ) ≤ (q : ℤ))
    have hg := Int.isCoprime_iff_gcd_eq_one.mp hcop
    have hcopN : Nat.Coprime a q := by simpa [Int.gcd_natCast_natCast] using hg
    have habs' : |(q : ℝ) * α - (a : ℝ)| ≤ P / H := by
      simpa using habs
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨(q, a), ?_, ⟨hα0, hα1⟩, ?_⟩
    · have hmem : (q, a) ∈ ((Finset.Icc 1 ⌊P⌋₊).product (Finset.range (⌊P⌋₊ + 1))).filter
          (fun v : ℕ × ℕ => v.2 ≤ v.1 ∧ Nat.Coprime v.2 v.1) := by
        refine Finset.mem_filter.mpr ⟨?_, haq, hcopN⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, hqfl⟩,
          Finset.mem_range.mpr (by omega)⟩
      simpa using hmem
    · simp only [Prod.fst, Prod.snd]
      constructor
      · rw [div_le_iff₀ hq0, mul_comm α (q : ℝ)]
        have := (abs_le.mp habs').1
        linarith
      · rw [le_div_iff₀ hq0, mul_comm α (q : ℝ)]
        have := (abs_le.mp habs').2
        linarith
  · intro h
    simp only [Set.mem_iUnion, exists_prop] at h
    obtain ⟨v, hv, hα, hJ⟩ := h
    have hvG : v ∈ ((Finset.Icc 1 ⌊P⌋₊).product (Finset.range (⌊P⌋₊ + 1))).filter
        (fun v : ℕ × ℕ => v.2 ≤ v.1 ∧ Nat.Coprime v.2 v.1) := by simpa using hv
    obtain ⟨hvprod, haq, hcop⟩ := Finset.mem_filter.mp hvG
    obtain ⟨hqIcc, -⟩ := Finset.mem_product.mp hvprod
    obtain ⟨hq1, hqfl⟩ := Finset.mem_Icc.mp hqIcc
    rw [Set.mem_Ioc] at hα
    obtain ⟨hα0, hα1⟩ := hα
    rw [Set.mem_Icc] at hJ
    obtain ⟨hc, hd⟩ := hJ
    have hq0 : (0 : ℝ) < (v.1 : ℝ) := by exact_mod_cast hq1
    have hqP : ((v.1 : ℕ) : ℝ) ≤ P :=
      (Nat.cast_le.mpr hqfl).trans (Nat.floor_le hP0.le)
    have hb : ((v.2 : ℝ) - P / H) ≤ (v.1 : ℝ) * α ∧
        (v.1 : ℝ) * α ≤ (v.2 : ℝ) + P / H := by
      constructor
      · have := (div_le_iff₀ hq0).mp hc
        linarith
      · have := (le_div_iff₀ hq0).mp hd
        linarith
    have habs : |(v.1 : ℝ) * α - (v.2 : ℝ)| ≤ P / H := by
      rw [abs_le]
      constructor <;> linarith [hb.1, hb.2]
    have hcopI : IsCoprime (v.2 : ℤ) ((v.1 : ℕ) : ℤ) := by
      apply Int.isCoprime_iff_gcd_eq_one.mpr
      simpa [Int.gcd_natCast_natCast] using hcop
    refine ⟨⟨hα0, hα1⟩, v.1, hq1, hqP, (v.2 : ℤ), hcopI, ?_⟩
    rw [inv_div]
    simpa using habs


private theorem interval_mem_abs_le_z7w4 {q : ℕ} (hq : 0 < (q : ℝ)) {a : ℕ} {δ α : ℝ} :
    α ∈ Set.Icc (((a : ℝ) - δ) / (q : ℝ)) (((a : ℝ) + δ) / (q : ℝ)) ↔
      |(q : ℝ) * α - (a : ℝ)| ≤ δ := by
  rw [Set.mem_Icc, abs_le]
  constructor
  · rintro ⟨hc, hd⟩
    constructor
    · have := (div_le_iff₀ hq).mp hc
      rw [mul_comm α (q : ℝ)] at this
      linarith
    · have := (le_div_iff₀ hq).mp hd
      rw [mul_comm α (q : ℝ)] at this
      linarith
  · rintro ⟨hl, hu⟩
    constructor
    · rw [div_le_iff₀ hq, mul_comm α (q : ℝ)]
      linarith
    · rw [le_div_iff₀ hq, mul_comm α (q : ℝ)]
      linarith

private theorem reduced_intervals_unique_z7w4
    (H P : ℝ) (hP1 : 1 ≤ P) (hsmall : 2 * P * (P / H) < 1)
    {v w : ℕ × ℕ}
    (hv : v ∈ ((Finset.Icc 1 ⌊P⌋₊).product (Finset.range (⌊P⌋₊ + 1))).filter
        (fun v : ℕ × ℕ => v.2 ≤ v.1 ∧ Nat.Coprime v.2 v.1))
    (hw : w ∈ ((Finset.Icc 1 ⌊P⌋₊).product (Finset.range (⌊P⌋₊ + 1))).filter
        (fun v : ℕ × ℕ => v.2 ≤ v.1 ∧ Nat.Coprime v.2 v.1))
    {α : ℝ}
    (h1 : |(v.1 : ℝ) * α - (v.2 : ℝ)| ≤ P / H)
    (h2 : |(w.1 : ℝ) * α - (w.2 : ℝ)| ≤ P / H) : v = w := by
  classical
  have hP0 : 0 ≤ P := by linarith
  obtain ⟨hvprod, -, hvc⟩ := Finset.mem_filter.mp hv
  obtain ⟨hvIcc, -⟩ := Finset.mem_product.mp hvprod
  obtain ⟨hv1, hvP⟩ := Finset.mem_Icc.mp hvIcc
  obtain ⟨hwprod, -, hwc⟩ := Finset.mem_filter.mp hw
  obtain ⟨hwIcc, -⟩ := Finset.mem_product.mp hwprod
  obtain ⟨hw1, hwP⟩ := Finset.mem_Icc.mp hwIcc
  have hvP' : (v.1 : ℝ) ≤ P := (Nat.cast_le.mpr hvP).trans (Nat.floor_le hP0)
  have hwP' : (w.1 : ℝ) ≤ P := (Nat.cast_le.mpr hwP).trans (Nat.floor_le hP0)
  set d : ℤ := (w.2 : ℤ) * v.1 - (v.2 : ℤ) * w.1 with hd
  have hdr : (d : ℝ) = (w.1 : ℝ) * ((v.1 : ℝ) * α - (v.2 : ℝ)) -
      (v.1 : ℝ) * ((w.1 : ℝ) * α - (w.2 : ℝ)) := by
    rw [hd]; push_cast; ring
  have hdabs : |(d : ℝ)| < 1 := by
    rw [hdr]
    have e1 : |(w.1 : ℝ) * ((v.1 : ℝ) * α - (v.2 : ℝ))| ≤ P * (P / H) := by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul hwP' h1 (abs_nonneg _) (by linarith)
    have e2 : |(v.1 : ℝ) * ((w.1 : ℝ) * α - (w.2 : ℝ))| ≤ P * (P / H) := by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul hvP' h2 (abs_nonneg _) (by linarith)
    calc _ ≤ |(w.1 : ℝ) * ((v.1 : ℝ) * α - (v.2 : ℝ))| +
          |(v.1 : ℝ) * ((w.1 : ℝ) * α - (w.2 : ℝ))| := abs_sub _ _
      _ ≤ P * (P / H) + P * (P / H) := add_le_add e1 e2
      _ = 2 * P * (P / H) := by ring
      _ < 1 := hsmall
  have hd0 : d = 0 := by
    have : |d| < 1 := by exact_mod_cast (Int.cast_abs (R := ℝ) (a := d)) ▸ hdabs
    rw [abs_lt] at this; omega
  have heq : v.2 * w.1 = w.2 * v.1 := by
    have : (v.2 : ℤ) * w.1 = (w.2 : ℤ) * v.1 := by omega
    exact_mod_cast this
  have hd1 : v.1 ∣ w.1 := by
    have : v.1 ∣ v.2 * w.1 := ⟨w.2, by rw [heq, mul_comm]⟩
    exact (Nat.Coprime.symm hvc).dvd_of_dvd_mul_left this
  have hd2 : w.1 ∣ v.1 := by
    have : w.1 ∣ w.2 * v.1 := ⟨v.2, by rw [← heq, mul_comm]⟩
    exact (Nat.Coprime.symm hwc).dvd_of_dvd_mul_left this
  have hq : v.1 = w.1 := Nat.dvd_antisymm hd1 hd2
  have ha : v.2 = w.2 := by
    rw [hq] at heq
    exact Nat.eq_of_mul_eq_mul_right (by omega) heq
  exact Prod.ext hq ha

private theorem reduced_intervals_disjoint_z7w4
    (H P : ℝ) (hP1 : 1 ≤ P) (hsmall : 2 * P * (P / H) < 1)
    {v w : ℕ × ℕ}
    (hv : v ∈ ((Finset.Icc 1 ⌊P⌋₊).product (Finset.range (⌊P⌋₊ + 1))).filter
        (fun v : ℕ × ℕ => v.2 ≤ v.1 ∧ Nat.Coprime v.2 v.1))
    (hw : w ∈ ((Finset.Icc 1 ⌊P⌋₊).product (Finset.range (⌊P⌋₊ + 1))).filter
        (fun v : ℕ × ℕ => v.2 ≤ v.1 ∧ Nat.Coprime v.2 v.1))
    (hne : v ≠ w) :
    Disjoint
      (Set.Ioc (0 : ℝ) 1 ∩
        Set.Icc (((v.2 : ℝ) - P / H) / (v.1 : ℝ)) (((v.2 : ℝ) + P / H) / (v.1 : ℝ)))
      (Set.Ioc (0 : ℝ) 1 ∩
        Set.Icc (((w.2 : ℝ) - P / H) / (w.1 : ℝ)) (((w.2 : ℝ) + P / H) / (w.1 : ℝ))) := by
  classical
  rw [Set.disjoint_left]
  intro α hvα hwα
  have hv1 : 1 ≤ v.1 := by
    have h := (Finset.mem_product.mp (Finset.mem_filter.mp hv).1).1
    exact (Finset.mem_Icc.mp h).1
  have hw1 : 1 ≤ w.1 := by
    have h := (Finset.mem_product.mp (Finset.mem_filter.mp hw).1).1
    exact (Finset.mem_Icc.mp h).1
  have hvq : 0 < (v.1 : ℝ) := by exact_mod_cast hv1
  have hwq : 0 < (w.1 : ℝ) := by exact_mod_cast hw1
  have h1 : |(v.1 : ℝ) * α - (v.2 : ℝ)| ≤ P / H :=
    (interval_mem_abs_le_z7w4 (q := v.1) (a := v.2) (δ := P / H) hvq).mp hvα.2
  have h2 : |(w.1 : ℝ) * α - (w.2 : ℝ)| ≤ P / H :=
    (interval_mem_abs_le_z7w4 (q := w.1) (a := w.2) (δ := P / H) hwq).mp hwα.2
  exact hne (reduced_intervals_unique_z7w4 H P hP1 hsmall hv hw h1 h2)


private theorem major_fourier_integral_norm_le_z7w4
    (H P : ℝ) (hP1 : 1 ≤ P) (hH : 0 < H) (hsmall : 2 * P * (P / H) < 1)
    (h : ℤ) (hh : h ≠ 0) :
    ‖∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs H P,
        fourier h (α : AddCircle (1 : ℝ))‖ ≤
      ((⌊P⌋₊ : ℝ) * ((⌊P⌋₊ : ℝ) + 1)) / (π * |(h : ℝ)|) := by
  classical
  let G : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 ⌊P⌋₊).product (Finset.range (⌊P⌋₊ + 1))).filter
      (fun v : ℕ × ℕ => v.2 ≤ v.1 ∧ Nat.Coprime v.2 v.1)
  let S : ℕ × ℕ → Set ℝ := fun v =>
    Set.Ioc (0 : ℝ) 1 ∩
      Set.Icc (((v.2 : ℝ) - P / H) / (v.1 : ℝ)) (((v.2 : ℝ) + P / H) / (v.1 : ℝ))
  have hEq : Set.Ioc (0 : ℝ) 1 ∩ majorArcs H P = ⋃ v ∈ G, S v := by
    simpa [G, S] using majorArcs_eq_iUnion_reduced_z7w4 H P hP1 hH hsmall
  have hcardG : (G.card : ℝ) ≤ (⌊P⌋₊ : ℝ) * ((⌊P⌋₊ : ℝ) + 1) := by
    have h1 : G.card ≤
        ((Finset.Icc 1 ⌊P⌋₊).product (Finset.range (⌊P⌋₊ + 1))).card :=
      Finset.card_filter_le _ _
    have h1' : G.card ≤ ⌊P⌋₊ * (⌊P⌋₊ + 1) := by
      simpa [Finset.card_product, Nat.card_Icc, Finset.card_range] using h1
    exact_mod_cast h1'
  have hdisj : Set.Pairwise (↑G) (fun v w => Disjoint (S v) (S w)) := by
    intro v hv w hw hne
    have hvG : v ∈ G := by simpa using hv
    have hwG : w ∈ G := by simpa using hw
    simpa [S, G] using reduced_intervals_disjoint_z7w4 H P hP1 hsmall hvG hwG hne
  have hmeas : ∀ v ∈ G, MeasurableSet (S v) := fun v _ =>
    measurableSet_Ioc.inter measurableSet_Icc
  have hcont : Continuous (fun x : ℝ => fourier h (x : AddCircle (1 : ℝ))) :=
    (fourier h).continuous.comp (AddCircle.continuous_mk' 1)
  have hint : ∀ v ∈ G, IntegrableOn (fun x : ℝ => fourier h (x : AddCircle (1 : ℝ))) (S v) := by
    intro v hv
    have hbase : IntegrableOn (fun x : ℝ => fourier h (x : AddCircle (1 : ℝ)))
        (Set.Icc (((v.2 : ℝ) - P / H) / (v.1 : ℝ))
          (((v.2 : ℝ) + P / H) / (v.1 : ℝ))) :=
      hcont.integrableOn_Icc
    exact hbase.mono_set Set.inter_subset_right
  rw [hEq, MeasureTheory.integral_biUnion_finset G hmeas hdisj hint]
  calc
    ‖∑ v ∈ G, ∫ x in S v, fourier h (x : AddCircle (1 : ℝ))‖
        ≤ ∑ v ∈ G, ‖∫ x in S v, fourier h (x : AddCircle (1 : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ v ∈ G, 1 / (π * |(h : ℝ)|) := by
      refine Finset.sum_le_sum fun v hv => ?_
      exact setIntegral_Ioc0_inter_Icc_fourier_norm_le_z7w4
        (((v.2 : ℝ) - P / H) / (v.1 : ℝ))
        (((v.2 : ℝ) + P / H) / (v.1 : ℝ)) h hh
    _ = (G.card : ℝ) * (1 / (π * |(h : ℝ)|)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((⌊P⌋₊ : ℝ) * ((⌊P⌋₊ : ℝ) + 1)) * (1 / (π * |(h : ℝ)|)) :=
      mul_le_mul_of_nonneg_right hcardG (by positivity)
    _ = ((⌊P⌋₊ : ℝ) * ((⌊P⌋₊ : ℝ) + 1)) / (π * |(h : ℝ)|) := by ring


private theorem sum_one_div_Icc_le_log_z7w4 (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ)) ≤ 1 + Real.log (M : ℝ) := by
  have hq := harmonic_le_one_add_log M
  have hcast : ((harmonic M : ℚ) : ℝ) =
      ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [one_div]
  rwa [hcast] at hq

private theorem sum_inv_abs_int_le_z7w4 (T : Finset ℤ) (M : ℕ) (hM : 0 < M)
    (hT : ∀ h ∈ T, h ≠ 0 ∧ |h| ≤ (M : ℤ)) :
    (∑ h ∈ T, (1 : ℝ) / |(h : ℝ)|) ≤ 2 * (1 + Real.log (M : ℝ)) := by
  classical
  let g : ℤ → ℕ := fun h => Int.natAbs h
  have hsum : (∑ h ∈ T, (1 : ℝ) / |(h : ℝ)|) =
      ∑ n ∈ T.image g, ∑ h ∈ T.filter (fun h => g h = n), (1 : ℝ) / |(h : ℝ)| := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := T) (t := T.image g) (g := g)
      (fun h hh => Finset.mem_image_of_mem g hh) (fun h => (1 : ℝ) / |(h : ℝ)|)]
  have hsub : T.image g ⊆ Finset.Icc 1 M := by
    intro n hn
    obtain ⟨h, hhT, rfl⟩ := Finset.mem_image.mp hn
    rw [Finset.mem_Icc]
    constructor
    · exact Int.natAbs_pos.mpr (hT h hhT).1
    · have hle : (Int.natAbs h : ℤ) ≤ (M : ℤ) := by
        rw [← Int.abs_eq_natAbs h]
        exact (hT h hhT).2
      exact_mod_cast hle
  have hfib : ∀ n ∈ T.image g,
      (∑ h ∈ T.filter (fun h => g h = n), (1 : ℝ) / |(h : ℝ)|) ≤
        2 * (1 / (n : ℝ)) := by
    intro n hn
    have hnpos : 0 < n := by
      obtain ⟨h, hhT, rfl⟩ := Finset.mem_image.mp hn
      exact Int.natAbs_pos.mpr (hT h hhT).1
    let F := T.filter (fun h => g h = n)
    have hcard : (F.card : ℝ) ≤ 2 := by
      have hsubF : F ⊆ ({(n : ℤ), -((n : ℤ))} : Finset ℤ) := by
        intro h hh
        have hg : Int.natAbs h = n := (Finset.mem_filter.mp hh).2
        rcases Int.natAbs_eq h with h1 | h1
        · rw [hg] at h1; simp [h1]
        · rw [hg] at h1; simp [h1]
      have hc : F.card ≤ 2 :=
        (Finset.card_le_card hsubF).trans Finset.card_le_two
      exact_mod_cast hc
    have hterm : ∀ h ∈ F, (1 : ℝ) / |(h : ℝ)| = 1 / (n : ℝ) := by
      intro h hh
      have hg : Int.natAbs h = n := (Finset.mem_filter.mp hh).2
      have habsR : |(h : ℝ)| = (n : ℝ) := by
        have hcast := congrArg (fun z : ℤ => (z : ℝ)) (Int.abs_eq_natAbs h)
        simpa [Int.cast_abs, hg] using hcast
      rw [habsR]
    calc
      (∑ h ∈ F, (1 : ℝ) / |(h : ℝ)|) = ∑ h ∈ F, 1 / (n : ℝ) :=
        Finset.sum_congr rfl hterm
      _ = (F.card : ℝ) * (1 / (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
  rw [hsum]
  calc
    (∑ n ∈ T.image g, ∑ h ∈ T.filter (fun h => g h = n),
        (1 : ℝ) / |(h : ℝ)|)
        ≤ ∑ n ∈ T.image g, 2 * (1 / (n : ℝ)) := Finset.sum_le_sum hfib
    _ = 2 * ∑ n ∈ T.image g, (1 : ℝ) / (n : ℝ) := by rw [Finset.mul_sum]
    _ ≤ 2 * ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun n _ _ => by positivity)
    _ ≤ 2 * (1 + Real.log (M : ℝ)) := by
      refine mul_le_mul_of_nonneg_left (sum_one_div_Icc_le_log_z7w4 M) (by norm_num)


private theorem sum_inv_dist_le_log_z7w4 (S : Finset ℤ) (k : ℤ) (M : ℕ) (hM : 0 < M)
    (hbound : ∀ p ∈ S, p ≠ k → |p - k| ≤ (M : ℤ)) :
    (∑ p ∈ S, if p = k then (0 : ℝ) else 1 / |((p - k : ℤ) : ℝ)|) ≤
      2 * (1 + Real.log (M : ℝ)) := by
  classical
  let S' := S.filter (fun p => p ≠ k)
  let T := S'.image (fun p : ℤ => p - k)
  have hsplit : (∑ p ∈ S, if p = k then (0 : ℝ) else 1 / |((p - k : ℤ) : ℝ)|) =
      ∑ p ∈ S', (1 : ℝ) / |((p - k : ℤ) : ℝ)| := by
    have hL : (∑ p ∈ S, if p = k then (0 : ℝ) else 1 / |((p - k : ℤ) : ℝ)|) =
        ∑ p ∈ S, if p ≠ k then 1 / |((p - k : ℤ) : ℝ)| else 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h : p = k <;> simp [h]
    rw [hL, show S' = S.filter (fun p => p ≠ k) from rfl, ← Finset.sum_filter]
  have hT : (∑ p ∈ S', (1 : ℝ) / |((p - k : ℤ) : ℝ)|) =
      ∑ h ∈ T, (1 : ℝ) / |(h : ℝ)| := by
    change (∑ p ∈ S.filter (fun p => p ≠ k), (1 : ℝ) / |((p - k : ℤ) : ℝ)|) =
      ∑ h ∈ (S.filter (fun p => p ≠ k)).image (fun p : ℤ => p - k),
        (1 : ℝ) / |(h : ℝ)|
    rw [Finset.sum_image (fun p _ q _ hpq => by omega)]
  have hTsub : ∀ h ∈ T, h ≠ 0 ∧ |h| ≤ (M : ℤ) := by
    intro h hh
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hh
    have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
    have hpk : p ≠ k := (Finset.mem_filter.mp hp).2
    exact ⟨sub_ne_zero.mpr hpk, hbound p hpS hpk⟩
  calc
    (∑ p ∈ S, if p = k then (0 : ℝ) else 1 / |((p - k : ℤ) : ℝ)|)
        = ∑ h ∈ T, (1 : ℝ) / |(h : ℝ)| := hsplit.trans hT
    _ ≤ 2 * (1 + Real.log (M : ℝ)) := sum_inv_abs_int_le_z7w4 T M hM hTsub

private theorem setIntegral_Ioc_zero_one_fourier_eq_zero_z7w4 (h : ℤ) (hh : h ≠ 0) :
    (∫ x in Set.Ioc (0 : ℝ) 1, fourier h (x : AddCircle (1 : ℝ))) = 0 := by
  have hle : (0 : ℝ) ≤ 1 := by norm_num
  rw [← intervalIntegral.integral_of_le hle]
  have hpi := Real.pi_pos
  have hc : (2 * π * Complex.I * (h : ℂ) : ℂ) ≠ 0 := by
    have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh
    have hpiC : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [hpiC, hhC, Complex.I_ne_zero]
  have hfun : (fun x : ℝ => fourier h (x : AddCircle (1 : ℝ))) =
      fun x : ℝ => Complex.exp ((2 * π * Complex.I * (h : ℂ)) * (x : ℂ)) := by
    funext x
    rw [fourier_coe_apply]
    congr 1
    push_cast
    ring
  rw [hfun, integral_exp_mul_complex hc]
  have hexp : Complex.exp (2 * π * Complex.I * (h : ℂ)) = 1 := by
    rw [show 2 * π * Complex.I * (h : ℂ) = (h : ℂ) * (2 * π * Complex.I) by ring,
      Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  have hc1 : ((2 * π * Complex.I * (h : ℂ)) * ((1 : ℝ) : ℂ)) =
      (2 * π * Complex.I * (h : ℂ)) := by push_cast; ring
  have hc0 : ((2 * π * Complex.I * (h : ℂ)) * ((0 : ℝ) : ℂ)) = 0 := by push_cast; ring
  rw [hc1, hc0, hexp, Complex.exp_zero, sub_self, zero_div]

private theorem primeMinor_eq_sum_integrals_z7w4 (X Y H P : ℝ) (k : ℤ) :
    primeMinor X Y H P k =
      ∑ p ∈ (primeWindow X Y).filter Nat.Prime,
        ∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ,
          fourier ((p : ℤ) - k) (α : AddCircle (1 : ℝ)) := by
  classical
  unfold primeMinor primeSum
  have hcont (h : ℤ) : Continuous (fun α : ℝ => fourier h (α : AddCircle (1 : ℝ))) :=
    (fourier h).continuous.comp (AddCircle.continuous_mk' 1)
  have hterm (p : ℕ) : IntegrableOn
      (fun α : ℝ => fourier ((p : ℤ) - k) (α : AddCircle (1 : ℝ)))
      (Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ) :=
    (hcont _).integrableOn_Ioc.mono_set Set.inter_subset_left
  have hcongr : (fun α : ℝ => fourier (-k) (α : AddCircle (1 : ℝ)) *
        ∑ m ∈ (primeWindow X Y).filter Nat.Prime,
          fourier (m : ℤ) (α : AddCircle (1 : ℝ))) =
      fun α : ℝ => ∑ p ∈ (primeWindow X Y).filter Nat.Prime,
        fourier ((p : ℤ) - k) (α : AddCircle (1 : ℝ)) := by
    funext α
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_comm (fourier (-k) (α : AddCircle (1 : ℝ))) (fourier (p : ℤ) (α : AddCircle (1 : ℝ)))]
    rw [← fourier_add]
    congr 1
  rw [hcongr]
  exact integral_finsetSum _ (fun p _ => hterm p)


private theorem integral_minor_fourier_eq_neg_major_z7w4
    (H P : ℝ) (h : ℤ) (hh : h ≠ 0) :
    (∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ,
        fourier h (α : AddCircle (1 : ℝ))) =
      -(∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs H P,
        fourier h (α : AddCircle (1 : ℝ))) := by
  have hcont : Continuous (fun α : ℝ => fourier h (α : AddCircle (1 : ℝ))) :=
    (fourier h).continuous.comp (AddCircle.continuous_mk' 1)
  have hint : IntegrableOn (fun α : ℝ => fourier h (α : AddCircle (1 : ℝ)))
      (Set.Ioc (0 : ℝ) 1) := hcont.integrableOn_Ioc
  have hsplit := MeasureTheory.integral_inter_add_sdiff
    (s := Set.Ioc (0 : ℝ) 1) (t := majorArcs H P)
    (f := fun α : ℝ => fourier h (α : AddCircle (1 : ℝ)))
    (measurableSet_majorArcs H P) hint
  have hzero := setIntegral_Ioc_zero_one_fourier_eq_zero_z7w4 h hh
  have hsd : Set.Ioc (0 : ℝ) 1 \ majorArcs H P =
      Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ := by
    ext x
    simp [Set.diff_eq]
  rw [hsd] at hsplit
  have hsum : (∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs H P,
        fourier h (α : AddCircle (1 : ℝ))) +
      (∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ,
        fourier h (α : AddCircle (1 : ℝ))) = 0 := by
    rw [hsplit]
    exact hzero
  rw [eq_neg_iff_add_eq_zero, add_comm]
  exact hsum

private theorem primeMinor_norm_le_log_z7w4
    (X Y H P : ℝ) (k : ℤ)
    (hP1 : 1 ≤ P) (hH : 0 < H) (hsmall : 2 * P * (P / H) < 1)
    (hX10 : 10 ≤ X) (hk : |(k : ℝ)| ≤ 4 * X) :
    ‖primeMinor X Y H P k‖ ≤
      10 * (1 + Real.log X) *
        (1 + ((⌊P⌋₊ : ℝ) * ((⌊P⌋₊ : ℝ) + 1)) / π) := by
  classical
  rw [primeMinor_eq_sum_integrals_z7w4]
  let S : Finset ℤ := ((primeWindow X Y).filter Nat.Prime).image (fun p : ℕ => (p : ℤ))
  let A : ℝ := ((⌊P⌋₊ : ℝ) * ((⌊P⌋₊ : ℝ) + 1)) / π
  have hsum_image : (∑ p ∈ (primeWindow X Y).filter Nat.Prime,
        ∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ,
          fourier ((p : ℤ) - k) (α : AddCircle (1 : ℝ))) =
      ∑ p ∈ S, ∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ,
          fourier (p - k) (α : AddCircle (1 : ℝ)) := by
    change (∑ p ∈ (primeWindow X Y).filter Nat.Prime,
        ∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ,
          fourier ((p : ℤ) - k) (α : AddCircle (1 : ℝ))) =
      ∑ p ∈ ((primeWindow X Y).filter Nat.Prime).image (fun p : ℕ => (p : ℤ)),
        ∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ,
          fourier (p - k) (α : AddCircle (1 : ℝ))
    rw [Finset.sum_image (fun a _ b _ h => by exact_mod_cast h)]
  have hterm_bound : ∀ p ∈ S,
      ‖∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ,
          fourier (p - k) (α : AddCircle (1 : ℝ))‖ ≤
        if p = k then (1 : ℝ) else A / |((p - k : ℤ) : ℝ)| := by
    intro p hp
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp
    by_cases hpk : (m : ℤ) = k
    · rw [if_pos hpk]
      have hzero_sub : ((m : ℤ) - k) = 0 := sub_eq_zero.mpr hpk
      rw [hzero_sub]
      have hfin : volume (Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ) < ⊤ := by
        refine lt_of_le_of_lt (measure_mono Set.inter_subset_left) ?_
        simp
      have hreal : volume.real (Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ) ≤ 1 := by
        rw [measureReal_def]
        refine ENNReal.toReal_le_of_le_ofReal (by norm_num) ?_
        refine le_trans (measure_mono Set.inter_subset_left) ?_
        simp
      calc
        ‖∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ,
            fourier 0 (α : AddCircle (1 : ℝ))‖
            ≤ (1 : ℝ) * volume.real (Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ) := by
              apply norm_setIntegral_le_of_norm_le_const hfin
              intro α _
              simp [fourier_zero]
        _ = volume.real (Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ) := by ring
        _ ≤ 1 := hreal
    · rw [if_neg hpk]
      have hh : ((m : ℤ) - k) ≠ 0 := sub_ne_zero.mpr hpk
      rw [integral_minor_fourier_eq_neg_major_z7w4 H P ((m : ℤ) - k) hh, norm_neg]
      have hmaj := major_fourier_integral_norm_le_z7w4 H P hP1 hH hsmall ((m : ℤ) - k) hh
      simpa [A, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hmaj
  let M : ℕ := Nat.ceil (6 * X) + 1
  have hMpos : 0 < M := by omega
  have hboundM : ∀ p ∈ S, p ≠ k → |p - k| ≤ (M : ℤ) := by
    intro p hp hpk
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp
    have hmwin : m ∈ primeWindow X Y := (Finset.mem_filter.mp hm).1
    have hmlt : (m : ℝ) < X := (Finset.mem_filter.mp hmwin).2.2
    have hrealbound : |((((m : ℤ) - k : ℤ)) : ℝ)| ≤ 6 * X := by
      have hcast : ((((m : ℤ) - k : ℤ)) : ℝ) = (m : ℝ) - (k : ℝ) := by
        push_cast; ring
      rw [hcast]
      calc
        |(m : ℝ) - (k : ℝ)| ≤ |(m : ℝ)| + |(k : ℝ)| := abs_sub _ _
        _ = (m : ℝ) + |(k : ℝ)| := by rw [abs_of_nonneg (Nat.cast_nonneg m)]
        _ ≤ X + 4 * X := by linarith
        _ = 5 * X := by ring
        _ ≤ 6 * X := by nlinarith [show (0 : ℝ) ≤ X by linarith]
    have hMreal : (6 * X : ℝ) ≤ (M : ℝ) := by
      have hceil : (6 * X : ℝ) ≤ (Nat.ceil (6 * X) : ℝ) := Nat.le_ceil (6 * X)
      have hle : (Nat.ceil (6 * X) : ℝ) ≤ (M : ℝ) := by
        dsimp [M]
        push_cast
        exact le_add_of_nonneg_right (by norm_num)
      linarith
    have hrealM : |((((m : ℤ) - k : ℤ)) : ℝ)| ≤ (M : ℝ) :=
      hrealbound.trans hMreal
    have hcastM : ((|((m : ℤ) - k : ℤ)| : ℤ) : ℝ) ≤ (M : ℝ) := by
      rw [Int.cast_abs]
      exact hrealM
    exact_mod_cast hcastM
  have hHsum := sum_inv_dist_le_log_z7w4 S k M hMpos hboundM
  have hlogM : Real.log (M : ℝ) ≤ 2 * Real.log X := by
    have hMle : (M : ℝ) ≤ X ^ 2 := by
      have hceil_lt : (Nat.ceil (6 * X) : ℝ) < 6 * X + 1 :=
        Nat.ceil_lt_add_one (by linarith)
      have hMcast : (M : ℝ) = (Nat.ceil (6 * X) : ℝ) + 1 := by
        dsimp [M]; push_cast; ring
      have hX2 : (6 * X + 2 : ℝ) ≤ X ^ 2 := by nlinarith
      linarith
    have hlogle := Real.log_le_log (by positivity : 0 < (M : ℝ)) hMle
    have hX2log : Real.log (X ^ 2) = 2 * Real.log X := by
      rw [Real.log_pow]
      norm_num
    linarith
  have hHsum' : (∑ p ∈ S, if p = k then (0 : ℝ) else 1 / |((p - k : ℤ) : ℝ)|) ≤
      4 * (1 + Real.log X) := by
    calc
      _ ≤ 2 * (1 + Real.log (M : ℝ)) := hHsum
      _ ≤ 2 * (1 + 2 * Real.log X) := by linarith
      _ ≤ 4 * (1 + Real.log X) := by linarith
  have hind : (∑ p ∈ S, if p = k then (1 : ℝ) else 0) ≤ 1 := by
    rw [← Finset.sum_filter]
    change (∑ p ∈ S.filter (fun p => p = k), (1 : ℝ)) ≤ 1
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : S.filter (fun p => p = k) ⊆ ({k} : Finset ℤ) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_singleton] at hp ⊢
      exact hp.2
    have hc : (S.filter (fun p => p = k)).card ≤ 1 := by
      have := Finset.card_le_card hsub
      simpa using this
    exact_mod_cast hc
  have hA0 : 0 ≤ A := by positivity
  have hlogX0 : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hstep1 : ‖∑ p ∈ S, ∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ,
        fourier (p - k) (α : AddCircle (1 : ℝ))‖ ≤
      (∑ p ∈ S, if p = k then (1 : ℝ) else 0) +
        A * (∑ p ∈ S, if p = k then (0 : ℝ) else 1 / |((p - k : ℤ) : ℝ)|) := by
    calc
      ‖∑ p ∈ S, ∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ,
          fourier (p - k) (α : AddCircle (1 : ℝ))‖
          ≤ ∑ p ∈ S, ‖∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ,
              fourier (p - k) (α : AddCircle (1 : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ S, (if p = k then (1 : ℝ) else A / |((p - k : ℤ) : ℝ)|) :=
        Finset.sum_le_sum fun p hp => hterm_bound p hp
      _ = (∑ p ∈ S, if p = k then (1 : ℝ) else 0) +
          A * (∑ p ∈ S, if p = k then (0 : ℝ) else 1 / |((p - k : ℤ) : ℝ)|) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hpk : p = k
        · simp [hpk]
        · simp [hpk, div_eq_mul_inv]
  calc
    ‖∑ p ∈ (primeWindow X Y).filter Nat.Prime,
        ∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ,
          fourier ((p : ℤ) - k) (α : AddCircle (1 : ℝ))‖
        = ‖∑ p ∈ S, ∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ,
            fourier (p - k) (α : AddCircle (1 : ℝ))‖ := by rw [hsum_image]
    _ ≤ (∑ p ∈ S, if p = k then (1 : ℝ) else 0) +
        A * (∑ p ∈ S, if p = k then (0 : ℝ) else 1 / |((p - k : ℤ) : ℝ)|) := hstep1
    _ ≤ 1 + A * (4 * (1 + Real.log X)) := by
      nlinarith [hind, hHsum', hA0]
    _ ≤ 10 * (1 + Real.log X) * (1 + A) := by
      nlinarith [hA0, hlogX0]


private theorem intervalNumbers_card_le_z7w4 {X H : ℝ} (hX : 0 ≤ X) (hH : 1 ≤ H) :
    ((intervalNumbers X H).card : ℝ) ≤ 2 * H := by
  classical
  have hset : intervalNumbers X H = Finset.Ioc ⌊X⌋₊ ⌊X + H⌋₊ := by
    ext n
    rw [intervalNumbers]
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨hnrange, hnX⟩
      have hnle : n ≤ ⌊X + H⌋₊ := by omega
      have hgt : ⌊X⌋₊ < n := by
        by_contra h
        have hnlefloor : n ≤ ⌊X⌋₊ := by omega
        have hcast : (n : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast hnlefloor
        have hfloor := Nat.floor_le hX
        linarith
      exact ⟨hgt, hnle⟩
    · rintro ⟨hgt, hnle⟩
      refine ⟨by omega, ?_⟩
      have hlt : (⌊X⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hgt
      have hfloor : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
      linarith
  rw [hset, Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith : X ≤ X + H))]
  have hu := Nat.floor_le (by linarith : 0 ≤ X + H)
  have hl := Nat.sub_one_lt_floor X
  linarith

private theorem roots_card_le_z7w4 (Y P : ℝ) (hY : 1 ≤ Y) :
    (((roughRoots Y P).filter Nat.Prime).card : ℝ) ≤ 2 * Real.sqrt Y := by
  classical
  have hsub : (roughRoots Y P).filter Nat.Prime ⊆ squareWindow Y := by
    intro m hm
    have h1 := (Finset.mem_filter.mp hm).1
    rw [roughRoots] at h1
    exact (Finset.mem_filter.mp h1).1
  have hcard1 : ((roughRoots Y P).filter Nat.Prime).card ≤ (squareWindow Y).card :=
    Finset.card_le_card hsub
  have hcard2 : (squareWindow Y).card ≤ ⌊Real.sqrt Y⌋₊ + 1 := by
    have hsub2 : squareWindow Y ⊆ Finset.range (⌊Real.sqrt Y⌋₊ + 1) := by
      intro m hm
      exact (Finset.mem_filter.mp hm).1
    have := Finset.card_le_card hsub2
    simpa [Finset.card_range] using this
  have hcard3 : ((roughRoots Y P).filter Nat.Prime).card ≤ ⌊Real.sqrt Y⌋₊ + 1 :=
    hcard1.trans hcard2
  have hcast : (((roughRoots Y P).filter Nat.Prime).card : ℝ) ≤
      (⌊Real.sqrt Y⌋₊ : ℝ) + 1 := by exact_mod_cast hcard3
  have hfloor := Nat.floor_le (Real.sqrt_nonneg Y)
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt Y := Real.one_le_sqrt.mpr hY
  linarith

private theorem pair_middle_le_z7w4 (s R : Finset ℕ) (c : ℕ → ℕ → ℂ) (T L : ℝ)
    (hT : 1 ≤ T) (hL : 0 ≤ L)
    (hpoint : ∀ n ∈ s, ∀ m ∈ R, ‖c n m‖ ≤ L) :
    (∑ m ∈ R, ∑ r ∈ R.erase m,
      (if |(m : ℝ) - (r : ℝ)| ≤ T then
        ∑ n ∈ s, ‖c n m‖ * ‖c n r‖ else 0))
      ≤ (R.card : ℝ) * (5 * T) * ((s.card : ℝ) * L ^ 2) := by
  classical
  let Aconst : ℝ := (s.card : ℝ) * L ^ 2
  have hA0 : 0 ≤ Aconst := by positivity
  have hinner : ∀ m ∈ R,
      (∑ r ∈ R.erase m,
        (if |(m : ℝ) - (r : ℝ)| ≤ T then
          ∑ n ∈ s, ‖c n m‖ * ‖c n r‖ else 0))
      ≤ (5 * T) * Aconst := by
    intro m hm
    have hterm : ∀ r ∈ R.erase m,
        (if |(m : ℝ) - (r : ℝ)| ≤ T then
          ∑ n ∈ s, ‖c n m‖ * ‖c n r‖ else 0) ≤
        if |(m : ℝ) - (r : ℝ)| ≤ T then Aconst else 0 := by
      intro r hr
      by_cases hcond : |(m : ℝ) - (r : ℝ)| ≤ T
      · rw [if_pos hcond, if_pos hcond]
        have hrR : r ∈ R := (Finset.mem_erase.mp hr).2
        calc
          (∑ n ∈ s, ‖c n m‖ * ‖c n r‖) ≤ ∑ n ∈ s, L ^ 2 := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hm' := hpoint n hn m hm
            have hr' := hpoint n hn r hrR
            calc ‖c n m‖ * ‖c n r‖ ≤ L * L :=
                  mul_le_mul hm' hr' (norm_nonneg _) hL
              _ = L ^ 2 := by ring
          _ = Aconst := by
            rw [Finset.sum_const, nsmul_eq_mul]
      · rw [if_neg hcond, if_neg hcond]
    calc
      (∑ r ∈ R.erase m,
          (if |(m : ℝ) - (r : ℝ)| ≤ T then
            ∑ n ∈ s, ‖c n m‖ * ‖c n r‖ else 0))
          ≤ ∑ r ∈ R.erase m, (if |(m : ℝ) - (r : ℝ)| ≤ T then Aconst else 0) :=
            Finset.sum_le_sum hterm
      _ = Aconst * (((R.erase m).filter (fun r : ℕ => |(m : ℝ) - (r : ℝ)| ≤ T)).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ Aconst * (5 * T) := by
        have hsub : (R.erase m).filter (fun r : ℕ => |(m : ℝ) - (r : ℝ)| ≤ T) ⊆
            R.filter (fun r : ℕ => |(m : ℝ) - (r : ℝ)| ≤ T) := by
          intro r hr
          have h1 := Finset.mem_filter.mp hr
          have hmem := h1.1
          have hcond := h1.2
          exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hmem).2, hcond⟩
        have hle1 : (((R.erase m).filter (fun r : ℕ => |(m : ℝ) - (r : ℝ)| ≤ T)).card : ℝ) ≤
            ((R.filter (fun r : ℕ => |(m : ℝ) - (r : ℝ)| ≤ T)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        have hle2 : ((R.filter (fun r : ℕ => |(m : ℝ) - (r : ℝ)| ≤ T)).card : ℝ) ≤ 5 * T :=
          card_close_le_five_mul_z7w4 R T hT m
        exact mul_le_mul_of_nonneg_left (hle1.trans hle2) hA0
      _ = (5 * T) * Aconst := by ring
  calc
    (∑ m ∈ R, ∑ r ∈ R.erase m,
        (if |(m : ℝ) - (r : ℝ)| ≤ T then
          ∑ n ∈ s, ‖c n m‖ * ‖c n r‖ else 0))
        ≤ ∑ m ∈ R, (5 * T) * Aconst := Finset.sum_le_sum hinner
    _ = (R.card : ℝ) * ((5 * T) * Aconst) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = (R.card : ℝ) * (5 * T) * ((s.card : ℝ) * L ^ 2) := by
      simp [Aconst]
      ring

/-- Helper. Bound the signed correlation over the middle close pairs, where
the root gap lies between the one twelfth and one sixth powers of the window.
This is the second estimate combined by the assembly. -/


private theorem spread_truncated_norm_le_z7w4
    (A B ε X H : ℝ) (hA : 2 ≤ A) (hB0 : 0 ≤ B)
    (hεlo : 11 / 24 ≤ ε) (hεhi : ε ≤ 5 / 6)
    (hX10 : 10 ≤ X) (hHpos : 0 < H)
    (hlow : X ^ (1 - ε) < H) (hHX : H ≤ X) (hHY : H ≤ windowY X ε)
    (hP2H : 100 * (Real.log X ^ B) ^ 2 < H)
    (hlogD : 100000 * Real.log X ^ (4 * B + 2 + 3 * A) ≤ X ^ (13 / 96 : ℝ)) :
    (∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime,
      ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime).erase m,
        (if |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 3 : ℝ) then
          ∑ n ∈ intervalNumbers X H,
            ‖primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2)‖ *
              ‖primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (r : ℤ)^2)‖ else 0))
      ≤ H * windowY X ε / Real.log X ^ (3 * A) := by
  classical
  have hXpos : 0 < X := by linarith
  have hXone : (1 : ℝ) ≤ X := by linarith
  set Y := windowY X ε with hY
  set P := Real.log X ^ B with hP
  set R := (roughRoots Y P).filter Nat.Prime with hR
  have hHnneg : 0 ≤ H := hHpos.le
  have hYone : 1 ≤ Y := by
    have h1 : (1 : ℝ) ≤ X ^ (1 - ε) := Real.one_le_rpow hXone (by linarith [hεhi])
    have h2 : (1 : ℝ) < H := lt_of_le_of_lt h1 hlow
    linarith
  have hYpos : 0 < Y := by linarith
  have hYX : Y ≤ X := by
    rw [hY]
    change X ^ (7 / 12 + ε / 2) ≤ X
    calc X ^ (7 / 12 + ε / 2) ≤ X ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hXone (by linarith [hεhi])
      _ = X := Real.rpow_one X
  have hlogpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog1 : 1 ≤ Real.log X := by
    have hexp : Real.exp 1 ≤ X := le_trans (le_of_lt Real.exp_one_lt_three) (by linarith)
    exact (Real.le_log_iff_exp_le hXpos).mpr hexp
  have hP1 : 1 ≤ P := by
    rw [hP]
    exact Real.one_le_rpow hlog1 hB0
  have hPpos : 0 < P := lt_of_lt_of_le zero_lt_one hP1
  have hP2 : P ^ 2 = Real.log X ^ (2 * B) := by
    rw [hP]
    rw [show (Real.log X ^ B) ^ 2 = (Real.log X ^ B) * (Real.log X ^ B) by ring]
    rw [← Real.rpow_add hlogpos B B]
    congr 1
    ring
  have hsmall : 2 * P * (P / H) < 1 := by
    have heq : 2 * P * (P / H) = 2 * P ^ 2 / H := by
      field_simp [hHpos.ne']
    rw [heq, div_lt_one hHpos]
    have hP2pos : 0 < P ^ 2 := sq_pos_of_pos hPpos
    have h2lt : 2 * P ^ 2 < 100 * P ^ 2 := by nlinarith
    linarith
  let T : ℝ := Y ^ (1 / 3 : ℝ)
  have hTone : 1 ≤ T := by
    dsimp [T]
    exact Real.one_le_rpow hYone (by norm_num)
  let L : ℝ := 10 * (1 + Real.log X) *
    (1 + ((⌊P⌋₊ : ℝ) * ((⌊P⌋₊ : ℝ) + 1)) / π)
  have hL0 : 0 ≤ L := by positivity
  have hpoint : ∀ n ∈ intervalNumbers X H, ∀ m ∈ R,
      ‖primeMinor X Y H P ((n : ℤ) - (m : ℤ) ^ 2)‖ ≤ L := by
    intro n hn m hm
    have hmroot : m ∈ roughRoots Y P := (Finset.mem_filter.mp hm).1
    have hmsq : m ∈ squareWindow Y := by
      rw [roughRoots] at hmroot
      exact (Finset.mem_filter.mp hmroot).1
    have hsw := Finset.mem_filter.mp hmsq
    have hm_lt_sqrt : (m : ℝ) < Real.sqrt Y := hsw.2.2
    have hmsq_ltY : (m : ℝ) ^ 2 < Y := by
      have hsq := Real.sq_sqrt hYpos.le
      have hmnonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hsqrtnonneg : (0 : ℝ) ≤ Real.sqrt Y := Real.sqrt_nonneg Y
      nlinarith [hm_lt_sqrt, hsq, hmnonneg, hsqrtnonneg]
    have hmsq_ltX : (m : ℝ) ^ 2 < X := lt_of_lt_of_le hmsq_ltY hYX
    have hnX : X < (n : ℝ) := (Finset.mem_filter.mp hn).2
    have hnle : (n : ℝ) ≤ X + H := by
      have hrange := (Finset.mem_filter.mp hn).1
      have hlefloor : n ≤ ⌊X + H⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.mp hrange)
      exact (by exact_mod_cast hlefloor : (n : ℝ) ≤ (⌊X + H⌋₊ : ℝ)).trans
        (Nat.floor_le (by linarith))
    have hnle2 : (n : ℝ) ≤ 2 * X := by linarith
    have hm2nonneg : (0 : ℝ) ≤ (m : ℝ) ^ 2 := sq_nonneg _
    have hk_lo : 0 < (n : ℝ) - (m : ℝ) ^ 2 := by linarith
    have hk : |(((((n : ℤ) - (m : ℤ) ^ 2 : ℤ)) : ℝ))| ≤ 4 * X := by
      have hcast : ((((n : ℤ) - (m : ℤ) ^ 2 : ℤ)) : ℝ) =
          (n : ℝ) - (m : ℝ) ^ 2 := by
        push_cast; ring
      rw [hcast, abs_of_pos hk_lo]
      linarith
    simpa [L] using primeMinor_norm_le_log_z7w4 X Y H P ((n : ℤ) - (m : ℤ) ^ 2)
      hP1 hHpos hsmall hX10 hk
  have hsum2 := pair_middle_le_z7w4 (intervalNumbers X H) R
    (fun n m => primeMinor X Y H P ((n : ℤ) - (m : ℤ) ^ 2)) T L hTone hL0 hpoint
  have hHge1 : 1 ≤ H := (lt_of_le_of_lt (Real.one_le_rpow hXone (by linarith [hεhi])) hlow).le
  have hcardI : ((intervalNumbers X H).card : ℝ) ≤ 2 * H :=
    intervalNumbers_card_le_z7w4 hXpos.le hHge1
  have hcardR : (R.card : ℝ) ≤ 2 * Real.sqrt Y := roots_card_le_z7w4 Y P hYone
  have hsqrtT : Real.sqrt Y * T = Y ^ (5 / 6 : ℝ) := by
    rw [show T = Y ^ (1 / 3 : ℝ) from rfl, Real.sqrt_eq_rpow,
      ← Real.rpow_add hYpos (1 / 2 : ℝ) (1 / 3 : ℝ)]
    norm_num
  have hmain : (∑ m ∈ R, ∑ r ∈ R.erase m,
      (if |(m : ℝ) - (r : ℝ)| ≤ T then
        ∑ n ∈ intervalNumbers X H,
          ‖primeMinor X Y H P ((n : ℤ) - (m : ℤ) ^ 2)‖ *
            ‖primeMinor X Y H P ((n : ℤ) - (r : ℤ) ^ 2)‖ else 0))
      ≤ 20 * H * Y ^ (5 / 6 : ℝ) * L ^ 2 := by
    calc
      (∑ m ∈ R, ∑ r ∈ R.erase m,
        (if |(m : ℝ) - (r : ℝ)| ≤ T then
          ∑ n ∈ intervalNumbers X H,
            ‖primeMinor X Y H P ((n : ℤ) - (m : ℤ) ^ 2)‖ *
              ‖primeMinor X Y H P ((n : ℤ) - (r : ℤ) ^ 2)‖ else 0))
          ≤ (R.card : ℝ) * (5 * T) * ((intervalNumbers X H).card * L ^ 2) := hsum2
      _ ≤ (2 * Real.sqrt Y) * (5 * T) * ((2 * H) * L ^ 2) := by
        have hA' := mul_le_mul_of_nonneg_right hcardR (by positivity : 0 ≤ 5 * T)
        have hB' := mul_le_mul_of_nonneg_right hcardI (by positivity : 0 ≤ L ^ 2)
        exact mul_le_mul hA' hB' (by positivity) (by positivity)
      _ = 20 * H * Y ^ (5 / 6 : ℝ) * L ^ 2 := by
        calc
          (2 * Real.sqrt Y) * (5 * T) * ((2 * H) * L ^ 2)
              = 20 * H * (Real.sqrt Y * T) * L ^ 2 := by ring
          _ = 20 * H * Y ^ (5 / 6 : ℝ) * L ^ 2 := by rw [hsqrtT]
  have hpi1 : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
  have hfloorP : (⌊P⌋₊ : ℝ) ≤ P := Nat.floor_le hPpos.le
  have hfloor1 : (⌊P⌋₊ : ℝ) + 1 ≤ 2 * P := by linarith
  have hAP : 1 + ((⌊P⌋₊ : ℝ) * ((⌊P⌋₊ : ℝ) + 1)) / π ≤ 3 * P ^ 2 := by
    have hnum : ((⌊P⌋₊ : ℝ) * ((⌊P⌋₊ : ℝ) + 1)) ≤ 2 * P ^ 2 := by
      have hnonneg : (0 : ℝ) ≤ (⌊P⌋₊ : ℝ) := by positivity
      calc
        (⌊P⌋₊ : ℝ) * ((⌊P⌋₊ : ℝ) + 1) ≤ (⌊P⌋₊ : ℝ) * (2 * P) :=
          mul_le_mul_of_nonneg_left hfloor1 hnonneg
        _ ≤ P * (2 * P) := mul_le_mul_of_nonneg_right hfloorP (by positivity)
        _ = 2 * P ^ 2 := by ring
    have hpi_pos : 0 < π := Real.pi_pos
    have hdiv : ((⌊P⌋₊ : ℝ) * ((⌊P⌋₊ : ℝ) + 1)) / π ≤ 2 * P ^ 2 := by
      rw [div_le_iff₀ hpi_pos]
      calc
        (⌊P⌋₊ : ℝ) * ((⌊P⌋₊ : ℝ) + 1) ≤ 2 * P ^ 2 := hnum
        _ = (2 * P ^ 2) * 1 := by ring
        _ ≤ (2 * P ^ 2) * π :=
          mul_le_mul_of_nonneg_left hpi1 (by positivity)
    have hP2ge : 1 ≤ P ^ 2 := by
      calc
        (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ P * P := mul_le_mul hP1 hP1 (by norm_num) (by linarith)
        _ = P ^ 2 := by ring
    linarith
  have hL_le : L ≤ 60 * Real.log X ^ (2 * B + 1) := by
    have hlogXle : 10 * (1 + Real.log X) ≤ 20 * Real.log X := by linarith
    have hA0' : 0 ≤ 1 + ((⌊P⌋₊ : ℝ) * ((⌊P⌋₊ : ℝ) + 1)) / π := by positivity
    calc
      L = 10 * (1 + Real.log X) *
            (1 + ((⌊P⌋₊ : ℝ) * ((⌊P⌋₊ : ℝ) + 1)) / π) := rfl
      _ ≤ (20 * Real.log X) * (3 * P ^ 2) :=
        mul_le_mul hlogXle hAP hA0' (by positivity)
      _ = 60 * Real.log X * P ^ 2 := by ring
      _ = 60 * Real.log X ^ (2 * B + 1) := by
        rw [hP2]
        have hmul : Real.log X * Real.log X ^ (2 * B) =
            Real.log X ^ (2 * B + 1) := by
          have h := Real.rpow_add hlogpos (2 * B) (1 : ℝ)
          rw [Real.rpow_one] at h
          rw [h]
          ring
        rw [show 60 * Real.log X * Real.log X ^ (2 * B) =
            60 * (Real.log X * Real.log X ^ (2 * B)) by ring, hmul]
  have hL2_le : L ^ 2 ≤ 3600 * Real.log X ^ (4 * B + 2) := by
    have hsq := pow_le_pow_left₀ hL0 hL_le 2
    calc
      L ^ 2 ≤ (60 * Real.log X ^ (2 * B + 1)) ^ 2 := hsq
      _ = 3600 * (Real.log X ^ (2 * B + 1)) ^ 2 := by ring
      _ = 3600 * Real.log X ^ ((2 * B + 1) * 2) := by
        rw [← Real.rpow_mul_natCast hlogpos.le (2 * B + 1) 2]
        norm_num
      _ = 3600 * Real.log X ^ (4 * B + 2) := by
        have hexp : (2 * B + 1) * 2 = 4 * B + 2 := by ring
        rw [hexp]
  have hlog3pos : 0 < Real.log X ^ (3 * A) := Real.rpow_pos_of_pos hlogpos _
  have hlog3nonneg : 0 ≤ Real.log X ^ (3 * A) := hlog3pos.le
  have hL2log : L ^ 2 * Real.log X ^ (3 * A) ≤
      3600 * Real.log X ^ (4 * B + 2 + 3 * A) := by
    calc
      L ^ 2 * Real.log X ^ (3 * A) ≤
          (3600 * Real.log X ^ (4 * B + 2)) * Real.log X ^ (3 * A) :=
        mul_le_mul_of_nonneg_right hL2_le hlog3nonneg
      _ = 3600 * (Real.log X ^ (4 * B + 2) * Real.log X ^ (3 * A)) := by ring
      _ = 3600 * Real.log X ^ (4 * B + 2 + 3 * A) := by
        rw [← Real.rpow_add hlogpos (4 * B + 2) (3 * A)]
  have hXpow_le_Y : X ^ (13 / 96 : ℝ) ≤ Y ^ (1 / 6 : ℝ) := by
    have hYrpow : Y = X ^ (7 / 12 + ε / 2) := by rw [hY]; rfl
    have hY16 : Y ^ (1 / 6 : ℝ) = X ^ ((7 / 12 + ε / 2) * (1 / 6)) := by
      rw [hYrpow, ← Real.rpow_mul hXpos.le]
    rw [hY16]
    apply Real.rpow_le_rpow_of_exponent_le hXone
    have hexp : (7 / 12 + ε / 2) * (1 / 6) = 7 / 72 + ε / 12 := by ring
    rw [hexp]
    linarith [hεlo]
  have hLbound : 20 * L ^ 2 * Real.log X ^ (3 * A) ≤ Y ^ (1 / 6 : ℝ) := by
    have h1 : L ^ 2 * Real.log X ^ (3 * A) ≤
        3600 * Real.log X ^ (4 * B + 2 + 3 * A) := hL2log
    have h2 : 3600 * Real.log X ^ (4 * B + 2 + 3 * A) ≤
        (3600 / 100000 : ℝ) * X ^ (13 / 96 : ℝ) := by
      have := hlogD
      linarith
    have h3 : (3600 / 100000 : ℝ) * X ^ (13 / 96 : ℝ) ≤
        (3600 / 100000 : ℝ) * Y ^ (1 / 6 : ℝ) :=
      mul_le_mul_of_nonneg_left hXpow_le_Y (by norm_num)
    calc
      20 * L ^ 2 * Real.log X ^ (3 * A)
          = 20 * (L ^ 2 * Real.log X ^ (3 * A)) := by ring
      _ ≤ 20 * (3600 * Real.log X ^ (4 * B + 2 + 3 * A)) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 20 * ((3600 / 100000 : ℝ) * X ^ (13 / 96 : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ ≤ 20 * ((3600 / 100000 : ℝ) * Y ^ (1 / 6 : ℝ)) :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = (72000 / 100000 : ℝ) * Y ^ (1 / 6 : ℝ) := by ring
      _ ≤ 1 * Y ^ (1 / 6 : ℝ) :=
        mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hYpos.le _)
      _ = Y ^ (1 / 6 : ℝ) := one_mul _
  have hcore : 20 * L ^ 2 * Y ^ (5 / 6 : ℝ) ≤ Y / Real.log X ^ (3 * A) := by
    rw [le_div_iff₀ hlog3pos]
    have hY56 := Real.rpow_nonneg hYpos.le (5 / 6 : ℝ)
    have hprod := mul_le_mul_of_nonneg_right hLbound hY56
    calc
      20 * L ^ 2 * Y ^ (5 / 6 : ℝ) * Real.log X ^ (3 * A)
          = (20 * L ^ 2 * Real.log X ^ (3 * A)) * Y ^ (5 / 6 : ℝ) := by ring
      _ ≤ Y ^ (1 / 6 : ℝ) * Y ^ (5 / 6 : ℝ) := hprod
      _ = Y := by
        rw [← Real.rpow_add hYpos (1 / 6 : ℝ) (5 / 6 : ℝ)]
        norm_num
  have hfinal := mul_le_mul_of_nonneg_left hcore hHnneg
  have hfinal2 : 20 * H * Y ^ (5 / 6 : ℝ) * L ^ 2 ≤
      1 * H * Y / Real.log X ^ (3 * A) := by
    calc
      20 * H * Y ^ (5 / 6 : ℝ) * L ^ 2
          = H * (20 * L ^ 2 * Y ^ (5 / 6 : ℝ)) := by ring
      _ ≤ H * (Y / Real.log X ^ (3 * A)) := hfinal
      _ = 1 * H * Y / Real.log X ^ (3 * A) := by ring
  simpa [Y, P, R, T] using hmain.trans hfinal2


private theorem spread_truncated_quant_z7w4 (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          (∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime,
            ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime).erase m,
              (if |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 3 : ℝ) then
                ∑ n ∈ intervalNumbers X H,
                  ‖primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2)‖ *
                    ‖primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (r : ℤ)^2)‖
              else 0)) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  classical
  refine ⟨1, one_pos, ?_⟩
  intro B hB ε hεlo hεhi
  have hB0 : 0 ≤ B := by linarith
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (2 * B)
      (show (0 : ℝ) < 1 / 12 by norm_num)).bound (show (0 : ℝ) < 1 / 100 by norm_num))
  obtain ⟨X2, hX2⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (4 * B + 2 + 3 * A)
      (show (0 : ℝ) < 13 / 96 by norm_num)).bound (show (0 : ℝ) < 1 / 100000 by norm_num))
  refine ⟨1 / 144, by norm_num, 1, max (max X1 X2) 10, one_pos, ?_, ?_⟩
  · exact le_trans (by norm_num : (2 : ℝ) ≤ 10) (le_max_right _ _)
  intro X H hX hlow hHX hHY hH718 hshort hθ
  have hX10 : 10 ≤ X := le_trans (le_max_right (max X1 X2) 10) hX
  have hX1le : X1 ≤ X :=
    le_trans (le_trans (le_max_left X1 X2) (le_max_left (max X1 X2) 10)) hX
  have hX2le : X2 ≤ X :=
    le_trans (le_trans (le_max_right X1 X2) (le_max_left (max X1 X2) 10)) hX
  have hXpos : 0 < X := by linarith
  have hXone : (1 : ℝ) ≤ X := by linarith
  set Y := windowY X ε with hY
  set P := Real.log X ^ B with hP
  set R := (roughRoots Y P).filter Nat.Prime with hR
  have hYone : 1 ≤ Y := by
    rw [hY]
    show (1 : ℝ) ≤ X ^ (7 / 12 + ε / 2)
    exact Real.one_le_rpow hXone (by linarith [hεlo])
  have hYpos : 0 < Y := by linarith
  have hYX : Y ≤ X := by
    rw [hY]
    change X ^ (7 / 12 + ε / 2) ≤ X
    calc X ^ (7 / 12 + ε / 2) ≤ X ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hXone (by linarith [hεhi])
      _ = X := Real.rpow_one X
  have hHpos : 0 < H := lt_trans (Real.rpow_pos_of_pos hXpos (1 - ε)) hlow
  have hHnonneg : 0 ≤ H := hHpos.le
  have hlogpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog1 : 1 ≤ Real.log X := by
    have hexp : Real.exp 1 ≤ X := le_trans (le_of_lt Real.exp_one_lt_three) (by linarith)
    exact (Real.le_log_iff_exp_le hXpos).mpr hexp
  have hP1 : 1 ≤ P := by
    rw [hP]
    exact Real.one_le_rpow hlog1 hB0
  have hPpos : 0 < P := lt_of_lt_of_le zero_lt_one hP1
  have hP2 : P ^ 2 = Real.log X ^ (2 * B) := by
    rw [hP]
    rw [show (Real.log X ^ B) ^ 2 = (Real.log X ^ B) * (Real.log X ^ B) by ring]
    rw [← Real.rpow_add hlogpos B B]
    congr 1
    ring
  have hsmall_log : 100 * Real.log X ^ (2 * B) ≤ X ^ (1 / 12 : ℝ) := by
    have h := hX1 X hX1le
    have hn1 : ‖Real.log X ^ (2 * B)‖ = Real.log X ^ (2 * B) :=
      Real.norm_of_nonneg (Real.rpow_nonneg hlogpos.le _)
    have hn2 : ‖X ^ (1 / 12 : ℝ)‖ = X ^ (1 / 12 : ℝ) :=
      Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _)
    rw [hn1, hn2] at h
    linarith
  have hPsq : 100 * P ^ 2 ≤ X ^ (1 / 12 : ℝ) := by
    rw [hP2]
    exact hsmall_log
  have hpowle : X ^ (1 / 12 : ℝ) ≤ X ^ (1 - ε) :=
    Real.rpow_le_rpow_of_exponent_le hXone (by linarith [hεhi])
  have hP2H : 100 * P ^ 2 < H := lt_of_le_of_lt (hPsq.trans hpowle) hlow
  have hsmall : 2 * P * (P / H) < 1 := by
    have heq : 2 * P * (P / H) = 2 * P ^ 2 / H := by
      field_simp [hHpos.ne']
    rw [heq, div_lt_one hHpos]
    linarith
  let T : ℝ := Y ^ (1 / 3 : ℝ)
  have hTone : 1 ≤ T := by
    dsimp [T]
    exact Real.one_le_rpow hYone (by norm_num)
  let L : ℝ := 10 * (1 + Real.log X) *
    (1 + ((⌊P⌋₊ : ℝ) * ((⌊P⌋₊ : ℝ) + 1)) / π)
  have hL0 : 0 ≤ L := by positivity
  have hpoint : ∀ n ∈ intervalNumbers X H, ∀ m ∈ R,
      ‖primeMinor X Y H P ((n : ℤ) - (m : ℤ) ^ 2)‖ ≤ L := by
    intro n hn m hm
    have hmroot : m ∈ roughRoots Y P := (Finset.mem_filter.mp hm).1
    have hmsq : m ∈ squareWindow Y := by
      rw [roughRoots] at hmroot
      exact (Finset.mem_filter.mp hmroot).1
    have hsw := Finset.mem_filter.mp hmsq
    have hm_lt_sqrt : (m : ℝ) < Real.sqrt Y := hsw.2.2
    have hmsq_ltY : (m : ℝ) ^ 2 < Y := by
      have hsq := Real.sq_sqrt hYpos.le
      have hmnonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hsqrtnonneg : (0 : ℝ) ≤ Real.sqrt Y := Real.sqrt_nonneg Y
      nlinarith [hm_lt_sqrt, hsq, hmnonneg, hsqrtnonneg]
    have hmsq_ltX : (m : ℝ) ^ 2 < X := lt_of_lt_of_le hmsq_ltY hYX
    have hnX : X < (n : ℝ) := (Finset.mem_filter.mp hn).2
    have hnle : (n : ℝ) ≤ X + H := by
      have hrange := (Finset.mem_filter.mp hn).1
      have hlefloor : n ≤ ⌊X + H⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.mp hrange)
      exact (by exact_mod_cast hlefloor : (n : ℝ) ≤ (⌊X + H⌋₊ : ℝ)).trans
        (Nat.floor_le (by linarith))
    have hnle2 : (n : ℝ) ≤ 2 * X := by linarith
    have hm2nonneg : (0 : ℝ) ≤ (m : ℝ) ^ 2 := sq_nonneg _
    have hk_lo : 0 < (n : ℝ) - (m : ℝ) ^ 2 := by linarith
    have hk : |(((((n : ℤ) - (m : ℤ) ^ 2 : ℤ)) : ℝ))| ≤ 4 * X := by
      have hcast : ((((n : ℤ) - (m : ℤ) ^ 2 : ℤ)) : ℝ) =
          (n : ℝ) - (m : ℝ) ^ 2 := by
        push_cast; ring
      rw [hcast, abs_of_pos hk_lo]
      linarith
    simpa [L] using primeMinor_norm_le_log_z7w4 X Y H P ((n : ℤ) - (m : ℤ) ^ 2)
      hP1 hHpos hsmall hX10 hk
  have hlogD : 100000 * Real.log X ^ (4 * B + 2 + 3 * A) ≤ X ^ (13 / 96 : ℝ) := by
    have h := hX2 X hX2le
    have hn1 : ‖Real.log X ^ (4 * B + 2 + 3 * A)‖ =
        Real.log X ^ (4 * B + 2 + 3 * A) :=
      Real.norm_of_nonneg (Real.rpow_nonneg hlogpos.le _)
    have hn2 : ‖X ^ (13 / 96 : ℝ)‖ = X ^ (13 / 96 : ℝ) :=
      Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _)
    rw [hn1, hn2] at h
    linarith
  have htrunc := spread_truncated_norm_le_z7w4 A B ε X H hA hB0 hεlo hεhi
    hX10 hHpos hlow hHX hHY hP2H hlogD
  simpa [Y, P, R] using htrunc


/-- LEAF: the spread pair sum restricted to the near regime, where the root gap is above the one sixth power threshold and at most the one quarter power of the window.
This leaf is one regime of the spread pair correlation estimate. -/
theorem split_spread_pair_correlation_k9v4_near (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          ∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime,
            ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime).erase m,
              (if windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧ |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 4 : ℝ) then
                (∑ n ∈ intervalNumbers X H,
                  primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                    (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                      ((n : ℤ) - (r : ℤ)^2))).re
              else 0) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  classical
  obtain ⟨B0, hB0, hbound⟩ := spread_truncated_quant_z7w4 A hA
  refine ⟨B0, hB0, ?_⟩
  intro B hB ε hεlo hεhi
  obtain ⟨η, hη, C, X0, hC, hX0, hb⟩ := hbound B hB ε hεlo hεhi
  refine ⟨η, hη, C, X0, hC, hX0, ?_⟩
  intro X H hX hlow hHX hHY hH718 hshort hθ
  have htr := hb X H hX hlow hHX hHY hH718 hshort hθ
  have hXone : (1 : ℝ) ≤ X := by linarith
  have hYone : (1 : ℝ) ≤ windowY X ε := by
    show (1 : ℝ) ≤ X ^ (7 / 12 + ε / 2)
    exact Real.one_le_rpow hXone (by linarith [hεlo])
  have hcmp :
      (∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime,
        ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime).erase m,
          (if windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧
              |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 4 : ℝ) then
            (∑ n ∈ intervalNumbers X H,
              primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                  ((n : ℤ) - (r : ℤ)^2))).re
          else 0)) ≤
      (∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime,
        ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime).erase m,
          (if |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 3 : ℝ) then
            ∑ n ∈ intervalNumbers X H,
              ‖primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2)‖ *
                ‖primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (r : ℤ)^2)‖
          else 0)) := by
    refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun r _ => ?_
    by_cases hnear : windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧
        |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 4 : ℝ)
    · have hle : |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 3 : ℝ) :=
        le_trans hnear.2 (Real.rpow_le_rpow_of_exponent_le hYone (by norm_num))
      rw [if_pos hnear, if_pos hle]
      calc
        (∑ n ∈ intervalNumbers X H,
          primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
            (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
              ((n : ℤ) - (r : ℤ)^2))).re
            ≤ ‖∑ n ∈ intervalNumbers X H,
                primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                  (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                    ((n : ℤ) - (r : ℤ)^2))‖ := Complex.re_le_norm _
        _ ≤ ∑ n ∈ intervalNumbers X H,
              ‖primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                  ((n : ℤ) - (r : ℤ)^2))‖ := norm_sum_le _ _
        _ = ∑ n ∈ intervalNumbers X H,
              ‖primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2)‖ *
                ‖primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (r : ℤ)^2)‖ := by
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [Complex.norm_mul, Complex.norm_conj]
    · rw [if_neg hnear]
      split_ifs with hle
      · exact Finset.sum_nonneg fun n _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      · exact le_rfl
  exact hcmp.trans htr

/-- LEAF: the spread pair sum restricted to the middle regime, where the root gap is above the one quarter power and at most the one third power of the window.
This leaf is one regime of the spread pair correlation estimate. -/
theorem split_spread_pair_correlation_k9v4_mid (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          ∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime,
            ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime).erase m,
              (if windowY X ε ^ (1 / 4 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧ |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 3 : ℝ) then
                (∑ n ∈ intervalNumbers X H,
                  primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                    (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                      ((n : ℤ) - (r : ℤ)^2))).re
              else 0) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  classical
  obtain ⟨B0, hB0, hbound⟩ := spread_truncated_quant_z7w4 A hA
  refine ⟨B0, hB0, ?_⟩
  intro B hB ε hεlo hεhi
  obtain ⟨η, hη, C, X0, hC, hX0, hb⟩ := hbound B hB ε hεlo hεhi
  refine ⟨η, hη, C, X0, hC, hX0, ?_⟩
  intro X H hX hlow hHX hHY hH718 hshort hθ
  have htr := hb X H hX hlow hHX hHY hH718 hshort hθ
  have hcmp :
      (∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime,
        ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime).erase m,
          (if windowY X ε ^ (1 / 4 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧
              |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 3 : ℝ) then
            (∑ n ∈ intervalNumbers X H,
              primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                  ((n : ℤ) - (r : ℤ)^2))).re
          else 0)) ≤
      (∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime,
        ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime).erase m,
          (if |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 3 : ℝ) then
            ∑ n ∈ intervalNumbers X H,
              ‖primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2)‖ *
                ‖primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (r : ℤ)^2)‖
          else 0)) := by
    refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun r _ => ?_
    by_cases hmid : windowY X ε ^ (1 / 4 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧
        |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 3 : ℝ)
    · rw [if_pos hmid, if_pos hmid.2]
      calc
        (∑ n ∈ intervalNumbers X H,
          primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
            (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
              ((n : ℤ) - (r : ℤ)^2))).re
            ≤ ‖∑ n ∈ intervalNumbers X H,
                primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                  (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                    ((n : ℤ) - (r : ℤ)^2))‖ := Complex.re_le_norm _
        _ ≤ ∑ n ∈ intervalNumbers X H,
              ‖primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                  ((n : ℤ) - (r : ℤ)^2))‖ := norm_sum_le _ _
        _ = ∑ n ∈ intervalNumbers X H,
              ‖primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2)‖ *
                ‖primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (r : ℤ)^2)‖ := by
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [Complex.norm_mul, Complex.norm_conj]
    · rw [if_neg hmid]
      split_ifs with hle
      · exact Finset.sum_nonneg fun n _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      · exact le_rfl
  exact hcmp.trans htr

/-- LEAF: the spread pair sum restricted to the far regime, where the root gap is above the one third power of the window.
This leaf is one regime of the spread pair correlation estimate. -/
theorem split_spread_pair_correlation_k9v4_far (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          ∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime,
            ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime).erase m,
              (if windowY X ε ^ (1 / 3 : ℝ) < |(m : ℝ) - (r : ℝ)| then
                (∑ n ∈ intervalNumbers X H,
                  primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                    (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                      ((n : ℤ) - (r : ℤ)^2))).re
              else 0) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  sorry


/-- The spread prime root pair correlation statement assembled from the three
regime leaves. -/
theorem split_prime_spread_pair_correlation_k9v4_split (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          ∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime,
            ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime).erase m,
              (if windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)| then
                (∑ n ∈ intervalNumbers X H,
                  primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                    (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                      ((n : ℤ) - (r : ℤ)^2))).re
              else 0) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  classical
  obtain ⟨B₁, hB₁, hnear⟩ := split_spread_pair_correlation_k9v4_near A hA
  obtain ⟨B₂, hB₂, hmid⟩ := split_spread_pair_correlation_k9v4_mid A hA
  obtain ⟨B₃, hB₃, hfar⟩ := split_spread_pair_correlation_k9v4_far A hA
  refine ⟨max B₁ (max B₂ B₃), lt_of_lt_of_le hB₁ (le_max_left _ _), ?_⟩
  intro B hB ε hεlo hεhi
  have hB1 : B₁ ≤ B := (le_max_left _ _).trans hB
  have hB2 : B₂ ≤ B :=
    (le_trans (le_max_left B₂ B₃) (le_max_right B₁ (max B₂ B₃))).trans hB
  have hB3 : B₃ ≤ B :=
    (le_trans (le_max_right B₂ B₃) (le_max_right B₁ (max B₂ B₃))).trans hB
  obtain ⟨η₁, hη₁, C₁, X₁, hC₁, hX₁, hnear'⟩ := hnear B hB1 ε hεlo hεhi
  obtain ⟨η₂, hη₂, C₂, X₂, hC₂, hX₂, hmid'⟩ := hmid B hB2 ε hεlo hεhi
  obtain ⟨η₃, hη₃, C₃, X₃, hC₃, hX₃, hfar'⟩ := hfar B hB3 ε hεlo hεhi
  refine ⟨min η₁ (min η₂ η₃), lt_min hη₁ (lt_min hη₂ hη₃),
    C₁ + C₂ + C₃, max X₁ (max X₂ X₃),
    add_pos (add_pos hC₁ hC₂) hC₃,
    le_trans hX₁ (le_max_left _ _), ?_⟩
  intro X H hX hlow hHX hHY hH718 hshort hθ
  have hXone : (1 : ℝ) ≤ X := by
    have hX2 : (2 : ℝ) ≤ X := le_trans hX₁ (le_trans (le_max_left _ _) hX)
    linarith
  have hYone : (1 : ℝ) ≤ windowY X ε := by
    show (1 : ℝ) ≤ X ^ (7 / 12 + ε / 2)
    exact Real.one_le_rpow hXone (by linarith [hεlo])
  have hx₁ : X₁ ≤ X := (le_max_left _ _).trans hX
  have hx₂ : X₂ ≤ X :=
    (le_trans (le_max_left X₂ X₃) (le_max_right X₁ (max X₂ X₃))).trans hX
  have hx₃ : X₃ ≤ X :=
    (le_trans (le_max_right X₂ X₃) (le_max_right X₁ (max X₂ X₃))).trans hX
  have hθ₁ : H < windowY X ε ^ (2 / 3 + η₁) :=
    hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hYone
      (by linarith [min_le_left η₁ (min η₂ η₃)]))
  have hθ₂ : H < windowY X ε ^ (2 / 3 + η₂) :=
    hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hYone
      (by linarith [min_le_right η₁ (min η₂ η₃), min_le_left η₂ η₃]))
  have hθ₃ : H < windowY X ε ^ (2 / 3 + η₃) :=
    hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hYone
      (by linarith [min_le_right η₁ (min η₂ η₃), min_le_right η₂ η₃]))
  have h₁ := hnear' X H hx₁ hlow hHX hHY hH718 hshort hθ₁
  have h₂ := hmid' X H hx₂ hlow hHX hHY hH718 hshort hθ₂
  have h₃ := hfar' X H hx₃ hlow hHX hHY hH718 hshort hθ₃
  have hpq : windowY X ε ^ (1 / 6 : ℝ) ≤ windowY X ε ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hYone (by norm_num)
  have hqp : windowY X ε ^ (1 / 4 : ℝ) ≤ windowY X ε ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hYone (by norm_num)
  have hsplit : ∀ m r : ℕ,
      (if windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)| then
              (∑ n ∈ intervalNumbers X H,
                primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                  (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                    ((n : ℤ) - (r : ℤ)^2))).re
      else 0) =
      (((if windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧ |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 4 : ℝ) then
              (∑ n ∈ intervalNumbers X H,
                primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                  (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                    ((n : ℤ) - (r : ℤ)^2))).re
      else 0) +
      (if windowY X ε ^ (1 / 4 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧ |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 3 : ℝ) then
              (∑ n ∈ intervalNumbers X H,
                primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                  (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                    ((n : ℤ) - (r : ℤ)^2))).re
      else 0)) +
      (if windowY X ε ^ (1 / 3 : ℝ) < |(m : ℝ) - (r : ℝ)| then
              (∑ n ∈ intervalNumbers X H,
                primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                  (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                    ((n : ℤ) - (r : ℤ)^2))).re
      else 0)) := by
    intro m r
    by_cases h1 : windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)|
    · by_cases h2 : |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 4 : ℝ)
      · have h3 : ¬ windowY X ε ^ (1 / 4 : ℝ) < |(m : ℝ) - (r : ℝ)| := not_lt.mpr h2
        have hm : ¬ (windowY X ε ^ (1 / 4 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧
            |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 3 : ℝ)) := fun hh => h3 hh.1
        have h4 : ¬ windowY X ε ^ (1 / 3 : ℝ) < |(m : ℝ) - (r : ℝ)| := not_lt.mpr (le_trans h2 hqp)
        rw [ite_eq_left h1, ite_eq_left ⟨h1, h2⟩, ite_eq_right hm, ite_eq_right h4]
        ring
      · have h2' : windowY X ε ^ (1 / 4 : ℝ) < |(m : ℝ) - (r : ℝ)| := lt_of_not_ge h2
        by_cases h3 : |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 3 : ℝ)
        · have h4 : ¬ windowY X ε ^ (1 / 3 : ℝ) < |(m : ℝ) - (r : ℝ)| := not_lt.mpr h3
          have hn : ¬ (windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧ |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 4 : ℝ)) := fun hh => h2 hh.2
          rw [ite_eq_left h1, ite_eq_right hn, ite_eq_left ⟨h2', h3⟩, ite_eq_right h4]
          ring
        · have h3' : windowY X ε ^ (1 / 3 : ℝ) < |(m : ℝ) - (r : ℝ)| := lt_of_not_ge h3
          have hn : ¬ (windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧ |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 4 : ℝ)) := fun hh => h2 hh.2
          have hm : ¬ (windowY X ε ^ (1 / 4 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧ |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 3 : ℝ)) := fun hh => h3 hh.2
          rw [ite_eq_left h1, ite_eq_right hn, ite_eq_right hm, ite_eq_left h3']
          ring
    · have h1' : |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 6 : ℝ) := le_of_not_gt h1
      have hq : ¬ windowY X ε ^ (1 / 4 : ℝ) < |(m : ℝ) - (r : ℝ)| := not_lt.mpr (le_trans h1' hpq)
      have hp : ¬ windowY X ε ^ (1 / 3 : ℝ) < |(m : ℝ) - (r : ℝ)| := not_lt.mpr (le_trans h1' (le_trans hpq hqp))
      have hn : ¬ (windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧ |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 4 : ℝ)) := fun hh => h1 hh.1
      have hm : ¬ (windowY X ε ^ (1 / 4 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧ |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 3 : ℝ)) := fun hh => hq hh.1
      rw [ite_eq_right h1, ite_eq_right hn, ite_eq_right hm, ite_eq_right hp]
      ring
  have hsum :
      (∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime,
        ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime).erase m,
          (if windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)| then
              (∑ n ∈ intervalNumbers X H,
                primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                  (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                    ((n : ℤ) - (r : ℤ)^2))).re
          else 0)) =
      ((      ∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime,
        ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime).erase m,
          (if windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧ |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 4 : ℝ) then
              (∑ n ∈ intervalNumbers X H,
                primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                  (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                    ((n : ℤ) - (r : ℤ)^2))).re
          else 0)) +
       (      ∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime,
        ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime).erase m,
          (if windowY X ε ^ (1 / 4 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧ |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 3 : ℝ) then
              (∑ n ∈ intervalNumbers X H,
                primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                  (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                    ((n : ℤ) - (r : ℤ)^2))).re
          else 0))) +
       (      ∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime,
        ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime).erase m,
          (if windowY X ε ^ (1 / 3 : ℝ) < |(m : ℝ) - (r : ℝ)| then
              (∑ n ∈ intervalNumbers X H,
                primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                  (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                    ((n : ℤ) - (r : ℤ)^2))).re
          else 0)) := by
    rw [show
      (∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime,
        ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime).erase m,
          (if windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)| then
              (∑ n ∈ intervalNumbers X H,
                primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                  (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                    ((n : ℤ) - (r : ℤ)^2))).re
          else 0)) =
      (∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime,
        ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime).erase m,
          (((if windowY X ε ^ (1 / 6 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧ |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 4 : ℝ) then
              (∑ n ∈ intervalNumbers X H,
                primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                  (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                    ((n : ℤ) - (r : ℤ)^2))).re
          else 0) +
          (if windowY X ε ^ (1 / 4 : ℝ) < |(m : ℝ) - (r : ℝ)| ∧ |(m : ℝ) - (r : ℝ)| ≤ windowY X ε ^ (1 / 3 : ℝ) then
              (∑ n ∈ intervalNumbers X H,
                primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                  (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                    ((n : ℤ) - (r : ℤ)^2))).re
          else 0)) +
          (if windowY X ε ^ (1 / 3 : ℝ) < |(m : ℝ) - (r : ℝ)| then
              (∑ n ∈ intervalNumbers X H,
                primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
                  (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                    ((n : ℤ) - (r : ℤ)^2))).re
          else 0))) from
      Finset.sum_congr rfl fun m _ =>
        Finset.sum_congr rfl fun r _ => hsplit m r]
    simp only [Finset.sum_add_distrib]
  rw [hsum]
  calc
    _ ≤ C₁ * H * windowY X ε / Real.log X ^ (3 * A) +
        C₂ * H * windowY X ε / Real.log X ^ (3 * A) +
        C₃ * H * windowY X ε / Real.log X ^ (3 * A) :=
      add_le_add (add_le_add h₁ h₂) h₃
    _ = (C₁ + C₂ + C₃) * H * windowY X ε / Real.log X ^ (3 * A) := by ring


end
end LeanLab.KumchevLiu2007.Recut932

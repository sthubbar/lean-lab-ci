import LeanLab.Halupczok2012.ShortSWPPS1985
import LeanLab.Halupczok2012.Feed1122SmallModuli

/-!
The PPS1985 theorem supplies the small modulus range of PPS1984 page 531
display 5. The subdivision keeps the simultaneous sum over the moduli.
https://doi.org/10.1007/BF01388653
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.ShortSiegelWalfisz

open Filter Finset Real
open scoped Classical

/-- PPS1985 page 1 display 1.1 on a subset of the moduli, including windows
of length zero. CONDITIONAL ON PPS1985Printed. -/
theorem pps1985_on_moduli_subset (hpps : PPS1985Printed)
    {θ A : ℝ} (hθ : 7 / 12 < θ) (hθ₁ : θ ≤ 1) (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ᶠ x : ℝ in atTop, ∀ (S : Finset ℕ),
      S ⊆ Icc 1 ⌊x ^ (1 / 40 : ℝ)⌋₊ →
      ∀ (a : ℕ → ℤ) (h z : ℕ → ℝ),
      (∀ q ∈ S, Int.gcd (a q) q = 1) →
      (∀ q ∈ S, 0 ≤ h q ∧ h q ≤ x ^ θ) →
      (∀ q ∈ S, x / 2 < z q ∧ z q ≤ x) →
      ∑ q ∈ S, ppsTerm (z q) (h q) q (a q) ≤ C * x ^ θ * log x ^ (-A) := by
  obtain ⟨C, hC, hmain⟩ := hpps θ A hθ hθ₁ hA
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hmain] with x hx hmain S hS a h z ha hh hz
  let U := S.filter (fun q => 0 < h q)
  let a' q := if q ∈ U then a q else (1 : ℤ)
  let h' q := if q ∈ U then h q else x ^ θ
  let z' q := if q ∈ U then z q else x
  have hpos : 0 < x := zero_lt_one.trans_le hx
  have ha' (q : ℕ) : Int.gcd (a' q) q = 1 := by
    by_cases hq : q ∈ U
    · simpa [a', hq] using ha q (mem_filter.mp hq).1
    · simp [a', hq]
  have hh' (q : ℕ) : 0 < h' q ∧ h' q ≤ x ^ θ := by
    by_cases hq : q ∈ U
    · simpa [h', hq] using And.intro (mem_filter.mp hq).2 (hh q (mem_filter.mp hq).1).2
    · simpa [h', hq] using rpow_pos_of_pos hpos θ
  have hz' (q : ℕ) : x / 2 < z' q ∧ z' q ≤ x := by
    by_cases hq : q ∈ U
    · simpa [z', hq] using hz q (mem_filter.mp hq).1
    · simp [z', hq]; linarith
  calc
    _ = ∑ q ∈ U, ppsTerm (z q) (h q) q (a q) := by
      unfold U
      rw [sum_filter]
      refine sum_congr rfl fun q hq => ?_
      by_cases hhq : 0 < h q
      · simp [hhq]
      · have he := le_antisymm (le_of_not_gt hhq) (hh q hq).1
        simp [he, ppsTerm]
    _ = ∑ q ∈ U, ppsTerm (z' q) (h' q) q (a' q) := by
      exact sum_congr rfl fun q hq => by simp [a', h', z', hq]
    _ ≤ ∑ q ∈ Icc 1 ⌊x ^ (1 / 40 : ℝ)⌋₊, ppsTerm (z' q) (h' q) q (a' q) :=
      sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans hS) (fun _ _ _ => abs_nonneg _)
    _ ≤ _ := hmain a' h' z' ha' hh' hz'

/-- The small modulus range in PPS1984 page 531 display 5 follows from the
fixed-length PPS1985 estimate with exponent three fifths.
CONDITIONAL ON PPS1985Printed. -/
theorem small_moduli_of_pps1985 (hpps : PPS1985Printed) :
    type_of% Feed1122SmallModuli.small_moduli_of_leaves := by
  intro A ε hA hε
  let θ : ℝ := 3 / 5
  obtain ⟨C, hC, hestimate⟩ :=
    pps1985_on_moduli_subset hpps (θ := θ) (by norm_num [θ]) (by norm_num [θ]) hA
  obtain ⟨x₀, hbound⟩ := eventually_atTop.mp hestimate
  refine ⟨6 * C, max x₀ (exp 1), ?_⟩
  intro x y Q hx hxy hyx a h z ha hh hz
  have hx₀ := (le_max_left _ _).trans hx
  have hxe := (le_max_right _ _).trans hx
  have hxp := (exp_pos 1).trans_le hxe
  have hx1 := (one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hxe
  have hL := zero_lt_one.trans_le ((le_log_iff_exp_le hxp).mpr hxe)
  let S := (Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => (q : ℝ) ≤ x ^ (1 / 100 : ℝ))
  let w := x ^ θ
  have hwp : 0 < w := rpow_pos_of_pos hxp _
  have hwy : w ≤ y :=
    (rpow_le_rpow_of_exponent_le hx1 (show θ ≤ 3 / 5 + ε by dsimp [θ]; linarith)).trans hxy
  have hyp := hwp.trans_le hwy
  let m := ⌈y / w⌉₊
  let v (i q : ℕ) := z q + min ((i : ℝ) * w) (h q)
  let d (i q : ℕ) := v (i + 1) q - v i q
  have hv (i q : ℕ) : z q ≤ v i q ∧ v i q ≤ z q + h q := by
    dsimp only [v]
    exact ⟨le_add_of_nonneg_right (le_min (by positivity) (hh q).1.le),
      add_le_add le_rfl (min_le_right _ _)⟩
  have hd (i q : ℕ) : 0 ≤ d i q ∧ d i q ≤ w := by
    dsimp only [d, v]
    rw [Nat.cast_succ, add_mul, one_mul]
    have hm := min_le_min_right (h q) (le_add_of_nonneg_right hwp.le : (i : ℝ) * w ≤ _)
    constructor
    · linarith
    · rcases le_or_gt ((i : ℝ) * w) (h q) with hi | hi
      · rw [min_eq_left hi]
        linarith only [min_le_left ((i : ℝ) * w + w) (h q)]
      · rw [min_eq_right hi.le]
        linarith only [min_le_right ((i : ℝ) * w + w) (h q), hwp]
  have hx2 : x ≤ 2 * x := by linarith
  have hlog2 := log_le_log hxp hx2
  have hw2 : (2 * x) ^ θ ≤ 2 * w := by
    rw [mul_rpow (by norm_num) hxp.le]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [rpow_one] using
        (rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num [θ] : θ ≤ 1))) hwp.le
  have hSsubset (t : ℝ) (ht : x ≤ t) : S ⊆ Icc 1 ⌊t ^ (1 / 40 : ℝ)⌋₊ := by
    intro q hq
    obtain ⟨hq, hsmall⟩ := mem_filter.mp hq
    refine mem_Icc.mpr ⟨(mem_Icc.mp hq).1, Nat.le_floor ?_⟩
    exact hsmall.trans ((rpow_le_rpow_of_exponent_le hx1
      (by norm_num : (1 / 100 : ℝ) ≤ 1 / 40)).trans (rpow_le_rpow hxp.le ht (by norm_num)))
  have hstep (i : ℕ) :
      ∑ q ∈ S, ppsTerm (v i q) (d i q) q (a q) ≤ 3 * C * w * log x ^ (-A) := by
    let p (q : ℕ) := v i q ≤ x
    have hl := hbound x hx₀ (S.filter p) ((filter_subset _ _).trans (hSsubset x le_rfl))
      a (d i) (v i) (fun q _ => ha q) (fun q _ => hd i q) (fun q hq =>
        ⟨(hz q).1.trans_le (hv i q).1, (mem_filter.mp hq).2⟩)
    have hr := hbound (2 * x) (hx₀.trans hx2) (S.filter (fun q => ¬ p q))
      ((filter_subset _ _).trans (hSsubset (2 * x) hx2)) a (d i) (v i) (fun q _ => ha q)
      (fun q _ => ⟨(hd i q).1,
        (hd i q).2.trans (rpow_le_rpow hxp.le hx2 (by norm_num [θ]))⟩)
      (fun q hq => ⟨by dsimp [p] at hq ⊢; have := lt_of_not_ge (mem_filter.mp hq).2; linarith,
        (hv i q).2.trans (by linarith only [(hz q).2, (hh q).2, hyx])⟩)
    have hr' := hr.trans (mul_le_mul (mul_le_mul_of_nonneg_left hw2 hC.le)
      (rpow_le_rpow_of_nonpos hL hlog2 (neg_nonpos.mpr hA.le))
      (rpow_nonneg (hL.le.trans hlog2) _) (by positivity))
    rw [← sum_filter_add_sum_filter_not S p]
    exact (add_le_add hl hr').trans_eq (by dsimp [w]; ring)
  have hsplit (q : ℕ) :
      ppsTerm (z q) (h q) q (a q) ≤
        ∑ i ∈ range m, ppsTerm (v i q) (d i q) q (a q) := by
    let F (u : ℝ) := psiAP u q (a q) - u / q.totient
    have hF (u u' : ℝ) : ppsTerm u (u' - u) q (a q) = |F u' - F u| := by
      unfold ppsTerm
      rw [show u + (u' - u) = u' by ring]
      congr 1
      dsimp [F]
      ring
    have hm : y ≤ (m : ℝ) * w := (div_le_iff₀ hwp).mp (Nat.le_ceil (y / w))
    have hv0 : v 0 q = z q := by simp [v, min_eq_left (hh q).1.le]
    have hvm : v m q = z q + h q := by
      dsimp only [v]
      rw [min_eq_right ((hh q).2.trans hm)]
    have heq : h q = v m q - v 0 q := by rw [hvm, hv0]; ring
    conv_lhs => rw [← hv0, heq, hF]
    rw [← Finset.sum_range_sub (fun i => F (v i q)) m]
    refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun i _ => ?_)
    exact (hF _ _).symm
  have hm : (m : ℝ) * w ≤ 2 * y := by
    calc
      _ ≤ (y / w + 1) * w :=
        mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg hyp.le hwp.le)).le hwp.le
      _ = y + w := by field_simp
      _ ≤ 2 * y := by linarith
  change (∑ q ∈ S, _) ≤ _
  calc
    _ ≤ ∑ q ∈ S, ∑ i ∈ range m, ppsTerm (v i q) (d i q) q (a q) :=
      sum_le_sum fun q _ => hsplit q
    _ = ∑ i ∈ range m, ∑ q ∈ S, ppsTerm (v i q) (d i q) q (a q) := sum_comm
    _ ≤ ∑ _i ∈ range m, 3 * C * w * log x ^ (-A) := sum_le_sum fun i _ => hstep i
    _ = (3 * C * log x ^ (-A)) * ((m : ℝ) * w) := by
      rw [sum_const, card_range, nsmul_eq_mul]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by ring)

/-- The logarithmic modulus part of PPS1984 page 531 display 5.
CONDITIONAL ON PPS1985Printed. -/
theorem siegel_walfisz_range_of_pps1985 (hpps : PPS1985Printed) :
    type_of% Feed1122SmallModuli.siegel_walfisz_range := by
  intro A D ε hA hε
  obtain ⟨C, x₀, hC⟩ := small_moduli_of_pps1985 hpps A ε hA hε
  refine ⟨C, x₀, ?_⟩
  intro x y Q hx hxy hyx a h z ha hh hz
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)).trans
    (hC x y Q hx hxy hyx a h z ha hh hz)

/-- The range above the logarithmic modulus cutoff in PPS1984 page 531
display 5. CONDITIONAL ON PPS1985Printed. -/
theorem zero_density_range_of_pps1985 (hpps : PPS1985Printed) :
    type_of% Feed1122SmallModuli.zero_density_range := by
  intro A ε hA hε
  obtain ⟨C, x₀, hC⟩ := small_moduli_of_pps1985 hpps A ε hA hε
  refine ⟨1, C, x₀, ?_⟩
  intro x y Q hx hxy hyx a h z ha hh hz
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)).trans
    (hC x y Q hx hxy hyx a h z ha hh hz)

end LeanLab.Halupczok2012.ShortSiegelWalfisz

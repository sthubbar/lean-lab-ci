import LeanLab.LPZ2007.SPLIT_P08_eq25

namespace LeanLab.LPZ2007

open Finset MeasureTheory Real
open Classical

/-- LEAF: Step 1 of the proof: on the reduced arc cells, expand the
squared difference of two continuous mode families and apply the
weighted two-square inequality with parameter tau, then sum over all
cells. -/
theorem p08_leaf_cell_energy_comparison (X P : ℝ) (n : ℕ)
    (f g : ℕ × ℕ → ℝ → ℂ) (hf : ∀ t, Continuous (f t)) (hg : ∀ t, Continuous (g t))
    {tau : ℝ} (htau : 0 < tau) :
    ‖(∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, f t α ^ 2 * e (-(n * α))) -
      ∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, g t α ^ 2 * e (-(n * α))‖ ≤
      (tau * (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖f t α - g t α‖ ^ 2) +
        tau⁻¹ * (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖f t α + g t α‖ ^ 2)) / 2 := by
  classical
  have he (α : ℝ) : ‖e (-(n * α))‖ = 1 := by
    unfold e
    rw [Complex.norm_exp]
    simp [Complex.mul_re, Complex.mul_im]
  have hphase : Continuous (fun α : ℝ => e (-(n * α))) := by
    unfold e
    fun_prop
  let d (a : ℕ × ℕ) (α : ℝ) := ‖f a α - g a α‖ ^ 2
  let u (a : ℕ × ℕ) (α : ℝ) := ‖f a α + g a α‖ ^ 2
  have hd (a : ℕ × ℕ) : Continuous (d a) := ((hf a).sub (hg a)).norm.pow 2
  have hu (a : ℕ × ℕ) : Continuous (u a) := ((hf a).add (hg a)).norm.pow 2
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ eq25ArcIndices P,
        (tau * (∫ α in eq25ArcCell X P a, d a α) +
          tau⁻¹ * (∫ α in eq25ArcCell X P a, u a α)) / 2 := by
      apply sum_le_sum
      intro a _
      have hfi : IntegrableOn (fun α => f a α ^ 2 * e (-(n * α))) (eq25ArcCell X P a) :=
        (((hf a).pow 2).mul hphase).integrableOn_Icc
      have hgi : IntegrableOn (fun α => g a α ^ 2 * e (-(n * α))) (eq25ArcCell X P a) :=
        (((hg a).pow 2).mul hphase).integrableOn_Icc
      have hpoint (α : ℝ) :
          f a α ^ 2 * e (-(n * α)) - g a α ^ 2 * e (-(n * α)) =
            (f a α - g a α) * (f a α + g a α) * e (-(n * α)) := by ring
      rw [← integral_sub hfi hgi]
      simp_rw [hpoint]
      calc
        _ ≤ ∫ α in eq25ArcCell X P a, ‖(f a α - g a α) * (f a α + g a α) * e (-(n * α))‖ :=
          norm_integral_le_integral_norm _
        _ = ∫ α in eq25ArcCell X P a, ‖f a α - g a α‖ * ‖f a α + g a α‖ := by
          simp only [norm_mul, he, mul_one]
        _ ≤ ∫ α in eq25ArcCell X P a, (tau * d a α + tau⁻¹ * u a α) / 2 := by
          apply setIntegral_mono_on
            (((hf a).sub (hg a)).norm.mul ((hf a).add (hg a)).norm).integrableOn_Icc
            (((continuous_const.mul (hd a)).add (continuous_const.mul (hu a))).div_const 2).integrableOn_Icc
            measurableSet_Icc
          intro α _
          let x := ‖f a α - g a α‖
          let y := ‖f a α + g a α‖
          change x * y ≤ (tau * x ^ 2 + tau⁻¹ * y ^ 2) / 2
          have hsq := mul_nonneg (inv_nonneg.mpr htau.le) (sq_nonneg (tau * x - y))
          have hid : tau⁻¹ * (tau * x - y) ^ 2 = tau * x ^ 2 - 2 * x * y + tau⁻¹ * y ^ 2 := by
            field_simp
            ring
          linarith only [hsq, hid]
        _ = _ := by
          rw [integral_div, integral_add, integral_const_mul, integral_const_mul]
          · exact (continuous_const.mul (hd a)).integrableOn_Icc
          · exact (continuous_const.mul (hu a)).integrableOn_Icc
    _ = _ := by rw [← sum_div, sum_add_distrib, ← mul_sum, ← mul_sum]

private lemma p08_additive_character_expansion_div_q9w2 {q : ℕ} [NeZero q]
    (e : AddChar (ZMod q) ℂ) {n : ZMod q} (hn : IsUnit n) :
    e n = ∑ χ : DirichletCharacter ℂ q, (gaussSum χ e / (q.totient : ℂ)) * χ n⁻¹ := by
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  have hexp : ∑ χ : DirichletCharacter ℂ q, χ n⁻¹ * gaussSum χ e = (q.totient : ℂ) * e n := by
    simp only [gaussSum, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ m : ZMod q, (∑ χ : DirichletCharacter ℂ q, χ n⁻¹ * χ m) * e m := by
        apply Finset.sum_congr rfl
        intro m _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro χ _
        ring
      _ = _ := by
        simp_rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hn]
        simp
  apply (mul_right_cancel₀ hφ)
  rw [Finset.sum_mul]
  have ht (χ : DirichletCharacter ℂ q) :
      (gaussSum χ e / (q.totient : ℂ)) * χ n⁻¹ * (q.totient : ℂ) =
        χ n⁻¹ * gaussSum χ e := by
    field_simp
  simp_rw [ht]
  simpa only [mul_comm] using hexp.symm

private lemma p08_rational_center_phase_q9w2 (q : ℕ) [NeZero q] (a m : ℕ) :
    e ((m : ℝ) * (a / q)) = ZMod.stdAddChar.mulShift (a : ZMod q) (m : ZMod q) := by
  rw [AddChar.mulShift_apply, show (a : ZMod q) * m = ((a * m : ℕ) : ℤ) by push_cast; rfl,
    ZMod.stdAddChar_coe]
  unfold e
  congr 1
  push_cast
  ring

private lemma p08_prime_arc_dissection_q9w2 (q : ℕ) [NeZero q] (a X : ℕ) (Y η : ℝ)
    (hq : (q : ℝ) ≤ Y) :
    (∑ m ∈ range (X+1), ((if m.Prime ∧ Y < m then ArithmeticFunction.vonMangoldt m else 0 : ℝ) : ℂ) *
      e (m * ((a : ℝ) / q + η))) = eq25PrimitivePrimeArc q a X Y η := by
  classical
  unfold eq25PrimitivePrimeArc
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  by_cases h : m.Prime ∧ Y < m
  · have hm : q < m := by exact_mod_cast hq.trans_lt h.2
    have hcop := h.1.coprime_iff_not_dvd.mpr (fun hd => hm.not_ge (Nat.le_of_dvd (NeZero.pos q) hd))
    have hu := (ZMod.isUnit_iff_coprime m q).mpr hcop
    have hχ (χ : DirichletCharacter ℂ q) :
        χ⁻¹.primitiveCharacter (m : ZMod χ⁻¹.conductor) = χ ((m : ZMod q)⁻¹) := by
      have hh := χ⁻¹.primitiveCharacter_apply_of_isCoprime (a := (m : ℤ))
        (Nat.isCoprime_iff_coprime.mpr hcop)
      simp only [Int.cast_natCast] at hh
      rw [hh, MulChar.inv_apply, ← hu.unit_spec, Ring.inverse_unit, ZMod.inv_coe_unit]
    have hh := p08_additive_character_expansion_div_q9w2
      (ZMod.stdAddChar.mulShift (a : ZMod q)) hu
    have he (u v : ℝ) : e (u + v) = e u * e v := by
      unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [ite_eq_left h, mul_add, he, p08_rational_center_phase_q9w2, hh]
    simp only [ite_eq_left h, hχ, mul_sum, sum_mul]
    apply sum_congr rfl
    intro χ _
    ring
  · simp [h]

private lemma p08_arc_enclosure_q9w2 {X P : ℝ} (hP : 0 < P) (hPX : P ≤ X) :
    majorArcs X P ⊆ Set.Icc (-1 : ℝ) 2 := by
  rintro α ⟨q, a, hq, -, -, haq, -, hlo, hhi⟩
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hpos : (0 : ℝ) < q := by linarith
  have hQ : 1 ≤ X / P := (one_le_div hP).2 hPX
  have hw : 1 / ((q : ℝ) * (X / P)) ≤ 1 :=
    one_div_le_one_div_of_le zero_lt_one (one_le_mul_of_one_le_of_one_le hq' hQ) |>.trans_eq (by norm_num)
  have ha : (a : ℝ) / q ≤ 1 := (div_le_one hpos).2 (by exact_mod_cast haq)
  exact ⟨by linarith [show 0 ≤ (a : ℝ) / q by positivity], by linarith⟩

private lemma p08_major_arcs_cells_q9w2 {X P : ℝ} (hX : 0 < X) (hP : 0 < P) :
    majorArcs X P = ⋃ t ∈ eq25ArcIndices P, eq25ArcCell X P t := by
  ext α
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨q, a, hq, hqP, ha, haq, hc, hl, hr⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    have hd := Nat.le_floor hqP
    refine ⟨(d,a), mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),
      mem_Icc.mpr ⟨ha, haq.trans hd⟩⟩, haq, hc⟩, ?_⟩
    change _ ≤ α ∧ α ≤ _
    push_cast at hl hr
    constructor
    · convert hl using 1; field_simp
    · convert hr using 1; field_simp
  · rintro ⟨⟨d,a⟩, hm, hl, hr⟩
    obtain ⟨hm, haq, hc⟩ := mem_filter.mp hm
    obtain ⟨hd, ha⟩ := mem_product.mp hm
    have hq := mem_range.mp hd
    refine ⟨d+1, a, by omega, (by exact_mod_cast (show d+1 ≤ ⌊P⌋₊ by omega) : ((d+1 : ℕ) : ℝ) ≤ ⌊P⌋₊).trans
      (Nat.floor_le hP.le), (mem_Icc.mp ha).1, haq, hc, ?_, ?_⟩
    · push_cast; convert hl using 1; field_simp
    · push_cast; convert hr using 1; field_simp

private lemma p08_major_cells_disjoint_q9w2 {X P : ℝ} (hX : 0 < X) (hP : 0 < P) (hsep : 2*P^2 < X) :
    Set.PairwiseDisjoint (eq25ArcIndices P : Set (ℕ × ℕ)) (eq25ArcCell X P) := by
  rintro ⟨d,a⟩ hda ⟨f,b⟩ hfb hne
  obtain ⟨hd, _, hac, hcop⟩ := show d < ⌊P⌋₊ ∧ a ∈ Icc 1 ⌊P⌋₊ ∧ a ≤ d+1 ∧ a.Coprime (d+1) by
    simpa [eq25ArcIndices, and_assoc] using hda
  obtain ⟨hf, _, hbc, hcop'⟩ := show f < ⌊P⌋₊ ∧ b ∈ Icc 1 ⌊P⌋₊ ∧ b ≤ f+1 ∧ b.Coprime (f+1) by
    simpa [eq25ArcIndices, and_assoc] using hfb
  let q := d+1
  let s := f+1
  have hq : (q : ℝ) ≤ P := (show (q : ℝ) ≤ (⌊P⌋₊ : ℕ) by exact_mod_cast (show q ≤ ⌊P⌋₊ by dsimp [q]; omega)).trans (Nat.floor_le hP.le)
  have hs : (s : ℝ) ≤ P := (show (s : ℝ) ≤ (⌊P⌋₊ : ℕ) by exact_mod_cast (show s ≤ ⌊P⌋₊ by dsimp [s]; omega)).trans (Nat.floor_le hP.le)
  have hqp : (0:ℝ) < q := by dsimp [q]; positivity
  have hsp : (0:ℝ) < s := by dsimp [s]; positivity
  have hsmall : P/X * (q+s : ℝ) < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one hX]
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hq hs) hP.le, hsep]
  apply Set.disjoint_left.mpr
  intro α hα hβ
  have hc (g c : ℕ) (h : α ∈ eq25ArcCell X P (g,c)) :
      (c : ℝ) - P/X ≤ α*((g+1 : ℕ) : ℝ) ∧ α*((g+1 : ℕ) : ℝ) ≤ c+P/X := by
    obtain ⟨hl, hr⟩ := h
    push_cast
    exact ⟨(div_le_iff₀ (by positivity)).mp hl, (le_div_iff₀ (by positivity)).mp hr⟩
  have h1 := hc d a hα
  have h2 := hc f b hβ
  change _ ≤ α*(q : ℝ) ∧ α*(q : ℝ) ≤ _ at h1
  change _ ≤ α*(s : ℝ) ∧ α*(s : ℝ) ≤ _ at h2
  have hleft : a*s < b*q+1 := by
    exact_mod_cast (show (a:ℝ)*s < b*q+1 by
      nlinarith only [mul_le_mul_of_nonneg_right h1.1 hsp.le, mul_le_mul_of_nonneg_right h2.2 hqp.le,hsmall])
  have hright : b*q < a*s+1 := by
    exact_mod_cast (show (b:ℝ)*q < a*s+1 by
      nlinarith only [mul_le_mul_of_nonneg_right h2.1 hqp.le, mul_le_mul_of_nonneg_right h1.2 hsp.le,hsmall])
  have he : a*s = b*q := by omega
  have hqs : q = s := Nat.dvd_antisymm
    (hcop.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left q b))
    (hcop'.symm.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left s a))
  have hab : a = b := Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_succ f) (by simpa only [hqs] using he)
  apply hne
  exact Prod.ext (by dsimp [q,s] at hqs; omega) hab

open AddCircle LeanLab.ExceptionalSet.PintzAlthofer2026Bessel in
private lemma p08_interval_energy_q9w2 (M : ℕ) (a : ℕ → ℂ) (s : ℝ) :
    ∫ α in s..s + 1, ‖∑ m ∈ range (M + 1), a m * e (m * α)‖ ^ 2 =
      ∑ m ∈ range (M + 1), ‖a m‖ ^ 2 := by
  let F (α : ℝ) := ∑ m ∈ range (M + 1), a m * e (m * α)
  change (∫ α in s..s + 1, ‖F α‖ ^ 2) = _
  rw [← MinorBessel.integral_norm_sq_liftIoc]
  have h : liftIoc 1 s F = trig a M := by
    funext t
    let y := (equivIoc 1 s t : ℝ)
    have ht : (y : AddCircle (1 : ℝ)) = t := coe_equivIoc
    change F y = trig a M t
    rw [← ht]
    unfold F trig
    refine sum_congr rfl fun m _ => ?_
    rw [fourier_coe_apply]
    unfold e
    congr 2
    push_cast
    ring
  rw [h, LeanLab.ExceptionalSet.PintzAlthofer2026Sup.parseval_trig]

private lemma p08_enclosure_energy_q9w2 (M : ℕ) (a : ℕ → ℂ) :
    ∫ α in Set.Icc (-1 : ℝ) 2, ‖∑ m ∈ range (M + 1), a m * e (m * α)‖ ^ 2 =
      3 * ∑ m ∈ range (M + 1), ‖a m‖ ^ 2 := by
  let F (α : ℝ) := ‖∑ m ∈ range (M + 1), a m * e (m * α)‖ ^ 2
  have hF : Continuous F := by
    dsimp [F]
    unfold e
    fun_prop
  change (∫ α in Set.Icc _ _, F α) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have h (s : ℝ) : (∫ α in s..s + 1, F α) = _ := p08_interval_energy_q9w2 M a s
  have h1 := h (-1)
  have h2 := h 0
  have h3 := h 1
  norm_num at h1 h2 h3
  rw [← intervalIntegral.integral_add_adjacent_intervals (a := -1) (b := 0) (c := 2)
    (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := 1) (c := 2)
    (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _), h1, h2, h3]
  ring

/-- LEAF: Step 2 of the proof: dissecting the primitive prime arc and
applying Parseval on the enclosed interval bounds the squared norm of
the prime arc sum over all reduced cells by a constant times X log X. -/
theorem p08_leaf_prime_arc_energy {X : ℕ} (hX : 1 ≤ X) {P Y : ℝ}
    (hP : 0 < P) (hPX : P ≤ (X : ℝ)) (hsep : 2 * P ^ 2 < (X : ℝ)) (hcut : P ≤ Y) :
    (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
      ‖eq25PrimitivePrimeArc (t.1 + 1) t.2 X Y
        (α - (t.2 : ℝ) / (t.1 + 1))‖ ^ 2) ≤
      18 * (X : ℝ) * Real.log (X : ℝ) := by
  classical
  have hX0 : 0 < (X : ℝ) := by exact_mod_cast zero_lt_one.trans_le hX
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  let w (m : ℕ) : ℂ := ((if m.Prime ∧ Y < m then ArithmeticFunction.vonMangoldt m else 0 : ℝ) : ℂ)
  let F (α : ℝ) := ∑ m ∈ range (X + 1), w m * e (m * α)
  have hF : Continuous F := by unfold F e; fun_prop
  have heq (t : ℕ × ℕ) (ht : t ∈ eq25ArcIndices P) (α : ℝ) :
      eq25PrimitivePrimeArc (t.1 + 1) t.2 X Y
        (α - (t.2 : ℝ) / (t.1 + 1)) = F α := by
    have hden := mem_range.mp (mem_product.mp (mem_filter.mp ht).1).1
    have htP : ((t.1 + 1 : ℕ) : ℝ) ≤ P :=
      (show ((t.1 + 1 : ℕ) : ℝ) ≤ ⌊P⌋₊ by exact_mod_cast (show t.1 + 1 ≤ ⌊P⌋₊ by omega)).trans
        (Nat.floor_le hP.le)
    have hp := p08_prime_arc_dissection_q9w2 (t.1 + 1) t.2 X Y
      (α - (t.2 : ℝ) / (t.1 + 1)) (htP.trans hcut)
    push_cast at hp
    rw [add_sub_cancel] at hp
    exact hp.symm
  calc
    _ = ∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖F α‖ ^ 2 := by
      apply sum_congr rfl
      intro t ht
      apply setIntegral_congr_fun measurableSet_Icc
      intro α _
      dsimp only
      rw [heq t ht α]
    _ = ∫ α in majorArcs X P, ‖F α‖ ^ 2 := by
      have hcont : Continuous (fun α => ‖F α‖ ^ 2) := hF.norm.pow 2
      rw [p08_major_arcs_cells_q9w2 hX0 hP,
        integral_biUnion_finset (s := eq25ArcCell X P) (μ := volume) _
        (fun _ _ => measurableSet_Icc) (p08_major_cells_disjoint_q9w2 hX0 hP hsep)
        (fun _ _ => hcont.integrableOn_Icc)]
    _ ≤ ∫ α in Set.Icc (-1 : ℝ) 2, ‖F α‖ ^ 2 := by
      have hcont : Continuous (fun α => ‖F α‖ ^ 2) := hF.norm.pow 2
      exact setIntegral_mono_set hcont.integrableOn_Icc
        (.of_forall fun _ => sq_nonneg _) (p08_arc_enclosure_q9w2 hP hPX).eventuallyLE
    _ = 3 * ∑ m ∈ range (X + 1), ‖w m‖ ^ 2 := p08_enclosure_energy_q9w2 X w
    _ ≤ 3 * ∑ m ∈ range (X + 1), ArithmeticFunction.vonMangoldt m ^ 2 := by
      apply mul_le_mul_of_nonneg_left (sum_le_sum fun m _ => ?_) (by norm_num)
      unfold w
      split_ifs <;> simp [Complex.norm_real, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    _ ≤ _ := by
      have hvm := MinorBessel.sum_vonMangoldt_sq_le hX1
      rw [Nat.floor_natCast] at hvm
      have h4 : log 4 ≤ 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
        norm_num only [Nat.cast_ofNat]
        linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine mul_le_mul_of_nonneg_left hvm (by norm_num) |>.trans ?_
      calc
        _ ≤ 3 * ((2 + 4) * X * log X) := by gcongr
        _ = _ := by ring

/-- LEAF: Step 3 of the proof: expanding the companion squared norm
bounds its cell energy by eight times the prime arc energy plus twice
the residual energy. -/
theorem p08_leaf_companion_energy {X : ℕ} (hX : 1 ≤ X) {P Y : ℝ}
    (hP : 0 < P) (hPX : P ≤ (X : ℝ)) (hsep : 2 * P ^ 2 < (X : ℝ)) (hcut : P ≤ Y)
    (g : ℕ × ℕ → ℝ → ℂ) (hg : ∀ t, Continuous (g t)) :
    (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
      ‖eq25PrimitivePrimeArc (t.1 + 1) t.2 X Y
          (α - (t.2 : ℝ) / (t.1 + 1)) + g t α‖ ^ 2) ≤
      8 * (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
        ‖eq25PrimitivePrimeArc (t.1 + 1) t.2 X Y
            (α - (t.2 : ℝ) / (t.1 + 1))‖ ^ 2) +
      2 * (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
        ‖eq25PrimitivePrimeArc (t.1 + 1) t.2 X Y
            (α - (t.2 : ℝ) / (t.1 + 1)) - g t α‖ ^ 2) := by
  classical
  let f : ℕ × ℕ → ℝ → ℂ := fun t α =>
    eq25PrimitivePrimeArc (t.1 + 1) t.2 X Y (α - (t.2 : ℝ) / (t.1 + 1))
  have hf : ∀ t, Continuous (f t) := by
    intro t
    dsimp [f]
    unfold eq25PrimitivePrimeArc e
    fun_prop
  have hcell (t : ℕ × ℕ) :
      (∫ α in eq25ArcCell X P t, ‖f t α + g t α‖ ^ 2) ≤
        8 * (∫ α in eq25ArcCell X P t, ‖f t α‖ ^ 2) +
          2 * (∫ α in eq25ArcCell X P t, ‖f t α - g t α‖ ^ 2) := by
    have h1 : Continuous (fun α => 8 * ‖f t α‖ ^ 2) :=
      continuous_const.mul ((hf t).norm.pow 2)
    have h2 : Continuous (fun α => 2 * ‖f t α - g t α‖ ^ 2) :=
      continuous_const.mul (((hf t).sub (hg t)).norm.pow 2)
    have hi1 : IntegrableOn (fun α => 8 * ‖f t α‖ ^ 2) (eq25ArcCell X P t) :=
      h1.integrableOn_Icc
    have hi2 : IntegrableOn (fun α => 2 * ‖f t α - g t α‖ ^ 2) (eq25ArcCell X P t) :=
      h2.integrableOn_Icc
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi1 hi2]
    apply setIntegral_mono_on (((hf t).add (hg t)).norm.pow 2).integrableOn_Icc
      (h1.add h2).integrableOn_Icc measurableSet_Icc
    intro α _
    change ‖f t α + g t α‖ ^ 2 ≤ 8 * ‖f t α‖ ^ 2 + 2 * ‖f t α - g t α‖ ^ 2
    have hnorm : ‖f t α + g t α‖ ≤ 2 * ‖f t α‖ + ‖f t α - g t α‖ := by
      rw [show f t α + g t α = (2 : ℂ) * f t α - (f t α - g t α) by ring]
      simpa [norm_mul] using norm_sub_le ((2 : ℂ) * f t α) (f t α - g t α)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    nlinarith only [hsq, sq_nonneg (2 * ‖f t α‖ - ‖f t α - g t α‖)]
  calc
    _ ≤ ∑ t ∈ eq25ArcIndices P, (8 * (∫ α in eq25ArcCell X P t, ‖f t α‖ ^ 2) +
          2 * (∫ α in eq25ArcCell X P t, ‖f t α - g t α‖ ^ 2)) := sum_le_sum fun t _ => hcell t
    _ = 8 * (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖f t α‖ ^ 2) +
        2 * (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖f t α - g t α‖ ^ 2) := by
      simp only [sum_add_distrib, mul_sum]

/-- LEAF: Step 4 of the proof: explicit formula truncation, tall-mode
energy bounds, the zero-family count and the conductor gap give a far
residual energy estimate with exponential decay in H, a square-root
height factor and a power saving. -/
theorem p08_leaf_far_residual_energy :
    ∃ c A H0 T0 : ℝ, 0 < c ∧ 0 < A ∧
      ∀ H T : ℝ, max 1 H0 ≤ H → max 1 T0 ≤ T →
        ∀ (κ : ℝ) (M : ℕ), 0 < κ →
          ∃ (ε σ : ℝ) (X0 : ℕ), 0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < σ ∧
            ∀ X : ℕ, X0 ≤ X → ∀ P : ℝ,
              ((X : ℝ) + 1) ^ (0.4 : ℝ) ≤ P → P ≤ (X : ℝ) ^ (0.41 : ℝ) →
              ∀ (K : ℕ) (r : Fin (K + 1) → ℕ)
                (χ : (i : Fin (K + 1)) → DirichletCharacter ℂ (r i))
                (ρ : Fin (K + 1) → ℂ),
                r 0 = 1 → χ 0 = 1 → ρ 0 = 1 →
                (∀ i, i ≠ 0 → (⟨r i, χ i, ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) ∈
                  EZero X H T P) →
                (∀ w ∈ EZero X H T P,
                  ((univ.erase (0 : Fin (K + 1))).filter fun i =>
                    (⟨r i, χ i, ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) = w).card =
                      analyticOrderNatAt (Lfun w.2.1) w.2.2) →
                K ≤ M →
                (∀ i j, (Nat.lcm (r i) (r j) : ℝ) ≤ P →
                  (Nat.lcm (r i) (r j) : ℝ) ≤ P * (X : ℝ) ^ (-κ)) →
                ∀ n : ℕ, Even n → (X : ℝ) / 2 ≤ n → (n : ℝ) ≤ X →
                  (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
                    ‖eq25PrimitivePrimeArc (t.1 + 1) t.2 X ((X : ℝ) ^ (1 - ε))
                        (α - (t.2 : ℝ) / (t.1 + 1)) -
                      ∑ i, Aw i * eq25CellCoefficient836 t (χ i) *
                        eq25ZeroMode836 X ε (ρ i) (α - (t.2 : ℝ) / (t.1 + 1))‖ ^ 2) ≤
                    A * (1 + sing n) * (X * Real.exp (-c * H) + X / √T) *
                      (X : ℝ) ^ (-σ) / Real.log (X : ℝ) := by
  sorry

private theorem p08_cont_prime_arc (q : ℕ) [NeZero q] (a X : ℕ) (Y : ℝ) :
    Continuous (fun η : ℝ => eq25PrimitivePrimeArc q a X Y η) := by
  unfold eq25PrimitivePrimeArc e
  fun_prop

private theorem p08_cont_zero_mode (X : ℕ) (ε : ℝ) (ρ : ℂ) :
    Continuous (fun η : ℝ => eq25ZeroMode836 X ε ρ η) := by
  unfold eq25ZeroMode836 e
  fun_prop

private theorem p08_sing_nonneg (n : ℕ) : 0 ≤ sing n := by
  unfold sing
  refine tprod_nonneg fun p => ?_
  have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
  split_ifs
  · exact div_nonneg (by linarith) (by linarith)
  · have h1 : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact h1
    linarith

private theorem p08_sep_of_range {X : ℕ} (hX64n : 64 ≤ X) {P : ℝ}
    (hPlo : ((X : ℝ) + 1) ^ (0.4 : ℝ) ≤ P) (hPhi : P ≤ (X : ℝ) ^ (0.41 : ℝ)) :
    2 * P ^ 2 < (X : ℝ) := by
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le one_pos hX1
  have hX64 : (64 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX64n
  have hPpos : 0 < P := by
    apply lt_of_lt_of_le ?_ hPlo
    exact Real.rpow_pos_of_pos (by positivity) _
  have hPow2 : (2 : ℝ) < (X : ℝ) ^ (0.18 : ℝ) := by
    have h1 : (2 : ℝ) < (2 : ℝ) ^ (1.08 : ℝ) := by
      simpa [Real.rpow_one] using
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
          (by norm_num : (1 : ℝ) < 1.08)
    have h2 : ((2 : ℝ) ^ (1.08 : ℝ)) = (64 : ℝ) ^ (0.18 : ℝ) := by
      rw [show (1.08 : ℝ) = ((6 : ℕ) : ℝ) * 0.18 by norm_num,
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h2six : (2 : ℝ) ^ (((6 : ℕ) : ℝ)) = 64 := by
        rw [Real.rpow_natCast]
        norm_num
      rw [h2six]
    calc (2 : ℝ) < (2 : ℝ) ^ (1.08 : ℝ) := h1
      _ = (64 : ℝ) ^ (0.18 : ℝ) := h2
      _ ≤ (X : ℝ) ^ (0.18 : ℝ) := Real.rpow_le_rpow (by norm_num) hX64 (by norm_num)
  have hP2 : P ^ 2 ≤ ((X : ℝ) ^ (0.41 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hPpos.le hPhi 2
  have hP2' : P ^ 2 ≤ (X : ℝ) ^ (0.82 : ℝ) := by
    calc P ^ 2 = P ^ ((2 : ℝ)) := (Real.rpow_natCast P 2).symm
      _ ≤ ((X : ℝ) ^ (0.41 : ℝ)) ^ ((2 : ℝ)) :=
          Real.rpow_le_rpow hPpos.le hPhi (by norm_num)
      _ = (X : ℝ) ^ (0.41 * (2 : ℝ)) := (Real.rpow_mul hXpos.le 0.41 2).symm
      _ = (X : ℝ) ^ (0.82 : ℝ) := by norm_num
  have hmul : 2 * (X : ℝ) ^ (0.82 : ℝ) < (X : ℝ) ^ (0.18 : ℝ) * (X : ℝ) ^ (0.82 : ℝ) := by
    exact mul_lt_mul_of_pos_right hPow2 (Real.rpow_pos_of_pos hXpos _)
  have hsum : (X : ℝ) ^ (0.18 : ℝ) * (X : ℝ) ^ (0.82 : ℝ) = (X : ℝ) := by
    rw [← Real.rpow_add hXpos (0.18 : ℝ) (0.82 : ℝ)]
    norm_num
  calc 2 * P ^ 2 ≤ 2 * (X : ℝ) ^ (0.82 : ℝ) :=
        mul_le_mul_of_nonneg_left hP2' (by norm_num)
    _ < (X : ℝ) ^ (0.18 : ℝ) * (X : ℝ) ^ (0.82 : ℝ) := hmul
    _ = (X : ℝ) := hsum

private theorem p08_scalar_algebra (X σ A W Efar Esum tau : ℝ)
    (hX : (1 : ℝ) ≤ X) (hσ : 0 < σ) (hlog1 : (1 : ℝ) ≤ Real.log X)
    (hA : 0 < A) (hW : 0 ≤ W)
    (htau : tau = X ^ σ * Real.log X)
    (hEfar : Efar ≤ A * W * X ^ (-σ) / Real.log X)
    (hEsum : Esum ≤ 144 * X * Real.log X + 2 * Efar) :
    (tau * Efar + tau⁻¹ * Esum) / 2 ≤ 3 * A / 2 * W + 72 * X ^ (1 - σ) := by
  rw [htau]
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hlogpos : 0 < Real.log X := lt_of_lt_of_le zero_lt_one hlog1
  have hsigpos : 0 < X ^ σ := Real.rpow_pos_of_pos hXpos σ
  have htau_pos : 0 < X ^ σ * Real.log X := mul_pos hsigpos hlogpos
  have hXmulneg : X ^ σ * X ^ (-σ) = 1 := by
    rw [Real.rpow_neg hXpos.le σ]
    field_simp [ne_of_gt hsigpos]
  have hTerm1 : (X ^ σ * Real.log X) * (A * W * X ^ (-σ) / Real.log X) = A * W := by
    calc (X ^ σ * Real.log X) * (A * W * X ^ (-σ) / Real.log X)
        = (A * W) * (X ^ σ * X ^ (-σ)) * (Real.log X / Real.log X) := by ring
      _ = (A * W) * 1 * 1 := by rw [hXmulneg, div_self hlogpos.ne']
      _ = A * W := by ring
  have hfarTerm : (X ^ σ * Real.log X) * Efar ≤ A * W := by
    have hm := mul_le_mul_of_nonneg_left hEfar htau_pos.le
    exact hm.trans_eq hTerm1
  have hX1sub : X ^ (1 - σ) = X * X ^ (-σ) := by
    rw [show (1 - σ : ℝ) = 1 + (-σ) by ring, Real.rpow_add hXpos 1 (-σ), Real.rpow_one]
  have hlogsq : (1 : ℝ) ≤ (Real.log X) ^ 2 := by
    have hl0 : 0 ≤ Real.log X := hlogpos.le
    have := mul_le_mul hlog1 hlog1 (by norm_num : (0 : ℝ) ≤ 1) hl0
    simpa [pow_two] using this
  have hXneg2 : X ^ (-2 * σ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hX (by nlinarith [hσ])
  have hfrac : X ^ (-2 * σ) / (Real.log X) ^ 2 ≤ 1 := by
    rw [div_le_one (by linarith [hlogsq])]
    exact hXneg2.trans hlogsq
  have hnonneg : 0 ≤ 2 * A * W :=
    mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA.le) hW
  have hW2 : 2 * A * W * (X ^ (-2 * σ) / (Real.log X) ^ 2) ≤ 2 * A * W := by
    have := mul_le_mul_of_nonneg_left hfrac hnonneg
    simpa [mul_assoc] using this
  have hfirst : (X ^ σ * Real.log X)⁻¹ * (144 * X * Real.log X) =
      144 * X ^ (1 - σ) := by
    rw [mul_inv_rev]
    calc ((Real.log X)⁻¹ * (X ^ σ)⁻¹) * (144 * X * Real.log X)
        = 144 * (X * (X ^ σ)⁻¹) * ((Real.log X)⁻¹ * Real.log X) := by ring
      _ = 144 * (X * (X ^ σ)⁻¹) * 1 := by rw [inv_mul_cancel₀ hlogpos.ne']
      _ = 144 * (X * X ^ (-σ)) := by
            rw [← Real.rpow_neg hXpos.le σ]
            ring
      _ = 144 * X ^ (1 - σ) := by rw [hX1sub]
  have heq : (X ^ σ * Real.log X)⁻¹ *
      (2 * (A * W * X ^ (-σ) / Real.log X)) =
      2 * A * W * (X ^ (-2 * σ) / (Real.log X) ^ 2) := by
    rw [mul_inv_rev]
    have hpow : (X ^ σ)⁻¹ = X ^ (-σ) := (Real.rpow_neg hXpos.le σ).symm
    rw [hpow]
    simp_rw [div_eq_mul_inv]
    have hlog2 : ((Real.log X) ^ 2)⁻¹ =
        (Real.log X)⁻¹ * (Real.log X)⁻¹ := by
      rw [show (Real.log X) ^ 2 = Real.log X * Real.log X by ring,
        mul_inv_rev, mul_comm]
    have hpow2 : X ^ (-2 * σ) = X ^ (-σ) * X ^ (-σ) := by
      rw [← Real.rpow_add hXpos (-σ) (-σ)]
      congr 1
      ring
    rw [hlog2, hpow2]
    ring
  have hsumTerm : (X ^ σ * Real.log X)⁻¹ * Esum ≤ 144 * X ^ (1 - σ) + 2 * A * W := by
    have hm := mul_le_mul_of_nonneg_left hEsum (inv_nonneg.mpr htau_pos.le)
    have hsplit : (X ^ σ * Real.log X)⁻¹ *
        (144 * X * Real.log X + 2 * Efar) =
        (X ^ σ * Real.log X)⁻¹ * (144 * X * Real.log X) +
        (X ^ σ * Real.log X)⁻¹ * (2 * Efar) := by ring
    have hsecond : (X ^ σ * Real.log X)⁻¹ * (2 * Efar) ≤ 2 * A * W := by
      have h2 : 2 * Efar ≤ 2 * (A * W * X ^ (-σ) / Real.log X) := by linarith
      have hm2 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr htau_pos.le)
      have heq2 : (X ^ σ * Real.log X)⁻¹ *
          (2 * (A * W * X ^ (-σ) / Real.log X)) =
          2 * A * W * (X ^ (-2 * σ) / (Real.log X) ^ 2) := by
        simpa [mul_assoc] using heq
      refine hm2.trans ?_
      rw [heq2]
      exact hW2
    refine hm.trans ?_
    rw [hsplit, hfirst]
    exact add_le_add (le_refl (144 * X ^ (1 - σ))) hsecond
  calc ((X ^ σ * Real.log X) * Efar + (X ^ σ * Real.log X)⁻¹ * Esum) / 2
      ≤ (A * W + (144 * X ^ (1 - σ) + 2 * A * W)) / 2 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact add_le_add hfarTerm hsumTerm
    _ = 3 * A / 2 * W + 72 * X ^ (1 - σ) := by ring

/-- CONDITIONAL ON the four LEAF sorries above. The split assembly: the
target statement follows from the four leaves by the cell energy
comparison, the companion and prime energy bounds, and the far residual
estimate. -/
theorem p08_truncation_estimate_split :
    ∃ c B H0 T0 : ℝ, 0 < c ∧
      ∀ H T : ℝ, max 1 H0 ≤ H → max 1 T0 ≤ T → ∀ (κ : ℝ) (M : ℕ), 0 < κ →
        ∃ (ε σ D : ℝ) (X0 : ℕ), 0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < σ ∧ 0 ≤ D ∧
          ∀ X : ℕ, X0 ≤ X →
            ∀ P : ℝ, ((X : ℝ) + 1) ^ (0.4 : ℝ) ≤ P → P ≤ (X : ℝ) ^ (0.41 : ℝ) →
              ∀ (K : ℕ) (r : Fin (K + 1) → ℕ)
                (χ : (i : Fin (K + 1)) → DirichletCharacter ℂ (r i)) (ρ : Fin (K + 1) → ℂ),
                r 0 = 1 → χ 0 = 1 → ρ 0 = 1 →
                (∀ i, i ≠ 0 → (⟨r i, χ i, ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) ∈
                  EZero X H T P) →
                (∀ w ∈ EZero X H T P,
                  ((univ.erase (0 : Fin (K + 1))).filter fun i =>
                    (⟨r i, χ i, ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) = w).card =
                      analyticOrderNatAt (Lfun w.2.1) w.2.2) →
                K ≤ M →
                (∀ i j, (Nat.lcm (r i) (r j) : ℝ) ≤ P →
                  (Nat.lcm (r i) (r j) : ℝ) ≤ P * (X : ℝ) ^ (-κ)) →
                ∀ n : ℕ, Even n → (X : ℝ) / 2 ≤ n → (n : ℝ) ≤ X →
                  ‖(∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
                    (eq25PrimitivePrimeArc (t.1 + 1) t.2 X ((X : ℝ) ^ (1 - ε))
                      (α - (t.2 : ℝ) / (t.1 + 1))) ^ 2 * e (-(n * α))) -
                    ∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
                      (∑ i, Aw i * eq25CellCoefficient836 t (χ i) *
                        eq25ZeroMode836 X ε (ρ i) (α - (t.2 : ℝ) / (t.1 + 1))) ^ 2 *
                          e (-(n * α))‖ ≤
                    B * (1 + sing n) * (X * Real.exp (-c * H) + X / √T) + D * X ^ (1 - σ) := by
  obtain ⟨c, A, H0, T0, hc, hA, hfar⟩ := p08_leaf_far_residual_energy
  refine ⟨c, 3 * A / 2, H0, T0, hc, ?_⟩
  intro H T hH hT κ M hκ
  obtain ⟨ε, σ, Xr, hε, hε2, hσ, hfar'⟩ := hfar H T hH hT κ M hκ
  refine ⟨ε, σ, 72, max Xr 64, hε, hε2, hσ, by norm_num, ?_⟩
  intro X hX P hPlo hPhi K r χ ρ hr0 hχ0 hρ0 hmem hfib hKM hgap n heven hnlo hnhi
  have hXr : Xr ≤ X := (le_max_left _ _).trans hX
  have hX64n : 64 ≤ X := (le_max_right _ _).trans hX
  have hX1n : 1 ≤ X := by omega
  have hX3n : 3 ≤ X := by omega
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1n
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le one_pos hX1
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
    have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
      rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3)]
      exact Real.exp_one_lt_three.le
    have h3X : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3n
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3X
    simpa using hlog3.trans this
  let Y : ℝ := (X : ℝ) ^ (1 - ε)
  let f : ℕ × ℕ → ℝ → ℂ := fun t α =>
    eq25PrimitivePrimeArc (t.1 + 1) t.2 X Y (α - (t.2 : ℝ) / (t.1 + 1))
  let g : ℕ × ℕ → ℝ → ℂ := fun t α =>
    ∑ i, Aw i * eq25CellCoefficient836 t (χ i) *
      eq25ZeroMode836 X ε (ρ i) (α - (t.2 : ℝ) / (t.1 + 1))
  have hf : ∀ t, Continuous (f t) := by
    intro t
    dsimp [f]
    exact (p08_cont_prime_arc (t.1 + 1) t.2 X Y).comp (by fun_prop)
  have hg : ∀ t, Continuous (g t) := by
    intro t
    dsimp [g]
    refine continuous_finsetSum _ fun i _ => ?_
    exact continuous_const.mul ((p08_cont_zero_mode X ε (ρ i)).comp (by fun_prop))
  have hPpos : 0 < P := by
    apply lt_of_lt_of_le ?_ hPlo
    exact Real.rpow_pos_of_pos (by positivity) _
  have hPX : P ≤ (X : ℝ) := by
    have hpow : (X : ℝ) ^ (0.41 : ℝ) ≤ (X : ℝ) := by
      simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (0.41 : ℝ) ≤ 1)
    exact hPhi.trans hpow
  have hcut : P ≤ Y := by
    have hexp : (0.41 : ℝ) ≤ 1 - ε := by linarith
    have hpow : (X : ℝ) ^ (0.41 : ℝ) ≤ (X : ℝ) ^ (1 - ε) :=
      Real.rpow_le_rpow_of_exponent_le hX1 hexp
    exact hPhi.trans hpow
  have hsep : 2 * P ^ 2 < (X : ℝ) := p08_sep_of_range hX64n hPlo hPhi
  have hPrime := p08_leaf_prime_arc_energy hX1n hPpos hPX hsep hcut
  have hComp := p08_leaf_companion_energy hX1n hPpos hPX hsep hcut g hg
  have hEsum : (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖f t α + g t α‖ ^ 2) ≤
      144 * (X : ℝ) * Real.log (X : ℝ) +
        2 * (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖f t α - g t α‖ ^ 2) := by
    have hp8 : 8 * (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
        ‖eq25PrimitivePrimeArc (t.1 + 1) t.2 X Y
            (α - (t.2 : ℝ) / (t.1 + 1))‖ ^ 2) ≤
        8 * (18 * (X : ℝ) * Real.log (X : ℝ)) :=
      mul_le_mul_of_nonneg_left hPrime (by norm_num)
    have hComp' : (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖f t α + g t α‖ ^ 2) ≤
        8 * (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
          ‖eq25PrimitivePrimeArc (t.1 + 1) t.2 X Y
              (α - (t.2 : ℝ) / (t.1 + 1))‖ ^ 2) +
        2 * (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖f t α - g t α‖ ^ 2) := hComp
    linarith
  have hFarE : (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖f t α - g t α‖ ^ 2) ≤
      A * (1 + sing n) * (X * Real.exp (-c * H) + X / √T) *
        (X : ℝ) ^ (-σ) / Real.log (X : ℝ) :=
    hfar' X hXr P hPlo hPhi K r χ ρ hr0 hχ0 hρ0 hmem hfib hKM hgap n heven hnlo hnhi
  let W : ℝ := (1 + sing n) * ((X : ℝ) * Real.exp (-c * H) + (X : ℝ) / √T)
  have hW : 0 ≤ W := by
    have hs : 0 ≤ 1 + sing n := by linarith [p08_sing_nonneg n]
    have hf0 : 0 ≤ (X : ℝ) * Real.exp (-c * H) + (X : ℝ) / √T := by
      have he : 0 ≤ Real.exp (-c * H) := (Real.exp_pos _).le
      have hX0 : 0 ≤ (X : ℝ) := Nat.cast_nonneg X
      have hsqrt : 0 ≤ √T := Real.sqrt_nonneg T
      have hdiv : 0 ≤ (X : ℝ) / √T := div_nonneg hX0 hsqrt
      exact add_nonneg (mul_nonneg hX0 he) hdiv
    exact mul_nonneg hs hf0
  have hEfarW : (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖f t α - g t α‖ ^ 2) ≤
      A * W * (X : ℝ) ^ (-σ) / Real.log (X : ℝ) := by
    refine hFarE.trans_eq ?_
    dsimp [W]
    ring
  let tau : ℝ := (X : ℝ) ^ σ * Real.log (X : ℝ)
  have htau : 0 < tau := by
    dsimp [tau]
    exact mul_pos (Real.rpow_pos_of_pos hXpos σ) (lt_of_lt_of_le zero_lt_one hlog1)
  have hCell := p08_leaf_cell_energy_comparison (X : ℝ) P n f g hf hg htau
  have hScalar := p08_scalar_algebra (X : ℝ) σ A W
    (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖f t α - g t α‖ ^ 2)
    (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, ‖f t α + g t α‖ ^ 2)
    tau hX1 hσ hlog1 hA hW rfl hEfarW hEsum
  have hmainBound : ‖(∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, f t α ^ 2 * e (-(n * α))) -
      ∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t, g t α ^ 2 * e (-(n * α))‖ ≤
      3 * A / 2 * W + 72 * (X : ℝ) ^ (1 - σ) := hCell.trans hScalar
  have hFinalEq : 3 * A / 2 * W + 72 * (X : ℝ) ^ (1 - σ) =
      3 * A / 2 * (1 + sing n) * (X * Real.exp (-c * H) + X / √T) +
        72 * (X : ℝ) ^ (1 - σ) := by
    dsimp [W]
    ring
  have hGoal : ‖(∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
      (eq25PrimitivePrimeArc (t.1 + 1) t.2 X ((X : ℝ) ^ (1 - ε))
        (α - (t.2 : ℝ) / (t.1 + 1))) ^ 2 * e (-(n * α))) -
      ∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
        (∑ i, Aw i * eq25CellCoefficient836 t (χ i) *
          eq25ZeroMode836 X ε (ρ i) (α - (t.2 : ℝ) / (t.1 + 1))) ^ 2 *
            e (-(n * α))‖ ≤
      3 * A / 2 * (1 + sing n) * (X * Real.exp (-c * H) + X / √T) +
        72 * (X : ℝ) ^ (1 - σ) := by
    refine hmainBound.trans_eq hFinalEq
  exact hGoal

end LeanLab.LPZ2007

/-
Kumchev and Liu 2007, P0088. The fourth term of display 28 on the low theta2 slice,
page 6 displays 25 and 26, with display 22 for T2.

The final theorem termD_low_theta has the exact statement of Task768e.leaf_termD_low_theta.
It is proved from two leaves stated in SPLIT_low_theta_termD_leaves.lean, namely hypothesis
A1.2 in its true form, called D1a, and the character expansion of display 25, called D25.
Besides these it uses the partial summation step abel_exponential, proved here, and display
22 for T2 from Task768w.t2_bound_wide.

Steps proved here, with no cited input beyond the two leaves.
pointwise_primeSum, display 25 and the line after it, in the form
norm of S1 at a/q plus beta, minus mu q over phi q times T1 at beta, at most
C sqrt q Y P^{-5} times 1 plus Y abs beta.
termD_low_theta, display 26. The integral over the inner major arcs is cut into the arcs
around a/q as in BlockSplit628.termA_eq_general. On each arc the pointwise bound and display
22 for T2 are multiplied, together with the trivial bound of 1 for the Gauss sum factor
S of q and a over phi q, from gaussS_norm_le.

The exponent. The integrand on an arc is at most C sqrt q Y^{3/2} P^{-5}, the arc has length
at most 2 P^3 over q Y, and there are at most q + 1 arcs for each q. Summing over q at most P
gives at most C Y^{1/2} P^{-2} times the sum of the quantities q + 1 over sqrt q, which is at
most 2 P^{3/2}. The result is Y^{1/2} P^{-1/2}, below Y^{1/2} P^{-1/4}. The square root
cancellation in D25 is what makes this work; the trivial bound with q in place of sqrt q
gives Y^{1/2} and is not enough.

The OCR of the paper and page 6 itself print P^{-10} in the line after display 25 and P^{-5}
in the integrand of display 26. This file uses P^{-5}, the exponent of hypothesis A1.2 on
page 5; with P^{-10} the final bound would be smaller still.

The leaf D1a states the true form of A1.2 and not the form with the smooth weight multiplied
by the character, see SPLIT_low_theta_termD_leaves.lean.

No paper error is claimed. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_block_inner_model_tail
import LeanLab.KumchevLiu2007.SPLIT_low_theta_T2_wide
import LeanLab.KumchevLiu2007.SPLIT_low_theta_termC
import LeanLab.KumchevLiu2007.SPLIT_low_theta_termD_leaves

namespace LeanLab.KumchevLiu2007.Task768d

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- For large X the sixth power of P, which is log X to the power B, is at most the window Y, page 4 display 14. -/
theorem ev_P6_le_Y {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → 3 ≤ X ∧ (Real.log X ^ B) ^ 6 ≤ windowY X ε := by
  have hlo := isLittleO_log_rpow_rpow_atTop (6 * B) (show (0:ℝ) < 7 / 12 by norm_num)
  have hb := hlo.bound (show (0:ℝ) < 1 by norm_num)
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.1 hb
  refine ⟨max X1 3, fun X hX => ?_⟩
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hXpos : 0 < X := by linarith
  have hX1' : 1 ≤ X := by linarith
  have hlog : 0 ≤ Real.log X := Real.log_nonneg hX1'
  refine ⟨hX3, ?_⟩
  have h := hX1 X ((le_max_left _ _).trans hX)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog _),
    Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _)] at h
  have hpow : (Real.log X ^ B) ^ 6 = Real.log X ^ (6 * B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog]; norm_num [mul_comm]
  rw [hpow]
  refine h.trans ?_
  rw [one_mul]
  unfold windowY
  exact Real.rpow_le_rpow_of_exponent_le hX1' (by linarith)

/-- PROVED. P0088 page 6, the partial summation step after display 25. If every block sum of c over
the finite set S, which lies in the half open interval from x0 to x1, has norm at most E, then
the sum of c m times e of m beta has norm at most E times 1 plus 2 pi times x1 minus x0 times abs beta.
Summation by parts over the integers from the least to the greatest element, with the bound
2 pi abs beta for the difference of consecutive exponentials. -/
theorem abel_exponential :
    ∀ (S : Finset ℕ) (c : ℕ → ℂ) (x0 x1 E β : ℝ), x0 ≤ x1 →
      (∀ m ∈ S, x0 ≤ (m : ℝ) ∧ (m : ℝ) < x1) →
      (∀ u v : ℝ, u ≤ v →
        ‖∑ m ∈ S.filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v), c m‖ ≤ E) →
      ‖∑ m ∈ S, c m * fourier (m : ℤ) (β : AddCircle (1 : ℝ))‖ ≤
        E * (1 + 2 * π * (x1 - x0) * |β|) := by
  intro S c x0 x1 E β hx hmem hblk
  have hE : 0 ≤ E := (norm_nonneg _).trans (hblk 0 0 le_rfl)
  set e : ℕ → ℂ := fun m => fourier (m : ℤ) (β : AddCircle (1 : ℝ)) with he
  have hexp : ∀ m : ℕ, e m = Complex.exp (Complex.I * ((2 * π * β * m : ℝ) : ℂ)) := by
    intro m
    simp only [he, fourier_coe_apply]
    congr 1
    push_cast
    ring
  have he1 : ∀ m : ℕ, ‖e m‖ = 1 := by
    intro m
    rw [hexp]
    exact Complex.norm_exp_I_mul_ofReal _
  have hstep : ∀ m : ℕ, ‖e (m + 1) - e m‖ ≤ 2 * π * |β| := by
    intro m
    have h1 : e (m + 1) - e m = e m * (Complex.exp (Complex.I * ((2 * π * β : ℝ) : ℂ)) - 1) := by
      rw [hexp, hexp, mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [h1, norm_mul, he1, one_mul]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos]
    norm_num
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.sum_empty, norm_zero]
    have : 0 ≤ 1 + 2 * π * (x1 - x0) * |β| := by
      have : 0 ≤ 2 * π * (x1 - x0) * |β| := by
        have := Real.pi_pos
        have : 0 ≤ x1 - x0 := by linarith
        positivity
      linarith
    positivity
  obtain ⟨m0, hm0⟩ := hne
  have hx1pos : 0 < x1 := by
    have := hmem m0 hm0
    have : (0 : ℝ) ≤ m0 := Nat.cast_nonneg m0
    linarith [(hmem m0 hm0).2]
  set N0 := ⌈x0⌉₊ with hN0
  set N1 := ⌈x1⌉₊ with hN1
  have hSsub : S ⊆ Finset.Ico N0 N1 := by
    intro m hm
    rw [Finset.mem_Ico]
    obtain ⟨h1, h2⟩ := hmem m hm
    exact ⟨Nat.ceil_le.mpr h1, Nat.lt_ceil.mpr h2⟩
  have hlt : N0 < N1 := by
    have := hSsub hm0
    rw [Finset.mem_Ico] at this
    omega
  set c' : ℕ → ℂ := fun m => if m ∈ S then c m else 0 with hc'
  have h1 : ∑ m ∈ S, c m * e m = ∑ i ∈ Finset.Ico N0 N1, e i • c' i := by
    rw [← Finset.sum_subset hSsub (f := fun i => e i • c' i)]
    · refine Finset.sum_congr rfl fun m hm => ?_
      simp only [hc', if_pos hm, smul_eq_mul]
      ring
    · intro i _ hi
      simp [hc', hi]
  have hG : ∀ k : ℕ, ‖∑ i ∈ Finset.range k, c' i‖ ≤ E := by
    intro k
    have : ∑ i ∈ Finset.range k, c' i =
        ∑ m ∈ S.filter (fun m : ℕ => x0 ≤ (m : ℝ) ∧ (m : ℝ) < max x0 k), c m := by
      simp only [hc']
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext m
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hmk, hmS⟩
        refine ⟨hmS, (hmem m hmS).1, ?_⟩
        exact lt_of_lt_of_le (by exact_mod_cast hmk) (le_max_right _ _)
      · rintro ⟨hmS, h1, h2⟩
        refine ⟨?_, hmS⟩
        rcases lt_max_iff.mp h2 with h | h
        · linarith
        · exact_mod_cast h
    rw [this]
    exact hblk x0 (max x0 k) (le_max_left _ _)
  have hG0 : ∑ i ∈ Finset.range N0, c' i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    simp only [hc']
    rw [if_neg]
    intro hiS
    have := hSsub hiS
    rw [Finset.mem_Ico] at this
    omega
  rw [h1, Finset.sum_Ico_by_parts e c' hlt, hG0, smul_zero, sub_zero]
  have hcard : ((N1 - 1 - N0 : ℕ) : ℝ) ≤ x1 - x0 := by
    have hN1' : (N1 : ℝ) < x1 + 1 := Nat.ceil_lt_add_one hx1pos.le
    have hN0' : x0 ≤ (N0 : ℝ) := Nat.le_ceil x0
    have : ((N1 - 1 - N0 : ℕ) : ℝ) = (N1 : ℝ) - 1 - N0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      simp
    rw [this]
    linarith
  calc ‖e (N1 - 1) • ∑ i ∈ Finset.range N1, c' i -
        ∑ i ∈ Finset.Ico N0 (N1 - 1), (e (i + 1) - e i) • ∑ j ∈ Finset.range (i + 1), c' j‖
      ≤ ‖e (N1 - 1) • ∑ i ∈ Finset.range N1, c' i‖ +
        ‖∑ i ∈ Finset.Ico N0 (N1 - 1), (e (i + 1) - e i) • ∑ j ∈ Finset.range (i + 1), c' j‖ :=
        norm_sub_le _ _
    _ ≤ E + ((N1 - 1 - N0 : ℕ) : ℝ) * (2 * π * |β| * E) := by
        refine add_le_add ?_ ?_
        · rw [norm_smul, he1, one_mul]; exact hG N1
        · refine (norm_sum_le _ _).trans ?_
          calc _ ≤ ∑ i ∈ Finset.Ico N0 (N1 - 1), 2 * π * |β| * E := by
                refine Finset.sum_le_sum fun i _ => ?_
                rw [norm_smul]
                exact mul_le_mul (hstep i) (hG (i + 1)) (norm_nonneg _) (by positivity)
            _ = _ := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ E * (1 + 2 * π * (x1 - x0) * |β|) := by
        have h2 : 0 ≤ 2 * π * |β| * E := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hcard h2]

/-- PROVED from the two leaves D1a and D25 and abel_exponential. P0088 page 6, display 25 and the
line after it, the pointwise bound for the prime sum near a over q. The Gauss sum factor sqrt q
over phi q of display 25 times the phi q characters gives sqrt q. The primes of the window
dividing q, at most q of them, are absorbed because q is at most P and P^6 is at most Y. -/
theorem pointwise_primeSum :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
        ∀ q a : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → Nat.Coprime a q → ∀ β : ℝ,
          ‖primeSum X (windowY X ε) ((a : ℝ) / q + β) -
              ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ) *
                T1 X (windowY X ε) β‖ ≤
            C * Real.sqrt q * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) *
              (1 + windowY X ε * |β|) := by
  intro B hB ε hε hε'
  obtain ⟨C1, X1, hC1, h1⟩ := leaf_D1a_prime_character_short B hB ε hε hε'
  obtain ⟨X2, h2⟩ := ev_P6_le_Y hB hε
  refine ⟨7 * C1 + 1, max X1 X2, by positivity, ?_⟩
  intro X hX q a hq hqP hcop β
  haveI : NeZero q := ⟨by omega⟩
  have hX1 : X1 ≤ X := (le_max_left _ _).trans hX
  obtain ⟨hX3, hP6⟩ := h2 X ((le_max_right _ _).trans hX)
  have hlog1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact Real.exp_one_lt_three.le.trans hX3
  set Y := windowY X ε with hYdef
  set P := Real.log X ^ B with hPdef
  have hP1 : 1 ≤ P := Real.one_le_rpow hlog1 hB.le
  have hP : 0 < P := by linarith
  have hY : 0 < Y := Real.rpow_pos_of_pos (by linarith) _
  have hz : P ^ (-5 : ℤ) = (P ^ 5)⁻¹ := by rw [zpow_neg]; norm_cast
  have hM : 0 < Y * P ^ (-5 : ℤ) := by positivity
  set E := C1 * Y * P ^ (-5 : ℤ) with hE
  have hmem : ∀ m ∈ primeWindow X Y, X - Y ≤ (m : ℝ) ∧ (m : ℝ) < X := by
    intro m hm
    simp only [primeWindow, Finset.mem_filter] at hm
    exact hm.2
  have hW : ∀ χ : DirichletCharacter ℂ q,
      ‖∑ m ∈ primeWindow X Y,
        ((if m.Prime then χ m else 0) -
          (if χ = 1 then ((1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0)) *
        fourier (m : ℤ) (β : AddCircle (1 : ℝ))‖ ≤ E * (1 + 7 * (Y * |β|)) := by
    intro χ
    have h := abel_exponential (primeWindow X Y)
      (fun m => (if m.Prime then χ m else 0) -
          (if χ = 1 then ((1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0))
      (X - Y) X E β (by linarith) hmem (fun u v huv => h1 X hX1 q hq hqP χ u v huv)
    refine h.trans ?_
    have hEnn : 0 ≤ E := by positivity
    have : 2 * π * (X - (X - Y)) * |β| ≤ 7 * (Y * |β|) := by
      have := Real.pi_lt_d2
      have h0 : 0 ≤ Y * |β| := by positivity
      nlinarith
    exact mul_le_mul_of_nonneg_left (by linarith) hEnn
  have hcard : (Finset.univ : Finset (DirichletCharacter ℂ q)).card = Nat.totient q := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hsum : (∑ χ : DirichletCharacter ℂ q,
      ‖∑ m ∈ primeWindow X Y,
        ((if m.Prime then χ m else 0) -
          (if χ = 1 then ((1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0)) *
        fourier (m : ℤ) (β : AddCircle (1 : ℝ))‖) ≤
      (Nat.totient q : ℝ) * (E * (1 + 7 * (Y * |β|))) := by
    calc _ ≤ ∑ χ : DirichletCharacter ℂ q, E * (1 + 7 * (Y * |β|)) :=
          Finset.sum_le_sum fun χ _ => hW χ
      _ = _ := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have hD := leaf_D25_character_expansion X Y q a hcop β
  have hsq : 0 ≤ Real.sqrt q := Real.sqrt_nonneg _
  have hsqq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt (Nat.cast_nonneg q)
  have hsP : Real.sqrt q ≤ P := by
    by_contra h
    push Not at h
    nlinarith
  have hPM : P ≤ Y * P ^ (-5 : ℤ) := by
    rw [hz, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith [hP6, pow_pos hP 5]
  have hqle : (q : ℝ) ≤ Real.sqrt q * (Y * P ^ (-5 : ℤ)) := by
    calc (q : ℝ) = Real.sqrt q * Real.sqrt q := hsqq.symm
      _ ≤ Real.sqrt q * P := mul_le_mul_of_nonneg_left hsP hsq
      _ ≤ _ := mul_le_mul_of_nonneg_left hPM hsq
  have ht : 0 ≤ Y * |β| := by positivity
  refine hD.trans ?_
  have h3 : Real.sqrt q / (Nat.totient q : ℝ) *
      (∑ χ : DirichletCharacter ℂ q,
        ‖∑ m ∈ primeWindow X Y,
          ((if m.Prime then χ m else 0) -
            (if χ = 1 then ((1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0)) *
          fourier (m : ℤ) (β : AddCircle (1 : ℝ))‖) ≤
      Real.sqrt q * (E * (1 + 7 * (Y * |β|))) := by
    calc _ ≤ Real.sqrt q / (Nat.totient q : ℝ) * ((Nat.totient q : ℝ) * (E * (1 + 7 * (Y * |β|)))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by field_simp
  have hEC : 0 ≤ C1 * (Y * P ^ (-5 : ℤ)) := by positivity
  have hE' : E = C1 * (Y * P ^ (-5 : ℤ)) := by rw [hE]; ring
  rw [hE'] at h3
  calc _ ≤ Real.sqrt q * (C1 * (Y * P ^ (-5 : ℤ)) * (1 + 7 * (Y * |β|))) + Real.sqrt q * (Y * P ^ (-5 : ℤ)) :=
        add_le_add h3 hqle
    _ ≤ _ := by
      have : 0 ≤ Real.sqrt q * (Y * P ^ (-5 : ℤ)) := by positivity
      nlinarith [mul_nonneg this ht, mul_nonneg (mul_nonneg this ht) hC1.le, mul_nonneg this hC1.le]

/-- The Fourier factor has norm one. -/
private theorem fourier_shift_memLp_top (k : ℤ) (c : ℝ) :
    MemLp (fun α : ℝ => fourier k ((α - c : ℝ) : AddCircle (1 : ℝ))) ⊤ volume := by
  apply memLp_top_of_bound (by fun_prop) 1
  exact Filter.Eventually.of_forall (fun α => by simp [fourier_apply, Circle.norm_coe])

/-- Page 5 display 21: the finite model sum T1 is essentially bounded. -/
private theorem T1_memLp_top (X Y c : ℝ) : MemLp (fun α => T1 X Y (α - c)) ⊤ volume := by
  unfold T1
  exact memLp_finsetSum _ (fun m _ => (fourier_shift_memLp_top (m : ℤ) c).const_mul _)

/-- Page 5 display 21: the finite model sum T2 is essentially bounded. -/
private theorem T2_memLp_top (Y P c : ℝ) : MemLp (fun α => T2 Y P (α - c)) ⊤ volume := by
  unfold T2
  exact memLp_finsetSum _ (fun m _ => (fourier_shift_memLp_top ((m ^ 2 : ℕ) : ℤ) c).const_mul _)

/-- Page 4 display 15: each closed major arc is measurable. -/
private theorem measurableSet_arc' (R : ℝ) (v : ℕ × ℕ) : MeasurableSet (arc R v) := by
  unfold arc
  exact measurableSet_le (by fun_prop) measurable_const

/-- Page 5 display 16: the piecewise model S1star is essentially bounded. -/
private theorem S1star_memLp_top' (X Y H P : ℝ) : MemLp (S1star X Y H P) ⊤ volume := by
  unfold S1star
  exact memLp_finsetSum _ (fun v _ =>
    ((T1_memLp_top X Y (v.2 / v.1)).const_mul _).indicator
      (measurableSet_arc' (H / P) v).nullMeasurableSet)

/-- Page 5 display 17: the piecewise model S2star is essentially bounded. -/
private theorem S2star_memLp_top' (Y H P : ℝ) : MemLp (S2star Y H P) ⊤ volume := by
  unfold S2star
  exact memLp_finsetSum _ (fun v _ =>
    ((T2_memLp_top Y P (v.2 / v.1)).const_mul _).indicator
      (measurableSet_arc' (H / P) v).nullMeasurableSet)

/-- Page 4 display 13: the prime sum is essentially bounded. -/
private theorem primeSum_memLp_top' (X Y : ℝ) : MemLp (primeSum X Y) ⊤ volume := by
  unfold primeSum
  simpa only [sub_zero] using
    memLp_finsetSum ((primeWindow X Y).filter Nat.Prime)
      (fun m _ => fourier_shift_memLp_top (m : ℤ) 0)

/-- PROVED. Page 4 display 15, counting the arcs. Each q at most P carries at most q + 1 values
of a, so the sum of 1 over sqrt q over the arcs is at most 2 P sqrt P. -/
theorem count_arcs {P : ℝ} (hP1 : 1 ≤ P) :
    ∑ v ∈ arcPairs P, 1 / Real.sqrt (v.1 : ℝ) ≤ 2 * P * Real.sqrt P := by
  set N := ⌊P⌋₊ with hN
  have hNP : (N : ℝ) ≤ P := Nat.floor_le (by linarith)
  have hsP : 1 ≤ Real.sqrt P := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hP1
  unfold arcPairs
  rw [Finset.sum_filter, Finset.sum_product]
  have hinner : ∀ q ∈ Finset.Icc 1 N,
      (∑ a ∈ Finset.range (N + 1),
        if a ≤ q ∧ Nat.Coprime a q then 1 / Real.sqrt (q : ℝ) else 0) ≤ 2 * Real.sqrt P := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqN : q ≤ N := (Finset.mem_Icc.mp hq).2
    have hqP : (q : ℝ) ≤ P := (Nat.cast_le.mpr hqN).trans hNP
    have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hs0 : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hsq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = q := Real.mul_self_sqrt (by linarith)
    have hs1 : 1 ≤ Real.sqrt (q : ℝ) := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt hq1'
    have hsle : Real.sqrt (q : ℝ) ≤ Real.sqrt P := Real.sqrt_le_sqrt hqP
    calc (∑ a ∈ Finset.range (N + 1),
        if a ≤ q ∧ Nat.Coprime a q then 1 / Real.sqrt (q : ℝ) else 0)
        ≤ ∑ a ∈ Finset.range (N + 1), if a ≤ q then 1 / Real.sqrt (q : ℝ) else 0 := by
          refine Finset.sum_le_sum fun a _ => ?_
          by_cases h1 : a ≤ q
          · rw [if_pos h1]
            by_cases h2 : Nat.Coprime a q
            · rw [if_pos ⟨h1, h2⟩]
            · rw [if_neg (fun h => h2 h.2)]; positivity
          · rw [if_neg h1, if_neg (fun h => h1 h.1)]
      _ = ((Finset.range (N + 1)).filter (fun a => a ≤ q)).card * (1 / Real.sqrt (q : ℝ)) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((q : ℝ) + 1) * (1 / Real.sqrt (q : ℝ)) := by
          have hc : ((Finset.range (N + 1)).filter (fun a => a ≤ q)).card ≤ q + 1 := by
            calc _ ≤ (Finset.range (q + 1)).card := by
                  apply Finset.card_le_card
                  intro a ha
                  simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
                  omega
              _ = q + 1 := Finset.card_range _
          have : (((Finset.range (N + 1)).filter (fun a => a ≤ q)).card : ℝ) ≤ (q : ℝ) + 1 := by
            exact_mod_cast hc
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ 2 * Real.sqrt P := by
          have h2 : ((q : ℝ) + 1) * (1 / Real.sqrt (q : ℝ)) ≤ 2 * Real.sqrt (q : ℝ) := by
            rw [mul_one_div, div_le_iff₀ hs0]
            nlinarith [hsq, hs1]
          linarith
  calc _ ≤ ∑ q ∈ Finset.Icc 1 N, 2 * Real.sqrt P := Finset.sum_le_sum hinner
    _ = (N : ℝ) * (2 * Real.sqrt P) := by simp
    _ ≤ P * (2 * Real.sqrt P) :=
        mul_le_mul_of_nonneg_right hNP (by positivity)
    _ = 2 * P * Real.sqrt P := by ring

/-- PROVED from the two leaves. P0088 page 6 display 26, the fourth term of display 28 over M0 on
the low theta2 slice, with the exact statement of Task768e.leaf_termD_low_theta. M0 is split into
the arcs around a over q. On each arc the pointwise bound of display 25 and display 22 for T2 give
the constant C sqrt q Y^{3/2} P^{-5}, the arc has length at most 2 P^3 over q Y, and the sum over
the arcs is counted by count_arcs. -/
theorem termD_low_theta :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ,
          X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩
            majorArcs (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ)) (Real.log X ^ B),
          ‖(primeSum X (windowY X ε) α -
              S1star X (windowY X ε) H (Real.log X ^ B) α) *
            S2star (windowY X ε) H (Real.log X ^ B) α‖) ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  intro B hB ε hε hε' η hη
  obtain ⟨C1, X1, hC1, hpt⟩ := pointwise_primeSum B hB ε hε hε'
  obtain ⟨C2, X2, hC2, hT⟩ := Task768w.t2_bound_wide B hB ε hε hε'
  obtain ⟨X3, hL⟩ := Task768k.ev_low (η := η) hB hε hη
  refine ⟨4 * C1 * C2, max X1 (max X2 X3), by positivity, ?_⟩
  intro X H hX hlo _hmid hhi
  have hX1 : X1 ≤ X := (le_max_left _ _).trans hX
  have hX2 : X2 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hX3' : X3 ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
  obtain ⟨hX3, hbig⟩ := hL X hX3'
  have hXpos : 0 < X := by linarith
  have hlog1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]
    exact Real.exp_one_lt_three.le.trans hX3
  set P := Real.log X ^ B with hPdef
  set Y := windowY X ε with hYdef
  have hP1 : 1 ≤ P := Real.one_le_rpow hlog1 hB.le
  have hP : 0 < P := by linarith
  have hY1 : 1 ≤ Y := windowY_ge_one (by linarith) hε
  have hY : 0 < Y := by linarith
  have hsY1 : 1 ≤ Real.sqrt Y := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hY1
  have hsY : 0 < Real.sqrt Y := by linarith
  have hz : P ^ (-4 : ℤ) = (P ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
  have hP4 : 0 < P ^ 4 := by positivity
  have hH8 : 8 * P ^ 2 * Real.sqrt Y ≤ H := by
    refine le_trans ?_ hlo
    rw [hz, ← div_eq_mul_inv, le_div_iff₀ hP4]
    calc 8 * P ^ 2 * Real.sqrt Y * P ^ 4 = 8 * P ^ 6 * Real.sqrt Y := by ring
      _ ≤ _ := hbig
  have hHpos : 0 < H := lt_of_lt_of_le (by positivity) hH8
  have hHY4 : H * P ^ 4 ≤ Y := by
    have h : H ≤ Y * (P ^ 4)⁻¹ := by rw [← hz]; exact hhi
    rwa [← div_eq_mul_inv, le_div_iff₀ hP4] at h
  have hHP4 : 8 * P ^ 6 * Real.sqrt Y ≤ H * P ^ 4 := by
    calc 8 * P ^ 6 * Real.sqrt Y = (8 * P ^ 2 * Real.sqrt Y) * P ^ 4 := by ring
      _ ≤ H * P ^ 4 := mul_le_mul_of_nonneg_right hH8 hP4.le
  have hY8 : 8 * P ^ 6 * Real.sqrt Y ≤ Y := hHP4.trans hHY4
  have hP6 : 1 ≤ P ^ 6 := one_le_pow₀ hP1
  have hP3 : P ^ 3 ≤ P ^ 6 := pow_le_pow_right₀ hP1 (by norm_num)
  have hP3Y : 8 * P ^ 3 * Real.sqrt Y ≤ Y := by
    have : 8 * P ^ 3 * Real.sqrt Y ≤ 8 * P ^ 6 * Real.sqrt Y := by
      apply mul_le_mul_of_nonneg_right _ hsY.le
      linarith
    linarith
  -- the widths
  obtain ⟨hδ, hs, hδ0⟩ := widths_small (P := P) (H := H) (Y := Y) (K := H * P ^ 4) hP1
    (by nlinarith) hHY4 (by rw [hz, mul_assoc, mul_inv_cancel₀ hP4.ne', mul_one]) hhi
  have e2 : P ^ (-2 : ℤ) = (P ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
  have hδe : (Y * P ^ (-2 : ℤ) / P)⁻¹ = P ^ 3 / Y := by
    rw [e2]; field_simp
  have hr_lt : (Y * P ^ (-2 : ℤ) / P)⁻¹ < 1 := by
    rw [hδe, div_lt_one hY]
    nlinarith
  have hr_le : (Y * P ^ (-2 : ℤ) / P)⁻¹ ≤ 1 / (4 * Real.sqrt Y) := by
    rw [hδe, div_le_div_iff₀ hY (by positivity)]
    nlinarith
  have hη0 : 0 ≤ (H / P)⁻¹ := by positivity
  have hss : P * ((Y * P ^ (-2 : ℤ) / P)⁻¹ + (Y * P ^ (-2 : ℤ) / P)⁻¹) < 1 := by nlinarith
  -- the function
  set f : ℝ → ℝ := fun α => ‖(primeSum X Y α - S1star X Y H P α) * S2star Y H P α‖ with hf
  have hfm : MemLp (fun α => (primeSum X Y α - S1star X Y H P α) * S2star Y H P α) ⊤ volume :=
    ((primeSum_memLp_top' X Y).sub (S1star_memLp_top' X Y H P)).mul (r := ⊤)
      (S2star_memLp_top' Y H P)
  have hint : IntegrableOn f (Set.Ioc (0 : ℝ) 1) :=
    MemLp.integrable (by simp) (hfm.norm.mono_measure Measure.restrict_le_self)
  rw [Ioc_inter_majorArcs_eq hP1 hr_lt]
  have hmeas : ∀ v ∈ arcPairs P, MeasurableSet
      (Set.Ioc (0 : ℝ) 1 ∩ arc (Y * P ^ (-2 : ℤ) / P) v) :=
    fun v _ => measurableSet_Ioc.inter (measurableSet_arc' _ v)
  have hdisj : Set.Pairwise (↑(arcPairs P))
      (Function.onFun Disjoint fun v => Set.Ioc (0 : ℝ) 1 ∩ arc (Y * P ^ (-2 : ℤ) / P) v) := by
    intro v hv w hw hne
    rw [Function.onFun, Set.disjoint_left]
    rintro α ⟨-, hαv⟩ ⟨-, hαw⟩
    exact hne (arcPairs_unique hv hw hαv hαw hss)
  rw [integral_biUnion_finset _ hmeas hdisj (fun v _ => hint.mono_set Set.inter_subset_left)]
  -- the bound on each arc
  have harc : ∀ v ∈ arcPairs P,
      (∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc (Y * P ^ (-2 : ℤ) / P) v, f α) ≤
        2 * C1 * C2 * Real.sqrt Y * (P ^ 2)⁻¹ * (1 / Real.sqrt (v.1 : ℝ)) := by
    intro v hv
    have hv' := hv
    simp only [arcPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_range] at hv'
    obtain ⟨⟨⟨hq1, hqN⟩, _⟩, _, hcop⟩ := hv'
    have hqP : (v.1 : ℝ) ≤ P := (Nat.cast_le.mpr hqN).trans (Nat.floor_le (by linarith))
    have hq1' : (1 : ℝ) ≤ v.1 := by exact_mod_cast hq1
    have hq0 : (0 : ℝ) < v.1 := by linarith
    set s := Real.sqrt (v.1 : ℝ) with hs_def
    have hs0 : 0 < s := Real.sqrt_pos.mpr hq0
    have hsq : (v.1 : ℝ) = s ^ 2 := (Real.sq_sqrt hq0.le).symm
    set r := (Y * P ^ (-2 : ℤ) / P)⁻¹ with hr
    have hr0 : 0 ≤ r := hδ0
    -- pointwise bound
    have hpw : ∀ α ∈ Set.Ioc (0 : ℝ) 1 ∩ arc (Y * P ^ (-2 : ℤ) / P) v,
        ‖f α‖ ≤ C1 * s * Y * (P ^ 5)⁻¹ * (C2 * Real.sqrt Y) := by
      intro α hα
      have hαa : |(v.1 : ℝ) * α - v.2| ≤ r := hα.2
      obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = α - (v.2 : ℝ) / v.1 := ⟨_, rfl⟩
      have hβq : (v.1 : ℝ) * β = (v.1 : ℝ) * α - v.2 := by
        rw [hβ]; field_simp
      have hβabs : |β| ≤ r := by
        have h1 : (v.1 : ℝ) * |β| = |(v.1 : ℝ) * α - v.2| := by
          rw [← hβq, abs_mul, abs_of_pos hq0]
        calc |β| = 1 * |β| := (one_mul _).symm
          _ ≤ (v.1 : ℝ) * |β| := mul_le_mul_of_nonneg_right hq1' (abs_nonneg _)
          _ = _ := h1
          _ ≤ r := hαa
      have hT2 : ‖T2 Y P β‖ ≤ C2 * Real.sqrt Y / (1 + Y * |β|) :=
        hT X hX2 β (hβabs.trans hr_le)
      have hp : ‖primeSum X Y ((v.2 : ℝ) / v.1 + β) -
          ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) * T1 X Y β‖ ≤
          C1 * Real.sqrt (v.1 : ℝ) * Y * P ^ (-5 : ℤ) * (1 + Y * |β|) :=
        hpt X hX1 v.1 v.2 hq1 hqP hcop β
      have hpα : primeSum X Y α = primeSum X Y ((v.2 : ℝ) / v.1 + β) := by
        congr 1; rw [hβ]; ring
      have hS1 := S1star_on_arc (X := X) (Y := Y) (H := H) hv hδ hs hα.2
      have hS2 := S2star_on_arc (Y := Y) (H := H) hv hδ hs hα.2
      rw [← hβ] at hS1 hS2
      have hg : ‖U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)‖ ≤ 1 := by
        have hφ : (0 : ℝ) < Nat.totient v.1 := by exact_mod_cast Nat.totient_pos.mpr hq1
        rw [norm_div, Complex.norm_natCast, div_le_one hφ]
        exact gaussS_norm_le v.1 v.2
      have hS2n : ‖S2star Y H P α‖ ≤ ‖T2 Y P β‖ := by
        rw [hS2, norm_mul]
        calc _ ≤ 1 * ‖T2 Y P β‖ := mul_le_mul_of_nonneg_right hg (norm_nonneg _)
          _ = _ := one_mul _
      have ht : 0 ≤ Y * |β| := by positivity
      have h1t : 0 < 1 + Y * |β| := by linarith only [ht]
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      show ‖(primeSum X Y α - S1star X Y H P α) * S2star Y H P α‖ ≤ _
      rw [norm_mul, hS1, hpα]
      have hz5 : P ^ (-5 : ℤ) = (P ^ 5)⁻¹ := by rw [zpow_neg]; norm_cast
      rw [hz5] at hp
      calc _ ≤ (C1 * s * Y * (P ^ 5)⁻¹ * (1 + Y * |β|)) * (C2 * Real.sqrt Y / (1 + Y * |β|)) :=
            mul_le_mul hp (hS2n.trans hT2) (norm_nonneg _) (by positivity)
        _ = _ := by field_simp
    -- the measure of the arc
    have hsub : Set.Ioc (0 : ℝ) 1 ∩ arc (Y * P ^ (-2 : ℤ) / P) v ⊆
        Set.Icc (((v.2 : ℝ) - r) / v.1) (((v.2 : ℝ) + r) / v.1) := by
      intro α hα
      have h := abs_le.mp (show |(v.1 : ℝ) * α - v.2| ≤ r from hα.2)
      constructor
      · rw [div_le_iff₀ hq0]; linarith only [h.1]
      · rw [le_div_iff₀ hq0]; linarith only [h.2]
    have hvol : volume (Set.Ioc (0 : ℝ) 1 ∩ arc (Y * P ^ (-2 : ℤ) / P) v) < ⊤ :=
      (measure_mono hsub).trans_lt (by simp)
    have hmr : volume.real (Set.Ioc (0 : ℝ) 1 ∩ arc (Y * P ^ (-2 : ℤ) / P) v) ≤
        2 * r / v.1 := by
      calc _ ≤ volume.real (Set.Icc (((v.2 : ℝ) - r) / v.1) (((v.2 : ℝ) + r) / v.1)) :=
            measureReal_mono hsub (by simp)
        _ = 2 * r / v.1 := by
          rw [Real.volume_real_Icc_of_le (by
            apply div_le_div_of_nonneg_right _ hq0.le; linarith)]
          field_simp; ring
    have hI := norm_setIntegral_le_of_norm_le_const hvol hpw
    have hKnn : 0 ≤ C1 * s * Y * (P ^ 5)⁻¹ * (C2 * Real.sqrt Y) := by positivity
    calc (∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc (Y * P ^ (-2 : ℤ) / P) v, f α)
        ≤ ‖∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc (Y * P ^ (-2 : ℤ) / P) v, f α‖ := Real.le_norm_self _
      _ ≤ _ := hI
      _ ≤ (C1 * s * Y * (P ^ 5)⁻¹ * (C2 * Real.sqrt Y)) * (2 * r / v.1) :=
          mul_le_mul_of_nonneg_left hmr hKnn
      _ = _ := by
          rw [hδe, hsq]
          field_simp
  -- the sum
  have hsqP : Real.sqrt P / P ≤ P ^ (-(1 / 4 : ℝ)) := by
    have h1 : Real.sqrt P / P = P ^ (-(1 / 2 : ℝ)) := by
      have hsP : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP
      rw [Real.rpow_neg hP.le, ← Real.sqrt_eq_rpow]
      field_simp
      exact Real.sq_sqrt hP.le
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
  calc _ ≤ ∑ v ∈ arcPairs P, 2 * C1 * C2 * Real.sqrt Y * (P ^ 2)⁻¹ * (1 / Real.sqrt (v.1 : ℝ)) :=
        Finset.sum_le_sum harc
    _ = 2 * C1 * C2 * Real.sqrt Y * (P ^ 2)⁻¹ * ∑ v ∈ arcPairs P, 1 / Real.sqrt (v.1 : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ 2 * C1 * C2 * Real.sqrt Y * (P ^ 2)⁻¹ * (2 * P * Real.sqrt P) :=
        mul_le_mul_of_nonneg_left (count_arcs hP1) (by positivity)
    _ = 4 * C1 * C2 * Real.sqrt Y * (Real.sqrt P / P) := by field_simp; ring
    _ ≤ 4 * C1 * C2 * Real.sqrt Y * P ^ (-(1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqP (by positivity)

end LeanLab.KumchevLiu2007.Task768d

#print axioms LeanLab.KumchevLiu2007.Task768d.pointwise_primeSum
#print axioms LeanLab.KumchevLiu2007.Task768d.termD_low_theta
#print axioms LeanLab.KumchevLiu2007.Task768d.abel_exponential
#print axioms LeanLab.KumchevLiu2007.Task768d.count_arcs
#print axioms LeanLab.KumchevLiu2007.Task768d.ev_P6_le_Y

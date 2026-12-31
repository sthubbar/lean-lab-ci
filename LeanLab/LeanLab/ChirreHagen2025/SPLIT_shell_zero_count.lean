import LeanLab.ChirreHagen2025.Decomp536aSplitMassP4

/-!
Split of the theorem `shell_zero_count` of `Decomp536aSplitMassP4.lean`.

The target bounds the multiplicity sum of the zeros of zeta on the dyadic shell
`T < |Im z| <= 2 T` by `T * log T`. The shell is cut into three consecutive height
sub-ranges, `(T, 5T/4]`, `(5T/4, 3T/2]` and `(3T/2, 2T]`, and each leaf bounds the
multiplicity sum on its own sub-range by the matching fraction of `T * log T`. Each
leaf covers strictly fewer zeros than the target, and the fraction of the right side
is the height fraction, so every leaf is a strictly weaker estimate than the target.
The assembly partitions the finite set `s` at the two cut heights and adds the three
leaf bounds.

No leaf is proved here. AI wrote the Lean code.
-/

namespace LeanLab.ChirreHagen2025.Decomp536aSplitMassP4

open Real

private theorem exp_two_gt_zm3q7 : (7.29 : ℝ) ≤ Real.exp 2 := by
  have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  rw [h3]
  have h22 := mul_le_mul h1 h1 (show (0 : ℝ) ≤ 2.7 by norm_num)
    (show (0 : ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9])
  norm_num at h22 ⊢
  exact h22

private theorem log_T0_ge_zm3q7 : (28 : ℝ) ≤ Real.log (2.44 * 10 ^ 12) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h2 : Real.exp 1 ^ 28 ≤ 2.7182818286 ^ 28 :=
    pow_le_pow_left₀ (le_of_lt (exp_pos 1)) (le_of_lt h1) 28
  have h3 : (2.7182818286 : ℝ) ^ 28 ≤ 2.44 * 10 ^ 12 := by norm_num
  have h28 : Real.exp 28 = Real.exp 1 ^ 28 := by
    have h := Real.exp_nat_mul 1 28
    rwa [show ((28 : ℕ) : ℝ) * 1 = 28 by norm_num] at h
  rw [h28]
  linarith [h2, h3]

private theorem window_sum_le_zm3q7 (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) (s : Finset ℂ)
    (hs : ∀ z ∈ s, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧
      a ≤ z.im ∧ z.im < b + 1) :
    (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ)) ≤
      LeanLab.KadiriLumley2014.Task259.zeroCount (b + 1) -
        LeanLab.KadiriLumley2014.Task259.zeroCount a := by
  classical
  have hsum : (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ)) ≤
      ∑ ρ ∈ (LeanLab.KadiriLumley2014.Task399.positiveZerosBelow (b + 1)).filter
        (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => a ≤ (ρ : ℂ).im),
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) := by
    let e : {z // z ∈ s} ↪ {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} :=
      ⟨fun z => ⟨z, (hs z z.2).1, (hs z z.2).2.1, (hs z z.2).2.2.1⟩,
        fun _ _ hh => Subtype.ext (congrArg (fun z : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} =>
          (z : ℂ)) hh)⟩
    have hsub : s.attach.map e ⊆
        (LeanLab.KadiriLumley2014.Task399.positiveZerosBelow (b + 1)).filter
          (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => a ≤ (ρ : ℂ).im) := by
      intro ρ hρ
      obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hρ
      rw [Finset.mem_filter]
      exact ⟨LeanLab.KadiriLumley2014.Task399.mem_positiveZerosBelow.mpr
          ⟨(hs w w.2).2.2.2.1, (hs w w.2).2.2.2.2.2⟩,
        (hs w w.2).2.2.2.2.1⟩
    have h := (Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} =>
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ))
      hsub (fun _ _ _ => Nat.cast_nonneg _))
    rw [Finset.sum_map] at h
    change (∑ z ∈ s.attach, (analyticOrderNatAt riemannZeta (z : ℂ) : ℝ)) ≤ _ at h
    simpa only [Finset.sum_attach s (fun z : ℂ => (analyticOrderNatAt riemannZeta z : ℝ))] using h
  have hwin : LeanLab.KadiriLumley2014.Task259.zeroCount (b + 1) -
      LeanLab.KadiriLumley2014.Task259.zeroCount a =
      ∑ ρ ∈ LeanLab.KadiriLumley2014.Task399.positiveZerosBelow (b + 1),
        if a ≤ (ρ : ℂ).im ∧ (ρ : ℂ).im < b + 1 then
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) else 0 :=
    LeanLab.KadiriLumley2014.Task399.zero_window_count (by linarith) (le_refl _)
  have hsumwin : LeanLab.KadiriLumley2014.Task259.zeroCount (b + 1) -
      LeanLab.KadiriLumley2014.Task259.zeroCount a =
      ∑ ρ ∈ (LeanLab.KadiriLumley2014.Task399.positiveZerosBelow (b + 1)).filter
        (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => a ≤ (ρ : ℂ).im),
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) := by
    rw [hwin, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ρ hρ
    have hV := (LeanLab.KadiriLumley2014.Task399.mem_positiveZerosBelow.mp hρ).2
    by_cases ha' : a ≤ (ρ : ℂ).im
    · simp [ha', hV]
    · simp [ha']
  rw [hsumwin]
  exact hsum

private theorem count_window_le_zm3q7 (T a b : ℝ) (hT : 2.44 * 10 ^ 12 ≤ T)
    (ha : T ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * T) :
    LeanLab.KadiriLumley2014.Task259.countMain (b + 1) -
        LeanLab.KadiriLumley2014.Task259.countMain a +
        LeanLab.KadiriLumley2014.Task259.countRemainder (b + 1) +
        LeanLab.KadiriLumley2014.Task259.countRemainder a ≤
      ((b + 1) * (Real.log T) - a * (Real.log T - 2)) / 6 + (6 / 5) * Real.log T + 21 / 5 := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hL : (28 : ℝ) ≤ Real.log T :=
    log_T0_ge_zm3q7.trans (Real.log_le_log (by norm_num : (0 : ℝ) < 2.44 * 10 ^ 12) hT)
  have hL0 : (0 : ℝ) < Real.log T := by linarith
  have ha0 : (0 : ℝ) < a := by linarith
  have hb10 : (0 : ℝ) < b + 1 := by linarith
  have ha2 : (2 : ℝ) ≤ a := by linarith
  have h6π : (6 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
  have h7π : (2 : ℝ) * π ≤ 7 := by linarith [Real.pi_lt_d2]
  have h2π0 : (0 : ℝ) < 2 * π := by linarith [Real.pi_gt_three]
  have hπlog_le : Real.log (2 * π) ≤ 2 := by
    have hexp2 : (2 * π : ℝ) ≤ Real.exp 2 := by
      have h729 := exp_two_gt_zm3q7
      have h63 : (2 : ℝ) * π ≤ 6.3 := by linarith [Real.pi_lt_d2]
      linarith
    have h := Real.log_le_log h2π0 hexp2
    rwa [Real.log_exp] at h
  have hπlog_ge : (1 : ℝ) ≤ Real.log (2 * π) := by
    have hexp1 : Real.exp 1 ≤ 2 * π := by
      have h13 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have h6 : (6 : ℝ) ≤ 2 * π := h6π
      linarith
    have h := Real.log_le_log (exp_pos 1) hexp1
    rwa [Real.log_exp] at h
  have hb1T : b + 1 ≤ 3 * T := by linarith
  have hlogb1 : Real.log (b + 1) ≤ Real.log T + 2 := by
    have h1 : Real.log (b + 1) ≤ Real.log (3 * T) := Real.log_le_log hb10 hb1T
    rw [Real.log_mul (by norm_num) hT0.ne'] at h1
    have hlog3 : Real.log 3 ≤ 2 := by
      have h := Real.log_le_log (show (0 : ℝ) < 3 by norm_num)
        (show (3 : ℝ) ≤ Real.exp 2 by linarith [exp_two_gt_zm3q7])
      rwa [Real.log_exp] at h
    linarith
  have hloga : Real.log a ≤ Real.log T + 1 := by
    have h1 : Real.log a ≤ Real.log (2 * T) := Real.log_le_log ha0 (by linarith)
    rw [Real.log_mul (by norm_num) hT0.ne'] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_log (show (0 : ℝ) < 2 by norm_num)
        (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9])
      rwa [Real.log_exp] at h
    linarith
  have hloga_ge : Real.log T ≤ Real.log a := Real.log_le_log hT0 ha
  have hlogb1_ge : Real.log T ≤ Real.log (b + 1) := Real.log_le_log hT0 (by linarith)
  have hloglog_b1 : Real.log (Real.log (b + 1)) ≤ Real.log T + 1 := by
    have h1 : (0 : ℝ) < Real.log (b + 1) := by linarith
    have h2 : Real.log (Real.log (b + 1)) ≤ Real.log (Real.log T + 2) :=
      Real.log_le_log h1 (by linarith)
    have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < Real.log T + 2 by linarith)
    linarith
  have hloglog_a : Real.log (Real.log a) ≤ Real.log T := by
    have h1 : (0 : ℝ) < Real.log a := by linarith
    have h2 : Real.log (Real.log a) ≤ Real.log (Real.log T + 1) :=
      Real.log_le_log h1 (by linarith)
    have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < Real.log T + 1 by linarith)
    linarith
  -- bound for countMain difference
  have hlogeq : Real.log ((b + 1) / (2 * π)) ≤ Real.log T := by
    apply Real.log_le_log (div_pos hb10 h2π0)
    rw [div_le_iff₀ h2π0]
    have h3 : (3 : ℝ) * T ≤ T * (2 * π) := by
      have h2π3 : (3 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
      have h := mul_nonneg hT0.le (sub_nonneg.mpr h2π3)
      have hid : T * (2 * π) - 3 * T = T * (2 * π - 3) := by ring
      linarith
    linarith
  have hlogeq_a : Real.log (a / (2 * π)) = Real.log a - Real.log (2 * π) :=
    Real.log_div (ne_of_gt ha0) (ne_of_gt h2π0)
  have hlogeqa_ge : Real.log T - 2 ≤ Real.log (a / (2 * π)) := by
    rw [hlogeq_a]
    linarith [hloga_ge, hπlog_le]
  have hcm : LeanLab.KadiriLumley2014.Task259.countMain (b + 1) -
      LeanLab.KadiriLumley2014.Task259.countMain a ≤
        ((b + 1) * Real.log T - a * (Real.log T - 2)) / 6 := by
    unfold LeanLab.KadiriLumley2014.Task259.countMain
    have hsplit1 : (b + 1) / (2 * π) * Real.log ((b + 1) / (2 * π)) =
        (b + 1) * Real.log ((b + 1) / (2 * π)) / (2 * π) := by ring
    have hsplit2 : a / (2 * π) * Real.log (a / (2 * π)) =
        a * Real.log (a / (2 * π)) / (2 * π) := by ring
    rw [hsplit1, hsplit2]
    have hA : (b + 1) * Real.log ((b + 1) / (2 * π)) ≤ (b + 1) * Real.log T :=
      mul_le_mul_of_nonneg_left hlogeq hb10.le
    have hB : -a * Real.log (a / (2 * π)) ≤ -a * (Real.log T - 2) := by
      have h := mul_le_mul_of_nonneg_left hlogeqa_ge ha0.le
      rw [neg_mul, neg_mul]
      exact neg_le_neg h
    have hM : (b + 1) * Real.log ((b + 1) / (2 * π)) - a * Real.log (a / (2 * π)) ≤
        (b + 1) * Real.log T - a * (Real.log T - 2) := by linarith [hA, hB]
    have hdiv : ((b + 1) * Real.log ((b + 1) / (2 * π)) - a * Real.log (a / (2 * π))) / (2 * π) ≤
        ((b + 1) * Real.log T - a * (Real.log T - 2)) / (2 * π) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hM (inv_nonneg.mpr h2π0.le)
    have hM' : (0 : ℝ) ≤ (b + 1) * Real.log T - a * (Real.log T - 2) - ((b + 1) - a) := by
      have hid : (b + 1) * Real.log T - a * (Real.log T - 2) - ((b + 1) - a) =
          (b + 1 - a) * Real.log T + (3 * a - b - 1) := by ring
      rw [hid]
      have h2 : (0 : ℝ) ≤ (b + 1 - a) * Real.log T := mul_nonneg (by linarith) hL0.le
      have h1 : (0 : ℝ) ≤ 3 * a - b - 1 := by linarith
      linarith
    have hpos6 : (0 : ℝ) < (6 : ℝ) := by norm_num
    have hfinal : ((b + 1) * Real.log T - a * (Real.log T - 2) - ((b + 1) - a)) / (2 * π) ≤
        ((b + 1) * Real.log T - a * (Real.log T - 2) - ((b + 1) - a)) / 6 :=
      div_le_div_of_nonneg_left hM' hpos6 h6π
    have hLHS : ((b + 1) * Real.log ((b + 1) / (2 * π)) / (2 * π) - (b + 1) / (2 * π) + 7 / 8) -
          (a * Real.log (a / (2 * π)) / (2 * π) - a / (2 * π) + 7 / 8) =
        ((b + 1) * Real.log ((b + 1) / (2 * π)) - a * Real.log (a / (2 * π))) / (2 * π) -
          ((b + 1) - a) / (2 * π) := by ring
    rw [hLHS]
    have hsubdiv : ((b + 1) * Real.log T - a * (Real.log T - 2)) / (2 * π) - ((b + 1) - a) / (2 * π) =
        ((b + 1) * Real.log T - a * (Real.log T - 2) - ((b + 1) - a)) / (2 * π) := (sub_div _ _ _).symm
    have h6nonneg : (0 : ℝ) ≤ ((b + 1) - a) / 6 := div_nonneg (by linarith) (by norm_num)
    linarith [hdiv, hfinal, hsubdiv]

  -- remainder bound
  have hrem : LeanLab.KadiriLumley2014.Task259.countRemainder (b + 1) +
      LeanLab.KadiriLumley2014.Task259.countRemainder a ≤ (6 / 5) * Real.log T + 21 / 5 := by
    unfold LeanLab.KadiriLumley2014.Task259.countRemainder
    have h1 : 0.137 * Real.log (b + 1) + 0.137 * Real.log a ≤ 0.137 * (2 * Real.log T + 3) := by
      linarith [hlogb1, hloga]
    have h2 : 0.443 * Real.log (Real.log (b + 1)) + 0.443 * Real.log (Real.log a) ≤
        0.443 * (2 * Real.log T + 1) := by
      linarith [hloglog_b1, hloglog_a]
    linarith [h1, h2]
  linarith [hcm, hrem]

private theorem rosser_window_le_zm3q7 (T a b : ℝ) (hT : 2.44 * 10 ^ 12 ≤ T)
    (ha : T ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * T) :
    LeanLab.KadiriLumley2014.Task259.zeroCount (b + 1) -
        LeanLab.KadiriLumley2014.Task259.zeroCount a ≤
      ((b + 1) * (Real.log T) - a * (Real.log T - 2)) / 6 + (6 / 5) * Real.log T + 21 / 5 := by
  have hT0 : (0 : ℝ) < T := by linarith
  have ha0 : (0 : ℝ) < a := by linarith
  have hb10 : (0 : ℝ) < b + 1 := by linarith
  have ha2 : (2 : ℝ) ≤ a := by linarith
  have hb12 : (2 : ℝ) ≤ b + 1 := by linarith
  have hR1 := LeanLab.KadiriLumley2014.Task259.published_zero_count (b + 1) hb12
  have hR2 := LeanLab.KadiriLumley2014.Task259.published_zero_count a ha2
  have h1 : LeanLab.KadiriLumley2014.Task259.zeroCount (b + 1) ≤
      LeanLab.KadiriLumley2014.Task259.countMain (b + 1) +
        LeanLab.KadiriLumley2014.Task259.countRemainder (b + 1) := by
    have h := (abs_le.mp hR1).2
    linarith
  have h2 : LeanLab.KadiriLumley2014.Task259.countMain a -
      LeanLab.KadiriLumley2014.Task259.countRemainder a ≤
        LeanLab.KadiriLumley2014.Task259.zeroCount a := by
    have h := (abs_le.mp hR2).1
    linarith
  have h3 := count_window_le_zm3q7 T a b hT ha hab hb
  linarith

/-- LEAF: the zero-count estimate on the bottom part of the shell,
`T < |Im z| <= (5 / 4) * T`, with the corresponding fourth of the target bound
`(T / 4) * log T`. The height range is a strict sub-range of the target shell. -/
theorem shell_zero_count_low (T : ℝ) (hT : 2.44 * 10 ^ 12 ≤ T) (s : Finset ℂ)
    (hs : ∀ z ∈ s, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ T < |z.im| ∧
      |z.im| ≤ (5 / 4) * T) :
    (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ)) ≤ (T / 4) * Real.log T := by
  classical
  let f : ℂ → ℝ := fun z => (analyticOrderNatAt riemannZeta z : ℝ)
  have hT0 : (0 : ℝ) < T := by linarith
  have hL : (28 : ℝ) ≤ Real.log T := log_T0_ge_zm3q7.trans (Real.log_le_log (by norm_num : (0 : ℝ) < 2.44 * 10 ^ 12) hT)
  have hTL6 : (T / 6) * 28 ≤ (T / 6) * Real.log T := mul_le_mul_of_nonneg_left hL (by positivity)
  have hLT : Real.log T ≤ T := by have h := Real.log_le_sub_one_of_pos hT0; linarith
  have hpos : (∑ z ∈ s.filter (fun z : ℂ => 0 < z.im), f z) ≤
      ((5 / 4 * T + 1) * Real.log T - T * (Real.log T - 2)) / 6 + (6 / 5) * Real.log T + 21 / 5 := by
    have hfilt : ∀ z ∈ s.filter (fun z : ℂ => 0 < z.im), riemannZeta z = 0 ∧ 0 < z.re ∧
        z.re < 1 ∧ 0 < z.im ∧ T ≤ z.im ∧ z.im < 5 / 4 * T + 1 := by
      intro z hz
      rw [Finset.mem_filter] at hz
      obtain ⟨hzs, him⟩ := hz
      obtain ⟨hzero, hlo, hhi, hheightLo, hheightHi⟩ := hs z hzs
      rw [abs_of_pos him] at hheightLo hheightHi
      exact ⟨hzero, hlo, hhi, him, le_of_lt hheightLo, by linarith⟩
    exact (window_sum_le_zm3q7 T (5 / 4 * T) (by linarith) (by linarith) _ hfilt).trans
      (rosser_window_le_zm3q7 T T (5 / 4 * T) hT (le_refl T) (by linarith) (by linarith))
  have hminus : (∑ z ∈ s.filter (fun z : ℂ => ¬ 0 < z.im), f z) ≤
      ((5 / 4 * T + 1) * Real.log T - T * (Real.log T - 2)) / 6 + (6 / 5) * Real.log T + 21 / 5 := by
    let u := s.filter (fun z => ¬ 0 < z.im)
    let reflect : ℂ → ℂ := fun z => 1 - z
    have hrev : (∑ z ∈ u, f (reflect z)) = ∑ z ∈ u, f z := by
      apply Finset.sum_congr rfl
      intro z hz
      have h := LeanLab.PNTPort.ZetaZeros.ord_one_sub (hs z (Finset.mem_filter.mp hz).1).2.1
        (hs z (Finset.mem_filter.mp hz).1).2.2.1
      show (analyticOrderNatAt riemannZeta (1 - z) : ℝ) = (analyticOrderNatAt riemannZeta z : ℝ)
      exact_mod_cast h
    have himg : (∑ w ∈ u.image reflect, f w) ≤
        ((5 / 4 * T + 1) * Real.log T - T * (Real.log T - 2)) / 6 + (6 / 5) * Real.log T + 21 / 5 := by
      have hfilt : ∀ w ∈ u.image reflect, riemannZeta w = 0 ∧ 0 < w.re ∧
          w.re < 1 ∧ 0 < w.im ∧ T ≤ w.im ∧ w.im < 5 / 4 * T + 1 := by
        intro w hw
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨hzin, hnonpos⟩ := Finset.mem_filter.mp hz
        obtain ⟨hzero, hlo, hhi, hheightLo, hheightHi⟩ := hs z hzin
        rw [abs_of_nonpos (le_of_not_gt hnonpos)] at hheightLo hheightHi
        refine ⟨LeanLab.PNTPort.ZetaZeros.zeta_one_sub_eq_zero hlo hhi hzero, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [reflect, Complex.sub_re, Complex.one_re]; linarith
        · simp only [reflect, Complex.sub_re, Complex.one_re]; linarith
        · simpa [reflect] using show (0 : ℝ) < -z.im by linarith
        · simpa [reflect] using show (T : ℝ) ≤ -z.im by linarith
        · simp only [reflect, Complex.sub_im, Complex.one_im]; linarith
      exact (window_sum_le_zm3q7 T (5 / 4 * T) (by linarith) (by linarith) _ hfilt).trans
        (rosser_window_le_zm3q7 T T (5 / 4 * T) hT (le_refl T) (by linarith) (by linarith))
    have hinj : Set.InjOn reflect (u : Set ℂ) := by
      intro a' _ b' _ hab'
      have h := congrArg reflect hab'
      simpa [reflect] using h
    rw [Finset.sum_image hinj] at himg
    rwa [hrev] at himg
  rw [← Finset.sum_filter_add_sum_filter_not s (fun z : ℂ => 0 < z.im)]
  have hC : 2 * (((5 / 4 * T + 1) * Real.log T - T * (Real.log T - 2)) / 6 +
      (6 / 5) * Real.log T + 21 / 5) ≤ (T / 4) * Real.log T := by
    nlinarith [hTL6, hLT, hT, hL]
  linarith [hpos, hminus]

/-- LEAF: the zero-count estimate on the middle part of the shell,
`(5 / 4) * T < |Im z| <= (3 / 2) * T`, with the corresponding fourth of the target
bound `(T / 4) * log T`. The height range is a strict sub-range of the target shell. -/
theorem shell_zero_count_mid (T : ℝ) (hT : 2.44 * 10 ^ 12 ≤ T) (s : Finset ℂ)
    (hs : ∀ z ∈ s, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ (5 / 4) * T < |z.im| ∧
      |z.im| ≤ (3 / 2) * T) :
    (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ)) ≤ (T / 4) * Real.log T := by
  classical
  let f : ℂ → ℝ := fun z => (analyticOrderNatAt riemannZeta z : ℝ)
  have hT0 : (0 : ℝ) < T := by linarith
  have hL : (28 : ℝ) ≤ Real.log T := log_T0_ge_zm3q7.trans (Real.log_le_log (by norm_num : (0 : ℝ) < 2.44 * 10 ^ 12) hT)
  have hTL6 : (T / 6) * 28 ≤ (T / 6) * Real.log T := mul_le_mul_of_nonneg_left hL (by positivity)
  have hLT : Real.log T ≤ T := by have h := Real.log_le_sub_one_of_pos hT0; linarith
  have hpos : (∑ z ∈ s.filter (fun z : ℂ => 0 < z.im), f z) ≤
      ((3 / 2 * T + 1) * Real.log T - 5 / 4 * T * (Real.log T - 2)) / 6 +
        (6 / 5) * Real.log T + 21 / 5 := by
    have hfilt : ∀ z ∈ s.filter (fun z : ℂ => 0 < z.im), riemannZeta z = 0 ∧ 0 < z.re ∧
        z.re < 1 ∧ 0 < z.im ∧ 5 / 4 * T ≤ z.im ∧ z.im < 3 / 2 * T + 1 := by
      intro z hz
      rw [Finset.mem_filter] at hz
      obtain ⟨hzs, him⟩ := hz
      obtain ⟨hzero, hlo, hhi, hheightLo, hheightHi⟩ := hs z hzs
      rw [abs_of_pos him] at hheightLo hheightHi
      exact ⟨hzero, hlo, hhi, him, le_of_lt hheightLo, by linarith⟩
    exact (window_sum_le_zm3q7 (5 / 4 * T) (3 / 2 * T) (by linarith) (by linarith) _ hfilt).trans
      (rosser_window_le_zm3q7 T (5 / 4 * T) (3 / 2 * T) hT (by linarith) (by linarith)
        (by linarith))
  have hminus : (∑ z ∈ s.filter (fun z : ℂ => ¬ 0 < z.im), f z) ≤
      ((3 / 2 * T + 1) * Real.log T - 5 / 4 * T * (Real.log T - 2)) / 6 +
        (6 / 5) * Real.log T + 21 / 5 := by
    let u := s.filter (fun z => ¬ 0 < z.im)
    let reflect : ℂ → ℂ := fun z => 1 - z
    have hrev : (∑ z ∈ u, f (reflect z)) = ∑ z ∈ u, f z := by
      apply Finset.sum_congr rfl
      intro z hz
      have h := LeanLab.PNTPort.ZetaZeros.ord_one_sub (hs z (Finset.mem_filter.mp hz).1).2.1
        (hs z (Finset.mem_filter.mp hz).1).2.2.1
      show (analyticOrderNatAt riemannZeta (1 - z) : ℝ) = (analyticOrderNatAt riemannZeta z : ℝ)
      exact_mod_cast h
    have himg : (∑ w ∈ u.image reflect, f w) ≤
        ((3 / 2 * T + 1) * Real.log T - 5 / 4 * T * (Real.log T - 2)) / 6 +
          (6 / 5) * Real.log T + 21 / 5 := by
      have hfilt : ∀ w ∈ u.image reflect, riemannZeta w = 0 ∧ 0 < w.re ∧
          w.re < 1 ∧ 0 < w.im ∧ 5 / 4 * T ≤ w.im ∧ w.im < 3 / 2 * T + 1 := by
        intro w hw
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨hzin, hnonpos⟩ := Finset.mem_filter.mp hz
        obtain ⟨hzero, hlo, hhi, hheightLo, hheightHi⟩ := hs z hzin
        rw [abs_of_nonpos (le_of_not_gt hnonpos)] at hheightLo hheightHi
        refine ⟨LeanLab.PNTPort.ZetaZeros.zeta_one_sub_eq_zero hlo hhi hzero, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [reflect, Complex.sub_re, Complex.one_re]; linarith
        · simp only [reflect, Complex.sub_re, Complex.one_re]; linarith
        · simpa [reflect] using show (0 : ℝ) < -z.im by linarith
        · simpa [reflect] using show (5 / 4 : ℝ) * T ≤ -z.im by linarith
        · simp only [reflect, Complex.sub_im, Complex.one_im]; linarith
      exact (window_sum_le_zm3q7 (5 / 4 * T) (3 / 2 * T) (by linarith) (by linarith) _ hfilt).trans
        (rosser_window_le_zm3q7 T (5 / 4 * T) (3 / 2 * T) hT (by linarith) (by linarith)
          (by linarith))
    have hinj : Set.InjOn reflect (u : Set ℂ) := by
      intro a' _ b' _ hab'
      have h := congrArg reflect hab'
      simpa [reflect] using h
    rw [Finset.sum_image hinj] at himg
    rwa [hrev] at himg
  rw [← Finset.sum_filter_add_sum_filter_not s (fun z : ℂ => 0 < z.im)]
  have hC : 2 * (((3 / 2 * T + 1) * Real.log T - 5 / 4 * T * (Real.log T - 2)) / 6 +
      (6 / 5) * Real.log T + 21 / 5) ≤ (T / 4) * Real.log T := by
    nlinarith [hTL6, hLT, hT, hL]
  linarith [hpos, hminus]

/-- LEAF: the zero-count estimate on the top half of the shell,
`(3 / 2) * T < |Im z| <= 2 * T`, with the corresponding half of the target bound
`(T / 2) * log T`. The height range is a strict sub-range of the target shell. -/
theorem shell_zero_count_high (T : ℝ) (hT : 2.44 * 10 ^ 12 ≤ T) (s : Finset ℂ)
    (hs : ∀ z ∈ s, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ (3 / 2) * T < |z.im| ∧
      |z.im| ≤ 2 * T) :
    (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ)) ≤ (T / 2) * Real.log T := by
  classical
  let f : ℂ → ℝ := fun z => (analyticOrderNatAt riemannZeta z : ℝ)
  have hT0 : (0 : ℝ) < T := by linarith
  have hL : (28 : ℝ) ≤ Real.log T := log_T0_ge_zm3q7.trans (Real.log_le_log (by norm_num : (0 : ℝ) < 2.44 * 10 ^ 12) hT)
  have hTL3 : (T / 3) * 28 ≤ (T / 3) * Real.log T := mul_le_mul_of_nonneg_left hL (by positivity)
  have hLT : Real.log T ≤ T := by have h := Real.log_le_sub_one_of_pos hT0; linarith
  have hpos : (∑ z ∈ s.filter (fun z : ℂ => 0 < z.im), f z) ≤
      ((2 * T + 1) * Real.log T - 3 / 2 * T * (Real.log T - 2)) / 6 +
        (6 / 5) * Real.log T + 21 / 5 := by
    have hfilt : ∀ z ∈ s.filter (fun z : ℂ => 0 < z.im), riemannZeta z = 0 ∧ 0 < z.re ∧
        z.re < 1 ∧ 0 < z.im ∧ 3 / 2 * T ≤ z.im ∧ z.im < 2 * T + 1 := by
      intro z hz
      rw [Finset.mem_filter] at hz
      obtain ⟨hzs, him⟩ := hz
      obtain ⟨hzero, hlo, hhi, hheightLo, hheightHi⟩ := hs z hzs
      rw [abs_of_pos him] at hheightLo hheightHi
      exact ⟨hzero, hlo, hhi, him, le_of_lt hheightLo, by linarith⟩
    exact (window_sum_le_zm3q7 (3 / 2 * T) (2 * T) (by linarith) (by linarith) _ hfilt).trans
      (rosser_window_le_zm3q7 T (3 / 2 * T) (2 * T) hT (by linarith) (by linarith) (by linarith))
  have hminus : (∑ z ∈ s.filter (fun z : ℂ => ¬ 0 < z.im), f z) ≤
      ((2 * T + 1) * Real.log T - 3 / 2 * T * (Real.log T - 2)) / 6 +
        (6 / 5) * Real.log T + 21 / 5 := by
    let u := s.filter (fun z => ¬ 0 < z.im)
    let reflect : ℂ → ℂ := fun z => 1 - z
    have hrev : (∑ z ∈ u, f (reflect z)) = ∑ z ∈ u, f z := by
      apply Finset.sum_congr rfl
      intro z hz
      have h := LeanLab.PNTPort.ZetaZeros.ord_one_sub (hs z (Finset.mem_filter.mp hz).1).2.1
        (hs z (Finset.mem_filter.mp hz).1).2.2.1
      show (analyticOrderNatAt riemannZeta (1 - z) : ℝ) = (analyticOrderNatAt riemannZeta z : ℝ)
      exact_mod_cast h
    have himg : (∑ w ∈ u.image reflect, f w) ≤
        ((2 * T + 1) * Real.log T - 3 / 2 * T * (Real.log T - 2)) / 6 +
          (6 / 5) * Real.log T + 21 / 5 := by
      have hfilt : ∀ w ∈ u.image reflect, riemannZeta w = 0 ∧ 0 < w.re ∧
          w.re < 1 ∧ 0 < w.im ∧ 3 / 2 * T ≤ w.im ∧ w.im < 2 * T + 1 := by
        intro w hw
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨hzin, hnonpos⟩ := Finset.mem_filter.mp hz
        obtain ⟨hzero, hlo, hhi, hheightLo, hheightHi⟩ := hs z hzin
        rw [abs_of_nonpos (le_of_not_gt hnonpos)] at hheightLo hheightHi
        refine ⟨LeanLab.PNTPort.ZetaZeros.zeta_one_sub_eq_zero hlo hhi hzero, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [reflect, Complex.sub_re, Complex.one_re]; linarith
        · simp only [reflect, Complex.sub_re, Complex.one_re]; linarith
        · simpa [reflect] using show (0 : ℝ) < -z.im by linarith
        · simpa [reflect] using show (3 / 2 : ℝ) * T ≤ -z.im by linarith
        · simp only [reflect, Complex.sub_im, Complex.one_im]; linarith
      exact (window_sum_le_zm3q7 (3 / 2 * T) (2 * T) (by linarith) (by linarith) _ hfilt).trans
        (rosser_window_le_zm3q7 T (3 / 2 * T) (2 * T) hT (by linarith) (by linarith) (by linarith))
    have hinj : Set.InjOn reflect (u : Set ℂ) := by
      intro a' _ b' _ hab'
      have h := congrArg reflect hab'
      simpa [reflect] using h
    rw [Finset.sum_image hinj] at himg
    rwa [hrev] at himg
  rw [← Finset.sum_filter_add_sum_filter_not s (fun z : ℂ => 0 < z.im)]
  have hC : 2 * (((2 * T + 1) * Real.log T - 3 / 2 * T * (Real.log T - 2)) / 6 +
      (6 / 5) * Real.log T + 21 / 5) ≤ (T / 2) * Real.log T := by
    nlinarith [hTL3, hLT, hT, hL]
  linarith [hpos, hminus]

/-- Assembly of the target from the three height sub-range leaves. The set `s` is
partitioned successively at `(5 / 4) * T` and `(3 / 2) * T`; the three pieces satisfy
the three leaf hypotheses, and the three right sides add to `T * log T`. CONDITIONAL
ON the three LEAF estimates. -/
theorem shell_zero_count_split (T : ℝ) (hT : 2.44 * 10 ^ 12 ≤ T) (s : Finset ℂ)
    (hs : ∀ z ∈ s, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ T < |z.im| ∧ |z.im| ≤ 2 * T) :
    (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ)) ≤ T * Real.log T := by
  classical
  let f : ℂ → ℝ := fun z => (analyticOrderNatAt riemannZeta z : ℝ)
  change (∑ z ∈ s, f z) ≤ T * Real.log T
  have hsplit1 := Finset.sum_filter_add_sum_filter_not s
    (fun z : ℂ => |z.im| ≤ (5 / 4) * T) f
  have hsplit2 := Finset.sum_filter_add_sum_filter_not
    (s.filter (fun z : ℂ => ¬ |z.im| ≤ (5 / 4) * T))
    (fun z : ℂ => |z.im| ≤ (3 / 2) * T) f
  have hlow : (∑ z ∈ s.filter (fun z : ℂ => |z.im| ≤ (5 / 4) * T), f z) ≤
      (T / 4) * Real.log T := by
    apply shell_zero_count_low T hT
    intro z hz
    rw [Finset.mem_filter] at hz
    have h := hs z hz.1
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hz.2⟩
  have hmid : (∑ z ∈ (s.filter (fun z : ℂ => ¬ |z.im| ≤ (5 / 4) * T)).filter
      (fun z : ℂ => |z.im| ≤ (3 / 2) * T), f z) ≤ (T / 4) * Real.log T := by
    apply shell_zero_count_mid T hT
    intro z hz
    rw [Finset.mem_filter] at hz
    have hzA := hz.1
    rw [Finset.mem_filter] at hzA
    have h := hs z hzA.1
    refine ⟨h.1, h.2.1, h.2.2.1, lt_of_not_ge hzA.2, hz.2⟩
  have hhigh : (∑ z ∈ (s.filter (fun z : ℂ => ¬ |z.im| ≤ (5 / 4) * T)).filter
      (fun z : ℂ => ¬ |z.im| ≤ (3 / 2) * T), f z) ≤ (T / 2) * Real.log T := by
    apply shell_zero_count_high T hT
    intro z hz
    rw [Finset.mem_filter] at hz
    have hzA := hz.1
    rw [Finset.mem_filter] at hzA
    have h := hs z hzA.1
    refine ⟨h.1, h.2.1, h.2.2.1, lt_of_not_ge hz.2, h.2.2.2.2⟩
  have htotal : (∑ z ∈ s, f z) =
      (∑ z ∈ s.filter (fun z : ℂ => |z.im| ≤ (5 / 4) * T), f z) +
        ((∑ z ∈ (s.filter (fun z : ℂ => ¬ |z.im| ≤ (5 / 4) * T)).filter
          (fun z : ℂ => |z.im| ≤ (3 / 2) * T), f z) +
         (∑ z ∈ (s.filter (fun z : ℂ => ¬ |z.im| ≤ (5 / 4) * T)).filter
          (fun z : ℂ => ¬ |z.im| ≤ (3 / 2) * T), f z)) := by
    rw [← hsplit1, ← hsplit2]
  have hfrac : (T / 4) * Real.log T + ((T / 4) * Real.log T + (T / 2) * Real.log T) =
      T * Real.log T := by ring
  linarith [htotal, hlow, hmid, hhigh, hfrac]

end LeanLab.ChirreHagen2025.Decomp536aSplitMassP4

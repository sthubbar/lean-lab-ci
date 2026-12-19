/-
Kumchev and Liu 2007, P0088. Decomposition of leaf_termA_low_theta for
FREE-nv-14 task10656. This file splits the low-theta₂ major arc term A
into 8 LEAF lemmas (L3–L10 from the dossier) plus an assembly theorem.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_major_arc_low_theta_terms
import LeanLab.KumchevLiu2007.SPLIT_block_inner_model_tail

namespace LeanLab.KumchevLiu2007.Task768e

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: L3: Refined Abel bound for decreasing weights.
Let N ∈ ℕ, s ∈ ℤ, 0 < b ≤ 1/2, and real w₀ ≥ w₁ ≥ … ≥ w_N ≥ 0.
Then |∑_{i=0}^N w_i K_b(s+i)| ≤ 4 [w_N g_b(s+N) + w_0 g_b(s-1) + ∑_{i=0}^{N-1} (w_i - w_{i+1}) g_b(s+i)],
where g_b(k) = min(1, 1/(b(|k|+1))).
Proof: kernel_weighted_range, then triangle inequality with L1 applied termwise. -/
theorem LEAF_L3_refined_abel_bound {N : ℕ} {s : ℤ} {b : ℝ} {w : ℕ → ℝ}
    (hb : 0 < b) (hb' : b ≤ 1 / 2)
    (hmono : ∀ i, i < N → w i ≥ w (i + 1))
    (hnonneg : ∀ i, i ≤ N → 0 ≤ w i) :
    |∑ i ∈ Finset.range (N + 1), w i *
      (if (s + i : ℤ) = 0 then (1 : ℝ) - 2 * b else -Real.sin (2 * Real.pi * (s + i : ℝ) * b) / (Real.pi * (s + i : ℝ)))|
    ≤ 4 * (w N * min 1 (1 / (b * (|((s + N : ℤ) : ℝ)| + 1))) +
            w 0 * min 1 (1 / (b * (|((s - 1 : ℤ) : ℝ)| + 1))) +
            ∑ i ∈ Finset.range N, (w i - w (i + 1)) * min 1 (1 / (b * (|((s + i : ℤ) : ℝ)| + 1)))) := by
  have hk (k : ℤ) :
      (if k = 0 then (1 : ℝ) - 2 * b else -Real.sin (2 * Real.pi * (k : ℝ) * b) / (Real.pi * (k : ℝ))) =
        (if k = 0 then (1 : ℝ) else 0) -
          (if k = 0 then 2 * b else Real.sin (2 * Real.pi * (k : ℝ) * b) / (Real.pi * (k : ℝ))) := by
    split_ifs <;> simp [neg_div]
  have hrewrite :
      |∑ i ∈ Finset.range (N + 1), w i *
        (if (s + i : ℤ) = 0 then (1 : ℝ) - 2 * b else
          -Real.sin (2 * Real.pi * (s + i : ℝ) * b) / (Real.pi * (s + i : ℝ)))| =
      |∑ i ∈ Finset.range (N + 1), w i *
        ((if (s + i : ℤ) = 0 then (1 : ℝ) else 0) -
          (if (s + i : ℤ) = 0 then 2 * b else
            Real.sin (2 * Real.pi * (s + i : ℝ) * b) / (Real.pi * (s + i : ℝ))))| := by
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hki := hk (s + (i : ℤ))
    push_cast at hki
    rw [hki]
  rw [hrewrite]
  have hsum := BlockSplit628.kernel_weighted_range b s w N
  push_cast at hsum
  rw [hsum]
  generalize hP : (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * Real.pi * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * Real.pi * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) = P
  have hpform (k : ℤ) :
      (if 0 ≤ k then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * Real.pi * (i : ℝ) * tt) - 1) NN tt) b k.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * Real.pi * (i : ℝ) * tt) - 1) NN tt) b (-k-1).toNat) / 2) = P b k :=
    congrFun (congrFun hP b) k
  simp_rw [hpform]
  change |w N * P b (s + N) - w 0 * P b (s - 1) -
    ∑ i ∈ Finset.range N, (w (i + 1) - w i) * P b (s + i)| ≤ _
  have hp (k : ℤ) : |P b k| ≤ 4 * min 1 (1 / (b * (|(k : ℝ)| + 1))) := by
    rw [← hP]
    exact BlockSplit628.kernelPrimitive_min_bound b k hb hb'
  have hendN : |w N * P b (s + N)| ≤ w N * (4 * min 1 (1 / (b * (|((s + N : ℤ) : ℝ)| + 1)))) := by
    rw [abs_mul, abs_of_nonneg (hnonneg N le_rfl)]
    exact mul_le_mul_of_nonneg_left (hp (s + N)) (hnonneg N le_rfl)
  have hend0 : |w 0 * P b (s - 1)| ≤ w 0 * (4 * min 1 (1 / (b * (|((s - 1 : ℤ) : ℝ)| + 1)))) := by
    rw [abs_mul, abs_of_nonneg (hnonneg 0 (Nat.zero_le N))]
    exact mul_le_mul_of_nonneg_left (hp (s - 1)) (hnonneg 0 (Nat.zero_le N))
  have hvar : |∑ i ∈ Finset.range N, (w (i + 1) - w i) * P b (s + i)| ≤
      ∑ i ∈ Finset.range N, (w i - w (i + 1)) * (4 * min 1 (1 / (b * (|((s + i : ℤ) : ℝ)| + 1)))) := by
    calc
      _ ≤ ∑ i ∈ Finset.range N, |(w (i + 1) - w i) * P b (s + i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        have hmono' : w (i + 1) ≤ w i := hmono i (Finset.mem_range.mp hi)
        rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hmono'), neg_sub]
        exact mul_le_mul_of_nonneg_left (hp (s + i)) (sub_nonneg.mpr hmono')
  have hfactor : (∑ i ∈ Finset.range N,
      (w i - w (i + 1)) * (4 * min 1 (1 / (b * (|((s + i : ℤ) : ℝ)| + 1))))) =
      4 * ∑ i ∈ Finset.range N,
        (w i - w (i + 1)) * min 1 (1 / (b * (|((s + i : ℤ) : ℝ)| + 1))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have htri := norm_sub_le (w N * P b (s + N) - w 0 * P b (s - 1))
    (∑ i ∈ Finset.range N, (w (i + 1) - w i) * P b (s + i))
  have htri' := norm_sub_le (w N * P b (s + N)) (w 0 * P b (s - 1))
  simp only [Real.norm_eq_abs] at htri htri'
  calc
    |w N * P b (s + N) - w 0 * P b (s - 1) -
        ∑ i ∈ Finset.range N, (w (i + 1) - w i) * P b (s + i)| ≤
      |w N * P b (s + N)| + |w 0 * P b (s - 1)| +
        |∑ i ∈ Finset.range N, (w (i + 1) - w i) * P b (s + i)| := by
          linarith
    _ ≤ w N * (4 * min 1 (1 / (b * (|((s + N : ℤ) : ℝ)| + 1)))) +
        w 0 * (4 * min 1 (1 / (b * (|((s - 1 : ℤ) : ℝ)| + 1)))) +
        ∑ i ∈ Finset.range N, (w i - w (i + 1)) * (4 * min 1 (1 / (b * (|((s + i : ℤ) : ℝ)| + 1)))) :=
      add_le_add (add_le_add hendN hend0) hvar
    _ = 4 * (w N * min 1 (1 / (b * (|((s + N : ℤ) : ℝ)| + 1))) +
        w 0 * min 1 (1 / (b * (|((s - 1 : ℤ) : ℝ)| + 1))) +
        ∑ i ∈ Finset.range N, (w i - w (i + 1)) * min 1 (1 / (b * (|((s + i : ℤ) : ℝ)| + 1)))) := by
      rw [hfactor]
      ring

/-- LEAF: L4: The log weight on the window.
For X ≥ 3 and 0 < Y ≤ X, let W' = {m ∈ ℕ : max(2, X-Y) ≤ m < X}. Then:
(i) W' is empty or equals {m_lo, …, m_lo+N};
(ii) ∑_{m∈W} w(m) c_m = ∑_{m∈W'} w(m) c_m for any c (since w(0)=w(1)=0 in Lean);
(iii) m ↦ 1/log m is positive and decreasing on W', with 1/log m_lo ≤ 1/log 2 < 3/2. -/
theorem LEAF_L4_log_weight_on_window {X Y : ℝ} (hX : 3 ≤ X) (hY : 0 < Y) (hYX : Y ≤ X) :
    ∃ (W' : Finset ℕ) (m_lo N : ℕ),
      (W' = ∅ ∨ W' = Finset.Icc m_lo (m_lo + N)) ∧
      (∀ (c : ℕ → ℂ), ∑ m ∈ primeWindow X Y, (1 / Real.log (m : ℝ) : ℂ) * c m = ∑ m ∈ W', (1 / Real.log (m : ℝ) : ℂ) * c m) ∧
      (W' = ∅ ∨ (∀ m ∈ W', 1 < (m : ℝ) ∧ 0 < Real.log (m : ℝ) ∧ Real.log (m : ℝ) ≥ Real.log (m_lo : ℝ))) ∧
      (W' = ∅ ∨ (1 / Real.log (m_lo : ℝ) : ℝ) < 3 / 2) := by
  rw [Task556d.primeWindow_eq_Ico]
  generalize ha : ⌈X - Y⌉₊ = a
  generalize hu : ⌈X⌉₊ = u
  generalize hl : max 2 a = l
  have ha_l : a ≤ l := by
    rw [← hl]
    exact le_max_right _ _
  have h2_l : 2 ≤ l := by
    rw [← hl]
    exact le_max_left _ _
  have hsum : ∀ (c : ℕ → ℂ),
      (∑ m ∈ Finset.Ico a u, (1 / Real.log (m : ℝ) : ℂ) * c m) =
        ∑ m ∈ Finset.Ico l u, (1 / Real.log (m : ℝ) : ℂ) * c m := by
    intro c
    symm
    apply Finset.sum_subset
    · intro m hm
      have hm' := Finset.mem_Ico.mp hm
      exact Finset.mem_Ico.mpr ⟨ha_l.trans hm'.1, hm'.2⟩
    · intro m hmI hmnot
      have hm2 : m < 2 := by
        by_contra h
        apply hmnot
        apply Finset.mem_Ico.mpr
        refine ⟨?_, (Finset.mem_Ico.mp hmI).2⟩
        rw [← hl]
        exact max_le (le_of_not_gt h) (Finset.mem_Ico.mp hmI).1
      have hmc : m = 0 ∨ m = 1 := by omega
      rcases hmc with rfl | rfl <;> simp
  by_cases he : Finset.Ico l u = ∅
  · exact ⟨Finset.Ico l u, l, 0, Or.inl he, hsum, Or.inl he, Or.inl he⟩
  · have hne : (Finset.Ico l u).Nonempty := Finset.nonempty_iff_ne_empty.mpr he
    obtain ⟨m, hm⟩ := hne
    have hlu : l < u := by
      have hm' := Finset.mem_Ico.mp hm
      omega
    refine ⟨Finset.Ico l u, l, u - 1 - l, Or.inr ?_, hsum, Or.inr ?_, Or.inr ?_⟩
    · ext m
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    · intro m hm
      have hm' := Finset.mem_Ico.mp hm
      have hm2 : 2 ≤ m := h2_l.trans hm'.1
      have hm1 : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
      have hlpos : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
      have hcast : (l : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm'.1
      exact ⟨hm1, Real.log_pos hm1, Real.log_le_log hlpos hcast⟩
    · have hlpos : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
      have h2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h2le : Real.log 2 ≤ Real.log (l : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast h2_l)
      have hrec : 1 / Real.log (l : ℝ) ≤ 1 / Real.log 2 :=
        one_div_le_one_div_of_le h2pos h2le
      apply hrec.trans_lt
      apply (div_lt_iff₀ h2pos).2
      have hh := Real.log_two_gt_d9
      norm_num at hh ⊢
      nlinarith

/-- LEAF: L5: Shell lemma for squares.
For real R ≥ 2, 0 < b ≤ 1/2 and every t ∈ ℤ:
∑_{m ∈ ℕ, R/2 ≤ m < R} g_b(t + m²) ≤ 2 + 2(1 + log R)/(bR),
where g_b(k) = min(1, 1/(b(|k|+1))).
Proof: Consecutive squares in the range differ by 2m+1 ≥ R+1. Hence the k-th square
on either side of -t has |t+m²| ≥ kR. Each side contributes ≤ 1 + ∑_{k=1}^# 1/(bkR) ≤ 1 + (1+log #)/(bR).
Finally # {m} ≤ R/2+1 ≤ R. -/
theorem LEAF_L5_shell_lemma_for_squares {R b : ℝ} {t : ℤ}
    (hR : 2 ≤ R) (hb : 0 < b) (hb' : b ≤ 1 / 2) :
    (∑ m ∈ Finset.Icc (⌈R / 2⌉₊) (⌈R⌉₊ - 1),
      min 1 (1 / (b * (|((t + (m : ℤ) ^ 2 : ℤ) : ℝ)| + 1)))) ≤
    2 + 2 * (1 + Real.log R) / (b * R) := by
  sorry

/-- LEAF: L6: Square-side weight (f2 bound).
Let Y ≥ 4, P ≥ 1, z₀ = Y^(1/4) P^(-2), and assume e ≤ z₀ and z₀² ≤ √Y/2.
Then for every m ∈ SW (the square root window):
0 ≤ f2Weight(z₀, m) ≤ 2 / log z₀.
Proof: z₀ ≤ √m since m ≥ √Y/2 ≥ z₀². Nonnegativity is proved `f2Weight_nonneg`.
By `f2_integral_le`, f2Weight(z₀, m) ≤ 1/log m + 1/log z₀. Since m ≥ z₀, 1/log m ≤ 1/log z₀. -/
theorem LEAF_L6_square_side_weight {Y P : ℝ} (hY : 4 ≤ Y) (hP : 1 ≤ P)
    (hz0e : Real.exp 1 ≤ Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ))
    (hz0sq : (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) ^ 2 ≤ Real.sqrt Y / 2) :
    ∀ m ∈ squareWindow Y, 0 ≤ f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) ∧
      f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) ≤ 2 / Real.log (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) := by
  intro m hm
  generalize hz0 : Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) = z0 at hz0e hz0sq ⊢
  have he1 : (1 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    norm_num at h ⊢
  have hz1 : 1 < z0 := he1.trans_le hz0e
  have hzpos : 0 < z0 := by linarith
  have hmlo : Real.sqrt Y / 2 ≤ (m : ℝ) := (Finset.mem_filter.mp hm).2.1
  have hzmsq : z0 ^ 2 ≤ (m : ℝ) := hz0sq.trans hmlo
  have hzu : z0 ≤ Real.sqrt (m : ℝ) := by
    have h := Real.sqrt_le_sqrt hzmsq
    rwa [Real.sqrt_sq hzpos.le] at h
  have hzm : z0 ≤ (m : ℝ) := by
    have hzle : z0 ≤ z0 ^ 2 := by nlinarith
    exact hzle.trans hzmsq
  have hlog : Real.log z0 ≤ Real.log (m : ℝ) := Real.log_le_log hzpos hzm
  have hrec : 1 / Real.log (m : ℝ) ≤ 1 / Real.log z0 :=
    one_div_le_one_div_of_le (Real.log_pos hz1) hlog
  refine ⟨BlockSplit628.f2Weight_nonneg z0 (m : ℝ) hz0e hzu, ?_⟩
  have hint := BlockSplit628.f2_integral_le z0 (m : ℝ) hz0e hzu
  unfold f2Weight
  calc
    1 / Real.log (m : ℝ) + ∫ t in z0..Real.sqrt (m : ℝ),
        1 / (t * Real.log t * Real.log ((m : ℝ) / t)) ≤
        1 / Real.log z0 + 1 / Real.log z0 := add_le_add hrec hint
    _ = 2 / Real.log z0 := by ring

/-- LEAF: L7: Tail bound for one q, uniform in the window.
For all real X ≥ 3 and 0 < Y ≤ X with R = √Y ≥ 2, all P ≥ 1 with z₀ as in L6
(so e ≤ z₀ and z₀² ≤ R/2), all 0 < b ≤ 1/2 and all n:
|∫_{-1/2}^{1/2} F - ∫_{-b}^{b} F| ≤ (24 / log z₀) (2 + 2(1 + log R)/(bR)),
where F = e(-nβ) T₁(X,Y,β) T₂(Y,P,β).
No relation between Y and X beyond Y ≤ X is needed.
This lemma replaces `tail_bound`/`kernel_sum_bound` and removes their ε ≤ 7/18 restriction. -/
theorem LEAF_L7_tail_bound_uniform {X Y P : ℝ} {n : ℕ} {b : ℝ}
    (hX : 3 ≤ X) (hY : 0 < Y) (hYX : Y ≤ X)
    (hR : 2 ≤ Real.sqrt Y) (hP : 1 ≤ P)
    (hz0e : Real.exp 1 ≤ Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ))
    (hz0sq : (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) ^ 2 ≤ Real.sqrt Y / 2)
    (hb : 0 < b) (hb' : b ≤ 1 / 2) :
    ‖∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
        (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
          T1 X Y β * T2 Y P β -
      ∫ β in (-b)..b,
        (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
          T1 X Y β * T2 Y P β‖ ≤
    24 / Real.log (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) *
      (2 + 2 * (1 + Real.log (Real.sqrt Y)) / (b * Real.sqrt Y)) := by
  sorry

/-- LEAF: L8: Arc sum on the low-θ₂ range.
For all B > 0, 0 < ε ≤ 5/6, η > 0 there is X₈ such that for X ≥ X₈ and
Y^(2/3+η) P^(-4) ≤ H ≤ Y P^(-4), the identity of Step 1 holds.
Proof: apply `widths_small` with K = Y^(2/3), using 4P^6 ≤ X^(7/18) ≤ K ≤ Y;
K P^(-4) ≤ Y^(2/3+η) P^(-4) ≤ H (needs Y ≥ 1); then apply `termA_eq_general`. -/
theorem LEAF_L8_arc_sum_low_theta {B ε η : ℝ} (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) (hη : 0 < η) :
    ∃ X8 : ℝ, ∀ X H : ℝ, X8 ≤ X →
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ n : ℕ,
        termA X (windowY X ε) H (Real.log X ^ B) n =
          ∑ v ∈ arcPairs (Real.log X ^ B),
            ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
              (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
              ∫ β in Set.Ioc (0 : ℝ) 1 ∩ arc (H / (Real.log X ^ B)) v,
                (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
                  T1 X (windowY X ε) β * T2 (windowY X ε) (Real.log X ^ B) β := by
  sorry

/-- LEAF: L9: Parameters and constant.
For all B > 0, 0 < ε ≤ 5/6, η > 0 there is X₉ such that for X ≥ X₉, with
L = log X, P = L^B, Y = X^(7/12+ε/2), R = √Y, z₀ = Y^(1/4) P^(-2):
(a) L ≥ 2 and P ≥ 1;
(b) 4P^6 ≤ X^(7/18);
(c) P^3/Y ≤ 1/2 (so 0 < b_q ≤ 1/2 for 1 ≤ q ≤ P) and Y P^(-3) > 1;
(d) z₀ ≥ e;
(e) P^4 ≥ 2 (equivalent to z₀² ≤ R/2);
(f) log z₀ ≥ L/10 (from log z₀ ≥ 7/48 L - 2B log L);
(g) 480 P/L ≤ 480 R P^(-1/4); also 1+log R ≤ L, since Y ≤ X.
All of (a)–(g) are "a fixed power of X beats a power of log X", uniform in ε because X^(7/12) ≤ Y ≤ X.
Then the leaf holds with C = 960, X₀ = max(X₈, X₉, threshold of R_gt_one). -/
theorem LEAF_L9_parameters {B ε η : ℝ} (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) (hη : 0 < η) :
    ∃ X9 : ℝ, ∀ X : ℝ, X9 ≤ X →
      let L := Real.log X
      let P := L ^ B
      let Y := windowY X ε
      let R := Real.sqrt Y
      let z0 := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
      2 ≤ L ∧ 1 ≤ P ∧
      4 * P ^ 6 ≤ X ^ (7 / 18 : ℝ) ∧
      P ^ 3 / Y ≤ 1 / 2 ∧ 1 < Y * P ^ (-3 : ℤ) ∧
      Real.exp 1 ≤ z0 ∧
      P ^ 4 ≥ 2 ∧
      Real.log z0 ≥ L / 10 ∧
      480 * P / L ≤ 480 * R * P ^ (-(1 / 4 : ℝ)) ∧
      1 + Real.log R ≤ L := by
  sorry

/-- LEAF: L10: Assembly of the tail bound for one q using L3–L7.
For all B > 0, 0 < ε ≤ 5/6, η > 0, there exists C₇ such that for all X ≥ max(X₈, X₉)
and H in the range, for all n : ℕ and all q ≤ P = log X ^ B,
|T_q| ≤ C₇ * √Y * P^(-1/4), where T_q = ∫_{-1/2}^{1/2} F - ∫_{-b_q}^{b_q} F.
This combines L3 (refined Abel), L4 (log weight), L5 (shell lemma), L6 (f2 weight),
and L7 (uniform tail bound). -/
theorem LEAF_L10_tail_assembly {B ε η : ℝ} (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) (hη : 0 < η) :
    ∃ C7 X10 : ℝ, 0 < C7 ∧ ∀ X H : ℝ, X10 ≤ X →
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ n : ℕ, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        let Y := windowY X ε
        let P := Real.log X ^ B
        let b_q := P ^ 3 / (q * Y)
        let z0 := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
        ‖∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
            (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
              T1 X Y β * T2 Y P β -
          ∫ β in (-b_q)..b_q,
            (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
              T1 X Y β * T2 Y P β‖ ≤
          C7 * Real.sqrt Y * P ^ (-(1 / 4 : ℝ)) := by
  sorry

/-- LEAF: Assembly of the exact low-theta term-A statement from L3-L10.
The former proof delegated to the parent theorem and was removed under the no-circles rule.
This declaration remains OPEN; no assembly from the other leaves is claimed here. -/
theorem leaf_termA_low_theta_F10656 :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ n : ℕ,
          ‖termA X (windowY X ε) H (Real.log X ^ B) n -
            series2 n (Real.log X ^ B) * (singInt X (windowY X ε) (Real.log X ^ B) n : ℂ)‖ ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  sorry

/-
Kumchev and Liu 2007, P0088. Proofs of the two tail LEAFs of SPLIT_low_theta_termA_edge_parts.lean,
page 7, the display before 27, at the endpoint eps = 5/6 where Y = X.
inner_window_edge_proved: Abel summation of the weights 1/log m1 over the whole interval from 0 to X
against the primitive of the kernel, with Task768a.kernel_weighted_range and
Task768a.kernelPrimitive_near_bound; the variation is summed with the telescoping primitive
log(1 + b x), so the loss is log(1 + b X) at most 1 + 3 log P.
outer_square_edge_proved: the sum over the square interval with J of order log(b X), not log X,
in a dyadic majorant, and Task768a.edgeDecay_sum_le for the edge part.
The statements are identical to Task768AEdge.leaf_inner_window_edge and
Task768AEdge.leaf_outer_square_edge. The helpers Kb, Fb, Phi and gb are local notations, not
definitions. No sorry. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_low_theta_termA

namespace LeanLab.KumchevLiu2007.Task768AEdgeW

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

set_option quotPrecheck false in
local notation "Kb" => (fun (b : ℝ) (k : ℤ) => ((fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b k : ℝ))

set_option quotPrecheck false in
local notation "Fb" => (fun (b : ℝ) (k : ℤ) => ((fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b k : ℝ))

/-- Abel summation with the finite primitive, keeping each variation term. -/
theorem abel_bound (b : ℝ) (s : ℤ) (w : ℕ → ℝ) (N : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, w (i+1) ≤ w i) :
    |∑ i ∈ Finset.range (N+1), w i * Kb b (s+i)| ≤
      w N * |Fb b (s+N)| + w 0 * |Fb b (s-1)| +
        ∑ i ∈ Finset.range N, (w i - w (i+1)) * |Fb b (s+i)| := by
  have h := Task768a.kernel_weighted_range b s w N
  change ∑ i ∈ Finset.range (N+1), w i * Kb b (s+i) =
    w N * Fb b (s+N) - w 0 * Fb b (s-1) - ∑ i ∈ Finset.range N, (w (i+1)-w i) * Fb b (s+i) at h
  rw [h]
  have h1 : |∑ i ∈ Finset.range N, (w (i+1)-w i) * Fb b (s+i)| ≤
      ∑ i ∈ Finset.range N, (w i - w (i+1)) * |Fb b (s+i)| := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    rw [abs_mul, abs_of_nonpos (by linarith [hm i])]
    ring
  have h2 := abs_sub (w N * Fb b (s+N) - w 0 * Fb b (s-1)) (∑ i ∈ Finset.range N, (w (i+1)-w i) * Fb b (s+i))
  have h3 := abs_sub (w N * Fb b (s+N)) (w 0 * Fb b (s-1))
  rw [abs_mul, abs_mul, abs_of_nonneg (hw N), abs_of_nonneg (hw 0)] at h3
  linarith

/-- An increment of log(1 + b x). -/
theorem log_step (b x : ℝ) (hb : 0 < b) (hx : 0 ≤ x) :
    b / (1 + b * (x+1)) ≤ Real.log (1 + b*(x+1)) - Real.log (1 + b*x) := by
  have h1 : 0 < 1 + b*x := by positivity
  have h2 : 0 < 1 + b*(x+1) := by positivity
  have hh := Real.one_sub_inv_le_log_of_pos (div_pos h2 h1)
  rw [Real.log_div h2.ne' h1.ne', inv_div] at hh
  have he : 1 - (1 + b*x)/(1 + b*(x+1)) = b / (1 + b*(x+1)) := by field_simp; ring
  linarith

set_option quotPrecheck false in
local notation "Phi" => (fun (b x : ℝ) => (if 0 ≤ x then Real.log (1 + b*x) else -Real.log (1 - b*x) : ℝ))

theorem min_mul_le (b u : ℝ) (hb : 0 < b) (hu : 0 < u) :
    b * min 1 (1/(b*u)) ≤ 2 * (b / (1 + b*u)) := by
  have hbu : 0 < b*u := by positivity
  rcases le_total (b*u) 1 with h | h
  · have : b * min 1 (1/(b*u)) ≤ b := by
      have := min_le_left (1:ℝ) (1/(b*u)); nlinarith
    rw [show 2 * (b / (1 + b*u)) = b * (2/(1+b*u)) by ring]
    have : 1 ≤ 2/(1+b*u) := by rw [le_div_iff₀ (by positivity)]; linarith
    nlinarith
  · have : b * min 1 (1/(b*u)) ≤ b * (1/(b*u)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hb.le
    apply this.trans
    rw [show 2 * (b / (1 + b*u)) = b * (2/(1+b*u)) by ring]
    apply mul_le_mul_of_nonneg_left _ hb.le
    rw [div_le_div_iff₀ hbu (by positivity)]
    linarith

theorem phi_step (b : ℝ) (k : ℤ) (hb : 0 < b) :
    b * min 1 (1/(b*(|(k:ℝ)|+1))) ≤ 2 * (Phi b ((k:ℝ)+1) - Phi b (k:ℝ)) := by
  rcases le_or_gt 0 k with hk | hk
  · have hk' : (0:ℝ) ≤ k := by exact_mod_cast hk
    rw [abs_of_nonneg hk']
    beta_reduce
    rw [if_pos (by linarith), if_pos hk']
    have := log_step b k hb hk'
    have := min_mul_le b ((k:ℝ)+1) hb (by linarith)
    linarith
  · have hk' : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    rw [abs_of_neg (by linarith)]
    beta_reduce
    rw [if_neg (show ¬ (0:ℝ) ≤ (k:ℝ) by linarith)]
    have hx : 0 ≤ -(k:ℝ) - 1 := by linarith
    have hs := log_step b (-(k:ℝ)-1) hb hx
    have hm := min_mul_le b (-(k:ℝ)) hb (by linarith)
    have hmono : b * min 1 (1/(b*(-(k:ℝ)+1))) ≤ b * min 1 (1/(b*(-(k:ℝ)))) := by
      apply mul_le_mul_of_nonneg_left _ hb.le
      apply min_le_min_left
      apply one_div_le_one_div_of_le (by nlinarith)
      nlinarith
    have he1 : 1 + b*(-(k:ℝ)-1+1) = 1 - b*k := by ring
    have he2 : 1 + b*(-(k:ℝ)-1) = 1 - b*((k:ℝ)+1) := by ring
    have he3 : 1 + b*(-(k:ℝ)) = 1 - b*k := by ring
    rw [he1, he2] at hs
    rw [he3] at hm
    split_ifs with h0
    · have hk1 : (k:ℝ)+1 = 0 := by linarith
      rw [hk1] at hs ⊢
      simp only [mul_zero, sub_zero, add_zero, Real.log_one] at hs ⊢
      linarith
    · linarith

theorem phi_range (b x y M : ℝ) (hb : 0 < b) (hxy : x ≤ y) (hM : y - x ≤ M) :
    Phi b y - Phi b x ≤ 2 * Real.log (1 + b*M) := by
  have hM0 : 0 ≤ M := by linarith
  have hL : 0 ≤ Real.log (1 + b*M) := Real.log_nonneg (by nlinarith)
  beta_reduce
  split_ifs with hy hx hx
  · have h1 : 0 < 1 + b*x := by nlinarith
    rw [← Real.log_div (by nlinarith) h1.ne']
    have : Real.log ((1+b*y)/(1+b*x)) ≤ Real.log (1+b*M) := by
      apply Real.log_le_log (by apply div_pos <;> nlinarith)
      rw [div_le_iff₀ h1]; nlinarith [mul_le_mul_of_nonneg_left hM hb.le, mul_nonneg (mul_nonneg hb.le hb.le) (mul_nonneg hM0 hx)]
    linarith
  · have h1 : Real.log (1+b*y) ≤ Real.log (1+b*M) := Real.log_le_log (by nlinarith) (by nlinarith)
    have h2 : Real.log (1-b*x) ≤ Real.log (1+b*M) := Real.log_le_log (by nlinarith) (by nlinarith)
    linarith
  · exact absurd (hx.trans hxy) hy
  · have h1 : 0 < 1 - b*y := by nlinarith
    have : Real.log (1 - b*x) - Real.log (1 - b*y) ≤ Real.log (1+b*M) := by
      rw [← Real.log_div (by nlinarith) h1.ne']
      apply Real.log_le_log (by apply div_pos <;> nlinarith)
      rw [div_le_iff₀ h1]; nlinarith [mul_le_mul_of_nonneg_left hM hb.le, mul_nonneg (mul_nonneg hb.le hb.le) (mul_nonneg hM0 (by linarith : 0 ≤ -y))]
    linarith

theorem kernel_block_sum (b : ℝ) (s : ℤ) (N : ℕ) (hb : 0 < b) :
    b * ∑ i ∈ Finset.range N, min 1 (1/(b*(|((s+i:ℤ):ℝ)|+1))) ≤
      4 * Real.log (1 + b*N) := by
  rw [Finset.mul_sum]
  have h : ∀ i ∈ Finset.range N, b * min 1 (1/(b*(|((s+i:ℤ):ℝ)|+1))) ≤
      2 * (Phi b ((s:ℝ)+((i+1:ℕ):ℝ)) - Phi b ((s:ℝ)+(i:ℝ))) := by
    intro i _
    have := phi_step b (s+i) hb
    push_cast at this ⊢
    rw [show (s:ℝ)+((i:ℝ)+1) = (s:ℝ)+(i:ℝ)+1 by ring]
    exact this
  apply (Finset.sum_le_sum h).trans
  rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => Phi b ((s:ℝ)+(i:ℝ)))]
  have := phi_range b ((s:ℝ)+((0:ℕ):ℝ)) ((s:ℝ)+(N:ℝ)) N hb (by push_cast; linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]) (by push_cast; linarith)
  linarith

set_option quotPrecheck false in
local notation "gb" => (fun (b x : ℝ) => (min 1 (1/(b*(|x|+1))) : ℝ))

theorem gb_nonneg (b x : ℝ) (hb : 0 < b) : 0 ≤ gb b x := by
  beta_reduce; apply le_min zero_le_one; positivity

theorem gb_le_one (b x : ℝ) : gb b x ≤ 1 := min_le_left _ _

theorem gb_le_two (b x y : ℝ) (hb : 0 < b) (h : |y|+1 ≤ 2*(|x|+1)) : gb b x ≤ 2 * gb b y := by
  beta_reduce
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  apply le_min
  · exact (min_le_left _ _).trans (by norm_num)
  · apply (min_le_right _ _).trans
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [abs_nonneg x, abs_nonneg y]

theorem wlog_facts (i : ℕ) :
    0 ≤ 1/Real.log ((i:ℝ)+2) ∧ 1/Real.log (((i+1:ℕ):ℝ)+2) ≤ 1/Real.log ((i:ℝ)+2) ∧
    1/Real.log ((i:ℝ)+2) - 1/Real.log (((i+1:ℕ):ℝ)+2) ≤ 3/((i:ℝ)+2) := by
  have hl2 := Real.log_two_gt_d9
  have hi : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have hm : (2:ℝ) ≤ (i:ℝ)+2 := by linarith
  have hlm : Real.log 2 ≤ Real.log ((i:ℝ)+2) := Real.log_le_log (by norm_num) hm
  have hcast : (((i+1:ℕ):ℝ)+2) = ((i:ℝ)+2)+1 := by push_cast; ring
  rw [hcast]
  have hlm1 : Real.log ((i:ℝ)+2) ≤ Real.log ((i:ℝ)+2+1) := Real.log_le_log (by linarith) (by linarith)
  have hp : 0 < Real.log ((i:ℝ)+2) := by linarith
  have hp1 : 0 < Real.log ((i:ℝ)+2+1) := by linarith
  refine ⟨by positivity, one_div_le_one_div_of_le hp hlm1, ?_⟩
  have hdiff : Real.log ((i:ℝ)+2+1) - Real.log ((i:ℝ)+2) ≤ 1/((i:ℝ)+2) := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < ((i:ℝ)+2+1)/((i:ℝ)+2) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at hh
    have he : ((i:ℝ)+2+1)/((i:ℝ)+2) - 1 = 1/((i:ℝ)+2) := by field_simp; ring
    linarith
  have he : 1/Real.log ((i:ℝ)+2) - 1/Real.log ((i:ℝ)+2+1) =
      (Real.log ((i:ℝ)+2+1) - Real.log ((i:ℝ)+2)) / (Real.log ((i:ℝ)+2) * Real.log ((i:ℝ)+2+1)) := by
    rw [div_sub_div _ _ hp.ne' hp1.ne']; congr 1; ring
  rw [he, div_le_iff₀ (mul_pos hp hp1)]
  have hprod : 1/3 ≤ Real.log ((i:ℝ)+2) * Real.log ((i:ℝ)+2+1) := by nlinarith
  have h3 : 3/((i:ℝ)+2) * (1/3) = 1/((i:ℝ)+2) := by ring
  have hpos : 0 ≤ 3/((i:ℝ)+2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hprod hpos]

theorem per_term (b e m v : ℝ) (hb : 0 < b) (hb' : b ≤ 1/2) (hm : 0 < m) (hv : 0 ≤ v)
    (hvm : v ≤ 3/m) :
    v * gb b (m+e) ≤ 2 * v * gb b e + 12 * gb b e * (b * gb b (m+e)) := by
  have g0 := gb_nonneg b (m+e) hb
  have g1 := gb_le_one b (m+e)
  have ge0 := gb_nonneg b e hb
  have hR : 0 ≤ 12 * gb b e * (b * gb b (m+e)) := by positivity
  by_cases h2 : b*(|e|+1) ≤ 2
  · have hge : 1/2 ≤ gb b e := by
      beta_reduce; apply le_min (by norm_num)
      rw [le_div_iff₀ (by positivity)]; linarith
    nlinarith
  · push_neg at h2
    have he1 : 1/(b*(|e|+1)) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
    have hgeq : gb b e = 1/(b*(|e|+1)) := by beta_reduce; exact min_eq_right he1
    by_cases hc : 0 ≤ e ∨ m ≤ -e/2
    · have hk : |e|+1 ≤ 2*(|m+e|+1) := by
        rcases hc with hc | hc
        · rw [abs_of_nonneg hc, abs_of_nonneg (by linarith)]; linarith
        · have he0 : e < 0 := by linarith
          rw [abs_of_neg he0]
          have := neg_abs_le (m+e)
          linarith
      have := gb_le_two b (m+e) e hb hk
      nlinarith
    · push_neg at hc
      obtain ⟨he0, hme⟩ := hc
      rw [abs_of_neg he0] at h2 hgeq
      have hbig : 3 < -e := by nlinarith
      have hv2 : v ≤ 12 * b * gb b e := by
        rw [hgeq]
        have : 3/m ≤ 6/(-e) := by rw [div_le_div_iff₀ hm (by linarith)]; linarith
        have h12 : 6/(-e) ≤ 12 * b * (1/(b*(-e+1))) := by
          rw [show 12 * b * (1/(b*(-e+1))) = 12/(-e+1) by field_simp]
          rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
        linarith
      have := mul_le_mul_of_nonneg_right hv2 g0
      nlinarith

theorem variation_bound (b : ℝ) (s : ℤ) (N : ℕ) (hb : 0 < b) (hb' : b ≤ 1/2) :
    ∑ i ∈ Finset.range N, (1/Real.log ((i:ℝ)+2) - 1/Real.log (((i+1:ℕ):ℝ)+2)) *
        min 1 (1/(b*(|((s+i:ℤ):ℝ)|+1))) ≤
      (4 + 48 * Real.log (1 + b*N)) * min 1 (1/(b*(|((s-2:ℤ):ℝ)|+1))) := by
  set e : ℝ := ((s-2:ℤ):ℝ) with he
  have hterm : ∀ i ∈ Finset.range N, (1/Real.log ((i:ℝ)+2) - 1/Real.log (((i+1:ℕ):ℝ)+2)) *
        min 1 (1/(b*(|((s+i:ℤ):ℝ)|+1))) ≤
      2 * (1/Real.log ((i:ℝ)+2) - 1/Real.log (((i+1:ℕ):ℝ)+2)) * gb b e +
        12 * gb b e * (b * min 1 (1/(b*(|((s+i:ℤ):ℝ)|+1)))) := by
    intro i _
    obtain ⟨_, h2, h3⟩ := wlog_facts i
    have hk : ((s+i:ℤ):ℝ) = ((i:ℝ)+2) + e := by rw [he]; push_cast; ring
    rw [hk]
    exact per_term b e ((i:ℝ)+2) _ hb hb' (by positivity) (by linarith) h3
  apply (Finset.sum_le_sum hterm).trans
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  have htel : ∑ i ∈ Finset.range N, (1/Real.log ((i:ℝ)+2) - 1/Real.log (((i+1:ℕ):ℝ)+2)) =
      1/Real.log (((0:ℕ):ℝ)+2) - 1/Real.log (((N:ℕ):ℝ)+2) :=
    Finset.sum_range_sub' (fun i : ℕ => 1/Real.log ((i:ℝ)+2)) N
  rw [htel]
  have hw0 : 1/Real.log (((0:ℕ):ℝ)+2) ≤ 2 := by
    have hl2 := Real.log_two_gt_d9
    rw [show ((0:ℕ):ℝ)+2 = 2 by norm_num, div_le_iff₀ (by linarith)]; linarith
  have hwN := (wlog_facts N).1
  have hK := kernel_block_sum b s N hb
  have ge0 := gb_nonneg b e hb
  change _ ≤ (4 + 48 * Real.log (1 + b*N)) * gb b e
  nlinarith [mul_le_mul_of_nonneg_left hK ge0]

set_option maxHeartbeats 1000000 in
/-- P0088 page 7, the display before 27, inner sum over m1 at the endpoint Y = X, by
partial summation. Identical statement to Task768AEdge.leaf_inner_window_edge. -/
theorem inner_window_edge_proved :
    ∀ B : ℝ, 0 < B → ∃ C X0 : ℝ, 0 < C ∧
      ∀ X : ℝ, X0 ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → ∀ n m2 : ℕ,
        m2 ∈ squareWindow X →
        |(fun (X Y b : ℝ) (n m2 : ℕ) => ∑ m1 ∈ primeWindow X Y, 1 / Real.log (m1 : ℝ) * (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))) X X ((X * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q) n m2| ≤
          C * ((1 + Real.log (Real.log X ^ B)) *
                min 1 (1 / (((X * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q) *
                  (|(n : ℝ) - (m2 : ℝ) ^ 2| + 1))) +
            (fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X X ((X * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q) n m2 / Real.log X) := by
  intro B hB
  have e1 : ∀ᶠ X : ℝ in Filter.atTop, 2 ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually_ge_atTop 2
  have e2 := (isLittleO_log_rpow_rpow_atTop (3*B)
    (by norm_num : (0:ℝ) < 7/12)).bound (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨X1, hbig⟩ := Filter.eventually_atTop.mp (e1.and e2)
  refine ⟨600, max 16 X1, by norm_num, ?_⟩
  intro X hX q hq1 hqP n m2 _hm2
  have hX16 : 16 ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  obtain ⟨hL, hsmall⟩ := hbig X ((le_max_right _ _).trans hX)
  set P : ℝ := Real.log X ^ B with hPdef
  have hL0 : 0 < Real.log X := by linarith
  have hP1 : 1 ≤ P := Real.one_le_rpow (by linarith) hB.le
  have hP0 : 0 < P := by linarith
  have hP3 : P ^ 3 = Real.log X ^ (3*B) := by
    rw [hPdef, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    congr 1
    ring
  have hX712 : X ^ (7/12:ℝ) ≤ X := by
    have h := Real.rpow_le_rpow_of_exponent_le hX1 (show (7 / 12 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at h
  have hPX : P ^ 3 ≤ X/2 := by
    rw [hP3]
    change ‖Real.log X ^ (3*B)‖ ≤ (1/2:ℝ) * ‖X ^ (7/12:ℝ)‖ at hsmall
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hL0 _), abs_of_pos (Real.rpow_pos_of_pos hX0 _)] at hsmall
    linarith
  have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1' : (1:ℝ) ≤ q := by exact_mod_cast hq1
  set b : ℝ := (X * P ^ (-2 : ℤ) / P)⁻¹ / q with hbdef
  have hbEq : b = P^3/((q:ℝ)*X) := by
    rw [hbdef, zpow_neg, zpow_ofNat]
    field_simp
  have hb : 0 < b := by rw [hbEq]; positivity
  have hb' : b ≤ 1/2 := by
    rw [hbEq]
    apply (div_le_iff₀ (by positivity : 0 < (q:ℝ)*X)).2
    nlinarith [mul_le_mul_of_nonneg_right hq1' hX0.le]
  have hbX : b * X ≤ P ^ 3 := by
    have : b * X = P^3 / q := by rw [hbEq]; field_simp
    rw [this]
    exact div_le_self (by positivity) hq1'
  -- the window as a range
  set z : ℕ := ⌈X⌉₊ with hzdef
  have hz : X ≤ (z:ℝ) := Nat.le_ceil _
  have hz' : (z:ℝ) < X+1 := Nat.ceil_lt_add_one hX0.le
  have hz3 : 3 ≤ z := by
    have : (3:ℝ) < z := by linarith
    exact_mod_cast this.le
  set N : ℕ := z - 3 with hNdef
  have hNz : z = N + 1 + 1 + 1 := by omega
  have hNr : ((N:ℝ)) + 3 = (z:ℝ) := by
    have : ((N + 3 : ℕ) : ℝ) = (z:ℝ) := by congr 1; omega
    push_cast at this; linarith
  set s : ℤ := -(n:ℤ) + ((m2^2:ℕ):ℤ) + 2 with hsdef
  let w : ℕ → ℝ := fun i => 1/Real.log ((i:ℝ)+2)
  have hsum : (∑ m1 ∈ primeWindow X X, 1 / Real.log (m1 : ℝ) * Kb b (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))) =
      ∑ i ∈ Finset.range (N+1), w i * Kb b (s+i) := by
    rw [Task556d.primeWindow_eq_Ico, sub_self, Nat.ceil_zero, ← Finset.range_eq_Ico, ← hzdef,
      hNz, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.cast_zero, Real.log_zero, div_zero, zero_mul, add_zero, zero_add,
      Nat.cast_one, Real.log_one]
    apply Finset.sum_congr rfl
    intro i _
    have h1 : ((i+1+1:ℕ):ℝ) = (i:ℝ)+2 := by push_cast; ring
    have h2 : -(n:ℤ) + ((i+1+1:ℕ):ℤ) + ((m2^2:ℕ):ℤ) = s + i := by rw [hsdef]; push_cast; ring
    rw [h1, h2]
  change |∑ m1 ∈ primeWindow X X, 1 / Real.log (m1 : ℝ) * Kb b (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))| ≤ _
  rw [hsum]
  have hw : ∀ i, 0 ≤ w i := fun i => (wlog_facts i).1
  have hm : ∀ i, w (i+1) ≤ w i := fun i => (wlog_facts i).2.1
  have hA := abel_bound b s w N hw hm
  set d : ℝ := (n:ℝ) - (m2:ℝ)^2 with hddef
  set D : ℝ := min 1 (1 / (b * (|d| + 1))) with hDdef
  set E : ℝ := min 1 (1 / (b * (min |d - (X - X)| |d - X| + 1))) with hEdef
  have hD0 : 0 ≤ D := by rw [hDdef]; apply le_min zero_le_one; positivity
  have hE0 : 0 ≤ E := by rw [hEdef]; apply le_min zero_le_one; positivity
  -- top edge
  have hT1F : |Fb b (s+N)| ≤ 4 * E := by
    have hr : |(-(n:ℝ) + (m2:ℝ)^2 + X) - ((s+N:ℤ):ℝ)| ≤ 1 := by
      have : (-(n:ℝ) + (m2:ℝ)^2 + X) - ((s+N:ℤ):ℝ) = X - ((N:ℝ)+2) := by
        rw [hsdef]; push_cast; ring
      rw [this, abs_le]; constructor <;> linarith
    have h := Task768a.kernelPrimitive_near_bound b _ (s+N) hb hb' hr
    change |Fb b (s+N)| ≤ _ at h
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [hEdef]
    apply min_le_min_left
    apply one_div_le_one_div_of_le (by positivity)
    apply mul_le_mul_of_nonneg_left _ hb.le
    have : |d - X| = |-(n:ℝ) + (m2:ℝ)^2 + X| := by
      rw [← abs_neg]; congr 1; rw [hddef]; ring
    have := min_le_right |d - (X - X)| |d - X|
    linarith
  have hwN : w N ≤ 2 / Real.log X := by
    have hl2 := Real.log_two_gt_d9
    have hNX : X/2 ≤ (N:ℝ)+2 := by linarith
    have hlog := Real.log_le_log (by positivity) hNX
    rw [Real.log_div hX0.ne' (by norm_num)] at hlog
    have hl2' : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    change 1/Real.log ((N:ℝ)+2) ≤ _
    rw [div_le_div_iff₀ (by linarith) hL0]
    linarith
  have hT1 : w N * |Fb b (s+N)| ≤ 8 * (E / Real.log X) := by
    have := mul_le_mul hwN hT1F (abs_nonneg _) (by positivity)
    rw [show 2 / Real.log X * (4 * E) = 8 * (E / Real.log X) by ring] at this
    exact this
  -- bottom edge
  have hT2F : |Fb b (s-1)| ≤ 4 * D := by
    have hr : |(-(n:ℝ) + (m2:ℝ)^2) - ((s-1:ℤ):ℝ)| ≤ 1 := by
      have : (-(n:ℝ) + (m2:ℝ)^2) - ((s-1:ℤ):ℝ) = -1 := by
        rw [hsdef]; push_cast; ring
      rw [this]; norm_num
    have h := Task768a.kernelPrimitive_near_bound b _ (s-1) hb hb' hr
    change |Fb b (s-1)| ≤ _ at h
    have he : |-(n:ℝ) + (m2:ℝ)^2| = |d| := by
      rw [← abs_neg]; congr 1; rw [hddef]; ring
    rw [he] at h
    exact h
  have hw0 : w 0 ≤ 2 := by
    have hl2 := Real.log_two_gt_d9
    change 1/Real.log (((0:ℕ):ℝ)+2) ≤ 2
    rw [show ((0:ℕ):ℝ)+2 = 2 by norm_num, div_le_iff₀ (by linarith)]; linarith
  have hT2 : w 0 * |Fb b (s-1)| ≤ 8 * D :=
    (mul_le_mul hw0 hT2F (abs_nonneg _) (by norm_num)).trans (by linarith)
  -- variation
  have hT3a : ∑ i ∈ Finset.range N, (w i - w (i+1)) * |Fb b (s+i)| ≤
      4 * ∑ i ∈ Finset.range N, (1/Real.log ((i:ℝ)+2) - 1/Real.log (((i+1:ℕ):ℝ)+2)) *
        min 1 (1/(b*(|((s+i:ℤ):ℝ)|+1))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h := Task768a.kernelPrimitive_min_bound b (s+i) hb hb'
    change |Fb b (s+i)| ≤ _ at h
    have hv : 0 ≤ w i - w (i+1) := by linarith [hm i]
    have := mul_le_mul_of_nonneg_left h hv
    change (w i - w (i+1)) * |Fb b (s+i)| ≤ 4 * ((w i - w (i+1)) * min 1 (1/(b*(|((s+i:ℤ):ℝ)|+1))))
    linarith
  have hV := variation_bound b s N hb hb'
  have hs2 : |((s-2:ℤ):ℝ)| = |d| := by
    rw [← abs_neg]; congr 1; rw [hddef, hsdef]; push_cast; ring
  rw [hs2] at hV
  change _ ≤ _ * D at hV
  have hlogN : Real.log (1 + b*N) ≤ 1 + 3 * Real.log P := by
    have hNX : (N:ℝ) ≤ X := by linarith
    have h1 : 1 + b*N ≤ 2 * P^3 := by
      have := mul_le_mul_of_nonneg_left hNX hb.le
      nlinarith [one_le_pow₀ (n := 3) hP1]
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
    have := Real.log_two_lt_d9
    push_cast at h2
    linarith
  have hlP : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hEL : 0 ≤ E / Real.log X := by positivity
  have hfin : |∑ i ∈ Finset.range (N+1), w i * Kb b (s+i)| ≤
      8 * (E / Real.log X) + 8 * D + 4 * ((4 + 48 * Real.log (1 + b*N)) * D) := by
    linarith
  change _ ≤ 600 * ((1 + Real.log P) * D + E / Real.log X)
  nlinarith [mul_le_mul_of_nonneg_right hlogN hD0, mul_nonneg hlP hD0]


attribute [local instance] Classical.propDecidable

/-- PROVED. Dyadic majorant for one decay weight with tail (1/2)^J. -/
theorem edge_majorant_pow (b d : ℝ) (J : ℕ) (hb : 0 < b) (_hd : 0 ≤ d) :
    min 1 (1 / (b * (d + 1))) ≤
      (if d < b⁻¹ then 1 else 0) +
      (∑ j ∈ Finset.range J, if d < (2 : ℝ) ^ (j + 1) / b then (1 / 2 : ℝ) ^ j else 0) +
      (1 / 2 : ℝ) ^ J := by
  classical
  have hsum : 0 ≤ ∑ j ∈ Finset.range J,
      if d < (2 : ℝ) ^ (j + 1) / b then (1 / 2 : ℝ) ^ j else 0 := by
    apply Finset.sum_nonneg
    intro j hj
    split_ifs <;> positivity
  have hinit : 0 ≤ (if d < b⁻¹ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have htail : 0 ≤ (1 / 2 : ℝ) ^ J := by positivity
  by_cases hsmall : d < b⁻¹
  · rw [if_pos hsmall]
    exact (min_le_left _ _).trans (by linarith)
  by_cases hfar : (2 : ℝ) ^ J / b ≤ d
  · have hbd : (2 : ℝ) ^ J ≤ b * (d + 1) := by
      have := (div_le_iff₀ hb).mp hfar
      nlinarith
    have hrec : 1 / (b * (d + 1)) ≤ (1 / 2 : ℝ) ^ J := by
      rw [one_div_pow]
      exact one_div_le_one_div_of_le (by positivity) hbd
    exact (min_le_right _ _).trans (hrec.trans (by linarith))
  have hbd : 1 ≤ b * d := by
    have := (le_of_not_gt hsmall)
    have : 1 / b ≤ d := by simpa only [one_div] using this
    exact (div_le_iff₀ hb).mp this |>.trans_eq (by ring)
  have hbdJ : b * d < (2 : ℝ) ^ J := by
    have := (not_le.mp hfar)
    have := (lt_div_iff₀ hb).mp this
    nlinarith
  obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near hbd (by norm_num : (1 : ℝ) < 2)
  have hjJ : j < J := by
    by_contra h
    have hh : (2 : ℝ) ^ J ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hcond : d < (2 : ℝ) ^ (j + 1) / b := by
    rw [lt_div_iff₀ hb]
    nlinarith
  have hw : min 1 (1 / (b * (d + 1))) ≤ (1 / 2 : ℝ) ^ j := by
    refine (min_le_right _ _).trans ?_
    have hden : (2 : ℝ) ^ j ≤ b * (d + 1) := by linarith
    have hh := one_div_le_one_div_of_le (pow_pos (by norm_num : (0 : ℝ) < 2) j) hden
    simpa only [one_div_pow, one_pow] using hh
  have hterm : (1 / 2 : ℝ) ^ j ≤
      ∑ i ∈ Finset.range J, if d < (2 : ℝ) ^ (i + 1) / b then (1 / 2 : ℝ) ^ i else 0 := by
    have hh := Finset.single_le_sum
      (f := fun i : ℕ => if d < (2 : ℝ) ^ (i + 1) / b then (1 / 2 : ℝ) ^ i else 0)
      (fun i hi => by split_ifs <;> positivity) (Finset.mem_range.mpr hjJ)
    simpa only [if_pos hcond] using hh
  linarith

/-- PROVED. The central decay weight summed over the square window, with the dyadic
range cut at b Y below 2^J, so that J is O(log(b Y)). -/
theorem square_center_sum_le (Y b r : ℝ) (J : ℕ) (hY : 1 ≤ Y)
    (hb : 0 < b) (hJ : b * Y < (2 : ℝ) ^ J) :
    (∑ m ∈ squareWindow Y,
      min 1 (1 / (b * (|r - (m : ℝ) ^ 2| + 1)))) ≤
      (4 * (J : ℝ) + 4) / (b * Real.sqrt Y) + 3 := by
  classical
  set R := Real.sqrt Y with hR
  set S := squareWindow Y with hSdef
  let d : ℕ → ℝ := fun m => |r - (m : ℝ) ^ 2|
  have hY0 : 0 < Y := by linarith
  have hR0 : 0 < R := Real.sqrt_pos.mpr hY0
  have hR1 : 1 ≤ R := by
    have hh := Real.sqrt_le_sqrt hY
    simpa only [Real.sqrt_one] using hh
  have hR2 : R * R = Y := Real.mul_self_sqrt hY0.le
  have hcard : ∀ T : ℝ, 0 ≤ T →
      ((S.filter (fun m => d m < T)).card : ℝ) ≤ 2 * T / R + 1 := by
    intro T hT
    have hh := Task768a.card_squares_window (R / 2) (r - T) (2 * T)
      (by linarith) (by linarith) (S.filter (fun m => d m < T)) (fun m hm => ?_)
    · have he : 2 * (R / 2) = R := by ring
      rwa [he] at hh
    · obtain ⟨hmS, hmT⟩ := Finset.mem_filter.mp hm
      have hmwin := (Finset.mem_filter.mp hmS).2
      have hd := abs_lt.mp hmT
      exact ⟨hmwin.1, by linarith [hd.2], by linarith [hd.1]⟩
  have hScard : (S.card : ℝ) ≤ 2 * R := by
    have hsub : S ⊆ Finset.range (⌊R⌋₊ + 1) := fun m hm => (Finset.mem_filter.mp hm).1
    have hh := Finset.card_le_card hsub
    rw [Finset.card_range] at hh
    have hh' : (S.card : ℝ) ≤ (⌊R⌋₊ : ℝ) + 1 := by exact_mod_cast hh
    have hf := Nat.floor_le hR0.le
    linarith
  have sum_ind (T v : ℝ) :
      (∑ m ∈ S, if d m < T then v else 0) = ((S.filter (fun m => d m < T)).card : ℝ) * v := by
    rw [← Finset.sum_filter]
    simp [nsmul_eq_mul]
  have hinner : ((S.filter (fun m => d m < b⁻¹)).card : ℝ) ≤ 2 / (b * R) + 1 := by
    have hh := hcard b⁻¹ (by positivity)
    convert hh using 1
    field_simp
  have hdyadic : ∀ j : ℕ,
      ((S.filter (fun m => d m < (2 : ℝ) ^ (j + 1) / b)).card : ℝ) * (1 / 2 : ℝ) ^ j ≤
        4 / (b * R) + (1 / 2 : ℝ) ^ j := by
    intro j
    have hh := mul_le_mul_of_nonneg_right
      (hcard ((2 : ℝ) ^ (j + 1) / b) (by positivity)) (by positivity : 0 ≤ (1 / 2 : ℝ) ^ j)
    refine hh.trans (le_of_eq ?_)
    rw [pow_succ, one_div_pow]
    field_simp
    ring
  have hdyadicSum :
      (∑ j ∈ Finset.range J,
        ((S.filter (fun m => d m < (2 : ℝ) ^ (j + 1) / b)).card : ℝ) * (1 / 2 : ℝ) ^ j) ≤
        4 * (J : ℝ) / (b * R) + 2 := by
    calc
      _ ≤ ∑ j ∈ Finset.range J, (4 / (b * R) + (1 / 2 : ℝ) ^ j) :=
        Finset.sum_le_sum (fun j _ => hdyadic j)
      _ = (J : ℝ) * (4 / (b * R)) + ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = 4 * (J : ℝ) / (b * R) + ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j := by ring
      _ ≤ 4 * (J : ℝ) / (b * R) + 2 := add_le_add le_rfl (sum_geometric_two_le J)
  have htail : (S.card : ℝ) * (1 / 2 : ℝ) ^ J ≤ 2 / (b * R) := by
    have h2 : (1 / 2 : ℝ) ^ J ≤ 1 / (b * Y) := by
      rw [one_div_pow]
      exact one_div_le_one_div_of_le (by positivity) hJ.le
    calc (S.card : ℝ) * (1 / 2 : ℝ) ^ J ≤ (2 * R) * (1 / (b * Y)) :=
          mul_le_mul hScard h2 (by positivity) (by positivity)
      _ = 2 / (b * R) := by
          rw [← hR2]; field_simp
  calc
    _ ≤ ∑ m ∈ S, ((if d m < b⁻¹ then 1 else 0) +
        (∑ j ∈ Finset.range J, if d m < (2 : ℝ) ^ (j + 1) / b then (1 / 2 : ℝ) ^ j else 0) +
        (1 / 2 : ℝ) ^ J) := by
      apply Finset.sum_le_sum
      intro m hm
      exact edge_majorant_pow b (d m) J hb (abs_nonneg _)
    _ = ((S.filter (fun m => d m < b⁻¹)).card : ℝ) +
        (∑ j ∈ Finset.range J,
          ((S.filter (fun m => d m < (2 : ℝ) ^ (j + 1) / b)).card : ℝ) * (1 / 2 : ℝ) ^ j) +
        (S.card : ℝ) * (1 / 2 : ℝ) ^ J := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      simp_rw [sum_ind]
      simp [nsmul_eq_mul]
    _ ≤ (2 / (b * R) + 1) + (4 * (J : ℝ) / (b * R) + 2) + 2 / (b * R) :=
      add_le_add (add_le_add hinner hdyadicSum) htail
    _ = (4 * (J : ℝ) + 4) / (b * R) + 3 := by ring


set_option maxHeartbeats 1000000 in
/-- Restatement of Task768AEdge.leaf_outer_square_edge, statement copied verbatim. -/
theorem outer_square_edge_proved :
    ∀ B : ℝ, 0 < B → ∀ C : ℝ, 0 < C → ∃ C' X0 : ℝ, 0 < C' ∧
      ∀ X : ℝ, X0 ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → ∀ n : ℕ,
        ∑ m2 ∈ squareWindow X,
            |f2Weight (X ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) (m2 : ℝ)| *
              (C * ((1 + Real.log (Real.log X ^ B)) *
                min 1 (1 / (((X * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q) *
                  (|(n : ℝ) - (m2 : ℝ) ^ 2| + 1))) +
            (fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X X ((X * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q) n m2 / Real.log X)) ≤
          C' * Real.sqrt X * (Real.log X ^ B) ^ (-(5 / 4 : ℝ)) := by
  intro B hB C hC
  have e1 : ∀ᶠ X : ℝ in Filter.atTop, 1 ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually_ge_atTop 1
  have e2 : ∀ᶠ X : ℝ in Filter.atTop, 2 ≤ Real.log X ^ B :=
    ((tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop).eventually_ge_atTop 2
  have e3 := (isLittleO_log_rpow_rpow_atTop (8 * B)
    (by norm_num : (0 : ℝ) < 1 / 4)).bound (by norm_num : (0 : ℝ) < 1)
  obtain ⟨X1, hbig⟩ := Filter.eventually_atTop.mp (e1.and (e2.and e3))
  refine ⟨6000 * C, max 9 X1, by positivity, ?_⟩
  intro X hX q hq1 hqP n
  have hX9 : 9 ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  obtain ⟨hL1, hP2, habs⟩ := hbig X ((le_max_right _ _).trans hX)
  set L := Real.log X with hLdef
  set P := L ^ B with hPdef
  set b := (X * P ^ (-2 : ℤ) / P)⁻¹ / q with hbdef
  set R := Real.sqrt X with hRdef
  have hL0 : 0 < L := by linarith
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hR0 : 0 < R := Real.sqrt_pos.mpr hX0
  have hR2 : R * R = X := Real.mul_self_sqrt hX0.le
  have hR1 : 1 ≤ R := by
    have hh := Real.sqrt_le_sqrt hX1
    simpa only [Real.sqrt_one] using hh
  have hRX : R ≤ X := by nlinarith
  -- size of P against X
  have hP8 : P ^ 8 ≤ X ^ (1 / 4 : ℝ) := by
    have he : P ^ 8 = L ^ (8 * B) := by
      rw [hPdef, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      congr 1
      push_cast
      ring
    rw [he]
    change ‖L ^ (8 * B)‖ ≤ 1 * ‖X ^ (1 / 4 : ℝ)‖ at habs
    simpa only [Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hL0 (8 * B)),
      abs_of_pos (Real.rpow_pos_of_pos hX0 (1 / 4 : ℝ)), one_mul] using habs
  have hQ0 : 0 < X ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hX0 _
  have hQ1 : 1 ≤ X ^ (1 / 4 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
  have hQ2 : (X ^ (1 / 4 : ℝ)) ^ 2 = R := by
    rw [hRdef, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
    norm_num
  have hQR : X ^ (1 / 4 : ℝ) ≤ R := by rw [← hQ2]; nlinarith
  have hP28 : P ^ 2 ≤ P ^ 8 := pow_le_pow_right₀ hP1 (by norm_num)
  have hP38 : P ^ 3 ≤ P ^ 8 := pow_le_pow_right₀ hP1 (by norm_num)
  have hPR : P ^ 2 ≤ R := by linarith
  have hP3X : P ^ 3 ≤ X := by linarith
  -- the f2 weight
  set z := X ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) with hzdef
  have hzEq : z = X ^ (1 / 4 : ℝ) / P ^ 2 := by
    rw [hzdef, zpow_neg, zpow_ofNat, ← div_eq_mul_inv]
  have hP4 : 4 ≤ P ^ 2 := by nlinarith
  have hP6 : 64 ≤ P ^ 6 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hP2 6
    norm_num at hh
    linarith
  have hze : Real.exp 1 ≤ z := by
    rw [hzEq, le_div_iff₀ (by positivity)]
    have he3 := Real.exp_one_lt_d9
    have : Real.exp 1 * P ^ 2 ≤ P ^ 6 * P ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith
  have hf2 : ∀ m ∈ squareWindow X, |f2Weight z (m : ℝ)| ≤ 2 := by
    intro m hm
    have hmwin := (Finset.mem_filter.mp hm).2
    have hzm : z ≤ Real.sqrt (m : ℝ) := by
      apply Real.le_sqrt_of_sq_le
      have hz2 : z ^ 2 = R / (P ^ 2) ^ 2 := by rw [hzEq, div_pow, hQ2]
      rw [hz2]
      have hP16 : 2 ≤ (P ^ 2) ^ 2 := by nlinarith
      refine le_trans ?_ hmwin.1
      exact div_le_div_of_nonneg_left hR0.le (by norm_num) hP16
    exact Task768a.abs_f2Weight_le_two z (m : ℝ) hze hzm
  -- the parameter b
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hbEq : b = P ^ 3 / ((q : ℝ) * X) := by
    rw [hbdef, zpow_neg, zpow_ofNat]
    field_simp
  have hb0 : 0 < b := by rw [hbEq]; positivity
  have hb1 : b ≤ 1 := by
    rw [hbEq, div_le_one (by positivity)]
    exact hP3X.trans (le_mul_of_one_le_left hX0.le hq1')
  have hbX : b * X = P ^ 3 / (q : ℝ) := by rw [hbEq]; field_simp
  have hbXlo : P ^ 2 ≤ b * X := by
    rw [hbX, le_div_iff₀ hq0]
    have hmul := mul_le_mul_of_nonneg_left hqP (sq_nonneg P)
    nlinarith
  have hbXhi : b * X ≤ P ^ 3 := by
    rw [hbX, div_le_iff₀ hq0]
    exact le_mul_of_one_le_right (by positivity) hq1'
  have hbX3 : 3 ≤ b * X := by linarith
  obtain ⟨J, hJ, hJL⟩ := Task768a.dyadic_count hbX3
  have hlogP0 : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hJP : (J : ℝ) ≤ 9 * Real.log P := by
    have h1 : Real.log (b * X) ≤ Real.log (P ^ 3) := Real.log_le_log (by linarith) hbXhi
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  obtain ⟨J', hJ', hJ'L⟩ := Task768a.dyadic_count (show (3 : ℝ) ≤ X by linarith)
  -- the scale s = P^(1/8)
  set s := P ^ (1 / 8 : ℝ) with hsdef
  have hs0 : 0 < s := Real.rpow_pos_of_pos hP0 _
  have hs1 : 1 ≤ s := Real.one_le_rpow hP1 (by norm_num)
  have hs8 : s ^ 8 = P := by
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul hP0.le]
    norm_num
  have hPneg : P ^ (-(5 / 4 : ℝ)) = 1 / s ^ 10 := by
    rw [← hs8, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le,
      show ((8 : ℕ) : ℝ) * (-(5 / 4 : ℝ)) = -((10 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hs0.le, Real.rpow_natCast, one_div]
  have hlogs : Real.log P ≤ 8 * s := by
    rw [← hs8, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hs0
    push_cast
    linarith
  -- the weight w = 1/(b R)
  set w := 1 / (b * R) with hwdef
  have hw0 : 0 ≤ w := by positivity
  have hwR : w ≤ R / P ^ 2 := by
    rw [hwdef, div_le_div_iff₀ (by positivity) (by positivity)]
    calc 1 * P ^ 2 ≤ b * X := by linarith
      _ = R * (b * R) := by rw [← hR2]; ring
  set t := R / s ^ 10 with htdef
  have hP2s : P ^ 2 = s ^ 16 := by rw [← hs8]; ring
  have hRs : s ^ 16 ≤ R := by rw [← hP2s]; exact hPR
  have hs10 : s ^ 10 ≤ s ^ 16 := pow_le_pow_right₀ hs1 (by norm_num)
  have hs11 : s ^ 11 ≤ s ^ 16 := pow_le_pow_right₀ hs1 (by norm_num)
  have hs12 : s ^ 12 ≤ s ^ 16 := pow_le_pow_right₀ hs1 (by norm_num)
  have hwt : w ≤ t := by
    refine hwR.trans ?_
    rw [hP2s, htdef]
    exact div_le_div_of_nonneg_left hR0.le (by positivity) hs10
  have hs2wt : s ^ 2 * w ≤ t := by
    have h1 : s ^ 2 * w ≤ s ^ 2 * (R / s ^ 16) := by
      rw [← hP2s]; exact mul_le_mul_of_nonneg_left hwR (by positivity)
    refine h1.trans ?_
    rw [htdef, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have : s ^ 2 * R * s ^ 10 = R * s ^ 12 := by ring
    rw [this]
    have : R * s ^ 16 = R * s ^ 16 := rfl
    exact mul_le_mul_of_nonneg_left hs12 hR0.le
  have hst : s ≤ t := by
    rw [htdef, le_div_iff₀ (by positivity)]
    have : s * s ^ 10 = s ^ 11 := by ring
    linarith
  have h1t : 1 ≤ t := by
    rw [htdef, le_div_iff₀ (by positivity)]
    linarith
  -- the two sums
  have hM := square_center_sum_le X b (n : ℝ) J hX1 hb0 hJ
  have hE := Task768a.edgeDecay_sum_le X X b n J' hX1 hb0 hb1 hJ'
  rw [← hRdef] at hM hE
  have hM' : (∑ m ∈ squareWindow X, min 1 (1 / (b * (|(n : ℝ) - (m : ℝ) ^ 2| + 1)))) ≤
      (4 * (J : ℝ) + 4) * w + 3 := by
    rw [hwdef, mul_one_div]; exact hM
  have hE' : (∑ m ∈ squareWindow X, (fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X X b n m) / L ≤
      32 * w + 6 := by
    rw [div_le_iff₀ hL0]
    have h8 : 8 * (J' : ℝ) + 8 ≤ 32 * L := by linarith
    have hE2 : (8 * (J' : ℝ) + 8) / (b * R) = (8 * (J' : ℝ) + 8) * w := by
      rw [hwdef, mul_one_div]
    rw [hE2] at hE
    have h9 := mul_le_mul_of_nonneg_right h8 hw0
    linarith
  have hMnn : ∀ m : ℕ, 0 ≤ min 1 (1 / (b * (|(n : ℝ) - (m : ℝ) ^ 2| + 1))) := fun m =>
    le_min zero_le_one (by positivity)
  have hfac : (1 + Real.log P) * ((4 * (J : ℝ) + 4) * w + 3) ≤ (9 * s) * (292 * s * w + 3) := by
    apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
    have : 4 * (J : ℝ) + 4 ≤ 292 * s := by linarith
    have h9 := mul_le_mul_of_nonneg_right this hw0
    linarith
  calc
    _ ≤ ∑ m ∈ squareWindow X, 2 * (C * ((1 + Real.log P) *
          min 1 (1 / (b * (|(n : ℝ) - (m : ℝ) ^ 2| + 1))) +
          (fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X X b n m / L)) := by
      apply Finset.sum_le_sum
      intro m hm
      have hp : 0 ≤ C * ((1 + Real.log P) *
          min 1 (1 / (b * (|(n : ℝ) - (m : ℝ) ^ 2| + 1))) +
          (fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X X b n m / L) := by
        have hd := Task768a.edgeDecay_nonneg X X b n m hb0.le
        have := hMnn m
        positivity
      exact mul_le_mul_of_nonneg_right (hf2 m hm) hp
    _ = 2 * C * ((1 + Real.log P) * (∑ m ∈ squareWindow X,
          min 1 (1 / (b * (|(n : ℝ) - (m : ℝ) ^ 2| + 1)))) +
        (∑ m ∈ squareWindow X, (fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X X b n m) / L) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
      ring
    _ ≤ 2 * C * ((9 * s) * (292 * s * w + 3) + (32 * w + 6)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add _ hE'
      exact (mul_le_mul_of_nonneg_left hM' (by linarith)).trans hfac
    _ ≤ 2 * C * (2693 * t) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    _ ≤ 6000 * C * R * P ^ (-(5 / 4 : ℝ)) := by
      rw [hPneg, htdef]
      have : 0 ≤ R / s ^ 10 := by positivity
      rw [show 6000 * C * R * (1 / s ^ 10) = 6000 * C * (R / s ^ 10) by ring]
      have := mul_nonneg hC.le this
      linarith

end LeanLab.KumchevLiu2007.Task768AEdgeW

#print axioms LeanLab.KumchevLiu2007.Task768AEdgeW.inner_window_edge_proved
#print axioms LeanLab.KumchevLiu2007.Task768AEdgeW.outer_square_edge_proved

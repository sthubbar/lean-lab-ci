/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.PrimeCofactorDyadic628
import LeanLab.KumchevLiu2007.SPLIT_cofactor_rank_separator628

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory Task556a Eq33RouteD
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 12 Case 3. The squared mass of the separating scalar weights
bounds the mean square of the weighted sum of the separated pieces. -/
theorem cofactorEnergy_combination {ι : Type*} (s : Finset ι) (w : ι → ℝ) (F : ι → ℕ → ℂ)
    (Y H α a b E : ℝ) (hab : a ≤ b)
    (hE : ∀ i ∈ s, cofactorEnergy Y H α a b (F i) ≤ E) :
    cofactorEnergy Y H α a b (fun n => ∑ i ∈ s, (w i : ℂ) * F i n) ≤
      (∑ i ∈ s, |w i|) ^ 2 * E := by
  let phase (n : ℕ) := fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let I (t : ℝ) := (squareWindow Y).filter
    (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H)
  let f (i : ι) (t : ℝ) : ℂ := ∑ n ∈ I t, F i n * phase n
  let U : ℝ := ∑ i ∈ s, |w i|
  have hU : 0 ≤ U := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hlinear (t : ℝ) :
      (∑ n ∈ I t, (∑ i ∈ s, (w i : ℂ) * F i n) * phase n) =
        ∑ i ∈ s, (w i : ℂ) * f i t := by
    simp only [Finset.sum_mul, mul_assoc, f, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hpt (t : ℝ) :
      ‖∑ i ∈ s, (w i : ℂ) * f i t‖ ^ 2 ≤ U * ∑ i ∈ s, |w i| * ‖f i t‖ ^ 2 := by
    have hnorm := norm_sum_le s (fun i => (w i : ℂ) * f i t)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hnorm
    refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (fun i _ => abs_nonneg (w i)) (fun i _ => by positivity)
    intro i _
    exact le_of_eq (by ring)
  have hf : ∀ i, IntervalIntegrable (fun t => ‖f i t‖ ^ 2) volume a b :=
    fun i => short_sum_sq_intervalIntegrable _ _ _ _ _
  have hi : IntervalIntegrable (fun t => ‖∑ i ∈ s, (w i : ℂ) * f i t‖ ^ 2) volume a b := by
    simp_rw [← hlinear]
    exact short_sum_sq_intervalIntegrable _ _ _ _ _
  have hw : ∀ i, IntervalIntegrable (fun t => |w i| * ‖f i t‖ ^ 2) volume a b :=
    fun i => (hf i).const_mul _
  have hh : IntervalIntegrable (fun t => U * ∑ i ∈ s, |w i| * ‖f i t‖ ^ 2) volume a b := by
    apply IntervalIntegrable.const_mul
    have hsum := IntervalIntegrable.sum s (fun i _ => hw i)
    convert hsum using 1
    ext t
    rw [Finset.sum_apply]
  unfold cofactorEnergy quadraticEnergy
  change (∫ t in a..b, ‖∑ n ∈ I t, (∑ i ∈ s, (w i : ℂ) * F i n) * phase n‖ ^ 2) ≤ U ^ 2 * E
  simp_rw [hlinear]
  refine (intervalIntegral.integral_mono_on hab hi hh (fun t _ => hpt t)).trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun i _ => hw i)]
  simp_rw [intervalIntegral.integral_const_mul]
  calc
    _ ≤ U * ∑ i ∈ s, |w i| * E :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (hE i hi) (abs_nonneg _)) hU
    _ = U ^ 2 * E := by rw [← Finset.sum_mul]; ring

/-- P0088 page 12 Case 3. Sum over the prefix and the divisor of its
cofactor. The coefficient can keep any remaining comparison restrictions. -/
noncomputable def cofactorPairWeight (R : ℝ) (F : ℕ → ℕ → ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ e ∈ n.divisors.filter (fun e : ℕ => R ≤ (e : ℝ) ∧ (e : ℝ) < 2 * R),
    ∑ f ∈ (n / e).divisors, F e (n / e) f

/-- P0088 page 10 Lemma 3.3 and page 12 Case 3. Removing one rank comparison
costs the square of the rank separation budget in the mean square.
The coefficient functions are fixed before integration. -/
theorem cofactorEnergy_rank_cut
    (Y H α R E : ℝ) (J : ℕ) (F : ℕ → ℕ → ℕ → ℂ) (l r : ℕ → ℕ)
    (hab : Y / 4 ≤ Y - H) (hE : 0 ≤ E) (hJ : Real.sqrt Y < (2 : ℝ) ^ J)
    (hl : ∀ n : ℕ, n < 2 ^ J → l n < 2 ^ J)
    (hr : ∀ n : ℕ, n < 2 ^ J → r n < 2 ^ J)
    (hu : ∀ a b : ℕ → ℂ, (∀ n, ‖a n‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
      cofactorEnergy Y H α (Y / 4) (Y - H)
        (cofactorPairWeight R (fun e k f => F e k f * (a e * b f))) ≤ E)
    (a b : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) :
    cofactorEnergy Y H α (Y / 4) (Y - H)
      (cofactorPairWeight R (fun e k f =>
        (if l e < r f then F e k f else 0) * (a e * b f))) ≤ (J : ℝ) ^ 2 * E := by
  obtain ⟨cs, hmass, hcs, hrepro⟩ := cofactor_rank_separator628 J
  let w (i : Fin cs.length) : ℝ := (cs.get i).1
  let F' (i : Fin cs.length) : ℕ → ℂ :=
    cofactorPairWeight R (fun e k f =>
      F e k f * (((cs.get i).2.1 (l e) : ℂ) * a e * (((cs.get i).2.2 (r f) : ℂ) * b f)))
  have hsum (g : (ℝ × (ℕ → ℝ) × (ℕ → ℝ)) → ℝ) :
      (∑ i : Fin cs.length, g (cs.get i)) = (cs.map g).sum := by
    rw [← List.sum_ofFn]
    change (List.ofFn (g ∘ cs.get)).sum = (cs.map g).sum
    rw [← List.map_ofFn, List.ofFn_get]
  have hRepr (e f : ℕ) (he : e < 2 ^ J) (hf : f < 2 ^ J) :
      (if l e < r f then 1 else 0 : ℂ) =
        ∑ i : Fin cs.length, (w i : ℂ) *
          ((cs.get i).2.1 (l e) : ℂ) * ((cs.get i).2.2 (r f) : ℂ) := by
    have h := hrepro (l e) (r f) (hl e he) (hr f hf)
    rw [← hsum] at h
    have hc := congrArg (fun x : ℝ => (x : ℂ)) h
    push_cast at hc
    simpa only [w, mul_assoc, apply_ite, Complex.ofReal_one, Complex.ofReal_zero] using hc
  have hbound (i : Fin cs.length) :
      cofactorEnergy Y H α (Y / 4) (Y - H) (F' i) ≤ E := by
    refine hu (fun e => ((cs.get i).2.1 (l e) : ℂ) * a e)
      (fun f => ((cs.get i).2.2 (r f) : ℂ) * b f) ?_ ?_
    · intro e
      have hm := (hcs (cs.get i) (List.get_mem cs i) (l e)).1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans (by simpa using ha e)
    · intro f
      have hm := (hcs (cs.get i) (List.get_mem cs i) (r f)).2
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans (by simpa using hb f)
  have hw (n : ℕ) (hn : n ∈ squareWindow Y) :
      cofactorPairWeight R (fun e k f => (if l e < r f then F e k f else 0) * (a e * b f)) n =
        ∑ i : Fin cs.length, (w i : ℂ) * F' i n := by
    have hn' : (n : ℝ) < (2 : ℝ) ^ J := ((Finset.mem_filter.mp hn).2.2).trans hJ
    have hnJ : n < 2 ^ J := by exact_mod_cast hn'
    simp only [F', cofactorPairWeight, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f hf => ?_
    have heN := Nat.mem_divisors.mp (Finset.mem_filter.mp he).1
    have heJ := lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero heN.2) heN.1) hnJ
    have hfN := Nat.mem_divisors.mp hf
    have hfJ := lt_of_le_of_lt
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero hfN.2) hfN.1).trans (Nat.div_le_self _ _)) hnJ
    rw [show (if l e < r f then F e (n / e) f else 0) =
        (if l e < r f then 1 else 0 : ℂ) * F e (n / e) f by split_ifs <;> simp,
      hRepr e f heJ hfJ, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine Eq.trans_le ?_ ((cofactorEnergy_combination Finset.univ w F' Y H α
    (Y / 4) (Y - H) E hab (fun i _ => hbound i)).trans ?_)
  · unfold cofactorEnergy quadraticEnergy
    apply intervalIntegral.integral_congr
    intro t _
    apply congrArg (fun w : ℂ => ‖w‖ ^ (2 : ℕ))
    exact Finset.sum_congr rfl (fun n hn => congrArg (fun c => c *
      fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) (hw n (Finset.mem_filter.mp hn).1))
  · have hnonneg : (0 : ℝ) ≤ ∑ i : Fin cs.length, |w i| :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    apply mul_le_mul_of_nonneg_right _ hE
    apply pow_le_pow_left₀ hnonneg _ 2
    change (∑ i : Fin cs.length, (fun c => |c.1|) (cs.get i)) ≤ (J : ℝ)
    rw [hsum (fun c => |c.1|)]
    exact hmass

/-- P0088 page 12 Case 3. The product of comparison masks is removed
one at a time. Each comparison costs the same squared budget. -/
theorem cofactorEnergy_rank_cuts
    (Y H α R E : ℝ) (J : ℕ) (F : ℕ → ℕ → ℕ → ℂ)
    (cuts : List ((ℕ → ℕ) × (ℕ → ℕ))) (hab : Y / 4 ≤ Y - H) (hE : 0 ≤ E)
    (hJ : Real.sqrt Y < (2 : ℝ) ^ J)
    (hcuts : ∀ c ∈ cuts, ∀ n : ℕ, n < 2 ^ J → c.1 n < 2 ^ J ∧ c.2 n < 2 ^ J)
    (hu : ∀ a b : ℕ → ℂ, (∀ n, ‖a n‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
      cofactorEnergy Y H α (Y / 4) (Y - H)
        (cofactorPairWeight R (fun e k f => F e k f * (a e * b f))) ≤ E) :
    ∀ a b : ℕ → ℂ, (∀ n, ‖a n‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
      cofactorEnergy Y H α (Y / 4) (Y - H)
        (cofactorPairWeight R (fun e k f =>
          (if ∀ c ∈ cuts, c.1 e < c.2 f then F e k f else 0) * (a e * b f))) ≤
        (J : ℝ) ^ (2 * cuts.length) * E := by
  induction cuts with
  | nil =>
    simpa using hu
  | cons c cs ih =>
    have hhead := hcuts c (List.mem_cons_self ..)
    have htail := ih (fun d hd => hcuts d (List.mem_cons_of_mem c hd))
    intro a b ha hb
    have h := cofactorEnergy_rank_cut Y H α R ((J : ℝ) ^ (2 * cs.length) * E) J
      (fun e k f => if ∀ d ∈ cs, d.1 e < d.2 f then F e k f else 0) c.1 c.2 hab
      (by positivity) hJ (fun n hn => (hhead n hn).1) (fun n hn => (hhead n hn).2)
      htail a b ha hb
    have hw (e k f : ℕ) :
        (if ∀ d ∈ c :: cs, d.1 e < d.2 f then F e k f else 0) =
          if c.1 e < c.2 f then (if ∀ d ∈ cs, d.1 e < d.2 f then F e k f else 0) else 0 := by
      simp only [List.forall_mem_cons]
      split_ifs <;> simp_all
    simp_rw [hw]
    refine h.trans_eq ?_
    rw [List.length_cons, Nat.mul_succ, pow_add]
    ring

end LeanLab.KumchevLiu2007.BlockSplit628

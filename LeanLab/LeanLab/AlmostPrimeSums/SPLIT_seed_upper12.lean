import LeanLab.AlmostPrimeSums.Decomp616
import LeanLab.AlmostPrimeSums.TogashiUchiyamaBrunVolume875

/-!
AI wrote the Lean code. Goldbach is open.
Split of the sealed exponent-twelve upper seed of Decomp616 into three smaller
leaves: the exponent-fourteen upper endpoint input, the lower removed-mass
estimate on the band between the exponent-fourteen and exponent-twelve integer
cutoffs, and the exact finite count identity that subtracts that band. The three
combine into the sealed statement by ordinary algebra. No existing statement is
changed.
-/

open Filter Real Finset
noncomputable section
namespace LeanLab.AlmostPrimeSums
open Filter Finset Real LeanLab.PNTSieve.Bonferroni
open scoped ArithmeticFunction.omega ArithmeticFunction.Moebius Topology
open TogashiUchiyamaScale TogashiUchiyamaSection5
attribute [local instance] Classical.propDecidable

/-- The Brun block recursion has a quadratic error in the sum of the
block ratios. This retains the leading coefficient one needed for the
small relative errors on p. 63 of Togashi and Uchiyama. -/
theorem brun_relative_quadratic875_c0053cd7192a9 (x : ℕ → ℝ)
    (hx0 : ∀ p, 0 ≤ x p) (hx1 : ∀ p, x p ≤ 1) :
    ∀ (Bs : List Block), rhoSum x Bs ≤ 1 / 10 →
      dU x Bs ≤ rhoSum x Bs + 2 * (rhoSum x Bs) ^ 2 ∧
      dL x Bs ≤ rhoSum x Bs + 10 * (rhoSum x Bs) ^ 2 := by
  intro Bs
  induction Bs with
  | nil => simp [rhoSum, dU, dL]
  | cons b Bs ih =>
    intro hR
    let q := rho x b
    let r := rhoSum x Bs
    have hq : 0 ≤ q := rho_nonneg x hx0 hx1 b
    have hr : 0 ≤ r := rhoSum_nonneg x hx0 hx1 Bs
    change q + r ≤ 1 / 10 at hR
    have hr1 : r ≤ 1 / 10 := by linarith
    obtain ⟨hU, hLB⟩ := ih hr1
    obtain ⟨_, hU2, _, _⟩ := d_le_of_sum x hx0 hx1 Bs hr1
    change dU x Bs ≤ r + 2 * r ^ 2 at hU
    change dL x Bs ≤ r + 10 * r ^ 2 at hLB
    change dU x Bs ≤ 2 * r at hU2
    change q * (1 + dU x Bs) + dU x Bs ≤ q + r + 2 * (q + r) ^ 2 ∧
      dL x Bs + q * (1 + dU x Bs) + q * (dL x Bs + dU x Bs) ≤
        q + r + 10 * (q + r) ^ 2
    have hqU := mul_le_mul_of_nonneg_left hU2 hq
    have hqL := mul_le_mul_of_nonneg_left hLB hq
    have hrsq : r ^ 2 ≤ r / 10 := by
      nlinarith only [mul_nonneg hr (sub_nonneg.mpr hr1)]
    have hqrsq := mul_le_mul_of_nonneg_left hrsq hq
    constructor
    · nlinarith only [hU, hqU, mul_nonneg hq hr, sq_nonneg q]
    · nlinarith only [hLB, hqU, hqL, hqrsq, mul_nonneg hq hr, sq_nonneg q]

/-- Extending a previously retained prime family by a disjoint block
and a new cardinality cap changes the main term by at most the first
omitted symmetric coefficient of the entire new prime prefix.
The same estimate applies to both parity choices. -/
theorem brun_nested_step875_c0053cd7192a9 (x : ℕ → ℝ) (hx0 : ∀ p, 0 ≤ x p) (hx1 : ∀ p, x p ≤ 1)
    {P B : Finset ℕ} (hPB : Disjoint P B) (A : Finset ℕ → Prop) [DecidablePred A]
    (r : ℕ) (hcard : ∀ S ⊆ P, A S → S.card ≤ r) :
    |wMain (P ∪ B) (fun S => if A (S ∩ P) ∧ S.card ≤ r then (-1 : ℝ) ^ S.card else 0) x -
      wMain P (fun S => if A S then (-1 : ℝ) ^ S.card else 0) x *
        (∏ p ∈ B, (1 - x p))| ≤ esymm x (P ∪ B) (r + 1) := by
  classical
  let W (S : Finset ℕ) := (if A S then (-1 : ℝ) ^ S.card else 0) * ∏ p ∈ S, x p
  let U (S : Finset ℕ) := ∑ T ∈ B.powerset.filter (fun T => T.card ≤ r - S.card),
      (-1 : ℝ) ^ T.card * ∏ p ∈ T, x p
  let V := ∏ p ∈ B, (1 - x p)
  have hmain : wMain (P ∪ B)
      (fun S => if A (S ∩ P) ∧ S.card ≤ r then (-1 : ℝ) ^ S.card else 0) x =
        ∑ S ∈ P.powerset, W S * U S := by
    rw [wMain]
    simp only [U, mul_sum, sum_filter, mul_ite, mul_zero]
    rw [← sum_powerset_union hPB (fun S T =>
      if T.card ≤ r - S.card then W S * ((-1 : ℝ) ^ T.card * ∏ p ∈ T, x p) else 0)]
    apply sum_congr rfl
    intro S hS
    have hsub := mem_powerset.mp hS
    have hd : Disjoint (S ∩ P) (S ∩ B) := hPB.mono inter_subset_right inter_subset_right
    have hc : S.card = (S ∩ P).card + (S ∩ B).card := by
      conv_lhs => rw [split_union hsub]
      exact card_union_of_disjoint hd
    have hp : (∏ p ∈ S, x p) = (∏ p ∈ S ∩ P, x p) * ∏ p ∈ S ∩ B, x p := by
      conv_lhs => rw [split_union hsub]
      exact prod_union hd
    by_cases ha : A (S ∩ P)
    · have hcap := hcard (S ∩ P) inter_subset_right ha
      have he : S.card ≤ r ↔ (S ∩ B).card ≤ r - (S ∩ P).card := by omega
      simp only [ha, true_and, he, W, ite_true]
      split_ifs
      · simp only [hc, hp, pow_add]
        ring
      · simp
    · simp [W, ha]
  have hcoef : esymm x (P ∪ B) (r + 1) =
      ∑ S ∈ P.powerset, ∑ T ∈ B.powerset,
        if S.card + T.card = r + 1 then (∏ p ∈ S, x p) * (∏ p ∈ T, x p) else 0 := by
    rw [esymm, powersetCard_eq_filter, sum_filter, ← sum_powerset_union hPB]
    apply sum_congr rfl
    intro S hS
    have hsub := mem_powerset.mp hS
    have hd : Disjoint (S ∩ P) (S ∩ B) := hPB.mono inter_subset_right inter_subset_right
    have hc : S.card = (S ∩ P).card + (S ∩ B).card := by
      conv_lhs => rw [split_union hsub]
      exact card_union_of_disjoint hd
    have hp : (∏ p ∈ S, x p) = (∏ p ∈ S ∩ P, x p) * ∏ p ∈ S ∩ B, x p := by
      conv_lhs => rw [split_union hsub]
      exact prod_union hd
    rw [hc, hp]
  rw [hmain, hcoef]
  change |(∑ S ∈ P.powerset, W S * U S) - (∑ S ∈ P.powerset, W S) * V| ≤ _
  rw [sum_mul, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro S hS
  by_cases ha : A S
  · have hcap := hcard S (mem_powerset.mp hS) ha
    have hdev := weighted_dev x hx0 hx1 B (r - S.card)
    change |U S - V| ≤ esymm x B (r - S.card + 1) at hdev
    have hW : |W S| = ∏ p ∈ S, x p := by
      simp [W, ha, abs_mul, abs_of_nonneg (prod_nonneg fun p _ => hx0 p)]
    rw [← mul_sub, abs_mul, hW]
    apply (mul_le_mul_of_nonneg_left hdev (prod_nonneg fun p _ => hx0 p)).trans
    apply le_of_eq
    rw [esymm, powersetCard_eq_filter, sum_filter, mul_sum]
    apply sum_congr rfl
    intro T hT
    have he : T.card = r - S.card + 1 ↔ S.card + T.card = r + 1 := by omega
    simp only [he, mul_ite, mul_zero]
  · rw [show W S = 0 by simp [W, ha]]
    simp only [zero_mul, sub_zero, abs_zero]
    apply sum_nonneg
    intro T hT
    split_ifs
    · exact mul_nonneg (prod_nonneg fun p _ => hx0 p) (prod_nonneg fun p _ => hx0 p)
    · exact le_rfl

/-- For nested prime prefixes, imposing the cardinality cap r plus
twice the prefix index gives a relative error at most the sum of the
normalized first omitted symmetric coefficients. -/
theorem brun_nested_main875_c0053cd7192a9 (x : ℕ → ℝ) (hx0 : ∀ p, 0 ≤ x p) (hx1 : ∀ p, x p < 1)
    (P : ℕ → Finset ℕ) (hP : Monotone P) (r n : ℕ) :
    |wMain (P n) (fun S =>
      if ∀ j ∈ range (n + 1), (S ∩ P j).card ≤ r + 2 * j then (-1 : ℝ) ^ S.card else 0) x /
      (∏ p ∈ P n, (1 - x p)) - 1| ≤
      ∑ j ∈ range (n + 1), esymm x (P j) (r + 2 * j + 1) / (∏ p ∈ P j, (1 - x p)) := by
  let A (i : ℕ) (S : Finset ℕ) := ∀ j ∈ range (i + 1), (S ∩ P j).card ≤ r + 2 * j
  let W (i : ℕ) := wMain (P i) (fun S => if A i S then (-1 : ℝ) ^ S.card else 0) x
  let V (i : ℕ) := ∏ p ∈ P i, (1 - x p)
  have hV (i : ℕ) : 0 < V i := prod_pos fun p _ => sub_pos.mpr (hx1 p)
  have hW_eq (i : ℕ) : W i = wMain (P i) (fun S =>
      if ∀ j ∈ range (i + 1), (S ∩ P j).card ≤ r + 2 * j then (-1 : ℝ) ^ S.card else 0) x := by
    unfold W
    congr 1
    funext S
    by_cases h : A i S
    · rw [ite_eq_left h, ite_eq_left (show ∀ j ∈ range (i + 1),
        (S ∩ P j).card ≤ r + 2 * j from h)]
    · rw [ite_eq_right h, ite_eq_right (show ¬ ∀ j ∈ range (i + 1),
        (S ∩ P j).card ≤ r + 2 * j from h)]
  rw [← hW_eq]
  change |W n / V n - 1| ≤ _
  induction n with
  | zero =>
    have hW : W 0 = ∑ S ∈ (P 0).powerset.filter (fun S => S.card ≤ r),
        (-1 : ℝ) ^ S.card * ∏ p ∈ S, x p := by
      simp only [W, wMain, sum_filter]
      apply sum_congr rfl
      intro S hS
      simp [A, inter_eq_left.mpr (mem_powerset.mp hS), ite_mul]
    have h := weighted_dev x hx0 (fun p => (hx1 p).le) (P 0) r
    change |(∑ S ∈ (P 0).powerset.filter (fun S => S.card ≤ r),
        (-1 : ℝ) ^ S.card * ∏ p ∈ S, x p) - V 0| ≤ esymm x (P 0) (r + 1) at h
    rw [← hW] at h
    calc
      _ = |(W 0 - V 0) / V 0| := by rw [sub_div, div_self (hV 0).ne']
      _ = |W 0 - V 0| / V 0 := by rw [abs_div, abs_of_pos (hV 0)]
      _ ≤ _ := by simpa [V]
        using div_le_div_of_nonneg_right h (hV 0).le
  | succ n ih =>
    let B := P (n + 1) \ P n
    have hsub : P n ⊆ P (n + 1) := hP (by omega)
    have hPB : Disjoint (P n) B := disjoint_sdiff
    have hu : P n ∪ B = P (n + 1) := union_sdiff_of_subset hsub
    have hvol : V (n + 1) = V n * ∏ p ∈ B, (1 - x p) := by
      simp only [V]
      rw [← prod_union hPB, hu]
    have hcard : ∀ S ⊆ P n, A n S → S.card ≤ r + 2 * (n + 1) := by
      intro S hS hA
      have hh := hA n (mem_range.mpr (by omega))
      rw [inter_eq_left.mpr hS] at hh
      omega
    have hmain : wMain (P n ∪ B) (fun S => if A n (S ∩ P n) ∧
        S.card ≤ r + 2 * (n + 1) then (-1 : ℝ) ^ S.card else 0) x = W (n + 1) := by
      rw [hu]
      simp only [W, wMain]
      apply sum_congr rfl
      intro S hS
      have hS' := mem_powerset.mp hS
      have he : (A n (S ∩ P n) ∧ S.card ≤ r + 2 * (n + 1)) ↔ A (n + 1) S := by
        have hj (j : ℕ) (hj : j ∈ range (n + 1)) :
            S ∩ P n ∩ P j = S ∩ P j := by
          rw [inter_assoc, inter_eq_right.mpr (hP (by have := mem_range.mp hj; omega))]
        constructor
        · rintro ⟨hA, hc⟩ j hj'
          have hj' := mem_range.mp hj'
          by_cases hje : j = n + 1
          · simpa [hje, inter_eq_left.mpr hS'] using hc
          · have hj' : j ∈ range (n + 1) := mem_range.mpr (by omega)
            simpa only [hj j hj'] using hA j hj'
        · intro hA
          constructor
          · intro j hj'
            rw [hj j hj']
            exact hA j (mem_range.mpr (by have := mem_range.mp hj'; omega))
          · simpa only [inter_eq_left.mpr hS'] using hA (n + 1) (mem_range.mpr (by omega))
      simp only [he]
    have hd := brun_nested_step875_c0053cd7192a9 x hx0 (fun p => (hx1 p).le) hPB (A n) _ hcard
    rw [hmain, hu] at hd
    change |W (n + 1) - W n * (∏ p ∈ B, (1 - x p))| ≤
      esymm x (P (n + 1)) (r + 2 * (n + 1) + 1) at hd
    have hnormalized :
        |W (n + 1) / V (n + 1) - W n / V n| ≤
        esymm x (P (n + 1)) (r + 2 * (n + 1) + 1) / V (n + 1) := by
      have hh := div_le_div_of_nonneg_right hd (hV (n + 1)).le
      have he : W n * (∏ p ∈ B, (1 - x p)) / V (n + 1) = W n / V n := by
          field_simp [(hV (n + 1)).ne', (hV n).ne']
          rw [hvol]
          ring
      calc
        _ = |(W (n + 1) - W n * (∏ p ∈ B, (1 - x p))) / V (n + 1)| := by
          rw [sub_div, he]
        _ ≤ _ := by rwa [abs_div, abs_of_pos (hV (n + 1))]
    rw [sum_range_succ]
    exact (abs_sub_le _ (W n / V n) _).trans (by linarith)

/-- A nested upper prime segment with cap r plus twice its index
gives the lower count for odd r and the upper count for even r.
The count is indexed so repeated products have their full weight. -/
theorem brun_nested_count875_c0053cd7192a9 (I P J : Finset ℕ) (F c : ℕ → ℕ)
    (hP : ∀ p ∈ P, p.Prime) (r : ℕ) :
    0 ≤ (-1 : ℝ) ^ r *
      ((∑ S ∈ P.powerset.filter (fun S => ∀ j ∈ J, (S.filter (c j < ·)).card ≤ r + 2 * j),
          (-1 : ℝ) ^ S.card * (#{i ∈ I | (∏ p ∈ S, p) ∣ F i} : ℝ)) -
        (#{i ∈ I | ∀ p ∈ P, ¬ p ∣ F i} : ℝ)) := by
  let A (S : Finset ℕ) := ∀ j ∈ J, (S.filter (c j < ·)).card ≤ r + 2 * j
  let W (S : Finset ℕ) := if A S then (-1 : ℝ) ^ S.card else 0
  have hpoint (v : ℕ) : 0 ≤ (-1 : ℝ) ^ r * (wEval P W v - xind P v) := by
    let Q := P.filter (· ∣ v)
    have hQP : Q ⊆ P := filter_subset _ _
    have hsets : P.powerset.filter (fun S => (∏ p ∈ S, p) ∣ v) = Q.powerset := by
      ext S
      simp only [mem_filter, mem_powerset]
      constructor
      · rintro ⟨hSP, hd⟩
        exact (dvd_iff_subset P hP hSP v).mp hd
      · intro hSQ
        have hSP := hSQ.trans hQP
        exact ⟨hSP, (dvd_iff_subset P hP hSP v).mpr hSQ⟩
    have hsum : wEval P W v = ∑ S ∈ Q.powerset, W S := by
      simp only [wEval, ind, mul_ite, mul_one, mul_zero]
      rw [← sum_filter, hsets]
    rw [hsum]
    by_cases hQ : Q = ∅
    · have hA0 : A ∅ := by simp [A]
      simp [hQ, W, hA0, xind, show P.filter (· ∣ v) = ∅ from hQ]
    have hQne := nonempty_iff_ne_empty.mpr hQ
    let p := Q.min' hQne
    have hpQ : p ∈ Q := min'_mem Q hQne
    have hpE : p ∉ Q.erase p := notMem_erase p Q
    have hzero : xind P v = 0 := by exact ite_eq_right hQ
    rw [hzero, sub_zero, ← insert_erase hpQ, sum_powerset_insert hpE, ← sum_add_distrib, mul_sum]
    apply sum_nonneg
    intro S hS
    have hSQ : S ⊆ Q := (mem_powerset.mp hS).trans (erase_subset p Q)
    have hpS : p ∉ S := fun h => hpE (mem_powerset.mp hS h)
    have hmon : A (insert p S) → A S := by
      intro h j hj
      exact (card_le_card (filter_subset_filter _ (subset_insert p S))).trans (h j hj)
    by_cases ha : A S
    · by_cases hi : A (insert p S)
      · simp [W, ha, hi, card_insert_of_notMem hpS, pow_succ]
      · have hc : ∃ j ∈ J, S.card = r + 2 * j := by
          simp only [A] at hi
          push Not at hi
          obtain ⟨j, hj, hbad⟩ := hi
          have hold := ha j hj
          by_cases hpj : c j < p
          · have hf : S.filter (c j < ·) = S := filter_eq_self.mpr
              (fun q hq => hpj.trans_le (min'_le Q q (hSQ hq)))
            rw [hf] at hold
            rw [filter_insert, ite_eq_left hpj, hf, card_insert_of_notMem hpS] at hbad
            exact ⟨j, hj, by omega⟩
          · rw [filter_insert, ite_eq_right hpj] at hbad
            omega
        obtain ⟨j, _, hc⟩ := hc
        rw [show W S = (-1 : ℝ) ^ S.card by exact ite_eq_left ha,
          show W (insert p S) = 0 by exact ite_eq_right hi, add_zero, ← pow_add,
          show r + S.card = 2 * (r + j) by omega, pow_mul]
        norm_num
    · simp [W, ha, show ¬ A (insert p S) from fun h => ha (hmon h)]
  have hsum : (∑ i ∈ I, wEval P W (F i)) =
      ∑ S ∈ P.powerset.filter A, (-1 : ℝ) ^ S.card *
        (#{i ∈ I | (∏ p ∈ S, p) ∣ F i} : ℝ) := by
    simp only [wEval, ind, W]
    rw [sum_comm, sum_filter]
    apply sum_congr rfl
    intro S hS
    rw [← mul_sum]
    simp only [A, sum_boole, ite_mul, zero_mul]
  have hxsum : (∑ i ∈ I, xind P (F i)) = (#{i ∈ I | ∀ p ∈ P, ¬ p ∣ F i} : ℝ) := by
    simp [xind, filter_eq_empty_iff]
  change 0 ≤ (-1 : ℝ) ^ r * ((_ : ℝ) - _)
  rw [← hsum, ← hxsum, ← sum_sub_distrib, mul_sum]
  exact sum_nonneg (fun i _ => hpoint (F i))

/-- The support cost of the nested geometric Brun caps is at most
r plus two divided by h minus one, with cutoff ratio h above one. -/
theorem brun_nested_support875_c0053cd7192a9 {z h : ℝ} (hz : 1 < z) (hh : 1 < h)
    (S : Finset ℕ) (r n : ℕ) (hS : ∀ p ∈ S, 0 < p ∧ (p : ℝ) ≤ z)
    (hc : S.card ≤ r + 2 * n)
    (hcap : ∀ i ∈ range n,
      (S.filter (fun p : ℕ => z ^ (h⁻¹ ^ (i + 1)) < (p : ℝ))).card ≤ r + 2 * i) :
    ((∏ p ∈ S, p : ℕ) : ℝ) ≤ z ^ ((r : ℝ) + 2 / (h - 1)) := by
  let q := h⁻¹
  let f (p : ℕ) := log (p : ℝ)
  let u (i : ℕ) := q ^ i * log z
  have hz0 : 0 < z := by linarith
  have hlog : 0 < log z := log_pos hz
  have hh0 : 0 < h := by linarith
  have hq0 : 0 < q := inv_pos.mpr hh0
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ hh
  have hmono (i : ℕ) : u (i + 1) ≤ u i :=
    by
      unfold u
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (pow_nonneg hq0.le i) hq1.le) hlog.le
  have hpoint (p : ℕ) (hp : p ∈ S) (k : ℕ) :
      f p ≤ u k + ∑ i ∈ range k, if u (i + 1) < f p then u i - u (i + 1) else 0 := by
    induction k with
    | zero =>
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (hS p hp).1
      simpa [f, u] using log_le_log hp0 (hS p hp).2
    | succ k ih =>
      rw [sum_range_succ]
      by_cases h : u (k + 1) < f p
      · rw [ite_eq_left h]
        linarith
      · rw [ite_eq_right h, add_zero]
        refine (le_of_not_gt h).trans (le_add_of_nonneg_right (sum_nonneg fun i _ => ?_))
        split_ifs
        · exact sub_nonneg.mpr (hmono i)
        · exact le_rfl
  have hfilt (i : ℕ) :
      S.filter (fun p => u (i + 1) < f p) =
      S.filter (fun p : ℕ => z ^ (h⁻¹ ^ (i + 1)) < (p : ℝ)) := by
    apply filter_congr
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hS p hp).1
    change q ^ (i + 1) * log z < log (p : ℝ) ↔ _
    rw [← log_rpow hz0]
    exact log_lt_log_iff (rpow_pos_of_pos hz0 _) hp0
  have htel (k : ℕ) :
      ((r + 2 * k : ℕ) : ℝ) * u k +
        (∑ i ∈ range k, (u i - u (i + 1)) * ((r + 2 * i : ℕ) : ℝ)) =
        (r : ℝ) * log z + 2 * ∑ i ∈ range k, u (i + 1) := by
    induction k with
    | zero => simp [u]
    | succ k ih =>
      rw [sum_range_succ, sum_range_succ]
      push_cast at ih ⊢
      linear_combination ih
  have hsum : (∑ p ∈ S, f p) ≤ (r : ℝ) * log z + 2 * ∑ i ∈ range n, u (i + 1) := calc
    _ ≤ ∑ p ∈ S, (u n + ∑ i ∈ range n, if u (i + 1) < f p then u i - u (i + 1) else 0) :=
      sum_le_sum fun p hp => hpoint p hp n
    _ = (S.card : ℝ) * u n + ∑ i ∈ range n, (u i - u (i + 1)) *
        (S.filter (fun p => u (i + 1) < f p)).card := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm]
      congr 1
      apply sum_congr rfl
      intro i hi
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul]
      ring
    _ ≤ ((r + 2 * n : ℕ) : ℝ) * u n +
        ∑ i ∈ range n, (u i - u (i + 1)) * ((r + 2 * i : ℕ) : ℝ) := by
      refine add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by dsimp [u]; positivity)) ?_
      apply sum_le_sum
      intro i hi
      rw [hfilt]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcap i hi) (sub_nonneg.mpr (hmono i))
    _ = _ := htel n
  have hgeom : (∑ i ∈ range n, q ^ (i + 1)) ≤ 1 / (h - 1) := by
    have hnorm : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hq0] using hq1
    have hs := summable_geometric_of_norm_lt_one hnorm
    have htail : Summable (fun i : ℕ => q ^ (i + 1)) := (summable_nat_add_iff 1).mpr hs
    have hle := htail.sum_le_tsum (range n) (fun i _ => pow_nonneg hq0.le _)
    rw [show (fun i : ℕ => q ^ (i + 1)) = fun i => q ^ i * q from funext fun i => pow_succ q i,
      tsum_mul_right, tsum_geometric_of_abs_lt_one (by simpa [abs_of_pos hq0] using hq1)] at hle
    have he : (1 - q)⁻¹ * q = 1 / (h - 1) := by
      dsimp [q]
      have hd : (1 - h⁻¹) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hq1)
      field_simp [hh0.ne', hd, (sub_pos.mpr hh).ne']
    simpa only [he, pow_succ] using hle
  have hprod : 0 < ∏ p ∈ S, (p : ℝ) :=
    prod_pos fun p hp => by exact_mod_cast (hS p hp).1
  have hfull := mul_le_mul_of_nonneg_right hgeom hlog.le
  rw [Nat.cast_prod, ← exp_log hprod, rpow_def_of_pos hz0, exp_le_exp,
    log_prod (fun p hp => Nat.cast_ne_zero.mpr (hS p hp).1.ne')]
  dsimp [f, u] at hsum
  rw [← sum_mul] at hsum
  calc
    _ ≤ _ := hsum
    _ ≤ (r : ℝ) * log z + 2 * ((1 / (h - 1)) * log z) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hfull (by norm_num : (0 : ℝ) ≤ 2)) _
    _ = _ := by ring

/-- The uniform geometric cutoff with even nested caps cannot reach
the stated coefficient at exponent ten using the independent
factorial majorant. A finite prefix already exceeds its error budget. -/
theorem brun_upper_ten_geometric_insufficient875_c0053cd7192a9 {r : ℕ} {h : ℝ}
    (hr : Even r) (hh : 1 < h) (hs : (r : ℝ) + 2 / (h - 1) ≤ 10) :
    ∃ j : ℕ, 0 < j ∧ (101.6 : ℝ) < 100 * (1 + ∑ m ∈ range j,
      h ^ (2 * (m + 1)) * (((m : ℝ) + 1) * (2 * log h)) ^ (2 * m + r + 1) /
        ((2 * m + r + 1).factorial : ℝ)) := by
  have hgap : 0 < h - 1 := by linarith
  have hbudget : 2 ≤ (10 - (r : ℝ)) * (h - 1) :=
    (div_le_iff₀ hgap).mp (by linarith)
  have hsmall : (r : ℝ) < 10 := by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hgap]
  have hr10 : r < 10 := by exact_mod_cast hsmall
  have hbound (b : ℝ) (hb : (10 - (r : ℝ)) * (b - 1) ≤ 2) : b ≤ h := by
    by_contra! hn
    have h := mul_lt_mul_of_pos_left (sub_lt_sub_right hn 1) (sub_pos.mpr hsmall)
    linarith
  have htransfer {b t : ℝ} {j : ℕ} (hb : 1 ≤ b) (hbh : b ≤ h) (ht : 0 ≤ t)
      (htb : t ≤ 2 * log b) (hj : 0 < j)
      (hnum : (101.6 : ℝ) < 100 * (1 + ∑ m ∈ range j,
        b ^ (2 * (m + 1)) * (((m : ℝ) + 1) * t) ^ (2 * m + r + 1) /
          ((2 * m + r + 1).factorial : ℝ))) :
      ∃ j : ℕ, 0 < j ∧ (101.6 : ℝ) < 100 * (1 + ∑ m ∈ range j,
        h ^ (2 * (m + 1)) * (((m : ℝ) + 1) * (2 * log h)) ^ (2 * m + r + 1) /
          ((2 * m + r + 1).factorial : ℝ)) := by
    have hlogs : t ≤ 2 * log h := by linarith [log_le_log (by positivity : 0 < b) hbh]
    refine ⟨j, hj, hnum.trans_le (by gcongr with m hm)⟩
  obtain ⟨k, hk⟩ := hr
  have hk5 : k < 5 := by omega
  interval_cases k <;> subst r
  · refine htransfer (b := 6 / 5) (t := 36 / 100) (j := 1) (by norm_num)
      (hbound _ (by norm_num)) (by norm_num) ?_ (by norm_num) ?_
    · have hlog := sum_range_le_log_div (x := (1 / 11 : ℝ)) (by norm_num) (by norm_num) 2
      norm_num [sum_range_succ] at hlog ⊢
      linarith
    · norm_num [sum_range_succ, Nat.factorial]
  · refine htransfer (b := 5 / 4) (t := 44 / 100) (j := 1) (by norm_num)
      (hbound _ (by norm_num)) (by norm_num) ?_ (by norm_num) ?_
    · have hlog := sum_range_le_log_div (x := (1 / 9 : ℝ)) (by norm_num) (by norm_num) 2
      norm_num [sum_range_succ] at hlog ⊢
      linarith
    · norm_num [sum_range_succ, Nat.factorial]
  · refine htransfer (b := 4 / 3) (t := 57 / 100) (j := 8) (by norm_num)
      (hbound _ (by norm_num)) (by norm_num) ?_ (by norm_num) ?_
    · have hlog := sum_range_le_log_div (x := (1 / 7 : ℝ)) (by norm_num) (by norm_num) 2
      norm_num [sum_range_succ] at hlog ⊢
      linarith
    · norm_num [sum_range_succ, Nat.factorial]
  · refine htransfer (b := 3 / 2) (t := 81 / 100) (j := 4) (by norm_num)
      (hbound _ (by norm_num)) (by norm_num) ?_ (by norm_num) ?_
    · have hlog := sum_range_le_log_div (x := (1 / 5 : ℝ)) (by norm_num) (by norm_num) 2
      norm_num [sum_range_succ] at hlog ⊢
      linarith
    · norm_num [sum_range_succ, Nat.factorial]
  · refine htransfer (b := 2) (t := 138 / 100) (j := 2) (by norm_num)
      (hbound _ (by norm_num)) (by norm_num) ?_ (by norm_num) ?_
    · have hlog := sum_range_le_log_div (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 3
      norm_num [sum_range_succ] at hlog ⊢
      linarith
    · norm_num [sum_range_succ, Nat.factorial]

/-- The last geometric cutoff above a prescribed threshold lies below
the threshold raised to the block ratio. Every earlier cutoff remains
above the threshold. -/
theorem brun_terminal_cutoff875_c0053cd7192a9 {z h y : ℝ} (hz : 1 < z) (hh : 1 < h) (hy : 1 < y)
    (hyz : y ≤ z ^ h⁻¹) :
    ∃ n : ℕ, (∀ j ≤ n, y ≤ z ^ (h⁻¹ ^ (j + 1))) ∧
      z ^ (h⁻¹ ^ (n + 1)) < y ^ h := by
  let q := h⁻¹
  let x (n : ℕ) := z ^ (q ^ n)
  have hh0 : 0 < h := by linarith
  have hz0 : 0 < z := by linarith
  have hq : 0 < q ∧ q < 1 := ⟨inv_pos.mpr hh0, inv_lt_one_of_one_lt₀ hh⟩
  have hx0 : y ≤ x 1 := by simpa [x, q] using hyz
  have hl : 0 < log y / log z := div_pos (log_pos hy) (log_pos hz)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hl hq.2
  have hxm : x m < y := by
    apply (log_lt_log_iff (rpow_pos_of_pos hz0 _) (lt_trans zero_lt_one hy)).mp
    rw [log_rpow hz0]
    exact (lt_div_iff₀ (log_pos hz)).mp hm
  have hex : ∃ m : ℕ, x (m + 1) < y := by
    cases m with
    | zero =>
      exfalso
      have hx : x 1 ≤ x 0 := by
        apply rpow_le_rpow_of_exponent_le hz.le
        simpa using hq.2.le
      exact (not_lt_of_ge (hx0.trans hx)) hxm
    | succ m => exact ⟨m, hxm⟩
  let k := Nat.find hex
  have hk : x (k + 1) < y := Nat.find_spec hex
  have hk1 : 0 < k := by
    by_contra! h
    have hz' : k = 0 := by omega
    rw [hz'] at hk
    exact (not_lt_of_ge hx0) hk
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk1.ne'
  refine ⟨n, ?_, ?_⟩
  · intro j hj
    change y ≤ x (j + 1)
    exact le_of_not_gt (Nat.find_min hex (by omega : j < k))
  · change x (n + 1) < y ^ h
    have hlast : x (n + 2) < y := by simpa [hn, Nat.succ_eq_add_one, Nat.add_assoc] using hk
    have hp := rpow_lt_rpow (rpow_nonneg hz0.le _) hlast hh0
    rw [← rpow_mul hz0.le, show q ^ (n + 2) * h = q ^ (n + 1) by
      rw [show n + 2 = (n + 1) + 1 by omega, pow_succ, mul_assoc]
      simp [q, hh0.ne']] at hp
    exact hp

/-- After the nested truncation, adjoining all remaining primes with
no new cardinality restriction preserves the relative main term. -/
theorem brun_full_relative875_c0053cd7192a9 (x : ℕ → ℝ) (hx0 : ∀ p, 0 ≤ x p) (hx1 : ∀ p, x p < 1)
    {P Q : Finset ℕ} (hPQ : P ⊆ Q) (A : Finset ℕ → Prop) [DecidablePred A] :
    wMain Q (fun S => if A (S ∩ P) then (-1 : ℝ) ^ S.card else 0) x /
      (∏ p ∈ Q, (1 - x p)) =
    wMain P (fun S => if A S then (-1 : ℝ) ^ S.card else 0) x /
      (∏ p ∈ P, (1 - x p)) := by
  let B := Q \ P
  have hd : Disjoint P B := disjoint_sdiff
  have hu : P ∪ B = Q := union_sdiff_of_subset hPQ
  have hcard (S : Finset ℕ) (hS : S ⊆ P) (_ : A S) : S.card ≤ Q.card :=
    card_le_card (hS.trans hPQ)
  have h := brun_nested_step875_c0053cd7192a9 x hx0 (fun p => (hx1 p).le) hd A Q.card hcard
  rw [hu] at h
  have he : esymm x Q (Q.card + 1) = 0 := by
    rw [esymm, powersetCard_eq_empty.mpr (by omega), sum_empty]
  rw [he] at h
  have hw : wMain Q (fun S => if A (S ∩ P) ∧ S.card ≤ Q.card then (-1 : ℝ) ^ S.card else 0) x =
      wMain Q (fun S => if A (S ∩ P) then (-1 : ℝ) ^ S.card else 0) x := by
    simp only [wMain]
    apply sum_congr rfl
    intro S hS
    simp [card_le_card (mem_powerset.mp hS)]
  rw [hw] at h
  have hleft := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))
  rw [hleft, ← hu, prod_union hd]
  exact mul_div_mul_right _ _ (prod_pos (fun p _ => sub_pos.mpr (hx1 p))).ne'

/-- The primes below the terminal cutoff can be included exactly at
the cost of a fixed primorial, while the higher primes retain the
geometric level bound. -/
theorem brun_small_support875_c0053cd7192a9 {z h y : ℝ} (hz : 1 < z) (hh : 1 < h) (_hy : 1 < y)
    (S : Finset ℕ) (r n : ℕ) (hlast : z ^ (h⁻¹ ^ (n + 1)) < y ^ h)
    (hS : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ z)
    (hcap : ∀ j ∈ range (n + 1),
      (S.filter (fun p : ℕ => z ^ (h⁻¹ ^ (j + 1)) ≤ (p : ℝ))).card ≤ r + 2 * j) :
    ((∏ p ∈ S, p : ℕ) : ℝ) ≤
      (∏ p ∈ Nat.primesLE ⌈y ^ h⌉₊, (p : ℝ)) * z ^ ((r : ℝ) + 2 / (h - 1)) := by
  let k := z ^ (h⁻¹ ^ (n + 1))
  let P := S.filter (fun p : ℕ => k ≤ (p : ℝ))
  let B := S.filter (fun p : ℕ => ¬ k ≤ (p : ℝ))
  have hpS : P ⊆ S := filter_subset _ _
  have hS' : ∀ p ∈ P, 0 < p ∧ (p : ℝ) ≤ z :=
    fun p hp => ⟨(hS p (hpS hp)).1.pos, (hS p (hpS hp)).2⟩
  have hPN : P.card ≤ r + 2 * n := hcap n (mem_range.mpr (by omega))
  have hPcap (j : ℕ) (hj : j ∈ range n) :
      (P.filter (fun p : ℕ => z ^ (h⁻¹ ^ (j + 1)) < (p : ℝ))).card ≤ r + 2 * j := by
    apply le_trans (card_le_card ?_) (hcap j (mem_range.mpr (by have := mem_range.mp hj; omega)))
    intro p hp
    exact mem_filter.mpr ⟨hpS (mem_filter.mp hp).1, (mem_filter.mp hp).2.le⟩
  have hP := brun_nested_support875_c0053cd7192a9 hz hh P r n hS' hPN hPcap
  have hB : B ⊆ Nat.primesLE ⌈y ^ h⌉₊ := by
    intro p hp
    obtain ⟨hpS, hpB⟩ := mem_filter.mp hp
    have hpY := (lt_of_not_ge hpB).trans hlast
    exact Nat.mem_primesLE.mpr
      ⟨(Nat.lt_ceil.mpr hpY).le, (hS p hpS).1⟩
  have hBig : (∏ p ∈ B, (p : ℝ)) ≤ ∏ p ∈ Nat.primesLE ⌈y ^ h⌉₊, (p : ℝ) := by
    refine prod_le_prod_of_subset_of_one_le₀ hB (fun p _ => Nat.cast_nonneg p) ?_
    intro p hp _
    exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le
  rw [Nat.cast_prod, ← prod_filter_mul_prod_filter_not S (fun p : ℕ => k ≤ (p : ℝ))]
  change (∏ p ∈ P, (p : ℝ)) * (∏ p ∈ B, (p : ℝ)) ≤ _
  rw [mul_comm]
  exact mul_le_mul hBig (by simpa only [Nat.cast_prod] using hP)
    (prod_nonneg fun p _ => Nat.cast_nonneg p) (prod_nonneg fun p _ => Nat.cast_nonneg p)

/-- A rational finite head and a geometric majorant certify any
partial sum of the factorial series in the Brun estimate. -/
theorem brun_series_certificate875_c0053cd7192a9 (r k : ℕ) (hr : 2 ≤ r) {lam τ c R : ℚ}
    (hlam : 0 ≤ lam) (hτ : 0 ≤ τ) (hc : 0 ≤ c)
    (hc' : (τ : ℝ) * (exp 1 / 2) ≤ (c : ℝ)) (hρ : lam * c ^ 2 < 1)
    (hR : (∑ j ∈ range k, lam ^ (j + 1) * (((j : ℚ) + 1) * τ) ^ (2 * j + r) /
        ((2 * j + r).factorial : ℚ)) +
      lam * c ^ r * (lam * c ^ 2) ^ k / (1 - lam * c ^ 2) ≤ R) :
    ∀ n : ℕ, (∑ j ∈ range n, (lam : ℝ) ^ (j + 1) *
      (((j : ℝ) + 1) * (τ : ℝ)) ^ (2 * j + r) / ((2 * j + r).factorial : ℝ)) ≤ (R : ℝ) := by
  let T (j : ℕ) : ℝ := (lam : ℝ) ^ (j + 1) *
      (((j : ℝ) + 1) * (τ : ℝ)) ^ (2 * j + r) / ((2 * j + r).factorial : ℝ)
  let a : ℝ := (lam : ℝ) * (c : ℝ) ^ r
  let ρ : ℝ := (lam : ℝ) * (c : ℝ) ^ 2
  have hlam' : (0 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  have hτ' : (0 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ < 1 := by
    change (lam : ℝ) * (c : ℝ) ^ 2 < 1
    exact_mod_cast hρ
  have hT0 (m : ℕ) : 0 ≤ T m := by dsimp [T]; positivity
  have hTG (m : ℕ) : T m ≤ a * ρ ^ m := by
    let d := 2 * m + r
    have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by dsimp [d]; omega)
    have hf : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
    have hm2 : ((m : ℝ) + 1) ≤ (d : ℝ) / 2 := by
      dsimp [d]
      push_cast
      have hrr : (2 : ℝ) ≤ r := by exact_mod_cast hr
      linarith
    have he := pow_div_factorial_le_exp (d : ℝ) hd.le d
    have hpow : (((m : ℝ) + 1) * (τ : ℝ)) ^ d / (d.factorial : ℝ) ≤ (c : ℝ) ^ d := by
      calc
        _ ≤ (((d : ℝ) / 2) * (τ : ℝ)) ^ d / (d.factorial : ℝ) :=
          div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hm2 hτ') d) hf.le
        _ = ((d : ℝ) ^ d / d.factorial) * ((τ : ℝ) / 2) ^ d := by
          rw [show ((d : ℝ) / 2) * (τ : ℝ) = (d : ℝ) * ((τ : ℝ) / 2) by ring, mul_pow]
          ring
        _ ≤ exp (d : ℝ) * ((τ : ℝ) / 2) ^ d := mul_le_mul_of_nonneg_right he (by positivity)
        _ = ((τ : ℝ) * (exp 1 / 2)) ^ d := by
          rw [show exp (d : ℝ) = exp 1 ^ d by rw [← exp_nat_mul, mul_one], ← mul_pow]
          congr 1
          ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hc' d
    calc
      _ ≤ (lam : ℝ) ^ (m + 1) * (c : ℝ) ^ d := by
        simpa only [T, d, mul_div_assoc] using mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by
        simp only [a, ρ, d, pow_succ (lam : ℝ), mul_pow, ← pow_mul, pow_add]
        ring
  have hG := (summable_geometric_of_lt_one hρ0 hρ1).mul_left a
  have hsum := hG.of_nonneg_of_le hT0 hTG
  have htail : ∑' j, T (j + k) ≤ a * ρ ^ k / (1 - ρ) := by
    have hG' := (summable_geometric_of_lt_one hρ0 hρ1).mul_left (a * ρ ^ k)
    have hle (j : ℕ) : T (j + k) ≤ a * ρ ^ k * ρ ^ j := by
      simpa only [pow_add, mul_left_comm, mul_assoc, mul_comm] using hTG (j + k)
    have hf := ((summable_nat_add_iff k).mpr hsum).tsum_le_tsum hle hG'
    simpa only [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, ← div_eq_mul_inv] using hf
  have hR' := (Rat.cast_le (K := ℝ)).mpr hR
  push_cast at hR'
  change (∑ j ∈ range k, T j) + a * ρ ^ k / (1 - ρ) ≤ (R : ℝ) at hR'
  intro n
  calc
    _ ≤ ∑' j, T j := hsum.sum_le_tsum (range n) (fun j _ => hT0 j)
    _ = (∑ j ∈ range k, T j) + ∑' j, T (j + k) := (hsum.sum_add_tsum_nat_add k).symm
    _ ≤ _ := (add_le_add_right htail _).trans hR'



private theorem card_divisors_le_rpow_c0053cd7192a9 {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let r : ℝ := (2 : ℝ) ^ ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hε
  let B : ℝ := 1 + 1 / (r - 1)
  have hB : 1 ≤ B := by
    dsimp [B]
    linarith [one_div_pos.mpr (sub_pos.mpr hr)]
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  obtain ⟨K, hK⟩ := exists_nat_ge ((2 : ℝ) ^ (1 / ε))
  have hlarge {p : ℕ} (hp : K ≤ p) : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
    calc
      _ = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
        rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (ne_of_gt hε), Real.rpow_one]
      _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity)
        (hK.trans (Nat.cast_le.mpr hp)) hε.le
  have hsmall (k : ℕ) : (k : ℝ) + 1 ≤ B * r ^ k := by
    have hk := k.cast_le_pow_div_sub hr
    have hpow : 1 ≤ r ^ k := one_le_pow₀ hr.le
    calc
      _ ≤ r ^ k / (r - 1) + r ^ k := add_le_add hk hpow
      _ = _ := by dsimp [B]; ring
  let c : ℕ → ℝ := fun p => if p < K then B else 1
  have hc (p : ℕ) : 1 ≤ c p := by dsimp [c]; split_ifs <;> linarith
  have hfactor (p k : ℕ) (hp : p.Prime) :
      (k : ℝ) + 1 ≤ c p * ((p : ℝ) ^ k) ^ ε := by
    have hpe : r ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num)
      (by exact_mod_cast hp.two_le) hε.le
    rw [← Real.rpow_pow_comm (Nat.cast_nonneg p)]
    by_cases hpK : p < K
    · dsimp [c]
      rw [if_pos hpK]
      exact (hsmall k).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hpe k) hB0.le)
    · dsimp [c]
      rw [if_neg hpK, one_mul]
      have hk : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
        exact_mod_cast (Nat.lt_two_pow_self (n := k)).succ_le
      exact hk.trans (pow_le_pow_left₀ (by norm_num) (hlarge (by omega)) k)
  refine ⟨B ^ K, pow_pos hB0 K, ?_⟩
  intro n
  by_cases hn : n = 0
  · subst n
    simp [Real.zero_rpow (ne_of_gt hε)]
  have hprod : (∏ p ∈ n.primeFactors, c p) ≤ B ^ K := by
    calc
      _ = ∏ p ∈ n.primeFactors.filter (fun p => p < K), B := by
        simp [c, Finset.prod_ite]
      _ = B ^ (n.primeFactors.filter (fun p => p < K)).card := by simp
      _ ≤ B ^ K := pow_le_pow_right₀ hB (by
        have hh := Finset.card_le_card (show n.primeFactors.filter (fun p => p < K) ⊆
            Finset.range K from fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
        simpa using hh)
  have hpower : (∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ ε) = (n : ℝ) ^ ε := by
    rw [Real.finsetProd_rpow _ _ (fun p hp => by positivity)]
    congr 1
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      exact_mod_cast (Nat.card_divisors hn)
    _ ≤ ∏ p ∈ n.primeFactors, c p * ((p : ℝ) ^ n.factorization p) ^ ε :=
      Finset.prod_le_prod₀ (fun p hp => by positivity)
        (fun p hp => hfactor p _ (Nat.prime_of_mem_primeFactors hp))
    _ = (∏ p ∈ n.primeFactors, c p) * (n : ℝ) ^ ε := by rw [Finset.prod_mul_distrib, hpower]
    _ ≤ B ^ K * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_right hprod (by positivity)

private theorem sum_abs_moebius_divisors_c0053cd7192a9 {N : ℕ} (hN : N ≠ 0) :
    ∑ e ∈ N.divisors, |(μ e : ℝ)| = 2 ^ ω N := by
  simp_rw [← Int.cast_abs, ArithmeticFunction.abs_moebius]
  simp only [Int.cast_ite, Int.cast_one, Int.cast_zero, ← sum_filter]
  rw [Nat.sum_divisors_filter_squarefree hN]
  simp only [sum_const, nsmul_eq_mul, mul_one, card_powerset]
  push_cast
  congr 1
  simp [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset,
    Nat.factors_eq]

private theorem two_pow_omega_le_c0053cd7192a9 {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → (2 : ℝ) ^ ω N ≤ C * (N : ℝ) ^ δ := by
  obtain ⟨C, hC, hb⟩ := card_divisors_le_rpow_c0053cd7192a9 (show 0 < δ / 2 by positivity)
  refine ⟨C, hC, fun N hN => ?_⟩
  have hcount : (2 : ℝ) ^ ω N ≤ (N.divisors.card : ℝ) := by
    rw [← sum_abs_moebius_divisors_c0053cd7192a9 (by omega)]
    calc
      ∑ e ∈ N.divisors, |(μ e : ℝ)| ≤ ∑ e ∈ N.divisors, (1 : ℝ) := by
        apply sum_le_sum
        intro e _
        rw [← Int.cast_abs]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := e)
      _ = _ := by simp
  refine hcount.trans ((hb N).trans ?_)
  apply mul_le_mul_of_nonneg_left _ hC.le
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)

private theorem lemma1_coprime_c0053cd7192a9 {N d : ℕ} (hN : 1 ≤ N) (hd : 0 < d) (hdN : d.Coprime N) :
    |(((Aset N).filter (fun n => d ∣ n * (N - n))).card : ℝ) -
        2 ^ ω d * (N.totient : ℝ) / d| ≤ 2 ^ ω d * 2 ^ ω N := by
  let rootsMod (N d : ℕ) : Finset ℕ :=
    (range d).filter (fun r => (d : ℤ) ∣ (r : ℤ) * ((N : ℤ) - r))
  have card_roots {N d : ℕ} (hd : 0 < d) (hdN : d.Coprime N) :
      (rootsMod N d).card = 2 ^ ω d := by
    have rc (d : ℕ) [NeZero d] :
        (rootsMod N d).card = Fintype.card {x : ZMod d // x * ((N : ZMod d) - x) = 0} := by
      rw [← Fintype.card_coe (rootsMod N d)]
      apply Fintype.card_congr
      refine { toFun := fun r => ⟨(r.val : ZMod d), ?_⟩
               invFun := fun x => ⟨x.val.val, ?_⟩
               left_inv := ?_
               right_inv := ?_ }
      · have hr := (mem_filter.mp r.property).2
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hr
        simpa using hr
      · simp only [rootsMod, mem_filter, mem_range]
        refine ⟨ZMod.val_lt _, ?_⟩
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa using x.property
      · intro r
        apply Subtype.ext
        exact ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp r.property).1)
      · intro x
        apply Subtype.ext
        exact ZMod.natCast_zmod_val _
    have cm {a b : ℕ} [NeZero a] [NeZero b] (hab : a.Coprime b) :
        Fintype.card {x : ZMod (a*b) // x * ((N : ZMod (a*b)) - x) = 0} =
          Fintype.card {x : ZMod a // x * ((N : ZMod a) - x) = 0} *
          Fintype.card {x : ZMod b // x * ((N : ZMod b) - x) = 0} := by
      rw [← Fintype.card_prod]
      apply Fintype.card_congr
      let E := ZMod.chineseRemainder hab
      refine (Equiv.subtypeEquiv E.toEquiv (p := fun x => x * ((N : ZMod (a*b)) - x) = 0)
        (q := fun x : ZMod a × ZMod b =>
          x.1 * ((N : ZMod a) - x.1) = 0 ∧ x.2 * ((N : ZMod b) - x.2) = 0) ?_).trans
          (Equiv.subtypeProdEquivProd (p := fun x : ZMod a => x * ((N : ZMod a) - x) = 0)
            (q := fun x : ZMod b => x * ((N : ZMod b) - x) = 0))
      intro x
      change x * ((N : ZMod (a*b)) - x) = 0 ↔
        (E x).1 * ((N : ZMod a) - (E x).1) = 0 ∧
        (E x).2 * ((N : ZMod b) - (E x).2) = 0
      have h := E.injective.eq_iff (a := x * ((N : ZMod (a*b)) - x)) (b := 0)
      simpa only [map_mul, map_sub, map_natCast, map_zero, Prod.ext_iff,
        Prod.fst_mul, Prod.snd_mul, Prod.fst_sub, Prod.snd_sub,
        Prod.fst_natCast, Prod.snd_natCast, Prod.fst_zero, Prod.snd_zero] using h.symm
    have pc {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) (hc : (p^k).Coprime N) :
        (rootsMod N (p^k)).card = 2 := by
      let : Fact p.Prime := ⟨hp⟩
      let : NeZero k := ⟨hk⟩
      let : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
      have hunit : IsUnit (N : ZMod (p^k)) := (ZMod.isUnit_iff_coprime N (p^k)).mpr hc.symm
      have hchar : ∀ x : ZMod (p^k), x * ((N : ZMod (p^k)) - x) = 0 ↔ x = 0 ∨ x = N := by
        intro x
        constructor
        · intro hx
          have hu : IsUnit x ∨ IsUnit ((N : ZMod (p^k)) - x) :=
            IsLocalRing.isUnit_or_isUnit_of_isUnit_add (by simpa using hunit)
          rcases hu with hu | hu
          · right
            exact (sub_eq_zero.mp (hu.mul_right_eq_zero.mp hx)).symm
          · left
            exact hu.mul_left_eq_zero.mp hx
        · rintro (rfl | rfl) <;> simp
      rw [rc]
      have hs : (univ.filter (fun x : ZMod (p^k) => x * ((N : ZMod (p^k)) - x) = 0)) =
          {0, (N : ZMod (p^k))} := by
        ext x
        simp only [mem_filter, mem_univ, true_and, hchar, mem_insert, mem_singleton]
      rw [Fintype.card_subtype, hs, card_pair (Ne.symm hunit.ne_zero)]
    induction d using Nat.recOnPrimeCoprime with
    | zero => omega
    | prime_pow p k hp =>
      cases k with
      | zero => simp [rootsMod]
      | succ k =>
        rw [pc hp (by omega) hdN, ArithmeticFunction.cardDistinctFactors_apply_prime_pow hp (by omega)]
        norm_num
    | coprime a b ha hb hab ia ib =>
      have hNs := Nat.coprime_mul_iff_left.mp hdN
      let : NeZero a := ⟨by omega⟩
      let : NeZero b := ⟨by omega⟩
      rw [rc (a*b), cm hab, ← rc a, ← rc b,
        ia (by omega) hNs.1, ib (by omega) hNs.2,
        ArithmeticFunction.cardDistinctFactors_mul hab, pow_add]
  have dvd_iff {N d n : ℕ} (hd : 0 < d) (hn : n ≤ N) :
      d ∣ n * (N - n) ↔ n % d ∈ rootsMod N d := by
    simp only [rootsMod, mem_filter, mem_range]
    rw [and_iff_right (Nat.mod_lt n hd)]
    have he : (n : ℤ) ≡ (n % d : ℕ) [ZMOD (d : ℤ)] := by
      exact_mod_cast (Nat.mod_modEq n d).symm
    have hh := he.mul (Int.ModEq.refl (N : ℤ) |>.sub he)
    simpa only [← Int.natCast_sub hn, ← Int.natCast_mul, Int.natCast_dvd_natCast] using hh.dvd_iff
  have card_prog_moeb (N d r : ℕ) :
      (((Aset N).filter (fun n => n % d = r)).card : ℝ) =
        ∑ e ∈ N.divisors, (μ e : ℝ) *
          (((Icc 1 (N / e)).filter (fun m => (e * m) % d = r)).card : ℝ) := by
    by_cases hN : N = 0
    · subst N; simp [Aset]
    have hc (e : ℕ) (he : e ∈ N.divisors) :
        ((Icc 1 (N / e)).filter (fun m => (e * m) % d = r)).card =
          ((Icc 1 N).filter (fun n => e ∣ n ∧ n % d = r)).card := by
      have he0 : 0 < e := Nat.pos_of_mem_divisors he
      apply card_bij (fun m _ => e * m)
      · intro m hm
        simp only [mem_filter, mem_Icc] at hm ⊢
        exact ⟨⟨by nlinarith [hm.1.1], by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le he0).mp hm.1.2⟩,
          dvd_mul_right e m, hm.2⟩
      · intro a ha b hb h
        exact Nat.eq_of_mul_eq_mul_left he0 h
      · intro n hn
        simp only [mem_filter, mem_Icc] at hn
        refine ⟨n / e, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, Nat.div_le_div_right hn.1.2⟩, ?_⟩, ?_⟩
        · have hmul := Nat.mul_div_cancel' hn.2.1
          nlinarith [hn.1.1]
        · simpa [Nat.mul_div_cancel' hn.2.1] using hn.2.2
        · exact Nat.mul_div_cancel' hn.2.1
    have hmu (n : ℕ) (hn : n ∈ Icc 1 N) :
        ∑ e ∈ N.divisors with e ∣ n, (μ e : ℝ) = if n.Coprime N then 1 else 0 := by
      have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
      have hset : N.divisors.filter (fun e => e ∣ n) = (n.gcd N).divisors := by
        ext e
        simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        have hg0 : n.gcd N ≠ 0 := Nat.gcd_ne_zero_left hn0
        tauto
      rw [hset]
      have hh := congrArg (fun f : ArithmeticFunction ℝ => f (n.gcd N))
        (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
      rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hh
      simpa only [ArithmeticFunction.intCoe_apply, Nat.Coprime] using hh
    have hc2 : (∑ e ∈ N.divisors, (μ e : ℝ) *
        (((Icc 1 (N / e)).filter (fun m => (e * m) % d = r)).card : ℝ)) =
        ∑ e ∈ N.divisors, (μ e : ℝ) *
        (((Icc 1 N).filter (fun n => e ∣ n ∧ n % d = r)).card : ℝ) := by
      exact sum_congr rfl (fun e he => by rw [hc e he])
    rw [hc2]
    simp_rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_filter, mul_sum]
    rw [sum_comm]
    change (∑ x ∈ Aset N, if x % d = r then (1 : ℝ) else 0) = _
    rw [Aset, sum_filter]
    apply sum_congr rfl
    intro n hn
    by_cases hr : n % d = r
    · simp only [hr, and_true, mul_ite, mul_one, mul_zero, ← sum_filter]
      exact (hmu n hn).symm
    · simp [hr]
  have card_mul_mod_eq {d e r : ℕ} (M : ℕ) (hd : 0 < d) (hed : e.Coprime d) (hr : r < d) :
      |(((Icc 1 M).filter (fun m => (e * m) % d = r)).card : ℝ) - (M : ℝ) / d| ≤ 1 := by
    let : NeZero d := ⟨hd.ne'⟩
    let u : ℕ := (((e : ZMod d)⁻¹ * r) - 1).val
    have hinv : (e : ZMod d) * (e : ZMod d)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one e hed
    have heq (n : ℕ) : (e * (n + 1)) % d = r ↔ n ≡ u [MOD d] := by
      rw [← Nat.mod_eq_of_lt hr, ← ZMod.natCast_eq_natCast_iff']
      rw [← ZMod.natCast_eq_natCast_iff, show (u : ZMod d) = (e : ZMod d)⁻¹ * r - 1 by
        exact ZMod.natCast_zmod_val _]
      push_cast
      constructor
      · intro h
        have hi := congrArg (fun x : ZMod d => (e : ZMod d)⁻¹ * x) h
        have hinv' : (e : ZMod d)⁻¹ * e = 1 := by simpa [mul_comm] using hinv
        rw [← mul_assoc, hinv', one_mul] at hi
        linear_combination hi
      · intro h
        rw [h]
        ring_nf
        rw [hinv]
        ring
    have hcard : ((Icc 1 M).filter (fun m => (e * m) % d = r)).card =
        Nat.count (fun n => n ≡ u [MOD d]) M := by
      rw [Nat.count_eq_card_filter_range]
      apply card_bij (fun n _ => n - 1)
      · intro n hn
        simp only [mem_filter, mem_Icc] at hn
        simp only [mem_filter, mem_range]
        exact ⟨by omega, (heq (n - 1)).mp (by simpa [Nat.sub_add_cancel hn.1.1] using hn.2)⟩
      · intro a ha b hb hab
        have ha := (mem_Icc.mp (mem_filter.mp ha).1).1
        have hb := (mem_Icc.mp (mem_filter.mp hb).1).1
        omega
      · intro n hn
        simp only [mem_filter, mem_range] at hn
        refine ⟨n + 1, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, (heq n).mpr hn.2⟩, by omega⟩
    rw [hcard, Nat.count_modEq_card M hd u]
    have hrem := Nat.mod_lt M hd
    have hdiv := Nat.mod_add_div M d
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have hremR : ((M % d : ℕ) : ℝ) < d := by exact_mod_cast hrem
    have heR : ((M % d : ℕ) : ℝ) + d * (M / d : ℕ) = M := by exact_mod_cast hdiv
    have hb0 : ((M / d : ℕ) : ℝ) ≤ (M : ℝ) / d := by
      apply (le_div_iff₀ hdR).mpr
      have := Nat.cast_nonneg (α := ℝ) (M % d)
      nlinarith
    have hb1 : (M : ℝ) / d < ((M / d : ℕ) : ℝ) + 1 := by
      apply (div_lt_iff₀ hdR).mpr
      nlinarith
    rw [abs_le]
    split_ifs <;> push_cast <;> constructor <;> linarith
  have sum_moeb_eq_tot (N : ℕ) :
      ∑ e ∈ N.divisors, (μ e : ℝ) * ((N / e : ℕ) : ℝ) = N.totient := by
    by_cases hN : N = 0
    · subst N; simp
    have hi := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
      (R := ℝ) (f := fun n => (n.totient : ℝ)) (g := fun n => (n : ℝ))).mp
      (fun n _ => by exact_mod_cast Nat.sum_totient n) N (Nat.pos_of_ne_zero hN)
    convert hi using 1
    exact (Nat.sum_divisorsAntidiagonal (fun i j => (μ i : ℝ) * (j : ℝ))).symm
  have sum_abs_moeb {N : ℕ} (hN : N ≠ 0) :
      ∑ e ∈ N.divisors, |(μ e : ℝ)| = 2 ^ ω N := by
    simp_rw [← Int.cast_abs, ArithmeticFunction.abs_moebius]
    simp only [Int.cast_ite, Int.cast_one, Int.cast_zero, ← sum_filter]
    rw [Nat.sum_divisors_filter_squarefree hN]
    simp only [sum_const, nsmul_eq_mul, mul_one, card_powerset]
    push_cast
    congr 1
    simp [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset,
      Nat.factors_eq]
  have card_prog_coprime {N d r : ℕ} (hN : 1 ≤ N) (hd : 0 < d) (hdN : d.Coprime N)
      (hr : r < d) :
      |(((Aset N).filter (fun n => n % d = r)).card : ℝ) - (N.totient : ℝ) / d| ≤ 2 ^ ω N := by
    rw [card_prog_moeb, ← sum_moeb_eq_tot, Finset.sum_div,
      ← Finset.sum_sub_distrib, ← sum_abs_moeb (by omega)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => ?_)
    have heN : e ∣ N := Nat.dvd_of_mem_divisors he
    have hed : e.Coprime d := (Nat.Coprime.coprime_dvd_left heN hdN.symm)
    have h1 := card_mul_mod_eq (N / e) hd hed hr
    rw [show (μ e : ℝ) * (((Icc 1 (N / e)).filter (fun m => (e * m) % d = r)).card : ℝ) -
        (μ e : ℝ) * ((N / e : ℕ) : ℝ) / d = (μ e : ℝ) *
        ((((Icc 1 (N / e)).filter (fun m => (e * m) % d = r)).card : ℝ) - ((N / e : ℕ) : ℝ) / d)
        by ring, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h1
  have hd0 : 0 < d := hd
  have hle : ∀ n ∈ Aset N, n ≤ N := fun n hn => (mem_Aset.mp hn).2.1
  set A' := (Aset N).filter (fun n => d ∣ n * (N - n)) with hA'
  have hmaps : ∀ n ∈ A', n % d ∈ rootsMod N d := by
    intro n hn
    rw [hA', mem_filter] at hn
    exact (dvd_iff hd0 (hle n hn.1)).1 hn.2
  have hcard : A'.card = ∑ r ∈ rootsMod N d, (A'.filter (fun n => n % d = r)).card :=
    card_eq_sum_card_fiberwise hmaps
  have hfib : ∀ r ∈ rootsMod N d,
      A'.filter (fun n => n % d = r) = (Aset N).filter (fun n => n % d = r) := by
    intro r hr
    ext n
    simp only [hA', mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, (dvd_iff hd0 (hle n h1)).2 (h3 ▸ hr)⟩, h3⟩
  have hroots : ((rootsMod N d).card : ℝ) = 2 ^ ω d := by
    rw [card_roots hd hdN]; push_cast; ring
  rw [hcard, Nat.cast_sum, ← hroots,
    show ((rootsMod N d).card : ℝ) * (N.totient : ℝ) / d =
      ∑ r ∈ rootsMod N d, (N.totient : ℝ) / d by rw [sum_const, nsmul_eq_mul]; ring,
    ← Finset.sum_sub_distrib,
    show ((rootsMod N d).card : ℝ) * 2 ^ ω N = ∑ r ∈ rootsMod N d, (2 : ℝ) ^ ω N by
      rw [sum_const, nsmul_eq_mul]]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_)
  rw [hfib r hr]
  have hrd : r < d := by
    have := (mem_filter.mp hr).1
    exact mem_range.mp this
  exact card_prog_coprime hN hd0 hdN hrd


attribute [local instance] Classical.propDecidable
open TogashiUchiyamaScale

/-- The elementary progression errors from pp. 61 and 63 remain
power-saving after summing against bounded sieve weights at any
fixed power level below N. -/
theorem brun_seed_remainders875_c0053cd7192a9 (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ (S : Finset ℕ) (w : ℕ → ℝ),
      (∀ d ∈ S, 1 ≤ d ∧ (d : ℝ) ≤ (N : ℝ) ^ (1 - ε) ∧
        d.Coprime N ∧ |w d| ≤ 1) →
      (∑ d ∈ S, |w d| *
        |(((TogashiUchiyamaSection5.Aset N).filter (fun n => d ∣ n * (N - n))).card : ℝ) -
          2 ^ ω d * (N.totient : ℝ) / d|) ≤ C * (N : ℝ) ^ (1 - ε / 2) := by
  classical
  let δ := ε / 4
  obtain ⟨B, hB, hbound⟩ := two_pow_omega_le_c0053cd7192a9 (show 0 < δ by dsimp [δ]; linarith)
  refine ⟨B ^ 2, by positivity, ?_⟩
  intro N hN S w hS
  let X := (N : ℝ) ^ (1 - ε)
  let Y := (N : ℝ) ^ δ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hX0 : 0 ≤ X := rpow_nonneg hN0 _
  have hY0 : 0 ≤ Y := rpow_nonneg hN0 _
  have hXN : X ≤ N := by
    simpa using (rpow_le_rpow_of_exponent_le hN1 (show 1 - ε ≤ 1 by linarith))
  have hsub : S ⊆ Icc 1 ⌊X⌋₊ := by
    intro d hd
    obtain ⟨hd1, hdX, _, _⟩ := hS d hd
    exact mem_Icc.mpr ⟨hd1, (Nat.le_floor_iff' (by omega : d ≠ 0)).mpr hdX⟩
  have hcard : (S.card : ℝ) ≤ X := calc
    _ ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast (show S.card ≤ ⌊X⌋₊ by
      simpa using Finset.card_le_card hsub)
    _ ≤ X := Nat.floor_le hX0
  have hK : 0 ≤ B ^ 2 * Y ^ 2 := by positivity
  calc
    _ ≤ ∑ _ ∈ S, B ^ 2 * Y ^ 2 := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hd1, hdX, hdN, hw⟩ := hS d hd
      have hD := (hbound d hd1).trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow (Nat.cast_nonneg d) (hdX.trans hXN) (by dsimp [δ]; linarith)) hB.le)
      have hR := lemma1_coprime_c0053cd7192a9 hN (by omega : 0 < d) hdN
      calc
        _ ≤ 2 ^ ω d * 2 ^ ω N := (mul_le_of_le_one_left (abs_nonneg _) hw).trans hR
        _ ≤ (B * Y) * (B * Y) := mul_le_mul hD (hbound N hN) (by positivity) (mul_nonneg hB.le hY0)
        _ = _ := by ring
    _ = S.card * (B ^ 2 * Y ^ 2) := by simp
    _ ≤ X * (B ^ 2 * Y ^ 2) := mul_le_mul_of_nonneg_right hcard hK
    _ = B ^ 2 * (N : ℝ) ^ (1 - ε / 2) := by
      have hY2 : Y ^ (2 : ℕ) = (N : ℝ) ^ (ε / 2) := by
        dsimp [Y, δ]
        rw [← rpow_mul_natCast hN0]
        congr 1
        push_cast
        ring
      rw [hY2]
      calc
        _ = B ^ 2 * ((N : ℝ) ^ (1 - ε) * (N : ℝ) ^ (ε / 2)) := by dsimp only [X]; ring
        _ = _ := by
          rw [← rpow_add (by linarith : 0 < (N : ℝ))]
          congr 2
          ring

/-- Every fixed power-saving progression error is negligible on the
main scale in the Brun estimate of Togashi and Uchiyama p. 63. -/
theorem brun_power_error_eventually_le875_c0053cd7192a9 {T δ η C : ℝ}
    (hT : 0 < T) (hδ : 0 < δ) (hη : 0 < η) (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, C * (N : ℝ) ^ (1 - δ) ≤ η * M T N := by
  let K := exp 1 * (1 + 1 / log 2)
  have hK : 0 < K := by
    dsimp [K]
    have : 0 < log (2 : ℝ) := log_pos (by norm_num)
    positivity
  have hηa : 0 < η * a T := mul_pos hη (a_pos hT)
  have ht := ((isLittleO_log_rpow_rpow_atTop 3 hδ).comp_tendsto tendsto_natCast_atTop_atTop).bound
    (div_pos hηa (mul_pos hC hK))
  have hlog := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [ht, hlog, eventually_ge_atTop (1 : ℕ)] with N ht hL hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  change 1 ≤ log (N : ℝ) at hL
  have hL0 : 0 < log (N : ℝ) := by linarith
  have hs : (log (N : ℝ)) ^ 3 ≤ (η * a T) / (C * K) * (N : ℝ) ^ δ := by
    simpa only [Function.comp_apply, rpow_ofNat, norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ log (N : ℝ) ^ 3),
      abs_of_nonneg (rpow_nonneg hN0.le _)] using ht
  have hp : (N : ℝ) ^ (1 - δ) * (N : ℝ) ^ δ = N := by rw [← rpow_add hN0, sub_add_cancel, rpow_one]
  have hm : C * K * (N : ℝ) ^ (1 - δ) * log N ^ 3 ≤ (η * a T) * N := calc
    _ ≤ C * K * (N : ℝ) ^ (1 - δ) * ((η * a T) / (C * K) * (N : ℝ) ^ δ) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (η * a T) * ((N : ℝ) ^ (1 - δ) * (N : ℝ) ^ δ) := by
      field_simp [hC.ne', hK.ne']
    _ = _ := by rw [hp]
  have hphi : (N : ℝ) ≤ K * N.totient * log N := S3Small.le_totient_mul_log hN hL
  have hmain : C * (N : ℝ) ^ (1 - δ) * log N ^ 2 ≤ (η * a T) * N.totient := by
    apply (mul_le_mul_iff_left₀ (mul_pos hK hL0)).mp
    calc
      _ = C * K * (N : ℝ) ^ (1 - δ) * log N ^ 3 := by ring
      _ ≤ (η * a T) * N := hm
      _ ≤ (η * a T) * (K * N.totient * log N) := mul_le_mul_of_nonneg_left hphi hηa.le
      _ = _ := by ring
  have he := (le_div_iff₀ (sq_pos_of_pos hL0)).mpr hmain
  calc
    _ ≤ (η * a T) * N.totient / log N ^ 2 := he
    _ ≤ _ := by
      simpa only [← mul_assoc, mul_div_assoc] using
        mul_le_mul_of_nonneg_left (M_lower hT N) hη.le

/-- The progression error for the signed Brun sum over subsets of
sifting primes. Products are distinct even if the original indexed
sequence has repeated values. -/
theorem brun_indexed_remainder875_c0053cd7192a9 (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p.Coprime N) →
      ∀ U : Finset (Finset ℕ), (∀ S ∈ U, S ⊆ P ∧ ((∏ p ∈ S, p : ℕ) : ℝ) ≤
        (N : ℝ) ^ (1 - δ)) →
      |(∑ S ∈ U, (-1 : ℝ) ^ S.card *
          (#{n ∈ TogashiUchiyamaSection5.Aset N | (∏ p ∈ S, p) ∣ n * (N - n)} : ℝ)) -
        (N.totient : ℝ) * (∑ S ∈ U, (-1 : ℝ) ^ S.card * ∏ p ∈ S, 2 / (p : ℝ))| ≤
        C * (N : ℝ) ^ (1 - δ / 2) := by
  classical
  obtain ⟨C, hC, herror⟩ := brun_seed_remainders875_c0053cd7192a9 δ hδ
  refine ⟨C, hC, ?_⟩
  intro N hN P hP U hU
  let e (S : Finset ℕ) := ∏ p ∈ S, p
  let R (d : ℕ) : ℝ :=
    (#{n ∈ TogashiUchiyamaSection5.Aset N | d ∣ n * (N - n)} : ℝ) -
      2 ^ ω d * (N.totient : ℝ) / d
  have hprime (S : Finset ℕ) (hS : S ∈ U) (p : ℕ) (hp : p ∈ S) : p.Prime :=
    (hP p ((hU S hS).1 hp)).1
  have hinj : Set.InjOn e U := by
    intro S hS T hT he
    have hS' : (e S).primeFactors = S := Nat.primeFactors_prod (hprime S hS)
    have hT' : (e T).primeFactors = T := Nat.primeFactors_prod (hprime T hT)
    rw [← hS', ← hT', he]
  have hbound := herror N hN (U.image e) (fun _ => 1) (by
    intro d hd
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hd
    refine ⟨?_, (hU S hS).2, ?_,
      by norm_num⟩
    · exact prod_pos (fun p hp => (hprime S hS p hp).pos)
    · exact Nat.coprime_prod_left_iff.mpr (fun p hp => (hP p ((hU S hS).1 hp)).2))
  have hsum : (∑ S ∈ U, |R (e S)|) ≤ C * (N : ℝ) ^ (1 - δ / 2) := by
    rw [← sum_image (f := fun d : ℕ => |R d|) hinj]
    simpa only [R, abs_one, one_mul] using hbound
  rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun S hS => ?_).trans hsum)
  have hmain : (∏ p ∈ S, (2 : ℝ) / p) = 2 ^ ω (e S) / (e S : ℝ) := by
    rw [prod_div_distrib, prod_const, ← Nat.cast_prod]
    change _ / (e S : ℝ) = 2 ^ (e S).primeFactors.card / (e S : ℝ)
    rw [show (e S).primeFactors = S from Nat.primeFactors_prod (hprime S hS)]
  rw [hmain]
  change |(-1 : ℝ) ^ S.card * _ - (N.totient : ℝ) * ((-1 : ℝ) ^ S.card * _)| ≤ |R (e S)|
  rw [show (N.totient : ℝ) * ((-1 : ℝ) ^ S.card * (2 ^ ω (e S) / (e S : ℝ))) =
      (-1 : ℝ) ^ S.card * (2 ^ ω (e S) * (N.totient : ℝ) / (e S : ℝ)) by ring,
    ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- The truncated divisor sums give a lower bound with odd caps and
an upper bound with even caps for the actual indexed P0072 sequence.
The progression remainder is uniform as soon as the divisors have a
fixed power saving in their support. -/
theorem brun_indexed_count875_c0053cd7192a9 (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ (P J : Finset ℕ) (c : ℕ → ℕ) (r : ℕ),
      (∀ p ∈ P, p.Prime ∧ p.Coprime N) →
      (∀ S ⊆ P, (∀ j ∈ J, (S.filter (c j < ·)).card ≤ r + 2 * j) →
        ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 - δ)) →
      let A := TogashiUchiyamaSection5.Aset N
      let F (i : ℕ) := i * (N - i)
      let U := P.powerset.filter (fun S => ∀ j ∈ J, (S.filter (c j < ·)).card ≤ r + 2 * j);
      -(C * (N : ℝ) ^ (1 - δ / 2)) ≤ (-1 : ℝ) ^ r *
        ((N.totient : ℝ) * (∑ S ∈ U, (-1 : ℝ) ^ S.card * ∏ p ∈ S, 2 / (p : ℝ)) -
          (#{i ∈ A | ∀ p ∈ P, ¬ p ∣ F i} : ℝ)) := by
  obtain ⟨C, hC, herr⟩ := brun_indexed_remainder875_c0053cd7192a9 δ hδ
  refine ⟨C, hC, ?_⟩
  intro N hN P J c r hP hlevel
  dsimp only
  let A := TogashiUchiyamaSection5.Aset N
  let F (i : ℕ) := i * (N - i)
  let U := P.powerset.filter (fun S => ∀ j ∈ J, (S.filter (c j < ·)).card ≤ r + 2 * j)
  let X : ℝ := (N.totient : ℝ) * (∑ S ∈ U, (-1 : ℝ) ^ S.card * ∏ p ∈ S, 2 / (p : ℝ))
  let W : ℝ := ∑ S ∈ U, (-1 : ℝ) ^ S.card * (#{i ∈ A | (∏ p ∈ S, p) ∣ F i} : ℝ)
  let Y : ℝ := (#{i ∈ A | ∀ p ∈ P, ¬ p ∣ F i} : ℝ)
  have hU (S : Finset ℕ) (hS : S ∈ U) :
      S ⊆ P ∧ ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 - δ) := by
    have hp := mem_powerset.mp (mem_filter.mp hS).1
    exact ⟨hp, hlevel S hp (mem_filter.mp hS).2⟩
  have hb : |W - X| ≤ C * (N : ℝ) ^ (1 - δ / 2) := herr N hN P hP U hU
  have hs : 0 ≤ (-1 : ℝ) ^ r * (W - Y) :=
    brun_nested_count875_c0053cd7192a9 A P J F c (fun p hp => (hP p hp).1) r
  have hr : |(-1 : ℝ) ^ r * (X - W)| ≤ C * (N : ℝ) ^ (1 - δ / 2) := by
    simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_sub_comm X W] using hb
  change _ ≤ (-1 : ℝ) ^ r * (X - Y)
  rw [show X - Y = (X - W) + (W - Y) by ring, mul_add]
  exact (abs_le.mp hr).1.trans (le_add_of_nonneg_right hs)

/-- The nested Brun relative error has the factorial majorant of p. 63
when the large-prime prefixes follow the geometric log cutoffs and
their lower endpoints exceed the uniform prime band threshold. -/
theorem brun_geometric_dev875_c0053cd7192a9 {h K : ℝ} (hh : 1 < h) (hK : h ^ 2 < K) :
    ∃ Y : ℝ, 2 < Y ∧ ∀ (z : ℝ) (r n : ℕ) (P : ℕ → Finset ℕ),
      1 < z → Monotone P → (∀ j ∈ range (n + 1), Y ≤ z ^ (h⁻¹ ^ (j + 1))) →
      (∀ j ∈ range (n + 1), ∀ p ∈ P j,
        p.Prime ∧ 2 < p ∧ z ^ (h⁻¹ ^ (j + 1)) ≤ (p : ℝ) ∧ (p : ℝ) < z) →
      |wMain (P n) (fun S =>
        if ∀ j ∈ range (n + 1), (S ∩ P j).card ≤ r + 2 * j then (-1 : ℝ) ^ S.card else 0)
        (fun p => if 2 < p then 2 / (p : ℝ) else 0) /
        (∏ p ∈ P n, (1 - 2 / (p : ℝ))) - 1| ≤
      ∑ j ∈ range (n + 1), K ^ (j + 1) * (((j : ℝ) + 1) * log K) ^ (r + 2 * j + 1) /
        ((r + 2 * j + 1).factorial : ℝ) := by
  obtain ⟨Y, hY, hband⟩ := brun_prime_band875 hh hK
  refine ⟨Y, hY, ?_⟩
  intro z r n P hz hP hlarge hmembers
  let x (p : ℕ) : ℝ := if 2 < p then 2 / (p : ℝ) else 0
  have hx0 (p : ℕ) : 0 ≤ x p := by
    by_cases hp : 2 < p <;> simp [x, hp, div_nonneg]
  have hx1 (p : ℕ) : x p < 1 := by
    by_cases hp : 2 < p
    · have hp' : (2 : ℝ) < p := by exact_mod_cast hp
      simpa only [x, ite_eq_left hp] using (div_lt_one (by linarith : (0 : ℝ) < p)).mpr hp'
    · simp [x, hp]
  have hx (j : ℕ) (hj : j ∈ range (n + 1)) (p : ℕ) (hp : p ∈ P j) : x p = 2 / (p : ℝ) :=
    ite_eq_left (hmembers j hj p hp).2.1
  have hV (j : ℕ) (hj : j ∈ range (n + 1)) :
      (∏ p ∈ P j, (1 - x p)) = ∏ p ∈ P j, (1 - 2 / (p : ℝ)) :=
    prod_congr rfl fun p hp => by rw [hx j hj p hp]
  have hrel := brun_nested_main875_c0053cd7192a9 x hx0 hx1 P hP r n
  rw [hV n (mem_range.mpr (by omega))] at hrel
  apply hrel.trans
  apply sum_le_sum
  intro j hj
  let k := r + 2 * j + 1
  have hh0 : 0 < h := lt_trans zero_lt_one hh
  have hq : h⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ hh).le
  have hb : z ^ (h⁻¹ ^ (j + 1)) ≤ z := by
    simpa only [rpow_one] using
      rpow_le_rpow_of_exponent_le hz.le (pow_le_one₀ (inv_nonneg.mpr hh0.le) hq)
  have hr : log z ≤ h ^ (j + 1) * log (z ^ (h⁻¹ ^ (j + 1))) := by
    rw [log_rpow (lt_trans zero_lt_one hz), inv_pow, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hh0.ne'), one_mul]
  obtain ⟨hprod, hmass⟩ := hband (z ^ (h⁻¹ ^ (j + 1))) z (j + 1)
    (hlarge j hj) hb (by omega) hr (P j) (hmembers j hj)
  have hlogK : 0 ≤ log K := log_nonneg (by nlinarith [sq_nonneg (h - 1)])
  have hmassx : (∑ p ∈ P j, x p) ≤ ((j : ℝ) + 1) * log K := by
    rw [sum_congr rfl (hx j hj)]
    simpa using hmass
  have hVpos : 0 < ∏ p ∈ P j, (1 - x p) :=
    prod_pos fun p _ => sub_pos.mpr (hx1 p)
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have he : esymm x (P j) k ≤ (∑ p ∈ P j, x p) ^ k / (k.factorial : ℝ) :=
    (le_div_iff₀ hf).mpr (by
      rw [mul_comm]
      exact factorial_mul_esymm_le x hx0 (P j) k)
  calc
    _ = esymm x (P j) k * (∏ p ∈ P j, (1 - x p))⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ (((j : ℝ) + 1) * log K) ^ k / (k.factorial : ℝ) * K ^ (j + 1) := by
      refine mul_le_mul ?_ ?_ (inv_nonneg.mpr hVpos.le) (by positivity)
      · exact he.trans (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (sum_nonneg fun p _ => hx0 p) hmassx k) hf.le)
      · simpa only [hV j hj, prod_inv_distrib] using hprod
    _ = _ := by dsimp [k]; ring

set_option maxHeartbeats 1300000 in
/-- Any supported Brun cap family with a relative main bound yields
the corresponding one-sided count for the exact paper cutoff. -/
theorem brun_count_of_supported875_c0053cd7192a9 {T u δ R η : ℝ} (r : ℕ)
    (hT : 0 < T) (hu : 0 < u) (hδ : 0 < δ) (hη : 0 < η)
    (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T)
    (hWeights : ∀ᶠ N : ℕ in atTop, ∃ (J : Finset ℕ) (c : ℕ → ℕ),
      let Q := (TogashiUchiyamaConvex.oddPr ⌊(N : ℝ) ^ (1 / u)⌋₊).filter (fun p => ¬ p ∣ N)
      let A (S : Finset ℕ) := ∀ j ∈ J, (S.filter (c j < ·)).card ≤ r + 2 * j
      let U := Q.powerset.filter A
      (∀ S ⊆ Q, A S → ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 - δ)) ∧
      |(∑ S ∈ U, (-1 : ℝ) ^ S.card * ∏ p ∈ S, 2 / (p : ℝ)) /
        (∏ p ∈ Q, (1 - 2 / (p : ℝ))) - 1| ≤ R) :
    ∀ᶠ N : ℕ in atTop, Even N →
      -(η * M T N) ≤ (-1 : ℝ) ^ r *
        ((1 + (-1 : ℝ) ^ r * R) * u ^ 2 * M T N -
          (#{i ∈ TogashiUchiyamaSection5.Aset N |
            ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ (1 / u) →
              ¬ p ∣ i * (N - i)} : ℝ)) := by
  let z (N : ℕ) : ℝ := (⌊(N : ℝ) ^ (1 / u)⌋₊ : ℝ) + 1
  let Q (N : ℕ) := (TogashiUchiyamaConvex.oddPr ⌊(N : ℝ) ^ (1 / u)⌋₊).filter (fun p => ¬ p ∣ N)
  let V (N : ℕ) := ∏ p ∈ Q N, (1 - 2 / (p : ℝ))
  let s := (-1 : ℝ) ^ r
  obtain ⟨C, hC, hcount⟩ := brun_indexed_count875_c0053cd7192a9 δ hδ
  have hpower := brun_power_error_eventually_le875_c0053cd7192a9 hT (show 0 < δ / 2 by positivity)
    (show 0 < η / 2 by positivity) hC
  have hVol : Tendsto (fun N : ℕ => V N * (N.totient : ℝ) / M T N) atTop (𝓝 (u ^ 2)) :=
    brun_seed_scaled_volume_limit875 hT hu hTpaper
  have hconst : Tendsto (fun _ : ℕ => u ^ 2) atTop (𝓝 (u ^ 2)) :=
    tendsto_const_nhds
  have hlim : Tendsto (fun N : ℕ => s * (1 + s * R) * (V N * (N.totient : ℝ) / M T N - u ^ 2))
      atTop (𝓝 0) := by
    simpa only [sub_self, mul_zero] using (hVol.sub hconst).const_mul (s * (1 + s * R))
  filter_upwards [hWeights, hpower,
    hlim.eventually (eventually_lt_nhds (show (0 : ℝ) < η / 2 by positivity)),
    eventually_ge_atTop (2 : ℕ)] with N hWeightsN hErr hvol hN hEven
  obtain ⟨J, c, hsup, hrel⟩ := hWeightsN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hQ (p : ℕ) (hp : p ∈ Q N) :
      p.Prime ∧ 2 < p ∧ (p : ℝ) < z N ∧ ¬ p ∣ N := by
    simp only [Q, TogashiUchiyamaConvex.oddPr, mem_filter, mem_range] at hp
    have hcut : (p : ℝ) < z N := by dsimp [z]; exact_mod_cast hp.1.1
    exact ⟨hp.1.2.1, hp.1.2.2, hcut, hp.2⟩
  let A (S : Finset ℕ) := ∀ j ∈ J, (S.filter (c j < ·)).card ≤ r + 2 * j
  let U := (Q N).powerset.filter A
  let W := ∑ S ∈ U, (-1 : ℝ) ^ S.card * ∏ p ∈ S, 2 / (p : ℝ)
  let Ycount : ℝ :=
    (#{i ∈ TogashiUchiyamaSection5.Aset N | ∀ p ∈ Q N, ¬ p ∣ i * (N - i)} : ℝ)
  have hvpos : 0 < V N := by
    apply prod_pos
    intro p hp
    have hp2 : (2 : ℝ) < p := by exact_mod_cast (hQ p hp).2.1
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr hp2)
  have hphi : 0 ≤ (N.totient : ℝ) := Nat.cast_nonneg _
  have hmain : 0 ≤ s * ((1 + s * R) * (V N * (N.totient : ℝ)) - (N.totient : ℝ) * W) := by
    have hl : 1 - R ≤ W / V N := by linarith [(abs_le.mp hrel).1]
    have hu' : W / V N ≤ 1 + R := by linarith [(abs_le.mp hrel).2]
    rcases Nat.even_or_odd r with he | ho
    · simp only [s, he.neg_one_pow, one_mul]
      have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hvpos).mp hu') hphi
      nlinarith only [h]
    · simp only [s, ho.neg_one_pow, neg_one_mul, neg_nonneg]
      have h := mul_le_mul_of_nonneg_right ((le_div_iff₀ hvpos).mp hl) hphi
      nlinarith only [h]
  have hcount' : -(C * (N : ℝ) ^ (1 - δ / 2)) ≤ s * ((N.totient : ℝ) * W - Ycount) :=
    hcount N (by omega) (Q N) J c r
      (fun p hp => ⟨(hQ p hp).1, (hQ p hp).1.coprime_iff_not_dvd.mpr (hQ p hp).2.2.2⟩) hsup
  have hM : 0 < M T N := by
    have hL0 := log_pos hN1
    have ha := a_pos hT
    have hφ : (0 : ℝ) < N.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0 < N by omega)
    exact (by positivity : 0 < a T * (N.totient : ℝ) / log N ^ 2).trans_le (M_lower hT N)
  have habsorb := (div_lt_iff₀ hM).mp
    (show (s * (1 + s * R) * (V N * (N.totient : ℝ) - u ^ 2 * M T N)) / M T N < η / 2 by
      convert hvol using 1
      field_simp [hM.ne'])
  have hcountEq : Ycount = (#{i ∈ TogashiUchiyamaSection5.Aset N |
      ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ (1 / u) → ¬ p ∣ i * (N - i)} : ℝ) := by
    apply congrArg (fun S : Finset ℕ => (S.card : ℝ))
    apply filter_congr
    intro i hi
    have hnot (p : ℕ) (hp : p.Prime) (hdiv : p ∣ i * (N - i)) : ¬ p ∣ N := by
      intro hpN
      have hi' := TogashiUchiyamaSection5.mem_Aset.mp hi
      have hpi : p ∣ i := (hp.dvd_mul.mp hdiv).elim id (fun h =>
        by simpa [Nat.sub_sub_self hi'.2.1] using Nat.dvd_sub hpN h)
      exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpi hpN hi'.2.2
    constructor
    · intro hi p hp hz' hd
      have hpN := hnot p hp hd
      have hp2 : 2 < p := by
        have := hp.two_le
        by_contra! h
        have he : p = 2 := by omega
        subst p
        exact hpN (even_iff_two_dvd.mp hEven)
      refine hi p ?_ hd
      simp only [Q, TogashiUchiyamaConvex.oddPr, mem_filter, mem_range, Nat.lt_succ_iff]
      exact ⟨⟨Nat.le_floor hz', hp, hp2⟩, hpN⟩
    · intro hi p hp
      obtain ⟨hp', _, hpz, _⟩ := hQ p hp
      have hpZ := (show p < ⌊(N : ℝ) ^ (1 / u)⌋₊ + 1 by dsimp [z] at hpz; exact_mod_cast hpz)
      have hpN := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hpZ)).trans (Nat.floor_le (rpow_nonneg hN0.le _))
      exact hi p hp' hpN
  rw [← hcountEq]
  change -(η * M T N) ≤ s * ((1 + s * R) * u ^ 2 * M T N - Ycount)
  nlinarith only [hmain, hcount', hErr, habsorb]

set_option maxHeartbeats 2500000 in
/-- The geometric Brun truncation on the P0072 product sequence gives
an eventual one-sided normalized bound with the scalar error series.
Odd starting cap gives the lower bound and even cap the upper bound. -/
theorem brun_geometric_counts875_c0053cd7192a9 {T u h K R : ℝ} (r : ℕ)
    (hT : 0 < T) (hu : 0 < u) (hh : 1 < h) (hK : h ^ 2 < K)
    (hlevel : (r : ℝ) + 2 / (h - 1) < u)
    (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T)
    (hseries : ∀ n : ℕ, (∑ j ∈ range (n + 1),
      K ^ (j + 1) * (((j : ℝ) + 1) * log K) ^ (r + 2 * j + 1) /
        ((r + 2 * j + 1).factorial : ℝ)) ≤ R)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, Even N →
      -(η * M T N) ≤ (-1 : ℝ) ^ r *
        ((1 + (-1 : ℝ) ^ r * R) * u ^ 2 * M T N -
          (#{i ∈ TogashiUchiyamaSection5.Aset N |
            ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ (1 / u) →
              ¬ p ∣ i * (N - i)} : ℝ)) := by
  let L := (r : ℝ) + 2 / (h - 1)
  let z (N : ℕ) : ℝ := (⌊(N : ℝ) ^ (1 / u)⌋₊ : ℝ) + 1
  let Q (N : ℕ) := (TogashiUchiyamaConvex.oddPr ⌊(N : ℝ) ^ (1 / u)⌋₊).filter (fun p => ¬ p ∣ N)
  have hL : 0 < L := by
    dsimp [L]
    have : 0 < h - 1 := by linarith
    positivity
  obtain ⟨θ, hθu, hθL⟩ := exists_between (one_div_lt_one_div_of_lt hL hlevel)
  have hθ : 0 < θ := (one_div_pos.mpr hu).trans hθu
  have hθL' : θ * L < 1 := (lt_div_iff₀ hL).mp hθL
  let δ := (1 - θ * L) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨Y, hY, hdev⟩ := brun_geometric_dev875_c0053cd7192a9 hh hK
  let B : ℝ := ∏ p ∈ Nat.primesLE ⌈Y ^ h⌉₊, (p : ℝ)
  have hB : 0 ≤ B := prod_nonneg fun _ _ => Nat.cast_nonneg _
  have hinv : 0 < h⁻¹ := inv_pos.mpr (by linarith)
  have hzlow (N : ℕ) : (N : ℝ) ^ (1 / u) < z N := Nat.lt_floor_add_one _
  have hzlarge : ∀ᶠ N : ℕ in atTop, Y ≤ z N ^ h⁻¹ := by
    have H := (tendsto_rpow_atTop (mul_pos (one_div_pos.mpr hu) hinv)).comp tendsto_natCast_atTop_atTop
    filter_upwards [H.eventually_ge_atTop Y] with N hN
    change Y ≤ (N : ℝ) ^ (1 / u * h⁻¹) at hN
    rw [rpow_mul (Nat.cast_nonneg N)] at hN
    exact hN.trans (rpow_le_rpow (rpow_nonneg (Nat.cast_nonneg N) _) (hzlow N).le hinv.le)
  have hzupper : ∀ᶠ N : ℕ in atTop, z N ≤ (N : ℝ) ^ θ := by
    have H := (tendsto_rpow_atTop (sub_pos.mpr hθu)).comp tendsto_natCast_atTop_atTop
    filter_upwards [H.eventually_ge_atTop 2, eventually_ge_atTop (1 : ℕ)] with N hN hN1
    have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hN0 : (0 : ℝ) < N := by linarith
    have hpow : 1 ≤ (N : ℝ) ^ (1 / u) := one_le_rpow hN1' (one_div_pos.mpr hu).le
    calc
      _ ≤ 2 * (N : ℝ) ^ (1 / u) := by
        dsimp [z]
        linarith [Nat.floor_le (rpow_nonneg hN0.le (1 / u))]
      _ ≤ (N : ℝ) ^ (θ - 1 / u) * (N : ℝ) ^ (1 / u) :=
        mul_le_mul_of_nonneg_right hN (rpow_nonneg hN0.le _)
      _ = _ := by rw [← rpow_add hN0, sub_add_cancel]
  have hBupper := ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop B

  have hWeights : ∀ᶠ N : ℕ in atTop, ∃ (J : Finset ℕ) (c : ℕ → ℕ),
      let A (S : Finset ℕ) := ∀ j ∈ J, (S.filter (c j < ·)).card ≤ r + 2 * j
      let U := (Q N).powerset.filter A
      (∀ S ⊆ Q N, A S → ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 - δ)) ∧
      |(∑ S ∈ U, (-1 : ℝ) ^ S.card * ∏ p ∈ S, 2 / (p : ℝ)) /
        (∏ p ∈ Q N, (1 - 2 / (p : ℝ))) - 1| ≤ R := by
    filter_upwards [hzlarge, hzupper, hBupper, eventually_ge_atTop (2 : ℕ)]
      with N hYz hzN hBN hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hz1 : 1 < z N :=
      (one_le_rpow hN1.le (one_div_pos.mpr hu).le).trans_lt (hzlow N)
    obtain ⟨n, hlarge, hlast⟩ := brun_terminal_cutoff875_c0053cd7192a9 hz1 hh (by linarith) hYz
    let t (j : ℕ) := z N ^ (h⁻¹ ^ (j + 1))
    let P (j : ℕ) := (Q N).filter (fun p : ℕ => t j ≤ (p : ℝ))
    let c (j : ℕ) := ⌈t j⌉₊ - 1
    let J := range (n + 1)
    have hmon : Monotone P := by
      intro i j hij
      have hpow : h⁻¹ ^ (j + 1) ≤ h⁻¹ ^ (i + 1) := by
        rw [show j + 1 = (i + 1) + (j - i) by omega, pow_add]
        exact mul_le_of_le_one_right (pow_nonneg hinv.le _) (pow_le_one₀ hinv.le (inv_lt_one_of_one_lt₀ hh).le)
      intro p hp
      exact mem_filter.mpr ⟨(mem_filter.mp hp).1,
        (rpow_le_rpow_of_exponent_le hz1.le hpow).trans (mem_filter.mp hp).2⟩
    have hQ (p : ℕ) (hp : p ∈ Q N) :
        p.Prime ∧ 2 < p ∧ (p : ℝ) < z N ∧ ¬ p ∣ N := by
      simp only [Q, TogashiUchiyamaConvex.oddPr, mem_filter, mem_range] at hp
      have hcut : (p : ℝ) < z N := by dsimp [z]; exact_mod_cast hp.1.1
      exact ⟨hp.1.2.1, hp.1.2.2, hcut, hp.2⟩
    have hce (j : ℕ) (hj : j ∈ J) (p : ℕ) : c j < p ↔ t j ≤ (p : ℝ) := by
      have ht := hlarge j (by have := mem_range.mp hj; omega)
      have hceil : 0 < ⌈t j⌉₊ := Nat.ceil_pos.mpr (show 0 < t j by linarith)
      exact (show c j < p ↔ ⌈t j⌉₊ ≤ p by dsimp [c]; omega).trans Nat.ceil_le
    have hm (j : ℕ) (hj : j ∈ J) (p : ℕ) (hp : p ∈ P j) :
        p.Prime ∧ 2 < p ∧ t j ≤ (p : ℝ) ∧ (p : ℝ) < z N := by
      obtain ⟨hpQ, hpt⟩ := mem_filter.mp hp
      obtain ⟨hp', hp2, hpz, _⟩ := hQ p hpQ
      exact ⟨hp', hp2, hpt, hpz⟩
    have hsup (S : Finset ℕ) (hSQ : S ⊆ Q N)
        (hC : ∀ j ∈ J, (S.filter (c j < ·)).card ≤ r + 2 * j) :
        ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 - δ) := by
      have hs := brun_small_support875_c0053cd7192a9 hz1 hh (show 1 < Y by linarith) S r n hlast
        (fun p hp => ⟨(hQ p (hSQ hp)).1, (hQ p (hSQ hp)).2.2.1.le⟩)
        (fun j hj => by
          rw [filter_congr (fun p _ => (hce j hj p).symm)]
          exact hC j hj)
      calc
        _ ≤ B * z N ^ L := hs
        _ ≤ (N : ℝ) ^ δ * ((N : ℝ) ^ θ) ^ L :=
          mul_le_mul hBN (rpow_le_rpow (by linarith) hzN hL.le) (rpow_nonneg (by linarith) _)
            (rpow_nonneg hN0.le _)
        _ = _ := by
          rw [← rpow_mul hN0.le, ← rpow_add hN0]
          congr 1
          dsimp [δ]
          ring
    let A (S : Finset ℕ) := ∀ j ∈ J, (S.filter (c j < ·)).card ≤ r + 2 * j
    let U := (Q N).powerset.filter A
    let X (p : ℕ) : ℝ := if 2 < p then 2 / (p : ℝ) else 0
    let W := ∑ S ∈ U, (-1 : ℝ) ^ S.card * ∏ p ∈ S, 2 / (p : ℝ)
    have hXp (p : ℕ) (hp : p ∈ Q N) : X p = 2 / (p : ℝ) := ite_eq_left (hQ p hp).2.1
    have hX0 (p : ℕ) : 0 ≤ X p := by by_cases hp : 2 < p <;> simp [X, hp, div_nonneg]
    have hX1 (p : ℕ) : X p < 1 := by
      by_cases hp : 2 < p
      · have hp' : (2 : ℝ) < p := by exact_mod_cast hp
        simpa only [X, ite_eq_left hp] using (div_lt_one (by linarith : (0 : ℝ) < p)).mpr hp'
      · simp [X, hp]
    have hPW : wMain (Q N) (fun S => if
        (∀ j ∈ J, ((S ∩ P n) ∩ P j).card ≤ r + 2 * j) then (-1 : ℝ) ^ S.card else 0) X = W := by
      simp only [wMain, W, U, sum_filter]
      apply sum_congr rfl
      intro S hS
      have hsub := mem_powerset.mp hS
      have hcap : (∀ j ∈ J, ((S ∩ P n) ∩ P j).card ≤ r + 2 * j) ↔ A S := by
        apply forall_congr'
        intro j
        apply forall_congr'
        intro hj
        have hPj : P j ⊆ P n := hmon (by have := mem_range.mp hj; omega)
        rw [inter_assoc, inter_eq_right.mpr hPj]
        have hf : S ∩ P j = S.filter (c j < ·) := by
          ext p
          simp only [P, mem_inter, mem_filter, hce j hj p]
          exact ⟨fun hp => ⟨hp.1, hp.2.2⟩, fun hp => ⟨hp.1, hsub hp.1, hp.2⟩⟩
        rw [hf]
      simp only [hcap, ite_mul, zero_mul]
      rw [prod_congr rfl (fun p hp => hXp p (hsub hp))]
    have hVQ : (∏ p ∈ Q N, (1 - X p)) = ∏ p ∈ Q N, (1 - 2 / (p : ℝ)) := prod_congr rfl fun p hp => by rw [hXp p hp]
    have hPsub : P n ⊆ Q N := filter_subset _ _
    have hfull := brun_full_relative875_c0053cd7192a9 X hX0 hX1 hPsub
      (fun S => ∀ j ∈ J, (S ∩ P j).card ≤ r + 2 * j)
    rw [hPW, hVQ] at hfull
    have hdev' := (hdev (z N) r n P hz1 hmon
      (fun j hj => hlarge j (by have := mem_range.mp hj; omega)) hm).trans (hseries n)
    have hPn : (∏ p ∈ P n, (1 - X p)) = ∏ p ∈ P n, (1 - 2 / (p : ℝ)) :=
      prod_congr rfl fun p hp => by rw [hXp p (hPsub hp)]
    rw [hPn] at hfull
    have hwEq :
        (fun S : Finset ℕ => if ∀ j ∈ J, (S ∩ P j).card ≤ r + 2 * j then (-1 : ℝ) ^ S.card else 0) =
        (fun S : Finset ℕ => @ite ℝ (∀ j ∈ range (n + 1), (S ∩ P j).card ≤ r + 2 * j)
          (Classical.propDecidable _) ((-1 : ℝ) ^ S.card) 0) := by
      funext S
      split_ifs <;> rfl
    rw [hwEq] at hfull
    have hrel : |W / (∏ p ∈ Q N, (1 - 2 / (p : ℝ))) - 1| ≤ R := by
      rw [hfull]
      exact hdev'
    exact ⟨J, c, hsup, hrel⟩
  exact brun_count_of_supported875_c0053cd7192a9 r hT hu hδ hη hTpaper hWeights

/-- Strict rounded mass and product margins permit an increase in
the geometric ratio, giving a strict power saving in the level. -/
private theorem brun_rounded_parameters875_c0053cd7192a9 {b lam τ : ℝ} (hb : 1 < b)
    (hlam : b ^ 2 < lam) (hτ : 2 * log b < τ) :
    ∃ h K : ℝ, b < h ∧ h ^ 2 < K ∧ K < lam ∧ log K < τ := by
  have hb0 : 0 < b := by linarith
  have hτ' : b ^ 2 < exp τ := by
    rw [← log_lt_log_iff (pow_pos hb0 2) (exp_pos τ), log_pow, log_exp]
    exact_mod_cast hτ
  obtain ⟨K, hK, hKU⟩ := exists_between (lt_min hlam hτ')
  have hK0 : 0 < K := (sq_pos_of_pos hb0).trans hK
  have hs : b < sqrt K := (lt_sqrt hb0.le).mpr hK
  obtain ⟨h, hh, hhK⟩ := exists_between hs
  refine ⟨h, K, hh, ?_, hKU.trans_le (min_le_left _ _), ?_⟩
  · have hh0 : 0 ≤ h := by linarith
    nlinarith [sq_sqrt hK0.le, mul_pos (sub_pos.mpr hhK) (show 0 < sqrt K + h by positivity)]
  · rw [← log_exp τ]
    exact log_lt_log hK0 (hKU.trans_le (min_le_right _ _))


private theorem log_9_7_bound_c0053cd7192a9 : 2 * log (9 / 7 : ℝ) < (5027 / 10000 : ℝ) := by
  have h := log_div_le_sum_range_add (x := (1 / 8 : ℝ)) (by norm_num) (by norm_num) 3
  norm_num [sum_range_succ] at h ⊢
  linarith

private theorem log_5_4_bound_c0053cd7192a9 : 2 * log (5 / 4 : ℝ) < (4463 / 10000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (-(1 / 4) : ℝ)) (by norm_num) 10
  rw [abs_le] at h
  simp only [sum_range_succ, sum_range_zero] at h
  norm_num at h
  have e : (1 : ℝ) + 1 / 4 = 5 / 4 := by norm_num
  norm_num at e ⊢
  linarith [h.2]

end LeanLab.AlmostPrimeSums

namespace LeanLab.AlmostPrimeSums.Decomp616
open TogashiUchiyamaScale
attribute [local instance] Classical.propDecidable

/-- Removed mass is additive across nested cutoffs. This is the finite
Buchstab count identity rewrapped for real part comparisons. -/
private theorem removed_add_c0053cd7192a9 {N : ℕ} (hN : 1 < N) {w u z : ℝ}
    (hwu : w ≤ u) (huz : u ≤ z) :
    Finite616.removed N w z =
      Finite616.removed N w u + Finite616.removed N u z := by
  rw [Finite616.removed_eq hN (hwu.trans huz), Finite616.removed_eq hN hwu,
    Finite616.removed_eq hN huz]
  ring

private theorem sifted_eq_aset_c0053cd7192a9 (N : ℕ) {u : ℝ} (hu : 0 < u) :
    Finite616.sifted N (cutoff N u) =
      (TogashiUchiyamaSection5.Aset N).filter (fun n =>
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ (1 / u) →
          ¬ p ∣ n * (N - n)) := by
  rw [Finite616.sifted, TogashiUchiyamaSection5.Aset]
  apply Finset.filter_congr
  intro n hn
  simp only [LeanLab.BakerHarmanPintz1997.Rough]
  constructor
  · intro hr p hp hple
    apply hr p hp
    have hiff : (p : ℝ) ≤ (N : ℝ) ^ (1 / u) ↔ (p : ℝ) ^ u ≤ N := by
      rw [one_div]
      exact Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg p) (Nat.cast_nonneg N) hu
    exact (cutoff_prime_iff N p hu).mpr (hiff.mp hple)
  · intro hr p hp hlt
    have hpow := (cutoff_prime_iff N p hu).mp hlt
    have hiff : (p : ℝ) ≤ (N : ℝ) ^ (1 / u) ↔ (p : ℝ) ^ u ≤ N := by
      rw [one_div]
      exact Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg p) (Nat.cast_nonneg N) hu
    exact hr p hp (hiff.mpr hpow)

private theorem upper14_c0053cd7192a9 (T : ℝ) (hT : 0 < T)
    (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) :
    Upper T 14 (196 * (1 + (11 : ℝ) / 1000000)) := by
  intro η hη
  obtain ⟨h, K, hh, hK, hlam, hτ⟩ := LeanLab.AlmostPrimeSums.brun_rounded_parameters875_c0053cd7192a9
    (b := (5 / 4 : ℝ)) (lam := (15630 / 10000 : ℝ)) (τ := (4463 / 10000 : ℝ))
    (by norm_num) (by norm_num) (LeanLab.AlmostPrimeSums.log_5_4_bound_c0053cd7192a9)
  have hh1 : 1 < h := by linarith
  have hK0 : 0 ≤ K := le_trans (sq_nonneg h) hK.le
  have hlogK : 0 ≤ log K := log_nonneg (by nlinarith [sq_nonneg (h - 1)])
  have hband : (6 : ℝ) + 2 / (h - 1) < 14 := by
    have hh' := (div_lt_iff₀ (sub_pos.mpr hh1)).mpr (show (2 : ℝ) < 8 * (h - 1) by linarith)
    linarith
  have hcert := LeanLab.AlmostPrimeSums.brun_series_certificate875_c0053cd7192a9 7 40 (by norm_num)
    (lam := (15630 / 10000 : ℚ)) (τ := (4463 / 10000 : ℚ)) (c := (6066 / 10000 : ℚ))
    (R := (11 / 1000000 : ℚ))
    (by norm_num) (by norm_num) (by norm_num)
    (by
      push_cast
      have he := Real.exp_one_lt_d9
      have hp := exp_pos (1 : ℝ)
      norm_num at he ⊢
      nlinarith)
    (by norm_num)
    (by decide +kernel)
  have hs (n : ℕ) : (∑ j ∈ range (n + 1),
      K ^ (j + 1) * (((j : ℝ) + 1) * log K) ^ (6 + 2 * j + 1) /
        ((6 + 2 * j + 1).factorial : ℝ)) ≤ (11 / 1000000 : ℝ) := by
    calc
      _ ≤ ∑ j ∈ range (n + 1), (15630 / 10000 : ℝ) ^ (j + 1) *
          (((j : ℝ) + 1) * (4463 / 10000 : ℝ)) ^ (2 * j + 7) /
            ((2 * j + 7).factorial : ℝ) := by
        apply sum_le_sum
        intro j hj
        rw [show 6 + 2 * j + 1 = 2 * j + 7 by omega]
        gcongr
      _ ≤ _ := by
        have h := hcert (n + 1)
        norm_num at h ⊢
        exact h
  have hc := LeanLab.AlmostPrimeSums.brun_geometric_counts875_c0053cd7192a9 6 hT
    (by norm_num : (0 : ℝ) < 14) hh1 hK (by norm_num; exact hband) hTpaper hs
    (η := η) hη
  filter_upwards [hc, section5_size_inputs hT (by norm_num : (0 : ℝ) < 1)]
    with N hN hsize hEven
  have hM : 0 ≤ M T N := by linarith [hsize.2]
  rw [sifted_eq_aset_c0053cd7192a9 N (by norm_num : (0 : ℝ) < 14)]
  have hb := hN hEven
  norm_num at hb ⊢
  nlinarith [hb, hM, mul_nonneg hη.le hM]

private theorem lower14_c0053cd7192a9 (T : ℝ) (hT : 0 < T)
    (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) :
    Lower T 14 (196 * (1 - (1 : ℝ) / 20000)) := by
  intro η hη
  obtain ⟨h, K, hh, hK, hlam, hτ⟩ := LeanLab.AlmostPrimeSums.brun_rounded_parameters875_c0053cd7192a9
    (b := (9 / 7 : ℝ)) (lam := (16532 / 10000 : ℝ)) (τ := (5027 / 10000 : ℝ))
    (by norm_num) (by norm_num) (LeanLab.AlmostPrimeSums.log_9_7_bound_c0053cd7192a9)
  have hh1 : 1 < h := by linarith
  have hK0 : 0 ≤ K := le_trans (sq_nonneg h) hK.le
  have hlogK : 0 ≤ log K := log_nonneg (by nlinarith [sq_nonneg (h - 1)])
  have hband : (7 : ℝ) + 2 / (h - 1) < 14 := by
    have hh' := (div_lt_iff₀ (sub_pos.mpr hh1)).mpr (show (2 : ℝ) < 7 * (h - 1) by linarith)
    linarith
  have hcert := LeanLab.AlmostPrimeSums.brun_series_certificate875_c0053cd7192a9 8 40 (by norm_num)
    (lam := (16532 / 10000 : ℚ)) (τ := (5027 / 10000 : ℚ)) (c := (6833 / 10000 : ℚ))
    (R := (1 / 20000 : ℚ))
    (by norm_num) (by norm_num) (by norm_num)
    (by
      push_cast
      have he := Real.exp_one_lt_d9
      have hp := exp_pos (1 : ℝ)
      norm_num at he ⊢
      nlinarith)
    (by norm_num)
    (by decide +kernel)
  have hs (n : ℕ) : (∑ j ∈ range (n + 1),
      K ^ (j + 1) * (((j : ℝ) + 1) * log K) ^ (7 + 2 * j + 1) /
        ((7 + 2 * j + 1).factorial : ℝ)) ≤ (1 / 20000 : ℝ) := by
    calc
      _ ≤ ∑ j ∈ range (n + 1), (16532 / 10000 : ℝ) ^ (j + 1) *
          (((j : ℝ) + 1) * (5027 / 10000 : ℝ)) ^ (2 * j + 8) /
            ((2 * j + 8).factorial : ℝ) := by
        apply sum_le_sum
        intro j hj
        rw [show 7 + 2 * j + 1 = 2 * j + 8 by omega]
        gcongr
      _ ≤ _ := by
        have h := hcert (n + 1)
        norm_num at h ⊢
        exact h
  have hc := LeanLab.AlmostPrimeSums.brun_geometric_counts875_c0053cd7192a9 7 hT
    (by norm_num : (0 : ℝ) < 14) hh1 hK (by norm_num; exact hband) hTpaper hs
    (η := η) hη
  filter_upwards [hc, section5_size_inputs hT (by norm_num : (0 : ℝ) < 1)]
    with N hN hsize hEven
  have hM : 0 ≤ M T N := by linarith [hsize.2]
  rw [sifted_eq_aset_c0053cd7192a9 N (by norm_num : (0 : ℝ) < 14)]
  have hb := hN hEven
  norm_num at hb ⊢
  nlinarith [hb, hM, mul_nonneg hη.le hM]

private theorem upper12_c0053cd7192a9 (T : ℝ) (hT : 0 < T)
    (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) :
    Upper T 12 (144 * (1 + (801 : ℝ) / 1000000)) := by
  intro η hη
  obtain ⟨h, K, hh, hK, hlam, hτ⟩ := LeanLab.AlmostPrimeSums.brun_rounded_parameters875_c0053cd7192a9
    (b := (5 / 4 : ℝ)) (lam := (15630 / 10000 : ℝ)) (τ := (4463 / 10000 : ℝ))
    (by norm_num) (by norm_num) (LeanLab.AlmostPrimeSums.log_5_4_bound_c0053cd7192a9)
  have hh1 : 1 < h := by linarith
  have hK0 : 0 ≤ K := le_trans (sq_nonneg h) hK.le
  have hlogK : 0 ≤ log K := log_nonneg (by nlinarith [sq_nonneg (h - 1)])
  have hband : (4 : ℝ) + 2 / (h - 1) < 12 := by
    have hh' := (div_lt_iff₀ (sub_pos.mpr hh1)).mpr (show (2 : ℝ) < 8 * (h - 1) by linarith)
    linarith
  have hcert := LeanLab.AlmostPrimeSums.brun_series_certificate875_c0053cd7192a9 5 60 (by norm_num)
    (lam := (15630 / 10000 : ℚ)) (τ := (4463 / 10000 : ℚ)) (c := (6066 / 10000 : ℚ))
    (R := (801 / 1000000 : ℚ))
    (by norm_num) (by norm_num) (by norm_num)
    (by
      push_cast
      have he := Real.exp_one_lt_d9
      have hp := exp_pos (1 : ℝ)
      norm_num at he ⊢
      nlinarith)
    (by norm_num)
    (by decide +kernel)
  have hs (n : ℕ) : (∑ j ∈ range (n + 1),
      K ^ (j + 1) * (((j : ℝ) + 1) * log K) ^ (4 + 2 * j + 1) /
        ((4 + 2 * j + 1).factorial : ℝ)) ≤ (801 / 1000000 : ℝ) := by
    calc
      _ ≤ ∑ j ∈ range (n + 1), (15630 / 10000 : ℝ) ^ (j + 1) *
          (((j : ℝ) + 1) * (4463 / 10000 : ℝ)) ^ (2 * j + 5) /
            ((2 * j + 5).factorial : ℝ) := by
        apply sum_le_sum
        intro j hj
        rw [show 4 + 2 * j + 1 = 2 * j + 5 by omega]
        gcongr
      _ ≤ _ := by
        have h := hcert (n + 1)
        norm_num at h ⊢
        exact h
  have hc := LeanLab.AlmostPrimeSums.brun_geometric_counts875_c0053cd7192a9 4 hT
    (by norm_num : (0 : ℝ) < 12) hh1 hK (by norm_num; exact hband) hTpaper hs
    (η := η) hη
  filter_upwards [hc, section5_size_inputs hT (by norm_num : (0 : ℝ) < 1)]
    with N hN hsize hEven
  have hM : 0 ≤ M T N := by linarith [hsize.2]
  rw [sifted_eq_aset_c0053cd7192a9 N (by norm_num : (0 : ℝ) < 12)]
  have hb := hN hEven
  norm_num at hb ⊢
  nlinarith [hb, hM, mul_nonneg hη.le hM]

/-- LEAF. Upper endpoint input at exponent fourteen. The exponent-fourteen
sifted count is at most 196.0022 times the main scale up to any positive
relative error. This is the larger-exponent endpoint that the transfer step
starts from and subtracts the removed mass from. -/
theorem leaf_seed_upper14 (T : ℝ) (hT : 0 < T)
    (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) :
    Upper T 14 196.0022 := by
  intro η hη
  have h := upper14_c0053cd7192a9 T hT hTpaper η hη
  filter_upwards [h, section5_size_inputs hT (by norm_num : (0 : ℝ) < 1)]
    with N hN hsize hEven
  have hM : 0 ≤ M T N := by linarith [hsize.2]
  have hN' := hN hEven
  have hc : 196 * (1 + (11 : ℝ) / 1000000) ≤ 196.0022 := by norm_num
  have hcM : 196 * (1 + (11 : ℝ) / 1000000) * M T N ≤ 196.0022 * M T N :=
    mul_le_mul_of_nonneg_right hc hM
  nlinarith [hN', hcM, mul_nonneg hη.le hM]

/-- LEAF. Lower removed-mass estimate on the band from exponent fourteen to
exponent twelve. The mass removed between the integer cutoffs for exponents
fourteen and twelve is at least 51.8694 times the main scale up to any positive
relative error. This is the band piece subtracted in the transfer from exponent
fourteen down to exponent twelve. -/
theorem leaf_removed_lower_14_12 (T : ℝ) (hT : 0 < T)
    (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) :
    ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop, Even N →
      (51.8694 - η) * M T N ≤
        (Finite616.removed N (cutoff N (14 : ℝ)) (cutoff N (12 : ℝ))).re := by
  intro η hη
  have hη2 : 0 < η / 2 := by positivity
  have hL := lower14_c0053cd7192a9 T hT hTpaper (η / 2) hη2
  have hU := upper12_c0053cd7192a9 T hT hTpaper (η / 2) hη2
  filter_upwards [hL, hU, eventually_ge_atTop 2,
    section5_size_inputs hT (by norm_num : (0 : ℝ) < 1)]
    with N hLN hUN hN hsize he
  have hN1 : 1 < N := by omega
  have hM : 0 ≤ M T N := by linarith [hsize.2]
  have hwz : cutoff N (14 : ℝ) ≤ cutoff N (12 : ℝ) :=
    cutoff_antitone (by omega : 1 ≤ N) (by norm_num) (by norm_num)
  have hid := congrArg Complex.re (Finite616.buchstab_count hN1 hwz)
  simp only [Complex.natCast_re, Complex.sub_re] at hid
  have hLN' := hLN he
  have hUN' := hUN he
  have hc : (51.8694 : ℝ) ≤ 196 * (1 - (1 : ℝ) / 20000) -
      144 * (1 + (801 : ℝ) / 1000000) := by norm_num
  have hcm : (51.8694 - η) * M T N ≤
      (196 * (1 - (1 : ℝ) / 20000) - 144 * (1 + (801 : ℝ) / 1000000) - η) * M T N := by
    apply mul_le_mul_of_nonneg_right _ hM
    linarith
  nlinarith [hid, hLN', hUN', hcm]

/-- LEAF. Exact finite count identity for the two cutoffs. For every natural N
above one the exponent-twelve sifted count is the exponent-fourteen sifted count
minus the real removed mass on the band between the two integer cutoffs. This is
the finite sieve count identity that turns the transfer into ordinary algebra,
with no asymptotic input of its own. -/
theorem leaf_twelve_count_eq_fourteen_sub_removed {N : ℕ} (hN : 1 < N) :
    ((Finite616.sifted N (cutoff N (12 : ℝ))).card : ℝ) =
      ((Finite616.sifted N (cutoff N (14 : ℝ))).card : ℝ) -
        (Finite616.removed N (cutoff N (14 : ℝ)) (cutoff N (12 : ℝ))).re := by
  have hwz : cutoff N (14 : ℝ) ≤ cutoff N (12 : ℝ) :=
    cutoff_antitone (by omega : 1 ≤ N) (by norm_num) (by norm_num)
  have h := congrArg Complex.re (Finite616.buchstab_count hN hwz)
  simpa only [Complex.natCast_re, Complex.sub_re] using h

/-- The exponent-twelve upper seed follows from the three leaves: take the
exponent-fourteen upper endpoint input and the lower removed-mass band estimate
with half of the relative error each, rewrite the exponent-twelve count through
the exact finite count identity, and subtract. -/
theorem seed_upper12_split (T : ℝ) (hT : 0 < T) (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} => ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) : Upper T 12 144.1328 := by
  intro η hη
  have hη2 : 0 < η / 2 := by positivity
  have hup := leaf_seed_upper14 T hT hTpaper (η / 2) hη2
  have hrem := leaf_removed_lower_14_12 T hT hTpaper (η / 2) hη2
  filter_upwards [hup, hrem, eventually_ge_atTop 2] with N hupN hremN hN he
  have hid := leaf_twelve_count_eq_fourteen_sub_removed (N := N) (by omega : 1 < N)
  have hupN' := hupN he
  have hremN' := hremN he
  have hcomb : (144.1328 + η) * M T N =
      (196.0022 + η / 2) * M T N - (51.8694 - η / 2) * M T N := by ring
  rw [hid, hcomb]
  linarith

end LeanLab.AlmostPrimeSums.Decomp616

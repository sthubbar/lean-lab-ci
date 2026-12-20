import LeanLab.PNTSieve.BrunBlocksRel
import Mathlib

/-!
AI wrote this Lean code. Goldbach is open.
Elementary inputs for the Brun sieve estimates of Togashi and Uchiyama.
-/

open Finset Real LeanLab.PNTSieve.Bonferroni
namespace LeanLab.AlmostPrimeSums
attribute [local instance] Classical.propDecidable

/-- The Brun block recursion has a quadratic error in the sum of the
block ratios. This retains the leading coefficient one needed for the
small relative errors on p. 63 of Togashi and Uchiyama. -/
theorem brun_relative_quadratic875 (x : ℕ → ℝ)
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
theorem brun_nested_step875 (x : ℕ → ℝ) (hx0 : ∀ p, 0 ≤ x p) (hx1 : ∀ p, x p ≤ 1)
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
theorem brun_nested_main875 (x : ℕ → ℝ) (hx0 : ∀ p, 0 ≤ x p) (hx1 : ∀ p, x p < 1)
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
    have hd := brun_nested_step875 x hx0 (fun p => (hx1 p).le) hPB (A n) _ hcard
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
theorem brun_nested_count875 (I P J : Finset ℕ) (F c : ℕ → ℕ)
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
theorem brun_nested_support875 {z h : ℝ} (hz : 1 < z) (hh : 1 < h)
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
theorem brun_upper_ten_geometric_insufficient875 {r : ℕ} {h : ℝ}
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
theorem brun_terminal_cutoff875 {z h y : ℝ} (hz : 1 < z) (hh : 1 < h) (hy : 1 < y)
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
theorem brun_full_relative875 (x : ℕ → ℝ) (hx0 : ∀ p, 0 ≤ x p) (hx1 : ∀ p, x p < 1)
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
  have h := brun_nested_step875 x hx0 (fun p => (hx1 p).le) hd A Q.card hcard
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
theorem brun_small_support875 {z h y : ℝ} (hz : 1 < z) (hh : 1 < h) (_hy : 1 < y)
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
  have hP := brun_nested_support875 hz hh P r n hS' hPN hPcap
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
theorem brun_series_certificate875 (r k : ℕ) (hr : 2 ≤ r) {lam τ c R : ℚ}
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

end LeanLab.AlmostPrimeSums

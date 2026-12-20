import LeanLab.AlmostPrimeSums.TogashiUchiyamaNestedBrun875

/-!
AI wrote this Lean code. Goldbach is open.
The upper Brun count at exponent ten with a shorter first band.
-/

open Filter Real Finset LeanLab.PNTSieve.Bonferroni
open scoped Topology

namespace LeanLab.AlmostPrimeSums
open TogashiUchiyamaScale
attribute [local instance] Classical.propDecidable

/-- The absolute error from a new cap has the convolution of the old
retained family with the first omitted degree in the new block. -/
theorem brun_nested_step_refined875 (x : ℕ → ℝ) (hx0 : ∀ p, 0 ≤ x p) (hx1 : ∀ p, x p ≤ 1)
    {P B : Finset ℕ} (hPB : Disjoint P B) (A : Finset ℕ → Prop) [DecidablePred A]
    (r : ℕ) (hcard : ∀ S ⊆ P, A S → S.card ≤ r) :
    |wMain (P ∪ B) (fun S => if A (S ∩ P) ∧ S.card ≤ r then (-1 : ℝ) ^ S.card else 0) x -
      wMain P (fun S => if A S then (-1 : ℝ) ^ S.card else 0) x *
        (∏ p ∈ B, (1 - x p))| ≤
      ∑ S ∈ P.powerset.filter A, (∏ p ∈ S, x p) * esymm x B (r - S.card + 1) := by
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
  rw [hmain, sum_filter]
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
    rw [ite_eq_left ha]
    exact mul_le_mul_of_nonneg_left hdev (prod_nonneg fun p _ => hx0 p)
  · simp [W, ha]

/-- If the old cap is two below the new cap, the first omitted
coefficient has at least three primes from the new block. -/
theorem brun_refined_factorial875 (x : ℕ → ℝ) (hx : ∀ p, 0 ≤ x p)
    (P B : Finset ℕ) (A : Finset ℕ → Prop) [DecidablePred A] (r : ℕ)
    (hcard : ∀ S ⊆ P, A S → S.card + 2 ≤ r)
    {a b : ℝ} (ha : (∑ p ∈ P, x p) ≤ a) (hb : (∑ p ∈ B, x p) ≤ b) :
    (∑ S ∈ P.powerset.filter A, (∏ p ∈ S, x p) * esymm x B (r - S.card + 1)) ≤
      ∑ k ∈ range (r - 1), (a ^ k / (k.factorial : ℝ)) *
        (b ^ (r - k + 1) / ((r - k + 1).factorial : ℝ)) := by
  classical
  let F (S : Finset ℕ) := (∏ p ∈ S, x p) * esymm x B (r - S.card + 1)
  let U := P.powerset.filter A
  have hU : ∀ S ∈ U, S.card ∈ range (r - 1) := by
    intro S hS
    obtain ⟨hSP, hAS⟩ := mem_filter.mp hS
    have := hcard S (mem_powerset.mp hSP) hAS
    exact mem_range.mpr (by omega)
  change (∑ S ∈ U, F S) ≤ _
  rw [← sum_fiberwise_of_maps_to hU F]
  apply sum_le_sum
  intro k hk
  have hPk : (U.filter (fun S => S.card = k)) ⊆ P.powersetCard k := by
    intro S hS
    have ⟨hSU, hkS⟩ := mem_filter.mp hS
    exact mem_powersetCard.mpr ⟨mem_powerset.mp (mem_filter.mp hSU).1, hkS⟩
  have hsum : (∑ S ∈ U with S.card = k, F S) ≤ esymm x P k * esymm x B (r - k + 1) := calc
    _ = (∑ S ∈ U with S.card = k, ∏ p ∈ S, x p) * esymm x B (r - k + 1) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro S hS
      change (∏ p ∈ S, x p) * esymm x B (r - S.card + 1) = _
      rw [(mem_filter.mp hS).2]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg hPk (fun S hS _ => prod_nonneg fun p _ => hx p))
      (esymm_nonneg x hx B _)
  have hpow (Q : Finset ℕ) {t : ℝ} (ht : (∑ p ∈ Q, x p) ≤ t) (m : ℕ) :
      esymm x Q m ≤ t ^ m / (m.factorial : ℝ) := by
    have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    apply (le_div_iff₀ hf).mpr
    rw [mul_comm]
    exact (factorial_mul_esymm_le x hx Q m).trans
      (pow_le_pow_left₀ (sum_nonneg fun p _ => hx p) ht m)
  exact hsum.trans (mul_le_mul (hpow P ha _) (hpow B hb _) (esymm_nonneg x hx B _)
    (div_nonneg (pow_nonneg ((sum_nonneg fun p _ => hx p).trans ha) _) (Nat.cast_nonneg _)))

/-- The refined normalized error accumulates a boundary using at
least three primes from each new block after the first. -/
theorem brun_refined_nested875 (x : ℕ → ℝ) (hx0 : ∀ p, 0 ≤ x p) (hx1 : ∀ p, x p < 1)
    (P : ℕ → Finset ℕ) (hP : Monotone P) (r n : ℕ) (old new E : ℕ → ℝ)
    (hbase : esymm x (P 0) (r + 1) / (∏ p ∈ P 0, (1 - x p)) ≤ E 0)
    (hOld : ∀ j < n, (∑ p ∈ P j, x p) ≤ old j)
    (hNew : ∀ j < n, (∑ p ∈ P (j + 1) \ P j, x p) ≤ new j)
    (hStep : ∀ j < n, (∑ k ∈ range (r + 2 * (j + 1) - 1),
      (old j ^ k / (k.factorial : ℝ)) *
        (new j ^ (r + 2 * (j + 1) - k + 1) / ((r + 2 * (j + 1) - k + 1).factorial : ℝ))) /
          (∏ p ∈ P (j + 1), (1 - x p)) ≤ E (j + 1)) :
    |wMain (P n) (fun S =>
      if ∀ j ∈ range (n + 1), (S ∩ P j).card ≤ r + 2 * j then (-1 : ℝ) ^ S.card else 0) x /
      (∏ p ∈ P n, (1 - x p)) - 1| ≤ ∑ j ∈ range (n + 1), E j := by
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
      _ ≤ esymm x (P 0) (r + 1) / V 0 := div_le_div_of_nonneg_right h (hV 0).le
      _ ≤ _ := by simpa [V] using hbase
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
    have hd := brun_nested_step_refined875 x hx0 (fun p => (hx1 p).le) hPB (A n) _ hcard
    rw [hmain] at hd
    have hc (S : Finset ℕ) (hSP : S ⊆ P n) (hA : A n S) : S.card + 2 ≤ r + 2 * (n + 1) := by
      have hh := hA n (mem_range.mpr (by omega))
      rw [inter_eq_left.mpr hSP] at hh
      omega
    have hbound := brun_refined_factorial875 x hx0 (P n) B (A n) _ hc
      (hOld n (by omega)) (hNew n (by omega))
    have hnormalized :
        |W (n + 1) / V (n + 1) - W n / V n| ≤ E (n + 1) := by
      have hh := div_le_div_of_nonneg_right (hd.trans hbound) (hV (n + 1)).le
      have he : W n * (∏ p ∈ B, (1 - x p)) / V (n + 1) = W n / V n := by
          field_simp [(hV (n + 1)).ne', (hV n).ne']
          rw [hvol]
          ring
      calc
        _ = |(W (n + 1) - W n * (∏ p ∈ B, (1 - x p))) / V (n + 1)| := by
          rw [sub_div, he]
        _ ≤ _ := by rwa [abs_div, abs_of_pos (hV (n + 1))]
        _ ≤ _ := hStep n (by omega)
    rw [sum_range_succ]
    have hprev := ih (fun j hj => hOld j (by omega)) (fun j hj => hNew j (by omega))
      (fun j hj => hStep j (by omega))
    exact (abs_sub_le _ (W n / V n) _).trans (by linarith)

/-- The inverse products and reciprocal masses of the initial and
later blocks can be bounded separately for a shifted geometric chain. -/
theorem brun_shifted_bands875 {a q K0 K : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hq : 0 < q) (hq1 : q < 1) (hK0 : a⁻¹ ^ 2 < K0) (hK : q⁻¹ ^ 2 < K) :
    ∃ Y : ℝ, 2 < Y ∧ ∀ (z : ℝ) (Q : Finset ℕ) (n : ℕ),
      1 < z → (∀ p ∈ Q, p.Prime ∧ 2 < p ∧ (p : ℝ) < z) →
      (∀ j ≤ n, Y ≤ z ^ (a * q ^ j)) →
      let P (j : ℕ) := Q.filter (fun p : ℕ => z ^ (a * q ^ j) ≤ (p : ℝ))
      Monotone P ∧
      (∀ j ≤ n, (∏ p ∈ P j, (1 - 2 / (p : ℝ))⁻¹) ≤ K0 * K ^ j ∧
        (∑ p ∈ P j, 2 / (p : ℝ)) ≤ log K0 + j * log K) ∧
      (∀ j < n, (∑ p ∈ P (j + 1) \ P j, 2 / (p : ℝ)) ≤ log K) := by
  obtain ⟨Y0, hY0, hfirst⟩ := brun_prime_band875 (one_lt_inv₀ ha |>.mpr ha1) hK0
  obtain ⟨Y1, hY1, hband⟩ := brun_prime_band875 (one_lt_inv₀ hq |>.mpr hq1) hK
  refine ⟨max Y0 Y1, hY0.trans_le (le_max_left _ _), ?_⟩
  intro z Q n hz hQ hY
  let t (j : ℕ) := z ^ (a * q ^ j)
  let P (j : ℕ) := Q.filter (fun p : ℕ => t j ≤ (p : ℝ))
  let x (p : ℕ) : ℝ := 2 / (p : ℝ)
  let v (p : ℕ) : ℝ := (1 - x p)⁻¹
  change Monotone P ∧ _ ∧ _
  have hz0 : 0 < z := by linarith
  have ht0 : t 0 ≤ z := by
    dsimp only [t]
    rw [pow_zero, mul_one]
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hz.le ha1.le
  have htm : Antitone t := by
    intro i j hij
    apply rpow_le_rpow_of_exponent_le hz.le
    rw [show j = i + (j - i) by omega, pow_add]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (pow_nonneg hq.le _) (pow_le_one₀ hq.le hq1.le)) ha.le
  have hP : Monotone P := fun i j hij p hp =>
    mem_filter.mpr ⟨(mem_filter.mp hp).1, (htm hij).trans (mem_filter.mp hp).2⟩
  have hx0 : 0 ≤ log K0 := log_nonneg (by nlinarith [sq_nonneg (a⁻¹ - 1), (one_lt_inv₀ ha).mpr ha1])
  have hv (p : ℕ) (hp : p ∈ Q) : 0 ≤ v p := by
    have hp2 : (2 : ℝ) < p := by exact_mod_cast (hQ p hp).2.1
    exact inv_nonneg.mpr (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hp2.le))
  have hKpos : 0 ≤ K := (sq_nonneg q⁻¹).trans hK.le
  have hK0pos : 0 ≤ K0 := (sq_nonneg a⁻¹).trans hK0.le
  have hget (j : ℕ) (hj : j < n) :
      (∏ p ∈ P (j + 1) \ P j, v p) ≤ K ∧
      (∑ p ∈ P (j + 1) \ P j, x p) ≤ log K := by
    have htj : t (j + 1) ≤ t j := htm (by omega)
    have hlog : log (t j) ≤ (q⁻¹) ^ (1 : ℕ) * log (t (j + 1)) := by
      dsimp only [t]
      rw [log_rpow hz0, log_rpow hz0, pow_one, pow_succ]
      have hqinv : q * q⁻¹ = 1 := mul_inv_cancel₀ hq.ne'
      calc
        a * q ^ j * log z = a * q ^ j * (q * q⁻¹) * log z := by rw [hqinv, mul_one]
        _ = q⁻¹ * (a * (q ^ j * q) * log z) := by ring
        _ ≤ _ := le_rfl
    have hh := hband (t (j + 1)) (t j) 1 ((le_max_right _ _).trans (hY (j + 1) (by omega)))
      htj (by omega) hlog (P (j + 1) \ P j) (fun p hp => by
        obtain ⟨hPp, hpold⟩ := mem_sdiff.mp hp
        obtain ⟨hpQ, hpt⟩ := mem_filter.mp hPp
        obtain ⟨hpprime, hp2, hpz⟩ := hQ p hpQ
        refine ⟨hpprime, hp2, hpt, lt_of_not_ge ?_⟩
        exact fun h => hpold (mem_filter.mpr ⟨hpQ, h⟩))
    simpa only [x, v, pow_one, Nat.cast_one, one_mul] using hh
  refine ⟨hP, ?_, ?_⟩
  · intro j hj
    change (∏ p ∈ P j, v p) ≤ K0 * K ^ j ∧ (∑ p ∈ P j, x p) ≤ log K0 + j * log K
    induction j with
    | zero =>
      have hlog : log z ≤ a⁻¹ ^ (1 : ℕ) * log (t 0) := by
        dsimp only [t]
        rw [pow_one, pow_zero, mul_one, log_rpow hz0, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
      have h := hfirst (t 0) z 1 ((le_max_left _ _).trans (hY 0 (by omega))) ht0 (by omega)
        hlog (P 0) (fun p hp => by
          obtain ⟨hpQ, hpt⟩ := mem_filter.mp hp
          obtain ⟨hpprime, hp2, hpz⟩ := hQ p hpQ
          exact ⟨hpprime, hp2, hpt, hpz⟩)
      simpa only [x, v, pow_one, pow_zero, Nat.cast_one, Nat.cast_zero, one_mul, mul_one,
        zero_mul, add_zero] using h
    | succ j ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨h3, h4⟩ := hget j (by omega)
      have hsub : P j ⊆ P (j + 1) := hP (by omega)
      have hd : Disjoint (P j) (P (j + 1) \ P j) := disjoint_sdiff
      have hu : P j ∪ (P (j + 1) \ P j) = P (j + 1) := union_sdiff_of_subset hsub
      constructor
      · rw [← hu, prod_union hd, pow_succ, ← mul_assoc]
        exact mul_le_mul h1 h3 (prod_nonneg fun p hp => hv p (mem_filter.mp (mem_sdiff.mp hp).1).1)
          (mul_nonneg hK0pos (pow_nonneg hKpos _))
      · rw [← hu, sum_union hd]
        push_cast
        nlinarith only [h2, h4]
  · exact fun j hj => (hget j hj).2

/-- A shorter first Brun band replaces the geometric support cost
by r plus twice a divided by one minus q for exponents a times q to
the block index. -/
theorem brun_shifted_support875 {z a q : ℝ} (hz : 1 < z)
    (ha : 0 < a) (ha1 : a ≤ 1) (hq : 0 < q) (hq1 : q < 1)
    (S : Finset ℕ) (r n : ℕ) (hS : ∀ p ∈ S, 0 < p ∧ (p : ℝ) ≤ z)
    (hc : S.card ≤ r + 2 * n)
    (hcap : ∀ i ∈ range n,
      (S.filter (fun p : ℕ => z ^ (a * q ^ i) < (p : ℝ))).card ≤ r + 2 * i) :
    ((∏ p ∈ S, p : ℕ) : ℝ) ≤ z ^ ((r : ℝ) + 2 * a / (1 - q)) := by
  let f (p : ℕ) := log (p : ℝ)
  let u (i : ℕ) := match i with
    | 0 => log z
    | j + 1 => a * q ^ j * log z
  have hz0 : 0 < z := by linarith
  have hlog : 0 < log z := log_pos hz
  have hmono (i : ℕ) : u (i + 1) ≤ u i := by
    cases i with
    | zero => simpa [u] using mul_le_of_le_one_left hlog.le ha1
    | succ j =>
      simp only [u, pow_succ]
      gcongr
      exact mul_le_of_le_one_right (pow_nonneg hq.le j) hq1.le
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
      S.filter (fun p : ℕ => z ^ (a * q ^ i) < (p : ℝ)) := by
    apply filter_congr
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hS p hp).1
    change (a * q ^ i) * log z < log (p : ℝ) ↔ _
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
      have hu : 0 ≤ u n := by cases n <;> simp only [u] <;> positivity
      refine add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hu) ?_
      apply sum_le_sum
      intro i hi
      rw [hfilt]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcap i hi) (sub_nonneg.mpr (hmono i))
    _ = _ := htel n
  have hgeom : (∑ i ∈ range n, a * q ^ i) ≤ a / (1 - q) := by
    have hs := (summable_geometric_of_lt_one hq.le hq1).mul_left a
    have hle := hs.sum_le_tsum (range n) (fun i _ => mul_nonneg ha.le (pow_nonneg hq.le i))
    simpa only [tsum_mul_left, tsum_geometric_of_lt_one hq.le hq1, div_eq_mul_inv] using hle
  have hprod : 0 < ∏ p ∈ S, (p : ℝ) :=
    prod_pos fun p hp => by exact_mod_cast (hS p hp).1
  have hfull := mul_le_mul_of_nonneg_right hgeom hlog.le
  rw [Nat.cast_prod, ← exp_log hprod, rpow_def_of_pos hz0, exp_le_exp,
    log_prod (fun p hp => Nat.cast_ne_zero.mpr (hS p hp).1.ne')]
  simp only [f, u] at hsum
  rw [← sum_mul] at hsum
  calc
    _ ≤ _ := hsum
    _ ≤ (r : ℝ) * log z + 2 * ((a / (1 - q)) * log z) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hfull (by norm_num : (0 : ℝ) ≤ 2)) _
    _ = _ := by ring

/-- The primes below the terminal cutoff can be included exactly at
the cost of a fixed primorial, while the higher primes retain the
geometric level bound. -/
theorem brun_shifted_small_support875 {z a q y : ℝ} (hz : 1 < z)
    (ha : 0 < a) (ha1 : a ≤ 1) (hq : 0 < q) (hq1 : q < 1)
    (S : Finset ℕ) (r n : ℕ) (hlast : z ^ (a * q ^ n) < y ^ (1 / q))
    (hS : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ z)
    (hcap : ∀ j ∈ range (n + 1),
      (S.filter (fun p : ℕ => z ^ (a * q ^ j) ≤ (p : ℝ))).card ≤ r + 2 * j) :
    ((∏ p ∈ S, p : ℕ) : ℝ) ≤
      (∏ p ∈ Nat.primesLE ⌈y ^ (1 / q)⌉₊, (p : ℝ)) * z ^ ((r : ℝ) + 2 * a / (1 - q)) := by
  let k := z ^ (a * q ^ n)
  let P := S.filter (fun p : ℕ => k ≤ (p : ℝ))
  let B := S.filter (fun p : ℕ => ¬ k ≤ (p : ℝ))
  have hpS : P ⊆ S := filter_subset _ _
  have hS' : ∀ p ∈ P, 0 < p ∧ (p : ℝ) ≤ z :=
    fun p hp => ⟨(hS p (hpS hp)).1.pos, (hS p (hpS hp)).2⟩
  have hPN : P.card ≤ r + 2 * n := hcap n (mem_range.mpr (by omega))
  have hPcap (j : ℕ) (hj : j ∈ range n) :
      (P.filter (fun p : ℕ => z ^ (a * q ^ j) < (p : ℝ))).card ≤ r + 2 * j := by
    apply le_trans (card_le_card ?_) (hcap j (mem_range.mpr (by have := mem_range.mp hj; omega)))
    intro p hp
    exact mem_filter.mpr ⟨hpS (mem_filter.mp hp).1, (mem_filter.mp hp).2.le⟩
  have hP := brun_shifted_support875 hz ha ha1 hq hq1 P r n hS' hPN hPcap
  have hB : B ⊆ Nat.primesLE ⌈y ^ (1 / q)⌉₊ := by
    intro p hp
    obtain ⟨hpS, hpB⟩ := mem_filter.mp hp
    have hpY := (lt_of_not_ge hpB).trans hlast
    exact Nat.mem_primesLE.mpr
      ⟨(Nat.lt_ceil.mpr hpY).le, (hS p hpS).1⟩
  have hBig : (∏ p ∈ B, (p : ℝ)) ≤ ∏ p ∈ Nat.primesLE ⌈y ^ (1 / q)⌉₊, (p : ℝ) := by
    refine prod_le_prod_of_subset_of_one_le₀ hB (fun p _ => Nat.cast_nonneg p) ?_
    intro p hp _
    exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le
  rw [Nat.cast_prod, ← prod_filter_mul_prod_filter_not S (fun p : ℕ => k ≤ (p : ℝ))]
  change (∏ p ∈ P, (p : ℝ)) * (∏ p ∈ B, (p : ℝ)) ≤ _
  rw [mul_comm]
  exact mul_le_mul hBig (by simpa only [Nat.cast_prod] using hP)
    (prod_nonneg fun p _ => Nat.cast_nonneg p) (prod_nonneg fun p _ => Nat.cast_nonneg p)

/-- A shifted geometric chain has a last cutoff above the fixed threshold. -/
private theorem brun_shifted_terminal875 {z a q y : ℝ} (hz : 1 < z)
    (ha : 0 < a) (hq : 0 < q) (hq1 : q < 1) (hy : 1 < y) (hyz : y ≤ z ^ a) :
    ∃ n : ℕ, (∀ j ≤ n, y ≤ z ^ (a * q ^ j)) ∧ z ^ (a * q ^ n) < y ^ (1 / q) := by
  have hz0 : 0 < z := lt_trans zero_lt_one hz
  have hbase : 1 < z ^ (a / q) := one_lt_rpow hz (div_pos ha hq)
  have hh : 1 < q⁻¹ := (one_lt_inv₀ hq).mpr hq1
  have he (j : ℕ) : (z ^ (a / q)) ^ ((q⁻¹)⁻¹ ^ (j + 1)) = z ^ (a * q ^ j) := by
    rw [← rpow_mul hz0.le, inv_inv, pow_succ']
    congr 1
    rw [← mul_assoc, div_mul_cancel₀ _ hq.ne']
  have h0 : y ≤ (z ^ (a / q)) ^ (q⁻¹)⁻¹ := by
    have he0 : (z ^ (a / q)) ^ (q⁻¹)⁻¹ = z ^ a := by simpa using he 0
    exact hyz.trans_eq he0.symm
  obtain ⟨n, hN, hlast⟩ := brun_terminal_cutoff875 hbase hh hy h0
  exact ⟨n, fun j hj => (he j) ▸ hN j hj, by simpa only [he, one_div] using hlast⟩

/-- The refined exponent ten certificate keeps the last-block
restriction for the first eight extensions. -/
def brun_upper_ten_error875 (m : ℕ) : ℚ :=
  let d := 2 * m + 3
  let a : ℚ := 0.2332
  let b : ℚ := 0.5048
  (1.263 : ℚ) * (1.657 : ℚ) ^ m *
    if 0 < m ∧ m < 9 then
      ∑ k ∈ range (d - 2), ((a + (m - 1 : ℕ) * b) ^ k / (k.factorial : ℚ)) *
        (b ^ (d - k) / ((d - k).factorial : ℚ))
    else
      (a + (m : ℚ) * b) ^ d / (d.factorial : ℚ)

private theorem brun_upper_ten_error_cast875 (m : ℕ) :
    (brun_upper_ten_error875 m : ℝ) = (1.263 : ℝ) * (1.657 : ℝ) ^ m *
      (if 0 < m ∧ m < 9 then
        ∑ k ∈ range (2 * m + 1), (0.2332 + (m - 1 : ℕ) * 0.5048) ^ k / (k.factorial : ℝ) *
          ((0.5048 : ℝ) ^ (2 * m + 3 - k) / ((2 * m + 3 - k).factorial : ℝ))
      else
        (0.2332 + (m : ℝ) * 0.5048) ^ (2 * m + 3) / ((2 * m + 3).factorial : ℝ)) := by
  unfold brun_upper_ten_error875
  split_ifs <;> push_cast <;> norm_num [show 2 * m + 3 - 2 = 2 * m + 1 by omega]

/-- Discarding the last-block restriction gives the full binomial
convolution of the two factorial sums. -/
private theorem brun_factorial_prefix_le875 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (d : ℕ) :
    (∑ k ∈ range (d - 2), (a ^ k / (k.factorial : ℝ)) * (b ^ (d - k) / ((d - k).factorial : ℝ))) ≤
      (a + b) ^ d / (d.factorial : ℝ) := by
  rw [add_pow, sum_div]
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (show d - 2 ≤ d + 1 by omega))
    (fun k _ _ => by positivity)).trans_eq ?_
  apply sum_congr rfl
  intro k hk
  have hkd : k ≤ d := by have := mem_range.mp hk; omega
  have he : (d.choose k : ℝ) * (k.factorial : ℝ) * ((d - k).factorial : ℝ) =
      (d.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkd
  have hk0 : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hdk0 : (0 : ℝ) < (d - k).factorial := by exact_mod_cast Nat.factorial_pos (d - k)
  have hd0 : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  field_simp [hk0.ne', hdk0.ne', hd0.ne']
  rw [← he]
  ring

/-- The refined scalar error series is below 0.014, including its
full geometric tail. -/
theorem brun_upper_ten_error_sum875 (n : ℕ) :
    (∑ j ∈ range n, (brun_upper_ten_error875 j : ℝ)) ≤ (0.014 : ℝ) := by
  let T (m : ℕ) : ℝ := (brun_upper_ten_error875 m : ℝ)
  let a : ℝ := 0.2332
  let b : ℝ := 0.5048
  let c : ℝ := 0.6862
  let lam0 : ℝ := 1.263
  let lam : ℝ := 1.657
  let ρ : ℝ := lam * c ^ 2
  have hρ0 : 0 ≤ ρ := by norm_num [ρ, lam, c]
  have hρ1 : ρ < 1 := by norm_num [ρ, lam, c]
  have ha : 0 ≤ a := by norm_num [a]
  have hb : 0 ≤ b := by norm_num [b]
  have hl0 : 0 ≤ lam0 := by norm_num [lam0]
  have hlam : 0 ≤ lam := by norm_num [lam]
  have hc : 0 ≤ c := by norm_num [c]
  have hbc : b * (exp 1 / 2) ≤ c := by
    have he := exp_one_lt_d9
    norm_num [b, c]
    linarith
  have hcast (m : ℕ) := brun_upper_ten_error_cast875 m
  have hT0 (m : ℕ) : 0 ≤ T m := by
    rw [show T m = _ from hcast m]
    split_ifs <;> positivity
  have hT (m : ℕ) : T m ≤ lam0 * lam ^ m *
      ((a + (m : ℝ) * b) ^ (2 * m + 3) / ((2 * m + 3).factorial : ℝ)) := by
    rw [show T m = _ from hcast m]
    by_cases hm : 0 < m ∧ m < 9
    · rw [ite_eq_left hm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h := brun_factorial_prefix_le875 (show 0 ≤ a + (m - 1 : ℕ) * b by positivity) hb (2 * m + 3)
      rw [show 2 * m + 3 - 2 = 2 * m + 1 by omega] at h
      have he : a + ((m - 1 : ℕ) : ℝ) * b + b = a + (m : ℝ) * b := by
        rw [Nat.cast_sub (by omega : 1 ≤ m)]
        push_cast
        ring
      rwa [he] at h
    · rw [ite_eq_right hm]
  have hG (m : ℕ) : T m ≤ (lam0 * c ^ 3) * ρ ^ m := by
    let d := 2 * m + 3
    have hf : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have harg : a + (m : ℝ) * b ≤ ((d : ℝ) / 2) * b := by
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      dsimp [d, a, b]
      push_cast
      linarith
    have hpow : (a + (m : ℝ) * b) ^ d / (d.factorial : ℝ) ≤ c ^ d := calc
      _ ≤ (((d : ℝ) / 2) * b) ^ d / (d.factorial : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) harg d) hf.le
      _ = ((d : ℝ) ^ d / d.factorial) * (b / 2) ^ d := by
        rw [show ((d : ℝ) / 2) * b = (d : ℝ) * (b / 2) by ring, mul_pow]
        ring
      _ ≤ exp (d : ℝ) * (b / 2) ^ d :=
        mul_le_mul_of_nonneg_right (pow_div_factorial_le_exp _ hd _) (by positivity)
      _ = (b * (exp 1 / 2)) ^ d := by
        rw [show exp (d : ℝ) = exp 1 ^ d by rw [← exp_nat_mul, mul_one], ← mul_pow]
        congr 1
        ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hbc d
    calc
      _ ≤ _ := hT m
      _ ≤ lam0 * lam ^ m * c ^ d := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by simp only [d, ρ, mul_pow, pow_add, pow_mul]; ring
  have hsG := (summable_geometric_of_lt_one hρ0 hρ1).mul_left (lam0 * c ^ 3)
  have hs := hsG.of_nonneg_of_le hT0 hG
  have htail : ∑' m, T (m + 40) ≤ lam0 * c ^ 3 * ρ ^ 40 / (1 - ρ) := by
    have hG' := (summable_geometric_of_lt_one hρ0 hρ1).mul_left (lam0 * c ^ 3 * ρ ^ (40 : ℕ))
    have hf (m : ℕ) := hG (m + 40)
    have he (m : ℕ) : (lam0 * c ^ 3) * ρ ^ (m + 40) =
        (lam0 * c ^ 3 * ρ ^ (40 : ℕ)) * ρ ^ m := by rw [pow_add]; ring
    have hle := ((summable_nat_add_iff 40).mpr hs).tsum_le_tsum
      (fun m => (hf m).trans_eq (he m)) hG'
    simpa only [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv] using hle
  have hheadq : (∑ m ∈ range 40, brun_upper_ten_error875 m) +
      (1.263 : ℚ) * (0.6862 : ℚ) ^ 3 * ((1.657 : ℚ) * (0.6862 : ℚ) ^ 2) ^ 40 /
        (1 - (1.657 : ℚ) * (0.6862 : ℚ) ^ 2) ≤ (0.014 : ℚ) := by decide +kernel
  have hhead := (Rat.cast_le (K := ℝ)).mpr hheadq
  push_cast at hhead
  norm_num [lam0, c, ρ, lam] at hhead ⊢
  calc
    _ ≤ ∑' m, T m := hs.sum_le_tsum _ (fun i _ => hT0 i)
    _ = (∑ m ∈ range 40, T m) + ∑' m, T (m + 40) := (hs.sum_add_tsum_nat_add 40).symm
    _ ≤ (∑ m ∈ range 40, T m) + lam0 * c ^ 3 * ρ ^ 40 / (1 - ρ) := add_le_add_right htail _
    _ ≤ _ := by convert hhead using 1 <;> norm_num [T, lam0, c, ρ, lam]

/-- The shifted Brun sieve with even starting cap two has a relative
main term error below 0.014. The first eight extensions preserve the
restriction on the prime count in the earlier prefix. -/
theorem brun_shifted_dev875 :
    ∃ Y : ℝ, 2 < Y ∧ ∀ (z : ℝ) (Q : Finset ℕ) (n : ℕ), 1 < z →
      (∀ p ∈ Q, p.Prime ∧ 2 < p ∧ (p : ℝ) < z) →
      (∀ j ≤ n, Y ≤ z ^ ((0.89 : ℝ) * (0.777 : ℝ) ^ j)) →
      let P (j : ℕ) := Q.filter (fun p : ℕ => z ^ ((0.89 : ℝ) * (0.777 : ℝ) ^ j) ≤ (p : ℝ))
      |wMain (P n) (fun S =>
        if ∀ j ∈ range (n + 1), (S ∩ P j).card ≤ 2 + 2 * j then (-1 : ℝ) ^ S.card else 0)
        (fun p => if 2 < p then 2 / (p : ℝ) else 0) /
        (∏ p ∈ P n, (1 - 2 / (p : ℝ))) - 1| ≤ (0.014 : ℝ) := by
  obtain ⟨Y, hY, hs⟩ := brun_shifted_bands875 (a := 0.89) (q := 0.777)
    (K0 := 1.2625) (K := 1.6565) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hl0 : log (1.2625 : ℝ) ≤ 0.2332 := by
    have h := log_div_le_sum_range_add (x := (21 / 181 : ℝ)) (by norm_num) (by norm_num) 5
    norm_num [sum_range_succ] at h ⊢
    linarith
  have hl : log (1.6565 : ℝ) ≤ 0.5048 := by
    have h := log_div_le_sum_range_add (x := (1313 / 5313 : ℝ)) (by norm_num) (by norm_num) 5
    norm_num [sum_range_succ] at h ⊢
    linarith
  refine ⟨Y, hY, ?_⟩
  intro z Q n hz hQ hzY
  let P (j : ℕ) := Q.filter (fun p : ℕ => z ^ ((0.89 : ℝ) * (0.777 : ℝ) ^ j) ≤ (p : ℝ))
  let x (p : ℕ) : ℝ := if 2 < p then 2 / (p : ℝ) else 0
  let V (j : ℕ) : ℝ := ∏ p ∈ P j, (1 - x p)
  let E (j : ℕ) : ℝ := (brun_upper_ten_error875 j : ℝ)
  let old (j : ℕ) : ℝ := 0.2332 + (j : ℝ) * 0.5048
  have hx0 (p : ℕ) : 0 ≤ x p := by by_cases hp : 2 < p <;> simp [x, hp, div_nonneg]
  have hx1 (p : ℕ) : x p < 1 := by
    by_cases hp : 2 < p
    · have hp' : (2 : ℝ) < p := by exact_mod_cast hp
      simpa only [x, ite_eq_left hp] using (div_lt_one (by linarith : (0 : ℝ) < p)).mpr hp'
    · simp [x, hp]
  have hX (p : ℕ) (hp : p ∈ Q) : x p = 2 / (p : ℝ) := ite_eq_left (hQ p hp).2.1
  have hV (j : ℕ) : V j = ∏ p ∈ P j, (1 - 2 / (p : ℝ)) :=
    prod_congr rfl fun p hp => by rw [hX p (mem_filter.mp hp).1]
  have hVp (j : ℕ) : 0 < V j := prod_pos fun p _ => sub_pos.mpr (hx1 p)
  obtain ⟨hP, hm, hnew⟩ := hs z Q n hz hQ hzY
  have hmass (j : ℕ) (hj : j ≤ n) : (∑ p ∈ P j, x p) ≤ old j := by
    rw [sum_congr rfl (fun p hp => hX p (mem_filter.mp hp).1)]
    exact (hm j hj).2.trans (add_le_add hl0 (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg j)))
  have hvol (j : ℕ) (hj : j ≤ n) : (V j)⁻¹ ≤ (1.263 : ℝ) * (1.657 : ℝ) ^ j := by
    rw [hV j, ← prod_inv_distrib]
    exact (hm j hj).1.trans (by gcongr <;> norm_num)
  have hmassNew (j : ℕ) (hj : j < n) : (∑ p ∈ P (j + 1) \ P j, x p) ≤ (0.5048 : ℝ) := by
    rw [sum_congr rfl (fun p hp => hX p (mem_filter.mp (mem_sdiff.mp hp).1).1)]
    exact (hnew j hj).trans hl
  have hbase : esymm x (P 0) (2 + 1) / V 0 ≤ E 0 := by
    have h := factorial_mul_esymm_le x hx0 (P 0) 3
    have hf : (0 : ℝ) < (3 : ℕ).factorial := by norm_num
    have he : esymm x (P 0) 3 ≤ (∑ p ∈ P 0, x p) ^ 3 / ((3 : ℕ).factorial : ℝ) :=
      (le_div_iff₀ hf).mpr (by rw [mul_comm]; exact h)
    have hs := hmass 0 (by omega)
    have hv := hvol 0 (by omega)
    simp only [old, Nat.cast_zero, zero_mul, add_zero] at hs
    simp only [pow_zero, mul_one] at hv
    rw [div_eq_mul_inv]
    calc
      _ ≤ (0.2332 : ℝ) ^ 3 / ((3 : ℕ).factorial : ℝ) * 1.263 :=
        mul_le_mul (he.trans (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (sum_nonneg fun p _ => hx0 p) hs 3) hf.le)) hv
          (inv_nonneg.mpr (hVp 0).le) (by positivity)
      _ = _ := by unfold E; rw [brun_upper_ten_error_cast875]; norm_num
  have hstep (j : ℕ) (hj : j < n) :
      (∑ k ∈ range (2 + 2 * (j + 1) - 1), (old j ^ k / (k.factorial : ℝ)) *
        ((0.5048 : ℝ) ^ (2 + 2 * (j + 1) - k + 1) /
          ((2 + 2 * (j + 1) - k + 1).factorial : ℝ))) / V (j + 1) ≤ E (j + 1) := by
    let m := j + 1
    let d := 2 * m + 3
    let S := ∑ k ∈ range (d - 2), (old j ^ k / (k.factorial : ℝ)) *
      ((0.5048 : ℝ) ^ (d - k) / ((d - k).factorial : ℝ))
    have hS : 0 ≤ S := by dsimp [S, old]; positivity
    have he (k : ℕ) (hk : k ∈ range (d - 2)) : 2 + 2 * (j + 1) - k + 1 = d - k := by
      dsimp [d, m] at *
      have := mem_range.mp hk
      omega
    have heq : (∑ k ∈ range (2 + 2 * (j + 1) - 1), (old j ^ k / (k.factorial : ℝ)) *
        ((0.5048 : ℝ) ^ (2 + 2 * (j + 1) - k + 1) /
          ((2 + 2 * (j + 1) - k + 1).factorial : ℝ))) = S := by
      rw [show 2 + 2 * (j + 1) - 1 = d - 2 by dsimp [d, m]; omega]
      exact sum_congr rfl (fun k hk => by rw [he k hk])
    rw [heq, div_eq_mul_inv]
    apply (mul_le_mul_of_nonneg_left (hvol m (by omega)) hS).trans
    have hv (q : ℝ) : q * (1.263 * (1.657 : ℝ) ^ m) = 1.263 * (1.657 : ℝ) ^ m * q :=
      mul_comm _ _
    rw [hv]
    dsimp only [E]
    rw [brun_upper_ten_error_cast875]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    split_ifs with hm
    · have hdm : d - 2 = 2 * m + 1 := by dsimp [d]; omega
      simp only [S, old, hdm, d, m, Nat.add_sub_cancel_right]
      exact le_rfl
    · have h := brun_factorial_prefix_le875 (show 0 ≤ old j by dsimp [old]; positivity)
        (by norm_num : (0 : ℝ) ≤ 0.5048) d
      have he : old j + 0.5048 = 0.2332 + (m : ℝ) * 0.5048 := by dsimp [old, m]; push_cast; ring
      simpa only [S, d, he] using h
  have h := brun_refined_nested875 x hx0 hx1 P hP 2 n old (fun _ => 0.5048) E hbase
    (fun j hj => hmass j hj.le) hmassNew hstep
  rw [show (∏ p ∈ P n, (1 - x p)) = V n from rfl, hV] at h
  exact h.trans (brun_upper_ten_error_sum875 (n + 1))

set_option maxHeartbeats 1700000 in
/-- A shorter first band and the refined first-omission estimate
give the exponent ten upper count of P0072 p. 63. -/
theorem brun_seed_upper10_strict875 {T : ℝ} (hT : 0 < T)
    (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (#{i ∈ TogashiUchiyamaSection5.Aset N |
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) →
          ¬ p ∣ i * (N - i)} : ℝ) < 101.6 * M T N := by
  let a : ℝ := 0.89
  let q : ℝ := 0.777
  let u : ℝ := 10
  let r : ℕ := 2
  let L := (r : ℝ) + 2 * a / (1 - q)
  let θ : ℝ := 0.10001
  let δ := (1 - θ * L) / 2
  have ha : 0 < a := by norm_num [a]
  have ha1 : a < 1 := by norm_num [a]
  have hq : 0 < q := by norm_num [q]
  have hq1 : q < 1 := by norm_num [q]
  have hL : 0 < L := by norm_num [L, r, a, q]
  have hδ : 0 < δ := by norm_num [δ, θ, L, r, a, q]
  have hu : 0 < u := by norm_num [u]
  have hθu : 1 / u < θ := by norm_num [u, θ]
  obtain ⟨Y, hY, hdev⟩ := brun_shifted_dev875
  let z (N : ℕ) : ℝ := (⌊(N : ℝ) ^ (1 / u)⌋₊ : ℝ) + 1
  let Q (N : ℕ) := (TogashiUchiyamaConvex.oddPr ⌊(N : ℝ) ^ (1 / u)⌋₊).filter (fun p => ¬ p ∣ N)
  let B : ℝ := ∏ p ∈ Nat.primesLE ⌈Y ^ (1 / q)⌉₊, (p : ℝ)
  have hB : 0 ≤ B := prod_nonneg fun _ _ => Nat.cast_nonneg _
  have hzlow (N : ℕ) : (N : ℝ) ^ (1 / u) < z N := Nat.lt_floor_add_one _
  have hzlarge : ∀ᶠ N : ℕ in atTop, Y ≤ z N ^ a := by
    have H := (tendsto_rpow_atTop (mul_pos (one_div_pos.mpr hu) ha)).comp tendsto_natCast_atTop_atTop
    filter_upwards [H.eventually_ge_atTop Y] with N hN
    change Y ≤ (N : ℝ) ^ (1 / u * a) at hN
    rw [rpow_mul (Nat.cast_nonneg N)] at hN
    exact hN.trans (rpow_le_rpow (rpow_nonneg (Nat.cast_nonneg N) _) (hzlow N).le ha.le)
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
        (∏ p ∈ Q N, (1 - 2 / (p : ℝ))) - 1| ≤ (0.014 : ℝ) := by
    filter_upwards [hzlarge, hzupper, hBupper, eventually_ge_atTop (2 : ℕ)]
      with N hYz hzN hBN hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hz1 : 1 < z N :=
      (one_le_rpow hN1.le (one_div_pos.mpr hu).le).trans_lt (hzlow N)
    obtain ⟨n, hlarge, hlast⟩ := brun_shifted_terminal875 hz1 ha hq hq1 (by linarith) hYz
    let t (j : ℕ) := z N ^ (a * q ^ j)
    let P (j : ℕ) := (Q N).filter (fun p : ℕ => t j ≤ (p : ℝ))
    let c (j : ℕ) := ⌈t j⌉₊ - 1
    let J := range (n + 1)
    have hmon : Monotone P := by
      intro i j hij
      have hpow : q ^ j ≤ q ^ i := by
        rw [show j = i + (j - i) by omega, pow_add]
        exact mul_le_of_le_one_right (pow_nonneg hq.le _) (pow_le_one₀ hq.le hq1.le)
      intro p hp
      exact mem_filter.mpr ⟨(mem_filter.mp hp).1,
        (rpow_le_rpow_of_exponent_le hz1.le (mul_le_mul_of_nonneg_left hpow ha.le)).trans
          (mem_filter.mp hp).2⟩
    have hQ (p : ℕ) (hp : p ∈ Q N) :
        p.Prime ∧ 2 < p ∧ (p : ℝ) < z N ∧ ¬ p ∣ N := by
      simp only [Q, TogashiUchiyamaConvex.oddPr, mem_filter, mem_range] at hp
      have hcut : (p : ℝ) < z N := by dsimp [z]; exact_mod_cast hp.1.1
      exact ⟨hp.1.2.1, hp.1.2.2, hcut, hp.2⟩
    have hce (j : ℕ) (hj : j ∈ J) (p : ℕ) : c j < p ↔ t j ≤ (p : ℝ) := by
      have ht := hlarge j (by have := mem_range.mp hj; omega)
      have hceil : 0 < ⌈t j⌉₊ := Nat.ceil_pos.mpr (show 0 < t j by linarith)
      exact (show c j < p ↔ ⌈t j⌉₊ ≤ p by dsimp [c]; omega).trans Nat.ceil_le
    have hsup (S : Finset ℕ) (hSQ : S ⊆ Q N)
        (hC : ∀ j ∈ J, (S.filter (c j < ·)).card ≤ r + 2 * j) :
        ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 - δ) := by
      have hs := brun_shifted_small_support875 hz1 ha ha1.le hq hq1 S r n hlast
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
    have hfull := brun_full_relative875 X hX0 hX1 hPsub
      (fun S => ∀ j ∈ J, (S ∩ P j).card ≤ r + 2 * j)
    rw [hPW, hVQ] at hfull
    have hdev' := hdev (z N) (Q N) n hz1 (fun p hp =>
      ⟨(hQ p hp).1, (hQ p hp).2.1, (hQ p hp).2.2.1⟩) hlarge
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
    have hrel : |W / (∏ p ∈ Q N, (1 - 2 / (p : ℝ))) - 1| ≤ (0.014 : ℝ) := by
      rw [hfull]
      exact hdev'
    exact ⟨J, c, hsup, hrel⟩
  let η : ℝ := 0.1
  have hη : 0 < η := by norm_num [η]
  have hc := brun_count_of_supported875 r hT hu hδ hη hTpaper hWeights
  filter_upwards [hc, section5_size_inputs hT hη] with N hN hsize hEven
  have hM : 0 < M T N := by linarith [hsize.2]
  have hb := hN hEven
  norm_num [r, u] at hb ⊢
  nlinarith only [hb, hM]

/-- The same count with an arbitrary positive relative error at exponent 10. -/
theorem brun_seed_upper10_count875 {T η : ℝ} (hT : 0 < T) (hη : 0 < η)
    (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (#{i ∈ TogashiUchiyamaSection5.Aset N |
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) →
          ¬ p ∣ i * (N - i)} : ℝ) ≤ (101.6 + η) * M T N := by
  filter_upwards [brun_seed_upper10_strict875 hT hTpaper, lower_sieve_setup T hT] with N hN hM hEven
  have hb := hN hEven
  nlinarith only [hb, mul_nonneg hη.le hM]

end LeanLab.AlmostPrimeSums

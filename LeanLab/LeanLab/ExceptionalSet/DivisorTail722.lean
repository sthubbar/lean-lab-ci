import LeanLab.ExceptionalSet.DivisorEnvelope722

/-!
P0082 page 359 display 15. Variable power divisor tails.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task722

open Real Finset
open LeanLab.ExceptionalSet.Feed1122DivisorEnvelope

/-- Integral comparison for a variable positive tail power. -/
theorem sum_range_rpow_tail (u : ℝ) (hu0 : 3 / 4 ≤ u) (hu1 : u ≤ 1) (J n : ℕ) (hJ : 1 ≤ J) :
    ∑ i ∈ range n, ((J : ℝ) + ((i + 1 : ℕ) : ℝ)) ^ (-(1 + u)) ≤
      4 / 3 * (J : ℝ) ^ (-u) := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-(1 + u))) (Set.Icc (J : ℝ) (J + n)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hJ0 hx.1) hxy (by linarith)
  have h := hanti.sum_le_integral
  beta_reduce at h
  have hint : ∫ x in (J : ℝ)..(J + n), x ^ (-(1 + u)) =
      (((J : ℝ) + n) ^ (-(1 + u) + 1) - (J : ℝ) ^ (-(1 + u) + 1)) /
        (-(1 + u) + 1) := by
    apply integral_rpow
    right
    refine ⟨by linarith, ?_⟩
    rw [Set.uIcc_of_le (by linarith)]
    intro h0
    exact absurd h0.1 (by linarith)
  rw [hint] at h
  have eu : -(1 + u) + 1 = -u := by ring
  rw [eu] at h
  have hu : 0 < u := by linarith
  have hp : 0 ≤ ((J : ℝ) + n) ^ (-u) := by positivity
  have hJp : 0 ≤ (J : ℝ) ^ (-u) := by positivity
  have he : (((J : ℝ) + n) ^ (-u) - (J : ℝ) ^ (-u)) / (-u) =
      ((J : ℝ) ^ (-u) - ((J : ℝ) + n) ^ (-u)) / u := by ring
  rw [he] at h
  have hc : (J : ℝ) ^ (-u) / u ≤ 4 / 3 * (J : ℝ) ^ (-u) := by
    apply (div_le_iff₀ hu).2
    nlinarith
  exact h.trans ((div_le_div_of_nonneg_right (by linarith) hu.le).trans hc)

/-- The integer tail of a power between minus two and minus seven quarters. -/
theorem sum_filter_gt_nat_tail (u : ℝ) (hu0 : 3 / 4 ≤ u) (hu1 : u ≤ 1) (J Q : ℕ) (hJ : 1 ≤ J) :
    ∑ j ∈ (Icc 1 Q).filter (fun j : ℕ => J < j), (j : ℝ) ^ (-(1 + u)) ≤
      4 / 3 * (J : ℝ) ^ (-u) := by
  have hinj : Set.InjOn (fun i => J + (i + 1)) (range Q : Set ℕ) := by
    intro x _ y _ hxy
    simp only at hxy
    omega
  calc _ ≤ ∑ j ∈ (range Q).image (fun i => J + (i + 1)), (j : ℝ) ^ (-(1 + u)) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro j hj
          simp only [mem_filter, mem_Icc] at hj
          rw [mem_image]
          exact ⟨j - J - 1, by simp only [mem_range]; omega, by omega⟩
        · intro j _ _
          positivity
    _ = ∑ i ∈ range Q, ((J + (i + 1) : ℕ) : ℝ) ^ (-(1 + u)) := sum_image hinj
    _ = ∑ i ∈ range Q, ((J : ℝ) + ((i + 1 : ℕ) : ℝ)) ^ (-(1 + u)) := by
        apply sum_congr rfl
        intro i _
        rw [Nat.cast_add J (i + 1)]
    _ ≤ _ := sum_range_rpow_tail u hu0 hu1 J Q hJ

/-- The real tail of the same power, with an absolute constant. -/
theorem sum_filter_gt_rpow_tail (u : ℝ) (hu0 : 3 / 4 ≤ u) (hu1 : u ≤ 1) (y : ℝ) (hy : 0 < y) (Q : ℕ) :
    ∑ j ∈ (Icc 1 Q).filter (fun j : ℕ => y < (j : ℝ)), (j : ℝ) ^ (-(1 + u)) ≤
      3 * y ^ (-u) := by
  have hnn : ∀ j : ℕ, (0 : ℝ) ≤ (j : ℝ) ^ (-(1 + u)) := fun j => by positivity
  rcases lt_or_ge y 1 with hy1 | hy1
  · have hsub : (Icc 1 Q).filter (fun j : ℕ => y < (j : ℝ)) ⊆
        insert 1 ((Icc 1 Q).filter (fun j : ℕ => 1 < j)) := by
      intro j hj
      simp only [mem_filter, mem_Icc] at hj
      rw [mem_insert, mem_filter, mem_Icc]
      by_cases h1 : j = 1
      · left
        exact h1
      · right
        exact ⟨hj.1, by omega⟩
    have hnot : (1 : ℕ) ∉ (Icc 1 Q).filter (fun j : ℕ => 1 < j) := by simp
    have hrest := sum_filter_gt_nat_tail u hu0 hu1 1 Q le_rfl
    have hy3 : 1 ≤ y ^ (-u) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy hy1.le (by linarith)
    simp only [Nat.cast_one, Real.one_rpow] at hrest
    calc _ ≤ ∑ j ∈ insert 1 ((Icc 1 Q).filter (fun j : ℕ => 1 < j)), (j : ℝ) ^ (-(1 + u)) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hnn j)
      _ = 1 + ∑ j ∈ (Icc 1 Q).filter (fun j : ℕ => 1 < j), (j : ℝ) ^ (-(1 + u)) := by
          rw [sum_insert hnot]
          simp
      _ ≤ 3 * y ^ (-u) := by linarith
  · set J := ⌊y⌋₊ with hJdef
    have hJ1 : 1 ≤ J := Nat.le_floor (by exact_mod_cast hy1)
    have hJy : (J : ℝ) ≤ y := Nat.floor_le hy.le
    have hyJ : y < J + 1 := Nat.lt_floor_add_one y
    have hsub : (Icc 1 Q).filter (fun j : ℕ => y < (j : ℝ)) ⊆ (Icc 1 Q).filter (fun j : ℕ => J < j) := by
      intro j hj
      simp only [mem_filter] at hj ⊢
      refine ⟨hj.1, ?_⟩
      exact_mod_cast lt_of_le_of_lt hJy hj.2
    have hmain := sum_filter_gt_nat_tail u hu0 hu1 J Q hJ1
    have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
    have hy2 : y / 2 ≤ J := by linarith
    have hpow : (J : ℝ) ^ (-u) ≤ (y / 2) ^ (-u) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hy2 (by linarith)
    have hsplit : (y / 2) ^ (-u) =
        y ^ (-u) * (1 / 2 : ℝ) ^ (-u) := by
      rw [div_eq_mul_one_div, Real.mul_rpow hy.le (by linarith)]
    have hhalf : (1 / 2 : ℝ) ^ (-u) ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_ge (x := (1 / 2 : ℝ)) (by linarith) (by linarith)
        (show (-1 : ℝ) ≤ -u by linarith)
      have e : (1 / 2 : ℝ) ^ (-1 : ℝ) = 2 := by rw [Real.rpow_neg_one]; norm_num
      linarith
    have hypos : 0 ≤ y ^ (-u) := by positivity
    rw [hsplit] at hpow
    calc _ ≤ ∑ j ∈ (Icc 1 Q).filter (fun j : ℕ => J < j), (j : ℝ) ^ (-(1 + u)) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hnn j)
      _ ≤ 4 / 3 * (J : ℝ) ^ (-u) := hmain
      _ ≤ 4 / 3 * (y ^ (-u) * 2) := by nlinarith
      _ ≤ 3 * y ^ (-u) := by nlinarith

/-- The divisor tail from a pointwise Euler function bound. -/
theorem tail_bound_rpow (u : ℝ) (hu0 : 3 / 4 ≤ u) (hu1 : u ≤ 1) (A P : ℝ) (hA : 0 ≤ A) (hP : 0 < P) (r M : ℕ) (hr : 1 ≤ r) (hM : 1 ≤ M)
    (hcop : Nat.Coprime M r)
    (hB : ∀ n : ℕ, 1 ≤ n → (n : ℝ) / n.totient ≤ A * (n : ℝ) ^ ((1 - u) / 2)) :
    (r : ℝ) * ∑' q : ℕ, (if P < (q : ℝ) ∧ r ∣ q then
        1 / ((q.totient : ℝ) * ((q / Nat.gcd M q).totient : ℝ)) else 0)
      ≤ 3 * A ^ 2 * (M.divisors.card : ℝ) * P ^ (-u) := by
  set K := 3 * A ^ 2 * (M.divisors.card : ℝ) * P ^ (-u) with hKdef
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hK : 0 ≤ K := by positivity
  have hfin : ∀ Q : ℕ, ∑ q ∈ (Icc 1 Q).filter (fun q : ℕ => r ∣ q ∧ P < (q : ℝ)),
      1 / ((q.totient : ℝ) * ((q / Nat.gcd M q).totient : ℝ)) ≤ K / r := by
    intro Q
    set T := (Icc 1 Q).filter (fun q : ℕ => r ∣ q ∧ P < (q : ℝ)) with hT
    have key : ∀ q ∈ T, 1 / ((q.totient : ℝ) * ((q / Nat.gcd M q).totient : ℝ)) ≤
        A ^ 2 * ((Nat.gcd M q : ℝ) * (q : ℝ) ^ (-(1 + u))) := by
      intro q hq
      simp only [hT, mem_filter, mem_Icc] at hq
      obtain ⟨⟨hq1, _⟩, _, _⟩ := hq
      have hg1 : 1 ≤ Nat.gcd M q := Nat.gcd_pos_of_pos_left _ (by omega)
      have hlg : q / Nat.gcd M q * Nat.gcd M q = q :=
        Nat.div_mul_cancel (Nat.gcd_dvd_right M q)
      set g := Nat.gcd M q
      set l := q / g
      have hl1 : 1 ≤ l := by
        rcases Nat.eq_zero_or_pos l with h0 | h0
        · rw [h0] at hlg
          omega
        · exact h0
      have hlq : l ≤ q := Nat.div_le_self q g
      have hφq : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
      have hφl : (0 : ℝ) < l.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
      have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
      have hg0 : (0 : ℝ) < g := by exact_mod_cast hg1
      have hlgR : (l : ℝ) * g = q := by exact_mod_cast hlg
      have e : 1 / ((q.totient : ℝ) * (l.totient : ℝ)) =
          ((q : ℝ) / q.totient) * ((l : ℝ) / l.totient) * ((g : ℝ) * (1 / (q : ℝ) ^ 2)) := by
        rw [← hlgR]
        field_simp
      have b1 : (q : ℝ) / q.totient ≤ A * (q : ℝ) ^ ((1 - u) / 2) := hB q hq1
      have b2 : (l : ℝ) / l.totient ≤ A * (q : ℝ) ^ ((1 - u) / 2) :=
        le_trans (hB l hl1) (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hl0.le
          (by exact_mod_cast hlq) (by linarith)) hA)
      have hpow : (q : ℝ) ^ ((1 - u) / 2) * (q : ℝ) ^ ((1 - u) / 2) * (1 / (q : ℝ) ^ 2) =
          (q : ℝ) ^ (-(1 + u)) := by
        have h2 : (1 : ℝ) / (q : ℝ) ^ 2 = (q : ℝ) ^ (-(2 : ℝ)) := by
          rw [Real.rpow_neg hq0.le, Real.rpow_two, one_div]
        rw [h2, ← Real.rpow_add hq0, ← Real.rpow_add hq0]
        congr 1
        ring
      rw [e]
      have hw : 0 ≤ (g : ℝ) * (1 / (q : ℝ) ^ 2) := by positivity
      calc ((q : ℝ) / q.totient) * ((l : ℝ) / l.totient) * ((g : ℝ) * (1 / (q : ℝ) ^ 2))
          ≤ (A * (q : ℝ) ^ ((1 - u) / 2)) * (A * (q : ℝ) ^ ((1 - u) / 2)) *
              ((g : ℝ) * (1 / (q : ℝ) ^ 2)) := by
            apply mul_le_mul_of_nonneg_right _ hw
            exact mul_le_mul b1 b2 (by positivity) (by positivity)
        _ = A ^ 2 * ((g : ℝ) * ((q : ℝ) ^ ((1 - u) / 2) * (q : ℝ) ^ ((1 - u) / 2) *
              (1 / (q : ℝ) ^ 2))) := by ring
        _ = _ := by rw [hpow]
    have hsum1 : ∑ q ∈ T, 1 / ((q.totient : ℝ) * ((q / Nat.gcd M q).totient : ℝ)) ≤
        A ^ 2 * ∑ q ∈ T, (Nat.gcd M q : ℝ) * (q : ℝ) ^ (-(1 + u)) := by
      rw [mul_sum]
      exact sum_le_sum key
    have hsum2 := sum_gcd_mul_le M r hM hcop T (fun q hq => (mem_filter.1 hq).2.1)
      (fun q => (q : ℝ) ^ (-(1 + u))) (fun q => by positivity)
    have hinner : ∀ d ∈ M.divisors,
        (d : ℝ) * ∑ q ∈ T.filter (fun q => d * r ∣ q), (q : ℝ) ^ (-(1 + u)) ≤
          3 * P ^ (-u) / r := by
      intro d hd
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
      set a := d * r with ha
      have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.2 (by positivity)
      have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
      have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
      have hsub : T.filter (fun q => a ∣ q) ⊆
          (Icc 1 Q).filter (fun q : ℕ => a ∣ q ∧ P < (q : ℝ)) := by
        intro q hq
        simp only [hT, mem_filter] at hq ⊢
        exact ⟨hq.1.1, hq.2, hq.1.2.2⟩
      have h1 : ∑ q ∈ T.filter (fun q => a ∣ q), (q : ℝ) ^ (-(1 + u)) ≤
          ∑ q ∈ (Icc 1 Q).filter (fun q : ℕ => a ∣ q ∧ P < (q : ℝ)), (q : ℝ) ^ (-(1 + u)) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by positivity)
      have h2 := sum_filter_dvd_le a Q ha1 (fun q : ℕ => P < (q : ℝ))
        (fun q => (q : ℝ) ^ (-(1 + u))) (fun q => by positivity)
      have h3 : ∑ j ∈ (Icc 1 Q).filter (fun j : ℕ => P < ((a * j : ℕ) : ℝ)),
          ((a * j : ℕ) : ℝ) ^ (-(1 + u)) =
          (a : ℝ) ^ (-(1 + u)) *
            ∑ j ∈ (Icc 1 Q).filter (fun j : ℕ => P / a < (j : ℝ)), (j : ℝ) ^ (-(1 + u)) := by
        rw [mul_sum]
        apply sum_congr
        · apply filter_congr
          intro j _
          rw [Nat.cast_mul, div_lt_iff₀ ha0, mul_comm]
        · intro j _
          rw [Nat.cast_mul, Real.mul_rpow ha0.le (Nat.cast_nonneg j)]
      have h4 := sum_filter_gt_rpow_tail u hu0 hu1 (P / a) (by positivity) Q
      have h5 : (a : ℝ) ^ (-(1 + u)) * (3 * (P / a) ^ (-u)) =
          3 * P ^ (-u) / a := by
        rw [Real.div_rpow hP.le ha0.le]
        have : (a : ℝ) ^ (-(1 + u)) = (a : ℝ) ^ (-u) * (a : ℝ) ^ (-1 : ℝ) := by
          rw [← Real.rpow_add ha0]
          congr 1
          ring
        rw [this, Real.rpow_neg_one]
        have : (0 : ℝ) < (a : ℝ) ^ (-u) := by positivity
        field_simp
      have hapos : (0 : ℝ) ≤ (a : ℝ) ^ (-(1 + u)) := by positivity
      have hchain : ∑ q ∈ T.filter (fun q => a ∣ q), (q : ℝ) ^ (-(1 + u)) ≤
          3 * P ^ (-u) / a := by
        calc _ ≤ _ := h1
          _ ≤ _ := h2
          _ = _ := h3
          _ ≤ (a : ℝ) ^ (-(1 + u)) * (3 * (P / a) ^ (-u)) :=
              mul_le_mul_of_nonneg_left h4 hapos
          _ = _ := h5
      calc (d : ℝ) * _ ≤ (d : ℝ) * (3 * P ^ (-u) / a) :=
            mul_le_mul_of_nonneg_left hchain hd0.le
        _ = 3 * P ^ (-u) / r := by
            rw [ha]
            push_cast
            field_simp
    have hsum3 : ∑ q ∈ T, (Nat.gcd M q : ℝ) * (q : ℝ) ^ (-(1 + u)) ≤
        (M.divisors.card : ℝ) * (3 * P ^ (-u) / r) := by
      refine hsum2.trans ?_
      calc _ ≤ ∑ d ∈ M.divisors, 3 * P ^ (-u) / r := sum_le_sum hinner
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    calc _ ≤ _ := hsum1
      _ ≤ A ^ 2 * ((M.divisors.card : ℝ) * (3 * P ^ (-u) / r)) :=
          mul_le_mul_of_nonneg_left hsum3 (by positivity)
      _ = K / r := by
          rw [hKdef]
          ring
  have htsum : ∑' q : ℕ, (if P < (q : ℝ) ∧ r ∣ q then
        1 / ((q.totient : ℝ) * ((q / Nat.gcd M q).totient : ℝ)) else 0) ≤ K / r := by
    refine tsum_le_of_sum_le' (by positivity) (fun s => ?_)
    rw [← sum_filter]
    refine le_trans ?_ (hfin (s.sup id))
    apply sum_le_sum_of_subset_of_nonneg
    · intro q hq
      simp only [mem_filter, mem_Icc] at hq ⊢
      obtain ⟨hqs, hPq, hrq⟩ := hq
      have hq0 : (0 : ℝ) < q := lt_trans hP hPq
      refine ⟨⟨?_, Finset.le_sup (f := id) hqs⟩, hrq, hPq⟩
      exact_mod_cast hq0
    · intro q _ _
      positivity
  calc (r : ℝ) * _ ≤ (r : ℝ) * (K / r) := mul_le_mul_of_nonneg_left htsum hr0.le
    _ = K := by field_simp


/-- P0082 page 359 display 15. The tail envelope has every positive power saving. -/
theorem tail_divisor_envelope :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (r : ℕ) (P : ℝ) (m : ℤ), 2 ≤ P → 1 ≤ r → (r : ℝ) ≤ P → 1 ≤ m → Int.gcd m r = 1 →
        (r : ℝ) * ∑' q : ℕ, (if P < (q : ℝ) ∧ r ∣ q then
            1 / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ)) else 0)
          ≤ C * (m.toNat.divisors.card : ℝ) * P ^ (ε - 1) := by
  intro ε hε
  let u : ℝ := max (3 / 4) (1 - ε / 2)
  have hu0 : 3 / 4 ≤ u := le_max_left _ _
  have hu1 : u < 1 := max_lt (by norm_num) (by linarith)
  have huε : 1 - ε / 2 ≤ u := le_max_right _ _
  obtain ⟨A, hA, hphi⟩ := totient_lower ((1 - u) / 2) (by linarith)
  have hA1 : 1 ≤ A := by
    have h := hphi 1 (by norm_num)
    norm_num at h
    exact h
  have hApos : 0 < A := by linarith
  refine ⟨3 * A ^ 2, by positivity, fun r P m hP hr _hrP hm hg => ?_⟩
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hB : ∀ n : ℕ, 1 ≤ n → (n : ℝ) / n.totient ≤ A * (n : ℝ) ^ ((1 - u) / 2) := by
    intro n hn
    have hφ : (0 : ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
    apply (div_le_iff₀ hφ).2
    have h := hphi n hn
    nlinarith
  have hM1 : 1 ≤ m.natAbs := Int.natAbs_pos.2 (by omega)
  have hcop : Nat.Coprime m.natAbs r := hg
  have hgq : ∀ q : ℕ, Int.gcd m (q : ℤ) = Nat.gcd m.natAbs q := fun q => rfl
  have hnat : ((m.natAbs : ℕ) : ℤ) = m := Int.natAbs_of_nonneg (by omega)
  have hto : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have habs : m.natAbs = m.toNat := by exact_mod_cast hnat.trans hto.symm
  rw [← habs]
  simp only [hgq]
  have hb := tail_bound_rpow u hu0 hu1.le A P hA hP0 r m.natAbs hr hM1 hcop hB
  have hp : P ^ (-u) ≤ P ^ (ε - 1) :=
    Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
  exact hb.trans (mul_le_mul_of_nonneg_left hp (by positivity))

end LeanLab.ExceptionalSet.Task722

#print axioms LeanLab.ExceptionalSet.Task722.sum_range_rpow_tail
#print axioms LeanLab.ExceptionalSet.Task722.sum_filter_gt_nat_tail
#print axioms LeanLab.ExceptionalSet.Task722.sum_filter_gt_rpow_tail
#print axioms LeanLab.ExceptionalSet.Task722.tail_bound_rpow
#print axioms LeanLab.ExceptionalSet.Task722.tail_divisor_envelope

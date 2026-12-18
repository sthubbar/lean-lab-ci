import LeanLab.Perelli1996.Definitions103

/-!
The Farey order and the subdivided Gallagher lengths in Perelli 1996.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Perelli1996.CharacterScales
open Real Filter Polynomial
open LeanLab.Perelli1996.Decomp88

/-- Page 480 and page 483. The square root Farey order is bounded between
the indicated powers throughout the polynomial window for large N. -/
theorem farey_order_between_powers (F : ℤ[X]) (hF : Admissible F) {ε B : ℝ}
    (hε : 0 < ε) (hB : 0 < B) :
    ∀ᶠ N : ℝ in atTop, ∀ H : ℝ,
      N ^ (1 / (3 * (F.natDegree : ℝ)) + ε) ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      ε ≤ 2 / 3 ∧ N ^ (1 / 6 + ε / 3) ≤ fareyOrder F N H B ∧
        fareyOrder F N H B ≤ N ^ (1 / 2 : ℝ) := by
  let k : ℝ := F.natDegree
  have hk : 1 ≤ k := by
    change (1 : ℝ) ≤ F.natDegree
    exact_mod_cast hF.1
  have hk0 : 0 < k := by linarith
  have hthird : 1 / (3 * k) * k = (1 : ℝ) / 3 := by field_simp
  filter_upwards [eventually_ge_atTop (Real.exp 1),
    (isLittleO_log_rpow_rpow_atTop (B / 4) (show 0 < ε / 3 by positivity)).bound
      (show (0 : ℝ) < 1 / 4 by norm_num)] with N hN hlog H hlo hup
  have hN1 : 1 < N := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hN
  have hN0 : 0 < N := zero_lt_one.trans hN1
  have hlog1 : 1 ≤ Real.log N := by simpa using Real.log_le_log (Real.exp_pos 1) hN
  have hlog0 : 0 < Real.log N := by linarith
  have hH0 := (Real.rpow_pos_of_pos hN0 _).trans_le hlo
  have heps := (Real.rpow_le_rpow_left_iff hN1).1 (hlo.trans hup)
  change 1 / (3 * k) + ε ≤ 1 / k at heps
  have he := (le_div_iff₀ hk0).1 heps
  rw [add_mul, hthird] at he
  have heps' : ε ≤ 2 / 3 := by
    linarith only [he, le_mul_of_one_le_right hε.le hk]
  refine ⟨heps', ?_, ?_⟩
  · have hHp := pow_le_pow_left₀ (Real.rpow_nonneg hN0.le _) hlo F.natDegree
    rw [← Real.rpow_mul_natCast hN0.le] at hHp
    change N ^ ((1 / (3 * k) + ε) * k) ≤ H ^ F.natDegree at hHp
    rw [add_mul, hthird] at hHp
    have hdegree : N ^ (1 / 3 + ε) ≤ H ^ F.natDegree :=
      (Real.rpow_le_rpow_of_exponent_le hN1.le
        (add_le_add_right (le_mul_of_one_le_right hε.le hk) _)).trans hHp
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog0.le _),
      abs_of_nonneg (Real.rpow_nonneg hN0.le _)] at hlog
    unfold fareyOrder
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    rw [show -B / 4 = -(B / 4) by ring, Real.rpow_neg hlog0.le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hlog0 _)]
    calc
      _ = (4 * Real.log N ^ (B / 4)) * N ^ (1 / 3 + 2 * (ε / 3)) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hN0.le]
        push_cast
        rw [show (1 / 6 + ε / 3) * 2 = (1 / 3 + 2 * (ε / 3)) by ring]
        ring
      _ ≤ N ^ (ε / 3) * N ^ (1 / 3 + 2 * (ε / 3)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = N ^ (1 / 3 + ε) := by rw [← Real.rpow_add hN0]; congr 1; ring
      _ ≤ _ := hdegree
  · have hHp := pow_le_pow_left₀ hH0.le hup F.natDegree
    rw [← Real.rpow_mul_natCast hN0.le] at hHp
    change H ^ F.natDegree ≤ N ^ (1 / k * k) at hHp
    rw [one_div_mul_cancel hk0.ne', Real.rpow_one] at hHp
    have hL : Real.log N ^ (-B / 4) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hlog1 (by linarith)
    have harg : H ^ F.natDegree * Real.log N ^ (-B / 4) ≤ N :=
      (mul_le_of_le_one_right (by positivity) hL).trans hHp
    unfold fareyOrder
    calc
      _ ≤ Real.sqrt N / 2 := div_le_div_of_nonneg_right (Real.sqrt_le_sqrt harg) (by norm_num)
      _ ≤ Real.sqrt N := by linarith [Real.sqrt_nonneg N]
      _ = _ := Real.sqrt_eq_rpow N

/-- Page 485 equation 25. The original window when below the cap and
the lengths in the subdivision band all satisfy the same dyadic geometry. -/
theorem subdivided_lengths (C ε : ℝ) (hC : 1 ≤ C) (hε : 0 < ε) (hε' : ε ≤ 2 / 3) :
    ∀ᶠ N : ℝ in atTop, ∀ Q : ℝ, N ^ (1 / 6 + ε / 3) ≤ Q →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ N ^ (1 / 2 : ℝ) →
        let D := ⌊N ^ (81 / 100 : ℝ) / 2⌋₊
        0 < D ∧ ∀ l : ℕ, ((q : ℝ) * Q / 4 ≤ l ∧ l < 2 * D) ∨ (D ≤ l ∧ l < 2 * D) →
          q ≤ l ∧ 12 * C ≤ (l : ℝ) ∧ (l : ℝ) ≤ N ^ (81 / 100 : ℝ) ∧
          (q : ℝ) * N ^ (1 / 4 : ℝ) ≤ (l : ℝ) ^ 2 ∧
          ∀ X : ℝ, N ^ (99 / 100 : ℝ) ≤ X → X ≤ C * N →
            6 * (l : ℝ) ≤ X ∧ (q : ℝ) ≤ (X / (3 * l)) ^ 3 ∧
            (q : ℝ) * (6 * X / l) ≤ X ^ (5 / 6 - ε / 5) := by
  let p : ℝ := 1 / 6 + ε / 5
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hp : p ≤ 3 / 10 := by dsimp [p]; linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).eventually_ge_atTop (48 * C),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 75)).eventually_ge_atTop 6,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).eventually_ge_atTop 16,
    (tendsto_rpow_atTop (show 0 < 2 * ε / 15 by positivity)).eventually_ge_atTop (24 * C),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).eventually_ge_atTop (24 * C)]
    with N hN h16 h75 h12 hεpow h100 Q hQlo q hq1 hqhalf
  let D := ⌊N ^ (81 / 100 : ℝ) / 2⌋₊
  change 0 < D ∧ _
  have hN0 : 0 < N := by linarith
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hq0 : (0 : ℝ) < q := by linarith
  have hQ16 : N ^ (1 / 6 : ℝ) ≤ Q :=
    (Real.rpow_le_rpow_of_exponent_le hN (by linarith)).trans hQlo
  have hQ4 : 4 ≤ Q := by linarith [h16.trans hQ16]
  have h81 : 48 * C ≤ N ^ (81 / 100 : ℝ) :=
    h16.trans (Real.rpow_le_rpow_of_exponent_le hN (by norm_num))
  have hDlo : N ^ (81 / 100 : ℝ) / 4 ≤ (D : ℝ) := by
    have hh := Nat.lt_floor_add_one (N ^ (81 / 100 : ℝ) / 2)
    change N ^ (81 / 100 : ℝ) / 2 < (D : ℝ) + 1 at hh
    linarith
  have hDhi : (D : ℝ) ≤ N ^ (81 / 100 : ℝ) / 2 := Nat.floor_le (by positivity)
  have hD : 0 < D := by exact_mod_cast (show (0 : ℝ) < D by linarith)
  refine ⟨hD, ?_⟩
  intro l hl
  have hlt : l < 2 * D := hl.elim And.right And.right
  have hltR : (l : ℝ) < 2 * (D : ℝ) := by exact_mod_cast hlt
  have hlhi : (l : ℝ) ≤ N ^ (81 / 100 : ℝ) := by linarith
  have h31 : 4 ≤ N ^ (31 / 100 : ℝ) :=
    (show 4 ≤ N ^ (1 / 6 : ℝ) by linarith).trans
      (Real.rpow_le_rpow_of_exponent_le hN (by norm_num))
  have h14 : 16 * N ^ (1 / 4 : ℝ) ≤ N ^ (1 / 3 : ℝ) := by
    calc
      _ ≤ N ^ (1 / 12 : ℝ) * N ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right h12 (by positivity)
      _ = _ := by rw [← Real.rpow_add hN0]; norm_num
  have hqquarter : 16 * ((q : ℝ) * N ^ (1 / 4 : ℝ)) ≤ N ^ (5 / 6 : ℝ) := by
    calc
      _ = (q : ℝ) * (16 * N ^ (1 / 4 : ℝ)) := by ring
      _ ≤ N ^ (1 / 2 : ℝ) * N ^ (1 / 3 : ℝ) :=
        mul_le_mul hqhalf h14 (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hN0]; norm_num
  have hlcore : (q : ℝ) ≤ l ∧ 12 * C ≤ (l : ℝ) ∧
      (q : ℝ) * N ^ (1 / 4 : ℝ) ≤ (l : ℝ) ^ 2 := by
    rcases hl with ⟨hLlo, _⟩ | ⟨hDl, _⟩
    · have hqmul : Q ≤ (q : ℝ) * Q := le_mul_of_one_le_left (by linarith) hqR
      have hqroot : N ^ (1 / 3 : ℝ) ≤ Q ^ 2 := by
        rw [show (1 / 3 : ℝ) = (1 / 6) * (2 : ℕ) by norm_num,
          Real.rpow_mul_natCast hN0.le]
        exact pow_le_pow_left₀ (by positivity) hQ16 2
      have hprod := mul_le_mul (le_mul_of_one_le_right hq0.le hqR)
        (h14.trans hqroot) (show 0 ≤ 16 * N ^ (1 / 4 : ℝ) by positivity)
        (show 0 ≤ (q : ℝ) * q by positivity)
      have hs := pow_le_pow_left₀ (show 0 ≤ (q : ℝ) * Q / 4 by positivity) hLlo 2
      refine ⟨?_, by linarith [h16.trans (hQ16.trans hqmul)], ?_⟩
      · linarith [mul_le_mul_of_nonneg_left hQ4 hq0.le]
      · nlinarith only [hprod, hs]
    · have hDlR : (D : ℝ) ≤ l := by exact_mod_cast hDl
      have hcap := hDlo.trans hDlR
      have hpow : 4 * (q : ℝ) ≤ N ^ (81 / 100 : ℝ) := by
        calc
          _ ≤ N ^ (31 / 100 : ℝ) * N ^ (1 / 2 : ℝ) :=
            mul_le_mul h31 hqhalf hq0.le (by positivity)
          _ = _ := by rw [← Real.rpow_add hN0]; norm_num
      have hsq := pow_le_pow_left₀ (show 0 ≤ N ^ (81 / 100 : ℝ) / 4 by positivity) hcap 2
      have hx : N ^ (5 / 6 : ℝ) ≤ (N ^ (81 / 100 : ℝ)) ^ 2 := by
        rw [← Real.rpow_mul_natCast hN0.le]
        exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
      exact ⟨by linarith, by linarith, by nlinarith only [hqquarter.trans hx, hsq]⟩
  obtain ⟨hql, hl12, hlsq⟩ := hlcore
  refine ⟨by exact_mod_cast hql, hl12, hlhi, hlsq, ?_⟩
  intro X hXlo hXhi
  have hX0 := (Real.rpow_pos_of_pos hN0 (99 / 100 : ℝ)).trans_le hXlo
  have hl0 : (0 : ℝ) < l := hq0.trans_le hql
  have h73 : 6 * (l : ℝ) * N ^ (1 / 6 : ℝ) ≤ X := by
    calc
      _ ≤ N ^ (1 / 75 : ℝ) * N ^ (81 / 100 : ℝ) * N ^ (1 / 6 : ℝ) := by gcongr
      _ = N ^ (99 / 100 : ℝ) := by rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; norm_num
      _ ≤ X := hXlo
  have h16one := Real.one_le_rpow hN (by norm_num : (0 : ℝ) ≤ 1 / 6)
  have h6l : 6 * (l : ℝ) ≤ X :=
    (le_mul_of_one_le_right (by positivity) h16one).trans h73
  have hroot : N ^ (1 / 6 : ℝ) ≤ X / (3 * (l : ℝ)) := by
    apply (le_div_iff₀ (by positivity)).2
    linarith only [h73, mul_nonneg (by positivity : 0 ≤ 3 * (l : ℝ))
      (Real.rpow_nonneg hN0.le (1 / 6 : ℝ))]
  have hcube : (q : ℝ) ≤ (X / (3 * (l : ℝ))) ^ 3 := by
    refine hqhalf.trans ?_
    rw [show (1 / 2 : ℝ) = (1 / 6) * (3 : ℕ) by norm_num, Real.rpow_mul_natCast hN0.le]
    exact pow_le_pow_left₀ (by positivity) hroot 3
  have hXp : X ^ p ≤ C * N ^ p := by
    refine (Real.rpow_le_rpow hX0.le hXhi hp0).trans ?_
    rw [Real.mul_rpow (by linarith) hN0.le]
    exact mul_le_mul_of_nonneg_right
      (by simpa using Real.rpow_le_rpow_of_exponent_le hC (show p ≤ 1 by linarith))
      (by positivity)
  have hXQ : 24 * X ^ p ≤ Q := by
    calc
      _ ≤ N ^ (2 * ε / 15) * N ^ p := by
        have h := mul_le_mul_of_nonneg_right hεpow (Real.rpow_nonneg hN0.le p)
        linarith only [mul_le_mul_of_nonneg_left hXp (by norm_num : (0 : ℝ) ≤ 24), h]
      _ = N ^ (1 / 6 + ε / 3) := by rw [← Real.rpow_add hN0]; dsimp [p]; congr 1; ring
      _ ≤ Q := hQlo
  have hX31 : 24 * X ^ p ≤ N ^ (31 / 100 : ℝ) := by
    calc
      _ ≤ N ^ (1 / 100 : ℝ) * N ^ p := by
        have h := mul_le_mul_of_nonneg_right h100 (Real.rpow_nonneg hN0.le p)
        linarith only [mul_le_mul_of_nonneg_left hXp (by norm_num : (0 : ℝ) ≤ 24), h]
      _ ≤ _ := by
        rw [← Real.rpow_add hN0]
        exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hqXp : 6 * (q : ℝ) * X ^ p ≤ l := by
    rcases hl with ⟨hLlo, _⟩ | ⟨hDl, _⟩
    · linarith only [mul_le_mul_of_nonneg_left hXQ hq0.le, hLlo]
    · have hDlR : (D : ℝ) ≤ l := by exact_mod_cast hDl
      have h := mul_le_mul hqhalf hX31 (by positivity : 0 ≤ 24 * X ^ p) (by positivity)
      rw [← Real.rpow_add hN0, show (1 / 2 + 31 / 100 : ℝ) = 81 / 100 by norm_num] at h
      linarith only [h, hDlo, hDlR]
  refine ⟨h6l, hcube, ?_⟩
  rw [show (q : ℝ) * (6 * X / l) = (6 * (q : ℝ) * X) / l by ring]
  apply (div_le_iff₀ hl0).2
  have hsum : p + (5 / 6 - ε / 5) = 1 := by dsimp [p]; ring
  calc
    _ = (6 * (q : ℝ) * X ^ p) * X ^ (5 / 6 - ε / 5) := by
      rw [mul_assoc (6 * (q : ℝ)), ← Real.rpow_add hX0, hsum, Real.rpow_one]
    _ ≤ _ := by
      rw [mul_comm (X ^ _)]
      exact mul_le_mul_of_nonneg_right hqXp (by positivity)

/-- At the upper Farey scale the unrefined clipped-end majorant has a
larger logarithmic power than the target in equation 25. -/
theorem clipped_majorant_exceeds_target (B K : ℝ) (hB : 0 < B) :
    ∀ᶠ N : ℝ in atTop, K * (N * Real.log N ^ (-B)) < N * Real.log N ^ (2 - B / 4) := by
  have hp : 0 < 2 + 3 * B / 4 := by linarith
  have hlarge := ((tendsto_rpow_atTop hp).comp Real.tendsto_log_atTop).eventually_gt_atTop K
  filter_upwards [eventually_gt_atTop (1 : ℝ), hlarge] with N hN hK
  have hR := Real.log_pos hN
  have hN0 : 0 < N := by linarith
  calc
    _ = (N * Real.log N ^ (-B)) * K := mul_comm _ _
    _ < (N * Real.log N ^ (-B)) * Real.log N ^ (2 + 3 * B / 4) :=
      mul_lt_mul_of_pos_left hK (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hR]; congr 2; ring

/-- Page 485 equation 25. At the upper edge of the good zero strip,
the displayed density majorant exceeds every constant times the target
when the logarithmic prefactor is larger than the available saving. -/
theorem density_cutoff_majorant_exceeds_target (k ε B d K : ℝ) (hε : 0 < ε)
    (hd : (12 * k - 1) * B < d) :
    ∀ᶠ N : ℝ in atTop,
      let σ := 1 - 10 * (B / ε) * Real.log (Real.log N) / Real.log N
      K * (N * Real.log N ^ (-B)) <
        Real.log N ^ d *
          N ^ (2 * σ - 1 + 12 * (5 / 6 - k * ε / 2) * (1 - σ) / 5) := by
  let A := d - (12 * k - 1) * B
  have hA : 0 < A := sub_pos.mpr hd
  have hlarge := ((tendsto_rpow_atTop hA).comp Real.tendsto_log_atTop).eventually_gt_atTop K
  filter_upwards [eventually_gt_atTop (1 : ℝ), hlarge] with N hN hK
  let R := Real.log N
  have hR : 0 < R := Real.log_pos hN
  have hN0 : 0 < N := by linarith
  let σ := 1 - 10 * (B / ε) * Real.log R / R
  change _ < R ^ d * N ^ (2 * σ - 1 + 12 * (5 / 6 - k * ε / 2) * (1 - σ) / 5)
  have he : Real.log N * (2 * σ - 1 + 12 * (5 / 6 - k * ε / 2) * (1 - σ) / 5) =
      Real.log N + Real.log R * (-(12 * k * B)) := by
    change R * (2 * σ - 1 + 12 * (5 / 6 - k * ε / 2) * (1 - σ) / 5) = _
    change _ = R + Real.log R * (-(12 * k * B))
    dsimp only [σ]
    field_simp
    ring
  rw [Real.rpow_def_of_pos hN0, he, Real.exp_add, Real.exp_log hN0,
    ← Real.rpow_def_of_pos hR]
  calc
    _ = (N * R ^ (-B)) * K := mul_comm _ _
    _ < (N * R ^ (-B)) * R ^ A := mul_lt_mul_of_pos_left hK (by positivity)
    _ = R ^ d * (N * R ^ (-(12 * k * B))) := by
      rw [mul_assoc, ← Real.rpow_add hR, mul_left_comm, ← Real.rpow_add hR]
      congr 2
      dsimp [A]
      ring

end LeanLab.Perelli1996.CharacterScales

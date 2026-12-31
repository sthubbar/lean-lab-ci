import LeanLab.BHP1997.Fable1129M1KeptFull

namespace LeanLab.BHP1997.Fable1129M1KeptFull
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open Lower52Add1124 Fable1129M1Split Fable1129M1Kept Fable1129M1Cut
open scoped BigOperators
open MeasureTheory

/-- Display 5.2 for the full sum is closed under addition of coefficient families,
for any lower height `exp(κ L^(1/3))`. This is the `Full52` form of `lower52_add`. -/
private theorem full52_add_kq7x {ε κ : ℝ} {b1 b2 : ℝ → ℕ → ℝ}
    (h1 : Full52 ε κ b1) (h2 : Full52 ε κ b2) :
    Full52 ε κ (fun x m => b1 x m + b2 x m) := by
  intro A hA
  obtain ⟨C1, hC1⟩ := h1 A hA
  obtain ⟨C2, hC2⟩ := h2 A hA
  refine ⟨max (max C1 C2) (max 1 (2 * |C1| + 2 * |C2|)), fun x hx q hq hqs => ?_⟩
  have hx1 : C1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : C2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxo : 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hCc : 2 * |C1| + 2 * |C2| ≤ max (max C1 C2) (max 1 (2 * |C1| + 2 * |C2|)) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : (0 : ℝ) < sieveQ ε x := by exact_mod_cast lt_of_lt_of_le hq hqs
  have hT : 0 < x ^ (11 / 20 + ε) / (q * sieveQ ε x) := div_pos hY (by positivity)
  set T := x ^ (11 / 20 + ε) / (q * sieveQ ε x) with hTdef
  set K := x ^ (11 / 20 + ε) / T ^ 2 * Real.log x ^ (-A) with hK
  have hK0 : 0 ≤ K := by
    have := Real.rpow_nonneg (Real.log_nonneg hxo) (-A)
    positivity
  have e1 := hC1 x hx1 q hq hqs
  have e2 := hC2 x hx2 q hq hqs
  set χ := (1 : DirichletCharacter ℂ q)
  have e : ∀ t : ℝ, (∑ m ∈ rightInterval ε x, ((b1 x m + b2 x m : ℝ) : ℂ) * χ (m : ZMod q) /
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
      ∑ m ∈ rightInterval ε x, ((b1 x m : ℂ) * χ (m : ZMod q) +
        (b2 x m : ℂ) * χ (m : ZMod q)) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) := fun t =>
    Finset.sum_congr rfl fun m _ => by push_cast; ring
  simp_rw [e]
  have hRHS : 2 * C1 * K + 2 * C2 * K ≤ max (max C1 C2) (max 1 (2 * |C1| + 2 * |C2|)) * K := by
    have h3 : 2 * C1 + 2 * C2 ≤ max (max C1 C2) (max 1 (2 * |C1| + 2 * |C2|)) := by
      have := le_abs_self C1; have := le_abs_self C2; linarith
    nlinarith [mul_le_mul_of_nonneg_right h3 hK0]
  have hmulK : ∀ C : ℝ, C * (x ^ (11 / 20 + ε) / T ^ 2) * Real.log x ^ (-A) = C * K := by
    intro C; rw [hK]; ring
  rw [hmulK] at e1 e2 ⊢
  by_cases hTY : Real.exp (κ * Real.log x ^ (1 / 3 : ℝ)) ≤ x ^ (11 / 20 + ε)
  · have ia := integral52_add (rightInterval ε x) (fun m => (b1 x m : ℂ) * χ (m : ZMod q))
      (fun m => (b2 x m : ℂ) * χ (m : ZMod q)) hT (a := -x ^ (11 / 20 + ε))
      (d := -Real.exp (κ * Real.log x ^ (1 / 3 : ℝ))) (by linarith)
    have ib := integral52_add (rightInterval ε x) (fun m => (b1 x m : ℂ) * χ (m : ZMod q))
      (fun m => (b2 x m : ℂ) * χ (m : ZMod q)) hT hTY
    try simp only at ia ib
    linarith
  · push_neg at hTY
    have hneg : ∀ (c : ℕ → ℂ) (a d : ℝ), d ≤ a →
        (∫ t in a..d, ‖∑ m ∈ rightInterval ε x, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          (T ^ 2 + t ^ 2)) ≤ 0 := by
      intro c a d hda
      rw [intervalIntegral.integral_symm]
      have : 0 ≤ ∫ t in d..a, ‖∑ m ∈ rightInterval ε x,
          c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2) :=
        intervalIntegral.integral_nonneg hda fun t _ => by positivity
      linarith
    have ha := hneg (fun m => (b1 x m : ℂ) * χ (m : ZMod q) + (b2 x m : ℂ) * χ (m : ZMod q))
      (-x ^ (11 / 20 + ε)) (-Real.exp (κ * Real.log x ^ (1 / 3 : ℝ))) (by linarith)
    have hb := hneg (fun m => (b1 x m : ℂ) * χ (m : ZMod q) + (b2 x m : ℂ) * χ (m : ZMod q))
      (Real.exp (κ * Real.log x ^ (1 / 3 : ℝ))) (x ^ (11 / 20 + ε)) hTY.le
    try simp only at ha hb
    have : 0 ≤ max (max C1 C2) (max 1 (2 * |C1| + 2 * |C2|)) * K :=
      mul_nonneg (le_trans zero_le_one (le_trans (le_max_left _ _) (le_max_right _ _))) hK0
    linarith

/-- Display 5.2 for the full sum is unchanged under negation of the coefficient family. -/
private theorem full52_neg_kq7x {ε κ : ℝ} {b : ℝ → ℕ → ℝ}
    (h : Full52 ε κ b) : Full52 ε κ (fun x m => -b x m) := by
  intro A hA
  obtain ⟨C, hC⟩ := h A hA
  refine ⟨C, fun x hx q hq hqs => ?_⟩
  have e : ∀ t : ℝ, ‖∑ m ∈ rightInterval ε x, ((-b x m : ℝ) : ℂ) *
      (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ =
      ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) *
      (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ := by
    intro t
    rw [← norm_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    push_cast
    ring
  simp_rw [e]
  exact hC x hx q hq hqs

/-- Display 5.2 for the full sum only sees the coefficient family on `J` for large `x`. -/
private theorem full52_congr_kq7x {ε κ : ℝ} {b b' : ℝ → ℕ → ℝ}
    (h : Full52 ε κ b)
    (hbb : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, b x m = b' x m) :
    Full52 ε κ b' := by
  intro A hA
  obtain ⟨C, hC⟩ := h A hA
  obtain ⟨X, hX⟩ := hbb
  refine ⟨max (max C X) (max 1 |C|), fun x hx q hq hqs => ?_⟩
  have hx1 : C ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : X ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxo : 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hCc : |C| ≤ max (max C X) (max 1 |C|) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have e : ∀ t : ℝ, (∑ m ∈ rightInterval ε x, (b' x m : ℂ) *
      (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
      ∑ m ∈ rightInterval ε x, (b x m : ℂ) *
      (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) :=
    fun t => Finset.sum_congr rfl fun m hm => by rw [hX x hx2 m hm]
  simp_rw [e]
  refine (hC x hx1 q hq hqs).trans ?_
  have hK0 : 0 ≤ x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 *
      Real.log x ^ (-A) := by
    have := Real.rpow_nonneg (Real.log_nonneg hxo) (-A)
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) (11 / 20 + ε)
    positivity
  have h3 : C ≤ max (max C X) (max 1 |C|) := (le_abs_self C).trans hCc
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right h3 hK0

/-- LEAF: this is the main term of Lemma 34 at the lower sieve base `Y^c1`, with the
lower end of the height range strengthened to `exp(L^(1/3)/2)`. It is the
`Full52 ε (1/2)` form of the `a_n = 1_{n=1}` sifted family in the proof of Lemma 34. -/
theorem leaf_full_sieve_mainY_half_kq7x (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full52 ε (1/2)
      (fun x m => ∑ n ∈ m.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^
            (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        (if n = 1 then (1 : ℝ) else 0) *
          upperRough (m / n)
            ((x ^ (11 / 20 + ε)) ^ ((1+7*(2*(1/16-1/10^5)))/15-ε))) := by
  sorry

/-- LEAF: this is the extra prime block `Y^c1 <= p1 < Z^c1` of Lemma 34, the
difference between sifting at `Y^c1` and sifting at `Z^c1`, with the lower end of
the height range strengthened to `exp(L^(1/3)/2)`. -/
theorem leaf_full_sieve_shift_half_kq7x (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full52 ε (1/2)
      (fun x m => ∑ n ∈ m.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^
            (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        (if n = 1 then (1 : ℝ) else 0) *
          (upperRough (m / n)
              ((x ^ (11 / 20 + ε)) ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) -
            upperRough (m / n)
              (scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)))) := by
  sorry

/-- A finite sum with coefficient `1_{n=1}` collapses to the term at `1`. -/
private theorem sum_ite_one_kq7x (s : Finset ℕ) (h1 : (1 : ℕ) ∈ s) (f : ℕ → ℝ) :
    (∑ n ∈ s, (if n = 1 then (1 : ℝ) else 0) * f n) = f 1 := by
  rw [Finset.sum_eq_single_of_mem 1 h1 (fun n _ hn => by simp [hn])]
  simp

/-- The divisor cutoff exponent `d` of Lemma 34 is positive. -/
private theorem decomp_d_pos_kq7x {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    (0 : ℝ) < 1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε := by
  norm_num at hε8 ⊢
  linarith

/-- LEAF: the finite divisor-sum identity of Lemma 34 with `a_n = 1_{n=1}`:
on `J` the target coefficient `upperRough m Z^c1` equals the main `Y^c1` sum
minus the `Y^c1` to `Z^c1` shift sum, because only the divisor `n = 1`
contributes. -/
theorem leaf_full_sieve_decomp_identity_kq7x {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8)
    {x : ℝ} (hx : 1 ≤ x) {m : ℕ} (hm : m ∈ rightInterval ε x) :
    upperRough m (scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) =
      (∑ n ∈ m.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^
            (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        (if n = 1 then (1 : ℝ) else 0) *
          upperRough (m / n)
            ((x ^ (11 / 20 + ε)) ^ ((1+7*(2*(1/16-1/10^5)))/15-ε))) -
      (∑ n ∈ m.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^
            (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        (if n = 1 then (1 : ℝ) else 0) *
          (upperRough (m / n)
              ((x ^ (11 / 20 + ε)) ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) -
            upperRough (m / n)
              (scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)))) := by
  have hY1 : (1 : ℝ) ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx (by linarith)
  have hdpos := decomp_d_pos_kq7x hε hε8
  have hD1 : (1 : ℝ) ≤ (x ^ (11 / 20 + ε)) ^
      (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) :=
    Real.one_le_rpow hY1 hdpos.le
  have hm0 : m ≠ 0 := by
    rw [rightInterval, Finset.mem_Ioc] at hm
    have := hm.1
    omega
  have h1mem : (1 : ℕ) ∈ m.divisors.filter (fun n : ℕ =>
      (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^
        (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)) := by
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _, hm0⟩, ?_⟩
    simpa using hD1
  have hsum1 := sum_ite_one_kq7x _ h1mem (fun n => upperRough (m / n)
      ((x ^ (11 / 20 + ε)) ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)))
  have hsum2 := sum_ite_one_kq7x _ h1mem (fun n =>
      upperRough (m / n)
          ((x ^ (11 / 20 + ε)) ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) -
        upperRough (m / n)
          (scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)))
  rw [hsum1, hsum2]
  simp only [Nat.div_one]
  ring

/-- The divisor `1` passes the `d` cutoff on `J`. -/
private theorem decomp_cutoff_mem_kq7x {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    {x : ℝ} (hx : 1 ≤ x) {m : ℕ} (hm : m ∈ rightInterval ε x) :
    (1 : ℕ) ∈ m.divisors.filter (fun n : ℕ =>
      (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^
        (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)) := by
  have hY1 : (1 : ℝ) ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx (by linarith)
  have hdpos := decomp_d_pos_kq7x hε hε8
  have hD1 : (1 : ℝ) ≤ (x ^ (11 / 20 + ε)) ^
      (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) :=
    Real.one_le_rpow hY1 hdpos.le
  have hm0 : m ≠ 0 := by
    rw [rightInterval, Finset.mem_Ioc] at hm
    have := hm.1
    omega
  exact Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨one_dvd _, hm0⟩, by simpa using hD1⟩

/-- The main-term leaf reduces, on `J`, to the sifted family `upperRough m (Y^c1)`. -/
private theorem mainY_of_upperRough_kq7x {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (h : Full52 ε (1 / 2)
      (fun x m => upperRough m
        ((x ^ (11 / 20 + ε)) ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)))) :
    Full52 ε (1 / 2)
      (fun x m => ∑ n ∈ m.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^
            (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        (if n = 1 then (1 : ℝ) else 0) *
          upperRough (m / n)
            ((x ^ (11 / 20 + ε)) ^ ((1+7*(2*(1/16-1/10^5)))/15-ε))) := by
  refine full52_congr_kq7x h ⟨1, fun x hx m hm => ?_⟩
  rw [sum_ite_one_kq7x _ (decomp_cutoff_mem_kq7x hε hε8 hx hm)]
  simp

/-- The shift leaf reduces, on `J`, to the difference `upperRough m (Y^c1) - upperRough m (Z^c1)`. -/
private theorem shift_of_upperRough_kq7x {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (h : Full52 ε (1 / 2)
      (fun x m =>
        upperRough m ((x ^ (11 / 20 + ε)) ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) -
        upperRough m (scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)))) :
    Full52 ε (1 / 2)
      (fun x m => ∑ n ∈ m.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^
            (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        (if n = 1 then (1 : ℝ) else 0) *
          (upperRough (m / n)
              ((x ^ (11 / 20 + ε)) ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) -
            upperRough (m / n)
              (scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)))) := by
  refine full52_congr_kq7x h ⟨1, fun x hx m hm => ?_⟩
  rw [sum_ite_one_kq7x _ (decomp_cutoff_mem_kq7x hε hε8 hx hm)]
  simp

/-- The parent `Full52` for `upperRough m (Z^c1)` follows from the two analytic cores,
`upperRough m (Y^c1)` and the difference `upperRough m (Y^c1) - upperRough m (Z^c1)`. -/
private theorem full52_upperRoughZ_of_Y_and_shift_kq7x {ε : ℝ}
    (hY : Full52 ε (1 / 2)
      (fun x m => upperRough m
        ((x ^ (11 / 20 + ε)) ^ ((1+7*(2*(1/16-1/10^5)))/15-ε))))
    (hD : Full52 ε (1 / 2)
      (fun x m =>
        upperRough m ((x ^ (11 / 20 + ε)) ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) -
        upperRough m (scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)))) :
    Full52 ε (1 / 2)
      (fun x m => upperRough m
        (scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε))) := by
  have h := full52_add_kq7x hY (full52_neg_kq7x hD)
  refine full52_congr_kq7x h ⟨1, fun x hx m hm => ?_⟩
  ring

/-- Assembly of the split leaves: the target statement, proved from the main-term
leaf, the shift-block leaf and the divisor-sum identity, with no use of the target. -/
theorem leaf_full_sieve_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full52 ε (1/2)
      (fun x m => upperRough m (scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε))) := by
  have hmain := leaf_full_sieve_mainY_half_kq7x h4 h9 hε hε8
  have hshift := leaf_full_sieve_shift_half_kq7x h4 h9 hε hε8
  have hcomb := full52_add_kq7x hmain (full52_neg_kq7x hshift)
  refine full52_congr_kq7x hcomb ?_
  refine ⟨1, fun x hx m hm => ?_⟩
  have hx1 : (1 : ℝ) ≤ x := hx
  exact (leaf_full_sieve_decomp_identity_kq7x hε hε8 hx1 hm).symm

end LeanLab.BHP1997.Fable1129M1KeptFull

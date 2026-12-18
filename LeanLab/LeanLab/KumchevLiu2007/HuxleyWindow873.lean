import LeanLab.KumchevLiu2007.PrimeShortIntervalCharacter_Leaves

/-!
P0088 pages 5 and 15. The modulus one estimate on arbitrary subintervals
follows from Huxley's short interval estimate at a common right endpoint.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Task556a

open LeanLab.KumchevLiu2007
open scoped Classical

/-- P0088 pages 5 and 15. On a real half-open interval the centered
von Mangoldt sum equals the difference of the two rounded Chebyshev errors. -/
theorem psc_centered_sum_eq_psi_difference {X Y u v : ℝ}
    (hstart : 0 < X - Y) (hu : X - Y ≤ u) (huv : u ≤ v) (hv : v ≤ X) :
    let a := ⌈u⌉₊ - 1
    let b := ⌈v⌉₊ - 1
    (∑ n ∈ (primeWindow X Y).filter (fun n : ℕ => u ≤ (n : ℝ) ∧ (n : ℝ) < v),
      (ArithmeticFunction.vonMangoldt n - 1)) =
      (Chebyshev.psi (b : ℝ) - b) - (Chebyshev.psi (a : ℝ) - a) := by
  dsimp only
  let a := ⌈u⌉₊ - 1
  let b := ⌈v⌉₊ - 1
  have ha : a + 1 = ⌈u⌉₊ := Nat.sub_add_cancel (Nat.one_le_ceil_iff.mpr (hstart.trans_le hu))
  have hb : b + 1 = ⌈v⌉₊ :=
    Nat.sub_add_cancel (Nat.one_le_ceil_iff.mpr ((hstart.trans_le hu).trans_le huv))
  have hab : a ≤ b := Nat.sub_le_sub_right (Nat.ceil_mono huv) _
  have hset :
      (primeWindow X Y).filter (fun n : ℕ => u ≤ (n : ℝ) ∧ (n : ℝ) < v) =
        Finset.Ioc a b := by
    have hceil :
        (primeWindow X Y).filter (fun n : ℕ => u ≤ (n : ℝ) ∧ (n : ℝ) < v) =
          Finset.Ico ⌈u⌉₊ ⌈v⌉₊ := by
      rw [Task556d.primeWindow_eq_Ico]
      ext n
      simp only [Finset.mem_filter, Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil]
      exact ⟨And.right, fun h => ⟨⟨hu.trans h.1, h.2.trans_le hv⟩, h⟩⟩
    rw [hceil, ← ha, ← hb]
    exact Finset.Ico_succ_succ_eq_Ioc a b
  change _ = (Chebyshev.psi (b : ℝ) - b) - (Chebyshev.psi (a : ℝ) - a)
  rw [hset, Finset.sum_sub_distrib, Finset.sum_const, nsmul_one, Nat.card_Ioc, Nat.cast_sub hab]
  simp only [Chebyshev.psi, Nat.floor_natCast]
  linarith [Finset.sum_Ioc_consecutive ArithmeticFunction.vonMangoldt (Nat.zero_le a) hab]

/-- P0088 page 15. Use the same right endpoint beyond the window for both
rounded endpoints. Each interval is long enough for the cited Huxley bound.
The input is the statement of `Cai2002.leaf_wu_huxley_psi_short`. -/
theorem psc_leaf_huxley_short_of_psi
    (hshort : ∀ η C : ℝ, 0 < η → 0 < C → ∃ K : ℝ, 0 < K ∧ ∃ X0 : ℝ,
      ∀ x : ℝ, X0 ≤ x → ∀ H : ℝ, x ^ (7 / 12 + η) ≤ H → H ≤ x →
        |Chebyshev.psi (x + H) - Chebyshev.psi x - H| ≤ K * H / Real.log x ^ C) :
    type_of% @psc_leaf_huxley_short := by
  intro B ε hB hε hε'
  let A := 5 * B
  have hA : 0 < A := by positivity
  obtain ⟨K, hK, R, hR⟩ := hshort (ε / 4) A (by positivity) hA
  obtain ⟨M, _, hwindow⟩ := psc_window_facts B ε hB hε hε'
  refine ⟨6 * K * (2 : ℝ) ^ A, max (max 8 (2 * R)) M, by positivity,
    (by norm_num : (2 : ℝ) ≤ 8).trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro X hX u v hu huv hv
  obtain ⟨hleft, hXM⟩ := max_le_iff.mp hX
  obtain ⟨hX8, hXR⟩ := max_le_iff.mp hleft
  obtain ⟨hY1, hY4, hL1, -, -⟩ := hwindow X hXM
  let Y := windowY X ε
  let N := X + Y
  have hstart : 0 < X - Y := by linarith
  have hu0 : 0 < u := hstart.trans_le hu
  have hv0 : 0 < v := hu0.trans_le huv
  have hL : 0 < Real.log X := by linarith
  let a := ⌈u⌉₊ - 1
  let b := ⌈v⌉₊ - 1
  have hac : (a : ℝ) = (⌈u⌉₊ : ℝ) - 1 := by
    dsimp only [a]
    rw [Nat.cast_sub (Nat.one_le_ceil_iff.mpr hu0), Nat.cast_one]
  have hbc : (b : ℝ) = (⌈v⌉₊ : ℝ) - 1 := by
    dsimp only [b]
    rw [Nat.cast_sub (Nat.one_le_ceil_iff.mpr hv0), Nat.cast_one]
  have ha : X - Y - 1 ≤ (a : ℝ) := by rw [hac]; linarith [Nat.le_ceil u]
  have hb : (b : ℝ) ≤ X := by rw [hbc]; linarith [Nat.ceil_lt_add_one hv0.le]
  have hab : (a : ℝ) ≤ b := by
    rw [hac, hbc]
    have hceil : (⌈u⌉₊ : ℝ) ≤ (⌈v⌉₊ : ℝ) := by exact_mod_cast Nat.ceil_mono huv
    exact sub_le_sub_right hceil 1
  have hBnd (x : ℝ) (hlo : X - Y - 1 ≤ x) (hhi : x ≤ X) :
      |(Chebyshev.psi x - x) - (Chebyshev.psi N - N)| ≤
        3 * K * (2 : ℝ) ^ A * Y * Real.log X ^ (-A) := by
    have hx : X / 2 ≤ x := by linarith
    have hx1 : 1 < x := by linarith
    have hxR : R ≤ x := by linarith
    have hXN : x + (N - x) = N := by ring
    have hwidth : Y ≤ N - x := by dsimp only [N]; linarith
    have hwidth' : N - x ≤ 3 * Y := by dsimp only [N]; linarith
    have hmax : N - x ≤ x := by dsimp only [N]; linarith
    have hmin : x ^ (7 / 12 + ε / 4) ≤ N - x := calc
      _ ≤ X ^ (7 / 12 + ε / 4) := Real.rpow_le_rpow (by linarith) hhi (by positivity)
      _ ≤ Y := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ _ := hwidth
    have h := hR x hxR (N - x) hmin hmax
    rw [hXN, ← abs_neg (Chebyshev.psi N - Chebyshev.psi x - (N - x)),
      show -(Chebyshev.psi N - Chebyshev.psi x - (N - x)) =
        (Chebyshev.psi x - x) - (Chebyshev.psi N - N) by ring] at h
    have hlogx : 0 < Real.log x := Real.log_pos hx1
    have hlog : Real.log X / 2 ≤ Real.log x := by
      have hsq : X ≤ x * x := by nlinarith
      have h := Real.log_le_log (by linarith : 0 < X) hsq
      rw [Real.log_mul (by linarith : x ≠ 0) (by linarith : x ≠ 0)] at h
      linarith
    have hlogpow : Real.log x ^ (-A) ≤ (2 : ℝ) ^ A * Real.log X ^ (-A) := calc
      _ ≤ (Real.log X / 2) ^ (-A) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hlog (neg_nonpos.mpr hA.le)
      _ = _ := by
        rw [Real.div_rpow hL.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          div_inv_eq_mul, mul_comm]
    apply h.trans
    rw [Real.rpow_neg hlogx.le] at hlogpow
    rw [div_eq_mul_inv]
    calc
      _ ≤ K * (3 * Y) * ((2 : ℝ) ^ A * Real.log X ^ (-A)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hwidth' hK.le) hlogpow (by positivity) (by positivity)
      _ = _ := by ring
  have hs := psc_centered_sum_eq_psi_difference hstart hu huv hv
  dsimp only at hs
  rw [hs, ← Real.rpow_mul_intCast hL.le, show B * ((-5 : ℤ) : ℝ) = -A by
    norm_num [A]; ring]
  have he :
      (Chebyshev.psi (b : ℝ) - b) - (Chebyshev.psi (a : ℝ) - a) =
      ((Chebyshev.psi (b : ℝ) - b) - (Chebyshev.psi N - N)) -
      ((Chebyshev.psi (a : ℝ) - a) - (Chebyshev.psi N - N)) := by ring
  change |(Chebyshev.psi (b : ℝ) - b) - (Chebyshev.psi (a : ℝ) - a)| ≤ _
  rw [he]
  exact (abs_sub _ _).trans
    ((add_le_add (hBnd b (ha.trans hab) hb) (hBnd a ha (hab.trans hb))).trans_eq (by ring))

/-- P0088 page 15. The centered von Mangoldt sum has the required saving
on subintervals of width at most the target scale divided by log X. -/
theorem psc_huxley_small_subinterval (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
    (hε' : ε ≤ 11 / 36) :
    ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X → ∀ u v : ℝ,
      X - windowY X ε ≤ u → u ≤ v → v ≤ X →
      v - u ≤ windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) / Real.log X →
      |∑ m ∈ (primeWindow X (windowY X ε)).filter
          (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v), (ArithmeticFunction.vonMangoldt m - 1)| ≤
        2 * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) := by
  obtain ⟨X0, hX0, H⟩ := psc_window_facts B ε hB hε hε'
  refine ⟨X0, (by norm_num : (2 : ℝ) ≤ 6).trans hX0, ?_⟩
  intro X hX u v hu huv hv hw
  obtain ⟨hY, hY4, hL1, -, hsave⟩ := H X hX
  let L := Real.log X
  let M := windowY X ε * (L ^ B) ^ (-5 : ℤ)
  have hL : 0 < L := by dsimp only [L]; linarith
  have hX1 : 1 ≤ X := (by norm_num : (1 : ℝ) ≤ 6).trans (hX0.trans hX)
  have hroot : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr hX1
  have hLM : L ≤ M := calc
    L ≤ L * L := le_mul_of_one_le_right hL.le hL1
    _ ≤ 6 * Real.sqrt X * L ^ 2 := by
      rw [← pow_two]
      exact le_mul_of_one_le_left (sq_nonneg _) (by linarith)
    _ ≤ M := hsave
  have hwidth : (v - u) * L ≤ M := (le_div_iff₀ hL).mp hw
  let S := (primeWindow X (windowY X ε)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v)
  have hcard : (S.card : ℝ) ≤ v - u + 1 := by
    refine psc_card_window_le v (v - u) (sub_nonneg.mpr huv) S ?_
    intro m hm
    obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hm
    simpa only [sub_sub_cancel] using And.intro hlo hhi
  have hterm (m : ℕ) (hm : m ∈ S) : |ArithmeticFunction.vonMangoldt m - 1| ≤ L := by
    obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hm
    have hm0 : 0 < (m : ℝ) := by linarith
    have hupper := ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log hm0 (hhi.le.trans hv))
    exact abs_le.mpr ⟨by linarith [ArithmeticFunction.vonMangoldt_nonneg (n := m)], by linarith⟩
  change |∑ m ∈ S, (ArithmeticFunction.vonMangoldt m - 1)| ≤ _
  calc
    _ ≤ ∑ m ∈ S, |ArithmeticFunction.vonMangoldt m - 1| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ S, L := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * L := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (v - u + 1) * L := mul_le_mul_of_nonneg_right hcard hL.le
    _ = (v - u) * L + L := by ring
    _ ≤ 2 * M := by linarith
    _ = _ := by dsimp only [M, L]; ring

end LeanLab.KumchevLiu2007.Task556a

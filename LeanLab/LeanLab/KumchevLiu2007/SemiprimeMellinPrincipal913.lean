import LeanLab.KumchevLiu2007.SemiprimeMellinGrid913
import LeanLab.KumchevLiu2007.SPLIT_semiprime_density_proofs

/-!
The principal low band for the semiprime contribution of Kumchev and Liu 2007.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Task913

open Filter Task556a BlockSplit628 Finset
open LeanLab.KumchevLiu2007.BlockSplit628.S7DensityProof
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 15. At conductor one the centered distinct semiprime
prefix has arbitrary logarithmic saving. The two prime counts are
replaced by their logarithmic densities and the diagonal is removed. -/
theorem distinctSemiprimePrefix_principal (A B ε : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ k : ℕ,
      ‖∑ m ∈ (squareWindow (windowY X ε)).filter (fun m => m < k),
        ((if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) -
          ((f2Weight (Task506b.z0 X B ε) (m : ℝ) - 1 / Real.log (m : ℝ) : ℝ) : ℂ))‖ ≤
        Real.sqrt (windowY X ε) * Real.log X ^ (-A) := by
  let θ : ℝ := 7 / 48 + ε / 8
  let K := A + 2 * B + 2
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨C, hC, hPNT⟩ := primeDensity_interval_log_saving K hK
  obtain ⟨Cd, Xd, hCd, hDensity⟩ := semiprime_density_integral_log_saving K B ε hK hB hε
  let D := C * θ ^ (-K)
  have hD : 0 < D := mul_pos (zero_lt_one.trans_le hC) (Real.rpow_pos_of_pos hθ _)
  have hgrowth := (isLittleO_log_rpow_rpow_atTop (A + 2 * B) hθ).bound
    (c := (1 / 12 : ℝ)) (by norm_num)
  filter_upwards [hgrowth, eventually_gt_atTop (Real.exp 1), eventually_ge_atTop Xd,
    (tendsto_rpow_atTop hθ).eventually_ge_atTop C,
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * (2 * D + Cd))] with X hg hX hXd hCw hlarge
  intro k
  let L := Real.log X
  let Y := windowY X ε
  let M := Real.sqrt Y
  let W := Real.sqrt M
  let P := L ^ B
  let z := Task506b.z0 X B ε
  have hX0 : 0 < X := (Real.exp_pos _).trans hX
  have hX1 : 1 ≤ X := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hL1 : 1 ≤ L := by
    simpa [L, Real.log_exp] using (Real.log_lt_log (Real.exp_pos _) hX).le
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hP1 : 1 ≤ P := Real.one_le_rpow hL1 hB.le
  have hP : 0 < P := zero_lt_one.trans_le hP1
  have hY : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hM : 0 < M := Real.sqrt_pos.mpr hY
  have hW : 0 < W := Real.sqrt_pos.mpr hM
  have hWroot : W = Y ^ (1 / 4 : ℝ) := by
    dsimp [W, M]
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hY.le]
    norm_num
  have hWpow : W = X ^ θ := by
    rw [hWroot]
    dsimp [Y, windowY, θ]
    rw [← Real.rpow_mul hX0.le]
    congr 1
    ring
  have hW1 : 1 ≤ W := by rw [hWpow]; exact Real.one_le_rpow hX1 hθ.le
  have hWsq : W ^ 2 = M := Real.sq_sqrt hM.le
  have hlogW : Real.log W = θ * L := by rw [hWpow, Real.log_rpow hX0, mul_comm]
  have hz : z = W / P ^ 2 := by
    unfold z Task506b.z0
    rw [show Task506b.Y X ε = Y from rfl, ← hWroot, zpow_neg, zpow_ofNat, div_eq_mul_inv]
  have hz0 : 0 < z := hz ▸ (div_pos hW (sq_pos_of_pos hP))
  have hP2 : P ^ (2 : ℕ) = L ^ (2 * B : ℝ) := by
    dsimp [P]
    rw [← Real.rpow_mul_natCast hL.le]
    congr 1
    push_cast
    ring
  have hgrowth' : L ^ A * P ^ (2 : ℕ) ≤ W / 12 := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at hg
    rw [hP2, ← Real.rpow_add hL, hWpow]
    simpa [L, div_eq_mul_inv, mul_comm] using hg
  have hLA1 : 1 ≤ L ^ A := Real.one_le_rpow hL1 hA.le
  have hz3 : 3 ≤ z := by
    rw [hz, le_div_iff₀ (sq_pos_of_pos hP)]
    have h := mul_le_mul_of_nonneg_right hLA1 (sq_nonneg P)
    nlinarith
  have hsmall : 6 * W ≤ M * L ^ (-A) / 2 := by
    have h := mul_le_mul_of_nonneg_left (one_le_pow₀ hP1 : 1 ≤ P ^ (2 : ℕ))
      (Real.rpow_nonneg hL.le A)
    rw [mul_one] at h
    rw [Real.rpow_neg hL.le, ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity), ← hWsq]
    nlinarith only [mul_le_mul_of_nonneg_left (h.trans hgrowth') hW.le]
  by_cases hk : k = 0
  · simp [hk]
    positivity
  let S := (squareWindow Y).filter (fun m => m < k)
  let Q := Task506b.primeWindow X B ε
  let l := ⌈M / 2⌉₊ - 1
  let u := min (⌈M⌉₊ - 1) (k - 1)
  let a := LeanLab.BHP1997.Decomp132.primeWeight
  let N (p : ℕ) := ∑ r ∈ Finset.Ioc (max p (l / p)) (u / p), a r
  let F (p j : ℕ) := 1 / ((p : ℝ) * Real.log ((j : ℝ) / p))
  let G (p : ℕ) := ∑ j ∈ Finset.Ioc (max l (p * p - 1)) u, F p j
  let d (m : ℕ) := ∑ p ∈ (range (m + 1)).filter
    (fun p : ℕ => p.Prime ∧ z ≤ (p : ℝ) ∧ p * p ≤ m), F p m
  let b (m : ℕ) := f2Weight z (m : ℝ) - 1 / Real.log (m : ℝ)
  have hcount := distinctSemiprimePrefix_eq_primeWindows X B ε (1 : DirichletCharacter ℂ 1)
    (Nat.pos_of_ne_zero hk) hY
  have hone (n : ℕ) : (1 : DirichletCharacter ℂ 1) n = 1 :=
    MulChar.one_apply ((ZMod.isUnit_iff_coprime n 1).mpr (Nat.coprime_one_right n))
  simp_rw [hone, mul_one, one_mul] at hcount
  have hpr (p : ℕ) : (∑ r ∈ (Finset.Ioc (max p (l / p)) (u / p)).filter Nat.Prime, (1 : ℂ)) =
      (N p : ℂ) := by
    rw [Finset.sum_filter, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro r hr
    by_cases hp : r.Prime <;> simp [a, LeanLab.BHP1997.Decomp132.primeWeight, hp]
  change (∑ m ∈ S, if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) =
    (∑ p ∈ Q, ∑ r ∈ (Finset.Ioc (max p (l / p)) (u / p)).filter Nat.Prime, (1 : ℂ)) at hcount
  simp_rw [hpr] at hcount
  have hgrid : ∑ m ∈ S, d m = ∑ p ∈ Q, G p :=
    discreteSemiprimeDensityPrefix_eq_grid X B ε (Nat.pos_of_ne_zero hk) hY
  have hu : (u : ℝ) ≤ M := by
    have huc : u < ⌈M⌉₊ := by
      have := Nat.ceil_pos.mpr hM
      exact (min_le_left _ _).trans_lt (by omega)
    exact (Nat.lt_ceil.mp huc).le
  have hQ (p : ℕ) (hp : p ∈ Q) : z ≤ (p : ℝ) ∧ (p : ℝ) ≤ W := by
    have q := (Finset.mem_filter.mp hp).2.2
    exact ⟨q.1, hWroot ▸ q.2.le⟩
  have hQcard : (Q.card : ℝ) ≤ 2 * W := by
    have hcard := Finset.card_le_card (Finset.filter_subset
      (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧
        (p : ℝ) < Task506b.Y X ε ^ (1 / 4 : ℝ))
      (range (⌊Task506b.Y X ε ^ (1 / 4 : ℝ)⌋₊ + 1)))
    have hcard' : Q.card ≤ ⌊W⌋₊ + 1 := by
      simpa only [Q, Task506b.primeWindow, Finset.card_range,
        show Task506b.Y X ε = Y from rfl, ← hWroot] using hcard
    have hh : (Q.card : ℝ) ≤ (⌊W⌋₊ : ℝ) + 1 := by exact_mod_cast hcard'
    linarith [Nat.floor_le hW.le]
  have hScard : (S.card : ℝ) ≤ M := by
    have hsub : S ⊆ Finset.Ico (1 : ℕ) (⌈M⌉₊) := by
      intro m hm
      obtain ⟨_, hmlo, hmhi⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hm).1
      have hm0 : 0 < (m : ℝ) := (half_pos hM).trans_le hmlo
      exact mem_Ico.mpr ⟨Nat.succ_le_of_lt (by exact_mod_cast hm0), Nat.lt_ceil.mpr hmhi⟩
    have hcard : S.card ≤ ⌈M⌉₊ - 1 := by simpa using Finset.card_le_card hsub
    have hmceil : 0 < ⌈M⌉₊ := Nat.ceil_pos.mpr hM
    have hcardR : (S.card : ℝ) ≤ (⌈M⌉₊ : ℝ) - 1 := by
      rw [← Nat.cast_one, ← Nat.cast_sub (Nat.succ_le_of_lt hmceil)]
      exact_mod_cast hcard
    linarith [Nat.ceil_lt_add_one hM.le]
  have hpnt (p : ℕ) (hp : p ∈ Q) : |N p - G p| ≤ D * (M / p) * L ^ (-K) + 3 := by
    obtain ⟨hpz, hpW⟩ := hQ p hp
    have hp0 : 0 < (p : ℝ) := hz0.trans_le hpz
    have hp3 : 3 ≤ p := by exact_mod_cast hz3.trans hpz
    refine primeWindow_count_density_error hp3 (by positivity) a (fun hwin => ?_)
    have hWp : W ≤ M / p := by
      rw [le_div_iff₀ hp0, ← hWsq]
      nlinarith only [mul_le_mul_of_nonneg_left hpW hW.le]
    have hup : ((u / p : ℕ) : ℝ) ≤ M / p := by
      exact (le_div_iff₀ hp0).mpr
        ((show ((u / p : ℕ) : ℝ) * (p : ℝ) ≤ u by
          exact_mod_cast Nat.div_mul_le_self u p).trans hu)
    refine (hPNT (M / p) ((hWpow ▸ hCw).trans hWp) (max p (l / p)) (u / p)
      hwin hup).trans ?_
    have hlogs : θ * L ≤ Real.log (M / p) := hlogW ▸ Real.log_le_log hW hWp
    have hcomp := Real.rpow_le_rpow_of_nonpos (mul_pos hθ hL) hlogs (show -K ≤ 0 by linarith)
    rw [Real.mul_rpow hθ.le hL.le] at hcomp
    calc
      _ ≤ C * (M / p) * (θ ^ (-K) * L ^ (-K)) :=
        mul_le_mul_of_nonneg_left hcomp (by positivity)
      _ = _ := by dsimp [D]; ring
  have hquot : M / z = W * P ^ (2 : ℕ) := by
    rw [hz, ← hWsq]
    field_simp
  have hbudget : ∑ p ∈ Q, M / (p : ℝ) ≤ 2 * M * P ^ (2 : ℕ) := calc
    _ ≤ ∑ _ ∈ Q, M / z := Finset.sum_le_sum (fun p hp =>
      div_le_div_of_nonneg_left hM.le hz0 (hQ p hp).1)
    _ = (Q.card : ℝ) * (M / z) := by simp
    _ ≤ (2 * W) * (M / z) := mul_le_mul_of_nonneg_right hQcard (by positivity)
    _ = _ := by rw [hquot, ← mul_assoc, mul_assoc (2 : ℝ), ← pow_two, hWsq]
  have hmodel :
      |(∑ p ∈ Q, N p) - ∑ p ∈ Q, G p| ≤
        2 * D * (M * (P ^ (2 : ℕ) * L ^ (-K))) + 6 * W := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hpnt).trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      show (∑ p ∈ Q, D * (M / (p : ℝ)) * L ^ (-K)) =
        D * L ^ (-K) * (∑ p ∈ Q, M / (p : ℝ)) by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p hp; ring]
    calc
      _ ≤ D * L ^ (-K) * (2 * M * P ^ (2 : ℕ)) + (2 * W) * 3 :=
        add_le_add (mul_le_mul_of_nonneg_left hbudget (by positivity))
          (mul_le_mul_of_nonneg_right hQcard (by norm_num))
      _ = _ := by ring
  have hden :
      |(∑ m ∈ S, d m) - ∑ m ∈ S, b m| ≤ Cd * (M * L ^ (-K)) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ S, Cd * L ^ (-K) := Finset.sum_le_sum (fun m hm =>
        hDensity X hXd m (Finset.mem_filter.mp hm).1)
      _ = (S.card : ℝ) * (Cd * L ^ (-K)) := by simp
      _ ≤ _ := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hScard (by positivity)) hCd.le
  have hdec : 2 * D * (M * (P ^ (2 : ℕ) * L ^ (-K))) + Cd * (M * L ^ (-K)) ≤
      M * L ^ (-A) / 2 := by
    have hP2K : P ^ (2 : ℕ) * L ^ (-K) = L ^ (-A) * L ^ (-2 : ℝ) := by
      rw [hP2, ← Real.rpow_add hL, ← Real.rpow_add hL]
      congr 1
      dsimp [K]
      ring
    have hKb : L ^ (-K) ≤ P ^ (2 : ℕ) * L ^ (-K) := le_mul_of_one_le_left
      (Real.rpow_nonneg hL.le _) (one_le_pow₀ hP1)
    have hc : (2 * D + Cd) * L ^ (-2 : ℝ) ≤ 1 / 2 := by
      have hh : 2 * (2 * D + Cd) ≤ L ^ 2 := hlarge.trans (by nlinarith [sq_nonneg (L - 1)])
      rw [Real.rpow_neg hL.le, Real.rpow_two, ← div_eq_mul_inv, div_le_iff₀ (sq_pos_of_pos hL)]
      linarith
    calc
      _ ≤ 2 * D * (M * (P ^ (2 : ℕ) * L ^ (-K))) +
          Cd * (M * (P ^ (2 : ℕ) * L ^ (-K))) := by gcongr
      _ = (M * L ^ (-A)) * ((2 * D + Cd) * L ^ (-2 : ℝ)) := by rw [hP2K]; ring
      _ ≤ _ := by rw [div_eq_mul_one_div]; gcongr
  change ‖∑ m ∈ S, ((if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) -
    (b m : ℂ))‖ ≤ M * L ^ (-A)
  rw [Finset.sum_sub_distrib, hcount, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have he : (∑ p ∈ Q, N p) - (∑ m ∈ S, b m) =
      ((∑ p ∈ Q, N p) - ∑ p ∈ Q, G p) + ((∑ m ∈ S, d m) - ∑ m ∈ S, b m) := by
    rw [hgrid]
    ring
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add hmodel hden).trans (by linarith))

end LeanLab.KumchevLiu2007.Task913

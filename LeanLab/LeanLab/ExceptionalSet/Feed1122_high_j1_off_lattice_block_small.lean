import LeanLab.ExceptionalSet.SPLIT_leaf_high_j1_large_phase_localizes
import LeanLab.ExceptionalSet.FourierCutoff553

/-!
Feed split of `Decomp553d.leaf_high_j1_off_lattice_block_small`, the
smallness of the assigned upper block phase `indices_high_j1` away from the
half integer strips.

Source: J. Brüdern and A. Perelli, Goldbach numbers in sparse sequences,
Ann. Inst. Fourier 48 (1998), paper P0082, Lemma 9 on page 368, its proof in
section 7 on page 370, displays (40) and (41), and Theorem 2 on page 354.

The proof of Lemma 9 has two analytic inputs, which are the two leaves here.

  * `feed1122_high_j1_theorem2_block` is Theorem 2 of the paper, the
    Karacuba type bound for the plain sum `∑ e(β F(n))` over the block, used
    with `c = 3 δ` and `κ` below a fixed fraction of the constant of Theorem 2.
  * `feed1122_high_j1_parity_removal` is the Fourier removal of the parity
    condition `ν_n + 1 ≡ 0 mod 2`, displays (40) and (41) together with Lemma 4:
    if the plain sums at all shifts `t + h / 2` with `|h| ≤ X ^ δ` are small
    then the parity restricted block phase is small.

The proved assembly checks, by elementary inequalities taken from the already
proved window parameters, that every shift `t + h / 2` with `|h| ≤ X ^ δ` lies
in the range of Theorem 2 whenever `t` is off the strips, and then concludes as
in the last sentences of section 7. The index `j = 1` only multiplies each term
by the unimodular factor `e(-t)`, and the parity condition becomes
`ν_n + 1 ≡ 0 mod 2`.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Decomp553d

open Real Finset MeasureTheory Set
open LeanLab.ExceptionalSet.U1539 (nu calE majorArcs eC)
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.UpJ200.Decomp539a
open LeanLab.ExceptionalSet.Decomp553a

private theorem parity_removal_lemma4_unit_upper_z3m9x (hL : U1539.Lemma4) (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ k : ℝ, 0 < k → k < K →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ z₁ z₂ : ℝ, 0 ≤ z₁ → z₁ ≤ z₂ → z₂ ≤ 1 →
        (((Finset.Ioc (N / 2) N).filter
            (fun n : ℕ => z₁ ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) < z₂)).card : ℝ) ≤
          (z₂ - z₁) * N + C * N * (calE γ k N)⁻¹ := by
  obtain ⟨κ, B, hκ, hB⟩ := hL γ h1 h2
  refine ⟨κ, hκ, fun k hk hkK => ⟨max B 0, le_max_right _ _, 2,
    fun N hN z₁ z₂ hz1 hz12 hz2 => ?_⟩⟩
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hL0 : 0 ≤ Real.log N ^ (3 - 2 * γ) :=
    Real.rpow_nonneg (Real.log_natCast_nonneg N) _
  have hEinv : 0 ≤ (calE γ k N)⁻¹ := inv_nonneg.mpr (Real.exp_pos _).le
  have hexp : Real.exp (-κ * Real.log N ^ (3 - 2 * γ)) ≤ (calE γ k N)⁻¹ := by
    unfold U1539.calE
    rw [← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hC : 0 ≤ max B 0 := le_max_right _ _
  rcases eq_or_lt_of_le hz12 with heq | hlt
  · subst heq
    have hempty : (Finset.Ioc (N / 2) N).filter
        (fun n : ℕ => z₁ ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) < z₁) = ∅ :=
      Finset.filter_false_of_mem (fun n _ hn => lt_irrefl _ (lt_of_le_of_lt hn.1 hn.2))
    rw [hempty, Finset.card_empty, Nat.cast_zero, sub_self, zero_mul, zero_add]
    positivity
  · have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hF1 : 1 < F γ N := by
      unfold BrudernPerelli1998.F
      exact Real.one_lt_exp_iff.mpr (Real.rpow_pos_of_pos hlog γ)
    have hF : F γ N ^ (-(1 / 2 : ℝ)) < |(1 : ℝ)| := by
      rw [abs_one]; exact Real.rpow_lt_one_of_one_lt_of_neg hF1 (by norm_num)
    have hb := hB N hN1 1 hF (le_of_eq abs_one) z₂ z₁ hz1 hlt hz2
    simp only [one_mul] at hb
    have hup := (abs_le.mp hb).2
    have h3 : B * N * Real.exp (-κ * Real.log N ^ (3 - 2 * γ)) ≤
        max B 0 * N * (calE γ k N)⁻¹ := by
      have hBm : B * N ≤ max B 0 * N := mul_le_mul_of_nonneg_right (le_max_left _ _) hN0
      have hpos : 0 ≤ Real.exp (-κ * Real.log N ^ (3 - 2 * γ)) := (Real.exp_pos _).le
      calc B * N * Real.exp (-κ * Real.log N ^ (3 - 2 * γ))
          ≤ max B 0 * N * Real.exp (-κ * Real.log N ^ (3 - 2 * γ)) :=
            mul_le_mul_of_nonneg_right hBm hpos
        _ ≤ max B 0 * N * (calE γ k N)⁻¹ :=
            mul_le_mul_of_nonneg_left hexp (mul_nonneg hC hN0)
    have h4 : (z₂ - z₁) * N / 2 ≤ (z₂ - z₁) * N := by
      have : 0 ≤ (z₂ - z₁) * N := mul_nonneg (by linarith) hN0
      linarith
    linarith

/-- Proved instantiation of the unit upper bound from Lemma 4. -/
private theorem parity_removal_lemma4_unit_upper_inst_z3m9x (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ k : ℝ, 0 < k → k < K →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ z₁ z₂ : ℝ, 0 ≤ z₁ → z₁ ≤ z₂ → z₂ ≤ 1 →
        (((Finset.Ioc (N / 2) N).filter
            (fun n : ℕ => z₁ ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) < z₂)).card : ℝ) ≤
          (z₂ - z₁) * N + C * N * (calE γ k N)⁻¹ :=
  parity_removal_lemma4_unit_upper_z3m9x U1539.KaracubaSplit.lemma4_proved γ h1 h2

private theorem unfiltered_interval_small_z3m9x (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ lo hi : ℕ, lo ≤ hi → hi ≤ N → ∀ β : ℝ,
            F γ N ^ (δ - 1) < |β| → |β| ≤ 2 * F γ N ^ δ →
              ‖∑ n ∈ Finset.Ioc lo hi, eC (β * F γ n)‖ ≤ (N : ℝ) * calE γ κ N ^ (-(2 : ℝ)) := by
  obtain ⟨d, hd, hsum⟩ := UpJ200.Decomp467a.far_phase_of_karacuba
    U1539.KaracubaSplit.lemma10_proved γ h1 h2
  refine ⟨min (4 * d) 1, lt_min (by positivity) one_pos, fun δ hδ hδcap => ?_⟩
  have hδ1 : δ ≤ 1 := (hδcap.trans_le (min_le_right _ _)).le
  obtain ⟨k, hk, hsum⟩ := hsum (δ / 4) (by positivity)
    (by have := hδcap.trans_le (min_le_left _ _); linarith)
  refine ⟨k / 4, by positivity, fun κ hκ hκcap => ?_⟩
  obtain ⟨C, hC, M₀, hsum⟩ := hsum (4 * κ) (by positivity) (by linarith)
  -- Retain half intervals whose endpoint exceeds the chosen power of N.
  let p : ℝ := 1 - δ / 8
  have hp : 0 < p := by dsimp [p]; linarith
  have hpHalf : 1 / 2 ≤ p := by dsimp [p]; linarith
  have hpOne : p ≤ 1 := by dsimp [p]; linarith
  have hq : 0 < 3 - 2 * γ := by linarith
  have hqOne : 3 - 2 * γ ≤ 1 := by linarith
  have hlogLim : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hELim : Filter.Tendsto (fun N : ℕ => calE γ κ N) Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp (((tendsto_rpow_atTop hq).comp hlogLim).const_mul_atTop hκ)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (M₀ : ℝ))
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp
    (hELim.eventually_ge_atTop (8 * C))
  obtain ⟨N₄, hN₄⟩ := DyadicScale745.cutoff_tail_budget γ δ κ 2 h1 h2 hδ hκ
    (by norm_num)
  refine ⟨max 2 (max N₂ (max N₃ N₄)), fun N hN lo hi hlo hhi β hβlo hβhi => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1R
  have hE : 0 < calE γ κ N := Real.exp_pos _
  let w : ℝ := calE γ κ N ^ (-(2 : ℝ))
  have hw : 0 ≤ w := Real.rpow_nonneg hE.le _
  have hCinv : C * (calE γ κ N)⁻¹ ≤ 1 / 8 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hE]
    have h8 := hN₃ N (by omega)
    change 8 * C ≤ calE γ κ N at h8
    linarith
  let L : ℕ := ⌊(N : ℝ) ^ p⌋₊
  -- The two omitted prefixes use at most half of the required bound.
  have htail : 2 * (L : ℝ) ≤ (N : ℝ) * w / 2 := by
    simpa only [L, p, w] using hN₄ N (by omega)
  let f : ℕ → ℂ := fun n => eC (β * F γ n)
  have hunit (n : ℕ) : ‖f n‖ ≤ 1 := (U1539.norm_eC _).le
  have hhalf (m : ℕ) (hm : L < m) (_hmN : m ≤ N) :
      ‖∑ n ∈ Finset.Ioc (m / 2) m, f n‖ ≤ (m : ℝ) * (w / 8) := by
    have hmp : (N : ℝ) ^ p ≤ m := (Nat.lt_of_floor_lt hm).le
    have hmPos : (0 : ℝ) < m := (Real.rpow_pos_of_pos hNpos p).trans_le hmp
    have hm₀ : M₀ ≤ m := by exact_mod_cast (hN₂ N (by omega)).trans hmp
    have hpγ : 1 - δ / 4 ≤ p ^ γ := by
      have h := Real.rpow_le_rpow_of_exponent_ge hp hpOne (by linarith : γ ≤ 2)
      rw [Real.rpow_two] at h
      dsimp [p] at h
      nlinarith only [h, sq_nonneg (δ / 8)]
    have hpower : (1 - δ / 4) * Real.log (N : ℝ) ^ γ ≤ Real.log (m : ℝ) ^ γ :=
      (mul_le_mul_of_nonneg_right hpγ (Real.rpow_nonneg hlogN _)).trans
        (DyadicScale745.log_power_le_of_rpow_le N m p γ hN1R hp.le (by linarith) hmp)
    have hrad : F γ m ^ (3 * (δ / 4) - 1) ≤ F γ N ^ (δ - 1) := by
      simp only [F, ← Real.exp_mul]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonpos_right hpower (by linarith : 3 * (δ / 4) - 1 ≤ 0)
      have hd : 0 ≤ (3 * δ ^ 2 / 16) * Real.log (N : ℝ) ^ γ :=
        mul_nonneg (by positivity) (Real.rpow_nonneg hlogN _)
      nlinarith only [h, hd]
    have hfreq : |β| ≤ 2 * F γ m ^ (6 * (δ / 4)) := by
      refine hβhi.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      simp only [F, ← Real.exp_mul]
      apply Real.exp_le_exp.mpr
      have hl := mul_le_mul_of_nonneg_right hpower (by positivity : 0 ≤ 6 * (δ / 4))
      have hd : 0 ≤ (1 - 3 * δ / 4) * (δ / 2) * Real.log (N : ℝ) ^ γ :=
        mul_nonneg (mul_nonneg (by linarith) (by positivity)) (Real.rpow_nonneg hlogN _)
      nlinarith only [hl, hd]
    have hdq : (1 / 2) * Real.log (N : ℝ) ^ (3 - 2 * γ) ≤
        Real.log (m : ℝ) ^ (3 - 2 * γ) := by
      have hqscale : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (3 - 2 * γ) := by
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
            (by norm_num : (1 / 2 : ℝ) ≤ 1) hqOne)
      have hmhalf : (N : ℝ) ^ (1 / 2 : ℝ) ≤ m :=
        (rpow_le_rpow_of_exponent_le hN1R hpHalf).trans hmp
      exact (mul_le_mul_of_nonneg_right hqscale (Real.rpow_nonneg hlogN _)).trans
        (DyadicScale745.log_power_le_of_rpow_le N m (1 / 2) (3 - 2 * γ)
          hN1R (by norm_num) hq.le hmhalf)
    have hdecay : calE γ (4 * κ) m ^ (-(3 / 2 : ℝ)) ≤
        w * (calE γ κ N)⁻¹ := by
      dsimp [w]
      rw [← Real.rpow_neg_one, ← Real.rpow_add hE]
      simp only [calE, ← Real.exp_mul]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hdq hκ.le
      nlinarith only [h]
    have hscalar : C * calE γ (4 * κ) m ^ (-(3 / 2 : ℝ)) ≤ w / 8 := by
      calc
        _ ≤ C * (w * (calE γ κ N)⁻¹) := mul_le_mul_of_nonneg_left hdecay hC.le
        _ = w * (C * (calE γ κ N)⁻¹) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hCinv hw).trans_eq (by ring)
    have hphase := hsum m hm₀ β (hrad.trans_lt hβlo) hfreq
    change ‖∑ n ∈ Finset.Ioc (m / 2) m, f n‖ ≤ _ at hphase
    calc
      _ ≤ C * (m : ℝ) * calE γ (4 * κ) m ^ (-(3 / 2 : ℝ)) := hphase
      _ = (m : ℝ) * (C * calE γ (4 * κ) m ^ (-(3 / 2 : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hscalar hmPos.le
  have hlen : (lo + hi : ℝ) ≤ 2 * (N : ℝ) := by
    exact_mod_cast (show lo + hi ≤ 2 * N by omega)
  refine (SubintervalSum745.interval_norm_le_of_half_norm_le f N L (w / 8)
    (by positivity) hunit hhalf lo hi hlo hhi).trans ?_
  have hcoef := mul_le_mul_of_nonneg_right hlen hw
  change 2 * (lo + hi : ℝ) * (w / 8) + 2 * L ≤ (N : ℝ) * w
  nlinarith only [htail, hcoef]

/-- Proved helper: parity block estimate from small shifted sums, copy of
`ParityRemoval745.parity_block_of_small_shifts`. -/
private theorem parity_block_of_small_shifts_z3m9x (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (s : ℕ → Finset ℕ) (hs : ∀ N, s N ⊆ Finset.Ioc (N / 2) N) (j : ℤ) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ t : ℝ,
        (∀ h : ℤ, (|h| : ℝ) ≤ calE γ κ N ^ (2 : ℝ) →
          ‖∑ n ∈ s N, eC ((t + (h : ℝ) / 2) * F γ n)‖ ≤
            (N : ℝ) * calE γ κ N ^ (-(2 : ℝ))) →
        ‖∑ n ∈ (s N).filter (fun n : ℕ => Even (nu γ n + j)), eC (t * (F γ n - j))‖ ≤
          (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) := by
  classical
  obtain ⟨η, hη, hcount⟩ := parity_removal_lemma4_unit_upper_inst_z3m9x γ h1 h2
  refine ⟨η / 2, by positivity, fun κ hκ hκη => ?_⟩
  obtain ⟨B, _, Nc, hcount⟩ := hcount κ hκ (by linarith)
  have hlogLim : Filter.Tendsto (fun N : ℕ => log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hELim : Filter.Tendsto (fun N : ℕ => calE γ κ N) Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp
      (((tendsto_rpow_atTop (by linarith : (0 : ℝ) < 3 - 2 * γ)).comp hlogLim).const_mul_atTop hκ)
  obtain ⟨Nb, hb⟩ := Filter.eventually_atTop.mp
    ((hELim.eventually_ge_atTop 2).and
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp hELim).eventually_ge_atTop
        (10 + 2 * B)))
  refine ⟨max Nc Nb, fun N hN t hshift => ?_⟩
  let E : ℝ := calE γ κ N
  let Δ : ℝ := E⁻¹
  let H : ℕ := ⌊E ^ (2 : ℕ)⌋₊
  let U : ℝ := (N : ℝ) * E ^ (-(2 : ℝ))
  obtain ⟨hE2, hT⟩ := hb N (by omega)
  change 2 ≤ E at hE2
  have hE : 1 < E := by linarith
  have hEpos : 0 < E := zero_lt_one.trans hE
  have hΔ : 0 < Δ := inv_pos.mpr hEpos
  have hΔ1 : Δ < 1 := inv_lt_one_of_one_lt₀ hE
  change 10 + 2 * B ≤ E ^ (1 / 6 : ℝ) at hT
  have hband (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hlen : b - a = Δ / 2) :
      (((Finset.Ioc (N / 2) N).filter
        (fun n : ℕ => a ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) < b)).card : ℝ) ≤
        (1 / 2 + B) * N * Δ := by
    have h := hcount N (by omega) a b ha hab hb
    change _ ≤ (b - a) * N + B * N * Δ at h
    rw [hlen] at h
    linarith
  have hslo := hband 0 (Δ / 2) (by norm_num) (by positivity)
    (by linarith) (by ring)
  have hshi := hband (1 - Δ / 2) 1 (by linarith) (by linarith) le_rfl (by ring)
  have hcard : ((s N).card : ℝ) ≤ N := by
    apply Nat.cast_le.mpr
    exact (Finset.card_le_card (hs N)).trans (by rw [Nat.card_Ioc]; omega)
  have hboundary :
      (((s N).filter (fun n : ℕ => Int.fract (F γ n) < Δ / 2 ∨
        1 - Δ / 2 < Int.fract (F γ n))).card : ℝ) ≤ (1 + 2 * B) * N * Δ := by
    rw [Finset.filter_or]
    have hlow : ((s N).filter (fun n : ℕ => Int.fract (F γ n) < Δ / 2)) ⊆
        (Finset.Ioc (N / 2) N).filter (fun n : ℕ => 0 ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) < Δ / 2) := by
      intro n hn
      obtain ⟨hn, hl⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hs N hn, Int.fract_nonneg _, hl⟩
    have hhigh : ((s N).filter (fun n : ℕ => 1 - Δ / 2 < Int.fract (F γ n))) ⊆
        (Finset.Ioc (N / 2) N).filter (fun n : ℕ => 1 - Δ / 2 ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) < 1) := by
      intro n hn
      obtain ⟨hn, hh⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hs N hn, hh.le, Int.fract_lt_one _⟩
    have hsum : (((s N).filter (fun n : ℕ => Int.fract (F γ n) < Δ / 2) ∪
        (s N).filter (fun n : ℕ => 1 - Δ / 2 < Int.fract (F γ n))).card : ℝ) ≤
        (((s N).filter (fun n : ℕ => Int.fract (F γ n) < Δ / 2)).card : ℝ) +
        (((s N).filter (fun n : ℕ => 1 - Δ / 2 < Int.fract (F γ n))).card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    have hl := (Nat.cast_le.mpr (Finset.card_le_card hlow)).trans hslo
    have hh := (Nat.cast_le.mpr (Finset.card_le_card hhigh)).trans hshi
    linarith only [hsum, hl, hh]
  have hH : E ^ (2 : ℕ) ≤ (H : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hHupper : (H : ℝ) ≤ E ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    exact Nat.floor_le (sq_nonneg E)
  have hmass : 5 / Δ * U = 5 * (N : ℝ) * Δ := by
    have hE2 : E ^ (-(2 : ℝ)) = (E ^ (2 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hEpos.le, Real.rpow_two]
    dsimp [U, Δ]
    rw [hE2]
    field_simp [hEpos.ne'] <;> ring
  have htail : 4 * (s N).card / (Δ * ((H : ℝ) + 1)) ≤ 4 * N * Δ := by
    have hden : 0 < Δ * ((H : ℝ) + 1) := by positivity
    apply (div_le_iff₀ hden).mpr
    have hH' : 1 ≤ Δ * Δ * ((H : ℝ) + 1) := by
      calc
        1 = Δ * Δ * E ^ (2 : ℕ) := by dsimp [Δ]; field_simp [hEpos.ne']
        _ ≤ _ := by gcongr
    have hNt := mul_le_mul_of_nonneg_left hH' (by positivity : 0 ≤ 4 * (N : ℝ))
    nlinarith only [hcard, hNt]
  have hbudget : (10 + 2 * B) * (N : ℝ) * Δ ≤ (N : ℝ) * E ^ (-(5 / 6 : ℝ)) := by
    have hpow : E ^ (1 / 6 : ℝ) * Δ = E ^ (-(5 / 6 : ℝ)) := by
      dsimp [Δ]
      rw [← Real.rpow_neg_one, ← Real.rpow_add hEpos]
      norm_num
    calc
      _ ≤ E ^ (1 / 6 : ℝ) * N * Δ := by gcongr
      _ = _ := by rw [← hpow]; ring
  apply le_of_not_gt
  intro hlarge
  have hthreshold :
      (((s N).filter (fun n : ℕ => Int.fract (F γ n) < Δ / 2 ∨
        1 - Δ / 2 < Int.fract (F γ n))).card : ℝ) +
        4 * (s N).card / (Δ * ((H : ℝ) + 1)) + (5 / Δ) * U <
        ‖∑ n ∈ (s N).filter (fun n : ℕ => Even (nu γ n + j)), eC (t * (F γ n - j))‖ := by
    change (N : ℝ) * E ^ (-(5 / 6 : ℝ)) < _ at hlarge
    rw [hmass]
    nlinarith only [hboundary, htail, hbudget, hlarge, mul_nonneg (Nat.cast_nonneg N) hΔ.le]
  have hsmall (h : ℤ) (hh : h ∈ Finset.Icc (-(H : ℤ)) H)
      (_hfar : (-1 : ℝ) < |t + (h : ℝ) / 2|) :
      ‖∑ n ∈ s N, eC ((t + (h : ℝ) / 2) * F γ n)‖ ≤ U := by
    have hh' : |h| ≤ (H : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hh)
    have hhR : (|h| : ℝ) ≤ (H : ℝ) := by exact_mod_cast hh'
    exact hshift h (hhR.trans hHupper)
  obtain ⟨h, -, himpossible⟩ := FourierCutoff553.shifted_block_gap (s N) (fun n : ℕ => F γ n)
    t j Δ H (-1) U hΔ hΔ1 (by unfold U; positivity) hsmall hthreshold
  linarith [abs_nonneg (t - (h : ℝ) / 2)]

/-- LEAF: P0082 Theorem 2 on page 354, applied on the upper block
`3 N / 4 < n ≤ N` with `c = 3 δ`: for `X ^ (δ - 1) < |β| ≤ 2 X ^ δ` the plain sum
`∑ e(β F(n))` over the block is at most `N exp(-K (log N) ^ (3 - 2 γ))`, and
taking `κ` at most a fixed fraction of `K` this is at most `N E ^ (-2)`.
The block is a subinterval of the dyadic range of Theorem 2; the Karacuba
estimate Lemma 10 on page 370 that proves Theorem 2 holds uniformly over
subintervals. Class HARD, a cited analytic theorem. -/
theorem feed1122_high_j1_theorem2_block (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ β : ℝ,
          F γ N ^ (δ - 1) < |β| → |β| ≤ 2 * F γ N ^ δ →
            ‖∑ n ∈ (Finset.Ioc (N / 2) N).filter (fun n => ¬ n ≤ 3 * N / 4),
                eC (β * F γ n)‖ ≤ (N : ℝ) * calE γ κ N ^ (-2 : ℝ) := by
  obtain ⟨d, hd, hsum⟩ := unfiltered_interval_small_z3m9x γ h1 h2
  refine ⟨d, hd, fun δ hδ hδd => ?_⟩
  obtain ⟨k, hk, hsum⟩ := hsum δ hδ hδd
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  obtain ⟨N₀, hsum⟩ := hsum κ hκ hκk
  refine ⟨N₀, fun N hN β hlo hhi => ?_⟩
  have hblock : (Finset.Ioc (N / 2) N).filter (fun n => ¬ n ≤ 3 * N / 4) =
      Finset.Ioc (3 * N / 4) N := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    omega
  rw [hblock]
  exact hsum N hN (3 * N / 4) N (by omega) le_rfl β hlo hhi

/-- LEAF: P0082 section 7 page 370, displays (40) and (41) with Lemma 4 on
page 359: the Fourier removal of the parity condition `ν_n + 1 ≡ 0 mod 2`. The
indicator of the condition is replaced by a smoothed periodic function with
Fourier coefficients `c_h ≪ min(1, A ^ (-1) h ^ (-2))`, `A = E ^ (-1)`; Lemma 4
counts the `n` where the smoothing differs from the indicator; the terms with
`|h| ≤ X ^ δ` are bounded by the hypothesis and the remaining terms by the
coefficient tail. The truncation is at `X ^ δ` rather than the paper's
`E ^ (2 / 3)`, since the threshold here is `N E ^ (-(5 / 6))`. Class HARD. -/
theorem feed1122_high_j1_parity_removal (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ t : ℝ,
          (∀ h : ℤ, (|h| : ℝ) ≤ F γ N ^ δ →
            ‖∑ n ∈ (Finset.Ioc (N / 2) N).filter (fun n => ¬ n ≤ 3 * N / 4),
                eC ((t + (h : ℝ) / 2) * F γ n)‖ ≤ (N : ℝ) * calE γ κ N ^ (-2 : ℝ)) →
          ‖blockPhase (indices_high_j1 γ N) (fun n => F γ n - (1 : ℤ)) t‖ ≤
            (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) := by
  classical
  let s : ℕ → Finset ℕ := fun N => (Finset.Ioc (N / 2) N).filter (fun n : ℕ => ¬ n ≤ 3 * N / 4)
  have hs : ∀ N, s N ⊆ Finset.Ioc (N / 2) N := fun _ => Finset.filter_subset _ _
  have hidx : ∀ N, indices_high_j1 γ N =
      (s N).filter (fun n : ℕ => Even (nu γ n + (1 : ℤ))) := by
    intro N
    ext n
    simp only [indices_high_j1, s, Finset.mem_filter]
    tauto
  obtain ⟨k, hk, hparity⟩ := parity_block_of_small_shifts_z3m9x γ h1 h2 s hs 1
  refine ⟨1, one_pos, fun δ hδ _ => ⟨k, hk, fun κ hκ hκk => ?_⟩⟩
  obtain ⟨N₀, hparity⟩ := hparity κ hκ hκk
  obtain ⟨N₁, hscale⟩ := UpJ200.Decomp404e.calE_power_le_F_power γ κ 2 δ h1 hδ
  refine ⟨max N₀ N₁, fun N hN t hsmall => ?_⟩
  rw [blockPhase, hidx]
  exact hparity N (by omega) t
    (fun h hh => hsmall h (hh.trans (hscale N (by omega))))

/-- Proved helper, P0082 page 370 proof of Lemma 9: for `t` off the strips every
shift `t + h / 2` with `|h| ≤ X ^ δ` lies in the range of Theorem 2. -/
theorem feed1122_j1_shift_range (E X δ t : ℝ) (h : ℤ)
    (ht : |t| ≤ 2 * E ^ (2 / 3 : ℝ)) (hW1 : 2 * E ^ (2 / 3 : ℝ) ≤ X ^ δ)
    (hW2 : 4 * E ^ (2 / 3 : ℝ) + 2 ≤ E ^ (3 / 4 : ℝ)) (hW3 : X ^ (δ - 1) ≤ 1)
    (hoff : ∀ h : ℤ, (|h| : ℝ) ≤ E ^ (3 / 4 : ℝ) → X ^ (δ - 1) < |t - (h : ℝ) / 2|)
    (hh : (|h| : ℝ) ≤ X ^ δ) :
    X ^ (δ - 1) < |t + (h : ℝ) / 2| ∧ |t + (h : ℝ) / 2| ≤ 2 * X ^ δ := by
  have hh2 : |(h : ℝ) / 2| = (|h| : ℝ) / 2 := by
    rw [abs_div]; norm_num
  constructor
  · by_cases hc : (|h| : ℝ) ≤ E ^ (3 / 4 : ℝ)
    · have := hoff (-h) (by push_cast; rwa [abs_neg])
      have he : t - (((-h : ℤ) : ℝ)) / 2 = t + (h : ℝ) / 2 := by push_cast; ring
      rwa [he] at this
    · push Not at hc
      have htri : |(h : ℝ) / 2| ≤ |t + (h : ℝ) / 2| + |t| := by
        have := abs_sub (t + (h : ℝ) / 2) t
        simpa using this
      linarith
  · calc |t + (h : ℝ) / 2| ≤ |t| + |(h : ℝ) / 2| := abs_add_le _ _
      _ ≤ 2 * X ^ δ := by
        rw [hh2]
        have : 0 ≤ (|h| : ℝ) := abs_nonneg _
        linarith

/-- Assembly, statement copied verbatim from
`Decomp553d.leaf_high_j1_off_lattice_block_small`. P0082 page 370 proof of
Lemma 9: the block phase is small off the half integer strips, from the two
leaves and the proved shift range helper. -/
theorem leaf_high_j1_off_lattice_block_small_feed (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ a ∈ oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N),
            ∀ b ∈ oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N),
              (∀ h : ℤ, (|h| : ℝ) ≤ calE γ κ N ^ (3 / 4 : ℝ) →
                F γ N ^ (δ - 1) < |(b - a) - (h : ℝ) / 2|) →
              ‖blockPhase (indices_high_j1 γ N) (fun n => F γ n - (1 : ℤ)) (b - a)‖ ≤
                (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) := by
  obtain ⟨δT, hδT, HT⟩ := feed1122_high_j1_theorem2_block γ h1 h2
  obtain ⟨δP, hδP, HP⟩ := feed1122_high_j1_parity_removal γ h1 h2
  refine ⟨min (min δT δP) 1, lt_min (lt_min hδT hδP) one_pos, ?_⟩
  intro δ hδ hδs
  have hδT' : δ < δT := hδs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδP' : δ < δP := hδs.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδ1 : δ ≤ 1 := (hδs.trans_le (min_le_right _ _)).le
  obtain ⟨κT, hκT, HT⟩ := HT δ hδ hδT'
  obtain ⟨κP, hκP, HP⟩ := HP δ hδ hδP'
  refine ⟨min κT κP, lt_min hκT hκP, ?_⟩
  intro κ hκ hκs
  obtain ⟨NT, HT⟩ := HT κ hκ (hκs.trans (min_le_left _ _))
  obtain ⟨NP, HP⟩ := HP κ hκ (hκs.trans (min_le_right _ _))
  obtain ⟨NW, HW⟩ := phase_window_parameters γ δ κ h1 h2 hδ hδ1 hκ
  refine ⟨max (max NT NP) NW, ?_⟩
  intro N hN a ha b hb hoff
  have hNT : NT ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNP : NP ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hNW : NW ≤ N := (le_max_right _ _).trans hN
  obtain ⟨-, -, -, -, -, -, hW1, hW2, hW3⟩ := HW N hNW
  simp only [oddDomain, Set.mem_inter_iff, Set.mem_Icc] at ha hb
  have hba : |b - a| ≤ 2 * calE γ κ N ^ (2 / 3 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [ha.2.1, ha.2.2, hb.2.1, hb.2.2]
  refine HP N hNP (b - a) (fun h hh => ?_)
  obtain ⟨hlo, hhi⟩ := feed1122_j1_shift_range (calE γ κ N) (F γ N) δ (b - a) h
    hba hW1 hW2 hW3 hoff hh
  exact HT N hNT _ hlo hhi

end LeanLab.ExceptionalSet.Decomp553d

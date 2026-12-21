import LeanLab.ExceptionalSet.SPLIT_leaf_inner_high_j0

/-!
Feed split of `Decomp553b.leaf_high_j0_large_phase_strip`, the localization of
the large values of the assigned upper block phase `indices_high_j0` into the
finite union of half integer strips.

Source: J. Brüdern and A. Perelli, Goldbach numbers in sparse sequences,
Ann. Inst. Fourier 48 (1998), paper P0082, Lemma 9 on page 368, its proof in
section 7 on page 370, displays (40) and (41), and Theorem 2 on page 354.

The proof of Lemma 9 has two analytic inputs, which are the two leaves here.

  * `feed1122_high_j0_theorem2_block` is Theorem 2 of the paper, the
    Karacuba type bound for the plain sum `∑ e(β F(n))` over the block, used
    with `c = 3 δ` and `κ` below a fixed fraction of the constant of Theorem 2.
  * `feed1122_high_j0_parity_removal` is the Fourier removal of the parity
    condition `ν_n ≡ 0 mod 2`, displays (40) and (41) together with Lemma 4:
    if the plain sums at all shifts `t + h / 2` with `|h| ≤ X ^ δ` are small
    then the parity restricted block phase is small.

The proved assembly checks, by elementary inequalities taken from the already
proved window parameters, that every shift `t + h / 2` with `|h| ≤ X ^ δ` lies
in the range of Theorem 2 whenever `t` is off the strips, and then concludes as
in the last sentences of section 7.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Decomp553b

open Real Finset MeasureTheory Set
open LeanLab.ExceptionalSet.U1539 (nu calE majorArcs eC)
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.UpJ200.Decomp539a
open LeanLab.ExceptionalSet.Decomp553a
open Filter Topology
open LeanLab.ExceptionalSet.U1539 (expSumF norm_eC)
open LeanLab.ExceptionalSet.U1539.KaracubaSplit (theorem2_of_elimination leaf_karLemma2_elimination)
open LeanLab.ExceptionalSet.UpJ200.Decomp404e (phaseSum)
open LeanLab.ExceptionalSet.DQLemma9 (even_floor_iff_l9 leaf_trapezoid_fourier_l9 eC_add_l9 leaf_inv_sq_tail_l9 trapL9)


/-- Private transplant of P0082 Theorem 2 on arbitrary subintervals. -/
private theorem hj0_interval_theorem2 (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∀ c C : ℝ, 0 < c → c < 1 → 0 < C → C < γ - 1 →
      ∃ κ A : ℝ, 0 < κ ∧ 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N →
        ∀ u v : ℕ, v ≤ N → ∀ t : ℝ, F γ N ^ (-c) ≤ |t| → |t| ≤ F γ N ^ C →
          ‖∑ n ∈ Finset.Ioc u v, eC (t * F γ n)‖ ≤
            A * N * Real.exp (-κ * Real.log N ^ (3 - 2 * γ)) := by
  intro c C hc hc1 hC hCγ
  have hγ : 0 < γ := by linarith
  let p : ℝ := 3 - 2 * γ
  have hp : 0 < p := by dsimp [p]; linarith
  have hp1 : 0 < 1 - p := by dsimp [p]; linarith
  let c₁ := (c + 1) / 2
  let C₁ := (C + (γ - 1)) / 2
  have hc₁ : 0 < c₁ := by dsimp [c₁]; linarith
  have hC₁ : 0 < C₁ := by dsimp [C₁]; linarith
  obtain ⟨η, B, hη, hsource⟩ := (theorem2_of_elimination leaf_karLemma2_elimination)
    γ h1 h2 c₁ C₁ hc₁ (by dsimp [c₁]; linarith) hC₁ (by dsimp [C₁]; linarith)
  let D := |B| + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hBD : B ≤ D := by dsimp [D]; linarith [le_abs_self B]
  let r := max (c / c₁) (C / C₁)
  have hr : 0 < r := (div_pos hc hc₁).trans_le (le_max_left _ _)
  have hr1 : r < 1 := max_lt
    ((div_lt_one hc₁).mpr (by dsimp [c₁]; linarith))
    ((div_lt_one hC₁).mpr (by dsimp [C₁]; linarith))
  let q₀ := r ^ (1 / γ)
  have hq₀ : 0 < q₀ := Real.rpow_pos_of_pos hr _
  have hq₀1 : q₀ < 1 := Real.rpow_lt_one hr.le hr1 (one_div_pos.mpr hγ)
  have hq₀γ : q₀ ^ γ = r := by
    dsimp [q₀]
    rw [← Real.rpow_mul hr.le, one_div, inv_mul_cancel₀ hγ.ne', Real.rpow_one]
  have hc_scale : c ≤ c₁ * q₀ ^ γ := by
    rw [hq₀γ, mul_comm]
    exact (div_le_iff₀ hc₁).mp (le_max_left _ _)
  have hC_scale : C ≤ C₁ * q₀ ^ γ := by
    rw [hq₀γ, mul_comm]
    exact (div_le_iff₀ hC₁).mp (le_max_right _ _)
  let q := (q₀ + 1) / 2
  have hq : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hqGap : 0 < q - q₀ := by dsimp [q]; linarith
  let κ := η * q₀ ^ p / 2
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have htLog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htGain : Tendsto (fun N : ℕ => κ * Real.log (N : ℝ) ^ p) atTop atTop :=
    ((tendsto_rpow_atTop hp).comp htLog).const_mul_atTop hκ
  have htCut : Tendsto (fun N : ℕ => (N : ℝ) ^ (q - q₀)) atTop atTop :=
    (tendsto_rpow_atTop hqGap).comp tendsto_natCast_atTop_atTop
  have hbudget (a L : ℝ) (ha : 0 < a) :
      ∀ᶠ N : ℕ in atTop, Real.log L + κ * Real.log (N : ℝ) ^ p ≤ a * Real.log (N : ℝ) := by
    have hlin := (htLog.const_mul_atTop (show 0 < a / 2 by positivity)).eventually_ge_atTop
      (Real.log L)
    have hpow := (((tendsto_rpow_atTop hp1).comp htLog).const_mul_atTop
      (show 0 < a / 2 by positivity)).eventually_ge_atTop κ
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ), hlin, hpow] with N hN hlin hpow
    have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    change κ ≤ (a / 2) * Real.log (N : ℝ) ^ (1 - p) at hpow
    change Real.log L ≤ (a / 2) * Real.log (N : ℝ) at hlin
    have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hL.le p)
    rw [mul_assoc, ← Real.rpow_add hL, sub_add_cancel, Real.rpow_one] at hmul
    linarith
  have hlarge : ∀ᶠ N : ℕ in atTop, ∀ u v : ℕ, u ≤ v → v ≤ N → ∀ t : ℝ,
      F γ N ^ (-c) ≤ |t| → |t| ≤ F γ N ^ C →
        ‖∑ n ∈ Finset.Ioc u v, eC (t * F γ n)‖ ≤ N * Real.exp (-κ * Real.log N ^ p) := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ), htCut.eventually_ge_atTop (4 : ℝ),
      htGain.eventually_ge_atTop (Real.log (16 * D)), hbudget (1 - q) 4 (by linarith),
      hbudget q 32 hq] with N hN hcut hgain htail hendpoint
    intro u v huv hv t htlo hthi
    have hN₁ : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hNpos : (0 : ℝ) < N := zero_lt_one.trans hN₁
    have hL : 0 < Real.log (N : ℝ) := Real.log_pos hN₁
    have hLp : 0 ≤ Real.log (N : ℝ) ^ p := Real.rpow_nonneg hL.le _
    have hcut' : 4 * (N : ℝ) ^ q₀ ≤ (N : ℝ) ^ q := by
      calc
        _ ≤ (N : ℝ) ^ (q - q₀) * (N : ℝ) ^ q₀ :=
          mul_le_mul_of_nonneg_right hcut (Real.rpow_nonneg hNpos.le _)
        _ = _ := by rw [← Real.rpow_add hNpos, sub_add_cancel]
    let s := Real.exp (-κ * Real.log (N : ℝ) ^ p)
    have hs : 0 < s := Real.exp_pos _
    have htare : 4 * (N : ℝ) ^ q ≤ N * s := by
      calc
        _ = Real.exp (Real.log 4 + Real.log (N : ℝ) * q) := by
          rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4),
            ← Real.rpow_def_of_pos hNpos]
        _ ≤ Real.exp (Real.log (N : ℝ) + -κ * Real.log (N : ℝ) ^ p) :=
          Real.exp_le_exp.mpr (by nlinarith only [htail])
        _ = _ := by rw [Real.exp_add, Real.exp_log hNpos]
    have hsmall (m : ℕ) (hmcut : (N : ℝ) ^ q ≤ (m : ℝ)) :
        ‖phaseSum γ m t‖ ≤ (m : ℝ) * (s / 8) := by
      let m₀ := m / 2
      have hmlarge : 4 ≤ m := by
        have hOne : 1 ≤ (N : ℝ) ^ q₀ := Real.one_le_rpow hN₁.le hq₀.le
        exact_mod_cast (show (4 : ℝ) ≤ (m : ℝ) by
          calc
            _ ≤ 4 * (N : ℝ) ^ q₀ := by linarith
            _ ≤ _ := hcut'.trans hmcut)
      have hm₀ : 1 ≤ m₀ := by dsimp [m₀]; omega
      have hm₀cut : (N : ℝ) ^ q₀ ≤ (m₀ : ℝ) := by
        have hm : (m : ℝ) ≤ 4 * (m₀ : ℝ) := by
          exact_mod_cast (show m ≤ 4 * m₀ by dsimp [m₀]; omega)
        linarith [(hcut'.trans hmcut).trans hm]
      have hm₀double : (N : ℝ) ^ q₀ ≤ 2 * (m₀ : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) m₀, hm₀cut]
      have hpow (x a : ℝ) (hx : (N : ℝ) ^ q₀ ≤ x) (ha : 0 ≤ a) :
          q₀ ^ a * Real.log (N : ℝ) ^ a ≤ Real.log x ^ a := by
        have hlog := Real.log_le_log (Real.rpow_pos_of_pos hNpos q₀) hx
        rw [Real.log_rpow hNpos] at hlog
        have hlog' : q₀ * Real.log (N : ℝ) ≤ Real.log x := by simpa [mul_comm] using hlog
        rw [← Real.mul_rpow hq₀.le hL.le]
        exact Real.rpow_le_rpow (mul_nonneg hq₀.le hL.le) hlog' ha
      have hscaledLog (x a b : ℝ) (hx : (N : ℝ) ^ q₀ ≤ x) (hab : a ≤ b * q₀ ^ γ)
          (hb : 0 ≤ b) : Real.log (N : ℝ) ^ γ * a ≤ Real.log x ^ γ * b := by
        calc
          _ ≤ Real.log (N : ℝ) ^ γ * (b * q₀ ^ γ) :=
            mul_le_mul_of_nonneg_left hab (Real.rpow_nonneg hL.le _)
          _ = (q₀ ^ γ * Real.log (N : ℝ) ^ γ) * b := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hpow x γ hx hγ.le) hb
      have hlo : F γ (2 * (m₀ : ℝ)) ^ (-c₁) ≤ |t| := by
        refine le_trans ?_ htlo
        simp only [F, ← Real.exp_mul, Real.exp_le_exp]
        linarith [hscaledLog _ _ _ hm₀double hc_scale hc₁.le]
      have hhi : |t| ≤ F γ m₀ ^ C₁ := by
        refine hthi.trans ?_
        simp only [F, ← Real.exp_mul, Real.exp_le_exp]
        exact hscaledLog _ _ _ hm₀cut hC_scale hC₁.le
      have hcomp : D * Real.exp (-η * Real.log (m₀ : ℝ) ^ p) ≤ s / 16 := by
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).mpr
        calc
          _ = Real.exp (-η * Real.log (m₀ : ℝ) ^ p + Real.log (16 * D)) := by
            rw [Real.exp_add, Real.exp_log (by positivity : 0 < 16 * D)]
            ring
          _ ≤ s := by
            apply Real.exp_le_exp.mpr
            have hgrow := mul_le_mul_of_nonneg_left (hpow _ p hm₀cut hp.le) hη.le
            dsimp only [κ] at hgain ⊢
            nlinarith only [hgrow, hgain]
      have htwo : (2 : ℝ) ≤ (m : ℝ) * (s / 16) := by
        have hmargin : (32 : ℝ) ≤ (N : ℝ) ^ q * s := by
          calc
            _ = Real.exp (Real.log 32) := (Real.exp_log (by norm_num)).symm
            _ ≤ Real.exp (Real.log (N : ℝ) * q + -κ * Real.log (N : ℝ) ^ p) :=
              Real.exp_le_exp.mpr (by nlinarith only [hendpoint])
            _ = _ := by rw [Real.exp_add, ← Real.rpow_def_of_pos hNpos]
        have h := mul_le_mul_of_nonneg_right hmcut hs.le
        linarith
      have hm₀m : (m₀ : ℝ) ≤ m := by exact_mod_cast (Nat.div_le_self m 2)
      have hmain : ‖expSumF γ t m₀‖ ≤ (m : ℝ) * (s / 16) := by
        calc
          _ ≤ B * m₀ * Real.exp (-η * Real.log (m₀ : ℝ) ^ p) :=
            hsource m₀ hm₀ t hlo hhi
          _ ≤ D * m₀ * Real.exp (-η * Real.log (m₀ : ℝ) ^ p) := by gcongr
          _ = (m₀ : ℝ) * (D * Real.exp (-η * Real.log (m₀ : ℝ) ^ p)) := by ring
          _ ≤ (m₀ : ℝ) * (s / 16) := mul_le_mul_of_nonneg_left hcomp (Nat.cast_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_right hm₀m (by positivity)
      have ht' := UpJ200.PhaseInterval446.phase_interval_norm_le γ t m
      change ‖phaseSum γ m t‖ ≤ ‖expSumF γ t m₀‖ + 2 at ht'
      linarith
    have hm := DyadicPhase744.norm_interval_sum_le_of_dyadic (fun n => eC (t * F γ n))
      ((N : ℝ) ^ q) (s / 8) (by positivity) (by positivity)
      (fun n => by simp [U1539.norm_eC]) huv (fun m _ => hsmall m)
    have hvR : (v : ℝ) ≤ N := by exact_mod_cast hv
    exact le_trans hm (by nlinarith only [htare,
      mul_le_mul_of_nonneg_right hvR (show 0 ≤ s / 8 by positivity)])
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hlarge
  let A := Real.exp (κ * Real.log (max N₀ 2 : ℕ) ^ p)
  have hA : 1 ≤ A := by
    apply Real.one_le_exp
    exact mul_nonneg hκ.le (Real.rpow_nonneg (Real.log_natCast_nonneg _) _)
  refine ⟨κ, A, hκ, zero_le_one.trans hA, fun N hN u v hv t htlo hthi => ?_⟩
  by_cases huv : u ≤ v
  · by_cases hNbig : N₀ ≤ N
    · exact (hN₀ N hNbig u v huv hv t htlo hthi).trans (by
        have hNexp : 0 ≤ (N : ℝ) * Real.exp (-κ * Real.log N ^ p) := by positivity
        change (N : ℝ) * Real.exp (-κ * Real.log N ^ p) ≤ A * N * Real.exp (-κ * Real.log N ^ p)
        nlinarith only [mul_le_mul_of_nonneg_right hA hNexp])
    · have hcard : ‖∑ n ∈ Finset.Ioc u v, eC (t * F γ n)‖ ≤ (N : ℝ) := by
        calc
          _ ≤ ∑ n ∈ Finset.Ioc u v, ‖eC (t * F γ n)‖ := norm_sum_le _ _
          _ = ((v - u : ℕ) : ℝ) := by simp [U1539.norm_eC, Nat.card_Ioc]
          _ ≤ _ := by exact_mod_cast (Nat.sub_le v u).trans hv
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hNle : (N : ℝ) ≤ (max N₀ 2 : ℕ) := by exact_mod_cast (show N ≤ max N₀ 2 by omega)
      have hmono : Real.log (N : ℝ) ^ p ≤ Real.log (max N₀ 2 : ℕ) ^ p :=
        Real.rpow_le_rpow (Real.log_natCast_nonneg _) (Real.log_le_log hNpos hNle) hp.le
      have hbudget : 1 ≤ A * Real.exp (-κ * Real.log N ^ p) := by
        dsimp [A]
        rw [← Real.exp_add]
        apply Real.one_le_exp
        linarith [mul_le_mul_of_nonneg_left hmono hκ.le]
      apply hcard.trans
      change (N : ℝ) ≤ A * N * Real.exp (-κ * Real.log N ^ p)
      nlinarith only [mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg (α := ℝ) N)]
  · rw [Finset.Ioc_eq_empty_of_le (le_of_not_ge huv), Finset.sum_empty, norm_zero]
    positivity

/-- Private bookkeeping helpers for the reduction to the upper block. -/
private theorem hj0_eventually_le_log_rpow (p s M : ℝ) (hp : 0 < p) (hs : 0 < s) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → M ≤ s * Real.log N ^ p := by
  have tL : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ p) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hp).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (tL.eventually_ge_atTop (M / s))
  refine ⟨N₀, fun N hN => ?_⟩
  have := hN₀ N hN
  rw [div_le_iff₀ hs] at this
  linarith

/-- `F(N)^r = exp(r (log N)^γ)`. -/
private theorem hj0_F_rpow (γ r : ℝ) (N : ℕ) : F γ N ^ r = Real.exp (r * Real.log N ^ γ) := by
  rw [LeanLab.ExceptionalSet.BrudernPerelli1998.F, ← Real.exp_mul]; ring_nf

/-- `ℰ^r = exp(r κ (log N)^(3 - 2γ))`. -/
private theorem hj0_calE_rpow (γ κ r : ℝ) (N : ℕ) :
    calE γ κ N ^ r = Real.exp (r * (κ * Real.log N ^ (3 - 2 * γ))) := by
  rw [LeanLab.ExceptionalSet.U1539.calE, ← Real.exp_mul]; ring_nf

/-- The bookkeeping of the reduction, proved. Given Theorem 2 on sub-blocks, for a fixed
sub-block `(u N, v N]` of `(N/2, N]`, a lower range `F(N)^(δ - 1) < |β|` and an upper range
`|β| ≤ m ℰ^p` or `|β| ≤ m X^δ`, the bound `N ℰ^(-q)` holds for small `κ`. Here the upper range is
encoded by its logarithm `log m + w` with `w ≤ (C'/2) (log N)^γ`. -/
private theorem hj0_reduce (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) (u v : ℕ → ℕ)
    (hu : ∀ N, N / 2 ≤ u N) (hv : ∀ N, v N ≤ N)
    (hT : ∀ c C' : ℝ, 0 < c → c < 1 → 0 < C' → C' < γ - 1 →
      ∃ κ' A : ℝ, 0 < κ' ∧ 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ u v : ℕ, N / 2 ≤ u → v ≤ N →
        ∀ α : ℝ, F γ N ^ (-c) ≤ |α| → |α| ≤ F γ N ^ C' →
          ‖∑ n ∈ Finset.Ioc u v, eC (α * F γ n)‖ ≤
            A * N * Real.exp (-κ' * Real.log N ^ (3 - 2 * γ)))
    (q : ℝ) (hq : 0 < q) (hq2 : q ≤ 2) (m : ℝ) (hm : 0 < m)
    (W : ℝ → ℝ → ℕ → ℝ)
    (hW : ∀ δ κ, 0 < δ → δ < (γ - 1) / 4 → 0 < κ → κ ≤ (γ - 1) / 16 → ∀ N : ℕ, 3 ≤ N →
      W δ κ N ≤ ((γ - 1) / 4) * Real.log N ^ γ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ β : ℝ,
          F γ N ^ (δ - 1) < |β| → |β| ≤ m * Real.exp (W δ κ N) →
            ‖∑ n ∈ Finset.Ioc (u N) (v N), eC (β * F γ n)‖ ≤
              (N : ℝ) * calE γ κ N ^ (-q) := by
  have hγ : 0 < γ - 1 := by linarith
  refine ⟨(γ - 1) / 4, by linarith, fun δ hδ hδ0 => ?_⟩
  have hδ1 : δ < 1 := by linarith
  set C' : ℝ := (γ - 1) / 2 with hC'
  obtain ⟨κ', A, hκ', hA, hB⟩ := hT (1 - δ) C' (by linarith) (by linarith) (by linarith)
    (by linarith)
  refine ⟨min (κ' / 4) ((γ - 1) / 16), lt_min (by linarith) (by linarith),
    fun κ hκ hκ0 => ?_⟩
  have hκa : κ ≤ κ' / 4 := hκ0.trans (min_le_left _ _)
  have hκb : κ ≤ (γ - 1) / 16 := hκ0.trans (min_le_right _ _)
  obtain ⟨Na, hNa⟩ := hj0_eventually_le_log_rpow (3 - 2 * γ) (κ' / 2) (Real.log (max A 1))
    (by linarith) (by linarith)
  obtain ⟨Nb, hNb⟩ := hj0_eventually_le_log_rpow γ ((γ - 1) / 4) (Real.log m)
    (by linarith) (by linarith)
  refine ⟨max (max Na Nb) 3, fun N hN β hlo hhi => ?_⟩
  have hNa' : Na ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNb' : Nb ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN2 : 3 ≤ N := le_trans (le_max_right _ _) hN
  have hL0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  set L : ℝ := Real.log N ^ (3 - 2 * γ) with hLdef
  have hL : 0 ≤ L := Real.rpow_nonneg hL0 _
  set G : ℝ := Real.log N ^ γ with hGdef
  -- lower range
  have hlow : F γ N ^ (-(1 - δ)) ≤ |β| := by
    have : (-(1 - δ)) = δ - 1 := by ring
    rw [this]; exact hlo.le
  -- upper range
  have hup : |β| ≤ F γ N ^ C' := by
    refine hhi.trans ?_
    rw [hj0_F_rpow]
    have hw := hW δ κ hδ hδ0 hκ hκb N hN2
    have hmm := hNb N hNb'
    calc m * Real.exp (W δ κ N) = Real.exp (Real.log m + W δ κ N) := by
          rw [Real.exp_add, Real.exp_log hm]
      _ ≤ Real.exp (C' * G) := by
          refine Real.exp_le_exp.mpr ?_
          rw [hC']; linarith
  have hmain := hB N (by omega) (u N) (v N) (hu N) (hv N) β hlow hup
  refine hmain.trans ?_
  -- absorption
  have hA1 : A ≤ Real.exp ((κ' / 2) * L) := by
    have h := hNa N hNa'
    calc A ≤ max A 1 := le_max_left _ _
      _ = Real.exp (Real.log (max A 1)) :=
          (Real.exp_log (lt_of_lt_of_le one_pos (le_max_right _ _))).symm
      _ ≤ Real.exp ((κ' / 2) * L) := Real.exp_le_exp.mpr h
  rw [hj0_calE_rpow]
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  calc A * N * Real.exp (-κ' * L) ≤ Real.exp ((κ' / 2) * L) * N * Real.exp (-κ' * L) := by
        gcongr
    _ = N * Real.exp (-(κ' / 2) * L) := by
        rw [mul_comm (Real.exp _) (N : ℝ), mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ N * Real.exp (-q * (κ * L)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hNn
        have : q * κ ≤ κ' / 2 := by nlinarith
        nlinarith

/-- `1 ≤ log N` for `N ≥ 3`. -/
private theorem hj0_one_le_log {N : ℕ} (hN : 3 ≤ N) : 1 ≤ Real.log N := by
  have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

/-- The upper range `X^δ`, proved. -/
private theorem hj0_W_F (γ : ℝ) (h1 : 1 < γ) : ∀ δ κ : ℝ, 0 < δ → δ < (γ - 1) / 4 → 0 < κ →
    κ ≤ (γ - 1) / 16 → ∀ N : ℕ, 3 ≤ N → δ * Real.log N ^ γ ≤ ((γ - 1) / 4) * Real.log N ^ γ := by
  intro δ κ _ hδ _ _ N hN
  exact mul_le_mul_of_nonneg_right hδ.le
    (Real.rpow_nonneg (by linarith [hj0_one_le_log hN]) _)

/-- The upper range `ℰ^p`, `p ≤ 2`, proved. -/
private theorem hj0_W_E (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) (p : ℝ) (hp : 0 ≤ p) (hp2 : p ≤ 2) :
    ∀ δ κ : ℝ, 0 < δ → δ < (γ - 1) / 4 → 0 < κ →
    κ ≤ (γ - 1) / 16 → ∀ N : ℕ, 3 ≤ N →
      p * (κ * Real.log N ^ (3 - 2 * γ)) ≤ ((γ - 1) / 4) * Real.log N ^ γ := by
  intro δ κ _ _ hκ hκb N hN
  have hl := hj0_one_le_log hN
  have hLG : Real.log N ^ (3 - 2 * γ) ≤ Real.log N ^ γ :=
    Real.rpow_le_rpow_of_exponent_le hl (by linarith)
  have hL0 : 0 ≤ Real.log N ^ (3 - 2 * γ) := Real.rpow_nonneg (by linarith) _
  have hpk : p * κ ≤ (γ - 1) / 4 := by nlinarith
  have hpk0 : 0 ≤ p * κ := by positivity
  calc p * (κ * Real.log N ^ (3 - 2 * γ)) = (p * κ) * Real.log N ^ (3 - 2 * γ) := by ring
    _ ≤ (p * κ) * Real.log N ^ γ := mul_le_mul_of_nonneg_left hLG hpk0
    _ ≤ ((γ - 1) / 4) * Real.log N ^ γ :=
        mul_le_mul_of_nonneg_right hpk (by linarith [hL0, hLG])

/-- The upper block `(3N/4, N]` as a filter of `(N/2, N]`. -/
private theorem hj0_upper_block (N : ℕ) :
    (Finset.Ioc (N / 2) N).filter (fun n => ¬ n ≤ 3 * N / 4) = Finset.Ioc (3 * N / 4) N := by
  ext n; simp only [Finset.mem_filter, Finset.mem_Ioc]; omega

/-- The lower block `(N/2, 3N/4]` as a filter of `(N/2, N]`. -/
private theorem hj0_lower_block (N : ℕ) :
    (Finset.Ioc (N / 2) N).filter (fun n => n ≤ 3 * N / 4) = Finset.Ioc (N / 2) (3 * N / 4) := by
  ext n; simp only [Finset.mem_filter, Finset.mem_Ioc]; omega


/-- LEAF: P0082 Theorem 2 on page 354, applied on the upper block
`3 N / 4 < n ≤ N` with `c = 3 δ`: for `X ^ (δ - 1) < |β| ≤ 2 X ^ δ` the plain sum
`∑ e(β F(n))` over the block is at most `N exp(-K (log N) ^ (3 - 2 γ))`, and
taking `κ` at most a fixed fraction of `K` this is at most `N E ^ (-2)`.
The block is a subinterval of the dyadic range of Theorem 2; the Karacuba
estimate Lemma 10 on page 370 that proves Theorem 2 holds uniformly over
subintervals. Class HARD, a cited analytic theorem. -/
theorem feed1122_high_j0_theorem2_block (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ β : ℝ,
          F γ N ^ (δ - 1) < |β| → |β| ≤ 2 * F γ N ^ δ →
            ‖∑ n ∈ (Finset.Ioc (N / 2) N).filter (fun n => ¬ n ≤ 3 * N / 4),
                eC (β * F γ n)‖ ≤ (N : ℝ) * calE γ κ N ^ (-2 : ℝ) := by
  have hsub : ∀ c C' : ℝ, 0 < c → c < 1 → 0 < C' → C' < γ - 1 →
      ∃ κ' A : ℝ, 0 < κ' ∧ 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ u v : ℕ, N / 2 ≤ u → v ≤ N →
        ∀ α : ℝ, F γ N ^ (-c) ≤ |α| → |α| ≤ F γ N ^ C' →
          ‖∑ n ∈ Finset.Ioc u v, eC (α * F γ n)‖ ≤
            A * N * Real.exp (-κ' * Real.log N ^ (3 - 2 * γ)) := by
    intro c C' hc hc1 hC hCγ
    obtain ⟨κ', A, hκ', hA, hb⟩ := hj0_interval_theorem2 γ h1 h2 c C' hc hc1 hC hCγ
    exact ⟨κ', A, hκ', hA, fun N hN u v _ hv t hlo hhi => hb N hN u v hv t hlo hhi⟩
  obtain ⟨δ₀, hδ₀, H⟩ := hj0_reduce γ h1 h2 (fun N => 3 * N / 4) (fun N => N)
    (fun N => by omega) (fun N => le_rfl) hsub 2 (by norm_num)
    le_rfl 2 (by norm_num) (fun δ _ N => δ * Real.log N ^ γ) (hj0_W_F γ h1)
  refine ⟨δ₀, hδ₀, fun δ hδ hδl => ?_⟩
  obtain ⟨κ₀, hκ₀, K⟩ := H δ hδ hδl
  refine ⟨κ₀, hκ₀, fun κ hκ hκl => ?_⟩
  obtain ⟨N₀, hN⟩ := K κ hκ hκl
  refine ⟨N₀, fun N hN0 β hlo hhi => ?_⟩
  rw [hj0_upper_block]
  refine hN N hN0 β hlo ?_
  rw [← hj0_F_rpow]
  exact hhi

/-- Private transplant of P0082 Lemma 4 at `α = 1` from `U1539.lemma4`. -/
private theorem hj0_lemma4_unit_upper (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ k : ℝ, 0 < k → k < K →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ z₁ z₂ : ℝ, 0 ≤ z₁ → z₁ ≤ z₂ → z₂ ≤ 1 →
        (((Finset.Ioc (N / 2) N).filter
            (fun n : ℕ => z₁ ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) < z₂)).card : ℝ) ≤
          (z₂ - z₁) * N + C * N * (calE γ k N)⁻¹ := by
  obtain ⟨κ, B, hκ, hB⟩ := U1539.lemma4 γ h1 h2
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

/-- The parity smoothing error on an arbitrary block `B`. -/
private theorem hj0_smoothing_block (γ : ℝ) (B : Finset ℕ) (t Δ : ℝ) (ψ : ℝ → ℝ)
    (hψ01 : ∀ β : ℝ, 0 ≤ ψ β ∧ ψ β ≤ 1)
    (hψ0 : ∀ β : ℝ, 1 / 2 ≤ Int.fract β → ψ β = 0)
    (hψ1 : ∀ β : ℝ, Δ / 4 ≤ Int.fract β → Int.fract β ≤ 1 / 2 - Δ / 4 → ψ β = 1) :
    ‖(∑ n ∈ B.filter (fun n => Even (nu γ n + (0 : ℤ))), eC (t * F γ n)) -
      ∑ n ∈ B, (ψ (1 / 2 * F γ n) : ℂ) * eC (t * F γ n)‖ ≤
      ((B.filter (fun n : ℕ =>
        (0 ≤ Int.fract (1 / 2 * F γ n) ∧ Int.fract (1 / 2 * F γ n) < Δ / 4) ∨
        (1 / 2 - Δ / 4 ≤ Int.fract (1 / 2 * F γ n) ∧
          Int.fract (1 / 2 * F γ n) < 1 / 2))).card : ℝ) := by
  classical
  have hP : (∑ n ∈ B.filter (fun n => Even (nu γ n + (0 : ℤ))), eC (t * F γ n)) =
      ∑ n ∈ B, ((if Even (nu γ n) then (1 : ℝ) else 0 : ℝ) : ℂ) * eC (t * F γ n) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    have h0 : nu γ n + (0 : ℤ) = nu γ n := by ring
    rw [h0]
    split_ifs <;> simp
  rw [hP, ← Finset.sum_sub_distrib, Finset.card_filter, Nat.cast_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => ?_))
  rw [← sub_mul, norm_mul, U1539.norm_eC, mul_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  set u := Int.fract (1 / 2 * F γ n) with hu
  have hu0 : 0 ≤ u := Int.fract_nonneg _
  have hev : Even (nu γ n) ↔ u < 1 / 2 := by
    rw [hu]; exact even_floor_iff_l9 (F γ n)
  obtain ⟨hp0, hp1⟩ := hψ01 (1 / 2 * F γ n)
  by_cases hbad : (0 ≤ u ∧ u < Δ / 4) ∨ (1 / 2 - Δ / 4 ≤ u ∧ u < 1 / 2)
  · rw [if_pos hbad]
    push_cast
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  · rw [if_neg hbad]
    push_neg at hbad
    push_cast
    by_cases hhalf : 1 / 2 ≤ u
    · have hne : ¬ Even (nu γ n) := fun h => by linarith [hev.mp h]
      rw [if_neg hne, hψ0 _ hhalf]; simp
    · push_neg at hhalf
      have hlo : Δ / 4 ≤ u := hbad.1 hu0
      have hle : u ≤ 1 / 2 - Δ / 4 := by
        by_contra h
        push_neg at h
        linarith [hbad.2 h.le]
      rw [if_pos (hev.mpr hhalf), hψ1 _ hlo hle]; simp

/-- Display 41 on an arbitrary block `B`. -/
private theorem hj0_expansion_block (γ : ℝ) (B : Finset ℕ) (t : ℝ) (ψ : ℝ → ℝ) (c : ℤ → ℂ)
    (hser : ∀ β : ℝ, HasSum (fun h : ℤ => c h * eC (h * β)) (ψ β : ℂ)) :
    HasSum (fun h : ℤ => c h * ∑ n ∈ B, eC ((t + h / 2) * F γ n))
      (∑ n ∈ B, (ψ (1 / 2 * F γ n) : ℂ) * eC (t * F γ n)) := by
  have hsum := hasSum_sum (s := B)
    (fun n _ => (hser (1 / 2 * F γ n)).mul_right (eC (t * F γ n)))
  convert hsum using 1
  funext h
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [mul_assoc, ← DQLemma9.eC_add_l9]
  congr 2
  ring

/-- Truncated display 41 on an arbitrary block `B`. -/
private theorem hj0_truncated_block (γ : ℝ) (B : Finset ℕ) (N : ℕ) (hBcard : B.card ≤ N)
    (t Δ : ℝ) (hΔ0 : 0 < Δ) (c : ℤ → ℂ) (T : ℂ)
    (hT : HasSum (fun h : ℤ => c h * ∑ n ∈ B, eC ((t + h / 2) * F γ n)) T)
    (hc0 : ∀ h : ℤ, ‖c h‖ ≤ 1 / 2)
    (hc : ∀ h : ℤ, h ≠ 0 → ‖c h‖ ≤ 41 / 100 / (Δ * (h : ℝ) ^ 2))
    (K : ℕ) (Mb : ℝ)
    (hsmall : ∀ h : ℤ, |h| ≤ (K : ℤ) →
      ‖∑ n ∈ B, eC ((t + h / 2) * F γ n)‖ ≤ Mb) :
    ‖T‖ ≤ (N : ℝ) * (41 / 100 / Δ) * (2 / ((K : ℝ) + 1 / 2)) +
      Mb * (1 / 2 + 41 / 100 / Δ * 4) := by
  classical
  set g : ℤ → ℂ := fun h => c h * ∑ n ∈ B, eC ((t + h / 2) * F γ n) with hg
  set S : Finset ℤ := Finset.Icc (-(K : ℤ)) K with hS
  have hmem : ∀ h : ℤ, h ∈ S ↔ |h| ≤ (K : ℤ) := by
    intro h; rw [hS, Finset.mem_Icc, abs_le]
  have hgS : HasSum (fun h => if h ∈ S then g h else 0) (∑ h ∈ S, g h) := by
    have : HasSum (fun h => if h ∈ S then g h else 0)
        (∑ b ∈ S, (if b ∈ S then g b else 0)) :=
      hasSum_sum_of_ne_finset_zero (fun b hb => by simp [hb])
    convert this using 1
    exact Finset.sum_congr rfl (fun h hh => by simp [hh])
  obtain ⟨hsum2, htail2⟩ := DQLemma9.leaf_inv_sq_tail_l9 K
  obtain ⟨hsum0, htail0⟩ := DQLemma9.leaf_inv_sq_tail_l9 0
  have hΦ : ∀ h : ℤ, ‖∑ n ∈ B, eC ((t + h / 2) * F γ n)‖ ≤ (N : ℝ) := fun h => by
    calc ‖∑ n ∈ B, eC ((t + h / 2) * F γ n)‖
        ≤ ∑ n ∈ B, ‖eC ((t + h / 2) * F γ n)‖ := norm_sum_le _ _
      _ = (B.card : ℝ) := by simp [U1539.norm_eC]
      _ ≤ (N : ℝ) := by exact_mod_cast hBcard
  have hA : 0 ≤ 41 / 100 / Δ := by positivity
  have htail : ‖T - ∑ h ∈ S, g h‖ ≤
      (N : ℝ) * (41 / 100 / Δ) * ∑' h : ℤ, (if (K : ℤ) < |h| then 1 / (h : ℝ) ^ 2 else 0) := by
    have hb := (hsum2.hasSum.mul_left (((N : ℝ)) * (41 / 100 / Δ)))
    refine (hT.sub hgS).norm_le_of_bounded hb (fun h => ?_)
    by_cases hh : h ∈ S
    · simp only [if_pos hh, sub_self, norm_zero]
      have := (hmem h).mp hh
      rw [if_neg (not_lt.mpr this)]; simp
    · simp only [if_neg hh, sub_zero]
      have hK : (K : ℤ) < |h| := lt_of_not_ge (fun h' => hh ((hmem h).mpr h'))
      rw [if_pos hK]
      have hne : h ≠ 0 := by
        rintro rfl; simp at hK; omega
      rw [hg, norm_mul]
      have hc' := hc h hne
      have hpos : (0 : ℝ) < (h : ℝ) ^ 2 := by positivity
      calc ‖c h‖ * ‖∑ n ∈ B, eC ((t + h / 2) * F γ n)‖
          ≤ 41 / 100 / (Δ * (h : ℝ) ^ 2) * (N : ℝ) :=
            mul_le_mul hc' (hΦ h) (norm_nonneg _) (by positivity)
        _ = (N : ℝ) * (41 / 100 / Δ) * (1 / (h : ℝ) ^ 2) := by field_simp
  have hMb : 0 ≤ Mb := (norm_nonneg _).trans (hsmall 0 (by simp))
  have hmain : ‖∑ h ∈ S, g h‖ ≤ Mb * (1 / 2 + 41 / 100 / Δ * 4) := by
    have h1 : ‖∑ h ∈ S, g h‖ ≤ ∑ h ∈ S, ‖c h‖ * Mb := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun h hh => ?_))
      rw [hg, norm_mul]
      exact mul_le_mul_of_nonneg_left (hsmall h ((hmem h).mp hh)) (norm_nonneg _)
    have h2 : ∑ h ∈ S, ‖c h‖ ≤ ∑ h ∈ S, ((if h = 0 then (1 / 2 : ℝ) else 0) +
        41 / 100 / Δ * (if ((0 : ℕ) : ℤ) < |h| then 1 / (h : ℝ) ^ 2 else 0)) := by
      refine Finset.sum_le_sum (fun h _ => ?_)
      by_cases h0 : h = 0
      · subst h0; simpa using hc0 0
      · have hpos : ((0 : ℕ) : ℤ) < |h| := by simpa using h0
        rw [if_neg h0, if_pos hpos, zero_add]
        have hpos' : (0 : ℝ) < (h : ℝ) ^ 2 := by positivity
        calc ‖c h‖ ≤ 41 / 100 / (Δ * (h : ℝ) ^ 2) := hc h h0
          _ = 41 / 100 / Δ * (1 / (h : ℝ) ^ 2) := by field_simp
    have h3 : ∑ h ∈ S, ((if h = 0 then (1 / 2 : ℝ) else 0) +
        41 / 100 / Δ * (if ((0 : ℕ) : ℤ) < |h| then 1 / (h : ℝ) ^ 2 else 0)) ≤
        1 / 2 + 41 / 100 / Δ * 4 := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.mul_sum]
      have h0S : (0 : ℤ) ∈ S := (hmem 0).mpr (by simp)
      rw [if_pos h0S]
      have hle : ∑ h ∈ S, (if ((0 : ℕ) : ℤ) < |h| then 1 / (h : ℝ) ^ 2 else 0) ≤ 4 := by
        refine (hsum0.sum_le_tsum S (fun h _ => ?_)).trans ?_
        · split_ifs <;> positivity
        · calc _ ≤ 2 / (((0 : ℕ) : ℝ) + 1 / 2) := htail0
            _ = 4 := by norm_num
      have := mul_le_mul_of_nonneg_left hle hA
      linarith
    calc ‖∑ h ∈ S, g h‖ ≤ ∑ h ∈ S, ‖c h‖ * Mb := h1
      _ = Mb * ∑ h ∈ S, ‖c h‖ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
      _ ≤ Mb * (1 / 2 + 41 / 100 / Δ * 4) := mul_le_mul_of_nonneg_left (h2.trans h3) hMb
  have htail' := mul_le_mul_of_nonneg_left htail2 (by positivity : (0 : ℝ) ≤ N * (41 / 100 / Δ))
  calc ‖T‖ = ‖(T - ∑ h ∈ S, g h) + ∑ h ∈ S, g h‖ := by ring_nf
    _ ≤ ‖T - ∑ h ∈ S, g h‖ + ‖∑ h ∈ S, g h‖ := norm_add_le _ _
    _ ≤ _ := by linarith

/-- Ramp sets under `y ↦ y / 2` land in the boundary bands of `Int.fract y`. -/
private theorem hj0_bad_fract (Δ y : ℝ) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hb : (0 ≤ Int.fract (1 / 2 * y) ∧ Int.fract (1 / 2 * y) < Δ / 4) ∨
      (1 / 2 - Δ / 4 ≤ Int.fract (1 / 2 * y) ∧ Int.fract (1 / 2 * y) < 1 / 2)) :
    Int.fract y < Δ / 2 ∨ 1 - Δ / 2 ≤ Int.fract y := by
  set u := Int.fract (1 / 2 * y) with hu
  set m := ⌊1 / 2 * y⌋ with hm
  have hy : y = 2 * (m : ℝ) + 2 * u := by
    rw [hu, hm, Int.fract]; ring
  have h2u0 : 0 ≤ 2 * u := by
    have := Int.fract_nonneg (1 / 2 * y); rw [← hu] at this; linarith
  have h2u1 : 2 * u < 1 := by
    rcases hb with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
  have hfloor : ⌊y⌋ = 2 * m := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith [hy]
  have hfract : Int.fract y = 2 * u := by
    rw [Int.fract, hfloor]; rw [hy]; push_cast; ring
  rw [hfract]
  rcases hb with ⟨_, h⟩ | ⟨h, _⟩
  · left; linarith
  · right; linarith

/-- Numeric absorption for the parity removal bound. -/
private theorem hj0_parity_absorption (N E C4 Δ K : ℝ) (hN : 0 ≤ N) (hE : 1 ≤ E)
    (hE6 : 5 + 2 * C4 ≤ E ^ ((1 : ℝ) / 6))
    (hΔ : Δ = E⁻¹) (hK : E ^ 2 / 2 ≤ K + 1 / 2) :
    (Δ * N + 2 * C4 * N * E⁻¹) +
      ((N * (41 / 100 / Δ) * (2 / (K + 1 / 2)) +
        (N * E ^ (-(2 : ℝ))) * (1 / 2 + 41 / 100 / Δ * 4)))
      ≤ N * E ^ (-(5 / 6 : ℝ)) := by
  have hE0 : 0 < E := lt_of_lt_of_le zero_lt_one hE
  have hE2 : 0 < E ^ 2 := by positivity
  have hKpos : 0 < K + 1 / 2 := by linarith [hE2]
  have hKinv : 1 / (K + 1 / 2) ≤ 2 / E ^ 2 := by
    rw [div_le_div_iff₀ hKpos hE2]
    nlinarith
  have hKinv' : (K + 1 / 2)⁻¹ ≤ 2 * (E ^ 2)⁻¹ := by
    simpa [one_div, div_eq_mul_inv] using hKinv
  have hΔinv : Δ⁻¹ = E := by rw [hΔ]; exact inv_inv E
  have h6eq : 41 / 100 / Δ * 4 = (41 / 25 : ℝ) * E := by
    rw [div_eq_mul_inv, hΔinv]; ring
  have h5 : N * (41 / 100 / Δ) * (2 / (K + 1 / 2)) ≤ (41 / 25 : ℝ) * N * E⁻¹ := by
    have hAux : 41 / 100 / Δ = (41 / 100 : ℝ) * E := by
      rw [div_eq_mul_inv, hΔinv]
    have hB : 2 / (K + 1 / 2) ≤ 4 / E ^ 2 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      calc 2 * (K + 1 / 2)⁻¹ ≤ 2 * (2 * (E ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left hKinv' (by norm_num)
        _ = 4 * (E ^ 2)⁻¹ := by ring
    calc N * (41 / 100 / Δ) * (2 / (K + 1 / 2))
        = N * ((41 / 100 : ℝ) * E) * (2 / (K + 1 / 2)) := by rw [hAux]
      _ ≤ N * ((41 / 100 : ℝ) * E) * (4 / E ^ 2) := by
            apply mul_le_mul_of_nonneg_left hB
            positivity
      _ = (41 / 25 : ℝ) * N * E⁻¹ := by
            field_simp [hE0.ne']; ring
  have h7 : (N * E ^ (-(2 : ℝ))) * (1 / 2 + (41 / 25) * E) ≤
      (1 / 2 + 41 / 25) * N * E⁻¹ := by
    have hEeq : E ^ (-(2 : ℝ)) * E = E⁻¹ := by
      rw [show (-(2 : ℝ)) = (-(1 : ℝ)) + (-(1 : ℝ)) by norm_num,
        Real.rpow_add hE0, Real.rpow_neg_one]
      field_simp
    have hEm2_le : E ^ (-(2 : ℝ)) ≤ E⁻¹ := by
      rw [← hEeq]
      exact le_mul_of_one_le_right (Real.rpow_nonneg hE0.le _) hE
    have hcalc : (N * E ^ (-(2 : ℝ))) * (1 / 2 + (41 / 25) * E) =
        N * (E ^ (-(2 : ℝ)) * (1 / 2)) + (N * E ^ (-(2 : ℝ)) * E) * (41 / 25) := by ring
    rw [hcalc]
    have hEeqN : N * E ^ (-(2 : ℝ)) * E = N * E⁻¹ := by
      rw [mul_assoc, hEeq]
    rw [hEeqN]
    have h1 : N * (E ^ (-(2 : ℝ)) * (1 / 2)) ≤ N * (E⁻¹ * (1 / 2)) := by
      apply mul_le_mul_of_nonneg_left _ hN
      apply mul_le_mul_of_nonneg_right hEm2_le (by norm_num)
    have h2 : N * (E⁻¹ * (1 / 2)) + (N * E⁻¹) * (41 / 25) =
        (1 / 2 + 41 / 25) * N * E⁻¹ := by ring
    linarith
  have htotal : (Δ * N + 2 * C4 * N * E⁻¹) +
      (N * (41 / 100 / Δ) * (2 / (K + 1 / 2)) +
        (N * E ^ (-(2 : ℝ))) * (1 / 2 + 41 / 100 / Δ * 4))
      ≤ N * E⁻¹ + 2 * C4 * N * E⁻¹ + (41 / 25 : ℝ) * N * E⁻¹ +
        (1 / 2 + 41 / 25) * N * E⁻¹ := by
    rw [h6eq, hΔ]
    have h5' := h5
    rw [hΔ] at h5'
    linarith [h5', h7]
  have hcomb : N * E⁻¹ + 2 * C4 * N * E⁻¹ + (41 / 25 : ℝ) * N * E⁻¹ +
        (1 / 2 + 41 / 25) * N * E⁻¹
      = (1 + 2 * C4 + (41 / 25 : ℝ) + (1 / 2 + 41 / 25)) * N * E⁻¹ := by ring
  have hcoef : (1 + 2 * C4 + (41 / 25 : ℝ) + (1 / 2 + 41 / 25)) ≤ 5 + 2 * C4 := by linarith
  have hEinv_nonneg : 0 ≤ E⁻¹ := inv_nonneg.mpr hE0.le
  have h10 : (1 + 2 * C4 + (41 / 25 : ℝ) + (1 / 2 + 41 / 25)) * N * E⁻¹
      ≤ (5 + 2 * C4) * N * E⁻¹ := by
    have h := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hN hEinv_nonneg)
    calc (1 + 2 * C4 + (41 / 25 : ℝ) + (1 / 2 + 41 / 25)) * N * E⁻¹
        = (1 + 2 * C4 + (41 / 25 : ℝ) + (1 / 2 + 41 / 25)) * (N * E⁻¹) := by ring
      _ ≤ (5 + 2 * C4) * (N * E⁻¹) := h
      _ = (5 + 2 * C4) * N * E⁻¹ := by ring
  have h11 : (5 + 2 * C4) * N * E⁻¹ ≤ E ^ ((1 : ℝ) / 6) * N * E⁻¹ := by
    have h := mul_le_mul_of_nonneg_right hE6 (mul_nonneg hN hEinv_nonneg)
    calc (5 + 2 * C4) * N * E⁻¹ = (5 + 2 * C4) * (N * E⁻¹) := by ring
      _ ≤ E ^ ((1 : ℝ) / 6) * (N * E⁻¹) := h
      _ = E ^ ((1 : ℝ) / 6) * N * E⁻¹ := by ring
  have h12 : E ^ ((1 : ℝ) / 6) * N * E⁻¹ = N * E ^ (-(5 / 6 : ℝ)) := by
    have hsplit : E ^ ((1 : ℝ) / 6) * E⁻¹ = E ^ (-(5 / 6 : ℝ)) := by
      rw [show (-(5 / 6 : ℝ)) = ((1 : ℝ) / 6) + (-1) by norm_num,
        Real.rpow_add hE0, Real.rpow_neg_one]
    calc E ^ ((1 : ℝ) / 6) * N * E⁻¹ = N * (E ^ ((1 : ℝ) / 6) * E⁻¹) := by ring
      _ = N * E ^ (-(5 / 6 : ℝ)) := by rw [hsplit]
  have h10' : N * E⁻¹ + 2 * C4 * N * E⁻¹ + (41 / 25 : ℝ) * N * E⁻¹ +
        (1 / 2 + 41 / 25) * N * E⁻¹ ≤ (5 + 2 * C4) * N * E⁻¹ := by
    rw [hcomb]; exact h10
  exact htotal.trans (h10'.trans (h11.trans_eq h12))

/-- LEAF: P0082 section 7 page 370, displays (40) and (41) with Lemma 4 on
page 359: the Fourier removal of the parity condition `ν_n ≡ 0 mod 2`. The
indicator of the condition is replaced by a smoothed periodic function with
Fourier coefficients `c_h ≪ min(1, A ^ (-1) h ^ (-2))`, `A = E ^ (-1)`; Lemma 4
counts the `n` where the smoothing differs from the indicator; the terms with
`|h| ≤ X ^ δ` are bounded by the hypothesis and the remaining terms by the
coefficient tail. The truncation is at `X ^ δ` rather than the paper's
`E ^ (2 / 3)`, since the threshold here is `N E ^ (-(5 / 6))`. Class HARD. -/
theorem feed1122_high_j0_parity_removal (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ t : ℝ,
          (∀ h : ℤ, (|h| : ℝ) ≤ F γ N ^ δ →
            ‖∑ n ∈ (Finset.Ioc (N / 2) N).filter (fun n => ¬ n ≤ 3 * N / 4),
                eC ((t + (h : ℝ) / 2) * F γ n)‖ ≤ (N : ℝ) * calE γ κ N ^ (-2 : ℝ)) →
          ‖blockPhase (indices_high_j0 γ N) (fun n => F γ n - (0 : ℤ)) t‖ ≤
            (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) := by
  classical
  obtain ⟨K4, hK4, hL4⟩ := hj0_lemma4_unit_upper γ h1 h2
  refine ⟨1, one_pos, fun δ hδ hδ1 => ?_⟩
  refine ⟨K4 / 2, by linarith, fun κ hκ hκle => ?_⟩
  have hκK4 : κ < K4 := lt_of_le_of_lt hκle (by linarith)
  obtain ⟨C4, hC4, N4, hN4⟩ := hL4 κ hκ hκK4
  set g : ℝ := 3 - 2 * γ with hgdef
  have hgpos : 0 < g := by rw [hgdef]; linarith
  have hγg : 0 < γ - g := by rw [hgdef]; linarith
  have hlog : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLp : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ g) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hgpos).comp hlog
  have hE : Filter.Tendsto (fun N : ℕ => calE γ κ N) Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp (hLp.const_mul_atTop hκ)
  have hE16 : Filter.Tendsto (fun N : ℕ => (calE γ κ N) ^ ((1 : ℝ) / 6)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 6)).comp hE
  have hratio : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ (γ - g)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hγg).comp hlog
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (hE16.eventually_ge_atTop (5 + 2 * C4))
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (hE.eventually_ge_atTop 1)
  obtain ⟨N3, hN3⟩ := Filter.eventually_atTop.mp (hratio.eventually_ge_atTop (2 * κ / δ))
  refine ⟨max (max (max N4 N1) (max N2 N3)) 2, fun N hN t hshift => ?_⟩
  simp only [Nat.max_le] at hN
  obtain ⟨⟨⟨hN4le, hN1le⟩, ⟨hN2le, hN3le⟩⟩, hNge2⟩ := hN
  set L : ℝ := Real.log (N : ℝ) with hLdef
  set E : ℝ := calE γ κ N with hEdef
  have hN1pos : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hLpos : 0 < L := by
    rw [hLdef]; exact Real.log_pos hN1pos
  have hEeq : E = Real.exp (κ * L ^ g) := by
    rw [hEdef, hLdef, hgdef]; rfl
  have hEgt1 : 1 < E := by
    rw [hEeq]
    exact Real.one_lt_exp_iff.mpr (mul_pos hκ (Real.rpow_pos_of_pos hLpos g))
  have hE1 : 1 ≤ E := hEgt1.le
  have hE0 : 0 < E := lt_trans zero_lt_one hEgt1
  have hE6 : 5 + 2 * C4 ≤ E ^ ((1 : ℝ) / 6) := by
    have := hN1 N hN1le
    simpa [hEdef] using this
  have hratio_ge : 2 * κ / δ ≤ L ^ (γ - g) := by
    have := hN3 N hN3le
    simpa [hLdef] using this
  have hLg : 0 ≤ L ^ g := Real.rpow_nonneg hLpos.le g
  have h2κLg : 2 * κ * L ^ g ≤ δ * L ^ γ := by
    have h1 : 2 * κ ≤ δ * L ^ (γ - g) := by
      have := (div_le_iff₀ hδ).mp hratio_ge
      linarith
    have hm := mul_le_mul_of_nonneg_right h1 hLg
    calc 2 * κ * L ^ g ≤ (δ * L ^ (γ - g)) * L ^ g := by simpa [mul_comm] using hm
      _ = δ * (L ^ (γ - g) * L ^ g) := by ring
      _ = δ * L ^ γ := by
        rw [← Real.rpow_add hLpos]
        congr 2
        ring
  have hExp_le : E ^ 2 ≤ F γ N ^ δ := by
    rw [hj0_F_rpow, hEeq]
    have hexp2 : (Real.exp (κ * L ^ g)) ^ 2 = Real.exp (2 * (κ * L ^ g)) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hexp2, hLdef]
    apply Real.exp_le_exp.mpr
    linarith [h2κLg]
  set K : ℕ := Nat.floor (E ^ 2) with hKdef
  have hK1 : 1 ≤ K := by
    rw [hKdef]
    apply Nat.le_floor
    have : (1 : ℝ) ≤ E ^ 2 := by nlinarith [hEgt1]
    simpa using this
  have hKle : (K : ℝ) ≤ E ^ 2 := by
    rw [hKdef]; exact Nat.floor_le (by positivity)
  have hKlt : E ^ 2 < (K : ℝ) + 1 := by
    rw [hKdef]; exact Nat.lt_floor_add_one (E ^ 2)
  have hKF : (K : ℝ) ≤ F γ N ^ δ := hKle.trans hExp_le
  have hKlo : E ^ 2 / 2 ≤ (K : ℝ) + 1 / 2 := by
    have h1 : (1 : ℝ) ≤ E ^ 2 := by nlinarith [hEgt1]
    linarith
  set Δ : ℝ := E⁻¹ with hΔdef
  have hΔ0 : 0 < Δ := inv_pos.mpr hE0
  have hΔ1 : Δ < 1 := inv_lt_one_of_one_lt₀ hEgt1
  let B : Finset ℕ := (Finset.Ioc (N / 2) N).filter (fun n => ¬ n ≤ 3 * N / 4)
  have hBcard : B.card ≤ N := by
    have h1 : B.card ≤ (Finset.Ioc (N / 2) N).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : (Finset.Ioc (N / 2) N).card ≤ N := by rw [Nat.card_Ioc]; omega
    exact h1.trans h2
  obtain ⟨ψ, c, hψ01, hψ0, hψ1, hser, hc0, hc⟩ := leaf_trapezoid_fourier_l9 Δ hΔ0 hΔ1
  set Mb : ℝ := (N : ℝ) * E ^ (-(2 : ℝ)) with hMbdef
  have hsmall : ∀ h : ℤ, |h| ≤ (K : ℤ) →
      ‖∑ n ∈ B, eC ((t + (h : ℝ) / 2) * F γ n)‖ ≤ Mb := by
    intro h hh
    have hhR : (|h| : ℝ) ≤ (K : ℝ) := by exact_mod_cast hh
    have hres := hshift h (hhR.trans hKF)
    simpa [B, Mb, hEdef] using hres
  let T : ℂ := ∑ n ∈ B, (ψ (1 / 2 * F γ n) : ℂ) * eC (t * F γ n)
  have hTsum : HasSum (fun h : ℤ => c h * ∑ n ∈ B, eC ((t + (h : ℝ) / 2) * F γ n)) T :=
    hj0_expansion_block γ B t ψ c hser
  have htrunc := hj0_truncated_block γ B N hBcard t Δ hΔ0 c T hTsum hc0 hc K Mb hsmall
  have hsmooth := hj0_smoothing_block γ B t Δ ψ hψ01 hψ0 hψ1
  let badset : ℕ → Prop := fun n =>
    (0 ≤ Int.fract (1 / 2 * F γ n) ∧ Int.fract (1 / 2 * F γ n) < Δ / 4) ∨
    (1 / 2 - Δ / 4 ≤ Int.fract (1 / 2 * F γ n) ∧
      Int.fract (1 / 2 * F γ n) < 1 / 2)
  let low : Finset ℕ := (Finset.Ioc (N / 2) N).filter
    (fun n : ℕ => 0 ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) < Δ / 2)
  let high : Finset ℕ := (Finset.Ioc (N / 2) N).filter
    (fun n : ℕ => 1 - Δ / 2 ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) < 1)
  have hbadsub : B.filter badset ⊆
      (Finset.Ioc (N / 2) N).filter
        (fun n => Int.fract (F γ n) < Δ / 2 ∨ 1 - Δ / 2 ≤ Int.fract (F γ n)) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnB, hnb⟩ := hn
    have hnIoc : n ∈ Finset.Ioc (N / 2) N :=
      (Finset.mem_filter.mp (by simpa [B] using hnB)).1
    exact Finset.mem_filter.mpr ⟨hnIoc, hj0_bad_fract Δ (F γ n) hΔ0 hΔ1 hnb⟩
  have hunion : (Finset.Ioc (N / 2) N).filter
        (fun n : ℕ => Int.fract (F γ n) < Δ / 2 ∨ 1 - Δ / 2 ≤ Int.fract (F γ n))
      ⊆ low ∪ high := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnIoc, hdisj⟩ := hn
    rw [Finset.mem_union]
    rcases hdisj with hlo | hhi
    · left
      change n ∈ (Finset.Ioc (N / 2) N).filter
        (fun n : ℕ => 0 ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) < Δ / 2)
      exact Finset.mem_filter.mpr ⟨hnIoc, Int.fract_nonneg _, hlo⟩
    · right
      change n ∈ (Finset.Ioc (N / 2) N).filter
        (fun n : ℕ => 1 - Δ / 2 ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) < 1)
      exact Finset.mem_filter.mpr ⟨hnIoc, hhi, Int.fract_lt_one _⟩
  have hcard_bad : ((B.filter badset).card : ℝ) ≤ (low.card : ℝ) + (high.card : ℝ) := by
    have hsub := (Finset.card_le_card (hbadsub.trans hunion))
    have hu := Finset.card_union_le low high
    exact_mod_cast hsub.trans hu
  have hlow := hN4 N hN4le 0 (Δ / 2) (le_refl 0) (by linarith [hΔ0]) (by linarith [hΔ1])
  have hhigh := hN4 N hN4le (1 - Δ / 2) 1 (by linarith [hΔ1]) (by linarith [hΔ0]) le_rfl
  have hcalE : calE γ κ N = E := hEdef.symm
  have hlow' : (low.card : ℝ) ≤ (Δ / 2) * N + C4 * N * E⁻¹ := by
    have h := hlow
    simp only [low] at h ⊢
    rw [hcalE] at h
    simpa [sub_zero] using h
  have hhigh' : (high.card : ℝ) ≤ (Δ / 2) * N + C4 * N * E⁻¹ := by
    have h := hhigh
    simp only [high] at h ⊢
    rw [hcalE] at h
    have heq : (1 - (1 - Δ / 2)) * (N : ℝ) = (Δ / 2) * N := by ring
    rw [heq] at h
    exact h
  have hbad_bound : ((B.filter badset).card : ℝ) ≤ Δ * N + 2 * C4 * N * E⁻¹ := by
    have hsum_eq : (Δ / 2) * N + C4 * N * E⁻¹ + ((Δ / 2) * N + C4 * N * E⁻¹)
        = Δ * N + 2 * C4 * N * E⁻¹ := by ring
    linarith [hcard_bad, hlow', hhigh', hsum_eq]
  have hP_bound : ‖∑ n ∈ B.filter (fun n => Even (nu γ n + (0 : ℤ))), eC (t * F γ n)‖ ≤
      (Δ * N + 2 * C4 * N * E⁻¹) +
        ((N : ℝ) * (41 / 100 / Δ) * (2 / ((K : ℝ) + 1 / 2)) +
          Mb * (1 / 2 + 41 / 100 / Δ * 4)) := by
    have htri : ‖(∑ n ∈ B.filter (fun n => Even (nu γ n + (0 : ℤ))), eC (t * F γ n))‖
        ≤ ‖(∑ n ∈ B.filter (fun n => Even (nu γ n + (0 : ℤ))), eC (t * F γ n)) - T‖ + ‖T‖ := by
      have := norm_add_le ((∑ n ∈ B.filter (fun n => Even (nu γ n + (0 : ℤ))), eC (t * F γ n)) - T) T
      simpa using this
    have hs : ‖(∑ n ∈ B.filter (fun n => Even (nu γ n + (0 : ℤ))), eC (t * F γ n)) - T‖ ≤
        ((B.filter badset).card : ℝ) := by
      simpa [T, badset] using hsmooth
    linarith [htri, hs, htrunc, hbad_bound]
  have habs := hj0_parity_absorption (N : ℝ) E C4 Δ (K : ℝ) (Nat.cast_nonneg N) hE1 hE6 hΔdef hKlo
  have hfinal : ‖∑ n ∈ B.filter (fun n => Even (nu γ n + (0 : ℤ))), eC (t * F γ n)‖ ≤
      N * E ^ (-(5 / 6 : ℝ)) := hP_bound.trans (by simpa [Mb, hMbdef] using habs)
  have hblock : blockPhase (indices_high_j0 γ N) (fun n => F γ n - (0 : ℤ)) t
      = ∑ n ∈ B.filter (fun n => Even (nu γ n + (0 : ℤ))), eC (t * F γ n) := by
    unfold blockPhase
    have hidx : indices_high_j0 γ N = B.filter (fun n => Even (nu γ n + (0 : ℤ))) := by
      ext n
      simp only [indices_high_j0, B, Finset.mem_filter]
      tauto
    rw [hidx]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    congr 1
    push_cast
    ring
  rw [hblock]
  simpa [hEdef] using hfinal

/-- Proved helper, P0082 page 370 proof of Lemma 9: for `t` off the strips every
shift `t + h / 2` with `|h| ≤ X ^ δ` lies in the range of Theorem 2. -/
theorem feed1122_j0_shift_range (E X δ t : ℝ) (h : ℤ)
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

/-- Proved step, P0082 page 370 proof of Lemma 9: the block phase is small off
the half integer strips, from the two leaves. -/
theorem feed1122_high_j0_off_lattice (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ a ∈ oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N),
            ∀ b ∈ oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N),
              (∀ h : ℤ, (|h| : ℝ) ≤ calE γ κ N ^ (3 / 4 : ℝ) →
                F γ N ^ (δ - 1) < |(b - a) - (h : ℝ) / 2|) →
              ‖blockPhase (indices_high_j0 γ N) (fun n => F γ n - (0 : ℤ)) (b - a)‖ ≤
                (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) := by
  obtain ⟨δT, hδT, HT⟩ := feed1122_high_j0_theorem2_block γ h1 h2
  obtain ⟨δP, hδP, HP⟩ := feed1122_high_j0_parity_removal γ h1 h2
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
  obtain ⟨hlo, hhi⟩ := feed1122_j0_shift_range (calE γ κ N) (F γ N) δ (b - a) h
    hba hW1 hW2 hW3 hoff hh
  exact HT N hNT _ hlo hhi

/-- Assembly, statement copied verbatim from
`Decomp553b.leaf_high_j0_large_phase_strip`. If `b` is outside the union of
strips, every bounded half integer is off the strips, the proved step above
bounds the block phase, and largeness is contradicted. -/
theorem leaf_high_j0_large_phase_strip_feed (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ a ∈ oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N),
            ∀ b ∈ oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N),
              (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) <
                ‖blockPhase (indices_high_j0 γ N) (fun n => F γ n - (0 : ℤ)) (b - a)‖ →
              b ∈ strips (calE γ κ N) (F γ N) δ a := by
  obtain ⟨δa, hδa, hoff⟩ := feed1122_high_j0_off_lattice γ h1 h2
  refine ⟨δa, hδa, ?_⟩
  intro δ hδ hδs
  obtain ⟨κa, hκa, hoff⟩ := hoff δ hδ hδs
  refine ⟨κa, hκa, ?_⟩
  intro κ hκ hκs
  obtain ⟨Na, hoff⟩ := hoff κ hκ hκs
  refine ⟨Na, ?_⟩
  intro N hN a ha b hb hlarge
  by_contra hnot
  have hoffl : ∀ h : ℤ, (|h| : ℝ) ≤ calE γ κ N ^ (3 / 4 : ℝ) →
      F γ N ^ (δ - 1) < |(b - a) - (h : ℝ) / 2| := by
    intro h hh
    apply not_le.mp
    intro hle
    apply hnot
    refine Set.mem_iUnion₂.mpr ⟨h, mem_stripIndices (calE γ κ N) h hh, ?_⟩
    rw [Set.mem_Icc]
    have habs := abs_le.mp hle
    constructor <;> linarith [habs.1, habs.2]
  have hsmall := hoff N hN a ha b hb hoffl
  exact absurd hsmall (not_le.mpr hlarge)

end LeanLab.ExceptionalSet.Decomp553b

import LeanLab.ExceptionalSet.Decomp553a

/-! P0082 page369 displays37 to39, derived block decomposition.
AI wrote the Lean code. Goldbach is open. -/
namespace LeanLab.ExceptionalSet.Decomp553b
open Real Finset MeasureTheory Set
open LeanLab.ExceptionalSet.U1539 (nu calE majorArcs)
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.UpJ200.Decomp539a
open LeanLab.ExceptionalSet.Decomp553a

/-- P0082 page369 display37, the assigned high_j0 index block. -/
noncomputable def indices_high_j0 (γ : ℝ) (N : ℕ) : Finset ℕ :=
  ((Finset.Ioc (N / 2) N).filter (fun n => Even (nu γ n + (0 : ℤ)))).filter (fun n => ¬ n ≤ 3 * N / 4)

/-- P0082 page369 before display39, the block has at most N terms. -/
theorem indices_high_j0_card (γ : ℝ) (N : ℕ) : (indices_high_j0 γ N).card ≤ N := by
  unfold indices_high_j0
  exact (Finset.card_filter_le _ _).trans ((Finset.card_filter_le _ _).trans
    (by rw [Nat.card_Ioc]; omega))

/-- LEAF. P0082 page369 display39, derived high_j0 inner mass subproblem.
Only the large phase section is bounded. There is no squared moment here.
The finite Gram and small phase steps are proved separately. -/
theorem leaf_inner_high_j0 (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ a ∈ oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N),
            (∫ b in oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N) ∩
              {b | (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) <
                ‖blockPhase (indices_high_j0 γ N) (fun n => F γ n - (0 : ℤ)) (b - a)‖},
              mass (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N ^ (-(5 / 12 : ℝ))) b) ≤
                6 * C * F γ N * calE γ κ N ^ (-(2 / 3 : ℝ)) := by
  classical
  have hsubinterval : ∀ (f : ℕ → ℂ) (N L : ℕ) (ε : ℝ),
      0 ≤ ε → (∀ n, ‖f n‖ ≤ 1) →
      (∀ m : ℕ, L < m → m ≤ N → ‖∑ n ∈ Ioc (m / 2) m, f n‖ ≤ (m : ℝ) * ε) →
      ∀ a b : ℕ, a ≤ b → b ≤ N →
        ‖∑ n ∈ Ioc a b, f n‖ ≤ 2 * (a + b : ℝ) * ε + 2 * L := by
    intro f N L ε hε hunit hhalf a b hab hb
    have hprefix (m : ℕ) (hm : m ≤ N) :
        ‖∑ n ∈ Ioc 0 m, f n‖ ≤ 2 * (m : ℝ) * ε + L := by
      induction m using Nat.strong_induction_on with
      | h m ih =>
        by_cases hLm : L < m
        · have hmid : m / 2 ≤ m := Nat.div_le_self _ _
          have hmidlt : m / 2 < m := Nat.div_lt_self (by omega) (by decide)
          have hmidCast : (2 : ℝ) * (m / 2 : ℕ) ≤ m := by
            exact_mod_cast (show 2 * (m / 2) ≤ m by omega)
          rw [← Finset.sum_Ioc_consecutive f (Nat.zero_le (m / 2)) hmid]
          calc
            _ ≤ ‖∑ n ∈ Ioc 0 (m / 2), f n‖ + ‖∑ n ∈ Ioc (m / 2) m, f n‖ :=
              norm_add_le _ _
            _ ≤ (2 * (m / 2 : ℕ) * ε + L) + (m : ℝ) * ε :=
              add_le_add (ih _ hmidlt (hmid.trans hm)) (hhalf m hLm hm)
            _ ≤ 2 * (m : ℝ) * ε + L := by
              linarith [mul_le_mul_of_nonneg_right hmidCast hε]
        · have hmL : (m : ℝ) ≤ L := by exact_mod_cast (le_of_not_gt hLm)
          calc
            _ ≤ ∑ n ∈ Ioc 0 m, ‖f n‖ := norm_sum_le _ _
            _ ≤ ∑ _n ∈ Ioc 0 m, (1 : ℝ) := sum_le_sum fun n _ => hunit n
            _ = (m : ℝ) := by simp [Nat.card_Ioc]
            _ ≤ 2 * (m : ℝ) * ε + L := by
              linarith [mul_nonneg (show 0 ≤ 2 * (m : ℝ) by positivity) hε]
    have hsplit : (∑ n ∈ Ioc a b, f n) =
        (∑ n ∈ Ioc 0 b, f n) - ∑ n ∈ Ioc 0 a, f n := by
      rw [← Finset.sum_Ioc_consecutive f (Nat.zero_le a) hab]
      abel
    rw [hsplit]
    calc
      _ ≤ ‖∑ n ∈ Ioc 0 b, f n‖ + ‖∑ n ∈ Ioc 0 a, f n‖ := norm_sub_le _ _
      _ ≤ (2 * (b : ℝ) * ε + L) + (2 * (a : ℝ) * ε + L) :=
        add_le_add (hprefix b hb) (hprefix a (hab.trans hb))
      _ = _ := by ring
  have hlog_power : ∀ (N m p q : ℝ), 1 ≤ N → 0 ≤ p → 0 ≤ q →
      N ^ p ≤ m → p ^ q * Real.log N ^ q ≤ Real.log m ^ q := by
    intro N m p q hN hp hq hm
    have hNpos : 0 < N := zero_lt_one.trans_le hN
    have hlog : p * Real.log N ≤ Real.log m := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hNpos p) hm
      rwa [Real.log_rpow hNpos] at h
    have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN
    rw [← Real.mul_rpow hp hlogN]
    exact Real.rpow_le_rpow (mul_nonneg hp hlogN) hlog hq
  have hcutoff : ∀ (γ δ κ ρ : ℝ), 1 < γ → γ < 3 / 2 → 0 < δ → 0 < κ → 0 < ρ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        2 * (⌊(N : ℝ) ^ (1 - δ / 8)⌋₊ : ℝ) ≤ (N : ℝ) * calE γ κ N ^ (-ρ) / 2 := by
    intro γ δ κ ρ h1 h2 hδ hκ hρ
    let p : ℝ := 1 - δ / 8
    let u : ℝ := δ / 16
    have hu : 0 < u := by dsimp [u]; positivity
    obtain ⟨N₄, hN₄⟩ := LeanLab.ExceptionalSet.UpJ200.Decomp450c.exp_log_pow_le γ
      (κ * ρ / u) h1 h2 (by positivity)
    obtain ⟨N₅, hN₅⟩ := Filter.eventually_atTop.mp
      (((tendsto_rpow_atTop hu).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 4)
    refine ⟨max 1 (max N₄ N₅), fun N hN => ?_⟩
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hE : 0 < calE γ κ N := Real.exp_pos _
    let w : ℝ := calE γ κ N ^ (-ρ)
    have hw : 0 ≤ w := Real.rpow_nonneg hE.le _
    let L : ℕ := ⌊(N : ℝ) ^ p⌋₊
    change 2 * (L : ℝ) ≤ (N : ℝ) * w / 2
    have hEu : calE γ κ N ^ ρ ≤ (N : ℝ) ^ u := by
      have h := Real.rpow_le_rpow (Real.exp_pos _).le (hN₄ N (by omega)) hu.le
      rw [← Real.exp_mul] at h
      rw [calE, ← Real.exp_mul]
      have heq : κ * ρ / u * Real.log (N : ℝ) ^ (3 - 2 * γ) * u =
          κ * Real.log (N : ℝ) ^ (3 - 2 * γ) * ρ := by
        calc
          _ = (κ * ρ / u * u) * Real.log (N : ℝ) ^ (3 - 2 * γ) := by ring
          _ = _ := by rw [div_mul_cancel₀ _ hu.ne']; ring
      simpa only [heq] using h
    have h4 := hN₅ N (by omega)
    change (4 : ℝ) ≤ (N : ℝ) ^ u at h4
    have hEs : 4 * calE γ κ N ^ ρ ≤ (N : ℝ) ^ (2 * u) := by
      calc
        _ ≤ (N : ℝ) ^ u * (N : ℝ) ^ u :=
          mul_le_mul h4 hEu (Real.rpow_nonneg hE.le _) (by positivity)
        _ = _ := by rw [← Real.rpow_add hNpos]; congr 1; ring
    have hcancel : calE γ κ N ^ ρ * w = 1 := by
      dsimp [w]
      rw [← Real.rpow_add hE]
      norm_num
    have hpow : (N : ℝ) ^ p * (N : ℝ) ^ (2 * u) = N := by
      rw [← Real.rpow_add hNpos, show p + 2 * u = 1 by dsimp [p, u]; ring, Real.rpow_one]
    have hmul := mul_le_mul_of_nonneg_right hEs
      (mul_nonneg (Real.rpow_nonneg hNpos.le p) hw)
    have hL : (L : ℝ) ≤ (N : ℝ) ^ p := Nat.floor_le (Real.rpow_nonneg hNpos.le p)
    calc
      2 * (L : ℝ) ≤ 2 * (N : ℝ) ^ p := by linarith
      _ ≤ (N : ℝ) * w / 2 := by
        have hmul' : 4 * (N : ℝ) ^ p * (calE γ κ N ^ ρ * w) ≤
            ((N : ℝ) ^ p * (N : ℝ) ^ (2 * u)) * w := by
          convert hmul using 1 <;> ring
        rw [hcancel, hpow, mul_one] at hmul'
        linarith
  have hparity_interval :
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
        ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
          ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
            ∀ j : ℤ, (j = 0 ∨ j = 1) → ∀ lo hi : ℕ, lo ≤ hi → hi ≤ N →
              ∀ t : ℝ, |t| ≤ 2 * calE γ κ N ^ (2 / 3 : ℝ) →
                (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) <
                  ‖∑ n ∈ (Finset.Ioc lo hi).filter (fun n => Even (nu γ n + j)),
                      U1539.eC (t * (F γ n - j))‖ →
                  ∃ h : ℤ, |t - (h : ℝ) / 2| ≤ F γ N ^ (δ - 1) := by
    obtain ⟨d, hd, hgap⟩ := leaf_parity_gap γ h1 h2
    refine ⟨min d 1, lt_min hd one_pos, fun δ hδ hδcap => ?_⟩
    have hδ1 : δ ≤ 1 := (hδcap.trans_le (min_le_right _ _)).le
    obtain ⟨k, hk, hgap⟩ := hgap (δ / 2) (by positivity)
      (by have := hδcap.trans_le (min_le_left _ _); linarith)
    refine ⟨k / 4, by positivity, fun κ hκ hκcap => ?_⟩
    obtain ⟨M₀, hgap⟩ := hgap (4 * κ) (by positivity) (by linarith)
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
    obtain ⟨N₁, hN₁⟩ := phase_window_parameters γ (δ / 4) κ h1 h2
      (by positivity) (by linarith) hκ
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
      (((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (M₀ : ℝ))
    obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 6)).comp hELim).eventually_ge_atTop 8)
    obtain ⟨N₄, hN₄⟩ := hcutoff γ δ κ (5 / 6) h1 h2 hδ hκ (by norm_num)
    refine ⟨max 2 (max N₁ (max N₂ (max N₃ N₄))), fun N hN j hj lo hi hlo hhi t ht hlarge => ?_⟩
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1R
    have hE : 0 < calE γ κ N := Real.exp_pos _
    let w : ℝ := calE γ κ N ^ (-(5 / 6 : ℝ))
    have hw : 0 ≤ w := Real.rpow_nonneg hE.le _
    have hwSmall : w ≤ 1 / 8 := by
      dsimp [w]
      rw [Real.rpow_neg hE.le, inv_eq_one_div, div_le_iff₀ (Real.rpow_pos_of_pos hE _)]
      have h8 := hN₃ N (by omega)
      change (8 : ℝ) ≤ calE γ κ N ^ (5 / 6 : ℝ) at h8
      linarith
    let L : ℕ := ⌊(N : ℝ) ^ p⌋₊
    have htail : 2 * (L : ℝ) ≤ (N : ℝ) * w / 2 := by
      simpa only [L, p, w] using hN₄ N (by omega)
    obtain ⟨-, -, -, -, -, -, hW, -, -⟩ := hN₁ N (by omega)
    have ht' : |t| ≤ F γ N ^ (δ / 4) := ht.trans hW
    let f : ℕ → ℂ := fun n =>
      if Even (nu γ n + j) then U1539.eC (t * (F γ n - j)) else 0
    have hunit (n : ℕ) : ‖f n‖ ≤ 1 := by
      simp only [f]
      split_ifs
      · rw [U1539.norm_eC]
      · simp
    by_contra hoff
    have hhalf (m : ℕ) (hm : L < m) (_hmN : m ≤ N) :
        ‖∑ n ∈ Ioc (m / 2) m, f n‖ ≤ (m : ℝ) * (w / 8) := by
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
          (hlog_power N m p γ hN1R hp.le (by linarith) hmp)
      have hrad : F γ m ^ (δ / 2 - 1) ≤ F γ N ^ (δ - 1) := by
        simp only [F, ← Real.exp_mul]
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonpos_right hpower (by linarith : δ / 2 - 1 ≤ 0)
        have hd : 0 ≤ (δ / 4 + δ ^ 2 / 8) * Real.log (N : ℝ) ^ γ :=
          mul_nonneg (by positivity) (Real.rpow_nonneg hlogN _)
        nlinarith only [h, hd]
      have hfreq : |t| ≤ F γ m ^ (δ / 2) := by
        refine ht'.trans ?_
        simp only [F, ← Real.exp_mul]
        apply Real.exp_le_exp.mpr
        have hl := mul_le_mul_of_nonneg_right hpower (by positivity : 0 ≤ δ / 2)
        have hd : 0 ≤ (1 / 2 - δ / 4) * (δ / 2) * Real.log (N : ℝ) ^ γ :=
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
          (hlog_power N m (1 / 2) (3 - 2 * γ) hN1R (by norm_num) hq.le hmhalf)
      have hdecay : calE γ (4 * κ) m ^ (-(5 / 6 : ℝ)) ≤ w * w := by
        dsimp [w]
        rw [← Real.rpow_add hE]
        simp only [calE, ← Real.exp_mul]
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_left hdq hκ.le
        nlinarith only [h]
      have hphase : ‖parityPhase γ m j t‖ ≤
          (m : ℝ) * calE γ (4 * κ) m ^ (-(5 / 6 : ℝ)) := by
        apply le_of_not_gt
        intro hz
        obtain ⟨v, hv⟩ := hgap m hm₀ j hj t hfreq hz
        exact hoff ⟨v, hv.trans hrad⟩
      have hsum : (∑ n ∈ Ioc (m / 2) m, f n) = parityPhase γ m j t := by
        simp only [parityPhase, Finset.sum_filter, f]
      rw [hsum]
      refine hphase.trans (mul_le_mul_of_nonneg_left (hdecay.trans ?_) hmPos.le)
      exact (mul_le_mul_of_nonneg_left hwSmall hw).trans_eq (by ring)
    rw [Finset.sum_filter] at hlarge
    change (N : ℝ) * w < ‖∑ n ∈ Ioc lo hi, f n‖ at hlarge
    have hlen : (lo + hi : ℝ) ≤ 2 * (N : ℝ) := by
      exact_mod_cast (show lo + hi ≤ 2 * N by omega)
    have hbnd := hsubinterval f N L (w / 8)
      (by positivity) hunit hhalf lo hi hlo hhi
    have hcoef := mul_le_mul_of_nonneg_right hlen hw
    nlinarith only [hbnd, htail, hcoef, hlarge]
  obtain ⟨d, hd, hloc⟩ := hparity_interval
  obtain ⟨dm, hdm, hminor⟩ :=
    LeanLab.ExceptionalSet.UpJ200.MinorSup446.leaf_minor_sup_supplied γ h1 h2
  refine ⟨min (min d dm) 1, lt_min (lt_min hd hdm) one_pos, fun δ hδ hδcap => ?_⟩
  have hδd : δ < d := hδcap.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδdm : δ < dm := hδcap.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδ1 : δ ≤ 1 := (hδcap.trans_le (min_le_right _ _)).le
  obtain ⟨k, hk, hloc⟩ := hloc δ hδ hδd
  obtain ⟨C, hC, Nm, hminor⟩ := hminor δ hδ hδdm
  refine ⟨k, hk, fun κ hκ hκcap => ?_⟩
  obtain ⟨Nl, hloc⟩ := hloc κ hκ hκcap
  obtain ⟨Np, hp⟩ := phase_window_parameters γ δ κ h1 h2 hδ hδ1 hκ
  refine ⟨C, hC, max Nl (max Nm Np), fun N hN a ha => ?_⟩
  obtain ⟨-, hE, -, hlog, hscale, hTX, -, -, -⟩ := hp N (by omega)
  have hXpos : 0 < F γ N := Real.exp_pos _
  have hΔ : calE γ κ N ^ (-(5 / 12 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hE (by norm_num)
  have hindices : indices_high_j0 γ N =
      (Finset.Ioc (3 * N / 4) N).filter (fun n => Even (nu γ n + (0 : ℤ))) := by
    ext n
    simp only [indices_high_j0, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hinterval, hparity⟩, hcut⟩
      exact ⟨⟨by omega, hinterval.2⟩, hparity⟩
    · rintro ⟨hinterval, hparity⟩
      exact ⟨⟨⟨by omega, hinterval.2⟩, hparity⟩, by omega⟩
  apply prime_strip_inner (calE γ κ N) (F γ N) C δ hE.le hXpos hC.le hΔ hTX hlog hscale
    (hminor N (by omega)) a _
  · exact Set.inter_subset_left
  · intro b hb
    have hb_odd : b ∈ oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N) := hb.1
    have hb_large : (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) <
        ‖blockPhase (indices_high_j0 γ N) (fun n => F γ n - (0 : ℤ)) (b - a)‖ := hb.2
    have hbt : |b - a| ≤ 2 * calE γ κ N ^ (2 / 3 : ℝ) := by
      rw [abs_le]
      constructor <;> linarith [ha.2.1, ha.2.2, hb_odd.2.1, hb_odd.2.2]
    have hlarge_interval :
        (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) <
          ‖∑ n ∈ (Finset.Ioc (3 * N / 4) N).filter
              (fun n => Even (nu γ n + (0 : ℤ))),
              U1539.eC ((b - a) * (F γ n - (0 : ℤ)))‖ := by
      simpa only [blockPhase, hindices] using hb_large
    obtain ⟨h, hgap⟩ := hloc N (by omega) 0 (Or.inl rfl) (3 * N / 4) N
      (by omega) (by omega) (b - a) hbt hlarge_interval
    have hh : (|h| : ℝ) ≤ calE γ κ N ^ (3 / 4 : ℝ) := by
      have hheight := (hp N (by omega)).2.2.2.2.2.2.2.1
      exact half_integer_height (calE γ κ N) (b - a) (F γ N ^ (δ - 1)) h
        (hp N (by omega)).2.2.2.2.2.2.2.2 hbt hgap hheight
    refine Set.mem_iUnion₂.mpr ⟨h, mem_stripIndices (calE γ κ N) h hh, ?_⟩
    obtain ⟨hlo, hhi⟩ := abs_le.mp hgap
    exact ⟨by linarith, by linarith⟩

/-- P0082 page369 displays37 to39, exact supply for the assigned block.
CONDITIONAL ON leaf_inner_high_j0. No source leaf is changed. -/
theorem leaf_moment_high_j0_supplied (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
            (∑ n ∈ ((Finset.Ioc (N / 2) N).filter (fun n => Even (nu γ n + (0 : ℤ)))).filter (fun n => ¬ n ≤ 3 * N / 4),
              ‖∫ α in (majorArcs (F γ N ^ (6 * δ)) (F γ N))ᶜ ∩
                Set.Icc (-(calE γ κ N ^ (2 / 3 : ℝ))) (calE γ κ N ^ (2 / 3 : ℝ)),
                OddTail467.integrand (F γ N ^ (6 * δ)) (F γ N)
                  (calE γ κ N ^ (-(5 / 12 : ℝ))) (F γ n - (0 : ℤ)) α‖ ^ 2) ≤
              B * N * F γ N ^ 2 * calE γ κ N ^ (-(1 / 3 : ℝ)) := by
  exact eventual_block_moment γ h1 h2 (indices_high_j0 γ)
    (fun n => F γ n - (0 : ℤ)) (indices_high_j0_card γ) (leaf_inner_high_j0 γ h1 h2)

end LeanLab.ExceptionalSet.Decomp553b

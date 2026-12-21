import LeanLab.ExceptionalSet.Decomp553a

/-!
Split of `Decomp553a.leaf_inner_low_j0`, the derived inner large phase mass
estimate for the assigned lower block `low_j0` of the half interval.

The estimate is cut into the two inputs the argument actually needs.

  * The localization of large values of the restricted block phase: if the
    phase of the assigned lower block exceeds `N E ^ (-(5 / 6))`, then the
    shifted point `b - a` lies within `X ^ (δ - 1)` of a half integer.
  * The prime square supremum on the truncated minor arc, which turns a point of
    the truncated domain into a bound for the weighted prime mass.

Everything else is already available: the finite strip cover, the strip volume,
the pointwise mass bound, the scalar absorption of the finite strip losses and
the eventual margins are combined in `UpJ200.Decomp539a.prime_strip_inner`, which
the assembly applies to the set where the assigned block phase is large.

No existing file is edited, and the assembly does not use the target theorem.
-/

namespace LeanLab.ExceptionalSet.Decomp553a

open Real Finset MeasureTheory Set Filter Topology
open LeanLab.ExceptionalSet.U1539 (Sp eC nu calE majorArcs)
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.UpJ200.Decomp539a

/-- LEAF. Step 1, the localization of large values. For every admissible width
`δ` and every admissible cap for `κ` there is an eventual threshold such that at
every point `a` of the truncated minor window, every `b` of that window whose
assigned lower block phase exceeds the threshold `N E ^ (-(5 / 6))` lies within
`X ^ (δ - 1)` of a half integer. This is the localization step that the block
argument needs; it carries no integral and no mass, so it is strictly weaker
than the inner mass estimate. -/
theorem leaf_low_j0_large_phase_localizes (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ a ∈ oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N),
            ∀ b ∈ oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N),
              (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) <
                  ‖blockPhase (indices_low_j0 γ N) (fun n => F γ n - (0 : ℤ)) (b - a)‖ →
                ∃ h : ℤ, |(b - a) - (h : ℝ) / 2| ≤ F γ N ^ (δ - 1) := by
  classical
  have hIntBound : ∀ (f : ℕ → ℂ) (M L : ℕ) (ε : ℝ),
      0 ≤ ε → (∀ n, ‖f n‖ ≤ 1) →
      (∀ m : ℕ, L < m → m ≤ M → ‖∑ n ∈ Ioc (m / 2) m, f n‖ ≤ (m : ℝ) * ε) →
      ∀ a b : ℕ, a ≤ b → b ≤ M →
        ‖∑ n ∈ Ioc a b, f n‖ ≤ 2 * (a + b : ℝ) * ε + 2 * (L : ℝ) := by
    intro f M L ε hε hunit hhalf a b hab hb
    have hprefix (m : ℕ) (hm : m ≤ M) :
        ‖∑ n ∈ Ioc 0 m, f n‖ ≤ 2 * (m : ℝ) * ε + (L : ℝ) := by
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
            _ ≤ (2 * (m / 2 : ℕ) * ε + (L : ℝ)) + (m : ℝ) * ε :=
              add_le_add (ih _ hmidlt (hmid.trans hm)) (hhalf m hLm hm)
            _ ≤ 2 * (m : ℝ) * ε + (L : ℝ) := by
              linarith [mul_le_mul_of_nonneg_right hmidCast hε]
        · have hmL : (m : ℝ) ≤ (L : ℝ) := by exact_mod_cast (le_of_not_gt hLm)
          calc
            _ ≤ ∑ n ∈ Ioc 0 m, ‖f n‖ := norm_sum_le _ _
            _ ≤ ∑ _n ∈ Ioc 0 m, (1 : ℝ) := sum_le_sum fun n _ => hunit n
            _ = (m : ℝ) := by simp [Nat.card_Ioc]
            _ ≤ 2 * (m : ℝ) * ε + (L : ℝ) := by
              linarith [mul_nonneg (show 0 ≤ 2 * (m : ℝ) by positivity) hε]
    have hsplit : (∑ n ∈ Ioc a b, f n) =
        (∑ n ∈ Ioc 0 b, f n) - ∑ n ∈ Ioc 0 a, f n := by
      rw [← Finset.sum_Ioc_consecutive f (Nat.zero_le a) hab]
      abel
    rw [hsplit]
    calc
      _ ≤ ‖∑ n ∈ Ioc 0 b, f n‖ + ‖∑ n ∈ Ioc 0 a, f n‖ := norm_sub_le _ _
      _ ≤ (2 * (b : ℝ) * ε + (L : ℝ)) + (2 * (a : ℝ) * ε + (L : ℝ)) :=
        add_le_add (hprefix b hb) (hprefix a (hab.trans hb))
      _ = _ := by ring
  have hLogPow : ∀ (N m p q : ℝ), 1 ≤ N → 0 ≤ p → 0 ≤ q → N ^ p ≤ m →
      p ^ q * Real.log N ^ q ≤ Real.log m ^ q := by
    intro N m p q hN hp hq hm
    have hNpos : 0 < N := zero_lt_one.trans_le hN
    have hlog : p * Real.log N ≤ Real.log m := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hNpos p) hm
      rwa [Real.log_rpow hNpos] at h
    have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN
    rw [← Real.mul_rpow hp hlogN]
    exact Real.rpow_le_rpow (mul_nonneg hp hlogN) hlog hq
  have hCut : ∀ (δ κ ρ : ℝ), 0 < δ → 0 < κ → 0 < ρ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        2 * (⌊(N : ℝ) ^ (1 - δ / 8)⌋₊ : ℝ) ≤ (N : ℝ) * calE γ κ N ^ (-ρ) / 2 := by
    intro δ κ ρ hδ hκ hρ
    let p : ℝ := 1 - δ / 8
    let u : ℝ := δ / 16
    have hu : 0 < u := by dsimp [u]; positivity
    obtain ⟨N₄, hN₄⟩ := LeanLab.ExceptionalSet.UpJ200.Decomp450c.exp_log_pow_le γ (κ * ρ / u) h1 h2
      (by positivity)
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
  have hlocInt : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ j : ℤ, (j = 0 ∨ j = 1) → ∀ lo hi : ℕ, lo ≤ hi → hi ≤ N →
            ∀ t : ℝ, |t| ≤ 2 * calE γ κ N ^ (2 / 3 : ℝ) →
              (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) <
                ‖∑ n ∈ (Finset.Ioc lo hi).filter (fun n => Even (nu γ n + j)),
                    eC (t * (F γ n - j))‖ →
                ∃ h : ℤ, |t - (h : ℝ) / 2| ≤ F γ N ^ (δ - 1) := by
    classical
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
    obtain ⟨N₄, hN₄⟩ := hCut δ κ (5 / 6) hδ hκ (by norm_num)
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
      if Even (nu γ n + j) then eC (t * (F γ n - j)) else 0
    have hunit (n : ℕ) : ‖f n‖ ≤ 1 := by
      simp only [f]
      split_ifs
      · rw [LeanLab.ExceptionalSet.U1539.norm_eC]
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
          (hLogPow N m p γ hN1R hp.le (by linarith) hmp)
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
          (hLogPow N m (1 / 2) (3 - 2 * γ)
            hN1R (by norm_num) hq.le hmhalf)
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
    have hbnd := hIntBound f N L (w / 8)
      (by positivity) hunit hhalf lo hi hlo hhi
    have hcoef := mul_le_mul_of_nonneg_right hlen hw
    nlinarith only [hbnd, htail, hcoef, hlarge]
  obtain ⟨d0, hd0, hloc⟩ := hlocInt
  refine ⟨d0, hd0, fun δ hδ hδd => ?_⟩
  obtain ⟨k0, hk0, hloc⟩ := hloc δ hδ hδd
  refine ⟨k0, hk0, fun κ hκ hκk => ?_⟩
  obtain ⟨N0, hloc⟩ := hloc κ hκ hκk
  refine ⟨N0, fun N hN a ha b hb hlarge => ?_⟩
  have hidx : indices_low_j0 γ N =
      (Finset.Ioc (N / 2) (3 * N / 4)).filter (fun n => Even (nu γ n + (0 : ℤ))) := by
    ext n
    simp only [indices_low_j0, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hinterval, hparity⟩, hcut⟩
      exact ⟨⟨hinterval.1, hcut⟩, hparity⟩
    · rintro ⟨hinterval, hparity⟩
      exact ⟨⟨⟨hinterval.1, by omega⟩, hparity⟩, hinterval.2⟩
  have ht : |b - a| ≤ 2 * calE γ κ N ^ (2 / 3 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [ha.2.1, ha.2.2, hb.2.1, hb.2.2]
  have hlarge' : (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) <
      ‖∑ n ∈ (Finset.Ioc (N / 2) (3 * N / 4)).filter (fun n => Even (nu γ n + (0 : ℤ))),
          eC ((b - a) * (F γ n - (0 : ℤ)))‖ := by
    simpa only [blockPhase, hidx] using hlarge
  obtain ⟨h, hh⟩ := hloc N hN 0 (Or.inl rfl) (N / 2) (3 * N / 4)
    (by omega) (by omega) (b - a) ht hlarge'
  exact ⟨h, hh⟩

/-- LEAF. Step 2, the prime square supremum on the truncated minor arc. There is
an admissible width `δ` and a constant such that, eventually, every point of the
truncated domain carries a prime square bounded by `C X ^ (2 - 6 δ) log X ^ 8`.
This is one estimate for a single prime sum: it says nothing about the block
phase, the doubled moment or the mass weight, so it is strictly weaker than the
inner mass estimate. -/
theorem leaf_low_j0_minor_prime_sup (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ b ∈ UpJ200.Decomp404e.truncatedDomain (F γ N ^ (6 * δ)) (F γ N),
          ‖U1539.Sp (F γ N ^ (6 * δ)) (F γ N) b‖ ^ 2 ≤
            C * F γ N ^ (2 - 6 * δ) * Real.log (F γ N) ^ 8 := by
  exact LeanLab.ExceptionalSet.UpJ200.MinorSup446.leaf_minor_sup_supplied γ h1 h2

/-- Assembly. The two steps above give the inner large phase mass estimate on the
assigned lower block. The set on which the block phase is large sits inside the
truncated minor window, and the localization puts it inside the finite union of
localized half integer strips: the index of the strip is bounded because both
endpoints of `b - a` lie in the truncated window and the strip radius is at most
one. The strip cover, the strip volume and the scalar absorption are then the
ready-made `prime_strip_inner`. -/
theorem leaf_inner_low_j0_split (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ a ∈ oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N),
            (∫ b in oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N) ∩
              {b | (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) <
                ‖blockPhase (indices_low_j0 γ N) (fun n => F γ n - (0 : ℤ)) (b - a)‖},
              mass (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N ^ (-(5 / 12 : ℝ))) b) ≤
                6 * C * F γ N * calE γ κ N ^ (-(2 / 3 : ℝ)) := by
  classical
  obtain ⟨δl, hδl, hloc⟩ := leaf_low_j0_large_phase_localizes γ h1 h2
  obtain ⟨δm, hδm, hsup⟩ := leaf_low_j0_minor_prime_sup γ h1 h2
  refine ⟨min (min δl δm) 1, lt_min (lt_min hδl hδm) one_pos, fun δ hδ hδs => ?_⟩
  have hδl' : δ < δl := hδs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδm' : δ < δm := hδs.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδ1 : δ ≤ 1 := hδs.le.trans (min_le_right _ _)
  obtain ⟨κ₀, hκ₀, hloc⟩ := hloc δ hδ hδl'
  obtain ⟨C, hC, Nm, hsup⟩ := hsup δ hδ hδm'
  refine ⟨κ₀, hκ₀, fun κ hκ hκs => ?_⟩
  obtain ⟨Nl, hloc⟩ := hloc κ hκ hκs
  obtain ⟨Np, hp⟩ := phase_window_parameters γ δ κ h1 h2 hδ hδ1 hκ
  refine ⟨C, hC, max Nl (max Nm (max Np 1)), fun N hN => ?_⟩
  have hNl : Nl ≤ N := by omega
  have hNm : Nm ≤ N := by omega
  have hNp : Np ≤ N := by omega
  obtain ⟨-, hE1, -, hlog, hscale, hTX, -, hr, hXr⟩ := hp N hNp
  have hX0 : 0 < F γ N := Real.exp_pos _
  have hΔ1 : calE γ κ N ^ (-(5 / 12 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hE1 (by norm_num)
  intro a ha
  have hSodd : (oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N) ∩
      {b | (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) <
        ‖blockPhase (indices_low_j0 γ N) (fun n => F γ n - (0 : ℤ)) (b - a)‖}) ⊆
      oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N) := Set.inter_subset_left
  have hSstrips : (oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N) ∩
      {b | (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) <
        ‖blockPhase (indices_low_j0 γ N) (fun n => F γ n - (0 : ℤ)) (b - a)‖}) ⊆
      strips (calE γ κ N) (F γ N) δ a := by
    intro b hb
    obtain ⟨hbA, hblarge⟩ := hb
    obtain ⟨h, hh⟩ := hloc N hNl a ha b hbA hblarge
    have hba : |b - a| ≤ 2 * calE γ κ N ^ (2 / 3 : ℝ) := by
      have hb1 : b ≤ calE γ κ N ^ (2 / 3 : ℝ) := hbA.2.2
      have hb2 : -(calE γ κ N ^ (2 / 3 : ℝ)) ≤ b := hbA.2.1
      have ha1 : a ≤ calE γ κ N ^ (2 / 3 : ℝ) := ha.2.2
      have ha2 : -(calE γ κ N ^ (2 / 3 : ℝ)) ≤ a := ha.2.1
      rw [abs_le]
      constructor <;> linarith
    have hhup : (b - a) - (h : ℝ) / 2 ≤ F γ N ^ (δ - 1) := (abs_le.mp hh).2
    have hhdn : -(F γ N ^ (δ - 1)) ≤ (b - a) - (h : ℝ) / 2 := (abs_le.mp hh).1
    have hble : b - a ≤ 2 * calE γ κ N ^ (2 / 3 : ℝ) := (abs_le.mp hba).2
    have hbge : -(2 * calE γ κ N ^ (2 / 3 : ℝ)) ≤ b - a := (abs_le.mp hba).1
    have hle : (h : ℝ) ≤ calE γ κ N ^ (3 / 4 : ℝ) := by
      have hstep : (h : ℝ) / 2 ≤ 2 * calE γ κ N ^ (2 / 3 : ℝ) + F γ N ^ (δ - 1) := by
        linarith
      nlinarith [hstep, hr, hXr]
    have hge : ((-h : ℤ) : ℝ) ≤ calE γ κ N ^ (3 / 4 : ℝ) := by
      push_cast
      have hstep : -((h : ℝ)) / 2 ≤ 2 * calE γ κ N ^ (2 / 3 : ℝ) + F γ N ^ (δ - 1) := by
        linarith
      nlinarith [hstep, hr, hXr]
    have hmem : h ∈ stripIndices (calE γ κ N) := by
      have hup : h ≤ ⌊calE γ κ N ^ (3 / 4 : ℝ)⌋ := Int.le_floor.mpr hle
      have hdn : -h ≤ ⌊calE γ κ N ^ (3 / 4 : ℝ)⌋ := Int.le_floor.mpr hge
      simp only [stripIndices, Finset.mem_Icc]
      omega
    have hIcc : b ∈ Set.Icc (a + (h : ℝ) / 2 - F γ N ^ (δ - 1))
        (a + (h : ℝ) / 2 + F γ N ^ (δ - 1)) := by
      rw [Set.mem_Icc]
      constructor <;> linarith
    exact Set.mem_iUnion₂.mpr ⟨h, hmem, hIcc⟩
  exact prime_strip_inner (calE γ κ N) (F γ N) C δ hE1.le hX0 hC.le hΔ1 hTX hlog
    hscale (fun b hb => hsup N hNm b hb) a _ hSodd hSstrips

end LeanLab.ExceptionalSet.Decomp553a

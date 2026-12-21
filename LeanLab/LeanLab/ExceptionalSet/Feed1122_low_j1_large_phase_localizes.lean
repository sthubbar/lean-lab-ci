import LeanLab.ExceptionalSet.SPLIT_leaf_inner_low_j1
import LeanLab.ExceptionalSet.FourierCutoff553

/-!
Split of `Decomp553c.leaf_low_j1_large_phase_localizes`, the localization of large
values of the assigned lower block phase, from `SPLIT_leaf_inner_low_j1`.

Source: P0082, J. Brüdern and A. Perelli, Goldbach numbers in sparse sequences,
Ann. Inst. Fourier 48 (1998), doi 10.5802/aif.1621, Lemma 9 page 368 and its proof in
section 7 page 370, displays 40 and 41, with Theorem 2 as the exponential sum input.

The localization is the lab form of Lemma 9 for the block `low_j1`: the lower half
`n ≤ 3N/4` of `(N/2, N]` with `⌊F(n)⌋` odd, that is `ν_n + 1` even. Its proof has two steps.

  * Display 40 and 41: the parity condition is removed by the trapezoid Fourier
    expansion and Lemma 4, so a large block phase forces a large unrestricted phase
    `Σ e((t - h/2) F(n))` over the same sub-block, with `|h| ≤ ℰ^2`.
  * Theorem 2 on the sub-block: away from `X^{δ-1}` and below `3 ℰ^2`, the
    unrestricted phase over the sub-block is at most `N ℰ^{-2}`.

The assembly is the closing contradiction of page 370. AI wrote the Lean code.
Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Decomp553c

open Real Finset MeasureTheory Set Filter Topology
open LeanLab.ExceptionalSet.U1539 (Sp eC nu calE majorArcs)
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.UpJ200.Decomp539a
open LeanLab.ExceptionalSet.Decomp553a


/-! ### Private helpers for the two leaves, using only the existing imports and
`FourierCutoff553`. The unit upper bound follows from the proved `U1539.lemma4`
in the import closure already present; the sub-block Theorem 2 bound follows
from the proved `U1539.lemma10`. -/

private theorem low_j1_lemma4_unit_upper_clean (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ k : ℝ, 0 < k → k < K →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ z₁ z₂ : ℝ, 0 ≤ z₁ → z₁ ≤ z₂ → z₂ ≤ 1 →
        (((Finset.Ioc (N / 2) N).filter
            (fun n : ℕ => z₁ ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) < z₂)).card : ℝ) ≤
          (z₂ - z₁) * N + C * N * (calE γ k N)⁻¹ := by
  obtain ⟨κ, B, hκ, hB⟩ := (U1539.lemma4) γ h1 h2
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

private theorem low_j1_parity_block_of_small_shifts (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (s : ℕ → Finset ℕ) (hs : ∀ N, s N ⊆ Finset.Ioc (N / 2) N) (j : ℤ) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ t : ℝ,
        (∀ h : ℤ, (|h| : ℝ) ≤ calE γ κ N ^ (2 : ℝ) →
          ‖∑ n ∈ s N, eC ((t + (h : ℝ) / 2) * F γ n)‖ ≤
            (N : ℝ) * calE γ κ N ^ (-(2 : ℝ))) →
        ‖∑ n ∈ (s N).filter (fun n : ℕ => Even (nu γ n + j)), eC (t * (F γ n - j))‖ ≤
          (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) := by
  classical
  obtain ⟨η, hη, hcount⟩ := low_j1_lemma4_unit_upper_clean γ h1 h2
  refine ⟨η / 2, by positivity, fun κ hκ hκη => ?_⟩
  obtain ⟨B, _, Nc, hcount⟩ := hcount κ hκ (by linarith)
  have hlogLim : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hELim : Tendsto (fun N : ℕ => calE γ κ N) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (((tendsto_rpow_atTop (by linarith : (0 : ℝ) < 3 - 2 * γ)).comp hlogLim).const_mul_atTop hκ)
  obtain ⟨Nb, hb⟩ := eventually_atTop.mp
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

/-- If m is above a power of N, the corresponding powers of their logarithms
compare with the same coefficient raised to that logarithm power. -/
private theorem low_j1_log_power_le_of_rpow_le (N m : ℝ) (p q : ℝ) (hN : 1 ≤ N) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hm : N ^ p ≤ m) :
    p ^ q * log N ^ q ≤ log m ^ q := by
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hlog : p * log N ≤ log m := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hNpos p) hm
    rwa [Real.log_rpow hNpos] at h
  have hlogN : 0 ≤ log N := Real.log_nonneg hN
  rw [← Real.mul_rpow hp hlogN]
  exact Real.rpow_le_rpow (mul_nonneg hp hlogN) hlog hq

/-- The two omitted prefixes at scale N to the power one minus delta over eight
together use at most half of N times the target calE decay. -/
private theorem low_j1_cutoff_tail_budget (γ δ κ ρ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (hδ : 0 < δ) (hκ : 0 < κ) (hρ : 0 < ρ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      2 * (⌊(N : ℝ) ^ (1 - δ / 8)⌋₊ : ℝ) ≤ (N : ℝ) * calE γ κ N ^ (-ρ) / 2 := by
  let p : ℝ := 1 - δ / 8
  let u : ℝ := δ / 16
  have hu : 0 < u := by dsimp [u]; positivity
  obtain ⟨N₄, hN₄⟩ := UpJ200.Decomp450c.exp_log_pow_le γ (κ * ρ / u) h1 h2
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

/-- A uniform bound on upper half sums controls every subinterval of the full range.
The initial segment below the cutoff is bounded by the number of its terms. -/
private theorem low_j1_interval_norm_le_of_half_norm_le (f : ℕ → ℂ) (N L : ℕ) (ε : ℝ)
    (hε : 0 ≤ ε) (hunit : ∀ n, ‖f n‖ ≤ 1)
    (hhalf : ∀ m : ℕ, L < m → m ≤ N →
      ‖∑ n ∈ Finset.Ioc (m / 2) m, f n‖ ≤ (m : ℝ) * ε)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ N) :
    ‖∑ n ∈ Finset.Ioc a b, f n‖ ≤ 2 * (a + b : ℝ) * ε + 2 * L := by
  have hprefix (m : ℕ) (hm : m ≤ N) :
      ‖∑ n ∈ Finset.Ioc 0 m, f n‖ ≤ 2 * (m : ℝ) * ε + L := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hLm : L < m
      · have hmid : m / 2 ≤ m := Nat.div_le_self _ _
        have hmidlt : m / 2 < m := Nat.div_lt_self (by omega) (by decide)
        have hmidCast : (2 : ℝ) * (m / 2 : ℕ) ≤ m := by
          exact_mod_cast (show 2 * (m / 2) ≤ m by omega)
        rw [← Finset.sum_Ioc_consecutive f (Nat.zero_le (m / 2)) hmid]
        calc
          _ ≤ ‖∑ n ∈ Finset.Ioc 0 (m / 2), f n‖ + ‖∑ n ∈ Finset.Ioc (m / 2) m, f n‖ :=
            norm_add_le _ _
          _ ≤ (2 * (m / 2 : ℕ) * ε + L) + (m : ℝ) * ε :=
            add_le_add (ih _ hmidlt (hmid.trans hm)) (hhalf m hLm hm)
          _ ≤ 2 * (m : ℝ) * ε + L := by
            linarith [mul_le_mul_of_nonneg_right hmidCast hε]
      · have hmL : (m : ℝ) ≤ L := by exact_mod_cast (le_of_not_gt hLm)
        calc
          _ ≤ ∑ n ∈ Finset.Ioc 0 m, ‖f n‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ Finset.Ioc 0 m, (1 : ℝ) := sum_le_sum fun n _ => hunit n
          _ = (m : ℝ) := by simp [Nat.card_Ioc]
          _ ≤ 2 * (m : ℝ) * ε + L := by
            linarith [mul_nonneg (show 0 ≤ 2 * (m : ℝ) by positivity) hε]
  have hsplit : (∑ n ∈ Finset.Ioc a b, f n) =
      (∑ n ∈ Finset.Ioc 0 b, f n) - ∑ n ∈ Finset.Ioc 0 a, f n := by
    rw [← Finset.sum_Ioc_consecutive f (Nat.zero_le a) hab]
    abel
  rw [hsplit]
  calc
    _ ≤ ‖∑ n ∈ Finset.Ioc 0 b, f n‖ + ‖∑ n ∈ Finset.Ioc 0 a, f n‖ := norm_sub_le _ _
    _ ≤ (2 * (b : ℝ) * ε + L) + (2 * (a : ℝ) * ε + L) :=
      add_le_add (hprefix b hb) (hprefix a (hab.trans hb))
    _ = _ := by ring

/-- The dyadic estimate of Theorem 2 supplies the required saving on arbitrary
subintervals of the first N integers. -/
private theorem low_j1_unfiltered_interval_small_clean (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ lo hi : ℕ, lo ≤ hi → hi ≤ N → ∀ β : ℝ,
            F γ N ^ (δ - 1) < |β| → |β| ≤ 2 * F γ N ^ δ →
              ‖∑ n ∈ Finset.Ioc lo hi, eC (β * F γ n)‖ ≤ (N : ℝ) * calE γ κ N ^ (-(2 : ℝ)) := by
  obtain ⟨d, hd, hsum⟩ := UpJ200.Decomp467a.far_phase_of_karacuba
    U1539.lemma10 γ h1 h2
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
  obtain ⟨N₄, hN₄⟩ := low_j1_cutoff_tail_budget γ δ κ 2 h1 h2 hδ hκ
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
        (low_j1_log_power_le_of_rpow_le N m p γ hN1R hp.le (by linarith) hmp)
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
        (low_j1_log_power_le_of_rpow_le N m (1 / 2) (3 - 2 * γ)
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
  refine (low_j1_interval_norm_le_of_half_norm_le f N L (w / 8)
    (by positivity) hunit hhalf lo hi hlo hhi).trans ?_
  have hcoef := mul_le_mul_of_nonneg_right hlen hw
  change 2 * (lo + hi : ℝ) * (w / 8) + 2 * L ≤ (N : ℝ) * w
  nlinarith only [htail, hcoef]

/-- LEAF: P0082 page 370 displays 40 and 41, proof of Lemma 9, the removal of the
parity condition on the assigned lower block. HARD. The indicator of `⌊F(n)⌋` odd is
replaced by the trapezoid function `Υ((F(n) - 1)/2)` with Fourier coefficients
`c_h ≪ min(A, A^{-1} h^{-2})`; Lemma 4 with `α = 1/2` bounds the `n` of `(N/2, N]` where
the two differ, the tail `|h| > ℰ^2` is removed by the coefficient bound, and the
remaining sum over `|h| ≤ ℰ^2` has total coefficient mass `≪ A^{-1/2}`. With
`A ≍ ℰ^{-5/6}` a block phase above `N ℰ^{-5/6}` forces some unrestricted shifted phase
over the sub-block `n ≤ 3N/4` above `N ℰ^{-2}`. The shift `F(n) - 1` only
multiplies each term by the unimodular factor `e(-t)`. -/
theorem leaf_low_j1_parity_shift (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ t : ℝ,
        |t| ≤ 2 * calE γ κ N ^ (2 / 3 : ℝ) →
        (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) <
            ‖blockPhase (indices_low_j1 γ N) (fun n => F γ n - (1 : ℤ)) t‖ →
          ∃ h : ℤ, (|h| : ℝ) ≤ calE γ κ N ^ (2 : ℝ) ∧
            (N : ℝ) * calE γ κ N ^ (-(2 : ℝ)) <
              ‖∑ n ∈ (Finset.Ioc (N / 2) N).filter (fun n => n ≤ 3 * N / 4),
                eC ((t - (h : ℝ) / 2) * F γ n)‖ := by
  classical
  obtain ⟨k, hk, hpar⟩ :=
    low_j1_parity_block_of_small_shifts γ h1 h2
      (fun N => (Finset.Ioc (N / 2) N).filter (fun n => n ≤ 3 * N / 4))
      (fun N => Finset.filter_subset _ _) 1
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  obtain ⟨N₀, hpar⟩ := hpar κ hκ hκk
  refine ⟨N₀, fun N hN t _ hlarge => ?_⟩
  by_contra hno
  push_neg at hno
  have hsmall := hpar N hN t (fun h hh => by
    have hh' : (|((-h : ℤ) : ℝ)|) ≤ calE γ κ N ^ (2 : ℝ) := by
      rw [Int.cast_neg, abs_neg]
      exact hh
    have hkey := hno (-h) hh'
    have he : t + (h : ℝ) / 2 = t - (((-h : ℤ)) : ℝ) / 2 := by push_cast; ring
    rw [he]
    exact hkey)
  have hset : indices_low_j1 γ N =
      ((Finset.Ioc (N / 2) N).filter (fun n => n ≤ 3 * N / 4)).filter
        (fun n : ℕ => Even (nu γ n + (1 : ℤ))) := by
    unfold indices_low_j1
    rw [Finset.filter_filter, Finset.filter_filter]
    refine Finset.filter_congr (fun n _ => ?_)
    exact and_comm
  have hfin : ‖blockPhase (indices_low_j1 γ N) (fun n => F γ n - (1 : ℤ)) t‖ ≤
      (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) := by
    unfold blockPhase
    rw [hset]
    exact hsmall
  linarith

/-- LEAF: P0082 Theorem 2 page 354 with its proof in section 8 from Karacuba's
Lemma 10 page 370, applied on the sub-block `N/2 < n ≤ 3N/4` as used on page 370 after
display 41. HARD. For `X^{δ-1} < |β| ≤ 3 ℰ^2`, a range inside the range
`F(2N)^{-c} ≤ |β| ≤ F(N)^C` of Theorem 2, the unrestricted phase
`Σ e(β F(n))` over the sub-block is at most `N ℰ^{-2}` once `κ` is small. -/
theorem leaf_low_j1_subblock_theorem2 (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ β : ℝ,
          F γ N ^ (δ - 1) < |β| → |β| ≤ 3 * calE γ κ N ^ (2 : ℝ) →
            ‖∑ n ∈ (Finset.Ioc (N / 2) N).filter (fun n => n ≤ 3 * N / 4),
                eC (β * F γ n)‖ ≤ (N : ℝ) * calE γ κ N ^ (-(2 : ℝ)) := by
  obtain ⟨d, hd, hsum⟩ := low_j1_unfiltered_interval_small_clean γ h1 h2
  refine ⟨min d 1, lt_min hd one_pos, fun δ hδ hδd => ?_⟩
  have hδ1 : δ ≤ 1 := (hδd.trans_le (min_le_right _ _)).le
  obtain ⟨k, hk, hsum⟩ := hsum δ hδ (hδd.trans_le (min_le_left _ _))
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  obtain ⟨N₀, hsum⟩ := hsum κ hκ hκk
  obtain ⟨Nf, hf⟩ := UpJ200.Decomp404e.calE_power_le_F_power γ κ 2 (δ / 2) h1 (by positivity)
  obtain ⟨Nw, hw⟩ := UpJ200.Decomp539a.phase_window_parameters γ (δ / 2) κ h1 h2
    (by positivity) (by linarith) hκ
  refine ⟨max N₀ (max Nf Nw), fun N hN β hlo hhi => ?_⟩
  have hsub : (Finset.Ioc (N / 2) N).filter (fun n => n ≤ 3 * N / 4) =
      Finset.Ioc (N / 2) (3 * N / 4) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    omega
  rw [hsub]
  refine hsum N (by omega) (N / 2) (3 * N / 4) (by omega) (by omega) β hlo ?_
  obtain ⟨-, hE, -, -, -, -, hW, -, -⟩ := hw N (by omega)
  have hscale : 1 ≤ calE γ κ N ^ (2 / 3 : ℝ) := Real.one_le_rpow hE.le (by norm_num)
  have hXtwo : 2 ≤ F γ N ^ (δ / 2) := by linarith
  have hXpos : 0 < F γ N := Real.exp_pos _
  calc |β| ≤ 3 * calE γ κ N ^ (2 : ℝ) := hhi
    _ ≤ 3 * F γ N ^ (δ / 2) := by
        have hff := hf N (by omega)
        linarith
    _ ≤ 2 * (F γ N ^ (δ / 2)) ^ (2 : ℕ) := by nlinarith
    _ = 2 * F γ N ^ δ := by
        rw [← Real.rpow_mul_natCast hXpos.le,
          show δ / 2 * ((2 : ℕ) : ℝ) = δ by push_cast; ring]

/-- `ℰ ≥ 1` for `κ ≥ 0`, since `log N ≥ 0`. Proved helper. -/
theorem feed1122_low_j1_calE_one_le (γ κ : ℝ) (hκ : 0 ≤ κ) (N : ℕ) :
    1 ≤ calE γ κ N := by
  unfold U1539.calE
  exact Real.one_le_exp (mul_nonneg hκ (Real.rpow_nonneg (Real.log_natCast_nonneg N) _))

/-- Assembly, page 370 closing argument of the proof of Lemma 9. Statement copied
verbatim from `leaf_low_j1_large_phase_localizes`. -/
theorem leaf_low_j1_large_phase_localizes_feed (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ a ∈ oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N),
            ∀ b ∈ oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N),
              (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) <
                  ‖blockPhase (indices_low_j1 γ N) (fun n => F γ n - (1 : ℤ)) (b - a)‖ →
                ∃ h : ℤ, |(b - a) - (h : ℝ) / 2| ≤ F γ N ^ (δ - 1) := by
  obtain ⟨κS, hκS, hS⟩ := leaf_low_j1_parity_shift γ h1 h2
  obtain ⟨δT, hδT, hT⟩ := leaf_low_j1_subblock_theorem2 γ h1 h2
  refine ⟨δT, hδT, fun δ hδ hδs => ?_⟩
  obtain ⟨κT, hκT, hT⟩ := hT δ hδ hδs
  refine ⟨min κS κT, lt_min hκS hκT, fun κ hκ hκs => ?_⟩
  obtain ⟨NS, hS⟩ := hS κ hκ (hκs.trans (min_le_left _ _))
  obtain ⟨NT, hT⟩ := hT κ hκ (hκs.trans (min_le_right _ _))
  refine ⟨max NS NT, fun N hN a ha b hb hlarge => ?_⟩
  have hNS : NS ≤ N := (le_max_left _ _).trans hN
  have hNT : NT ≤ N := (le_max_right _ _).trans hN
  have hE1 := feed1122_low_j1_calE_one_le γ κ hκ.le N
  have hba : |b - a| ≤ 2 * calE γ κ N ^ (2 / 3 : ℝ) := by
    have hb1 : b ≤ calE γ κ N ^ (2 / 3 : ℝ) := hb.2.2
    have hb2 : -(calE γ κ N ^ (2 / 3 : ℝ)) ≤ b := hb.2.1
    have ha1 : a ≤ calE γ κ N ^ (2 / 3 : ℝ) := ha.2.2
    have ha2 : -(calE γ κ N ^ (2 / 3 : ℝ)) ≤ a := ha.2.1
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨h, hh, hbig⟩ := hS N hNS (b - a) hba hlarge
  refine ⟨h, ?_⟩
  by_contra hfar'
  have hfar := not_le.mp hfar'
  have h23 : calE γ κ N ^ (2 / 3 : ℝ) ≤ calE γ κ N ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hE1 (by norm_num)
  have hE2 : 0 ≤ calE γ κ N ^ (2 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hrange : |(b - a) - (h : ℝ) / 2| ≤ 3 * calE γ κ N ^ (2 : ℝ) := by
    have hh' : |(h : ℝ) / 2| ≤ calE γ κ N ^ (2 : ℝ) / 2 := by
      rw [abs_div, abs_two]; linarith
    calc |(b - a) - (h : ℝ) / 2| ≤ |b - a| + |(h : ℝ) / 2| := abs_sub _ _
      _ ≤ 3 * calE γ κ N ^ (2 : ℝ) := by linarith
  have hsmall := hT N hNT ((b - a) - (h : ℝ) / 2) hfar hrange
  linarith

end LeanLab.ExceptionalSet.Decomp553c

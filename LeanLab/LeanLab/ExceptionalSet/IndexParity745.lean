import LeanLab.ExceptionalSet.TwistedPhase745
import LeanLab.ExceptionalSet.SubintervalSum745
import LeanLab.ExceptionalSet.ETDQ4Split
import LeanLab.ExceptionalSet.SPLIT_feed1122_parity_removal_core

/-!
Discrepancy in the two natural index parities.
This extends the argument of Brüdern and Perelli page 359 Lemma 4,
using the affine form of the bound on page 377.
https://doi.org/10.5802/aif.1621
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.IndexParity745

open Real Finset Filter
open U1539
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open Feed1122ParityCore (eC_add)

/-- The phase frequencies needed for discrepancy on every subinterval, with
a linear twist uniform over all real coefficients. -/
theorem interval_harmonics (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ σ A : ℝ, 0 < σ ∧ 0 < A ∧ ∀ᶠ N : ℕ in atTop,
      ∀ a b : ℕ, a ≤ b → b ≤ N → ∀ h : ℕ, 1 ≤ h → h ≤ ⌈calE γ σ N⌉₊ → ∀ β : ℝ,
      ‖∑ n ∈ Ioc a b, eC (((h : ℝ) / 2) * F γ n + β * n)‖ ≤
        A * N * calE γ σ N ^ (-(2 : ℝ)) := by
  let C : ℝ := (γ - 1) / 2
  have hC : 0 < C := by dsimp [C]; linarith
  obtain ⟨κ, B, hκ, hB, hTw⟩ := TwistedPhase745.twisted_half_block γ h1 h2
    (1 / 2) C (by norm_num) (by norm_num) hC (by dsimp [C]; linarith)
  let σ := κ / 4
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hq : 0 < 3 - 2 * γ := by linarith
  have hq1 : 3 - 2 * γ ≤ 1 := by linarith
  obtain ⟨M₀, hM₀⟩ := DQLemma4.regime_dq4 γ (2 * σ) C h1 h2 (by positivity) hC
  obtain ⟨N₁, hN₁⟩ := DyadicScale745.cutoff_tail_budget γ 4 σ 2 h1 h2 (by norm_num)
    hσ (by norm_num)
  have hnat : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hnat
  have hsqrt := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hnat
  refine ⟨σ, 4 * B + 1, hσ, by positivity, ?_⟩
  filter_upwards [hlog.eventually_ge_atTop 8, hsqrt.eventually_ge_atTop (M₀ : ℝ),
    eventually_ge_atTop N₁, eventually_ge_atTop (1 : ℕ)] with N hlog8 hN₀ hTail hN
  intro a b hab hb h hh hhH β
  change 8 ≤ Real.log (N : ℝ) at hlog8
  change (M₀ : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) at hN₀
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := zero_lt_one.trans_le hNreal
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg hNreal
  let L : ℕ := ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊
  let G := calE γ σ N
  let w := G ^ (-(2 : ℝ))
  have hG0 : 0 < G := Real.exp_pos _
  have hG : 1 ≤ G := Real.one_le_exp (mul_nonneg hσ.le (Real.rpow_nonneg hlog0 _))
  have hw : 0 ≤ w := Real.rpow_nonneg hG0.le _
  have ht : 2 * (L : ℝ) ≤ (N : ℝ) * w / 2 := by
    simpa [L, w, G, show (1 : ℝ) - 4 / 8 = 1 / 2 by norm_num] using hN₁ N hTail
  let f : ℕ → ℂ := fun n => eC (((h : ℝ) / 2) * F γ n + β * n)
  have hunit (n : ℕ) : ‖f n‖ ≤ 1 := (norm_eC _).le
  have hhalf (m : ℕ) (hLm : L < m) (_hmN : m ≤ N) :
      ‖∑ n ∈ Ioc (m / 2) m, f n‖ ≤ (m : ℝ) * (B * w) := by
    have hmr : (N : ℝ) ^ (1 / 2 : ℝ) ≤ m := (Nat.lt_of_floor_lt hLm).le
    have hm₀ : M₀ ≤ m := by exact_mod_cast hN₀.trans hmr
    obtain ⟨hm, -, hupper⟩ := hM₀ m hm₀
    have hlogm : (1 / 2 : ℝ) * Real.log N ≤ Real.log m := by
      rw [← Real.log_rpow hNpos]
      exact Real.log_le_log (Real.rpow_pos_of_pos hNpos _) hmr
    have hlogm4 : 4 ≤ Real.log m := by linarith
    have hlq : (1 / 2 : ℝ) * Real.log N ^ (3 - 2 * γ) ≤ Real.log m ^ (3 - 2 * γ) := by
      have hp : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (3 - 2 * γ) := by
        simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_ge
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hq1)
      exact (mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hlog0 _)).trans
        (DyadicScale745.log_power_le_of_rpow_le N m (1 / 2) (3 - 2 * γ)
          hNreal (by norm_num) hq.le hmr)
    have hlow : F γ m ^ (-(1 / 2 : ℝ)) ≤ |((h : ℝ) / 2)| := by
      have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
      refine le_trans ?_ (le_abs_self _)
      refine le_trans ?_ (show (1 / 2 : ℝ) ≤ (h : ℝ) / 2 by linarith)
      rw [F, ← Real.exp_mul]
      have hpow : Real.log m ≤ Real.log m ^ γ := by
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Real.log m) h1.le)
      have hlog2 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)]
      calc
        _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
        _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num : 0 < (2 : ℝ))]; norm_num
    have hhi : |((h : ℝ) / 2)| ≤ F γ m ^ C := by
      rw [abs_of_nonneg (by positivity)]
      have hH : (⌈G⌉₊ : ℝ) ≤ 2 * G := by
        linarith [Nat.ceil_lt_add_one hG0.le]
      have hhG : (h : ℝ) / 2 ≤ G := by
        have hcast : (h : ℝ) ≤ ⌈G⌉₊ := by exact_mod_cast hhH
        linarith
      have hgM : G ≤ Real.exp ((2 * σ) * Real.log m ^ (3 - 2 * γ)) := by
        unfold G calE
        exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hlq hσ.le])
      exact hhG.trans (hgM.trans ((le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)).trans hupper))
    have hsave : Real.exp (-κ * Real.log m ^ (3 - 2 * γ)) ≤ w := by
      unfold w G calE
      rw [← Real.exp_mul]
      apply Real.exp_le_exp.mpr
      have hp := mul_le_mul_of_nonneg_left hlq hκ.le
      dsimp [σ]
      linarith
    have hTw' := hTw m hm ((h : ℝ) / 2) hlow hhi β
    change ‖∑ n ∈ Ioc (m / 2) m, f n‖ ≤ _ at hTw'
    exact hTw'.trans ((mul_le_mul_of_nonneg_left hsave (by positivity : 0 ≤ B * (m : ℝ))).trans_eq
      (by ring))
  have hsum := SubintervalSum745.interval_norm_le_of_half_norm_le f N L (B * w)
    (mul_nonneg hB hw) hunit hhalf a b hab hb
  have haN : (a : ℝ) ≤ N := by exact_mod_cast hab.trans hb
  have hbN : (b : ℝ) ≤ N := by exact_mod_cast hb
  refine hsum.trans ?_
  have h₂ := mul_le_mul_of_nonneg_right (show 2 * (a + b : ℝ) ≤ 4 * N by linarith) (mul_nonneg hB hw)
  have h₁ : 0 ≤ (N : ℝ) * w := by positivity
  change 2 * (a + b : ℝ) * (B * w) + 2 * L ≤ (4 * B + 1) * N * w
  nlinarith only [h₂, ht, h₁]

/-- The two phase sums with linear coefficients zero and one half control
the sum restricted to either parity of the natural index. -/
theorem parity_filtered_norm (s : Finset ℕ) (g : ℕ → ℝ) (evenIndex : Bool) (A : ℝ)
    (h₀ : ‖∑ n ∈ s, eC (g n)‖ ≤ A)
    (h₁ : ‖∑ n ∈ s, eC (g n + (1 / 2 : ℝ) * n)‖ ≤ A) :
    ‖∑ n ∈ s.filter (fun n => if evenIndex then Even n else ¬ Even n), eC (g n)‖ ≤ A := by
  classical
  have hHalf : eC (1 / 2) = -1 := by
    unfold eC
    rw [show 2 * (π : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = (π : ℂ) * Complex.I by
      push_cast
      ring]
    exact Complex.exp_pi_mul_I
  have hpow (n : ℕ) : eC ((1 / 2 : ℝ) * n) = (-1 : ℂ) ^ n := by
    induction n with
    | zero => simp [eC]
    | succ n ih =>
      rw [Nat.cast_succ, mul_add, mul_one, eC_add, ih, hHalf, pow_succ]
  let p : ℕ → Prop := fun n => if evenIndex then Even n else ¬ Even n
  let sign : ℂ := if evenIndex then 1 else -1
  have hsign : ‖sign‖ = 1 := by cases evenIndex <;> simp [sign]
  have heq :
      (2 : ℂ) * ∑ n ∈ s.filter p, eC (g n) =
        (∑ n ∈ s, eC (g n)) + sign * ∑ n ∈ s, eC (g n + (1 / 2 : ℝ) * n) := by
    rw [sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    rw [eC_add, hpow]
    by_cases h : Even n
    · rw [h.neg_one_pow]
      cases evenIndex <;> simp [sign, h]
      ring
    · have h' : Odd n := Classical.byContradiction (fun hn => h (Nat.not_odd_iff_even.mp hn))
      rw [h'.neg_one_pow]
      cases evenIndex <;> simp [sign, h]
      ring
  change ‖∑ n ∈ s.filter p, eC (g n)‖ ≤ A
  have hTriangle := norm_add_le (∑ n ∈ s, eC (g n))
    (sign * ∑ n ∈ s, eC (g n + (1 / 2 : ℝ) * n))
  rw [← heq, norm_mul, norm_mul, hsign, one_mul] at hTriangle
  have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [htwo] at hTriangle
  linarith

/-- The fractional parts of half of F have the expected discrepancy on each
natural index parity and every interval ending at N. -/
theorem parity_interval_discrepancy (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ σ D : ℝ, 0 < σ ∧ 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (a : ℕ), a ≤ N → ∀ (evenIndex : Bool) (u v : ℝ), 0 ≤ u → u ≤ v → v ≤ 1 →
        |((((Ioc a N).filter (fun n => if evenIndex then Even n else ¬ Even n)).filter
            (fun n : ℕ => u ≤ Int.fract (F γ n / 2) ∧ Int.fract (F γ n / 2) < v)).card : ℝ)
          - (v - u) * (((Ioc a N).filter (fun n => if evenIndex then Even n else ¬ Even n)).card : ℝ)|
          ≤ D * N / calE γ σ N := by
  classical
  obtain ⟨σ, A, hσ, hA, hB⟩ := interval_harmonics γ h1 h2
  refine ⟨σ, 6 + 4 * A, hσ, by positivity, ?_⟩
  filter_upwards [hB, eventually_ge_atTop (1 : ℕ)] with N hBN hN
  intro a ha evenIndex u v hu huv hv
  let G := calE γ σ N
  let H : ℕ := ⌈G⌉₊
  let s := (Ioc a N).filter (fun n => if evenIndex then Even n else ¬ Even n)
  have hG0 : 0 < G := Real.exp_pos _
  have hG : 1 ≤ G := Real.one_le_exp (mul_nonneg hσ.le
    (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hN)) _))
  have hH : 1 ≤ H := Nat.one_le_ceil_iff.mpr hG0
  have hGH : G ≤ (H : ℝ) + 1 := (Nat.le_ceil G).trans (by linarith)
  have hHG : (H : ℝ) ≤ 2 * G := by have := Nat.ceil_lt_add_one hG0.le; dsimp [H]; linarith
  have hcard : (s.card : ℝ) ≤ N := by
    have h : s.card ≤ N := (card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
    exact_mod_cast h
  have hfirst : 6 * (s.card : ℝ) / ((H : ℝ) + 1) ≤ 6 * N / G := by
    refine (div_le_div_of_nonneg_left (by positivity) hG0 hGH).trans ?_
    gcongr
  have htw (h : ℕ) (hh : h ∈ Icc 1 H) :
      ‖∑ n ∈ s, eC ((h : ℝ) * (F γ n / 2))‖ ≤ A * N * G ^ (-(2 : ℝ)) := by
    have hh0 := (mem_Icc.mp hh).1
    have hh1 := (mem_Icc.mp hh).2
    have h0 := hBN a N ha le_rfl h hh0 hh1 0
    have h1' := hBN a N ha le_rfl h hh0 hh1 (1 / 2)
    have hnorm := parity_filtered_norm (Ioc a N) (fun n => ((h : ℝ) / 2) * F γ n) evenIndex
      (A * N * G ^ (-(2 : ℝ))) (by simpa using h0) h1'
    simpa only [s, div_mul_eq_mul_div, mul_div_assoc] using hnorm
  have hcoeff₀ (h : ℕ) (hh : h ∈ Icc 1 H) :
      0 ≤ 1 / (h : ℝ) - 1 / ((H : ℝ) + 1) := by
    obtain ⟨hh1, hhH⟩ := mem_Icc.mp hh
    have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh1
    have h2 : (h : ℝ) ≤ H := by exact_mod_cast hhH
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
  have hcoeff₁ (h : ℕ) (hh : h ∈ Icc 1 H) :
      1 / (h : ℝ) - 1 / ((H : ℝ) + 1) ≤ 1 := by
    have h1 : (1 : ℝ) ≤ h := by exact_mod_cast (mem_Icc.mp hh).1
    have h2 := one_div_le_one_div_of_le zero_lt_one h1
    linarith [show (0 : ℝ) ≤ 1 / ((H : ℝ) + 1) by positivity]
  let term : ℕ → ℝ := fun h => (1 / (h : ℝ) - 1 / ((H : ℝ) + 1)) *
    ‖∑ n ∈ s, eC ((h : ℝ) * (F γ n / 2))‖
  have hsum0 : 0 ≤ ∑ h ∈ Icc 1 H, term h :=
    sum_nonneg fun h hh => mul_nonneg (hcoeff₀ h hh) (norm_nonneg _)
  have hsum : ∑ h ∈ Icc 1 H, term h ≤ 2 * A * N / G := by
    calc
      _ ≤ ∑ _h ∈ Icc 1 H, A * N * G ^ (-(2 : ℝ)) := by
        refine sum_le_sum (fun h hh => ?_)
        dsimp [term]
        have z := mul_le_mul_of_nonneg_right (hcoeff₁ h hh)
          (norm_nonneg (∑ n ∈ s, eC ((h : ℝ) * (F γ n / 2))))
        exact (by simpa only [one_mul] using z : _ ≤ _).trans (htw h hh)
      _ = (H : ℝ) * (A * N * G ^ (-(2 : ℝ))) := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
        simp
      _ ≤ (2 * G) * (A * N * G ^ (-(2 : ℝ))) :=
        mul_le_mul_of_nonneg_right hHG (by positivity)
      _ = 2 * A * N / G := by
        rw [Real.rpow_neg hG0.le, Real.rpow_two]
        field_simp
  have hpi : 4 / Real.pi ≤ 2 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hsecond : 4 / Real.pi * (∑ h ∈ Icc 1 H, term h) ≤ 4 * A * N / G :=
    (mul_le_mul hpi hsum hsum0 (by norm_num)).trans_eq (by ring)
  have hET := ETDQ4.erdosTuranDQ4_split s (fun n => F γ n / 2) u v hu huv hv H hH
  change _ ≤ (6 + 4 * A) * (N : ℝ) / G
  exact hET.trans ((add_le_add hfirst hsecond).trans_eq (by ring))

/-- Among an interval of naturals either parity has at least half the
length rounded down. -/
theorem card_index_parity (a b : ℕ) (evenIndex : Bool) :
    (b - a) / 2 ≤ ((Ioc a b).filter (fun n => if evenIndex then Even n else ¬ Even n)).card := by
  classical
  let p : ℕ → Prop := fun n => if evenIndex then Even n else ¬ Even n
  let first := if p (a + 1) then a + 1 else a + 2
  have hfirst₁ : a + 1 ≤ first := by unfold first; split_ifs <;> omega
  have hfirst₂ : first ≤ a + 2 := by unfold first; split_ifs <;> omega
  have hpar (k : ℕ) : p (first + 2 * k) := by
    cases evenIndex <;> simp only [first, p, Bool.false_eq_true, ite_false, ite_true, Nat.even_iff]
    all_goals split_ifs <;> omega
  let x : ℕ → ℕ := fun k => first + 2 * k
  have hinj : Set.InjOn x (range ((b - a) / 2)) := by
    intro k hk l hl h
    change first + 2 * k = first + 2 * l at h
    omega
  have hmap : ∀ k ∈ range ((b - a) / 2), x k ∈ (Ioc a b).filter p := by
    intro k hk
    have hk' := mem_range.mp hk
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by dsimp [x]; omega, by dsimp [x]; omega⟩, hpar k⟩
  simpa only [card_range] using card_le_card_of_injOn x hmap hinj

end LeanLab.ExceptionalSet.IndexParity745

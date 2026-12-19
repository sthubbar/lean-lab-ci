/-
Split of Decomp413b.remainder_bound, Perelli and Pintz 1993 page 46,
displays 9 to 13. Source https://doi.org/10.1112/jlms/s2-47.1.41.
The remainder coefficient of page 45 display 7 is the sum of three product
terms. Each term gets its own mean square leaf, and the linearity of the
rational arc integral is a separate routine leaf.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Languasco2004.MajorData413
import LeanLab.PNTPort.Vinogradov.MajorArcUncond

namespace LeanLab.Languasco2004.Decomp413bRemainderLeaves
open Finset Real MeasureTheory Decomp279b Decomp413b
open LeanLab.PNTPort.Vinogradov
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

/-- LEAF: page 45 display 7, linearity of the rational arc integral over the
three product terms that make up the remainder coefficient.
Class MEDIUM. PROVED S154. Each integrand is a finite sum of continuous phases, so it is
integrable on the bounded arc set and the integral splits. -/
theorem remainder_linear (N Y H B : ℝ) (m : ℕ) :
    remainderCoefficient N Y H B m =
      rationalIntegral N Y H B m (fun q a t =>
        rationalWeight q * firstModel N Y t * secondRemainder Y q a t) +
      rationalIntegral N Y H B m (fun q a t =>
        rationalWeight q * secondModel Y t * firstRemainder N Y q a t) +
      rationalIntegral N Y H B m (fun q a t =>
        firstRemainder N Y q a t * secondRemainder Y q a t) := by
  have hphase : Continuous phase := by unfold phase; fun_prop
  have hfS : ∀ (q a : ℕ), Continuous (fun t : ℝ => firstSum N Y ((a : ℝ) / q + t)) := by
    intro q a; unfold firstSum
    exact continuous_finsetSum _ (fun h _ => continuous_const.mul
      (hphase.comp (continuous_const.mul (continuous_const.add continuous_id))))
  have hsS : ∀ (q a : ℕ), Continuous (fun t : ℝ => secondSum Y ((a : ℝ) / q + t)) := by
    intro q a; unfold secondSum
    exact continuous_finsetSum _ (fun h _ => continuous_const.mul
      (hphase.comp (continuous_const.mul (continuous_const.add continuous_id))))
  have hfM : Continuous (fun t : ℝ => firstModel N Y t) := by
    unfold firstModel
    exact continuous_finsetSum _ (fun h _ => hphase.comp (continuous_const.mul continuous_id))
  have hsM : Continuous (fun t : ℝ => secondModel Y t) := by
    unfold secondModel
    exact continuous_finsetSum _ (fun h _ => hphase.comp (continuous_const.mul continuous_id))
  have hfR : ∀ q a : ℕ, Continuous (fun t => firstRemainder N Y q a t) := by
    intro q a; unfold firstRemainder; exact (hfS q a).sub (continuous_const.mul hfM)
  have hsR : ∀ q a : ℕ, Continuous (fun t => secondRemainder Y q a t) := by
    intro q a; unfold secondRemainder; exact (hsS q a).sub (continuous_const.mul hsM)
  have hph : ∀ (q a : ℕ), Continuous (fun t : ℝ => phase (-(m : ℝ) * ((a : ℝ) / q + t))) :=
    fun q a => hphase.comp (continuous_const.mul (continuous_const.add continuous_id))
  -- integrability on the bounded arc set
  have hint : ∀ (q a : ℕ) (c : ℝ) (f : ℝ → ℂ), Continuous f →
      IntegrableOn f {t : ℝ | |t| < c ∧ (a : ℝ) / q + t ∈ period H} := by
    intro q a c f hf
    refine (hf.integrableOn_Icc (a := -c) (b := c)).mono_set ?_
    intro t ht
    have := abs_lt.mp ht.1
    exact ⟨this.1.le, this.2.le⟩
  unfold remainderCoefficient rationalIntegral
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl (fun q _ => ?_)
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl (fun a _ => ?_)
  have h1 := hint q a (Real.log N ^ (2 * B) / ((q : ℝ) * Y))
    (fun t => rationalWeight q * firstModel N Y t * secondRemainder Y q a t *
      phase (-(m : ℝ) * ((a : ℝ) / q + t)))
    (((continuous_const.mul hfM).mul (hsR q a)).mul (hph q a))
  have h2 := hint q a (Real.log N ^ (2 * B) / ((q : ℝ) * Y))
    (fun t => rationalWeight q * secondModel Y t * firstRemainder N Y q a t *
      phase (-(m : ℝ) * ((a : ℝ) / q + t)))
    (((continuous_const.mul hsM).mul (hfR q a)).mul (hph q a))
  have h3 := hint q a (Real.log N ^ (2 * B) / ((q : ℝ) * Y))
    (fun t => firstRemainder N Y q a t * secondRemainder Y q a t *
      phase (-(m : ℝ) * ((a : ℝ) / q + t)))
    (((hfR q a).mul (hsR q a)).mul (hph q a))
  beta_reduce
  rw [← integral_add h1 h2, ← integral_add ?_ h3]
  · congr 1
    funext t
    ring
  · exact h1.add h2





lemma log_le_two_sqrt {L : ℝ} (hL : 1 ≤ L) : Real.log L ≤ 2 * Real.sqrt L := by
  have hL0 : (0:ℝ) < L := by linarith
  have hs0 : (0:ℝ) < Real.sqrt L := Real.sqrt_pos.mpr hL0
  have h1 : Real.log (Real.sqrt L) = Real.log L / 2 := Real.log_sqrt hL0.le
  have h2 : Real.log (Real.sqrt L) ≤ Real.sqrt L - 1 := Real.log_le_sub_one_of_pos hs0
  linarith

lemma log_le_four_rpow_quarter {L : ℝ} (hL : 1 ≤ L) :
    Real.log L ≤ 4 * L ^ ((1:ℝ)/4) := by
  have hL0 : (0:ℝ) < L := by linarith
  have hq : (0:ℝ) < L ^ ((1:ℝ)/4) := Real.rpow_pos_of_pos hL0 _
  have h1 : Real.log (L ^ ((1:ℝ)/4)) = Real.log L / 4 := by
    rw [Real.log_rpow hL0]; ring
  have h2 : Real.log (L ^ ((1:ℝ)/4)) ≤ L ^ ((1:ℝ)/4) - 1 := Real.log_le_sub_one_of_pos hq
  have h3 := h1
  linarith

theorem log_pow_le_rpow (k ε : ℝ) (hk : 0 < k) (hε : 0 < ε) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → (Real.log N) ^ k ≤ N ^ ε := by
  refine ⟨Real.exp (max 1 ((2*k/ε)^2)), fun N hN => ?_⟩
  have hN0 : (0:ℝ) < N := lt_of_lt_of_le (Real.exp_pos _) hN
  have hL : max 1 ((2*k/ε)^2) ≤ Real.log N := by
    have h := Real.log_le_log (Real.exp_pos _) hN
    rwa [Real.log_exp] at h
  have hL1 : (1:ℝ) ≤ Real.log N := le_trans (le_max_left _ _) hL
  have hL0 : (0:ℝ) < Real.log N := by linarith
  have hke : (0:ℝ) < 2*k/ε := by positivity
  have hsq : (2*k/ε)^2 ≤ Real.log N := le_trans (le_max_right _ _) hL
  have hsqrt : 2*k/ε ≤ Real.sqrt (Real.log N) := by
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hke.le] at this
  have hstep : k * Real.log (Real.log N) ≤ ε * Real.log N := by
    have h1 : Real.log (Real.log N) ≤ 2 * Real.sqrt (Real.log N) := log_le_two_sqrt hL1
    have h2 : (2*k/ε) * Real.sqrt (Real.log N) ≤ Real.sqrt (Real.log N) * Real.sqrt (Real.log N) :=
      mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)
    have h3 : Real.sqrt (Real.log N) * Real.sqrt (Real.log N) = Real.log N :=
      Real.mul_self_sqrt hL0.le
    rw [h3] at h2
    have hεk : ε * (2*k/ε) = 2*k := by field_simp
    have h2' := mul_le_mul_of_nonneg_right h2 hε.le
    nlinarith [h1, mul_le_mul_of_nonneg_right h1 hk.le, h2', hεk, hk, hε]
  calc (Real.log N) ^ k = Real.exp (k * Real.log (Real.log N)) := by
        rw [Real.rpow_def_of_pos hL0]; ring_nf
    _ ≤ Real.exp (ε * Real.log N) := Real.exp_le_exp.mpr hstep
    _ = N ^ ε := by
        rw [Real.rpow_def_of_pos hN0]
        ring_nf

theorem exp_decay_le_rpow (c K m : ℝ) (hc : 0 < c) (hK : 0 ≤ K) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      K * Real.exp (-c * Real.sqrt (Real.log N)) ≤ (Real.log N) ^ (-m) := by
  set B : ℝ := Real.log (max K 1) with hBdef
  have hB0 : 0 ≤ B := Real.log_nonneg (le_max_right _ _)
  refine ⟨Real.exp (1 + (8*max m 0/c)^4 + (2*B/c)^2), fun N hN => ?_⟩
  have hN0 : (0:ℝ) < N := lt_of_lt_of_le (Real.exp_pos _) hN
  have hLge : 1 + (8*max m 0/c)^4 + (2*B/c)^2 ≤ Real.log N := by
    have h := Real.log_le_log (Real.exp_pos _) hN
    rwa [Real.log_exp] at h
  set L := Real.log N with hLdef
  have hA4 : (0:ℝ) ≤ (8*max m 0/c)^4 := by positivity
  have hB4 : (0:ℝ) ≤ (2*B/c)^2 := by positivity
  have hL1 : (1:ℝ) ≤ L := by linarith
  have hL0 : (0:ℝ) < L := by linarith
  have hsqB : (2*B/c)^2 ≤ L := by nlinarith [hLge]
  have h2B0 : (0:ℝ) ≤ 2*B/c := by positivity
  have hsqrtB : 2*B/c ≤ Real.sqrt L := by
    have := Real.sqrt_le_sqrt hsqB
    rwa [Real.sqrt_sq h2B0] at this
  have hlogK : Real.log K ≤ (c/2) * Real.sqrt L := by
    have h1 : Real.log K ≤ B := by
      rcases eq_or_lt_of_le hK with h0 | h0
      · rw [← h0, Real.log_zero]; exact hB0
      · exact Real.log_le_log h0 (le_max_left _ _)
    have h2 : B ≤ (c/2) * Real.sqrt L := by
      have h3 := mul_le_mul_of_nonneg_right hsqrtB hc.le
      have hc2 : (2*B/c) * c = 2*B := by field_simp
      rw [hc2] at h3
      linarith
    linarith
  have hmlog : m * Real.log L ≤ (c/2) * Real.sqrt L := by
    rcases lt_or_ge m 0 with hm | hm
    · have hlogpos : 0 ≤ Real.log L := Real.log_nonneg hL1
      have hcnn : 0 ≤ (c/2) * Real.sqrt L := by positivity
      nlinarith [hm, hlogpos, hcnn]
    · rcases eq_or_lt_of_le hm with h0 | hm'
      · rw [← h0]; simp only [zero_mul]
        positivity
      · have hmm : max m 0 = m := max_eq_left hm
        have h8 : (0:ℝ) < 8*m/c := by positivity
        have hquarter : (8*m/c) ≤ L ^ ((1:ℝ)/4) := by
          have h4 : ((8*m/c)^4 : ℝ) ^ ((1:ℝ)/4) = 8*m/c := by
            rw [← Real.rpow_natCast (8*m/c) 4, ← Real.rpow_mul h8.le]
            norm_num
          have hle : ((8*m/c)^4 : ℝ) ≤ L := by
            rw [hmm] at hLge
            nlinarith [hLge]
          calc (8*m/c) = ((8*m/c)^4) ^ ((1:ℝ)/4) := h4.symm
            _ ≤ L ^ ((1:ℝ)/4) := Real.rpow_le_rpow (by positivity) hle (by norm_num)
        have hlogL : Real.log L ≤ 4 * L ^ ((1:ℝ)/4) := log_le_four_rpow_quarter hL1
        have hquarter' : L ^ ((1:ℝ)/4) ≤ (c/(8*m)) * Real.sqrt L := by
          have hsp : Real.sqrt L = L ^ ((1:ℝ)/2) := Real.sqrt_eq_rpow L
          have hsplit : L ^ ((1:ℝ)/2) = L ^ ((1:ℝ)/4) * L ^ ((1:ℝ)/4) := by
            rw [← Real.rpow_add hL0]; norm_num
          have hLq : (1:ℝ) ≤ L ^ ((1:ℝ)/4) := Real.one_le_rpow hL1 (by norm_num)
          have hq0 : (0:ℝ) < L ^ ((1:ℝ)/4) := Real.rpow_pos_of_pos hL0 _
          rw [hsp, hsplit]
          have hcr : (c/(8*m)) * (8*m/c) = 1 := by field_simp
          nlinarith [hquarter, hLq, hq0, hcr]
        have hstep : m * Real.log L ≤ m * (4 * L ^ ((1:ℝ)/4)) :=
          mul_le_mul_of_nonneg_left hlogL hm
        have hstep2 : m * (4 * L ^ ((1:ℝ)/4)) ≤ m * (4 * ((c/(8*m)) * Real.sqrt L)) := by
          apply mul_le_mul_of_nonneg_left _ hm
          linarith
        have heq : m * (4 * ((c/(8*m)) * Real.sqrt L)) = (c/2) * Real.sqrt L := by
          field_simp
          ring
        linarith [hstep, hstep2, heq.le, heq.ge]
  have hKL : K * L ^ m ≤ Real.exp (c * Real.sqrt L) := by
    rcases lt_or_ge m 0 with hm | hm
    · have hLm : L ^ m ≤ 1 := by
        have h := Real.rpow_le_rpow_of_exponent_le hL1 hm.le
        rwa [Real.rpow_zero] at h
      have hKle : K ≤ Real.exp B := by
        rw [hBdef]
        have hmax1 : (1:ℝ) ≤ max K 1 := le_max_right K 1
        calc K ≤ max K 1 := le_max_left _ _
          _ = Real.exp (Real.log (max K 1)) := (Real.exp_log (by linarith)).symm
      have hcB : B ≤ c * Real.sqrt L := by
        have h3 := mul_le_mul_of_nonneg_right hsqrtB hc.le
        have hc2 : (2*B/c) * c = 2*B := by field_simp
        rw [hc2] at h3
        linarith
      have hexp : Real.exp B ≤ Real.exp (c * Real.sqrt L) := Real.exp_le_exp.mpr hcB
      have hKL' : K * L ^ m ≤ K := by
        calc K * L ^ m ≤ K * 1 := mul_le_mul_of_nonneg_left hLm hK
          _ = K := mul_one K
      linarith [hKL', hKle, hexp]
    · rcases eq_or_lt_of_le hK with hK0 | hK0
      · rw [← hK0]; simp only [zero_mul]
        positivity
      · have heq : K * L ^ m = Real.exp (Real.log K + m * Real.log L) := by
          rw [Real.exp_add, Real.exp_log hK0, Real.rpow_def_of_pos hL0]
          congr 1
          ring
        rw [heq]
        exact Real.exp_le_exp.mpr (by linarith [hlogK, hmlog])
  have hLm : (0:ℝ) < L ^ m := Real.rpow_pos_of_pos hL0 m
  have hkey : K * Real.exp (-c * Real.sqrt L) * L ^ m ≤ 1 := by
    have h1 : Real.exp (-c * Real.sqrt L) * Real.exp (c * Real.sqrt L) = 1 := by
      rw [← Real.exp_add]; ring_nf; simp
    have h2 : K * Real.exp (-c * Real.sqrt L) * L ^ m =
        (K * L ^ m) * Real.exp (-c * Real.sqrt L) := by ring
    rw [h2]
    calc (K * L ^ m) * Real.exp (-c * Real.sqrt L)
        ≤ Real.exp (c * Real.sqrt L) * Real.exp (-c * Real.sqrt L) := by
          apply mul_le_mul_of_nonneg_right hKL (Real.exp_pos _).le
      _ = 1 := by rw [mul_comm]; exact h1
  have hmul : L ^ (-m) * L ^ m = 1 := by
    rw [← Real.rpow_add hL0]
    ring_nf
    exact Real.rpow_zero L
  have hfin : K * Real.exp (-c * Real.sqrt L) ≤ L ^ (-m) := by
    by_contra hcon
    push_neg at hcon
    nlinarith [hkey, hmul, hLm]
  rw [hLdef]
  exact hfin



lemma phase_eq_e' (x : ℝ) : phase x = LeanLab.PNTPort.LargeSieve.e x := by
  unfold phase LeanLab.PNTPort.LargeSieve.e
  congr 1
  push_cast
  ring

lemma norm_phase' (x : ℝ) : ‖phase x‖ = 1 := by
  unfold phase
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma secondSum_eq_S' (Y : ℝ) (α : ℝ) : secondSum Y α = S ⌊Y⌋₊ α := by
  unfold secondSum S
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [phase_eq_e']

lemma secondModel_eq_V' (Y t : ℝ) : secondModel Y t = V ⌊Y⌋₊ t := by
  unfold secondModel V
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [phase_eq_e']

/-- The first model sum has at most `Y + 1` terms. -/
lemma firstModel_norm_le' {N Y : ℝ} (hN : 0 ≤ N) (hY : 0 ≤ Y) (t : ℝ) :
    ‖firstModel N Y t‖ ≤ Y + 1 := by
  unfold firstModel
  refine (norm_sum_le _ _).trans ?_
  have hsum : ∑ h ∈ Ioc ⌊N - Y⌋₊ ⌊N⌋₊, ‖phase ((h : ℝ) * t)‖ = ((Ioc ⌊N - Y⌋₊ ⌊N⌋₊).card : ℝ) := by
    rw [Finset.sum_congr rfl (fun h _ => norm_phase' _), Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]
  have hle : ⌊N - Y⌋₊ ≤ ⌊N⌋₊ := Nat.floor_mono (by linarith)
  have hup : ((⌊N⌋₊ : ℝ)) ≤ N := Nat.floor_le hN
  have hlow : N - Y < (⌊N - Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [Nat.card_Ioc, Nat.cast_sub hle]
  linarith

/-- Bound on the second remainder at a rational arc, from the major arc estimate. -/
lemma secondRemainder_le' {X : ℕ} {Y : ℝ} {q a : ℕ} {t E : ℝ}
    (hXeq : X = ⌊Y⌋₊)
    (hmaj : ‖S X (((a:ℤ):ℝ)/(q:ℝ) + t) -
      ((ArithmeticFunction.moebius q : ℂ)) / (q.totient : ℂ) * V X t‖ ≤ E) :
    ‖secondRemainder Y q a t‖ ≤ E := by
  have hkey : secondRemainder Y q a t =
      S X (((a:ℤ):ℝ)/(q:ℝ) + t) - ((ArithmeticFunction.moebius q : ℂ)) / (q.totient : ℂ) * V X t := by
    unfold secondRemainder rationalWeight
    rw [secondSum_eq_S', secondModel_eq_V', hXeq]
    push_cast
    ring
  rw [hkey]
  exact hmaj



lemma norm_rationalWeight_le_one' (q : ℕ) (hq : 1 ≤ q) : ‖rationalWeight q‖ ≤ 1 := by
  unfold rationalWeight
  rw [norm_div]
  have h1 : ‖(((ArithmeticFunction.moebius q : ℤ)) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    have h0 : |(((ArithmeticFunction.moebius q : ℤ)) : ℝ)| ≤ 1 := by
      have := ArithmeticFunction.abs_moebius_le_one (n := q)
      exact_mod_cast this
    exact h0
  have h2 : (1:ℝ) ≤ ‖((q.totient : ℕ) : ℂ)‖ := by
    rw [Complex.norm_natCast]
    have hp : 0 < q := by omega
    exact_mod_cast Nat.totient_pos.mpr hp
  rw [div_le_one (by linarith : (0:ℝ) < ‖((q.totient : ℕ) : ℂ)‖)]
  exact h1.trans h2

private lemma algA (A B q Y : ℝ) (hq : q ≠ 0) (hY : Y ≠ 0) :
    q * (A * (2 * (B / (q * Y)))) = A * (2 * B / Y) := by
  field_simp

private lemma algC (a b : ℝ) : (1/3) * a * (a * b) = (1/3) * (a * a * b) := by ring


/-- Elementary model bound used in page 46 displays 9 to 13. -/
lemma secondModel_norm_le_task10743 {Y : ℝ} (hY : 0 ≤ Y) (t : ℝ) :
    ‖secondModel Y t‖ ≤ Y := by
  unfold secondModel
  calc
    ‖∑ k ∈ Icc 1 ⌊Y⌋₊, phase ((k : ℝ) * t)‖
        ≤ ∑ k ∈ Icc 1 ⌊Y⌋₊, ‖phase ((k : ℝ) * t)‖ := norm_sum_le _ _
    _ = (⌊Y⌋₊ : ℝ) := by
      simp only [norm_phase', Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
      simp
    _ ≤ Y := Nat.floor_le hY

/-- A uniform integrand bound gives a finite rational arc bound.
This is the elementary integration step behind page 46 display 9. -/
lemma rationalIntegral_norm_le_task10743 {N Y H B E : ℝ}
    (hL : 0 < Real.log N) (hY : 0 < Y) (hE : 0 ≤ E) (m : ℕ)
    (F : ℕ → ℕ → ℝ → ℂ)
    (hF : ∀ q ∈ Icc 1 ⌊Real.log N ^ B⌋₊,
      ∀ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
      ∀ t : ℝ, |t| < Real.log N ^ (2 * B) / ((q : ℝ) * Y) →
        (a : ℝ) / q + t ∈ period H → ‖F q a t‖ ≤ E) :
    ‖rationalIntegral N Y H B m F‖ ≤
      2 * Real.log N ^ (3 * B) * E / Y := by
  let Q : ℕ := ⌊Real.log N ^ B⌋₊
  have hqbound : ∀ q ∈ Icc 1 Q,
      ‖∑ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
        ∫ t in {t : ℝ | |t| < Real.log N ^ (2 * B) / ((q : ℝ) * Y) ∧
          (a : ℝ) / q + t ∈ period H},
          F q a t * phase (-(m : ℝ) * ((a : ℝ) / q + t))‖ ≤
        2 * E * Real.log N ^ (2 * B) / Y := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    let d : ℝ := Real.log N ^ (2 * B) / ((q : ℝ) * Y)
    have hd : 0 ≤ d := by dsimp [d]; positivity
    have hsub : ∀ a : ℕ, {t : ℝ | |t| < d ∧ (a : ℝ) / q + t ∈ period H} ⊆
        Set.Ioo (-d) d := fun _ _ ht => abs_lt.mp ht.1
    have hper : ∀ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
        ‖∫ t in {t : ℝ | |t| < d ∧ (a : ℝ) / q + t ∈ period H},
          F q a t * phase (-(m : ℝ) * ((a : ℝ) / q + t))‖ ≤ E * (2 * d) := by
      intro a ha
      have hs : volume {t : ℝ | |t| < d ∧ (a : ℝ) / q + t ∈ period H} < ⊤ :=
        lt_of_le_of_lt (measure_mono (hsub a)) (by simp)
      have hm : volume.real {t : ℝ | |t| < d ∧ (a : ℝ) / q + t ∈ period H} ≤
          2 * d := by
        calc
          _ ≤ volume.real (Set.Ioo (-d) d) :=
            measureReal_mono (hsub a) (by simp)
          _ = 2 * d := by
            rw [MeasureTheory.measureReal_def, Real.volume_Ioo,
              ENNReal.toReal_ofReal (by linarith : 0 ≤ d - -d)]
            ring
      refine (MeasureTheory.norm_setIntegral_le_of_norm_le_const hs ?_).trans
        (mul_le_mul_of_nonneg_left hm hE)
      intro t ht
      rw [norm_mul, norm_phase', mul_one]
      exact hF q hq a ha t ht.1 ht.2
    have hc : (((Icc 1 q).filter (fun a => Nat.Coprime a q)).card : ℝ) ≤ q := by
      have := Finset.card_filter_le (Icc 1 q) (fun a => Nat.Coprime a q)
      simpa [Nat.card_Icc] using (show
        (((Icc 1 q).filter (fun a => Nat.Coprime a q)).card : ℝ) ≤
          ((Icc 1 q).card : ℝ) from by exact_mod_cast this)
    calc
      _ ≤ ∑ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
          ‖∫ t in {t : ℝ | |t| < d ∧ (a : ℝ) / q + t ∈ period H},
            F q a t * phase (-(m : ℝ) * ((a : ℝ) / q + t))‖ := norm_sum_le _ _
      _ ≤ ∑ _a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q), E * (2 * d) :=
        Finset.sum_le_sum hper
      _ = (((Icc 1 q).filter (fun a => Nat.Coprime a q)).card : ℝ) *
          (E * (2 * d)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q : ℝ) * (E * (2 * d)) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 2 * E * Real.log N ^ (2 * B) / Y := by
        dsimp [d]
        field_simp [ne_of_gt hqpos, ne_of_gt hY]
        <;> ring
  have hQ : (Q : ℝ) ≤ Real.log N ^ B := Nat.floor_le (by positivity)
  unfold rationalIntegral
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, ‖∑ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
        ∫ t in {t : ℝ | |t| < Real.log N ^ (2 * B) / ((q : ℝ) * Y) ∧
          (a : ℝ) / q + t ∈ period H},
          F q a t * phase (-(m : ℝ) * ((a : ℝ) / q + t))‖ := norm_sum_le _ _
    _ ≤ ∑ _q ∈ Icc 1 Q, 2 * E * Real.log N ^ (2 * B) / Y :=
      Finset.sum_le_sum hqbound
    _ = (Q : ℝ) * (2 * E * Real.log N ^ (2 * B) / Y) := by
      simp [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
    _ ≤ Real.log N ^ B * (2 * E * Real.log N ^ (2 * B) / Y) :=
      mul_le_mul_of_nonneg_right hQ (by positivity)
    _ = 2 * Real.log N ^ (3 * B) * E / Y := by
      rw [show (3 * B : ℝ) = B + 2 * B by ring, Real.rpow_add hL]
      ring

/-- Page 46 displays 9 to 13, conditional on a uniform short interval
remainder estimate. No prime distribution estimate is asserted here. -/
lemma second_cross_of_pointwise_task10743 (N η A R : ℝ)
    (hN : 1 ≤ N) (hL : 0 < Real.log N) (hη : 0 < η) (hR : 0 ≤ R)
    (hrem : ∀ q ∈ Icc 1 ⌊Real.log N ^ arcExponent η A⌋₊,
      ∀ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
      ∀ t : ℝ,
        |t| < Real.log N ^ (2 * arcExponent η A) / ((q : ℝ) * localization N η) →
        (a : ℝ) / q + t ∈ period (windowLength N η) →
        ‖firstRemainder N (localization N η) q a t‖ ≤
          R * localization N η * Real.log N ^ (-3 * arcExponent η A - A / 2)) :
    ∑ m ∈ window N η,
      ‖rationalIntegral N (localization N η) (windowLength N η) (arcExponent η A) m
        (fun q a t => rationalWeight q * secondModel (localization N η) t *
          firstRemainder N (localization N η) q a t)‖ ^ 2 ≤
      (8 * R ^ 2) * windowLength N η * localization N η ^ 2 / Real.log N ^ A := by
  have hNpos : 0 < N := lt_of_lt_of_le one_pos hN
  have hY : 0 < localization N η := Real.rpow_pos_of_pos hNpos _
  have hH1 : 1 ≤ windowLength N η := by
    unfold windowLength lengthExponent
    apply Real.one_le_rpow hN
    positivity
  have hcard : ((window N η).card : ℝ) ≤ 2 * windowLength N η := by
    unfold window
    have hc : (((Ioc ⌊N⌋₊ ⌊N + windowLength N η⌋₊).filter Even).card : ℝ) ≤
        ((Ioc ⌊N⌋₊ ⌊N + windowLength N η⌋₊).card : ℝ) := by
      exact_mod_cast Finset.card_filter_le (Ioc ⌊N⌋₊ ⌊N + windowLength N η⌋₊) Even
    have hf : ⌊N⌋₊ ≤ ⌊N + windowLength N η⌋₊ := Nat.floor_mono (by linarith)
    have hu := Nat.floor_le (show 0 ≤ N + windowLength N η by linarith)
    have hl := Nat.lt_floor_add_one N
    rw [Nat.card_Ioc, Nat.cast_sub hf] at hc
    linarith
  have hpoint : ∀ m : ℕ,
      ‖rationalIntegral N (localization N η) (windowLength N η) (arcExponent η A) m
        (fun q a t => rationalWeight q * secondModel (localization N η) t *
          firstRemainder N (localization N η) q a t)‖ ≤
        2 * R * localization N η * Real.log N ^ (-A / 2) := by
    intro m
    have hF : ∀ q ∈ Icc 1 ⌊Real.log N ^ arcExponent η A⌋₊,
        ∀ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
        ∀ t : ℝ,
          |t| < Real.log N ^ (2 * arcExponent η A) / ((q : ℝ) * localization N η) →
          (a : ℝ) / q + t ∈ period (windowLength N η) →
          ‖rationalWeight q * secondModel (localization N η) t *
            firstRemainder N (localization N η) q a t‖ ≤
            localization N η *
              (R * localization N η * Real.log N ^ (-3 * arcExponent η A - A / 2)) := by
      intro q hq a ha t ht hp
      have hw := norm_rationalWeight_le_one' q (Finset.mem_Icc.mp hq).1
      have hm := secondModel_norm_le_task10743 hY.le t
      have hr := hrem q hq a ha t ht hp
      rw [norm_mul, norm_mul]
      have hwm : ‖rationalWeight q‖ * ‖secondModel (localization N η) t‖ ≤
          localization N η := by
        simpa using mul_le_mul hw hm (norm_nonneg _) zero_le_one
      exact mul_le_mul hwm hr (norm_nonneg _) hY.le
    have hb := rationalIntegral_norm_le_task10743 hL hY
      (show 0 ≤ localization N η *
        (R * localization N η * Real.log N ^ (-3 * arcExponent η A - A / 2))
        by positivity) m
      (fun q a t => rationalWeight q * secondModel (localization N η) t *
        firstRemainder N (localization N η) q a t) hF
    refine hb.trans_eq ?_
    have hp : Real.log N ^ (3 * arcExponent η A) *
        Real.log N ^ (-3 * arcExponent η A - A / 2) = Real.log N ^ (-A / 2) := by
      rw [← Real.rpow_add hL]
      congr 1
      ring
    calc
      _ = 2 * R * localization N η *
          (Real.log N ^ (3 * arcExponent η A) *
            Real.log N ^ (-3 * arcExponent η A - A / 2)) := by
        field_simp [ne_of_gt hY]
        <;> ring
      _ = _ := by rw [hp]
  calc
    _ ≤ ∑ _m ∈ window N η,
        (2 * R * localization N η * Real.log N ^ (-A / 2)) ^ 2 := by
      apply Finset.sum_le_sum
      intro m _
      exact pow_le_pow_left₀ (norm_nonneg _) (hpoint m) 2
    _ = ((window N η).card : ℝ) *
        (2 * R * localization N η * Real.log N ^ (-A / 2)) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * windowLength N η) *
        (2 * R * localization N η * Real.log N ^ (-A / 2)) ^ 2 :=
      mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ = (8 * R ^ 2) * windowLength N η * localization N η ^ 2 / Real.log N ^ A := by
      have hp : (Real.log N ^ (-A / 2)) ^ 2 = (Real.log N ^ A)⁻¹ := by
        rw [sq, ← Real.rpow_add hL]
        rw [show (-A / 2 + -A / 2 : ℝ) = -A by ring, Real.rpow_neg hL.le]
      simp only [mul_pow, hp, div_eq_mul_inv]
      ring

/-- LEAF: page 46 displays 9 to 13, the mean square of the term with the
principal model T1 and the S2 remainder, controlled by the ordinary
Siegel Walfisz estimate for S2.
Class HARD. -/
theorem first_cross_bound :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η A : ℝ, 0 < η → η < η₀ → 0 < A →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∑ m ∈ window N η,
        ‖rationalIntegral N (localization N η) (windowLength N η) (arcExponent η A) m
          (fun q a t => rationalWeight q * firstModel N (localization N η) t *
            secondRemainder (localization N η) q a t)‖ ^ 2 ≤
        C * windowLength N η * localization N η ^ 2 / Real.log N ^ A := by
  refine ⟨1/100, by norm_num, fun η A hη hη1 hA => ?_⟩
  set B := arcExponent η A with hBdef
  have hB0 : 0 < B := by rw [hBdef]; unfold arcExponent; positivity
  have hB1 : (1:ℝ) ≤ B := by
    rw [hBdef]; unfold arcExponent
    have h1 : (3:ℝ) / η ≥ 300 := by
      rw [ge_iff_le, le_div_iff₀ hη]
      nlinarith [hη1]
    have h2 : (2*A + 25 : ℝ) ≥ 25 := by linarith
    nlinarith [h1, h2, hη]
  have hyexp0 : (0:ℝ) < 7/12 + η := by linarith
  have hyexp1 : 7/12 + η ≤ 1 := by linarith
  obtain ⟨c, hc, K, hK0, hmaj0⟩ := major_arc (4*B) (by positivity)
  obtain ⟨N1, hN1⟩ := log_pow_le_rpow (5*B + A/2 + 4) ((7/12+η)/2)
    (by positivity) (by positivity)
  obtain ⟨N2, hN2⟩ := exp_decay_le_rpow (c/4) K (6*B + A/2 + 2) (by positivity) hK0
  refine ⟨2, max (max N1 N2) (Real.exp (Real.exp 10)), fun N hN => ?_⟩
  have h12 : max N1 N2 ≤ N := (le_max_left _ _).trans hN
  have hNA : N1 ≤ N := (le_max_left _ _).trans h12
  have hNB : N2 ≤ N := (le_max_right _ _).trans h12
  have hNC : Real.exp (Real.exp 10) ≤ N := (le_max_right _ _).trans hN
  have hexp1 : (1:ℝ) ≤ Real.exp (Real.exp 10) := Real.one_le_exp (by positivity)
  have hNge1 : (1:ℝ) ≤ N := hexp1.trans hNC
  have hNpos : (0:ℝ) < N := lt_of_lt_of_le one_pos hNge1
  set L := Real.log N with hLdef
  have hL10 : Real.exp 10 ≤ L := by
    have h := Real.log_le_log (Real.exp_pos _) hNC
    rwa [Real.log_exp] at h
  have hL1 : (1:ℝ) ≤ L := by have := Real.one_le_exp (by norm_num : (0:ℝ) ≤ 10); linarith
  have hL4 : (4:ℝ) ≤ L := by
    have h : (4:ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp 10]
    linarith
  have hL0 : (0:ℝ) < L := by linarith
  have he27 : (2.7:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp_pow : (Real.exp 1)^(10:ℕ) = Real.exp 10 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hexp10big : (10000:ℝ) ≤ Real.exp 10 := by
    rw [← hexp_pow]
    calc (10000:ℝ) ≤ (2.7:ℝ)^(10:ℕ) := by norm_num
      _ ≤ (Real.exp 1)^(10:ℕ) := pow_le_pow_left₀ (by norm_num) he27 10
  have hL100 : (100:ℝ) ≤ L := by linarith
  have hN1e4 : (10000:ℝ) ≤ N := by
    have h1 : (10:ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp 10]
    have h2 : Real.exp 10 ≤ Real.exp (Real.exp 10) := Real.exp_le_exp.mpr h1
    linarith
  -- localization, window length, and the integer `X`
  have hY0pos : (0:ℝ) < localization N η := Real.rpow_pos_of_pos hNpos _
  have hHpos : (0:ℝ) < windowLength N η := Real.rpow_pos_of_pos hNpos _
  have hY01 : (1:ℝ) ≤ localization N η := Real.one_le_rpow hNge1 hyexp0.le
  have hH1 : (1:ℝ) ≤ windowLength N η := by
    unfold windowLength
    apply Real.one_le_rpow hNge1
    show (0:ℝ) ≤ lengthExponent η
    unfold lengthExponent
    have h1 : (0:ℝ) < 7/12 + η := by linarith
    have h2 : (0:ℝ) < 1/3 + η := by linarith
    exact (mul_pos h1 h2).le
  have hY0leN : localization N η ≤ N := by
    have h := Real.rpow_le_rpow_of_exponent_le hNge1 hyexp1
    rwa [Real.rpow_one] at h
  have hlogY : Real.log (localization N η) = (7/12 + η) * L := by
    unfold localization
    rw [Real.log_rpow hNpos]
  have hY0big : (100:ℝ) ≤ localization N η := by
    have hN1e4' : ((10:ℝ)^(4:ℕ)) ≤ N := by
      have h2 : (10:ℝ)^(4:ℕ) = 10000 := by norm_num
      rw [h2]; exact hN1e4
    have hstep : ((10:ℝ)^(4:ℕ)) ^ ((7:ℝ)/12) ≤ N ^ ((7:ℝ)/12) :=
      Real.rpow_le_rpow (by positivity) hN1e4' (by norm_num)
    have hval : ((10:ℝ)^(4:ℕ)) ^ ((7:ℝ)/12) = (10:ℝ)^((4:ℝ)*(7/12)) := by
      rw [← Real.rpow_natCast (10:ℝ) 4, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 10)]
      norm_num
    have hge : (100:ℝ) ≤ (10:ℝ)^((4:ℝ)*(7/12)) := by
      have h43 : ((4:ℝ)*(7/12)) = 7/3 := by norm_num
      rw [h43]
      calc (100:ℝ) = (10:ℝ)^(2:ℝ) := by
            rw [show (2:ℝ) = ((2:ℕ):ℝ) from rfl, Real.rpow_natCast]; norm_num
        _ ≤ (10:ℝ)^(7/3:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h8 : N ^ ((7:ℝ)/12) ≤ localization N η := by
      unfold localization
      exact Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)
    rw [hval] at hstep
    linarith [hstep, hge, h8]
  let X : ℕ := ⌊localization N η⌋₊
  have hXle : (X : ℝ) ≤ localization N η := Nat.floor_le (le_of_lt hY0pos)
  have hXgt : localization N η - 1 < (X : ℝ) := by
    have := Nat.lt_floor_add_one (localization N η)
    linarith
  have hXpos : (0:ℝ) < (X : ℝ) := by linarith [hY0big]
  have hexp4 : Real.exp 4 ≤ 55 := by
    have h1 : Real.exp 4 = (Real.exp 1)^(4:ℕ) := by rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
    have h3 : (Real.exp 1)^(4:ℕ) ≤ (2.7182818286:ℝ)^(4:ℕ) :=
      pow_le_pow_left₀ (Real.exp_pos 1).le h2 4
    rw [h1]; nlinarith [h3]
  have hXgte : Real.exp 4 ≤ (X : ℝ) := by linarith [hexp4, hXgt, hY0big]
  have hlogX : L/8 ≤ Real.log (X:ℝ) := by
    have hXge : (localization N η)/2 ≤ (X:ℝ) := by linarith [hXle, hXgt, hY0big]
    have h1 : Real.log ((localization N η)/2) ≤ Real.log (X:ℝ) :=
      Real.log_le_log (by linarith) hXge
    rw [Real.log_div (ne_of_gt hY0pos) (by norm_num : (2:ℝ) ≠ 0), hlogY] at h1
    have h2 : Real.log 2 ≤ (11/24 + η) * L := by
      have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      nlinarith [hL100, hη]
    nlinarith [h1, h2]
  have hlogXle : Real.log (X:ℝ) ≤ L := by
    have h1 : (X : ℝ) ≤ N := le_trans hXle hY0leN
    have := Real.log_le_log hXpos h1
    exact this
  -- the analytic smallness inputs
  have hS1 : L ^ (5*B + A/2 + 4) ≤ Real.sqrt (localization N η) := by
    have h := hN1 N hNA
    have h2 : Real.sqrt (localization N η) = N ^ ((7/12+η)/2) := by
      unfold localization
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
      congr 1
      ring
    rw [h2, hLdef]
    exact h
  have hdec : K * Real.exp (-c * Real.sqrt (Real.log (X:ℝ) / 2)) ≤
      L ^ (-(6*B + A/2 + 2)) := by
    have h := hN2 N hNB
    have h8 : Real.sqrt (Real.log N / 16) = Real.sqrt (Real.log N)/4 := by
      rw [show (Real.log N / 16) = Real.log N / 4^2 by norm_num,
        Real.sqrt_div' (Real.log N) (by norm_num)]
      norm_num
    have h5 : Real.exp (-(c/4) * Real.sqrt (Real.log N)) =
        Real.exp (-c * Real.sqrt (Real.log N / 16)) := by
      rw [h8]; ring_nf
    rw [h5] at h
    refine (mul_le_mul_of_nonneg_left ?_ hK0).trans h
    apply Real.exp_le_exp.mpr
    have h2 : Real.log N / 16 ≤ Real.log (X:ℝ) / 2 := by linarith [hlogX]
    have h3 := Real.sqrt_le_sqrt h2
    nlinarith [h3, hc]
  -- the two integer bounds
  set Q : ℕ := ⌊L ^ B⌋₊ with hQdef
  have hQL : (Q : ℝ) ≤ L ^ B := Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hL0 B))
  have hQB0 : (0:ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
  let Edec : ℝ := Real.exp (-c * Real.sqrt (Real.log (X:ℝ) / 2))
  have hEdec0 : (0:ℝ) ≤ Edec := (Real.exp_pos _).le
  let Ebig : ℝ := (7*Real.sqrt (X:ℝ) + (Q:ℝ)*K*(X:ℝ)*Edec + (B*L/Real.log 2)*L) *
    (1 + 2*π*L ^ (2*B))
  have hEbig0 : (0:ℝ) ≤ Ebig := by
    have h1 : (0:ℝ) ≤ 7*Real.sqrt (X:ℝ) := by positivity
    have h2 : (0:ℝ) ≤ (Q:ℝ)*K*(X:ℝ)*Edec := by positivity
    have h3 : (0:ℝ) ≤ (B*L/Real.log 2)*L := by positivity
    have h4 : (0:ℝ) ≤ 1 + 2*π*L ^ (2*B) := by positivity
    exact mul_nonneg (by linarith) h4
  let Mbig : ℝ := 4 * (Q:ℝ) * L ^ (2*B) * Ebig
  have hMbg0 : (0:ℝ) ≤ Mbig := by
    have h1 : (0:ℝ) ≤ 4*(Q:ℝ) := by positivity
    have h2 : (0:ℝ) ≤ L ^ (2*B) := by positivity
    exact mul_nonneg (mul_nonneg h1 h2) hEbig0
  -- density: the major arc hypotheses from `q <= Q`
  have hdens : ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ L ^ B → (q:ℝ) ≤ Real.log (X:ℝ) ^ (4*B) ∧
      Real.log q ≤ B * L := by
    intro q hq1 hqQ
    constructor
    · have h2 : (L/8) ^ (4*B) ≤ (Real.log (X:ℝ)) ^ (4*B) :=
        Real.rpow_le_rpow (by positivity) hlogX (by positivity)
      have h3 : (8:ℝ) ^ (4*B) ≤ L ^ (3*B) := by
        have h4 : (8:ℝ) ^ (4*B) = ((8:ℝ)^(4:ℝ))^B := by
          rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 8)]
        rw [h4]
        have h5 : (8:ℝ)^(4:ℝ) = 4096 := by
          rw [show (4:ℝ) = ((4:ℕ):ℝ) from rfl, Real.rpow_natCast]; norm_num
        rw [h5]
        have h6 : (4096:ℝ) ≤ L := by nlinarith
        calc (4096:ℝ) ^ B ≤ L ^ B := Real.rpow_le_rpow (by norm_num) h6 hB0.le
          _ ≤ L ^ (3*B) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have h7 : L ^ B ≤ (L/8) ^ (4*B) := by
        rw [Real.div_rpow hL0.le (by norm_num : (0:ℝ) ≤ 8)]
        rw [le_div_iff₀ (by positivity)]
        calc L ^ B * (8:ℝ) ^ (4*B) ≤ L ^ B * L ^ (3*B) := by
              apply mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = L ^ (4*B) := by
              rw [← Real.rpow_add hL0]; congr 1; ring
      exact le_trans (le_trans hqQ h7) h2
    · have hq0 : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq1
      have h1 : Real.log q ≤ Real.log (L ^ B) := Real.log_le_log hq0 hqQ
      have h2 : Real.log (L ^ B) = B * Real.log L := Real.log_rpow hL0 B
      have h3 : Real.log L ≤ L := by have := Real.log_le_sub_one_of_pos hL0; linarith
      have h4 : B * Real.log L ≤ B * L := mul_le_mul_of_nonneg_left h3 hB0.le
      linarith [h1, h2, h4]
  -- the pointwise bound on the integrand
  have hpt : ∀ (q a : ℕ) (t : ℝ) (mm : ℕ), 1 ≤ q → Nat.Coprime a q → (q:ℝ) ≤ (Q:ℝ) →
      |t| < L ^ (2*B) / ((q:ℝ) * localization N η) →
      ‖(rationalWeight q * firstModel N (localization N η) t *
        secondRemainder (localization N η) q a t) *
        phase (-(mm:ℝ) * ((a:ℝ)/q + t))‖ ≤ (localization N η + 1) * Ebig := by
    intro q a t mm hq1 hcop hqQ ht
    have hqL : (q:ℝ) ≤ L ^ B := le_trans hqQ hQL
    obtain ⟨hq4B, hlogq⟩ := hdens q hq1 hqL
    have hq1' : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq1
    have hqpos : (0:ℝ) < (q:ℝ) := by linarith
    have hmaj := hmaj0 X hXgte q hq1 hq4B ((a:ℤ)) (by exact hcop.isCoprime) t
    have hrem := secondRemainder_le' (X := X) (Y := localization N η)
      (q := q) (a := a) (t := t) rfl hmaj
    have htX : |t| * (X:ℝ) ≤ L ^ (2*B) := by
      have hden : (0:ℝ) < (q:ℝ) * localization N η := by positivity
      have h3 : |t| * ((q:ℝ) * localization N η) < L ^ (2*B) := by
        have h := (lt_div_iff₀ hden).mp ht
        linarith [h]
      have h4 : |t| * localization N η ≤ |t| * ((q:ℝ) * localization N η) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg t)
        nlinarith [hqpos, hY0pos]
      have h5 : |t| * (X:ℝ) ≤ |t| * localization N η :=
        mul_le_mul_of_nonneg_left hXle (abs_nonneg t)
      linarith
    have hfac : 1 + 2 * π * |t| * (X:ℝ) ≤ 1 + 2 * π * L ^ (2*B) := by
      have hpi : (0:ℝ) ≤ Real.pi := Real.pi_pos.le
      have hpos : (0:ℝ) < L ^ (2*B) := Real.rpow_pos_of_pos hL0 _
      nlinarith [htX, hpi, hpos, abs_nonneg t]
    have hnnA : (0:ℝ) ≤ 7 * Real.sqrt (X:ℝ) + (Q:ℝ) * K * (X:ℝ) * Edec +
        B * L / Real.log 2 * L := by
      have h1 : (0:ℝ) ≤ 7 * Real.sqrt (X:ℝ) := by positivity
      have h2 : (0:ℝ) ≤ (Q:ℝ) * K * (X:ℝ) * Edec :=
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hK0) (le_of_lt hXpos)) hEdec0
      have h3 : (0:ℝ) ≤ B * L / Real.log 2 * L :=
        mul_nonneg (div_nonneg (by positivity) (Real.log_pos (by norm_num)).le) hL0.le
      linarith
    have hsec : ‖secondRemainder (localization N η) q a t‖ ≤
        (7 * Real.sqrt (X:ℝ) + (Q:ℝ) * K * (X:ℝ) * Edec +
          B * L / Real.log 2 * L) * (1 + 2 * π * L ^ (2*B)) := by
      refine hrem.trans ?_
      have hsum1 : 7 * Real.sqrt (X:ℝ) + (q:ℝ) * K * (X:ℝ) * Edec +
          Real.log q / Real.log 2 * Real.log (X:ℝ) ≤
          7 * Real.sqrt (X:ℝ) + (Q:ℝ) * K * (X:ℝ) * Edec + B * L / Real.log 2 * L := by
        have hb2 : (q:ℝ) * K * (X:ℝ) ≤ (Q:ℝ) * K * (X:ℝ) := by
          have h0 : (0:ℝ) ≤ K * (X:ℝ) := mul_nonneg hK0 (le_of_lt hXpos)
          calc (q:ℝ) * K * (X:ℝ) = (q:ℝ) * (K * (X:ℝ)) := by ring
            _ ≤ (Q:ℝ) * (K * (X:ℝ)) := mul_le_mul_of_nonneg_right hqQ h0
            _ = (Q:ℝ) * K * (X:ℝ) := by ring
        have hb2' := mul_le_mul_of_nonneg_right hb2 hEdec0
        have hb3 : Real.log q / Real.log 2 * Real.log (X:ℝ) ≤ B * L / Real.log 2 * L := by
          have hl2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
          have h3 : Real.log q / Real.log 2 ≤ B * L / Real.log 2 :=
            div_le_div_of_nonneg_right hlogq hl2.le
          have h4 : (0:ℝ) ≤ B * L / Real.log 2 :=
            div_nonneg (by positivity) hl2.le
          exact mul_le_mul h3 hlogXle (Real.log_nonneg (by linarith : (1:ℝ) ≤ (X:ℝ))) h4
        linarith [hb2', hb3]
      have hnn : (0:ℝ) ≤ 7 * Real.sqrt (X:ℝ) + (q:ℝ) * K * (X:ℝ) * Edec +
          Real.log q / Real.log 2 * Real.log (X:ℝ) := by
        have h1 : (0:ℝ) ≤ 7 * Real.sqrt (X:ℝ) := by positivity
        have h2 : (0:ℝ) ≤ (q:ℝ) * K * (X:ℝ) * Edec :=
          mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hK0) (le_of_lt hXpos)) hEdec0
        have h3 : (0:ℝ) ≤ Real.log q / Real.log 2 * Real.log (X:ℝ) :=
          mul_nonneg (div_nonneg (by positivity) (Real.log_pos (by norm_num)).le)
            (Real.log_nonneg (by linarith : (1:ℝ) ≤ (X:ℝ)))
        linarith
      exact mul_le_mul hsum1 hfac (by positivity) hnnA
    have hEbig_eq : Ebig = (7 * Real.sqrt (X:ℝ) + (Q:ℝ) * K * (X:ℝ) * Edec +
        B * L / Real.log 2 * L) * (1 + 2 * π * L ^ (2*B)) := rfl
    have hw : ‖rationalWeight q‖ ≤ 1 := norm_rationalWeight_le_one' q hq1
    have hfm : ‖firstModel N (localization N η) t‖ ≤ localization N η + 1 :=
      firstModel_norm_le' (le_of_lt hNpos) (le_of_lt hY0pos) t
    rw [norm_mul, norm_mul, norm_mul, norm_phase', mul_one]
    have h1' : ‖rationalWeight q‖ * ‖firstModel N (localization N η) t‖ ≤
        1 * (localization N η + 1) :=
      mul_le_mul hw hfm (norm_nonneg _) zero_le_one
    have h2' : (0:ℝ) ≤ 1 * (localization N η + 1) := by positivity
    have h3' : ‖secondRemainder (localization N η) q a t‖ ≤ Ebig := by
      rw [hEbig_eq]
      exact hsec
    calc ‖rationalWeight q‖ * ‖firstModel N (localization N η) t‖ *
          ‖secondRemainder (localization N η) q a t‖
        ≤ (1 * (localization N η + 1)) * Ebig := mul_le_mul h1' h3' (norm_nonneg _) h2'
      _ = (localization N η + 1) * Ebig := by ring
  -- the per-(q,a) integral bound
  have hpera : ∀ (mm q a : ℕ), 1 ≤ q → Nat.Coprime a q → (q:ℝ) ≤ (Q:ℝ) →
      ‖∫ t in {t : ℝ | |t| < L ^ (2 * B) / ((q : ℝ) * localization N η) ∧
          (a : ℝ) / q + t ∈ period (windowLength N η)},
        (rationalWeight q * firstModel N (localization N η) t *
          secondRemainder (localization N η) q a t) *
          phase (-(mm : ℝ) * ((a : ℝ) / q + t))‖ ≤
      (localization N η + 1) * Ebig *
        (2 * (L ^ (2*B) / ((q : ℝ) * localization N η))) := by
    intro mm q a hq1 hcop hqQ
    set d : ℝ := L ^ (2*B) / ((q : ℝ) * localization N η) with hddef
    have hd0 : (0:ℝ) ≤ d := by rw [hddef]; positivity
    have hdpos : (0:ℝ) < d := by
      rw [hddef]
      apply div_pos (Real.rpow_pos_of_pos hL0 _)
      have : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq1
      positivity
    have hsub : {t : ℝ | |t| < d ∧ (a : ℝ) / q + t ∈ period (windowLength N η)} ⊆
        Set.Ioo (-d) d := by
      intro t ht
      obtain ⟨h1, -⟩ := ht
      have h1' := abs_lt.mp h1
      exact ⟨by linarith [h1'.1], h1'.2⟩
    have hmeas : volume.real {t : ℝ | |t| < d ∧
        (a : ℝ) / q + t ∈ period (windowLength N η)} ≤ 2 * d := by
      have h2 : volume.real (Set.Ioo (-d) d) = 2 * d := by
        rw [MeasureTheory.measureReal_def, Real.volume_Ioo]
        rw [ENNReal.toReal_ofReal (by linarith : (0:ℝ) ≤ d - -d)]
        ring
      calc volume.real {t : ℝ | |t| < d ∧ (a : ℝ) / q + t ∈ period (windowLength N η)}
          ≤ volume.real (Set.Ioo (-d) d) := measureReal_mono hsub (by simp)
        _ = 2 * d := h2
    have hint := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := volume)
      (s := {t : ℝ | |t| < d ∧ (a : ℝ) / q + t ∈ period (windowLength N η)})
      (f := fun t => (rationalWeight q * firstModel N (localization N η) t *
          secondRemainder (localization N η) q a t) *
          phase (-(mm : ℝ) * ((a : ℝ) / q + t)))
      (C := (localization N η + 1) * Ebig)
      (by
        have hb : volume {t : ℝ | |t| < d ∧ (a : ℝ) / q + t ∈ period (windowLength N η)} ≤
            volume (Set.Ioo (-d) d) := measure_mono hsub
        rw [Real.volume_Ioo] at hb
        exact lt_of_le_of_lt hb ENNReal.ofReal_lt_top)
      (fun t ht => hpt q a t mm hq1 hcop hqQ ht.1)
    have hint0 : (0:ℝ) ≤ (localization N η + 1) * Ebig := by positivity
    calc ‖∫ t in {t : ℝ | |t| < d ∧ (a : ℝ) / q + t ∈ period (windowLength N η)},
          (rationalWeight q * firstModel N (localization N η) t *
            secondRemainder (localization N η) q a t) *
            phase (-(mm : ℝ) * ((a : ℝ) / q + t))‖
        ≤ ((localization N η + 1) * Ebig) *
            volume.real {t : ℝ | |t| < d ∧ (a : ℝ) / q + t ∈ period (windowLength N η)} :=
          hint
      _ ≤ ((localization N η + 1) * Ebig) * (2 * d) :=
          mul_le_mul_of_nonneg_left hmeas hint0
      _ = (localization N η + 1) * Ebig *
            (2 * (L ^ (2*B) / ((q : ℝ) * localization N η))) := by rw [hddef]
  -- the per-q bound
  have hperq : ∀ (mm q : ℕ), 1 ≤ q → (q:ℝ) ≤ (Q:ℝ) →
      ‖∑ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
        ∫ t in {t : ℝ | |t| < L ^ (2 * B) / ((q : ℝ) * localization N η) ∧
            (a : ℝ) / q + t ∈ period (windowLength N η)},
          (rationalWeight q * firstModel N (localization N η) t *
            secondRemainder (localization N η) q a t) *
            phase (-(mm : ℝ) * ((a : ℝ) / q + t))‖ ≤
        2 * (localization N η + 1) * Ebig * L ^ (2*B) / localization N η := by
    intro mm q hq1 hqQ
    refine (norm_sum_le _ _).trans ?_
    have hstep : ∑ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
        ‖∫ t in {t : ℝ | |t| < L ^ (2 * B) / ((q : ℝ) * localization N η) ∧
            (a : ℝ) / q + t ∈ period (windowLength N η)},
          (rationalWeight q * firstModel N (localization N η) t *
            secondRemainder (localization N η) q a t) *
            phase (-(mm : ℝ) * ((a : ℝ) / q + t))‖ ≤
        ∑ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
          ((localization N η + 1) * Ebig *
            (2 * (L ^ (2*B) / ((q : ℝ) * localization N η)))) := by
      apply Finset.sum_le_sum
      intro a ha
      exact hpera mm q a hq1 (Finset.mem_filter.mp ha).2 hqQ
    refine hstep.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hqpos : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq1
    have hcard : (((Icc 1 q).filter (fun a => Nat.Coprime a q)).card : ℝ) ≤ (q:ℝ) := by
      have h1 := Finset.card_filter_le (Icc 1 q) (fun a => Nat.Coprime a q)
      have h2 : (Icc 1 q).card = q := by rw [Nat.card_Icc]; omega
      calc (((Icc 1 q).filter (fun a => Nat.Coprime a q)).card : ℝ)
          ≤ ((Icc 1 q).card : ℝ) := by exact_mod_cast h1
        _ = (q:ℝ) := by rw [h2]
    have hC0 : (0:ℝ) ≤ (localization N η + 1) * Ebig *
        (2 * (L ^ (2*B) / ((q : ℝ) * localization N η))) := by positivity
    have hqne : (q:ℝ) ≠ 0 := ne_of_gt hqpos
    have hYne : localization N η ≠ 0 := ne_of_gt hY0pos
    calc (((Icc 1 q).filter (fun a => Nat.Coprime a q)).card : ℝ) *
          ((localization N η + 1) * Ebig * (2 * (L ^ (2*B) / ((q : ℝ) * localization N η))))
        ≤ (q:ℝ) * ((localization N η + 1) * Ebig *
            (2 * (L ^ (2*B) / ((q : ℝ) * localization N η)))) :=
          mul_le_mul_of_nonneg_right hcard hC0
      _ = 2 * (localization N η + 1) * Ebig * L ^ (2*B) / localization N η := by
          rw [algA ((localization N η + 1) * Ebig) (L ^ (2*B)) (q:ℝ) (localization N η) hqne hYne]
          ring
  -- the outer sum over the rationals
  have htot : ∀ mm : ℕ,
      ‖rationalIntegral N (localization N η) (windowLength N η) (arcExponent η A) mm
        (fun q a t => rationalWeight q * firstModel N (localization N η) t *
          secondRemainder (localization N η) q a t)‖ ≤ Mbig := by
    intro mm
    unfold rationalIntegral
    refine (norm_sum_le _ _).trans ?_
    have hstep : ∑ q ∈ Icc 1 Q,
        ‖∑ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
          ∫ t in {t : ℝ | |t| < L ^ (2 * B) / ((q : ℝ) * localization N η) ∧
              (a : ℝ) / q + t ∈ period (windowLength N η)},
            (rationalWeight q * firstModel N (localization N η) t *
              secondRemainder (localization N η) q a t) *
              phase (-(mm : ℝ) * ((a : ℝ) / q + t))‖ ≤
        ∑ q ∈ Icc 1 Q, (2 * (localization N η + 1) * Ebig * L ^ (2*B) / localization N η) := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
      exact hperq mm q hq1 (by exact_mod_cast hqQ)
    refine hstep.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcardQ : ((Icc 1 Q).card : ℝ) = (Q:ℝ) := by
      rw [Nat.card_Icc]; push_cast; ring
    have hYne : localization N η ≠ 0 := ne_of_gt hY0pos
    have hmain : (Q:ℝ) * (2 * (localization N η + 1) * Ebig * L ^ (2*B) / localization N η) ≤
        4 * (Q:ℝ) * L ^ (2*B) * Ebig := by
      have h2 : 2 * (localization N η + 1) / localization N η ≤ 4 := by
        rw [div_le_iff₀ hY0pos]; linarith
      have h0 : (0:ℝ) ≤ (Q:ℝ) * L ^ (2*B) * Ebig :=
        mul_nonneg (mul_nonneg (by positivity) (Real.rpow_pos_of_pos hL0 _).le) hEbig0
      calc (Q:ℝ) * (2 * (localization N η + 1) * Ebig * L ^ (2*B) / localization N η)
          = (Q:ℝ) * L ^ (2*B) * Ebig * (2 * (localization N η + 1) / localization N η) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]; ring
        _ ≤ (Q:ℝ) * L ^ (2*B) * Ebig * 4 := mul_le_mul_of_nonneg_left h2 h0
        _ = 4 * (Q:ℝ) * L ^ (2*B) * Ebig := by ring
    rw [hcardQ]
    exact hmain
  -- the three terms of the crude bound are each below a third of the target
  have hYA : localization N η = Real.sqrt (localization N η) * Real.sqrt (localization N η) :=
    (Real.mul_self_sqrt (le_of_lt hY0pos)).symm
  have hY0pos' : (0:ℝ) < Real.sqrt (localization N η) := Real.sqrt_pos.mpr hY0pos
  have hY0sq : L ^ (10*B + A + 8) ≤ localization N η := by
    have h2 : L ^ (5*B + A/2 + 4) * L ^ (5*B + A/2 + 4) ≤
        Real.sqrt (localization N η) * Real.sqrt (localization N η) :=
      mul_le_mul hS1 hS1 (by positivity) (by positivity)
    rw [← hYA] at h2
    calc L ^ (10*B + A + 8) = L ^ ((5*B + A/2 + 4) + (5*B + A/2 + 4)) := by congr 1; ring
      _ = L ^ (5*B + A/2 + 4) * L ^ (5*B + A/2 + 4) := Real.rpow_add hL0 _ _
      _ ≤ localization N η := h2
  have hlogL4 : (4:ℝ) ≤ Real.log L := by
    have h := Real.log_le_log (Real.exp_pos 10) hL10
    rw [Real.log_exp] at h
    linarith
  have hBL : B ≤ L ^ (5*B) := by
    have h2 : Real.log L * (5*B) ≥ 20*B := by
      have h7 : 20*B = 5*B*4 := by ring
      rw [h7]
      have h8 : 5*B*4 ≤ 5*B*Real.log L := mul_le_mul_of_nonneg_left hlogL4 (by linarith)
      linarith [h8]
    have h3 : L ^ (5*B) = Real.exp (Real.log L * (5*B)) := Real.rpow_def_of_pos hL0 _
    rw [h3]
    have h4 : Real.exp (20*B) ≤ Real.exp (Real.log L * (5*B)) := Real.exp_le_exp.mpr h2
    have h5 : B ≤ Real.exp (20*B) := by
      have h6 : 20*B + 1 ≤ Real.exp (20*B) := Real.add_one_le_exp _
      linarith
    linarith
  have ht1 : 196 * L ^ (5*B) * Real.sqrt (localization N η) ≤
      (1/3) * (localization N η * L ^ (-(A/2))) := by
    have hs : (0:ℝ) < L ^ (5*B) := Real.rpow_pos_of_pos hL0 _
    have hlow : L ^ (5*B + 4) ≤ Real.sqrt (localization N η) * L ^ (-(A/2)) := by
      have h2 : L ^ (5*B + 4) = L ^ (5*B + A/2 + 4) * L ^ (-(A/2)) := by
        rw [← Real.rpow_add hL0]; congr 1; ring
      rw [h2]
      exact mul_le_mul_of_nonneg_right hS1 (by positivity)
    have h4 : (588:ℝ) ≤ L ^ (4:ℝ) := by
      have h5 : (100:ℝ)^4 ≤ L^4 := pow_le_pow_left₀ (by norm_num) hL100 4
      have h6 : L ^ (4:ℝ) = L^4 := by
        rw [show (4:ℝ) = ((4:ℕ):ℝ) from rfl, Real.rpow_natCast]
      rw [h6]; nlinarith [h5]
    have h3 : (588:ℝ) * L ^ (5*B) ≤ L ^ (5*B + 4) := by
      have h6 : L ^ (5*B + 4) = L ^ (5*B) * L ^ (4:ℝ) := Real.rpow_add hL0 (5*B) 4
      rw [h6]
      calc (588:ℝ) * L ^ (5*B) = L ^ (5*B) * 588 := by ring
        _ ≤ L ^ (5*B) * L ^ (4:ℝ) := mul_le_mul_of_nonneg_left h4 hs.le
    have h8 : (588:ℝ) * L ^ (5*B) ≤ Real.sqrt (localization N η) * L ^ (-(A/2)) :=
      le_trans h3 hlow
    calc 196 * L ^ (5*B) * Real.sqrt (localization N η)
        = (1/3) * Real.sqrt (localization N η) * ((588:ℝ) * L ^ (5*B)) := by ring
      _ ≤ (1/3) * Real.sqrt (localization N η) *
            (Real.sqrt (localization N η) * L ^ (-(A/2))) :=
          mul_le_mul_of_nonneg_left h8 (by positivity)
      _ = (1/3) * (Real.sqrt (localization N η) * Real.sqrt (localization N η) * L ^ (-(A/2))) :=
          algC (Real.sqrt (localization N η)) (L ^ (-(A/2)))
      _ = (1/3) * (localization N η * L ^ (-(A/2))) := by rw [← hYA]
  have ht2 : 28 * L ^ (6*B) * K * localization N η * Edec ≤
      (1/3) * (localization N η * L ^ (-(A/2))) := by
    have h2 : (84:ℝ) * (L ^ (6*B) * (K * Edec)) ≤
        84 * (L ^ (6*B) * L ^ (-(6*B + A/2 + 2))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul_of_nonneg_left hdec (by positivity)
    have h4 : L ^ (6*B) * L ^ (-(6*B + A/2 + 2)) = L ^ (-(A/2 + 2)) := by
      rw [← Real.rpow_add hL0]; congr 1; ring
    rw [h4] at h2
    have h5 : 84 * L ^ (-(A/2 + 2):ℝ) ≤ L ^ (-(A/2)) := by
      have h6 : L ^ (-(A/2)) = L ^ (-(A/2+2)) * L ^ (2:ℝ) := by
        rw [← Real.rpow_add hL0]; congr 1; ring
      rw [h6]
      have h7 : L ^ (2:ℝ) = L^2 := by
        rw [show (2:ℝ) = ((2:ℕ):ℝ) from rfl, Real.rpow_natCast]
      have h8 : (84:ℝ) ≤ L^2 := by nlinarith [hL100]
      have h9 : (0:ℝ) < L ^ (-(A/2+2):ℝ) := Real.rpow_pos_of_pos hL0 _
      rw [h7]
      calc 84 * L ^ (-(A/2+2):ℝ) = L ^ (-(A/2+2):ℝ) * 84 := by ring
        _ ≤ L ^ (-(A/2+2):ℝ) * L^2 := mul_le_mul_of_nonneg_left h8 h9.le
    calc 28 * L ^ (6*B) * K * localization N η * Edec
        = (1/3) * localization N η * (84 * (L ^ (6*B) * (K * Edec))) := by ring
      _ ≤ (1/3) * localization N η * L ^ (-(A/2)) :=
          mul_le_mul_of_nonneg_left (le_trans h2 h5) (by positivity)
      _ = (1/3) * (localization N η * L ^ (-(A/2))) := by ring
  have ht3 : 28 * (B / Real.log 2) * L ^ (5*B+2) ≤
      (1/3) * (localization N η * L ^ (-(A/2))) := by
    have hl2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hprod : L ^ (5*B) * L ^ (5*B) = L ^ (10*B) := by
      rw [← Real.rpow_add hL0]; congr 1; ring
    have h2 : B * L ^ (5*B) ≤ L ^ (10*B) := by
      rw [← hprod]
      exact mul_le_mul_of_nonneg_right hBL (by positivity)
    have h3 : 28 * (B / Real.log 2) * L ^ (5*B+2) ≤ (28 / Real.log 2) * L ^ (10*B+2) := by
      calc 28 * (B / Real.log 2) * L ^ (5*B+2)
          = (28 / Real.log 2) * (B * L ^ (5*B)) * L ^ (2:ℝ) := by
              rw [Real.rpow_add hL0 (5*B) 2]; ring
        _ ≤ (28 / Real.log 2) * L ^ (10*B) * L ^ (2:ℝ) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 28 / Real.log 2 * L ^ (10*B+2) := by
              have hs : L ^ (10*B) * L ^ (2:ℝ) = L ^ (10*B+2) := by
                rw [← Real.rpow_add hL0]
              calc (28 / Real.log 2) * L ^ (10 * B) * L ^ (2:ℝ)
                  = (28 / Real.log 2) * (L ^ (10*B) * L ^ (2:ℝ)) := by ring
                _ = (28 / Real.log 2) * L ^ (10*B+2) := by rw [hs]
    have h8 : L ^ (10*B + A/2 + 8) ≤ localization N η * L ^ (-(A/2)) := by
      have h9 : L ^ (10*B + A + 8) * L ^ (-(A/2)) ≤ localization N η * L ^ (-(A/2)) :=
        mul_le_mul_of_nonneg_right hY0sq (by positivity)
      have h10 : L ^ (10*B + A + 8) * L ^ (-(A/2)) = L ^ (10*B + A/2 + 8) := by
        rw [← Real.rpow_add hL0]; congr 1; ring
      rw [h10] at h9
      exact h9
    have h11 : (28 / Real.log 2) * L ^ (10*B+2) ≤ (1/3) * L ^ (10*B + A/2 + 8) := by
      have h13 : (84 / Real.log 2 : ℝ) ≤ L ^ (A/2 + 6) := by
        have h14 : (122:ℝ) ≤ L ^ (A/2 + 6) := by
          have h15 : (6:ℝ) ≤ A/2 + 6 := by linarith
          have h16 : L ^ (6:ℝ) ≤ L ^ (A/2+6) := Real.rpow_le_rpow_of_exponent_le hL1 h15
          have h18' : (122:ℝ) ≤ L ^ (6:ℝ) := by
            rw [show (6:ℝ) = ((6:ℕ):ℝ) from rfl, Real.rpow_natCast]
            have h5 : (100:ℝ)^6 ≤ L^6 := pow_le_pow_left₀ (by norm_num) hL100 6
            have h7 : (122:ℝ) ≤ (100:ℝ)^6 := by norm_num
            linarith [h5, h7]
          linarith [h16, h18']
        have h19 : (84:ℝ) / Real.log 2 ≤ 122 := by
          rw [div_le_iff₀ hl2]
          nlinarith [Real.log_two_gt_d9]
        linarith [h14, h19]
      calc (28/Real.log 2) * L ^ (10*B+2)
          = (1/3) * L ^ (10*B+2) * (84/Real.log 2) := by ring
        _ ≤ (1/3) * L ^ (10*B+2) * L ^ (A/2+6) :=
            mul_le_mul_of_nonneg_left h13 (by positivity)
        _ = (1/3) * (L ^ (10*B+2) * L ^ (A/2+6)) := by ring
        _ = (1/3) * L ^ (10*B+A/2+8) := by
            rw [← Real.rpow_add hL0]; congr 1; ring
    calc 28 * (B / Real.log 2) * L ^ (5*B+2)
        ≤ (28 / Real.log 2) * L ^ (10*B+2) := h3
      _ ≤ (1/3) * L ^ (10*B + A/2 + 8) := h11
      _ ≤ (1/3) * (localization N η * L ^ (-(A/2))) := by linarith [h8]
  -- combine
  have hA'0 : (0:ℝ) ≤ 7*Real.sqrt (X:ℝ) + (Q:ℝ)*K*(X:ℝ)*Edec + (B*L/Real.log 2)*L := by
    have h1 : (0:ℝ) ≤ 7*Real.sqrt (X:ℝ) := by positivity
    have h2 : (0:ℝ) ≤ (Q:ℝ) * K * (X:ℝ) * Edec :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hK0) (le_of_lt hXpos)) hEdec0
    have h3 : (0:ℝ) ≤ B * L / Real.log 2 * L :=
      mul_nonneg (div_nonneg (by positivity) (Real.log_pos (by norm_num)).le) hL0.le
    linarith
  have hA'0' : (0:ℝ) ≤ 7*Real.sqrt (localization N η) + L^B*K*localization N η*Edec +
      (B*L/Real.log 2)*L := by
    have h1 : (0:ℝ) ≤ 7*Real.sqrt (localization N η) := by positivity
    have h2 : (0:ℝ) ≤ L^B*K*localization N η*Edec :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hK0) (le_of_lt hY0pos)) hEdec0
    have h3 : (0:ℝ) ≤ (B*L/Real.log 2)*L :=
      mul_nonneg (div_nonneg (by positivity) (Real.log_pos (by norm_num)).le) hL0.le
    linarith
  have hA' : Ebig ≤ 7 * L ^ (2*B) * (7*Real.sqrt (localization N η) +
      L^B * K * localization N η * Edec + (B*L/Real.log 2)*L) := by
    have h1 : Real.sqrt (X:ℝ) ≤ Real.sqrt (localization N η) := Real.sqrt_le_sqrt hXle
    have h2 : (Q:ℝ) * K * (X:ℝ) * Edec ≤ L^B * K * localization N η * Edec := by
      have h3 : (Q:ℝ) * K * (X:ℝ) ≤ L^B * K * localization N η := by
        have hLK : (0:ℝ) ≤ L^B := (Real.rpow_pos_of_pos hL0 B).le
        have hX0 : (0:ℝ) ≤ (X:ℝ) := le_of_lt hXpos
        have h4 : (Q:ℝ) * K ≤ L^B * K := mul_le_mul_of_nonneg_right hQL hK0
        have h5 : (Q:ℝ) * K * (X:ℝ) ≤ (L^B * K) * (X:ℝ) :=
          mul_le_mul_of_nonneg_right h4 hX0
        have h6 : (L^B * K) * (X:ℝ) ≤ (L^B * K) * localization N η :=
          mul_le_mul_of_nonneg_left hXle (mul_nonneg hLK hK0)
        linarith [h5, h6]
      exact mul_le_mul_of_nonneg_right h3 hEdec0
    have hsumle : 7*Real.sqrt (X:ℝ) + (Q:ℝ)*K*(X:ℝ)*Edec + (B*L/Real.log 2)*L ≤
        7*Real.sqrt (localization N η) + L^B*K*localization N η*Edec +
          (B*L/Real.log 2)*L := by linarith [h1, h2]
    have hfac7 : (1:ℝ) + 2*π*L^(2*B) ≤ 7 * L^(2*B) := by
      have hpos := Real.rpow_pos_of_pos hL0 (2*B)
      have h2B1 : (1:ℝ) ≤ L ^ (2*B) := Real.one_le_rpow hL1 (by positivity)
      have hpi : 2*Real.pi ≤ 6.3 := by linarith [Real.pi_lt_d2]
      have h1 : 2 * Real.pi * L ^ (2*B) ≤ 6.3 * L ^ (2*B) :=
        mul_le_mul_of_nonneg_right hpi hpos.le
      have h2B2 : (2:ℝ) ≤ L ^ (2*B) := by
        have h4 : L ^ (1:ℝ) ≤ L ^ (2*B) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        have h5 : L ^ (1:ℝ) = L := Real.rpow_one L
        rw [h5] at h4
        linarith [h4, hL100]
      have h7 : (1:ℝ) ≤ 0.7 * L ^ (2*B) := by linarith [h2B2]
      linarith [h1, h7]
    calc Ebig = (7*Real.sqrt (X:ℝ) + (Q:ℝ)*K*(X:ℝ)*Edec + (B*L/Real.log 2)*L) *
          (1 + 2*π*L^(2*B)) := rfl
      _ ≤ (7*Real.sqrt (localization N η) + L^B*K*localization N η*Edec +
            (B*L/Real.log 2)*L) * (7 * L^(2*B)) :=
          mul_le_mul hsumle hfac7 (by positivity) hA'0'
      _ = 7 * L ^ (2*B) * (7*Real.sqrt (localization N η) +
            L^B * K * localization N η * Edec + (B*L/Real.log 2)*L) := by ring
  have hmb : Mbig ≤ 196 * L ^ (5*B) * Real.sqrt (localization N η) +
      28 * L ^ (6*B) * K * localization N η * Edec + 28 * (B/Real.log 2) * L ^ (5*B+2) := by
    have hL5 : L ^ (5*B) = L^B * L ^ (2*B) * L ^ (2*B) := by
      rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]; congr 1; ring
    have hL6 : L ^ (6*B) = L^B * L ^ (5*B) := by
      rw [← Real.rpow_add hL0]; congr 1; ring
    have hL52 : L ^ (5*B+2) = L ^ (5*B) * L * L := by
      rw [show (5*B+2 : ℝ) = (5*B+1) + 1 by ring,
        Real.rpow_add_one hL0.ne' (5*B+1), Real.rpow_add_one hL0.ne' (5*B)]
      try ring
    have h4 : 4 * (Q:ℝ) ≤ 4 * L^B := by linarith [hQL]
    have hstep : 4 * (Q:ℝ) * L ^ (2*B) * Ebig ≤
        4 * (Q:ℝ) * L ^ (2*B) * (7 * L ^ (2*B) * (7*Real.sqrt (localization N η) +
          L^B * K * localization N η * Edec + (B*L/Real.log 2)*L)) :=
      mul_le_mul_of_nonneg_left hA' (by positivity)
    have hstep2 : 4 * (Q:ℝ) * L ^ (2*B) * (7 * L ^ (2*B) * (7*Real.sqrt (localization N η) +
          L^B * K * localization N η * Edec + (B*L/Real.log 2)*L)) ≤
        4 * L^B * L ^ (2*B) * (7 * L ^ (2*B) * (7*Real.sqrt (localization N η) +
          L^B * K * localization N η * Edec + (B*L/Real.log 2)*L)) := by
      have h5 : (0:ℝ) ≤ L ^ (2*B) * (7 * L ^ (2*B) * (7*Real.sqrt (localization N η) +
          L^B * K * localization N η * Edec + (B*L/Real.log 2)*L)) :=
        mul_nonneg (by positivity) (by positivity)
      calc 4 * (Q:ℝ) * L ^ (2*B) * (7 * L ^ (2*B) * (7*Real.sqrt (localization N η) +
            L^B * K * localization N η * Edec + (B*L/Real.log 2)*L))
          = (4 * (Q:ℝ)) * (L ^ (2*B) * (7 * L ^ (2*B) * (7*Real.sqrt (localization N η) +
              L^B * K * localization N η * Edec + (B*L/Real.log 2)*L))) := by ring
        _ ≤ (4 * L^B) * (L ^ (2*B) * (7 * L ^ (2*B) * (7*Real.sqrt (localization N η) +
              L^B * K * localization N η * Edec + (B*L/Real.log 2)*L))) :=
            mul_le_mul_of_nonneg_right h4 h5
        _ = 4 * L^B * L ^ (2*B) * (7 * L ^ (2*B) * (7*Real.sqrt (localization N η) +
              L^B * K * localization N η * Edec + (B*L/Real.log 2)*L)) := by ring
    calc Mbig = 4 * (Q:ℝ) * L ^ (2*B) * Ebig := rfl
      _ ≤ 4 * L^B * L ^ (2*B) * (7 * L ^ (2*B) * (7*Real.sqrt (localization N η) +
            L^B * K * localization N η * Edec + (B*L/Real.log 2)*L)) := le_trans hstep hstep2
      _ = 196 * L ^ (5*B) * Real.sqrt (localization N η) +
            28 * L ^ (6*B) * K * localization N η * Edec + 28 * (B/Real.log 2) * L ^ (5*B+2) := by
          rw [hL52, hL6, hL5]
          ring
  have hM : Mbig ≤ localization N η * L ^ (-(A/2)) := by
    have hsum3 : 196 * L ^ (5*B) * Real.sqrt (localization N η) +
        28 * L ^ (6*B) * K * localization N η * Edec + 28 * (B/Real.log 2) * L ^ (5*B+2) ≤
        (1/3) * (localization N η * L ^ (-(A/2))) + (1/3) * (localization N η * L ^ (-(A/2))) +
          (1/3) * (localization N η * L ^ (-(A/2))) := by linarith [ht1, ht2, ht3]
    calc Mbig ≤ _ := hmb
      _ ≤ _ := hsum3
      _ = localization N η * L ^ (-(A/2)) := by ring
  -- the window is a short interval of even integers
  have hcard : ((window N η).card : ℝ) ≤ 2 * windowLength N η := by
    unfold window
    have h1 : (((Ioc ⌊N⌋₊ ⌊N + windowLength N η⌋₊).filter Even).card : ℝ) ≤
        ((Ioc ⌊N⌋₊ ⌊N + windowLength N η⌋₊).card : ℝ) := by
      exact_mod_cast Finset.card_filter_le (Ioc ⌊N⌋₊ ⌊N + windowLength N η⌋₊) Even
    have h2 : ((Ioc ⌊N⌋₊ ⌊N + windowLength N η⌋₊).card : ℝ) ≤ windowLength N η + 1 := by
      rw [Nat.card_Ioc]
      have hle : ⌊N⌋₊ ≤ ⌊N + windowLength N η⌋₊ := Nat.floor_mono (by linarith [hHpos.le])
      rw [Nat.cast_sub hle]
      have hu : ((⌊N + windowLength N η⌋₊ : ℝ)) ≤ N + windowLength N η :=
        Nat.floor_le (by linarith [hHpos.le])
      have hl : N < (⌊N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one N
      linarith
    linarith
  -- assemble
  have hsumstep : ∑ m ∈ window N η,
      ‖rationalIntegral N (localization N η) (windowLength N η) (arcExponent η A) m
        (fun q a t => rationalWeight q * firstModel N (localization N η) t *
          secondRemainder (localization N η) q a t)‖ ^ 2 ≤ ((window N η).card : ℝ) * Mbig ^ 2 := by
    have h1 : ∀ m ∈ window N η,
        ‖rationalIntegral N (localization N η) (windowLength N η) (arcExponent η A) m
          (fun q a t => rationalWeight q * firstModel N (localization N η) t *
            secondRemainder (localization N η) q a t)‖ ^ 2 ≤ Mbig ^ 2 := by
      intro m _
      have h2 := htot m
      have h3 : (0:ℝ) ≤ ‖rationalIntegral N (localization N η) (windowLength N η)
          (arcExponent η A) m
          (fun q a t => rationalWeight q * firstModel N (localization N η) t *
            secondRemainder (localization N η) q a t)‖ := norm_nonneg _
      exact pow_le_pow_left₀ h3 h2 2
    calc ∑ m ∈ window N η,
        ‖rationalIntegral N (localization N η) (windowLength N η) (arcExponent η A) m
          (fun q a t => rationalWeight q * firstModel N (localization N η) t *
            secondRemainder (localization N η) q a t)‖ ^ 2
        ≤ ∑ _m ∈ window N η, Mbig ^ 2 := Finset.sum_le_sum h1
      _ = ((window N η).card : ℝ) * Mbig ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc ∑ m ∈ window N η,
      ‖rationalIntegral N (localization N η) (windowLength N η) (arcExponent η A) m
        (fun q a t => rationalWeight q * firstModel N (localization N η) t *
          secondRemainder (localization N η) q a t)‖ ^ 2
      ≤ ((window N η).card : ℝ) * Mbig ^ 2 := hsumstep
    _ ≤ (2 * windowLength N η) * Mbig ^ 2 :=
        mul_le_mul_of_nonneg_right hcard (sq_nonneg Mbig)
    _ ≤ (2 * windowLength N η) * (localization N η * L ^ (-(A/2))) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hMbg0 hM 2) (by positivity)
    _ = 2 * windowLength N η * localization N η ^ 2 / Real.log N ^ A := by
        have h1 : (L ^ (-(A/2))) ^ 2 = L ^ (-A) := by
          rw [sq, ← Real.rpow_add hL0]; congr 1; ring
        have h3 : L ^ (-A) = (Real.log N ^ A)⁻¹ := by
          rw [show L = Real.log N from rfl, Real.rpow_neg (Real.log_nonneg hNge1)]
        rw [mul_pow, h1, h3, div_eq_mul_inv]
        ring

/-- LEAF: page 46 displays 9 to 13, the mean square of the term with the
principal model T2 and the S1 remainder, controlled by the short interval
Siegel Walfisz estimate of display 6 for S1.
Class HARD. -/
theorem second_cross_bound :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η A : ℝ, 0 < η → η < η₀ → 0 < A →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∑ m ∈ window N η,
        ‖rationalIntegral N (localization N η) (windowLength N η) (arcExponent η A) m
          (fun q a t => rationalWeight q * secondModel (localization N η) t *
            firstRemainder N (localization N η) q a t)‖ ^ 2 ≤
        C * windowLength N η * localization N η ^ 2 / Real.log N ^ A := by
  refine ⟨1/100, by norm_num, fun η A hη hη1 hA => ?_⟩
  have hB : 0 < arcExponent η A := by
    unfold arcExponent
    positivity
  have hmajor := major_arc (4 * arcExponent η A) (by positivity)
  have hshort : ∃ R N₁ : ℝ, 0 ≤ R ∧ ∀ N : ℝ, N₁ ≤ N →
      ∀ q ∈ Icc 1 ⌊Real.log N ^ arcExponent η A⌋₊,
      ∀ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
      ∀ t : ℝ,
        |t| < Real.log N ^ (2 * arcExponent η A) / ((q : ℝ) * localization N η) →
        (a : ℝ) / q + t ∈ period (windowLength N η) →
        ‖firstRemainder N (localization N η) q a t‖ ≤
          R * localization N η * Real.log N ^ (-3 * arcExponent η A - A / 2) := by
    set_option maxHeartbeats 100000 in
      exact?
  obtain ⟨R, N₁, hR, hshort⟩ := hshort
  refine ⟨8 * R ^ 2, max N₁ (Real.exp 1), fun N hN => ?_⟩
  have hNe : Real.exp 1 ≤ N := (le_max_right _ _).trans hN
  have hN1 : 1 ≤ N := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hNe
  have hL : 0 < Real.log N := by
    have hl := Real.log_le_log (Real.exp_pos 1) hNe
    rw [Real.log_exp] at hl
    linarith
  exact second_cross_of_pointwise_task10743 N η A R hN1 hL hη hR
    (hshort N ((le_max_left _ _).trans hN))

/-- The `S1` short sum has at most `Y + 1` terms, each of size at most `log N`. -/
private lemma firstSum_norm_le_aux {N Y : ℝ} (hN : 0 ≤ N) (hY : 0 ≤ Y)
    (hlog : 0 ≤ Real.log N) (α : ℝ) :
    ‖firstSum N Y α‖ ≤ (Y + 1) * Real.log N := by
  unfold firstSum
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ h ∈ Ioc ⌊N - Y⌋₊ ⌊N⌋₊, ‖((ArithmeticFunction.vonMangoldt h : ℝ) : ℂ) * phase (h * α)‖ ≤ Real.log N := by
    intro h hh
    have hle : (h : ℝ) ≤ N := by
      have h2 := (Finset.mem_Ioc.mp hh).2
      exact le_trans (by exact_mod_cast h2) (Nat.floor_le hN)
    have hLam : ‖((ArithmeticFunction.vonMangoldt h : ℝ) : ℂ)‖ =
        ArithmeticFunction.vonMangoldt h := by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    rw [norm_mul, hLam, norm_phase', mul_one]
    refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
    rcases Nat.eq_zero_or_pos h with h0 | hpos
    · subst h0
      simpa using hlog
    · have h1 : (1:ℝ) ≤ (h:ℝ) := by exact_mod_cast hpos
      exact Real.log_le_log (by linarith) hle
  calc ∑ h ∈ Ioc ⌊N - Y⌋₊ ⌊N⌋₊, ‖((ArithmeticFunction.vonMangoldt h : ℝ) : ℂ) * phase (h * α)‖
      ≤ ∑ _h ∈ Ioc ⌊N - Y⌋₊ ⌊N⌋₊, Real.log N := Finset.sum_le_sum hterm
    _ = ((Ioc ⌊N - Y⌋₊ ⌊N⌋₊).card : ℝ) * Real.log N := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Y + 1) * Real.log N := by
        have hcard : ((Ioc ⌊N - Y⌋₊ ⌊N⌋₊).card : ℝ) ≤ Y + 1 := by
          by_cases hba : ⌊N - Y⌋₊ ≤ ⌊N⌋₊
          · rw [Nat.card_Ioc, Nat.cast_sub hba]
            have hu : ((⌊N⌋₊ : ℝ)) ≤ N := Nat.floor_le hN
            have hl : N - Y - 1 < ((⌊N - Y⌋₊ : ℝ)) := by
              have h3 := Nat.lt_floor_add_one (N - Y)
              linarith
            linarith
          · have hemp : Ioc ⌊N - Y⌋₊ ⌊N⌋₊ = ∅ :=
              Finset.Ioc_eq_empty_of_le (by omega)
            rw [hemp, Finset.card_empty, Nat.cast_zero]
            linarith
        exact mul_le_mul_of_nonneg_right hcard hlog

/-- The `S1` short interval remainder is bounded trivially by twice the length. -/
private lemma firstRemainder_norm_le_aux {N Y : ℝ} (hN : 0 ≤ N) (hY : 0 ≤ Y)
    (hL1 : 1 ≤ Real.log N) {q : ℕ} (hq : 1 ≤ q) (a : ℕ) (t : ℝ) :
    ‖firstRemainder N Y q a t‖ ≤ 2 * (Y + 1) * Real.log N := by
  have h1 : ‖firstSum N Y ((a : ℝ) / q + t)‖ ≤ (Y + 1) * Real.log N :=
    firstSum_norm_le_aux hN hY (by linarith) _
  have h2 : ‖rationalWeight q‖ ≤ 1 := norm_rationalWeight_le_one' q hq
  have h3 : ‖firstModel N Y t‖ ≤ Y + 1 := firstModel_norm_le' hN hY t
  have h4 : ‖rationalWeight q * firstModel N Y t‖ ≤ Y + 1 := by
    rw [norm_mul]
    calc ‖rationalWeight q‖ * ‖firstModel N Y t‖ ≤ 1 * (Y + 1) :=
          mul_le_mul h2 h3 (norm_nonneg _) zero_le_one
      _ = Y + 1 := by ring
  unfold firstRemainder
  refine (norm_sub_le _ _).trans ?_
  nlinarith [h1, h4, hL1, hY]

example :
    ∑ m ∈ window (Real.exp 1) (1/1000),
      ‖rationalIntegral (Real.exp 1) (localization (Real.exp 1) (1/1000))
        (windowLength (Real.exp 1) (1/1000)) (arcExponent (1/1000) 1) m
        (fun q a t => rationalWeight q *
          secondModel (localization (Real.exp 1) (1/1000)) t *
          firstRemainder (Real.exp 1) (localization (Real.exp 1) (1/1000)) q a t)‖ ^ 2 ≤
      (8 * (4 : ℝ)^2) * windowLength (Real.exp 1) (1/1000) *
        localization (Real.exp 1) (1/1000) ^ 2 / Real.log (Real.exp 1) ^ (1 : ℝ) := by
  have hN : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hL : 0 < Real.log (Real.exp 1) := by rw [Real.log_exp]; norm_num
  have hY : 1 ≤ localization (Real.exp 1) (1/1000) := by
    unfold localization
    exact Real.one_le_rpow hN (by norm_num)
  apply second_cross_of_pointwise_task10743 _ _ _ _ hN hL (by norm_num) (by norm_num)
  intro q hq a ha t _ _
  have hb := firstRemainder_norm_le_aux
    (N := Real.exp 1) (Y := localization (Real.exp 1) (1/1000))
    (by positivity) (by linarith) (by rw [Real.log_exp]; norm_num)
    (Finset.mem_Icc.mp hq).1 a t
  simp only [Real.log_exp, Real.one_rpow, mul_one] at hb ⊢
  linarith

/-- LEAF: page 46 displays 9 to 13, the mean square of the product of the
S1 remainder and the S2 remainder, controlled by both Siegel Walfisz estimates.
Class HARD. -/
theorem double_remainder_bound :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η A : ℝ, 0 < η → η < η₀ → 0 < A →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∑ m ∈ window N η,
        ‖rationalIntegral N (localization N η) (windowLength N η) (arcExponent η A) m
          (fun q a t => firstRemainder N (localization N η) q a t *
            secondRemainder (localization N η) q a t)‖ ^ 2 ≤
        C * windowLength N η * localization N η ^ 2 / Real.log N ^ A := by
  refine ⟨1/100, by norm_num, fun η A hη hη1 hA => ?_⟩
  set B := arcExponent η A with hBdef
  have hB0 : 0 < B := by rw [hBdef]; unfold arcExponent; positivity
  have hB1 : (1:ℝ) ≤ B := by
    rw [hBdef]; unfold arcExponent
    have h1 : (3:ℝ) / η ≥ 300 := by
      rw [ge_iff_le, le_div_iff₀ hη]
      nlinarith [hη1]
    have h2 : (2*A + 25 : ℝ) ≥ 25 := by linarith
    nlinarith [h1, h2, hη]
  have hyexp0 : (0:ℝ) < 7/12 + η := by linarith
  have hyexp1 : 7/12 + η ≤ 1 := by linarith
  obtain ⟨c, hc, K, hK0, hmaj0⟩ := major_arc (4*B) (by positivity)
  obtain ⟨N1, hN1⟩ := log_pow_le_rpow (5*B + A/2 + 4) ((7/12+η)/2)
    (by positivity) (by positivity)
  obtain ⟨N2, hN2⟩ := exp_decay_le_rpow (c/4) K (6*B + A/2 + 2) (by positivity) hK0
  refine ⟨2, max (max N1 N2) (Real.exp (Real.exp 10)), fun N hN => ?_⟩
  have h12 : max N1 N2 ≤ N := (le_max_left _ _).trans hN
  have hNA : N1 ≤ N := (le_max_left _ _).trans h12
  have hNB : N2 ≤ N := (le_max_right _ _).trans h12
  have hNC : Real.exp (Real.exp 10) ≤ N := (le_max_right _ _).trans hN
  have hexp1 : (1:ℝ) ≤ Real.exp (Real.exp 10) := Real.one_le_exp (by positivity)
  have hNge1 : (1:ℝ) ≤ N := hexp1.trans hNC
  have hNpos : (0:ℝ) < N := lt_of_lt_of_le one_pos hNge1
  set L := Real.log N with hLdef
  have hL10 : Real.exp 10 ≤ L := by
    have h := Real.log_le_log (Real.exp_pos _) hNC
    rwa [Real.log_exp] at h
  have hL1 : (1:ℝ) ≤ L := by have := Real.one_le_exp (by norm_num : (0:ℝ) ≤ 10); linarith
  have hL4 : (4:ℝ) ≤ L := by
    have h : (4:ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp 10]
    linarith
  have hL0 : (0:ℝ) < L := by linarith
  have he27 : (2.7:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp_pow : (Real.exp 1)^(10:ℕ) = Real.exp 10 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hexp10big : (10000:ℝ) ≤ Real.exp 10 := by
    rw [← hexp_pow]
    calc (10000:ℝ) ≤ (2.7:ℝ)^(10:ℕ) := by norm_num
      _ ≤ (Real.exp 1)^(10:ℕ) := pow_le_pow_left₀ (by norm_num) he27 10
  have hL100 : (100:ℝ) ≤ L := by linarith
  have hN1e4 : (10000:ℝ) ≤ N := by
    have h1 : (10:ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp 10]
    have h2 : Real.exp 10 ≤ Real.exp (Real.exp 10) := Real.exp_le_exp.mpr h1
    linarith
  -- localization, window length, and the integer `X`
  have hY0pos : (0:ℝ) < localization N η := Real.rpow_pos_of_pos hNpos _
  have hHpos : (0:ℝ) < windowLength N η := Real.rpow_pos_of_pos hNpos _
  have hY01 : (1:ℝ) ≤ localization N η := Real.one_le_rpow hNge1 hyexp0.le
  have hH1 : (1:ℝ) ≤ windowLength N η := by
    unfold windowLength
    apply Real.one_le_rpow hNge1
    show (0:ℝ) ≤ lengthExponent η
    unfold lengthExponent
    have h1 : (0:ℝ) < 7/12 + η := by linarith
    have h2 : (0:ℝ) < 1/3 + η := by linarith
    exact (mul_pos h1 h2).le
  have hY0leN : localization N η ≤ N := by
    have h := Real.rpow_le_rpow_of_exponent_le hNge1 hyexp1
    rwa [Real.rpow_one] at h
  have hlogY : Real.log (localization N η) = (7/12 + η) * L := by
    unfold localization
    rw [Real.log_rpow hNpos]
  have hY0big : (100:ℝ) ≤ localization N η := by
    have hN1e4' : ((10:ℝ)^(4:ℕ)) ≤ N := by
      have h2 : (10:ℝ)^(4:ℕ) = 10000 := by norm_num
      rw [h2]; exact hN1e4
    have hstep : ((10:ℝ)^(4:ℕ)) ^ ((7:ℝ)/12) ≤ N ^ ((7:ℝ)/12) :=
      Real.rpow_le_rpow (by positivity) hN1e4' (by norm_num)
    have hval : ((10:ℝ)^(4:ℕ)) ^ ((7:ℝ)/12) = (10:ℝ)^((4:ℝ)*(7/12)) := by
      rw [← Real.rpow_natCast (10:ℝ) 4, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 10)]
      norm_num
    have hge : (100:ℝ) ≤ (10:ℝ)^((4:ℝ)*(7/12)) := by
      have h43 : ((4:ℝ)*(7/12)) = 7/3 := by norm_num
      rw [h43]
      calc (100:ℝ) = (10:ℝ)^(2:ℝ) := by
            rw [show (2:ℝ) = ((2:ℕ):ℝ) from rfl, Real.rpow_natCast]; norm_num
        _ ≤ (10:ℝ)^(7/3:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h8 : N ^ ((7:ℝ)/12) ≤ localization N η := by
      unfold localization
      exact Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)
    rw [hval] at hstep
    linarith [hstep, hge, h8]
  let X : ℕ := ⌊localization N η⌋₊
  have hXle : (X : ℝ) ≤ localization N η := Nat.floor_le (le_of_lt hY0pos)
  have hXgt : localization N η - 1 < (X : ℝ) := by
    have := Nat.lt_floor_add_one (localization N η)
    linarith
  have hXpos : (0:ℝ) < (X : ℝ) := by linarith [hY0big]
  have hexp4 : Real.exp 4 ≤ 55 := by
    have h1 : Real.exp 4 = (Real.exp 1)^(4:ℕ) := by rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
    have h3 : (Real.exp 1)^(4:ℕ) ≤ (2.7182818286:ℝ)^(4:ℕ) :=
      pow_le_pow_left₀ (Real.exp_pos 1).le h2 4
    rw [h1]; nlinarith [h3]
  have hXgte : Real.exp 4 ≤ (X : ℝ) := by linarith [hexp4, hXgt, hY0big]
  have hlogX : L/8 ≤ Real.log (X:ℝ) := by
    have hXge : (localization N η)/2 ≤ (X:ℝ) := by linarith [hXle, hXgt, hY0big]
    have h1 : Real.log ((localization N η)/2) ≤ Real.log (X:ℝ) :=
      Real.log_le_log (by linarith) hXge
    rw [Real.log_div (ne_of_gt hY0pos) (by norm_num : (2:ℝ) ≠ 0), hlogY] at h1
    have h2 : Real.log 2 ≤ (11/24 + η) * L := by
      have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      nlinarith [hL100, hη]
    nlinarith [h1, h2]
  have hlogXle : Real.log (X:ℝ) ≤ L := by
    have h1 : (X : ℝ) ≤ N := le_trans hXle hY0leN
    have := Real.log_le_log hXpos h1
    exact this
  -- the analytic smallness inputs
  have hS1 : L ^ (5*B + A/2 + 4) ≤ Real.sqrt (localization N η) := by
    have h := hN1 N hNA
    have h2 : Real.sqrt (localization N η) = N ^ ((7/12+η)/2) := by
      unfold localization
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
      congr 1
      ring
    rw [h2, hLdef]
    exact h
  have hdec : K * Real.exp (-c * Real.sqrt (Real.log (X:ℝ) / 2)) ≤
      L ^ (-(6*B + A/2 + 2)) := by
    have h := hN2 N hNB
    have h8 : Real.sqrt (Real.log N / 16) = Real.sqrt (Real.log N)/4 := by
      rw [show (Real.log N / 16) = Real.log N / 4^2 by norm_num,
        Real.sqrt_div' (Real.log N) (by norm_num)]
      norm_num
    have h5 : Real.exp (-(c/4) * Real.sqrt (Real.log N)) =
        Real.exp (-c * Real.sqrt (Real.log N / 16)) := by
      rw [h8]; ring_nf
    rw [h5] at h
    refine (mul_le_mul_of_nonneg_left ?_ hK0).trans h
    apply Real.exp_le_exp.mpr
    have h2 : Real.log N / 16 ≤ Real.log (X:ℝ) / 2 := by linarith [hlogX]
    have h3 := Real.sqrt_le_sqrt h2
    nlinarith [h3, hc]
  -- the two integer bounds
  set Q : ℕ := ⌊L ^ B⌋₊ with hQdef
  have hQL : (Q : ℝ) ≤ L ^ B := Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hL0 B))
  have hQB0 : (0:ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
  let Edec : ℝ := Real.exp (-c * Real.sqrt (Real.log (X:ℝ) / 2))
  have hEdec0 : (0:ℝ) ≤ Edec := (Real.exp_pos _).le
  let Ebig : ℝ := (7*Real.sqrt (X:ℝ) + (Q:ℝ)*K*(X:ℝ)*Edec + (B*L/Real.log 2)*L) *
    (1 + 2*π*L ^ (2*B))
  have hEbig0 : (0:ℝ) ≤ Ebig := by
    have h1 : (0:ℝ) ≤ 7*Real.sqrt (X:ℝ) := by positivity
    have h2 : (0:ℝ) ≤ (Q:ℝ)*K*(X:ℝ)*Edec := by positivity
    have h3 : (0:ℝ) ≤ (B*L/Real.log 2)*L := by positivity
    have h4 : (0:ℝ) ≤ 1 + 2*π*L ^ (2*B) := by positivity
    exact mul_nonneg (by linarith) h4
  let Mbig : ℝ := 8 * L ^ (3*B+1) * Ebig
  have hMbg0 : (0:ℝ) ≤ Mbig := by
    have h1 : (0:ℝ) ≤ 8 * L ^ (3*B+1) := by positivity
    exact mul_nonneg h1 hEbig0
  -- density: the major arc hypotheses from `q <= Q`
  have hdens : ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ L ^ B → (q:ℝ) ≤ Real.log (X:ℝ) ^ (4*B) ∧
      Real.log q ≤ B * L := by
    intro q hq1 hqQ
    constructor
    · have h2 : (L/8) ^ (4*B) ≤ (Real.log (X:ℝ)) ^ (4*B) :=
        Real.rpow_le_rpow (by positivity) hlogX (by positivity)
      have h3 : (8:ℝ) ^ (4*B) ≤ L ^ (3*B) := by
        have h4 : (8:ℝ) ^ (4*B) = ((8:ℝ)^(4:ℝ))^B := by
          rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 8)]
        rw [h4]
        have h5 : (8:ℝ)^(4:ℝ) = 4096 := by
          rw [show (4:ℝ) = ((4:ℕ):ℝ) from rfl, Real.rpow_natCast]; norm_num
        rw [h5]
        have h6 : (4096:ℝ) ≤ L := by nlinarith
        calc (4096:ℝ) ^ B ≤ L ^ B := Real.rpow_le_rpow (by norm_num) h6 hB0.le
          _ ≤ L ^ (3*B) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have h7 : L ^ B ≤ (L/8) ^ (4*B) := by
        rw [Real.div_rpow hL0.le (by norm_num : (0:ℝ) ≤ 8)]
        rw [le_div_iff₀ (by positivity)]
        calc L ^ B * (8:ℝ) ^ (4*B) ≤ L ^ B * L ^ (3*B) := by
              apply mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = L ^ (4*B) := by
              rw [← Real.rpow_add hL0]; congr 1; ring
      exact le_trans (le_trans hqQ h7) h2
    · have hq0 : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq1
      have h1 : Real.log q ≤ Real.log (L ^ B) := Real.log_le_log hq0 hqQ
      have h2 : Real.log (L ^ B) = B * Real.log L := Real.log_rpow hL0 B
      have h3 : Real.log L ≤ L := by have := Real.log_le_sub_one_of_pos hL0; linarith
      have h4 : B * Real.log L ≤ B * L := mul_le_mul_of_nonneg_left h3 hB0.le
      linarith [h1, h2, h4]
  -- the second remainder at the arc, uniformly in the outer variable
  have hsec_all : ∀ (q a : ℕ) (t : ℝ), 1 ≤ q → Nat.Coprime a q → (q:ℝ) ≤ (Q:ℝ) →
      |t| < L ^ (2*B) / ((q:ℝ) * localization N η) →
      ‖secondRemainder (localization N η) q a t‖ ≤ Ebig := by
    intro q a t hq1 hcop hqQ ht
    have hqL : (q:ℝ) ≤ L ^ B := le_trans hqQ hQL
    obtain ⟨hq4B, hlogq⟩ := hdens q hq1 hqL
    have hq1' : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq1
    have hqpos : (0:ℝ) < (q:ℝ) := by linarith
    have hmaj := hmaj0 X hXgte q hq1 hq4B ((a:ℤ)) (by exact hcop.isCoprime) t
    have hrem := secondRemainder_le' (X := X) (Y := localization N η)
      (q := q) (a := a) (t := t) rfl hmaj
    have htX : |t| * (X:ℝ) ≤ L ^ (2*B) := by
      have hden : (0:ℝ) < (q:ℝ) * localization N η := by positivity
      have h3 : |t| * ((q:ℝ) * localization N η) < L ^ (2*B) := by
        have h := (lt_div_iff₀ hden).mp ht
        linarith [h]
      have h4 : |t| * localization N η ≤ |t| * ((q:ℝ) * localization N η) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg t)
        nlinarith [hqpos, hY0pos]
      have h5 : |t| * (X:ℝ) ≤ |t| * localization N η :=
        mul_le_mul_of_nonneg_left hXle (abs_nonneg t)
      linarith
    have hfac : 1 + 2 * π * |t| * (X:ℝ) ≤ 1 + 2 * π * L ^ (2*B) := by
      have hpi : (0:ℝ) ≤ Real.pi := Real.pi_pos.le
      have hpos : (0:ℝ) < L ^ (2*B) := Real.rpow_pos_of_pos hL0 _
      nlinarith [htX, hpi, hpos, abs_nonneg t]
    have hnnA : (0:ℝ) ≤ 7 * Real.sqrt (X:ℝ) + (Q:ℝ) * K * (X:ℝ) * Edec +
        B * L / Real.log 2 * L := by
      have h1 : (0:ℝ) ≤ 7 * Real.sqrt (X:ℝ) := by positivity
      have h2 : (0:ℝ) ≤ (Q:ℝ) * K * (X:ℝ) * Edec :=
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hK0) (le_of_lt hXpos)) hEdec0
      have h3 : (0:ℝ) ≤ B * L / Real.log 2 * L :=
        mul_nonneg (div_nonneg (by positivity) (Real.log_pos (by norm_num)).le) hL0.le
      linarith
    have hsec : ‖secondRemainder (localization N η) q a t‖ ≤
        (7 * Real.sqrt (X:ℝ) + (Q:ℝ) * K * (X:ℝ) * Edec +
          B * L / Real.log 2 * L) * (1 + 2 * π * L ^ (2*B)) := by
      refine hrem.trans ?_
      have hsum1 : 7 * Real.sqrt (X:ℝ) + (q:ℝ) * K * (X:ℝ) * Edec +
          Real.log q / Real.log 2 * Real.log (X:ℝ) ≤
          7 * Real.sqrt (X:ℝ) + (Q:ℝ) * K * (X:ℝ) * Edec + B * L / Real.log 2 * L := by
        have hb2 : (q:ℝ) * K * (X:ℝ) ≤ (Q:ℝ) * K * (X:ℝ) := by
          have h0 : (0:ℝ) ≤ K * (X:ℝ) := mul_nonneg hK0 (le_of_lt hXpos)
          calc (q:ℝ) * K * (X:ℝ) = (q:ℝ) * (K * (X:ℝ)) := by ring
            _ ≤ (Q:ℝ) * (K * (X:ℝ)) := mul_le_mul_of_nonneg_right hqQ h0
            _ = (Q:ℝ) * K * (X:ℝ) := by ring
        have hb2' := mul_le_mul_of_nonneg_right hb2 hEdec0
        have hb3 : Real.log q / Real.log 2 * Real.log (X:ℝ) ≤ B * L / Real.log 2 * L := by
          have hl2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
          have h3 : Real.log q / Real.log 2 ≤ B * L / Real.log 2 :=
            div_le_div_of_nonneg_right hlogq hl2.le
          have h4 : (0:ℝ) ≤ B * L / Real.log 2 :=
            div_nonneg (by positivity) hl2.le
          exact mul_le_mul h3 hlogXle (Real.log_nonneg (by linarith : (1:ℝ) ≤ (X:ℝ))) h4
        linarith [hb2', hb3]
      have hnn : (0:ℝ) ≤ 7 * Real.sqrt (X:ℝ) + (q:ℝ) * K * (X:ℝ) * Edec +
          Real.log q / Real.log 2 * Real.log (X:ℝ) := by
        have h1 : (0:ℝ) ≤ 7 * Real.sqrt (X:ℝ) := by positivity
        have h2 : (0:ℝ) ≤ (q:ℝ) * K * (X:ℝ) * Edec :=
          mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hK0) (le_of_lt hXpos)) hEdec0
        have h3 : (0:ℝ) ≤ Real.log q / Real.log 2 * Real.log (X:ℝ) :=
          mul_nonneg (div_nonneg (by positivity) (Real.log_pos (by norm_num)).le)
            (Real.log_nonneg (by linarith : (1:ℝ) ≤ (X:ℝ)))
        linarith
      exact mul_le_mul hsum1 hfac (by positivity) hnnA
    have hEbig_eq : Ebig = (7 * Real.sqrt (X:ℝ) + (Q:ℝ) * K * (X:ℝ) * Edec +
        B * L / Real.log 2 * L) * (1 + 2 * π * L ^ (2*B)) := rfl
    rw [hEbig_eq]
    exact hsec
  -- the trivial bound on the first remainder
  have hftr : ∀ (q a : ℕ) (t : ℝ), 1 ≤ q →
      ‖firstRemainder N (localization N η) q a t‖ ≤ 2 * (localization N η + 1) * L := by
    intro q a t hq1
    have h := firstRemainder_norm_le_aux (N := N) (Y := localization N η)
      (le_of_lt hNpos) (le_of_lt hY0pos) (by rw [← hLdef]; exact hL1) hq1 a t
    rwa [← hLdef] at h
  -- the pointwise bound on the integrand
  have hpt : ∀ (q a : ℕ) (t : ℝ) (mm : ℕ), 1 ≤ q → Nat.Coprime a q → (q:ℝ) ≤ (Q:ℝ) →
      |t| < L ^ (2*B) / ((q:ℝ) * localization N η) →
      ‖(firstRemainder N (localization N η) q a t *
        secondRemainder (localization N η) q a t) *
        phase (-(mm:ℝ) * ((a:ℝ)/q + t))‖ ≤
      (2 * (localization N η + 1) * L) * Ebig := by
    intro q a t mm hq1 hcop hqQ ht
    have h1 : ‖firstRemainder N (localization N η) q a t‖ ≤ 2 * (localization N η + 1) * L :=
      hftr q a t hq1
    have h3 : ‖secondRemainder (localization N η) q a t‖ ≤ Ebig :=
      hsec_all q a t hq1 hcop hqQ ht
    have h0 : (0:ℝ) ≤ 2 * (localization N η + 1) * L := by positivity
    rw [norm_mul, norm_mul, norm_phase', mul_one]
    exact mul_le_mul h1 h3 (norm_nonneg _) h0
  -- the per-(q,a) integral bound
  have hpera : ∀ (mm q a : ℕ), 1 ≤ q → Nat.Coprime a q → (q:ℝ) ≤ (Q:ℝ) →
      ‖∫ t in {t : ℝ | |t| < L ^ (2 * B) / ((q : ℝ) * localization N η) ∧
          (a : ℝ) / q + t ∈ period (windowLength N η)},
        (firstRemainder N (localization N η) q a t *
          secondRemainder (localization N η) q a t) *
          phase (-(mm : ℝ) * ((a : ℝ) / q + t))‖ ≤
      (2 * (localization N η + 1) * L) * Ebig *
        (2 * (L ^ (2*B) / ((q : ℝ) * localization N η))) := by
    intro mm q a hq1 hcop hqQ
    set d : ℝ := L ^ (2*B) / ((q : ℝ) * localization N η) with hddef
    have hd0 : (0:ℝ) ≤ d := by rw [hddef]; positivity
    have hdpos : (0:ℝ) < d := by
      rw [hddef]
      apply div_pos (Real.rpow_pos_of_pos hL0 _)
      have : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq1
      positivity
    have hsub : {t : ℝ | |t| < d ∧ (a : ℝ) / q + t ∈ period (windowLength N η)} ⊆
        Set.Ioo (-d) d := by
      intro t ht
      obtain ⟨h1, -⟩ := ht
      have h1' := abs_lt.mp h1
      exact ⟨by linarith [h1'.1], h1'.2⟩
    have hmeas : volume.real {t : ℝ | |t| < d ∧
        (a : ℝ) / q + t ∈ period (windowLength N η)} ≤ 2 * d := by
      have h2 : volume.real (Set.Ioo (-d) d) = 2 * d := by
        rw [MeasureTheory.measureReal_def, Real.volume_Ioo]
        rw [ENNReal.toReal_ofReal (by linarith : (0:ℝ) ≤ d - -d)]
        ring
      calc volume.real {t : ℝ | |t| < d ∧ (a : ℝ) / q + t ∈ period (windowLength N η)}
          ≤ volume.real (Set.Ioo (-d) d) := measureReal_mono hsub (by simp)
        _ = 2 * d := h2
    have hint := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := volume)
      (s := {t : ℝ | |t| < d ∧ (a : ℝ) / q + t ∈ period (windowLength N η)})
      (f := fun t => (firstRemainder N (localization N η) q a t *
          secondRemainder (localization N η) q a t) *
          phase (-(mm : ℝ) * ((a : ℝ) / q + t)))
      (C := (2 * (localization N η + 1) * L) * Ebig)
      (by
        have hb : volume {t : ℝ | |t| < d ∧ (a : ℝ) / q + t ∈ period (windowLength N η)} ≤
            volume (Set.Ioo (-d) d) := measure_mono hsub
        rw [Real.volume_Ioo] at hb
        exact lt_of_le_of_lt hb ENNReal.ofReal_lt_top)
      (fun t ht => hpt q a t mm hq1 hcop hqQ ht.1)
    have hint0 : (0:ℝ) ≤ (2 * (localization N η + 1) * L) * Ebig := by positivity
    calc ‖∫ t in {t : ℝ | |t| < d ∧ (a : ℝ) / q + t ∈ period (windowLength N η)},
          (firstRemainder N (localization N η) q a t *
            secondRemainder (localization N η) q a t) *
            phase (-(mm : ℝ) * ((a : ℝ) / q + t))‖
        ≤ ((2 * (localization N η + 1) * L) * Ebig) *
            volume.real {t : ℝ | |t| < d ∧ (a : ℝ) / q + t ∈ period (windowLength N η)} :=
          hint
      _ ≤ ((2 * (localization N η + 1) * L) * Ebig) * (2 * d) :=
          mul_le_mul_of_nonneg_left hmeas hint0
      _ = (2 * (localization N η + 1) * L) * Ebig *
            (2 * (L ^ (2*B) / ((q : ℝ) * localization N η))) := by rw [hddef]
  -- the per-q bound
  have hperq : ∀ (mm q : ℕ), 1 ≤ q → (q:ℝ) ≤ (Q:ℝ) →
      ‖∑ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
        ∫ t in {t : ℝ | |t| < L ^ (2 * B) / ((q : ℝ) * localization N η) ∧
            (a : ℝ) / q + t ∈ period (windowLength N η)},
          (firstRemainder N (localization N η) q a t *
            secondRemainder (localization N η) q a t) *
            phase (-(mm : ℝ) * ((a : ℝ) / q + t))‖ ≤
        8 * L ^ (2*B+1) * Ebig := by
    intro mm q hq1 hqQ
    refine (norm_sum_le _ _).trans ?_
    have hstep : ∑ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
        ‖∫ t in {t : ℝ | |t| < L ^ (2 * B) / ((q : ℝ) * localization N η) ∧
            (a : ℝ) / q + t ∈ period (windowLength N η)},
          (firstRemainder N (localization N η) q a t *
            secondRemainder (localization N η) q a t) *
            phase (-(mm : ℝ) * ((a : ℝ) / q + t))‖ ≤
        ∑ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
          ((2 * (localization N η + 1) * L) * Ebig *
            (2 * (L ^ (2*B) / ((q : ℝ) * localization N η)))) := by
      apply Finset.sum_le_sum
      intro a ha
      exact hpera mm q a hq1 (Finset.mem_filter.mp ha).2 hqQ
    refine hstep.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hqpos : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq1
    have hcard : (((Icc 1 q).filter (fun a => Nat.Coprime a q)).card : ℝ) ≤ (q:ℝ) := by
      have h1 := Finset.card_filter_le (Icc 1 q) (fun a => Nat.Coprime a q)
      have h2 : (Icc 1 q).card = q := by rw [Nat.card_Icc]; omega
      calc (((Icc 1 q).filter (fun a => Nat.Coprime a q)).card : ℝ)
          ≤ ((Icc 1 q).card : ℝ) := by exact_mod_cast h1
        _ = (q:ℝ) := by rw [h2]
    have hC0 : (0:ℝ) ≤ (2 * (localization N η + 1) * L) * Ebig *
        (2 * (L ^ (2*B) / ((q : ℝ) * localization N η))) := by positivity
    have hqne : (q:ℝ) ≠ 0 := ne_of_gt hqpos
    have hYne : localization N η ≠ 0 := ne_of_gt hY0pos
    have hY2 : (localization N η + 1) / localization N η ≤ 2 := by
      rw [div_le_iff₀ hY0pos]
      linarith
    calc (((Icc 1 q).filter (fun a => Nat.Coprime a q)).card : ℝ) *
          ((2 * (localization N η + 1) * L) * Ebig *
            (2 * (L ^ (2*B) / ((q : ℝ) * localization N η))))
        ≤ (q:ℝ) * ((2 * (localization N η + 1) * L) * Ebig *
            (2 * (L ^ (2*B) / ((q : ℝ) * localization N η)))) :=
          mul_le_mul_of_nonneg_right hcard hC0
      _ = 4 * (L ^ (2*B) * L * Ebig) * ((localization N η + 1) / localization N η) := by
          field_simp
          ring
      _ ≤ 4 * (L ^ (2*B) * L * Ebig) * 2 := by
          have h0 : (0:ℝ) ≤ 4 * (L ^ (2*B) * L * Ebig) := by positivity
          exact mul_le_mul_of_nonneg_left hY2 h0
      _ = 8 * L ^ (2*B+1) * Ebig := by
          rw [show (2*B+1 : ℝ) = 2*B + 1 by ring, Real.rpow_add hL0, Real.rpow_one]
          ring
  -- the outer sum over the rationals
  have htot : ∀ mm : ℕ,
      ‖rationalIntegral N (localization N η) (windowLength N η) (arcExponent η A) mm
        (fun q a t => firstRemainder N (localization N η) q a t *
          secondRemainder (localization N η) q a t)‖ ≤ Mbig := by
    intro mm
    unfold rationalIntegral
    refine (norm_sum_le _ _).trans ?_
    have hstep : ∑ q ∈ Icc 1 Q,
        ‖∑ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
          ∫ t in {t : ℝ | |t| < L ^ (2 * B) / ((q : ℝ) * localization N η) ∧
              (a : ℝ) / q + t ∈ period (windowLength N η)},
            (firstRemainder N (localization N η) q a t *
              secondRemainder (localization N η) q a t) *
              phase (-(mm : ℝ) * ((a : ℝ) / q + t))‖ ≤
        ∑ q ∈ Icc 1 Q, (8 * L ^ (2*B+1) * Ebig) := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
      exact hperq mm q hq1 (by exact_mod_cast hqQ)
    refine hstep.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcardQ : ((Icc 1 Q).card : ℝ) = (Q:ℝ) := by
      rw [Nat.card_Icc]; push_cast; ring
    have h0 : (0:ℝ) ≤ 8 * L ^ (2*B+1) * Ebig := by positivity
    have hmain : (Q:ℝ) * (8 * L ^ (2*B+1) * Ebig) ≤ 8 * L ^ (3*B+1) * Ebig := by
      have h1 : (Q:ℝ) * (8 * L ^ (2*B+1) * Ebig) ≤
          L^B * (8 * L ^ (2*B+1) * Ebig) := mul_le_mul_of_nonneg_right hQL h0
      calc (Q:ℝ) * (8 * L ^ (2*B+1) * Ebig) ≤ L^B * (8 * L ^ (2*B+1) * Ebig) := h1
        _ = 8 * L ^ (3*B+1) * Ebig := by
            have hE : L ^ (3*B+1) = L ^ (2*B+1) * L^B := by
              rw [← Real.rpow_add hL0]; congr 1; ring
            rw [hE]; ring
    rw [hcardQ]
    exact hmain
  -- the three terms of the crude bound are each below a third of the target
  have hYA : localization N η = Real.sqrt (localization N η) * Real.sqrt (localization N η) :=
    (Real.mul_self_sqrt (le_of_lt hY0pos)).symm
  have hY0pos' : (0:ℝ) < Real.sqrt (localization N η) := Real.sqrt_pos.mpr hY0pos
  have hY0sq : L ^ (10*B + A + 8) ≤ localization N η := by
    have h2 : L ^ (5*B + A/2 + 4) * L ^ (5*B + A/2 + 4) ≤
        Real.sqrt (localization N η) * Real.sqrt (localization N η) :=
      mul_le_mul hS1 hS1 (by positivity) (by positivity)
    rw [← hYA] at h2
    calc L ^ (10*B + A + 8) = L ^ ((5*B + A/2 + 4) + (5*B + A/2 + 4)) := by congr 1; ring
      _ = L ^ (5*B + A/2 + 4) * L ^ (5*B + A/2 + 4) := Real.rpow_add hL0 _ _
      _ ≤ localization N η := h2
  have hlogL4 : (4:ℝ) ≤ Real.log L := by
    have h := Real.log_le_log (Real.exp_pos 10) hL10
    rw [Real.log_exp] at h
    linarith
  have hBL : B ≤ L ^ (5*B) := by
    have h2 : Real.log L * (5*B) ≥ 20*B := by
      have h7 : 20*B = 5*B*4 := by ring
      rw [h7]
      have h8 : 5*B*4 ≤ 5*B*Real.log L := mul_le_mul_of_nonneg_left hlogL4 (by linarith)
      linarith [h8]
    have h3 : L ^ (5*B) = Real.exp (Real.log L * (5*B)) := Real.rpow_def_of_pos hL0 _
    rw [h3]
    have h4 : Real.exp (20*B) ≤ Real.exp (Real.log L * (5*B)) := Real.exp_le_exp.mpr h2
    have h5 : B ≤ Real.exp (20*B) := by
      have h6 : 20*B + 1 ≤ Real.exp (20*B) := Real.add_one_le_exp _
      linarith
    linarith
  have jt1 : 392 * L ^ (5*B+1) * Real.sqrt (localization N η) ≤
      (1/3) * (localization N η * L ^ (-(A/2))) := by
    have hs : (0:ℝ) < L ^ (5*B+1) := Real.rpow_pos_of_pos hL0 _
    have hlow : L ^ (5*B + 4) ≤ Real.sqrt (localization N η) * L ^ (-(A/2)) := by
      have h2 : L ^ (5*B + 4) = L ^ (5*B + A/2 + 4) * L ^ (-(A/2)) := by
        rw [← Real.rpow_add hL0]; congr 1; ring
      rw [h2]
      exact mul_le_mul_of_nonneg_right hS1 (by positivity)
    have h4 : (1176:ℝ) ≤ L ^ (3:ℝ) := by
      have h5 : (100:ℝ)^3 ≤ L^3 := pow_le_pow_left₀ (by norm_num) hL100 3
      have h6 : L ^ (3:ℝ) = L^3 := by
        rw [show (3:ℝ) = ((3:ℕ):ℝ) from rfl, Real.rpow_natCast]
      rw [h6]; nlinarith [h5]
    have h3 : (1176:ℝ) * L ^ (5*B+1) ≤ L ^ (5*B + 4) := by
      have h6 : L ^ (5*B + 4) = L ^ (5*B+1) * L ^ (3:ℝ) := by
        rw [← Real.rpow_add hL0]; congr 1; ring
      rw [h6]
      calc (1176:ℝ) * L ^ (5*B+1) = L ^ (5*B+1) * 1176 := by ring
        _ ≤ L ^ (5*B+1) * L ^ (3:ℝ) := mul_le_mul_of_nonneg_left h4 hs.le
    have h8 : (1176:ℝ) * L ^ (5*B+1) ≤ Real.sqrt (localization N η) * L ^ (-(A/2)) :=
      le_trans h3 hlow
    calc 392 * L ^ (5*B+1) * Real.sqrt (localization N η)
        = (1/3) * Real.sqrt (localization N η) * ((1176:ℝ) * L ^ (5*B+1)) := by ring
      _ ≤ (1/3) * Real.sqrt (localization N η) *
            (Real.sqrt (localization N η) * L ^ (-(A/2))) :=
          mul_le_mul_of_nonneg_left h8 (by positivity)
      _ = (1/3) * (Real.sqrt (localization N η) * Real.sqrt (localization N η) *
            L ^ (-(A/2))) := algC (Real.sqrt (localization N η)) (L ^ (-(A/2)))
      _ = (1/3) * (localization N η * L ^ (-(A/2))) := by rw [← hYA]
  have jt2 : 56 * L ^ (6*B+1) * K * localization N η * Edec ≤
      (1/3) * (localization N η * L ^ (-(A/2))) := by
    have h2 : (168:ℝ) * (L ^ (6*B+1) * (K * Edec)) ≤
        168 * (L ^ (6*B+1) * L ^ (-(6*B + A/2 + 2))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul_of_nonneg_left hdec (by positivity)
    have h4 : L ^ (6*B+1) * L ^ (-(6*B + A/2 + 2)) = L ^ (-(A/2 + 1)) := by
      rw [← Real.rpow_add hL0]; congr 1; ring
    rw [h4] at h2
    have h5 : 168 * L ^ (-(A/2 + 1):ℝ) ≤ L ^ (-(A/2)) := by
      have h6 : L ^ (-(A/2)) = L ^ (-(A/2+1)) * L ^ (1:ℝ) := by
        rw [← Real.rpow_add hL0]; congr 1; ring
      rw [h6]
      have h7 : L ^ (1:ℝ) = L := Real.rpow_one L
      have h8 : (168:ℝ) ≤ L := by linarith
      have h9 : (0:ℝ) < L ^ (-(A/2+1):ℝ) := Real.rpow_pos_of_pos hL0 _
      rw [h7]
      calc 168 * L ^ (-(A/2+1):ℝ) = L ^ (-(A/2+1):ℝ) * 168 := by ring
        _ ≤ L ^ (-(A/2+1):ℝ) * L := mul_le_mul_of_nonneg_left h8 h9.le
    calc 56 * L ^ (6*B+1) * K * localization N η * Edec
        = (1/3) * localization N η * (168 * (L ^ (6*B+1) * (K * Edec))) := by ring
      _ ≤ (1/3) * localization N η * L ^ (-(A/2)) :=
          mul_le_mul_of_nonneg_left (le_trans h2 h5) (by positivity)
      _ = (1/3) * (localization N η * L ^ (-(A/2))) := by ring
  have jt3 : 56 * (B / Real.log 2) * L ^ (5*B+3) ≤
      (1/3) * (localization N η * L ^ (-(A/2))) := by
    have hl2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hprod : L ^ (5*B) * L ^ (5*B) = L ^ (10*B) := by
      rw [← Real.rpow_add hL0]; congr 1; ring
    have h2 : B * L ^ (5*B) ≤ L ^ (10*B) := by
      rw [← hprod]
      exact mul_le_mul_of_nonneg_right hBL (by positivity)
    have h3 : 56 * (B / Real.log 2) * L ^ (5*B+3) ≤ (56 / Real.log 2) * L ^ (10*B+3) := by
      calc 56 * (B / Real.log 2) * L ^ (5*B+3)
          = (56 / Real.log 2) * (B * L ^ (5*B)) * L ^ (3:ℝ) := by
              rw [show (5*B+3 : ℝ) = 5*B + 3 by ring, Real.rpow_add hL0]; ring
        _ ≤ (56 / Real.log 2) * L ^ (10*B) * L ^ (3:ℝ) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 56 / Real.log 2 * L ^ (10*B+3) := by
              have hs : L ^ (10*B) * L ^ (3:ℝ) = L ^ (10*B+3) := by
                rw [← Real.rpow_add hL0]
              calc (56 / Real.log 2) * L ^ (10*B) * L ^ (3:ℝ)
                  = (56 / Real.log 2) * (L ^ (10*B) * L ^ (3:ℝ)) := by ring
                _ = (56 / Real.log 2) * L ^ (10*B+3) := by rw [hs]
    have h8 : L ^ (10*B + A/2 + 8) ≤ localization N η * L ^ (-(A/2)) := by
      have h9 : L ^ (10*B + A + 8) * L ^ (-(A/2)) ≤ localization N η * L ^ (-(A/2)) :=
        mul_le_mul_of_nonneg_right hY0sq (by positivity)
      have h10 : L ^ (10*B + A + 8) * L ^ (-(A/2)) = L ^ (10*B + A/2 + 8) := by
        rw [← Real.rpow_add hL0]; congr 1; ring
      rw [h10] at h9
      exact h9
    have h11 : (56 / Real.log 2) * L ^ (10*B+3) ≤ (1/3) * L ^ (10*B + A/2 + 8) := by
      have h13 : (168 / Real.log 2 : ℝ) ≤ L ^ (A/2 + 5) := by
        have h14 : (243:ℝ) ≤ L ^ (A/2 + 5) := by
          have h15 : (5:ℝ) ≤ A/2 + 5 := by linarith
          have h16 : L ^ (5:ℝ) ≤ L ^ (A/2+5) := Real.rpow_le_rpow_of_exponent_le hL1 h15
          have h18' : (243:ℝ) ≤ L ^ (5:ℝ) := by
            rw [show (5:ℝ) = ((5:ℕ):ℝ) from rfl, Real.rpow_natCast]
            have h5 : (100:ℝ)^5 ≤ L^5 := pow_le_pow_left₀ (by norm_num) hL100 5
            have h7 : (243:ℝ) ≤ (100:ℝ)^5 := by norm_num
            linarith [h5, h7]
          linarith [h16, h18']
        have h19 : (168:ℝ) / Real.log 2 ≤ 243 := by
          rw [div_le_iff₀ hl2]
          nlinarith [Real.log_two_gt_d9]
        linarith [h14, h19]
      calc (56/Real.log 2) * L ^ (10*B+3)
          = (1/3) * L ^ (10*B+3) * (168/Real.log 2) := by ring
        _ ≤ (1/3) * L ^ (10*B+3) * L ^ (A/2+5) :=
            mul_le_mul_of_nonneg_left h13 (by positivity)
        _ = (1/3) * (L ^ (10*B+3) * L ^ (A/2+5)) := by ring
        _ = (1/3) * L ^ (10*B+A/2+8) := by
            rw [← Real.rpow_add hL0]; congr 1; ring
    calc 56 * (B / Real.log 2) * L ^ (5*B+3)
        ≤ (56 / Real.log 2) * L ^ (10*B+3) := h3
      _ ≤ (1/3) * L ^ (10*B + A/2 + 8) := h11
      _ ≤ (1/3) * (localization N η * L ^ (-(A/2))) := by linarith [h8]
  -- combine
  have hA'0 : (0:ℝ) ≤ 7*Real.sqrt (X:ℝ) + (Q:ℝ)*K*(X:ℝ)*Edec + (B*L/Real.log 2)*L := by
    have h1 : (0:ℝ) ≤ 7*Real.sqrt (X:ℝ) := by positivity
    have h2 : (0:ℝ) ≤ (Q:ℝ) * K * (X:ℝ) * Edec :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hK0) (le_of_lt hXpos)) hEdec0
    have h3 : (0:ℝ) ≤ B * L / Real.log 2 * L :=
      mul_nonneg (div_nonneg (by positivity) (Real.log_pos (by norm_num)).le) hL0.le
    linarith
  have hA'0' : (0:ℝ) ≤ 7*Real.sqrt (localization N η) + L^B*K*localization N η*Edec +
      (B*L/Real.log 2)*L := by
    have h1 : (0:ℝ) ≤ 7*Real.sqrt (localization N η) := by positivity
    have h2 : (0:ℝ) ≤ L^B*K*localization N η*Edec :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hK0) (le_of_lt hY0pos)) hEdec0
    have h3 : (0:ℝ) ≤ (B*L/Real.log 2)*L :=
      mul_nonneg (div_nonneg (by positivity) (Real.log_pos (by norm_num)).le) hL0.le
    linarith
  have hA' : Ebig ≤ 7 * L ^ (2*B) * (7*Real.sqrt (localization N η) +
      L^B * K * localization N η * Edec + (B*L/Real.log 2)*L) := by
    have h1 : Real.sqrt (X:ℝ) ≤ Real.sqrt (localization N η) := Real.sqrt_le_sqrt hXle
    have h2 : (Q:ℝ) * K * (X:ℝ) * Edec ≤ L^B * K * localization N η * Edec := by
      have h3 : (Q:ℝ) * K * (X:ℝ) ≤ L^B * K * localization N η := by
        have hLK : (0:ℝ) ≤ L^B := (Real.rpow_pos_of_pos hL0 B).le
        have hX0 : (0:ℝ) ≤ (X:ℝ) := le_of_lt hXpos
        have h4 : (Q:ℝ) * K ≤ L^B * K := mul_le_mul_of_nonneg_right hQL hK0
        have h5 : (Q:ℝ) * K * (X:ℝ) ≤ (L^B * K) * (X:ℝ) :=
          mul_le_mul_of_nonneg_right h4 hX0
        have h6 : (L^B * K) * (X:ℝ) ≤ (L^B * K) * localization N η :=
          mul_le_mul_of_nonneg_left hXle (mul_nonneg hLK hK0)
        linarith [h5, h6]
      exact mul_le_mul_of_nonneg_right h3 hEdec0
    have hsumle : 7*Real.sqrt (X:ℝ) + (Q:ℝ)*K*(X:ℝ)*Edec + (B*L/Real.log 2)*L ≤
        7*Real.sqrt (localization N η) + L^B*K*localization N η*Edec +
          (B*L/Real.log 2)*L := by linarith [h1, h2]
    have hfac7 : (1:ℝ) + 2*π*L^(2*B) ≤ 7 * L^(2*B) := by
      have hpos := Real.rpow_pos_of_pos hL0 (2*B)
      have h2B1 : (1:ℝ) ≤ L ^ (2*B) := Real.one_le_rpow hL1 (by positivity)
      have hpi : 2*Real.pi ≤ 6.3 := by linarith [Real.pi_lt_d2]
      have h1 : 2 * Real.pi * L ^ (2*B) ≤ 6.3 * L ^ (2*B) :=
        mul_le_mul_of_nonneg_right hpi hpos.le
      have h2B2 : (2:ℝ) ≤ L ^ (2*B) := by
        have h4 : L ^ (1:ℝ) ≤ L ^ (2*B) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        have h5 : L ^ (1:ℝ) = L := Real.rpow_one L
        rw [h5] at h4
        linarith [h4, hL100]
      have h7 : (1:ℝ) ≤ 0.7 * L ^ (2*B) := by linarith [h2B2]
      linarith [h1, h7]
    calc Ebig = (7*Real.sqrt (X:ℝ) + (Q:ℝ)*K*(X:ℝ)*Edec + (B*L/Real.log 2)*L) *
          (1 + 2*π*L^(2*B)) := rfl
      _ ≤ (7*Real.sqrt (localization N η) + L^B*K*localization N η*Edec +
            (B*L/Real.log 2)*L) * (7 * L^(2*B)) :=
          mul_le_mul hsumle hfac7 (by positivity) hA'0'
      _ = 7 * L ^ (2*B) * (7*Real.sqrt (localization N η) +
            L^B * K * localization N η * Edec + (B*L/Real.log 2)*L) := by ring
  have hA1 : L ^ (5*B+1) = L ^ (3*B+1) * L ^ (2*B) := by
    rw [← Real.rpow_add hL0]; congr 1; ring
  have hA2 : L ^ (6*B+1) = L ^ (5*B+1) * L^B := by
    rw [← Real.rpow_add hL0]; congr 1; ring
  have hA3 : L ^ (5*B+3) = L ^ (5*B+1) * L * L := by
    have h2 : L ^ (5*B+3) = L ^ (5*B+1) * L ^ (2:ℝ) := by
      rw [← Real.rpow_add hL0]; congr 1; ring
    have h3 : L ^ (2:ℝ) = L * L := by
      rw [show (2:ℝ) = ((2:ℕ):ℝ) from rfl, Real.rpow_natCast]; ring
    rw [h2, h3]
    ring
  have hconst : ∀ X : ℝ, 8 * L ^ (3*B+1) * (7 * L ^ (2*B) * X) =
      56 * L ^ (5*B+1) * X := by
    intro X
    rw [hA1]
    ring
  have hmb : Mbig ≤ 392 * L ^ (5*B+1) * Real.sqrt (localization N η) +
      56 * L ^ (6*B+1) * K * localization N η * Edec +
        56 * (B / Real.log 2) * L ^ (5*B+3) := by
    have hstep : 8 * L ^ (3*B+1) * Ebig ≤
        8 * L ^ (3*B+1) * (7 * L ^ (2*B) * (7*Real.sqrt (localization N η) +
            L^B * K * localization N η * Edec + (B*L/Real.log 2)*L)) :=
      mul_le_mul_of_nonneg_left hA' (by positivity)
    rw [hconst] at hstep
    refine hstep.trans (le_of_eq ?_)
    rw [hA2, hA3]
    ring
  have hM : Mbig ≤ localization N η * L ^ (-(A/2)) := by
    have hsum3 : 392 * L ^ (5*B+1) * Real.sqrt (localization N η) +
        56 * L ^ (6*B+1) * K * localization N η * Edec +
          56 * (B / Real.log 2) * L ^ (5*B+3) ≤
        (1/3) * (localization N η * L ^ (-(A/2))) +
          (1/3) * (localization N η * L ^ (-(A/2))) +
            (1/3) * (localization N η * L ^ (-(A/2))) := by linarith [jt1, jt2, jt3]
    calc Mbig ≤ _ := hmb
      _ ≤ _ := hsum3
      _ = localization N η * L ^ (-(A/2)) := by ring
  -- the window is a short interval of even integers
  have hcard : ((window N η).card : ℝ) ≤ 2 * windowLength N η := by
    unfold window
    have h1 : (((Ioc ⌊N⌋₊ ⌊N + windowLength N η⌋₊).filter Even).card : ℝ) ≤
        ((Ioc ⌊N⌋₊ ⌊N + windowLength N η⌋₊).card : ℝ) := by
      exact_mod_cast Finset.card_filter_le (Ioc ⌊N⌋₊ ⌊N + windowLength N η⌋₊) Even
    have h2 : ((Ioc ⌊N⌋₊ ⌊N + windowLength N η⌋₊).card : ℝ) ≤ windowLength N η + 1 := by
      rw [Nat.card_Ioc]
      have hle : ⌊N⌋₊ ≤ ⌊N + windowLength N η⌋₊ := Nat.floor_mono (by linarith [hHpos.le])
      rw [Nat.cast_sub hle]
      have hu : ((⌊N + windowLength N η⌋₊ : ℝ)) ≤ N + windowLength N η :=
        Nat.floor_le (by linarith [hHpos.le])
      have hl : N < (⌊N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one N
      linarith
    linarith
  -- assemble
  have hsumstep : ∑ m ∈ window N η,
      ‖rationalIntegral N (localization N η) (windowLength N η) (arcExponent η A) m
        (fun q a t => firstRemainder N (localization N η) q a t *
          secondRemainder (localization N η) q a t)‖ ^ 2 ≤ ((window N η).card : ℝ) * Mbig ^ 2 := by
    have h1 : ∀ m ∈ window N η,
        ‖rationalIntegral N (localization N η) (windowLength N η) (arcExponent η A) m
          (fun q a t => firstRemainder N (localization N η) q a t *
            secondRemainder (localization N η) q a t)‖ ^ 2 ≤ Mbig ^ 2 := by
      intro m _
      have h2 := htot m
      have h3 : (0:ℝ) ≤ ‖rationalIntegral N (localization N η) (windowLength N η)
          (arcExponent η A) m
          (fun q a t => firstRemainder N (localization N η) q a t *
            secondRemainder (localization N η) q a t)‖ := norm_nonneg _
      exact pow_le_pow_left₀ h3 h2 2
    calc ∑ m ∈ window N η,
        ‖rationalIntegral N (localization N η) (windowLength N η) (arcExponent η A) m
          (fun q a t => firstRemainder N (localization N η) q a t *
            secondRemainder (localization N η) q a t)‖ ^ 2
        ≤ ∑ _m ∈ window N η, Mbig ^ 2 := Finset.sum_le_sum h1
      _ = ((window N η).card : ℝ) * Mbig ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc ∑ m ∈ window N η,
      ‖rationalIntegral N (localization N η) (windowLength N η) (arcExponent η A) m
        (fun q a t => firstRemainder N (localization N η) q a t *
          secondRemainder (localization N η) q a t)‖ ^ 2
      ≤ ((window N η).card : ℝ) * Mbig ^ 2 := hsumstep
    _ ≤ (2 * windowLength N η) * Mbig ^ 2 :=
        mul_le_mul_of_nonneg_right hcard (sq_nonneg Mbig)
    _ ≤ (2 * windowLength N η) * (localization N η * L ^ (-(A/2))) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hMbg0 hM 2) (by positivity)
    _ = 2 * windowLength N η * localization N η ^ 2 / Real.log N ^ A := by
        have h1 : (L ^ (-(A/2))) ^ 2 = L ^ (-A) := by
          rw [sq, ← Real.rpow_add hL0]; congr 1; ring
        have h3 : L ^ (-A) = (Real.log N ^ A)⁻¹ := by
          rw [show L = Real.log N from rfl, Real.rpow_neg (Real.log_nonneg hNge1)]
        rw [mul_pow, h1, h3, div_eq_mul_inv]
        ring



/-- Elementary inequality for three complex numbers. -/
private lemma norm_add3_sq (x y z : ℂ) :
    ‖x + y + z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have h := norm_add₃_le (a := x) (b := y) (c := z)
  have h0 : 0 ≤ ‖x + y + z‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖y‖ - ‖z‖), sq_nonneg (‖x‖ - ‖z‖),
    norm_nonneg x, norm_nonneg y, norm_nonneg z]

/-- Page 46 displays 9 to 13 give the exact statement of
Decomp413b.remainder_bound. CONDITIONAL ON the four leaves above. -/
theorem remainder_bound_from_leaves :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η A : ℝ, 0 < η → η < η₀ → 0 < A →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∑ m ∈ window N η,
        ‖remainderCoefficient N (localization N η) (windowLength N η) (arcExponent η A) m‖ ^ 2 ≤
        C * windowLength N η * localization N η ^ 2 / Real.log N ^ A := by
  obtain ⟨e₁, he₁, h1⟩ := first_cross_bound
  obtain ⟨e₂, he₂, h2⟩ := second_cross_bound
  obtain ⟨e₃, he₃, h3⟩ := double_remainder_bound
  refine ⟨min e₁ (min e₂ e₃), lt_min he₁ (lt_min he₂ he₃), ?_⟩
  intro η A hη he hA
  obtain ⟨C₁, N₁, g₁⟩ := h1 η A hη (he.trans_le (min_le_left _ _)) hA
  obtain ⟨C₂, N₂, g₂⟩ := h2 η A hη
    (he.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hA
  obtain ⟨C₃, N₃, g₃⟩ := h3 η A hη
    (he.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hA
  refine ⟨3 * (C₁ + C₂ + C₃), max N₁ (max N₂ N₃), ?_⟩
  intro N hN
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2 : N₂ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN3 : N₃ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  set Y := localization N η
  set H := windowLength N η
  set B := arcExponent η A
  set F₁ : ℕ → ℂ := fun m => rationalIntegral N Y H B m (fun q a t =>
    rationalWeight q * firstModel N Y t * secondRemainder Y q a t)
  set F₂ : ℕ → ℂ := fun m => rationalIntegral N Y H B m (fun q a t =>
    rationalWeight q * secondModel Y t * firstRemainder N Y q a t)
  set F₃ : ℕ → ℂ := fun m => rationalIntegral N Y H B m (fun q a t =>
    firstRemainder N Y q a t * secondRemainder Y q a t)
  have hp : ∀ m ∈ window N η, ‖remainderCoefficient N Y H B m‖ ^ 2 ≤
      3 * (‖F₁ m‖ ^ 2 + ‖F₂ m‖ ^ 2 + ‖F₃ m‖ ^ 2) := by
    intro m _
    rw [remainder_linear N Y H B m]
    exact norm_add3_sq _ _ _
  calc _ ≤ ∑ m ∈ window N η, 3 * (‖F₁ m‖ ^ 2 + ‖F₂ m‖ ^ 2 + ‖F₃ m‖ ^ 2) :=
        sum_le_sum hp
    _ = 3 * ((∑ m ∈ window N η, ‖F₁ m‖ ^ 2) + (∑ m ∈ window N η, ‖F₂ m‖ ^ 2) +
        ∑ m ∈ window N η, ‖F₃ m‖ ^ 2) := by
      rw [← mul_sum, sum_add_distrib, sum_add_distrib]
    _ ≤ 3 * (C₁ * H * Y ^ 2 / Real.log N ^ A + C₂ * H * Y ^ 2 / Real.log N ^ A +
        C₃ * H * Y ^ 2 / Real.log N ^ A) := by
      gcongr
      · exact g₁ N hN1
      · exact g₂ N hN2
      · exact g₃ N hN3
    _ = _ := by ring

#print axioms remainder_linear
#print axioms first_cross_bound
#print axioms second_cross_bound
#print axioms double_remainder_bound
#print axioms remainder_bound_from_leaves
end
end LeanLab.Languasco2004.Decomp413bRemainderLeaves

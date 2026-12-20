import LeanLab.Halupczok2012.Split398aMinor
import LeanLab.PNTSieve.BrunTitchmarshAP

/-!
The short window weight bound used in Perelli and Pintz 1993, page 44 display 3.
This is the modulus one case of the lab's Brun Titchmarsh theorem, with the
prime powers bounded by the Chebyshev psi and theta comparison.
https://doi.org/10.1112/jlms/s2-47.1.41
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.BrunTitchmarsh831

open Finset Filter
open scoped Classical ArithmeticFunction.vonMangoldt

/-- Perelli and Pintz page 44 display 3. The two von Mangoldt window sums are at most a
constant times the window length. Exact proof twin of Split398aMinor.leaf_B1_bt. -/
theorem short_window_mangoldt : type_of% @Split398aMinor.leaf_B1_bt := by
  obtain ⟨Cp, hCp⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let C := max (Real.log 4 + 4) (9 + |Cp|)
  have hC : 0 < C := (by linarith [abs_nonneg Cp] : 0 < 9 + |Cp|).trans_le (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro ε hε
  have hlog := (isLittleO_log_rpow_rpow_atTop 4 (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (by norm_num : (0 : ℝ) < 1 / 64)
  obtain ⟨Y0, hY0⟩ := eventually_atTop.mp hlog
  let T := max (Real.exp 1) Y0
  have hT : 1 ≤ T := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans (le_max_left _ _)
  refine ⟨T ^ 2, ?_⟩
  intro N Y hN hYN hNY
  have hN1 : 1 ≤ N := le_trans (one_le_pow₀ hT) hN
  have hN0 : 0 ≤ N := by linarith
  have hsqrt : Real.sqrt N ≤ Y := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans hYN
  have hTY : T ≤ Y := ((Real.le_sqrt (by linarith) hN0).mpr hN).trans hsqrt
  have hYexp : Real.exp 1 ≤ Y := (le_max_left _ _).trans hTY
  have hYp : 0 < Y := (Real.exp_pos _).trans_le hYexp
  have hY1 : 1 ≤ Y := hT.trans hTY
  let L := Real.log Y
  have hL : 1 ≤ L := by simpa [L] using Real.log_le_log (Real.exp_pos 1) hYexp
  have hLp : 0 < L := by linarith
  have hlN0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hlN : Real.log N ≤ 2 * L := by
    have hs : N ≤ Y ^ 2 := by
      rw [← Real.sq_sqrt hN0]
      gcongr
    simpa [Real.log_pow, L] using Real.log_le_log (by linarith : 0 < N) hs
  have hslow : L ^ 4 ≤ (1 / 64 : ℝ) * Real.sqrt Y := by
    have hle : L ^ 4 ≤ ‖Real.log Y ^ (4 : ℝ)‖ := by
      rw [Real.norm_eq_abs, show Real.log Y ^ (4 : ℝ) = L ^ (4 : ℕ) from Real.rpow_natCast _ 4]
      exact le_abs_self _
    apply hle.trans
    simpa only [Real.norm_eq_abs, Real.sqrt_eq_rpow,
      abs_of_nonneg (Real.rpow_nonneg hYp.le _)] using hY0 Y ((le_max_right _ _).trans hTY)
  have hfull : ∑ n ∈ kRange 0 Y, Λ n ≤ C * Y := by
    have hwin : kRange 0 Y = Ioc 0 ⌊Y⌋₊ := by
      ext n
      rw [Fourier398.window_mem, mem_Ioc, zero_add, Nat.le_floor_iff hYp.le]
      norm_cast
    rw [hwin, ← Chebyshev.psi]
    exact (Chebyshev.psi_le_const_mul_self hYp.le).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hYp.le)
  refine ⟨?_, hfull⟩
  by_cases hx : 0 < N - Y
  · let W := kRange (N - Y) Y
    let V := W.filter Nat.Prime
    have hz : 1 < Real.sqrt Y := (Real.lt_sqrt (by norm_num)).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hcnt : (V.card : ℝ) ≤ 4 * Y / L + 4 * Real.sqrt Y * (2 * L) ^ 3 := by
      have hBT := LeanLab.PNTSieve.BrunTitchmarshAP.brunTitchmarsh_ap
        (x := N - Y) (y := Y) (z := Real.sqrt Y) (q := 1) (a := 0) hx hYp hz (by decide)
      have hsub : V ⊆ (Icc ⌈N - Y⌉₊ ⌊N - Y + Y⌋₊).filter (fun p => p.Prime ∧ p % 1 = 0 % 1) := by
        intro p hp
        obtain ⟨hw, hprime⟩ := mem_filter.mp hp
        obtain ⟨hlo, hhi⟩ := (Fourier398.window_mem _ _ _).mp hw
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.ceil_le.mpr hlo.le, Nat.le_floor hhi⟩, hprime, Nat.mod_one p⟩
      have hcard : (V.card : ℝ) ≤
          (((Icc ⌈N - Y⌉₊ ⌊N - Y + Y⌋₊).filter (fun p => p.Prime ∧ p % 1 = 0 % 1)).card : ℝ) := by
        exact_mod_cast card_le_card hsub
      apply (hcard.trans hBT).trans
      rw [Nat.totient_one, Nat.cast_one, one_mul, Real.log_sqrt hYp.le]
      have he : 2 * Y / (Real.log Y / 2) = 4 * Y / L := by dsimp [L]; ring
      rw [he]
      gcongr
      linarith
    have htheta : (∑ p ∈ V, Λ p) ≤ 9 * Y := by
      calc
        _ ≤ ∑ p ∈ V, Real.log N := by
          apply sum_le_sum
          intro p hp
          obtain ⟨hpW, hpP⟩ := mem_filter.mp hp
          rw [ArithmeticFunction.vonMangoldt_apply_prime hpP]
          refine Real.log_le_log (by exact_mod_cast hpP.pos) ?_
          linarith [(Fourier398.window_mem _ _ _).mp hpW |>.2]
        _ = (V.card : ℝ) * Real.log N := by simp
        _ ≤ (4 * Y / L + 4 * Real.sqrt Y * (2 * L) ^ 3) * (2 * L) := by gcongr
        _ = 8 * Y + 64 * (Real.sqrt Y * L ^ 4) := by field_simp; ring
        _ ≤ 8 * Y + 64 * (Real.sqrt Y * ((1 / 64 : ℝ) * Real.sqrt Y)) := by gcongr
        _ = _ := by rw [show Real.sqrt Y * (1 / 64 * Real.sqrt Y) =
            (1 / 64 : ℝ) * (Real.sqrt Y) ^ 2 by ring, Real.sq_sqrt hYp.le]; ring
    have hpow : (∑ n ∈ W.filter (fun n => ¬ n.Prime), Λ n) ≤ |Cp| * Y := by
      have hsub : W.filter (fun n => ¬ n.Prime) ⊆ (Ioc 0 ⌊N⌋₊).filter (fun n => ¬ n.Prime) := by
        intro p hp
        obtain ⟨hw, hnot⟩ := mem_filter.mp hp
        obtain ⟨hlo, hhi⟩ := (Fourier398.window_mem _ _ _).mp hw
        refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, Nat.le_floor (by linarith)⟩, hnot⟩
        exact_mod_cast (show (0 : ℝ) < p by linarith)
      calc
        _ ≤ ∑ n ∈ (Ioc 0 ⌊N⌋₊).filter (fun n => ¬ n.Prime), Λ n :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        _ = Chebyshev.psi N - Chebyshev.theta N := (Chebyshev.psi_sub_theta_eq_sum_not_prime N).symm
        _ ≤ Cp * Real.sqrt N := hCp N
        _ ≤ |Cp| * Y :=
          (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)).trans
            (mul_le_mul_of_nonneg_left hsqrt (abs_nonneg _))
    change (∑ h ∈ W, Λ h) ≤ _
    rw [← sum_filter_add_sum_filter_not W Nat.Prime]
    calc
      _ ≤ 9 * Y + |Cp| * Y := add_le_add htheta hpow
      _ = (9 + |Cp|) * Y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hYp.le
  · have eq : N - Y = 0 := le_antisymm (le_of_not_gt hx) (sub_nonneg.mpr hNY)
    simpa [eq] using hfull


open Finset MeasureTheory Set Split398aMinor LeanLab.PNTPort.LargeSieve
open LeanLab.Halupczok2012.Decomp398a
open scoped Classical ArithmeticFunction.vonMangoldt

private theorem b1_kernel {X H t : ℝ} (hX : 0 ≤ X) (hH : 1 ≤ H)
    (ht : 0 < nnd (2 * t)) :
    ‖∑ k ∈ kRange X (H / 2), phase ((2 * (k : ℝ)) * t)‖ ≤ 2 * kern H t := by
  let L := ⌊X⌋₊ + 1
  let U := ⌊X + H / 2⌋₊ + 1
  have hK : kRange X (H / 2) = Finset.Ico L U := by
    ext k
    rw [Fourier398.window_mem, Finset.mem_Ico]
    change _ ↔ ⌊X⌋₊ + 1 ≤ k ∧ k < ⌊X + H / 2⌋₊ + 1
    rw [← Nat.lt_iff_add_one_le, Nat.floor_lt hX, Nat.lt_succ_iff,
      Nat.le_floor_iff (by linarith)]
  have htriv : ‖∑ k ∈ kRange X (H / 2), phase ((2 * (k : ℝ)) * t)‖ ≤ 2 * H := by
    calc
      _ ≤ ∑ k ∈ kRange X (H / 2), ‖phase ((2 * (k : ℝ)) * t)‖ := norm_sum_le _ _
      _ = ((kRange X (H / 2)).card : ℝ) := by simp [norm_phase]
      _ ≤ H / 2 + 1 := card_kRange_le (by linarith)
      _ ≤ _ := by linarith
  have hgeom : ‖∑ k ∈ kRange X (H / 2), phase ((2 * (k : ℝ)) * t)‖ ≤
      2 * (1 / nnd (2 * t)) := by
    rw [hK, sum_Ico_eq_sum_range]
    have he : (∑ k ∈ range (U - L), phase (2 * (((L + k : ℕ) : ℝ)) * t)) =
        phase ((L : ℝ) * (2 * t)) * ∑ k ∈ range (U - L), phase ((k : ℝ) * (2 * t)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [← phase_add]
      push_cast
      ring_nf
    rw [he, norm_mul, norm_phase, one_mul]
    change ‖∑ k ∈ range (U - L), LeanLab.PNTPort.LargeSieve.e ((k : ℝ) * (2 * t))‖ ≤ _
    have hd : 0 < dist0 (2 * t) := ht
    refine (norm_geom_le (U - L) hd).trans ?_
    change 1 / (2 * dist0 (2 * t)) ≤ 2 * (1 / dist0 (2 * t))
    rw [div_le_iff₀ (mul_pos (by norm_num) hd)]
    field_simp
    norm_num
  unfold kern
  rw [mul_min_of_nonneg H _ (by norm_num : (0 : ℝ) ≤ 2)]
  exact le_min htriv hgeom

private theorem b1_nnd_ae (ξ : ℝ) (s : Set ℝ) :
    ∀ᵐ x ∂(volume.restrict s), 0 < nnd (2 * (x - ξ)) := by
  have hcount := (Set.countable_range (fun i : ℤ => (i : ℝ) / 2 + ξ)).ae_notMem (volume.restrict s)
  filter_upwards [hcount] with x hx
  apply lt_of_le_of_ne (abs_nonneg _)
  intro hz
  have he := abs_eq_zero.mp hz.symm
  apply hx
  exact ⟨round (2 * (x - ξ)), by linarith⟩

private theorem b1_integral_cs {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : Integrable (fun x => f x ^ 2) μ)
    (hg : Integrable (fun x => g x ^ 2) μ)
    (hfmeas : AEStronglyMeasurable f μ) (hgmeas : AEStronglyMeasurable g μ)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    ∫ x, f x * g x ∂μ ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (show Real.HolderConjugate 2 2 by rw [Real.holderConjugate_iff]; norm_num)
    (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall hg0)
    (by simpa using (memLp_two_iff_integrable_sq hfmeas).mpr hf : MemLp f (ENNReal.ofReal 2) μ)
    (by simpa using (memLp_two_iff_integrable_sq hgmeas).mpr hg : MemLp g (ENNReal.ofReal 2) μ)
  simpa only [← Real.sqrt_eq_rpow, Real.rpow_two] using h

private theorem b1_poly_energy (N Y : ℝ) (W : Finset ℕ) (u : ℝ) (c : ℝ)
    (hN : 3 ≤ N) (hW : ∀ n ∈ W, (n : ℝ) ≤ N)
    (hsum : ∑ n ∈ W, Λ n ≤ c * Y) :
    ∫ x in Icc u (u + 1), ‖∑ n ∈ W, (Λ n : ℂ) * phase ((n : ℝ) * x)‖ ^ 2 ≤
      c * Y * Real.log N := by
  let F := fun x : ℝ => ∑ n ∈ W, (Λ n : ℂ) * phase ((n : ℝ) * x)
  have he : ∫ x in Icc u (u + 1), ‖F x‖ ^ 2 = ∑ n ∈ W, (Λ n) ^ 2 := by
    -- Use the finite Parseval identity over the translated unit interval.
    let b := fun n : ℕ => if n ∈ W then (Λ n : ℂ) else 0
    let M := W.sup id + 1
    have hsub : W ⊆ range M := fun n hn => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hn))
    let v := u + 1 / 2
    have hF (x : ℝ) : F (x + v) = ∑ n ∈ range M, (b n * phase ((n : ℝ) * v)) * LeanLab.PNTPort.LargeSieve.e (n * x) := by
      unfold F b
      rw [← sum_subset hsub]
      · apply sum_congr rfl
        intro n hn
        rw [ite_eq_left hn, mul_add, phase_add, mul_assoc, mul_comm (phase ((n : ℝ) * x))]
        rfl
      · intro n hn hnot
        simp [hnot]
    have hp := LeanLab.PNTPort.Gallagher.parseval (fun n => b n * phase ((n : ℝ) * v)) M
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (show u ≤ u + 1 by linarith)]
    have hvlo : -(1 / 2 : ℝ) + v = u := by dsimp [v]; ring
    have hvhi : (1 / 2 : ℝ) + v = u + 1 := by dsimp [v]; ring
    rw [← hvhi, ← hvlo, ← intervalIntegral.integral_comp_add_right (f := fun x => ‖F x‖ ^ 2) (a := -(1 / 2)) (b := 1 / 2) v]
    simp_rw [hF]
    rw [hp, ← sum_subset hsub]
    · apply sum_congr rfl
      intro n hn
      simp [b, hn, norm_phase]
    · intro n hn hnot
      simp [b, hnot]
  rw [he]
  calc
    _ ≤ ∑ n ∈ W, Λ n * Real.log N := by
      apply sum_le_sum
      intro n hn
      have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
      by_cases hn0 : n = 0
      · simp [hn0]
      · have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
        have hlog := (ArithmeticFunction.vonMangoldt_le_log (n := n)).trans (Real.log_le_log hnpos (hW n hn))
        exact (pow_two _).trans_le (mul_le_mul_of_nonneg_left hlog hΛ)
    _ = _ * Real.log N := sum_mul _ _ _ |>.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum (Real.log_nonneg (by linarith))

/-- LEAF. Perelli and Pintz 1993 page 44 display 3. Class MEDIUM.
The two prime polynomial energies and the translated weighted second polynomial integral
bound the squared minor arc coefficients by Cauchy Schwarz. -/
theorem minor_arc_weighted_second_moment : type_of% @Split398aMinor.leaf_B1 := by
  refine ⟨2, by norm_num, ?_⟩
  intro ε A N Y c M hε hA hN hY hYN hc hM hS1 hS2 hw
  let X := N / 2
  let H := Split398aMinor.Hs Y ε
  let W := kRange X (H / 2)
  let s := minorArcs N Y ε A
  let u := 1 / Split398aMinor.Qs Y ε
  let E := c * Y * Real.log N
  let P := firstPoly N Y
  let Q := secondPoly Y
  let F := fun x => P x * Q x
  let K := fun x => ∑ k ∈ W, phase (2 * (k : ℝ) * x)
  let C := fun k : ℕ => arcCoeff N Y (2 * k) s
  let G := fun x => ∑ k ∈ W, (starRingEnd ℂ) (C k) * phase (-(2 * (k : ℝ)) * x)
  have hH : 1 ≤ H := by dsimp [H, Split398aMinor.Hs]; exact Real.one_le_rpow hY (by linarith)
  have hX : 0 ≤ X := by dsimp [X]; linarith
  have hE : 0 ≤ E := mul_nonneg (mul_nonneg hc (by linarith)) (Real.log_nonneg (by linarith))
  have hs : MeasurableSet s := measurableSet_minorArcs N Y ε A
  have hsub : s ⊆ Set.Icc u (u + 1) := by
    rw [add_comm u]
    exact (Set.sdiff_subset : s ⊆ arcBase Y ε)
  have hI : ∀ {B : Type 0} [NormedAddCommGroup B] [NormedSpace ℝ B] {f : ℝ → B},
      Continuous f → IntegrableOn f s := fun hf => hf.integrableOn_Icc.mono_set hsub
  have hP : Continuous P := by dsimp [P]; unfold firstPoly phase LeanLab.PNTPort.LargeSieve.e; fun_prop
  have hQ : Continuous Q := by dsimp [Q]; unfold secondPoly phase LeanLab.PNTPort.LargeSieve.e; fun_prop
  have hF : Continuous F := hP.mul hQ
  have hK : Continuous K := by dsimp [K]; unfold phase LeanLab.PNTPort.LargeSieve.e; fun_prop
  have hG : Continuous G := by dsimp [G]; unfold phase LeanLab.PNTPort.LargeSieve.e; fun_prop
  have hpowP : IntegrableOn (fun x => ‖P x‖ ^ 2) s := hI (hP.norm.pow 2)
  have hpowQ : IntegrableOn (fun x => ‖Q x‖ ^ 2) s := hI (hQ.norm.pow 2)
  have hp : ∫ x in s, ‖P x‖ ^ 2 ≤ E := by
    refine (setIntegral_mono_set (hP.norm.pow 2).integrableOn_Icc
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub)).trans ?_
    exact b1_poly_energy N Y _ u c hN (fun n hn => by
      have := (Fourier398.window_mem _ _ _).mp hn |>.2
      linarith) hS1
  have hq : ∫ x in s, ‖Q x‖ ^ 2 ≤ E := by
    refine (setIntegral_mono_set (hQ.norm.pow 2).integrableOn_Icc
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub)).trans ?_
    exact b1_poly_energy N Y _ u c hN (fun n hn => by
      have := (Fourier398.window_mem _ _ _).mp hn |>.2
      linarith) hS2
  have hFmass : ∫ x in s, ‖F x‖ ≤ E := by
    simp only [F, norm_mul]
    refine (b1_integral_cs hpowP hpowQ hP.norm.aestronglyMeasurable hQ.norm.aestronglyMeasurable
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).trans ?_
    calc
      _ ≤ Real.sqrt E * Real.sqrt E := by gcongr
      _ = E := Real.mul_self_sqrt hE
  have hGk (a : ℝ) : G a = ∫ x in s, (starRingEnd ℂ) (F x) * K (x - a) := by
    have hc' (k : ℕ) : C k = ∫ x in s, F x * phase (-(2 * (k : ℝ)) * x) := by
      simp only [C, arcCoeff, F, P, Q, Nat.cast_mul, Nat.cast_ofNat]
    unfold G
    simp_rw [hc', ← integral_conj, ← integral_mul_const]
    rw [← integral_finsetSum W]
    · apply integral_congr_ae
      filter_upwards with x
      unfold K
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [map_mul]
      have hconj : (starRingEnd ℂ) (phase (-(2 * (j : ℝ)) * x)) = phase (2 * (j : ℝ) * x) := by
        simp [phase, ← e_neg]
      rw [hconj, mul_assoc, ← phase_add]
      ring_nf
    · intro j hj
      apply hI
      unfold phase LeanLab.PNTPort.LargeSieve.e
      fun_prop
  have hmK (a : ℝ) : ‖G a‖ ≤ 2 * Real.sqrt E * M := by
    let K₀ := fun x => kern H (x - a)
    have hK₀ (x : ℝ) : 0 ≤ K₀ x := le_min (by linarith) (by unfold nnd; positivity)
    have hK₀H (x : ℝ) : K₀ x ≤ H := min_le_left ..
    have hK₀m : Measurable K₀ := by
      unfold K₀ kern nnd
      have hr : Measurable (fun x : ℝ => (round x : ℤ)) := by
        simp_rw [round_eq]
        exact Int.measurable_floor.comp (measurable_id.add_const _)
      have hc : Measurable (fun n : ℤ => (n : ℝ)) := measurable_of_countable _
      have hx : Measurable (fun x : ℝ => 2 * (x - a)) := by fun_prop
      exact measurable_const.min (measurable_const.div ((hx.sub (hc.comp (hr.comp hx))).abs))
    have hPow : IntegrableOn (fun x => (‖Q x‖ * K₀ x) ^ 2) s := by
      apply (hpowQ.mul_const (H ^ 2)).mono'
      · exact ((hQ.norm.measurable.mul hK₀m).pow_const 2).aestronglyMeasurable
      · filter_upwards with x
        rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
        gcongr
        all_goals first | exact hK₀H x | exact hK₀ x
    have hIp : IntegrableOn (fun x => ‖P x‖ * (‖Q x‖ * K₀ x)) s := by
      have hpL := (memLp_two_iff_integrable_sq hP.norm.aestronglyMeasurable).mpr hpowP
      have hqL := (memLp_two_iff_integrable_sq (hQ.norm.measurable.mul hK₀m).aestronglyMeasurable).mpr hPow
      exact hpL.integrable_mul hqL
    have hw' : ∫ x in s, (‖Q x‖ * K₀ x) ^ 2 ≤ M ^ 2 := by
      simpa only [mul_pow, K₀, Q, H, s, weightedS2] using hw a
    rw [hGk]
    calc
      _ ≤ ∫ x in s, ‖(starRingEnd ℂ) (F x) * K (x - a)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in s, 2 * (‖P x‖ * (‖Q x‖ * K₀ x)) := by
        apply integral_mono_ae (hI ((hF.star.mul (hK.comp (continuous_id.sub continuous_const))).norm))
          (hIp.const_mul 2)
        filter_upwards [b1_nnd_ae a s] with x hx
        change ‖(starRingEnd ℂ) (F x) * K (x - a)‖ ≤ _
        rw [norm_mul, Complex.norm_conj, show ‖F x‖ = ‖P x‖ * ‖Q x‖ from norm_mul _ _]
        have hb := b1_kernel hX hH hx
        change ‖K (x - a)‖ ≤ 2 * K₀ x at hb
        nlinarith [mul_le_mul_of_nonneg_left hb (mul_nonneg (norm_nonneg (P x)) (norm_nonneg (Q x)))]
      _ ≤ _ := by
        rw [integral_const_mul, mul_assoc]
        have htwo : (0 : ℝ) ≤ 2 := by norm_num
        refine mul_le_mul_of_nonneg_left ((b1_integral_cs hpowP hPow
          hP.norm.aestronglyMeasurable (hQ.norm.measurable.mul hK₀m).aestronglyMeasurable
          (fun _ => norm_nonneg _) (fun x => mul_nonneg (norm_nonneg _) (hK₀ x))).trans ?_) htwo
        calc
          _ ≤ Real.sqrt E * Real.sqrt (M ^ 2) := by gcongr
          _ = _ := by rw [Real.sqrt_sq hM]
  have hCenergy : ((∑ k ∈ W, ‖C k‖ ^ 2 : ℝ) : ℂ) = ∫ x in s, F x * G x := by
    have he (k : ℕ) : ((‖C k‖ ^ 2 : ℝ) : ℂ) =
        ∫ x in s, (F x * phase (-(2 * (k : ℝ)) * x)) * (starRingEnd ℂ) (C k) := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', integral_mul_const]
      congr 1
      simp only [C, arcCoeff, F, P, Q, Nat.cast_mul, Nat.cast_ofNat]
    unfold G
    rw [Complex.ofReal_sum]
    simp_rw [he, mul_sum]
    rw [integral_finsetSum]
    · apply sum_congr rfl
      intro k _
      apply integral_congr_ae
      filter_upwards with x
      ring
    · intro k _
      apply hI
      unfold phase LeanLab.PNTPort.LargeSieve.e
      fun_prop
  have hmain : (∑ k ∈ W, ‖C k‖ ^ 2) ≤ E * (2 * Real.sqrt E * M) := by
    have hpos : 0 ≤ ∑ k ∈ W, ‖C k‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    calc
      _ = ‖((∑ k ∈ W, ‖C k‖ ^ 2 : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hpos]
      _ = _ := congrArg norm hCenergy
      _ ≤ ∫ x in s, ‖F x * G x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in s, ‖F x‖ * (2 * Real.sqrt E * M) := by
        refine integral_mono_ae (hI (hF.mul hG).norm) ((hI hF.norm).mul_const _) ?_
        filter_upwards with x
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hmK x) (norm_nonneg _)
      _ = (∫ x in s, ‖F x‖) * (2 * Real.sqrt E * M) := integral_mul_const _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hFmass (by positivity)
  change (∑ k ∈ W, ‖C k‖ ^ 2) ≤ 2 * E ^ (3 / 2 : ℝ) * M
  refine hmain.trans_eq ?_
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hE (by norm_num),
    Real.rpow_one, ← Real.sqrt_eq_rpow]
  ring

end LeanLab.Halupczok2012.BrunTitchmarsh831

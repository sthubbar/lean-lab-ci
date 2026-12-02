/-
A test of the lower length endpoint of Lemma 3.1 in P0088.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.LowH628

import LeanLab.KumchevLiu2007.Prep1122KLLemma31Cases

namespace LeanLab.KumchevLiu2007.Task768

open Real Complex MeasureTheory Filter Task556a
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 10 Lemma 3.1. When t is at least h squared and h is
positive, the interval from t to t plus h contains at most one square. -/
theorem endpoint_square_card (S : Finset ℕ) {h t : ℝ} (hh : 0 < h) (ht : h ^ 2 ≤ t) :
    (S.filter (fun k : ℕ => t < (k : ℝ) ^ 2 ∧ (k : ℝ) ^ 2 ≤ t + h)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  have gap : ∀ j k : ℕ, t < (j : ℝ) ^ 2 → (k : ℝ) ^ 2 ≤ t + h → j < k → False := by
    intro j k hj hk hjk
    have hj' : h < (j : ℝ) := (sq_lt_sq₀ hh.le (by positivity)).mp (ht.trans_lt hj)
    have hjk' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
    have hs : ((j : ℝ) + 1) ^ 2 ≤ (k : ℝ) ^ 2 := by gcongr
    nlinarith
  intro j hj k hk
  obtain ⟨_, hj1, hj2⟩ := Finset.mem_filter.mp hj
  obtain ⟨_, hk1, hk2⟩ := Finset.mem_filter.mp hk
  rcases lt_trichotomy j k with h | h | h
  · exact (gap j k hj1 hk2 h).elim
  · exact h
  · exact (gap k j hk1 hj2 h).elim

/-- P0088 page 10 Lemma 3.1 at its square root endpoint. For x equal
to the square of four N and y equal to four N, the contribution from
squares with roots strictly above four N and at most five N gives at
least four N squared. The phase can be arbitrary of norm one. -/
theorem endpoint_square_energy (N : ℕ) (hN : 0 < N) (c : ℕ → ℂ)
    (hc : ∀ k, ‖c k‖ = 1) :
    let h := 4 * (N : ℝ)
    let x := h ^ 2
    h * N ≤ ∫ t in x..2 * x,
      ‖∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
        (fun k : ℕ => t < (k : ℝ) ^ 2 ∧ (k : ℝ) ^ 2 ≤ t + h), c k‖ ^ 2 := by
  let h := 4 * (N : ℝ)
  let x := h ^ 2
  let S := Finset.Ioc (4 * N) (5 * N)
  let T := Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hh : 0 < h := by dsimp [h]; positivity
  have hx : 0 < x := sq_pos_of_pos hh
  have h1 : 1 ≤ h := by
    have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp [h]
    linarith
  have hsupport : ∀ k ∈ S, x + h ≤ (k : ℝ) ^ 2 ∧ (k : ℝ) ^ 2 ≤ 2 * x := by
    intro k hk
    obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hk
    have hl' : h + 1 ≤ (k : ℝ) := by dsimp [h]; exact_mod_cast hl
    have hu' : (k : ℝ) ≤ 5 * N := by exact_mod_cast hu
    have hl2 : (h + 1) ^ 2 ≤ (k : ℝ) ^ 2 := by gcongr
    have hu2 : (k : ℝ) ^ 2 ≤ (5 * (N : ℝ)) ^ 2 := by gcongr
    constructor
    · dsimp [x]; nlinarith
    · dsimp [x,h]; nlinarith [sq_nonneg (N : ℝ)]
  have hsub : S ⊆ T := by
    intro k hk
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.le_floor
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    linarith [(hsupport k hk).2]
  have hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → h ≤ |(i : ℝ) ^ 2 - (j : ℝ) ^ 2| := by
    have step : ∀ i ∈ S, ∀ j : ℕ, i < j → h ≤ (j : ℝ)^2 - (i : ℝ)^2 := by
      intro i hi j hij
      have hlo : h < (i : ℝ) := by dsimp [h]; exact_mod_cast (Finset.mem_Ioc.mp hi).1
      have hstep : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
      have hsq : ((i : ℝ) + 1)^2 ≤ (j : ℝ)^2 := by gcongr
      nlinarith
    intro i hi j hj hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · rw [abs_sub_comm]; exact (step i hi j hl).trans (le_abs_self _)
    · exact (step j hj i hl).trans (le_abs_self _)
  have he := Task634.frequencyWindow_energy_interval S c (fun k : ℕ => (k : ℝ) ^ 2)
    h (x + h) (2 * x) hh.le (by dsimp [x]; nlinarith [mul_nonneg hh.le (sub_nonneg.mpr h1)]) hsupport
  rw [Task628.separated_frequency_energy S c _ hh hsep, add_sub_cancel_right] at he
  have hcard : S.card = N := by dsimp [S]; rw [Nat.card_Ioc]; omega
  simp only [hc, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at he
  dsimp only
  change h * N ≤ _
  rw [he]
  apply intervalIntegral.integral_mono_on (by linarith)
    (Eq33RouteD.short_sum_sq_intervalIntegrable S c h _ _)
    (Eq33RouteD.short_sum_sq_intervalIntegrable T c h _ _)
  intro t ht
  let w := fun k : ℕ => t < (k : ℝ) ^ 2 ∧ (k : ℝ) ^ 2 ≤ t + h
  change ‖∑ k ∈ S.filter w, c k‖ ^ 2 ≤ ‖∑ k ∈ T.filter w, c k‖ ^ 2
  have hst := Finset.filter_subset_filter w hsub
  by_cases hne : (S.filter w).Nonempty
  · obtain ⟨k, hk⟩ := hne
    have hone := Finset.card_le_one.mp (endpoint_square_card T hh ht.1)
    have heq : S.filter w = T.filter w := Finset.Subset.antisymm hst (by
      intro i hi
      have hik := hone i hi k (hst hk)
      simpa only [hik] using hk)
    rw [heq]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- P0088 page 10 display 41. At x equal to sixteen n to the fourth,
y equal to four n squared, q equal to n, and numerator and M equal to
one, the rational approximation and dyadic length restrictions hold at
every sufficiently large n. The logarithm can exceed any fixed bound. -/
theorem endpoint_rational_parameters (B D : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let h := 4 * (n : ℝ) ^ 2
      let x := h ^ 2
      D < Real.log x ∧ Real.log x ^ B ≤ n ∧ (n : ℝ) ≤ h / Real.log x ^ B ∧
        1 ≤ x ^ (1 / 4 : ℝ) / Real.log x ^ B := by
  have ht : Tendsto (fun n : ℕ => (4 * (n : ℝ) ^ 2) ^ 2) atTop atTop := by
    apply tendsto_atTop_mono' atTop (f₁ := fun n : ℕ => (n : ℝ)) _ tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn2 : (n : ℝ) ≤ (n : ℝ)^2 := by nlinarith [sq_nonneg ((n : ℝ) - 1)]
    have hh : 1 ≤ 4 * (n : ℝ)^2 := by linarith
    nlinarith [sq_nonneg (4 * (n : ℝ)^2 - 1)]
  have hs := (isLittleO_log_rpow_rpow_atTop B (by norm_num : (0 : ℝ) < 1 / 4)).bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [ht.eventually hs, (Real.tendsto_log_atTop.comp ht).eventually
    (eventually_gt_atTop D), eventually_ge_atTop (1 : ℕ)] with n hs hD hn
  let h := 4 * (n : ℝ) ^ 2
  let x := h ^ 2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn1
  have hx1 : 1 < x := by
    have hn2 : 1 ≤ (n : ℝ)^2 := one_le_pow₀ hn1
    have hh : 4 ≤ h := by dsimp [h]; linarith
    dsimp [x]; nlinarith [sq_nonneg (h-1)]
  have hL := Real.log_pos hx1
  have hP := Real.rpow_pos_of_pos hL B
  have hquarter : x ^ (1 / 4 : ℝ) = 2 * n := by
    have hx : x = (2 * (n : ℝ))^4 := by dsimp [x,h]; ring
    rw [hx, ← Real.rpow_natCast (2 * (n : ℝ)) 4, ← Real.rpow_mul (by positivity)]
    norm_num
  change ‖Real.log x ^ B‖ ≤ 1 / 2 * ‖x ^ (1 / 4 : ℝ)‖ at hs
  rw [Real.norm_of_nonneg hP.le, hquarter, Real.norm_of_nonneg (by positivity)] at hs
  have hPn : Real.log x ^ B ≤ n := by linarith
  refine ⟨hD, hPn, (le_div_iff₀ hP).mpr ?_, (le_div_iff₀ hP).mpr ?_⟩
  · change (n : ℝ) * Real.log x ^ B ≤ h
    dsimp [h]
    nlinarith [mul_le_mul_of_nonneg_left hPn hn0.le, sq_nonneg (n : ℝ)]
  · change 1 * Real.log x ^ B ≤ x ^ (1 / 4 : ℝ)
    rw [one_mul, hquarter]
    linarith

/-- QUESTION. P0088 page 10 Lemma 3.1 tested at y equal to square root x.
The exact sealed uniform estimate fails at A and c equal to one. This
test concerns the lower endpoint of that lemma. -/
theorem lemma31_endpoint_fails : ¬ (type_of% @Prep1122KLLemma31Cases.lemma31) := by
  intro bad
  obtain ⟨B, hB, h⟩ := bad 1 1 one_pos one_pos
  obtain ⟨C, x0, hC, hx0, h⟩ := h B le_rfl
  obtain ⟨n, hn, hpar⟩ := ((tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (max x0 2))).and (endpoint_rational_parameters B (4*C))).exists
  obtain ⟨hlog, hqlo, hqhi, hM⟩ := hpar
  have hn2 : (2 : ℝ) ≤ n := (le_max_right _ _).trans hn
  have hnpos : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
  let N := n^2
  let y := 4 * (N : ℝ)
  let x := y^2
  have hN : 0 < N := pow_pos hnpos _
  have hNeq : (N : ℝ) = (n : ℝ)^2 := by dsimp [N]; norm_cast
  have hy : y = 4 * (n : ℝ)^2 := by unfold y; rw [hNeq]
  have hx : x = (4 * (n : ℝ)^2)^2 := by unfold x; rw [hy]
  have hny : (n : ℝ) ≤ y := by rw [hy]; nlinarith [sq_nonneg ((n : ℝ)-1)]
  have hy1 : 1 < y := by linarith
  have hyx : y ≤ x := by dsimp [x]; nlinarith [sq_nonneg (y-1)]
  have hx0' : x0 ≤ x := ((le_max_left _ _).trans hn).trans (hny.trans hyx)
  have hlog' : 4*C < Real.log x := by simpa only [hx] using hlog
  have hP : Real.log x ^ B ≤ n := by simpa only [hx] using hqlo
  have hq : (n : ℝ) ≤ y / Real.log x ^ B := by simpa only [hx, hy] using hqhi
  have hM' : 1 ≤ x ^ (1 / 4 : ℝ) / Real.log x ^ B := by simpa only [hx] using hM
  let α : ℝ := 1 / (n : ℝ)
  have hα : |α - ((1 : ℤ) : ℝ) / (n : ℝ)| < 1 / (n : ℝ)^2 := by
    dsimp [α]
    simp only [Int.cast_one, sub_self, abs_zero]
    positivity
  have hweights : ∀ m : ℕ, m ≠ 0 → ‖(1 : ℂ)‖ ≤ (m.divisors.card : ℝ) ^ (1 : ℝ) := by
    intro m hm
    simp only [norm_one, Real.rpow_one]
    exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm⟩)
  have hub := h x y hx0' (by dsimp [x]; rw [Real.sqrt_sq (by linarith : 0 ≤ y)])
    hyx α n 1 isCoprime_one_left hP hq hα (fun _ => 1) hweights 1 le_rfl hM'
  have hout : (Finset.range (⌊2 * (1 : ℝ)⌋₊ + 1)).filter
      (fun m : ℕ => (1 : ℝ) ≤ m ∧ (m : ℝ) < 2 * 1) = {1} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    norm_num
    omega
  simp only [hout, Finset.sum_singleton, one_mul, Real.rpow_one] at hub
  have hlow := endpoint_square_energy N hN
    (fun k : ℕ => (fourier ((k^2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)) : ℂ))
    (fun k => by rw [fourier_apply, Circle.norm_coe])
  have hboth := hlow.trans hub
  have hL : 0 < Real.log x := by linarith
  have hbad := (le_div_iff₀ hL).mp hboth
  have hlt := mul_lt_mul_of_pos_left hlog' (mul_pos (by linarith : 0 < y)
    (by exact_mod_cast hN : 0 < (N : ℝ)))
  change y * (N : ℝ) * Real.log x ≤ C * y^2 at hbad
  have hid : y * (N : ℝ) * (4 * C) = C * y^2 := by dsimp [y]; ring
  linarith

/-- P0088 page 11 Lemma 3.4. Its rough cutoff forces y to exceed the
endpoint of page 10 Lemma 3.1 by at least twice the square of the
logarithmic cutoff. -/
theorem lemma34_cutoff_forces_length {x y z B : ℝ} (hx : 1 < x)
    (hz : 2 ≤ z) (hcut : z ≤ y / Real.sqrt x / Real.log x ^ (2 * B)) :
    2 * Real.sqrt x * Real.log x ^ (2 * B) ≤ y := by
  have hL := Real.rpow_pos_of_pos (Real.log_pos hx) (2 * B)
  have hs := Real.sqrt_pos.mpr (zero_lt_one.trans hx)
  have h := (le_div_iff₀ hs).mp ((le_div_iff₀ hL).mp (hz.trans hcut))
  simpa only [mul_right_comm] using h

end LeanLab.KumchevLiu2007.Task768

#print axioms LeanLab.KumchevLiu2007.Task768.endpoint_square_card
#print axioms LeanLab.KumchevLiu2007.Task768.endpoint_square_energy
#print axioms LeanLab.KumchevLiu2007.Task768.endpoint_rational_parameters
#print axioms LeanLab.KumchevLiu2007.Task768.lemma31_endpoint_fails

#print axioms LeanLab.KumchevLiu2007.Task768.lemma34_cutoff_forces_length

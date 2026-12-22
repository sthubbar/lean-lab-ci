/-
Jia 1996, Lemma 27, pages 280 and 281, with display 40 and Lemma 21, pages 261, 262 and 270.
Source https://doi.org/10.4064/aa-77-3-207-287.
AI wrote the Lean code. Goldbach is open.
Split of Decomp564a.rough30_to_integral into four OPEN leaves and a proved assembly.
The integrand of inner30 is Buchstab's function omega of s = (1 + log (s - 1)) / s on 2 <= s <= 3,
with p = Y^t, q = Y^u and s = (1 - t - u) / u, so that s - 1 = (1 - t) / u - 2.
The leaves are: the Buchstab count for one pair p, q; the prime double sum as a Riemann sum
of the inner30 integral; a Mertens bound for the reciprocal double sum; and the identification
of region label 30 with the five inequalities of region 30 in Jia's table.
-/
import LeanLab.Languasco2004.Model564
import LeanLab.Languasco2004.Decomp564a_rough30_Mertens
import LeanLab.Languasco2004.Decomp564a_rough30_Helpers

namespace LeanLab.Languasco2004.Decomp564aRoughLeaves
open Finset Real Decomp279a Decomp316a Decomp316c GroupSplit548 Model564 Numeric30_548
noncomputable section
attribute [local instance] Classical.propDecidable

/-- LEAF: Jia page 263 display 48 with the Buchstab asymptotic quoted on page 281, Lemma 27.
Class HARD.
For primes p, q in region 30 of Jia's table, the count of q rough integers a in Y < a <= 2Y
with p q dividing a is at least omega of s times Y / (p q log q), here written as
(1 + log (s - 1)) / log (Y / (p q)) with s = log (Y / (p q)) / log q, up to delta Y / (p q log Y).
On region 30, s lies near 2.87, inside 2 <= s <= 3 where omega has this closed form. -/
theorem leaf_buchstab_region30 (δ : ℝ) (hδ : 0 < δ) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ p q : ℕ, p.Prime → q.Prime →
      (Y ^ (34 / 99 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (1649 / 4752 : ℝ) ∧
        (p : ℝ) ^ (-2 : ℝ) * Y ^ (85 / 99 : ℝ) < (q : ℝ) ∧
        (q : ℝ) < (p : ℝ) ^ (-58 / 49 : ℝ) * Y ^ (85 / 147 : ℝ)) →
      Y / ((p : ℝ) * q) *
          ((1 + Real.log (Real.log (Y / ((p : ℝ) * q)) / Real.log q - 1)) /
            Real.log (Y / ((p : ℝ) * q)))
        - δ * Y / ((p : ℝ) * q * Real.log Y) ≤ (roughCount Y (p * q) q : ℝ) := by
  obtain ⟨C, hC, hdens⟩ := LeanLab.Languasco2004.ModelCount583.rough_density_actual
    (1/10) 2 (by norm_num) (by norm_num)
  set E0 : ℝ := 2 * C + 200 * Real.log 2 + 10 with hE0def
  set T : ℝ := max (max 1000 (C + 1)) (E0 / δ) with hTdef
  have h1000T : (1000 : ℝ) ≤ T := le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨Real.exp T, ?_⟩
  intro Y hY p q hp hq hR
  obtain ⟨hR0, hR1, hR2, hR3⟩ := hR
  have hTle : T ≤ Real.log Y := by
    have h := Real.log_le_log (Real.exp_pos T) hY
    rwa [Real.log_exp] at h
  have hlog1000 : 1000 ≤ Real.log Y := by linarith
  have hlogpos : 0 < Real.log Y := by linarith
  have hY1 : 1 < Y := by
    have h : (1 : ℝ) < Real.exp T := by
      have := Real.add_one_lt_exp (x := T) (by linarith)
      linarith
    exact h.trans_le hY
  have hCY : C ≤ Y := by
    have h1 : T + 1 ≤ Real.exp T := by
      have := Real.add_one_le_exp T
      linarith
    have h2 : C + 1 ≤ T := by
      have := le_max_right 1000 (C + 1)
      have := le_max_left (max 1000 (C + 1)) (E0 / δ)
      rw [hTdef]; linarith
    have h3 : Real.exp T ≤ Y := hY
    linarith
  have hE0le : E0 ≤ δ * T := by
    have hdiv : E0 / δ ≤ T := by
      rw [hTdef]; exact le_max_right _ _
    have := (div_le_iff₀ hδ).mp hdiv
    linarith
  have hpair := rough30_pair_lower C hC hdens Y hY1 hlog1000 hCY p q hp hq hR0 hR1 hR2 hR3
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hYpos : 0 < Y := by linarith
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hform := buchstab_main_formula_eq Y (p:ℝ) q hYpos hp0 hq0 hq1
    (region30_s_bounds Y hY1 p q hp hq hR0 hR1 hR2 hR3).1
    (region30_s_bounds Y hY1 p q hp hq hR0 hR1 hR2 hR3).2
  have herr : (2 * C + 200 * Real.log 2 + 10) * (Y / ((p : ℝ) * q)) /
      (Real.log Y) ^ 2 ≤ δ * Y / ((p : ℝ) * q * Real.log Y) := by
    have hL : 0 < Real.log Y := hlogpos
    have hdiv : E0 / Real.log Y ≤ δ := by
      rw [div_le_iff₀ hL]
      have := le_trans hE0le (mul_le_mul_of_nonneg_left hTle hδ.le)
      linarith
    have hX : 0 ≤ Y / ((p : ℝ) * q) := by positivity
    have hE0eq : E0 = 2 * C + 200 * Real.log 2 + 10 := hE0def
    calc (2 * C + 200 * Real.log 2 + 10) * (Y / ((p : ℝ) * q)) / (Real.log Y) ^ 2
        = E0 * (Y / ((p : ℝ) * q)) / (Real.log Y * Real.log Y) := by
          rw [hE0eq]; ring
      _ = (E0 / Real.log Y) * ((Y / ((p : ℝ) * q)) / Real.log Y) := by field_simp
      _ ≤ δ * ((Y / ((p : ℝ) * q)) / Real.log Y) :=
          mul_le_mul_of_nonneg_right hdiv (div_nonneg hX hL.le)
      _ = δ * Y / ((p : ℝ) * q * Real.log Y) := by field_simp
  rw [← hform] at hpair
  linarith [hpair, herr]

private lemma rough30_term_rewrite (Y p q L : ℝ) (hY : 0 < Y) (hp : 0 < p) (hq : 0 < q)
    (hq1 : 1 < q) (hL : L = Real.log Y) (hLpos : 0 < L)
    (hD : 1 - Real.log p / L - Real.log q / L ≠ 0) :
    (1 + Real.log (Real.log (Y / (p * q)) / Real.log q - 1)) /
        Real.log (Y / (p * q)) / (p * q)
      = (1 + Real.log ((1 - Real.log p / L) / (Real.log q / L) - 2)) /
        ((1 - Real.log p / L - Real.log q / L) * L * (p * q)) := by
  have hpq : 0 < p * q := mul_pos hp hq
  have hlogq : 0 < Real.log q := Real.log_pos hq1
  have hlogYpq : Real.log (Y / (p * q)) = L * (1 - Real.log p / L - Real.log q / L) := by
    have hlogYne : Real.log Y ≠ 0 := by rw [← hL]; exact hLpos.ne'
    rw [Real.log_div hY.ne' hpq.ne', Real.log_mul hp.ne' hq.ne', hL]
    field_simp [hlogYne]; ring
  have hs : Real.log (Y / (p * q)) / Real.log q - 1 =
      (1 - Real.log p / L) / (Real.log q / L) - 2 := by
    rw [hlogYpq]
    field_simp [hLpos.ne', hlogq.ne']
    ring
  rw [hs, hlogYpq]
  have hu : Real.log q / L ≠ 0 := by positivity
  field_simp [hLpos.ne', hpq.ne', hu, hD]

private lemma rough30_q_bounds_iff (Y : ℝ) (hY : 0 < Y) (p q : ℕ) (hp : 0 < (p:ℝ))
    (hpY : (p:ℝ) = Y ^ (Real.log (p:ℝ) / Real.log Y)) :
    ((p:ℝ) ^ (-2 : ℝ) * Y ^ (85 / 99 : ℝ) < (q : ℝ) ∧
        (q : ℝ) < (p : ℝ) ^ (-58 / 49 : ℝ) * Y ^ (85 / 147 : ℝ))
      ↔ (⌊Y ^ (85 / 99 - 2 * (Real.log (p:ℝ) / Real.log Y))⌋₊ < q ∧
          q ≤ Nat.ceil (Y ^ (85 / 147 - 58 / 49 * (Real.log (p:ℝ) / Real.log Y))) - 1) := by
  have hpow1 : (p:ℝ) ^ (-2 : ℝ) * Y ^ (85 / 99 : ℝ) =
      Y ^ (85 / 99 - 2 * (Real.log (p:ℝ) / Real.log Y)) := by
    conv_lhs => rw [hpY]
    rw [← Real.rpow_mul hY.le, ← Real.rpow_add hY]
    congr 1; ring
  have hpow2 : (p:ℝ) ^ (-58 / 49 : ℝ) * Y ^ (85 / 147 : ℝ) =
      Y ^ (85 / 147 - 58 / 49 * (Real.log (p:ℝ) / Real.log Y)) := by
    conv_lhs => rw [hpY]
    rw [← Real.rpow_mul hY.le, ← Real.rpow_add hY]
    congr 1; ring
  rw [hpow1, hpow2]
  have hApos : 0 ≤ Y ^ (85 / 99 - 2 * (Real.log (p:ℝ) / Real.log Y)) := Real.rpow_nonneg hY.le _
  have hBpos : 0 < Y ^ (85 / 147 - 58 / 49 * (Real.log (p:ℝ) / Real.log Y)) :=
    Real.rpow_pos_of_pos hY _
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · exact (Nat.floor_lt hApos).mpr h1
    · have hlt : q < Nat.ceil (Y ^ (85 / 147 - 58 / 49 * (Real.log (p:ℝ) / Real.log Y))) :=
        (Nat.lt_ceil).mpr h2
      have hpos : 0 < Nat.ceil (Y ^ (85 / 147 - 58 / 49 * (Real.log (p:ℝ) / Real.log Y))) :=
        Nat.ceil_pos.mpr hBpos
      omega
  · rintro ⟨h1, h2⟩
    constructor
    · exact (Nat.floor_lt hApos).mp h1
    · have hpos : 0 < Nat.ceil (Y ^ (85 / 147 - 58 / 49 * (Real.log (p:ℝ) / Real.log Y))) :=
        Nat.ceil_pos.mpr hBpos
      have hlt : q < Nat.ceil (Y ^ (85 / 147 - 58 / 49 * (Real.log (p:ℝ) / Real.log Y))) := by omega
      exact (Nat.lt_ceil).mp hlt

set_option maxHeartbeats 4000000 in
/-- LEAF: Jia page 281, Lemma 27, the prime number theorem applied twice to the region 30 sum.
Class HARD.
With p = Y^t and q = Y^u, the double sum over primes of the Buchstab weight divided by p q is a
Riemann sum for the source integral inner30 over 34/99 <= t <= 1649/4752, divided by log Y. -/
theorem leaf_prime_sum_region30 (δ : ℝ) (hδ : 0 < δ) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      ((∫ t in (34 / 99 : ℝ)..(1649 / 4752), inner30 t) - δ) / Real.log Y ≤
        ∑ p ∈ range (⌊2 * Y⌋₊ + 1), ∑ q ∈ range (⌊2 * Y⌋₊ + 1),
          if p.Prime ∧ q.Prime ∧
            (Y ^ (34 / 99 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (1649 / 4752 : ℝ) ∧
              (p : ℝ) ^ (-2 : ℝ) * Y ^ (85 / 99 : ℝ) < (q : ℝ) ∧
              (q : ℝ) < (p : ℝ) ^ (-58 / 49 : ℝ) * Y ^ (85 / 147 : ℝ))
          then (1 + Real.log (Real.log (Y / ((p : ℝ) * q)) / Real.log q - 1)) /
              Real.log (Y / ((p : ℝ) * q)) / ((p : ℝ) * q)
          else 0 := by
  obtain ⟨B, C1, hBpos, hC1pos, hBbound, hClip⟩ := inner30_product_lipschitz
  obtain ⟨Kh, Mh, hKh, hMh, hHb, hHl, hPb, hPl⟩ := d30_lipschitz_data
  set ε : ℝ := min (1/2000) (δ / (300 * (B + 1))) with hεdef
  have hεpos : 0 < ε := by
    rw [hεdef]; apply lt_min (by norm_num); positivity
  have hε2 : ε ≤ 1/2000 := le_trans (min_le_left _ _) le_rfl
  have hεB : ε * B ≤ δ / 100 := by
    have h1 : ε ≤ δ / (300 * (B + 1)) := min_le_right _ _
    have h2 : δ / (300 * (B + 1)) * B ≤ δ / 100 := by
      rw [div_mul_eq_mul_div]
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 100)]
      nlinarith [hδ, hBpos]
    exact le_trans (mul_le_mul_of_nonneg_right h1 hBpos.le) h2
  let hfun : ℝ → ℝ → ℝ := fun t u => (1 + Real.log ((1 - t) / u - 2)) / (1 - t - u)
  have hfun_b : ∀ z ∈ Set.Icc (34/99:ℝ) (1649/4752:ℝ) ×ˢ Set.Icc (3/20:ℝ) (1/5:ℝ),
      |hfun z.1 z.2| ≤ Mh := by intro z hz; exact hHb z hz
  have hfun_l : ∀ z ∈ Set.Icc (34/99:ℝ) (1649/4752:ℝ) ×ˢ Set.Icc (3/20:ℝ) (1/5:ℝ),
      ∀ w ∈ Set.Icc (34/99:ℝ) (1649/4752:ℝ) ×ˢ Set.Icc (3/20:ℝ) (1/5:ℝ),
        |hfun z.1 z.2 - hfun w.1 w.2| ≤ Kh * dist z w := by
    intro z hz w hw; exact hHl z hz w hw
  have hfun_c : ∀ t : ℝ, 34/99 ≤ t → t ≤ 1649/4752 →
      ContinuousOn (fun u : ℝ => hfun t u) (Set.Icc (3/20:ℝ) (1/5:ℝ)) := by
    intro t ht0 ht1
    have hmap : Set.MapsTo (fun u : ℝ => (t, u)) (Set.Icc (3/20:ℝ) (1/5:ℝ))
        (Set.Icc (34/99:ℝ) (1649/4752:ℝ) ×ˢ Set.Icc (3/20:ℝ) (1/5:ℝ)) :=
      fun u hu => ⟨⟨ht0, ht1⟩, hu⟩
    have hpcont : ContinuousOn (fun u : ℝ => (t, u)) (Set.Icc (3/20:ℝ) (1/5:ℝ)) :=
      ContinuousOn.prodMk continuousOn_const continuousOn_id
    exact d30_h_contDiff.continuousOn.comp hpcont hmap
  obtain ⟨Cerr, hCerrpos, Yin, hInnerApprox⟩ :=
    inner_prime_approx_uniform Kh Mh ε hKh hMh hεpos hε2 hfun hfun_b hfun_l hfun_c
  obtain ⟨Cout, hCoutpos, Yout, hOuterApprox⟩ := outer_prime_approx ε hεpos hε2
  obtain ⟨Krec, Yrec, hRec⟩ :=
    LeanLab.Languasco2004.Decomp564aRoughMertens.prime_reciprocal_window
      (34/99 + ε) (1649/4752) (by positivity) (by norm_num; linarith [hε2])
  set K : ℝ := max Krec 0 with hKdef
  have hKnonneg : 0 ≤ K := le_max_right _ _
  set R : ℝ := max (max (max Yin Yout) Yrec) 1 with hRdef
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set T : ℝ := max (max (Real.log R) 1000000) (3 * (Cout + Cerr * K + 2) / δ) with hTdef
  refine ⟨Real.exp T, ?_⟩
  intro Y hY
  have hTpos : 0 < T := by
    have : (1000000:ℝ) ≤ T := le_trans (le_max_right (Real.log R) 1000000) (le_max_left _ _)
    linarith
  have hY1 : 1 < Y := by
    have : (1:ℝ) < Real.exp T := by
      have := Real.add_one_lt_exp (x := T) hTpos.ne'; linarith
    exact this.trans_le hY
  have hYpos : 0 < Y := by linarith
  have hLleT : T ≤ Real.log Y := by
    have h := Real.log_le_log (Real.exp_pos T) hY; rwa [Real.log_exp] at h
  set L : ℝ := Real.log Y with hLdef
  have hLpos : 0 < L := by rw [hLdef]; exact Real.log_pos hY1
  have hLbig : 10000 ≤ L := by
    have : (1000000:ℝ) ≤ L := by
      rw [hLdef]; exact le_trans (le_max_right (Real.log R) 1000000) (le_trans (le_max_left _ _) hLleT)
    linarith
  have hLfactor : 3 * (Cout + Cerr * K + 2) / δ ≤ L := by
    rw [hLdef]; exact le_trans (le_max_right _ _) hLleT
  have hlogRle : Real.log R ≤ L := by
    rw [hLdef]; exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hLleT)
  have hRle : R ≤ Y := by
    have hYeq : Y = Real.exp L := by rw [hLdef, Real.exp_log hYpos]
    rw [hYeq, ← Real.exp_log hRpos]
    exact Real.exp_le_exp.mpr hlogRle
  have hYin : Yin ≤ Y := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hRle
  have hYout : Yout ≤ Y := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hRle
  have hYrec : Yrec ≤ Y := le_trans (le_trans (le_max_right (max Yin Yout) Yrec) (le_max_left _ _)) hRle
  set Tlo : ℝ := 34/99 + ε with hTlodef
  set Thi : ℝ := 1649/4752 with hThidef
  have hTlo0 : 0 < Tlo := by rw [hTlodef]; linarith
  have hTle : Tlo ≤ Thi := by rw [hTlodef, hThidef]; nlinarith [hε2]
  set M : ℕ := ⌊2 * Y⌋₊ + 1 with hMdef
  set Lp : ℕ := ⌊Y ^ Tlo⌋₊ with hLpdef
  set Vp : ℕ := ⌊Y ^ Thi⌋₊ with hVpdef
  obtain ⟨hLp2, hLplo, hLphi⟩ := floor_power_log_bounds30 Y Tlo hY1 (by rw [hTlodef]; linarith [hεpos]) hLbig
  obtain ⟨hVp2, hVplo, hVphi⟩ := floor_power_log_bounds30 Y Thi hY1 (by rw [hThidef]; norm_num) hLbig
  have hLppos : (0:ℝ) < Lp := by exact_mod_cast (by omega : 0 < Lp)
  have hVppos : (0:ℝ) < Vp := by exact_mod_cast (by omega : 0 < Vp)
  -- expression of the target sum
  set S : ℝ := ∑ p ∈ range (⌊2 * Y⌋₊ + 1), ∑ q ∈ range (⌊2 * Y⌋₊ + 1),
      if p.Prime ∧ q.Prime ∧
        (Y ^ (34 / 99 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (1649 / 4752 : ℝ) ∧
          (p : ℝ) ^ (-2 : ℝ) * Y ^ (85 / 99 : ℝ) < (q : ℝ) ∧
          (q : ℝ) < (p : ℝ) ^ (-58 / 49 : ℝ) * Y ^ (85 / 147 : ℝ))
      then (1 + Real.log (Real.log (Y / ((p : ℝ) * q)) / Real.log q - 1)) /
          Real.log (Y / ((p : ℝ) * q)) / ((p : ℝ) * q)
      else 0 with hSdef
  suffices hgoal : ((∫ t in (34 / 99 : ℝ)..(1649 / 4752), inner30 t) - δ) / L ≤ S by
    simpa [hLdef] using hgoal
  -- every summand is nonnegative
  have hterm_nonneg : ∀ p q : ℕ, 0 ≤
      (if p.Prime ∧ q.Prime ∧
        (Y ^ (34 / 99 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (1649 / 4752 : ℝ) ∧
          (p : ℝ) ^ (-2 : ℝ) * Y ^ (85 / 99 : ℝ) < (q : ℝ) ∧
          (q : ℝ) < (p : ℝ) ^ (-58 / 49 : ℝ) * Y ^ (85 / 147 : ℝ))
      then (1 + Real.log (Real.log (Y / ((p : ℝ) * q)) / Real.log q - 1)) /
          Real.log (Y / ((p : ℝ) * q)) / ((p : ℝ) * q)
      else 0) := by
    intro p q
    by_cases hc : p.Prime ∧ q.Prime ∧
        (Y ^ (34 / 99 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (1649 / 4752 : ℝ) ∧
          (p : ℝ) ^ (-2 : ℝ) * Y ^ (85 / 99 : ℝ) < (q : ℝ) ∧
          (q : ℝ) < (p : ℝ) ^ (-58 / 49 : ℝ) * Y ^ (85 / 147 : ℝ))
    · rw [if_pos hc]
      rcases hc with ⟨hpp, hqq, hR0, hR1, hR2, hR3⟩
      have hs := region30_s_bounds Y hY1 p q hpp hqq hR0 hR1 hR2 hR3
      have hq1 : (1 : ℝ) < q := by exact_mod_cast hqq.one_lt
      have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hq1
      have hs2 := hs.1
      have hlogYpq : 0 < Real.log (Y / ((p : ℝ) * q)) := by
        have := (le_div_iff₀ hlogq).mp hs2
        linarith
      have harg : 0 ≤ Real.log (Real.log (Y / ((p : ℝ) * q)) / Real.log q - 1) :=
        Real.log_nonneg (by linarith)
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hqq.pos
      have hnum : 0 ≤ 1 + Real.log (Real.log (Y / ((p : ℝ) * q)) / Real.log q - 1) := by linarith
      exact div_nonneg (div_nonneg hnum hlogYpq.le) (mul_pos hp0 hq0).le
    · rw [if_neg hc]
  -- inner sum equality for p in the restricted prime interval
  have hpY_eq : ∀ p : ℕ, (0:ℝ) < p → (p:ℝ) = Y ^ (Real.log (p:ℝ) / L) := by
    intro p hp0
    have hlogYne : Real.log Y ≠ 0 := (Real.log_pos hY1).ne'
    rw [Real.rpow_def_of_pos hYpos]
    have harg : Real.log Y * (Real.log (p:ℝ) / L) = Real.log (p:ℝ) := by
      rw [hLdef]; field_simp [hlogYne]
    rw [harg, Real.exp_log hp0]
  have hinner_eq : ∀ p ∈ (Ioc Lp Vp).filter Nat.Prime,
      (∑ q ∈ range M, if p.Prime ∧ q.Prime ∧
        (Y ^ (34 / 99 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (1649 / 4752 : ℝ) ∧
          (p : ℝ) ^ (-2 : ℝ) * Y ^ (85 / 99 : ℝ) < (q : ℝ) ∧
          (q : ℝ) < (p : ℝ) ^ (-58 / 49 : ℝ) * Y ^ (85 / 147 : ℝ))
      then (1 + Real.log (Real.log (Y / ((p : ℝ) * q)) / Real.log q - 1)) /
          Real.log (Y / ((p : ℝ) * q)) / ((p : ℝ) * q)
      else 0)
      = (1 / ((p : ℝ) * L)) *
        (∑ q ∈ (Ioc ⌊Y ^ (85 / 99 - 2 * (Real.log (p:ℝ) / L))⌋₊
              (Nat.ceil (Y ^ (85 / 147 - 58 / 49 * (Real.log (p:ℝ) / L))) - 1)).filter Nat.Prime,
            hfun (Real.log (p:ℝ) / L) (Real.log (q:ℝ) / L) / (q : ℝ)) := by
    intro p hp_mem
    obtain ⟨hpI, hp_prime⟩ := mem_filter.mp hp_mem
    obtain ⟨hpL, hpV⟩ := mem_Ioc.mp hpI
    have hp0 : (0:ℝ) < p := by exact_mod_cast hp_prime.pos
    have hpY := hpY_eq p hp0
    have hpp_gt : Y ^ (34/99 : ℝ) < (p:ℝ) := by
      have h1 : Lp < p := hpL
      have h2 : Y ^ Tlo < (p:ℝ) := by
        have := (Nat.floor_lt (Real.rpow_nonneg hYpos.le Tlo)).mp h1
        simpa [hLpdef] using this
      have h3 : Y ^ (34/99 : ℝ) ≤ Y ^ Tlo := Real.rpow_le_rpow_of_exponent_le hY1.le (by rw [hTlodef]; linarith)
      linarith
    have hpp_le : (p:ℝ) ≤ Y ^ (1649/4752 : ℝ) := by
      have h1 : (p:ℝ) ≤ (Vp:ℝ) := by exact_mod_cast hpV
      have h2 : (Vp:ℝ) ≤ Y ^ Thi := by rw [hVpdef]; exact Nat.floor_le (Real.rpow_nonneg hYpos.le Thi)
      have h3 : Y ^ Thi ≤ Y ^ (1649/4752 : ℝ) := by rw [hThidef]
      linarith
    have hpoint : ∀ q ∈ range M,
        (if p.Prime ∧ q.Prime ∧
          (Y ^ (34 / 99 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (1649 / 4752 : ℝ) ∧
            (p : ℝ) ^ (-2 : ℝ) * Y ^ (85 / 99 : ℝ) < (q : ℝ) ∧
            (q : ℝ) < (p : ℝ) ^ (-58 / 49 : ℝ) * Y ^ (85 / 147 : ℝ))
        then (1 + Real.log (Real.log (Y / ((p : ℝ) * q)) / Real.log q - 1)) /
            Real.log (Y / ((p : ℝ) * q)) / ((p : ℝ) * q)
        else 0)
        = if q.Prime ∧ q ∈ Ioc ⌊Y ^ (85 / 99 - 2 * (Real.log (p:ℝ) / L))⌋₊
              (Nat.ceil (Y ^ (85 / 147 - 58 / 49 * (Real.log (p:ℝ) / L))) - 1)
          then (1 / ((p : ℝ) * L)) * (hfun (Real.log (p:ℝ) / L) (Real.log (q:ℝ) / L) / (q : ℝ))
          else 0 := by
      intro q hq
      by_cases hqP : q.Prime
      · by_cases hqI : q ∈ Ioc ⌊Y ^ (85 / 99 - 2 * (Real.log (p:ℝ) / L))⌋₊
              (Nat.ceil (Y ^ (85 / 147 - 58 / 49 * (Real.log (p:ℝ) / L))) - 1)
        · have hqI' : q ∈ Ioc ⌊Y ^ (85 / 99 - 2 * (Real.log (p:ℝ) / Real.log Y))⌋₊
              (Nat.ceil (Y ^ (85 / 147 - 58 / 49 * (Real.log (p:ℝ) / Real.log Y))) - 1) := by
            simpa [hLdef] using hqI
          have hregq := (rough30_q_bounds_iff Y hYpos p q hp0 hpY).mpr (mem_Ioc.mp hqI')
          have hq0 : (0:ℝ) < q := by exact_mod_cast hqP.pos
          have hq1 : (1:ℝ) < q := by exact_mod_cast hqP.one_lt
          have hcoarse := region30_bounds Y hY1 p q hp_prime hqP hpp_gt hpp_le hregq.1 hregq.2
          have ht_le : Real.log (p:ℝ) / L ≤ 1/2 := by
            have h1 : Real.log (p:ℝ) ≤ (1/2) * Real.log Y := by
              have := Real.log_le_log hp0 hcoarse.2.1
              rwa [Real.log_rpow hYpos] at this
            rw [hLdef, div_le_iff₀ hLpos]; linarith
          have hu_le : Real.log (q:ℝ) / L ≤ 1/5 := by
            have h1 : Real.log (q:ℝ) ≤ (1/5) * Real.log Y := by
              have := Real.log_le_log hq0 hcoarse.2.2.2
              rwa [Real.log_rpow hYpos] at this
            rw [hLdef, div_le_iff₀ hLpos]; linarith
          have ht_nn : 0 ≤ Real.log (p:ℝ) / L :=
            div_nonneg (Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)) hLpos.le
          have hu_nn : 0 ≤ Real.log (q:ℝ) / L :=
            div_nonneg (Real.log_nonneg (by exact_mod_cast hqP.one_lt.le)) hLpos.le
          have hD : 1 - Real.log (p:ℝ) / L - Real.log (q:ℝ) / L ≠ 0 := by
            have : 0 < 1 - Real.log (p:ℝ) / L - Real.log (q:ℝ) / L := by linarith
            linarith
          rw [if_pos ⟨hp_prime, hqP, hpp_gt, hpp_le, hregq.1, hregq.2⟩, if_pos ⟨hqP, hqI⟩]
          rw [rough30_term_rewrite Y (p:ℝ) (q:ℝ) L hYpos hp0 hq0 hq1 hLdef hLpos hD]
          dsimp [hfun]
          field_simp [hLpos.ne', hp0.ne', hq0.ne', hD]
        · have hregq : ¬ ((p:ℝ) ^ (-2 : ℝ) * Y ^ (85 / 99 : ℝ) < (q : ℝ) ∧
              (q : ℝ) < (p : ℝ) ^ (-58 / 49 : ℝ) * Y ^ (85 / 147 : ℝ)) :=
            fun h => hqI (by rw [hLdef]; exact mem_Ioc.mpr ((rough30_q_bounds_iff Y hYpos p q hp0 hpY).mp h))
          rw [if_neg (fun h => hregq ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩), if_neg (fun h => hqI h.2)]
      · rw [if_neg (fun h => hqP h.2.1), if_neg (fun h => hqP h.1)]
    rw [Finset.sum_congr rfl hpoint]
    rw [← Finset.sum_filter]
    have hset : (range M).filter (fun q : ℕ => q.Prime ∧ q ∈ Ioc ⌊Y ^ (85 / 99 - 2 * (Real.log (p:ℝ) / L))⌋₊
          (Nat.ceil (Y ^ (85 / 147 - 58 / 49 * (Real.log (p:ℝ) / L))) - 1))
        = (Ioc ⌊Y ^ (85 / 99 - 2 * (Real.log (p:ℝ) / L))⌋₊
          (Nat.ceil (Y ^ (85 / 147 - 58 / 49 * (Real.log (p:ℝ) / L))) - 1)).filter Nat.Prime := by
      ext q; simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h3, h2⟩
        refine ⟨?_, h2, h3⟩
        have hb_le : 85 / 147 - 58 / 49 * (Real.log (p:ℝ) / L) ≤ 17/99 := by
          have ht0 : (34/99 : ℝ) ≤ Real.log (p:ℝ) / L := by
            rw [le_div_iff₀ hLpos]
            have hYp : Y ^ Tlo < (p:ℝ) := by
              have := (Nat.floor_lt (Real.rpow_nonneg hYpos.le Tlo)).mp hpL
              simpa [hLpdef] using this
            have h := Real.log_le_log (Real.rpow_pos_of_pos hYpos Tlo) hYp.le
            rw [Real.log_rpow hYpos, ← hLdef] at h
            have hTlo_ge : (34/99 : ℝ) ≤ Tlo := by rw [hTlodef]; linarith [hεpos]
            have hmul := mul_le_mul_of_nonneg_right hTlo_ge hLpos.le
            linarith
          have := mul_le_mul_of_nonneg_right (show (17/99 : ℝ) ≤ 85/147 - 58/49*(34/99) by norm_num) hLpos.le
          nlinarith
        have hq_lt : q ≤ Nat.ceil (Y ^ (85 / 147 - 58 / 49 * (Real.log (p:ℝ) / L))) - 1 := (mem_Ioc.mp h3).2
        have hcpos : 0 < Nat.ceil (Y ^ (85 / 147 - 58 / 49 * (Real.log (p:ℝ) / L))) := by
          apply Nat.ceil_pos.mpr; positivity
        have hq_lt_ceil : q < Nat.ceil (Y ^ (85 / 147 - 58 / 49 * (Real.log (p:ℝ) / L))) := by omega
        have hq_lt_Y : (q:ℝ) < Y ^ (85 / 147 - 58 / 49 * (Real.log (p:ℝ) / L)) := (Nat.lt_ceil).mp hq_lt_ceil
        have hYle : Y ^ (85 / 147 - 58 / 49 * (Real.log (p:ℝ) / L)) ≤ 2 * Y := by
          have hle1 : 85 / 147 - 58 / 49 * (Real.log (p:ℝ) / L) ≤ 1 := by linarith
          have := Real.rpow_le_rpow_of_exponent_le hY1.le hle1
          rw [Real.rpow_one] at this
          linarith
        have hq2Y : (q:ℝ) ≤ 2 * Y := le_trans hq_lt_Y.le hYle
        have hqM : q ≤ ⌊2 * Y⌋₊ := Nat.le_floor hq2Y
        omega
    rw [hset, Finset.mul_sum]
  -- bound on the restricted reciprocal prime sum
  have hRsum : ∑ p ∈ (Ioc Lp Vp).filter Nat.Prime, (1:ℝ) / (p:ℝ) ≤ K := by
    have hset : (range M).filter (fun p : ℕ => p.Prime ∧ Y ^ (34/99 + ε) < (p:ℝ) ∧ (p:ℝ) ≤ Y ^ (1649/4752 : ℝ)) =
        (Ioc Lp Vp).filter Nat.Prime := by
      ext p; simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        have hLp : ⌊Y ^ (34/99 + ε)⌋₊ < p := (Nat.floor_lt (Real.rpow_nonneg hYpos.le _)).mpr h3
        have hVp : p ≤ ⌊Y ^ (1649/4752 : ℝ)⌋₊ := Nat.le_floor h4
        exact ⟨mem_Ioc.mpr ⟨hLp, hVp⟩, h2⟩
      · rintro ⟨hpI, h2⟩
        obtain ⟨hL, hV⟩ := mem_Ioc.mp hpI
        refine ⟨?_, h2, ?_, ?_⟩
        · have hVle : p ≤ ⌊2 * Y⌋₊ := by
            have h1 : (p:ℝ) ≤ Y ^ (1649/4752 : ℝ) := le_trans (by exact_mod_cast hV) (Nat.floor_le (Real.rpow_nonneg hYpos.le _))
            have h2 : Y ^ (1649/4752 : ℝ) ≤ 2 * Y := by
              have := Real.rpow_le_rpow_of_exponent_le hY1.le (by norm_num : (1649/4752:ℝ) ≤ 1)
              rw [Real.rpow_one] at this; linarith
            exact Nat.le_floor (le_trans h1 h2)
          omega
        · exact (Nat.floor_lt (Real.rpow_nonneg hYpos.le _)).mp hL
        · exact le_trans (by exact_mod_cast hV) (Nat.floor_le (Real.rpow_nonneg hYpos.le _))
    have hrec := hRec Y hYrec M
    rw [hTlodef, hThidef] at hrec
    rw [← Finset.sum_filter] at hrec
    rw [hset] at hrec
    exact le_trans hrec (le_max_left _ _)
  -- assemble: outer sum >= integral; inner sums >= t*inner30(t) - Cerr/L
  set F : ℝ → ℝ := fun t => t * inner30 t with hFdef
  set A : ℝ := ∑ p ∈ (Ioc Lp Vp).filter Nat.Prime, F (Real.log (p:ℝ) / L) / (p:ℝ) with hAdef
  have hA_low : (∫ t in Tlo..Thi, inner30 t) - Cout / L ≤ A := by
    have hout := hOuterApprox Y hYout
    have hsumF : (∑ p ∈ (Ioc ⌊Y ^ (34/99 + ε)⌋₊ ⌊Y ^ (1649/4752 : ℝ)⌋₊).filter Nat.Prime,
        (Real.log p / Real.log Y) * inner30 (Real.log p / Real.log Y) / (p:ℝ)) = A := by
      rw [hAdef, hFdef, hLpdef, hVpdef, hLdef, hTlodef, hThidef]
    rw [hsumF] at hout
    have := (abs_le.mp hout).1
    linarith
  -- lower bound for each inner sum and summation
  have hInner_low : A - (Cerr / L) * (∑ p ∈ (Ioc Lp Vp).filter Nat.Prime, (1:ℝ) / (p:ℝ)) ≤
      ∑ p ∈ (Ioc Lp Vp).filter Nat.Prime,
        (1 / (p:ℝ)) * (∑ q ∈ (Ioc ⌊Y ^ (85 / 99 - 2 * (Real.log (p:ℝ) / L))⌋₊
              (Nat.ceil (Y ^ (85 / 147 - 58 / 49 * (Real.log (p:ℝ) / L))) - 1)).filter Nat.Prime,
            hfun (Real.log (p:ℝ) / L) (Real.log (q:ℝ) / L) / (q : ℝ)) := by
    have hterm : ∀ p ∈ (Ioc Lp Vp).filter Nat.Prime,
        F (Real.log (p:ℝ) / L) / (p:ℝ) - (Cerr / L) * (1 / (p:ℝ)) ≤
          (1 / (p:ℝ)) * (∑ q ∈ (Ioc ⌊Y ^ (85 / 99 - 2 * (Real.log (p:ℝ) / L))⌋₊
              (Nat.ceil (Y ^ (85 / 147 - 58 / 49 * (Real.log (p:ℝ) / L))) - 1)).filter Nat.Prime,
            hfun (Real.log (p:ℝ) / L) (Real.log (q:ℝ) / L) / (q : ℝ)) := by
      intro p hp_mem
      obtain ⟨hpI, hp_prime⟩ := mem_filter.mp hp_mem
      obtain ⟨hpL, hpV⟩ := mem_Ioc.mp hpI
      have hp0 : (0:ℝ) < p := by exact_mod_cast hp_prime.pos
      have hppos : (0:ℝ) < p := hp0
      have hpY := hpY_eq p hp0
      have ht_lo : 34/99 + ε ≤ Real.log (p:ℝ) / L := by
        have hYp : Y ^ Tlo < (p:ℝ) := by
          have := (Nat.floor_lt (Real.rpow_nonneg hYpos.le Tlo)).mp hpL
          simpa [hLpdef] using this
        have h := Real.log_le_log (Real.rpow_pos_of_pos hYpos Tlo) hYp.le
        rw [Real.log_rpow hYpos, ← hLdef] at h
        have hTlo_ge : (34/99 + ε : ℝ) ≤ Tlo := by rw [hTlodef]
        rw [le_div_iff₀ hLpos]
        have hmul := mul_le_mul_of_nonneg_right hTlo_ge hLpos.le
        linarith
      have ht_hi : Real.log (p:ℝ) / L ≤ 1649/4752 := by
        have hVle : (p:ℝ) ≤ Y ^ Thi := by
          have h1 : (p:ℝ) ≤ (Vp:ℝ) := by exact_mod_cast hpV
          have h2 : (Vp:ℝ) ≤ Y ^ Thi := by
            rw [hVpdef]
            exact Nat.floor_le (Real.rpow_nonneg hYpos.le Thi)
          linarith
        have h := Real.log_le_log hp0 hVle
        rw [Real.log_rpow hYpos, ← hLdef] at h
        rw [div_le_iff₀ hLpos]
        have hle : Thi ≤ 1649/4752 := by rw [hThidef]
        have hmul := mul_le_mul_of_nonneg_right hle hLpos.le
        exact le_trans h hmul
      have ht_split := hInnerApprox Y hYin (Real.log (p:ℝ) / L) ht_lo ht_hi
      rw [← hLdef] at ht_split
      have hlt : 34/99 ≤ Real.log (p:ℝ) / L := by linarith
      have ht0 : 0 < Real.log (p:ℝ) / L := by
        have hp1 : (1:ℝ) < (p:ℝ) := by exact_mod_cast hp_prime.one_lt
        exact div_pos (Real.log_pos hp1) hLpos
      have htau := tau_inner30_identity (Real.log (p:ℝ) / L) ht0 hlt ht_hi
      have hint_eq : (∫ u in (85/99 - 2*(Real.log (p:ℝ)/L))..(85/147 - 58/49*(Real.log (p:ℝ)/L)),
            hfun (Real.log (p:ℝ)/L) u / u) =
          ∫ u in (85/99 - 2*(Real.log (p:ℝ)/L))..(85/147 - 58/49*(Real.log (p:ℝ)/L)),
            (1 + Real.log ((1 - Real.log (p:ℝ)/L) / u - 2)) / (u * (1 - Real.log (p:ℝ)/L - u)) := by
        apply intervalIntegral.integral_congr
        intro u hu
        dsimp [hfun]
        have huI : (3/20:ℝ) ≤ u ∧ u ≤ 1/5 := by
          have ha_b : (3/20:ℝ) ≤ 85/99 - 2*(Real.log (p:ℝ)/L) ∧
              85/99 - 2*(Real.log (p:ℝ)/L) ≤ 1/5 := by
            constructor <;> linarith [hlt, ht_hi]
          have hb_b : (3/20:ℝ) ≤ 85/147 - 58/49*(Real.log (p:ℝ)/L) ∧
              85/147 - 58/49*(Real.log (p:ℝ)/L) ≤ 1/5 := by
            constructor <;> linarith [hlt, ht_hi]
          rw [Set.mem_uIcc] at hu
          rcases hu with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
            constructor <;> linarith [h1, h2, ha_b.1, ha_b.2, hb_b.1, hb_b.2]
        have hu0 : u ≠ 0 := by linarith [huI.1]
        have hD : 1 - Real.log (p:ℝ)/L - u ≠ 0 := by
          have : 0 < 1 - Real.log (p:ℝ)/L - u := by linarith [huI.2, ht_hi]
          linarith
        field_simp [hu0, hD] <;> ring
      have htau' : Real.log (p:ℝ) / L * inner30 (Real.log (p:ℝ) / L) =
          ∫ u in (85/99 - 2*(Real.log (p:ℝ)/L))..(85/147 - 58/49*(Real.log (p:ℝ)/L)),
            hfun (Real.log (p:ℝ)/L) u / u := by
        rw [htau]
        exact hint_eq.symm
      have hbound := (abs_le.mp ht_split).1
      rw [← htau'] at hbound
      have hmul := mul_le_mul_of_nonneg_left hbound (by positivity : (0:ℝ) ≤ 1 / (p:ℝ))
      have heq : F (Real.log (p:ℝ) / L) / (p:ℝ) - (Cerr / L) * (1 / (p:ℝ)) =
          (1 / (p:ℝ)) * (Real.log (p:ℝ) / L * inner30 (Real.log (p:ℝ) / L)) - (1 / (p:ℝ)) * (Cerr / L) := by
        rw [hFdef]; ring
      rw [heq]
      linarith
    have hs := sum_le_sum hterm
    have hsum_eq : ∑ p ∈ (Ioc Lp Vp).filter Nat.Prime,
        (F (Real.log (p:ℝ) / L) / (p:ℝ) - (Cerr / L) * (1 / (p:ℝ))) =
        A - (Cerr / L) * (∑ p ∈ (Ioc Lp Vp).filter Nat.Prime, (1:ℝ) / (p:ℝ)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hAdef]
    rw [hsum_eq] at hs
    exact hs
  -- target sum dominates the restricted double sum
  have hSrest : (1 / L) * (∑ p ∈ (Ioc Lp Vp).filter Nat.Prime,
        (1 / (p:ℝ)) * (∑ q ∈ (Ioc ⌊Y ^ (85 / 99 - 2 * (Real.log (p:ℝ) / L))⌋₊
              (Nat.ceil (Y ^ (85 / 147 - 58 / 49 * (Real.log (p:ℝ) / L))) - 1)).filter Nat.Prime,
            hfun (Real.log (p:ℝ) / L) (Real.log (q:ℝ) / L) / (q : ℝ))) ≤ S := by
    have hsub : (Ioc Lp Vp).filter Nat.Prime ⊆ range M := by
      intro p hp
      obtain ⟨hpI, hpP⟩ := mem_filter.mp hp
      obtain ⟨hpL, hpV⟩ := mem_Ioc.mp hpI
      rw [mem_range]
      have hVle : p ≤ ⌊2 * Y⌋₊ := by
        have h1 : (p:ℝ) ≤ Y ^ Thi := by
          have h1a : (p:ℝ) ≤ (Vp:ℝ) := by exact_mod_cast hpV
          have h1b : (Vp:ℝ) ≤ Y ^ Thi := by
            rw [hVpdef]
            exact Nat.floor_le (Real.rpow_nonneg hYpos.le Thi)
          linarith
        have h2 : Y ^ Thi ≤ 2 * Y := by
          have := Real.rpow_le_rpow_of_exponent_le hY1.le (show Thi ≤ 1 by rw [hThidef]; norm_num)
          rw [Real.rpow_one] at this; linarith
        exact Nat.le_floor (le_trans h1 h2)
      omega
    let f : ℕ → ℝ := fun p =>
      ∑ q ∈ range M, if p.Prime ∧ q.Prime ∧
        (Y ^ (34 / 99 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (1649 / 4752 : ℝ) ∧
          (p : ℝ) ^ (-2 : ℝ) * Y ^ (85 / 99 : ℝ) < (q : ℝ) ∧
          (q : ℝ) < (p : ℝ) ^ (-58 / 49 : ℝ) * Y ^ (85 / 147 : ℝ))
      then (1 + Real.log (Real.log (Y / ((p : ℝ) * q)) / Real.log q - 1)) /
          Real.log (Y / ((p : ℝ) * q)) / ((p : ℝ) * q)
      else 0
    have h1 : ∑ p ∈ (Ioc Lp Vp).filter Nat.Prime, f p ≤ ∑ p ∈ range M, f p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun p hp _ => Finset.sum_nonneg (fun q _ => hterm_nonneg p q))
    calc (1 / L) * (∑ p ∈ (Ioc Lp Vp).filter Nat.Prime,
          (1 / (p:ℝ)) * (∑ q ∈ (Ioc ⌊Y ^ (85 / 99 - 2 * (Real.log (p:ℝ) / L))⌋₊
              (Nat.ceil (Y ^ (85 / 147 - 58 / 49 * (Real.log (p:ℝ) / L))) - 1)).filter Nat.Prime,
            hfun (Real.log (p:ℝ) / L) (Real.log (q:ℝ) / L) / (q : ℝ)))
        = ∑ p ∈ (Ioc Lp Vp).filter Nat.Prime, f p := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p hp
          have hp0 : (0:ℝ) < (p:ℝ) := by
            exact_mod_cast (mem_filter.mp hp).2.pos
          dsimp only [f]
          rw [hinner_eq p hp]
          field_simp [hLpos.ne', hp0.ne'] <;> ring
      _ ≤ ∑ p ∈ range M, f p := h1
      _ ≤ S := by
          rw [hSdef]
  -- integral lower bound
  have hInt_low : (∫ t in (34/99 : ℝ)..(1649/4752), inner30 t) - δ / 100 ≤
      ∫ t in Tlo..Thi, inner30 t := by
    have hcontIcc : ContinuousOn inner30 (Set.Icc (34/99:ℝ) (1649/4752:ℝ)) := inner30_continuousOn
    have hint : ∀ p q : ℝ, 34/99 ≤ p → p ≤ 1649/4752 → 34/99 ≤ q → q ≤ 1649/4752 →
        IntervalIntegrable inner30 MeasureTheory.volume p q := by
      intro p q hp hq hp2 hq2
      have hsub : Set.uIcc p q ⊆ Set.Icc (34/99:ℝ) (1649/4752:ℝ) := by
        intro x hx; rw [Set.mem_uIcc] at hx
        rcases hx with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> constructor <;> linarith
      exact (hcontIcc.mono hsub).intervalIntegrable
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint (34/99) Tlo (by norm_num) (by norm_num) (by rw [hTlodef]; linarith) (by rw [hTlodef]; linarith [hε2]))
      (hint Tlo Thi (by rw [hTlodef]; linarith) (by rw [hTlodef]; linarith [hε2]) (by norm_num) (by rw [hThidef]))
    have hleft : |∫ t in (34/99)..Tlo, inner30 t| ≤ B * (Tlo - 34/99) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (34/99:ℝ)) (b := Tlo)
        (C := B) (f := inner30) (fun t ht => by
          have ht' : t ∈ Set.Icc (34/99:ℝ) (1649/4752:ℝ) :=
            uIoc_subset_Icc_30 ⟨by norm_num, by norm_num⟩
              ⟨by rw [hTlodef]; linarith, by rw [hTlodef]; linarith [hε2]⟩ ht
          simpa [Real.norm_eq_abs] using hBbound t ht'.1 ht'.2)
      rw [Real.norm_eq_abs] at h
      have habs : |Tlo - 34/99| = Tlo - 34/99 := abs_of_nonneg (by linarith)
      rwa [habs] at h
    have h2 : B * (Tlo - 34/99) ≤ δ / 100 := by
      have := hεB; rw [hTlodef]; nlinarith
    rw [← hThidef]
    have hsum := hadd
    have := (abs_le.mp hleft).2
    linarith [hsum]
  -- combine
  have hA2 := hA_low
  have hInner2 := hInner_low
  have hR2 := hRsum
  have hS2 := hSrest
  have hI2 := hInt_low
  have hCerr_nonneg : 0 ≤ Cerr := hCerrpos.le
  have hKnonneg' := hKnonneg
  -- error comparison
  have herr_small : (Cout + Cerr * K) / L ≤ δ / 3 := by
    have hL0 : 0 < L := hLpos
    have h := hLfactor
    rw [div_le_iff₀ hδ] at h
    rw [div_le_iff₀ hL0]
    nlinarith
  have hdelta : δ / 100 ≤ δ := by nlinarith [hδ]
  have hRest_low : ((∫ t in (34/99 : ℝ)..(1649/4752), inner30 t) - δ / 100) -
      (Cout + Cerr * K) / L ≤
      ∑ p ∈ (Ioc Lp Vp).filter Nat.Prime,
        (1 / (p:ℝ)) * (∑ q ∈ (Ioc ⌊Y ^ (85 / 99 - 2 * (Real.log (p:ℝ) / L))⌋₊
              (Nat.ceil (Y ^ (85 / 147 - 58 / 49 * (Real.log (p:ℝ) / L))) - 1)).filter Nat.Prime,
            hfun (Real.log (p:ℝ) / L) (Real.log (q:ℝ) / L) / (q : ℝ)) := by
    have hRK : (Cerr / L) * (∑ p ∈ (Ioc Lp Vp).filter Nat.Prime, (1:ℝ) / (p:ℝ)) ≤ (Cerr / L) * K :=
      mul_le_mul_of_nonneg_left hRsum (by positivity)
    have h1 : (∫ t in (34/99 : ℝ)..(1649/4752), inner30 t) - δ / 100 - Cout / L ≤ A := by
      linarith [hInt_low, hA_low]
    have h2 : A - Cerr / L * K ≤
        ∑ p ∈ (Ioc Lp Vp).filter Nat.Prime,
          (1 / (p:ℝ)) * (∑ q ∈ (Ioc ⌊Y ^ (85 / 99 - 2 * (Real.log (p:ℝ) / L))⌋₊
              (Nat.ceil (Y ^ (85 / 147 - 58 / 49 * (Real.log (p:ℝ) / L))) - 1)).filter Nat.Prime,
            hfun (Real.log (p:ℝ) / L) (Real.log (q:ℝ) / L) / (q : ℝ)) := by
      linarith [hInner_low, hRK]
    have heq : (Cout + Cerr * K) / L = Cout / L + Cerr / L * K := by
      field_simp [hLpos.ne']
    linarith
  have hfinal : ((∫ t in (34/99 : ℝ)..(1649/4752), inner30 t) - δ) / L ≤ S := by
    have hlow : (1 / L) * (((∫ t in (34/99 : ℝ)..(1649/4752), inner30 t) - δ / 100) -
        (Cout + Cerr * K) / L) ≤ S :=
      le_trans (mul_le_mul_of_nonneg_left hRest_low (by positivity)) hSrest
    have hcmp : ((∫ t in (34/99 : ℝ)..(1649/4752), inner30 t) - δ) / L ≤
        (1 / L) * (((∫ t in (34/99 : ℝ)..(1649/4752), inner30 t) - δ / 100) -
          (Cout + Cerr * K) / L) := by
      have h99 : (Cout + Cerr * K) / L ≤ 99 * δ / 100 := by
        have := herr_small; nlinarith [hδ]
      have hmul := mul_le_mul_of_nonneg_left h99 (by positivity : (0:ℝ) ≤ 1 / L)
      have he : (1 / L) * (((∫ t in (34/99 : ℝ)..(1649/4752), inner30 t) - δ / 100) -
          (Cout + Cerr * K) / L) =
          ((∫ t in (34/99 : ℝ)..(1649/4752), inner30 t) - δ) / L + (99 * δ / 100 / L - ((Cout + Cerr * K) / L) / L) := by
        field_simp [hLpos.ne']; ring
      rw [he]
      have h99' : 0 ≤ 99 * δ / 100 / L - ((Cout + Cerr * K) / L) / L := by
        have hdiv : (Cout + Cerr * K) / L / L ≤ 99 * δ / 100 / L :=
          div_le_div_of_nonneg_right h99 hLpos.le
        linarith
      linarith
    linarith
  exact hfinal

/-- LEAF: Jia page 281, Lemma 27, the error term of the Buchstab step summed over region 30.
Class MEDIUM.
The reciprocal double sum over region 30 is bounded, by Mertens' estimate for the sum of 1/p
over Y^a < p <= Y^b, which follows from a Chebyshev upper bound and partial summation.
PROVED S154 from the Mertens window bound of Decomp564a_rough30_Mertens. -/
theorem leaf_reciprocal_sum_region30 :
    ∃ K Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      (∑ p ∈ range (⌊2 * Y⌋₊ + 1), ∑ q ∈ range (⌊2 * Y⌋₊ + 1),
          if p.Prime ∧ q.Prime ∧
            (Y ^ (34 / 99 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (1649 / 4752 : ℝ) ∧
              (p : ℝ) ^ (-2 : ℝ) * Y ^ (85 / 99 : ℝ) < (q : ℝ) ∧
              (q : ℝ) < (p : ℝ) ^ (-58 / 49 : ℝ) * Y ^ (85 / 147 : ℝ))
          then 1 / ((p : ℝ) * q) else 0) ≤ K := by
  -- PROVED S154 from the Mertens window bound of Decomp564a_rough30_Mertens.
  set a₂ : ℝ := 85 / 99 - 2 * (1649 / 4752) with ha₂
  set b₂ : ℝ := 85 / 147 - 58 / 49 * (34 / 99) with hb₂
  obtain ⟨K₁, Y₁, h1⟩ := Decomp564aRoughMertens.prime_reciprocal_window
    (34 / 99) (1649 / 4752) (by norm_num) (by norm_num)
  obtain ⟨K₂, Y₂, h2⟩ := Decomp564aRoughMertens.prime_reciprocal_window
    a₂ b₂ (by norm_num [ha₂]) (by norm_num [ha₂, hb₂])
  refine ⟨max K₁ 0 * max K₂ 0, max (max Y₁ Y₂) 1, ?_⟩
  intro Y hY
  have hY1 : (1 : ℝ) ≤ Y := (le_max_right _ _).trans hY
  have hY0 : (0 : ℝ) < Y := by linarith
  have hYa : Y₁ ≤ Y := (le_max_left _ _).trans ((le_max_left _ _).trans hY)
  have hYb : Y₂ ≤ Y := (le_max_right _ _).trans ((le_max_left _ _).trans hY)
  set M := ⌊2 * Y⌋₊ + 1
  set f : ℕ → ℝ := fun p =>
    if p.Prime ∧ Y ^ (34 / 99 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (1649 / 4752 : ℝ)
    then 1 / (p : ℝ) else 0 with hf
  set g : ℕ → ℝ := fun q =>
    if q.Prime ∧ Y ^ a₂ < (q : ℝ) ∧ (q : ℝ) ≤ Y ^ b₂ then 1 / (q : ℝ) else 0 with hg
  have hf0 : ∀ p, 0 ≤ f p := by
    intro p; simp only [hf]; split_ifs <;> positivity
  have hg0 : ∀ q, 0 ≤ g q := by
    intro q; simp only [hg]; split_ifs <;> positivity
  have hterm : ∀ p q : ℕ,
      (if p.Prime ∧ q.Prime ∧
          (Y ^ (34 / 99 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (1649 / 4752 : ℝ) ∧
            (p : ℝ) ^ (-2 : ℝ) * Y ^ (85 / 99 : ℝ) < (q : ℝ) ∧
            (q : ℝ) < (p : ℝ) ^ (-58 / 49 : ℝ) * Y ^ (85 / 147 : ℝ))
        then 1 / ((p : ℝ) * q) else 0) ≤ f p * g q := by
    intro p q
    split_ifs with hc
    · obtain ⟨hp, hq, hR0, hR1, hR2, hR3⟩ := hc
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hYa0 : (0 : ℝ) < Y ^ (34 / 99 : ℝ) := by positivity
      -- lower bound for q
      have hlow : Y ^ a₂ < (q : ℝ) := by
        have e : Y ^ a₂ = (Y ^ (1649 / 4752 : ℝ)) ^ (-2 : ℝ) * Y ^ (85 / 99 : ℝ) := by
          rw [← Real.rpow_mul hY0.le, ← Real.rpow_add hY0, ha₂]; congr 1; ring
        rw [e]
        calc (Y ^ (1649 / 4752 : ℝ)) ^ (-2 : ℝ) * Y ^ (85 / 99 : ℝ)
            ≤ (p : ℝ) ^ (-2 : ℝ) * Y ^ (85 / 99 : ℝ) := by
              gcongr ?_ * _
              exact Real.rpow_le_rpow_of_nonpos hp0 hR1 (by norm_num)
          _ < q := hR2
      -- upper bound for q
      have hup : (q : ℝ) ≤ Y ^ b₂ := by
        have e : Y ^ b₂ = (Y ^ (34 / 99 : ℝ)) ^ (-58 / 49 : ℝ) * Y ^ (85 / 147 : ℝ) := by
          rw [← Real.rpow_mul hY0.le, ← Real.rpow_add hY0, hb₂]; congr 1; ring
        rw [e]
        refine hR3.le.trans ?_
        gcongr ?_ * _
        exact (Real.rpow_lt_rpow_of_neg hYa0 hR0 (by norm_num)).le
      have hfp : f p = 1 / (p : ℝ) := by simp only [hf]; rw [if_pos ⟨hp, hR0, hR1⟩]
      have hgq : g q = 1 / (q : ℝ) := by simp only [hg]; rw [if_pos ⟨hq, hlow, hup⟩]
      rw [hfp, hgq, one_div_mul_one_div]
    · exact mul_nonneg (hf0 p) (hg0 q)
  calc _ ≤ ∑ p ∈ range M, ∑ q ∈ range M, f p * g q :=
        sum_le_sum (fun p _ => sum_le_sum (fun q _ => hterm p q))
    _ = (∑ p ∈ range M, f p) * (∑ q ∈ range M, g q) := by rw [sum_mul_sum]
    _ ≤ max K₁ 0 * max K₂ 0 := by
      apply mul_le_mul ((h1 Y hYa M).trans (le_max_left _ _))
        ((h2 Y hYb M).trans (le_max_left _ _))
        (sum_nonneg (fun q _ => hg0 q)) (le_max_right _ _)

/-- Jia page 269 table: rows 1 to 28 have p range ending at or below Y^(34/99). -/
private lemma row_upper_le (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 28) :
    ((regionData n 1 : ℚ) : ℝ) ≤ 34 / 99 := by
  have : (regionData n 1 : ℚ) ≤ 34 / 99 := by
    interval_cases n <;> simp [regionData] <;> norm_num
  calc ((regionData n 1 : ℚ) : ℝ) ≤ ((34 / 99 : ℚ) : ℝ) := by exact_mod_cast this
    _ = 34 / 99 := by norm_num

/-- Jia page 269 table, row 29 entry e. -/
private lemma row29_4 : ((regionData 29 4 : ℚ) : ℝ) = -58 / 67 := by
  simp only [regionData]; norm_num

/-- Jia page 269 table, row 29 entry f. -/
private lemma row29_5 : ((regionData 29 5 : ℚ) : ℝ) = 89 / 201 := by
  simp only [regionData]; norm_num

/-- LEAF: Jia pages 269 and 280, the table of regions, row 30, and the first matching label rule.
Class MEDIUM.
For Y at least 2 and primes p, q, the first table row containing p, q is row 30 exactly when
p, q satisfy the row 30 inequalities, that is no row 1 to 29 meets row 30.
This is a finite check of linear inequalities in t = log p / log Y and u = log q / log Y.
PROVED S154: rows 1 to 28 end at p at most Y^(34/99); row 29 is disjoint from row 30 since
row 30 forces log p above 0.366 log Y while p is at most Y^(1649/4752). -/
theorem leaf_regionIndex_eq_30_iff (Y : ℝ) (hY : 2 ≤ Y) (p q : ℕ) (hp : p.Prime)
    (hq : q.Prime) :
    regionIndex Y p q ∈ ({30} : Finset ℕ) ↔
      (Y ^ (34 / 99 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (1649 / 4752 : ℝ) ∧
        (p : ℝ) ^ (-2 : ℝ) * Y ^ (85 / 99 : ℝ) < (q : ℝ) ∧
        (q : ℝ) < (p : ℝ) ^ (-58 / 49 : ℝ) * Y ^ (85 / 147 : ℝ)) := by
  set P : ℕ → Prop := fun i => i ∈ Icc 1 69 ∧
      Y ^ ((regionData i 0 : ℚ) : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ ((regionData i 1 : ℚ) : ℝ) ∧
      (p : ℝ) ^ ((regionData i 2 : ℚ) : ℝ) * Y ^ ((regionData i 3 : ℚ) : ℝ) < (q : ℝ) ∧
      (q : ℝ) < (p : ℝ) ^ ((regionData i 4 : ℚ) : ℝ) * Y ^ ((regionData i 5 : ℚ) : ℝ) with hP
  have e30 : P 30 ↔
      (Y ^ (34 / 99 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (1649 / 4752 : ℝ) ∧
        (p : ℝ) ^ (-2 : ℝ) * Y ^ (85 / 99 : ℝ) < (q : ℝ) ∧
        (q : ℝ) < (p : ℝ) ^ (-58 / 49 : ℝ) * Y ^ (85 / 147 : ℝ)) := by
    simp only [hP, regionData]
    norm_num
  have hY1 : (1 : ℝ) ≤ Y := by linarith
  have hY0 : (0 : ℝ) < Y := by linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hLY : 0 < Real.log Y := Real.log_pos (by linarith)
  rw [Finset.mem_singleton]
  unfold regionIndex
  constructor
  · intro h
    split_ifs at h with hex
    · have hs := Nat.find_spec hex
      rw [h] at hs
      exact e30.mp hs
  · intro hR
    have hex : ∃ i, P i := ⟨30, e30.mpr hR⟩
    simp only [hP] at hex
    rw [dif_pos hex, Nat.find_eq_iff]
    refine ⟨e30.mpr hR, fun n hn hPn => ?_⟩
    obtain ⟨hmem, hn0, hn1, hn2, hn3⟩ := hPn
    have hn1' : 1 ≤ n := (Finset.mem_Icc.mp hmem).1
    obtain ⟨hR0, hR1, hR2, hR3⟩ := hR
    by_cases h28 : n ≤ 28
    · have hb := row_upper_le n hn1' h28
      have : Y ^ ((regionData n 1 : ℚ) : ℝ) ≤ Y ^ (34 / 99 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hY1 hb
      linarith
    · have h29 : n = 29 := by omega
      subst h29
      have hq3 : (q : ℝ) < (p : ℝ) ^ (-58 / 67 : ℝ) * Y ^ (89 / 201 : ℝ) := by
        rw [row29_4, row29_5] at hn3; exact hn3
      have hlt : (p : ℝ) ^ (-2 : ℝ) * Y ^ (85 / 99 : ℝ) <
          (p : ℝ) ^ (-58 / 67 : ℝ) * Y ^ (89 / 201 : ℝ) := hR2.trans hq3
      have hlog := Real.log_lt_log (by positivity) hlt
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
        (by positivity), Real.log_rpow hp0, Real.log_rpow hp0, Real.log_rpow hY0,
        Real.log_rpow hY0] at hlog
      have hpl := Real.log_le_log hp0 hR1
      rw [Real.log_rpow hY0] at hpl
      linarith [hlog, hpl, hLY]

/-- Jia pages 261, 262, 270 and 281: the exact statement of Decomp564a.rough30_to_integral,
assembled from the four leaves above. CONDITIONAL ON those leaves; no admission of its own. -/
theorem rough30_to_integral_from_leaves (δ : ℝ) (hδ : 0 < δ) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → 2 ≤ Y →
      ((∫ t in (34 / 99 : ℝ)..(1649 / 4752), inner30 t) - δ) * Y / Real.log Y ≤
        roughModel {30} Y := by
  obtain ⟨K, Y3, hK⟩ := leaf_reciprocal_sum_region30
  set K' : ℝ := max K 0 with hK'
  have hK'0 : 0 ≤ K' := le_max_right _ _
  set δ' : ℝ := δ / 2 / (K' + 1) with hδ'
  have hδ'0 : 0 < δ' := by positivity
  have hδ'K : δ' * K' ≤ δ / 2 := by
    have h1 : δ' * (K' + 1) = δ / 2 := by
      rw [hδ']; field_simp
    nlinarith
  obtain ⟨Y1, h1⟩ := leaf_buchstab_region30 δ' hδ'0
  obtain ⟨Y2, h2⟩ := leaf_prime_sum_region30 (δ / 2) (by positivity)
  refine ⟨max (max Y1 Y2) Y3, ?_⟩
  intro Y hY hY2
  have hY1 : Y1 ≤ Y := (le_max_left _ _).trans ((le_max_left _ _).trans hY)
  have hY2' : Y2 ≤ Y := (le_max_right _ _).trans ((le_max_left _ _).trans hY)
  have hY3 : Y3 ≤ Y := (le_max_right _ _).trans hY
  have hL : 0 < Real.log Y := Real.log_pos (by linarith)
  have hYpos : 0 < Y := by linarith
  set A : ℝ := Y / Real.log Y with hA
  have hA0 : 0 < A := div_pos hYpos hL
  -- the region condition, abbreviated
  set R : ℕ → ℕ → Prop := fun p q =>
    Y ^ (34 / 99 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (1649 / 4752 : ℝ) ∧
      (p : ℝ) ^ (-2 : ℝ) * Y ^ (85 / 99 : ℝ) < (q : ℝ) ∧
      (q : ℝ) < (p : ℝ) ^ (-58 / 49 : ℝ) * Y ^ (85 / 147 : ℝ) with hR
  set w : ℕ → ℕ → ℝ := fun p q =>
    (1 + Real.log (Real.log (Y / ((p : ℝ) * q)) / Real.log q - 1)) /
      Real.log (Y / ((p : ℝ) * q)) with hw
  have hmodel : roughModel {30} Y =
      ∑ p ∈ range (⌊2 * Y⌋₊ + 1), ∑ q ∈ range (⌊2 * Y⌋₊ + 1),
        if p.Prime ∧ q.Prime ∧ R p q then (roughCount Y (p * q) q : ℝ) else 0 := by
    unfold roughModel
    refine sum_congr rfl (fun p _ => sum_congr rfl (fun q _ => ?_))
    by_cases hp : p.Prime
    · by_cases hq : q.Prime
      · have := leaf_regionIndex_eq_30_iff Y hY2 p q hp hq
        simp only [hp, hq, true_and, hR]
        exact if_congr this rfl rfl
      · simp [hq]
    · simp [hp]
  have hterm : ∀ p q : ℕ,
      Y * (if p.Prime ∧ q.Prime ∧ R p q then w p q / ((p : ℝ) * q) else 0)
        - δ' * A * (if p.Prime ∧ q.Prime ∧ R p q then 1 / ((p : ℝ) * q) else 0)
        ≤ (if p.Prime ∧ q.Prime ∧ R p q then (roughCount Y (p * q) q : ℝ) else 0) := by
    intro p q
    by_cases hc : p.Prime ∧ q.Prime ∧ R p q
    · rw [if_pos hc, if_pos hc, if_pos hc]
      have hb := h1 Y hY1 p q hc.1 hc.2.1 hc.2.2
      have he : Y * (w p q / ((p : ℝ) * q)) - δ' * A * (1 / ((p : ℝ) * q)) =
          Y / ((p : ℝ) * q) * w p q - δ' * Y / ((p : ℝ) * q * Real.log Y) := by
        rw [hA]; ring
      rw [he]; exact hb
    · rw [if_neg hc, if_neg hc, if_neg hc]; simp
  have hsum := sum_le_sum (fun p (_ : p ∈ range (⌊2 * Y⌋₊ + 1)) =>
    sum_le_sum (fun q (_ : q ∈ range (⌊2 * Y⌋₊ + 1)) => hterm p q))
  simp only [sum_sub_distrib, ← mul_sum] at hsum
  have hS2 := h2 Y hY2'
  have hS3 := hK Y hY3
  set S1 := ∑ p ∈ range (⌊2 * Y⌋₊ + 1), ∑ q ∈ range (⌊2 * Y⌋₊ + 1),
    (if p.Prime ∧ q.Prime ∧ R p q then w p q / ((p : ℝ) * q) else 0) with hS1
  set S2 := ∑ p ∈ range (⌊2 * Y⌋₊ + 1), ∑ q ∈ range (⌊2 * Y⌋₊ + 1),
    (if p.Prime ∧ q.Prime ∧ R p q then 1 / ((p : ℝ) * q) else 0) with hS2d
  have hS3' : S2 ≤ K' := hS3.trans (le_max_left _ _)
  have hYS1 : A * ((∫ t in (34 / 99 : ℝ)..(1649 / 4752), inner30 t) - δ / 2) ≤ Y * S1 := by
    have := mul_le_mul_of_nonneg_left hS2 hYpos.le
    calc A * ((∫ t in (34 / 99 : ℝ)..(1649 / 4752), inner30 t) - δ / 2)
        = Y * (((∫ t in (34 / 99 : ℝ)..(1649 / 4752), inner30 t) - δ / 2) / Real.log Y) := by
          rw [hA]; ring
      _ ≤ Y * S1 := this
  have hgoal : ((∫ t in (34 / 99 : ℝ)..(1649 / 4752), inner30 t) - δ) * Y / Real.log Y =
      A * ((∫ t in (34 / 99 : ℝ)..(1649 / 4752), inner30 t) - δ) := by
    rw [hA]; ring
  rw [hgoal, hmodel]
  have hAK : δ' * A * S2 ≤ A * (δ / 2) := by
    have : δ' * S2 ≤ δ / 2 := (mul_le_mul_of_nonneg_left hS3' hδ'0.le).trans hδ'K
    nlinarith
  linarith

#print axioms leaf_buchstab_region30
#print axioms leaf_prime_sum_region30
#print axioms leaf_reciprocal_sum_region30
#print axioms leaf_regionIndex_eq_30_iff
#print axioms rough30_to_integral_from_leaves
end
end LeanLab.Languasco2004.Decomp564aRoughLeaves

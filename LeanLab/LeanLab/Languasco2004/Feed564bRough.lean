/-
Jia 1996 Lemma 27, pages 280 to 282, with Lemma 21 on page 262 and display 40 on page 261.
Source https://doi.org/10.4064/aa-77-3-207-287.
AI wrote the Lean code. Goldbach is open.
Split of Decomp564b.rough11_to_integral into cited LEAF steps, burst-20261122.
The parent statement is proved below from the leaves, CONDITIONAL ON the open leaves
and on nothing else; the numerical value of integral11 is not used here.
-/
import LeanLab.Languasco2004.Model564
import LeanLab.Languasco2004.Integral564
import LeanLab.Languasco2004.Decomp578e
import LeanLab.Languasco2004.Decomp578c
import LeanLab.Languasco2004.Sieve565
import LeanLab.Languasco2004.ModelCount583

namespace LeanLab.Languasco2004.Feed564bRough
open Finset Real Decomp279a Decomp316c Model564 RemainderData564 Integral564
open BuchstabInitial316 Kernel548 MovingIntegral548
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Pages 281 and 282: the full Buchstab kernel integral on printed subdomain i.
The same expression as Buchstab564.buchstabRow, restated here so that this module avoids
the Numeric564 import chain, whose Polynomial564s13 is killed for memory in the container. -/
def fullRow (w : ℝ → ℝ) (i : Fin 16) : ℝ :=
  let r := numericData i
  ∫ t in (r 0 : ℝ)..(r 1),
    ∫ u in ((r 2 : ℝ)+r 3*t)..((r 4 : ℝ)+r 5*t),
      w ((1-t-u)/u) / (t*u^2)

/-- Pages 261, 281 and 282: the full kernel is continuous on the common rectangle.
Same proof as Buchstab564.full_kernel_continuousOn. -/
theorem full_kernel_continuousOn' (w : ℝ → ℝ) (hw : ContinuousOn w (Set.Ici 1)) :
    ContinuousOn (fun z : ℝ × ℝ => w ((1-z.1-z.2)/z.2) / (z.1*z.2^2))
      (Set.Icc (1/3:ℝ) (1/2) ×ˢ Set.Icc (1/10:ℝ) (1/5)) := by
  let R := Set.Icc (1/3:ℝ) (1/2) ×ˢ Set.Icc (1/10:ℝ) (1/5)
  have ht (z : ℝ × ℝ) (hz : z ∈ R) : 0 < z.1 := by linarith [hz.1.1]
  have hu (z : ℝ × ℝ) (hz : z ∈ R) : 0 < z.2 := by linarith [hz.2.1]
  have ha (z : ℝ × ℝ) (hz : z ∈ R) : 1 ≤ (1-z.1-z.2)/z.2 := by
    apply (le_div_iff₀ (hu z hz)).mpr
    linarith [hz.1.2, hz.2.2]
  have hc : ContinuousOn (fun z : ℝ × ℝ => (1-z.1-z.2)/z.2) R :=
    ((continuousOn_const.sub continuous_fst.continuousOn).sub continuous_snd.continuousOn).div
      continuous_snd.continuousOn (fun z hz => (hu z hz).ne')
  exact (hw.comp hc (fun z hz => ha z hz)).div (by fun_prop)
    (fun z hz => (mul_pos (ht z hz) (sq_pos_of_pos (hu z hz))).ne')

/-- Pages 281 and 282: the full kernel inner integral is continuous.
Same proof as Buchstab564.full_inner_continuousOn. -/
theorem full_inner_continuousOn' (w : ℝ → ℝ) (hw : ContinuousOn w (Set.Ici 1)) (i : Fin 16) :
    let r := numericData i
    ContinuousOn (fun t : ℝ => ∫ u in ((r 2 : ℝ)+r 3*t)..((r 4 : ℝ)+r 5*t),
      w ((1-t-u)/u) / (t*u^2)) (Set.Icc (r 0 : ℝ) (r 1)) := by
  dsimp
  have hab : (numericData i 0 : ℝ) ≤ numericData i 1 := by
    fin_cases i <;> norm_num [numericData]
  have hF : ContinuousOn (fun z : ℝ × ℝ => w ((1-z.1-z.2)/z.2) / (z.1*z.2^2))
      (Set.Icc (numericData i 0 : ℝ) (numericData i 1) ×ˢ Set.Icc (1/10:ℝ) (1/5)) := by
    apply (full_kernel_continuousOn' w hw).mono
    intro z hz
    obtain ⟨ht, ht', _⟩ := row_endpoints i z.1 hz.1.1 hz.1.2
    exact ⟨⟨ht,ht'⟩,hz.2⟩
  apply moving_integral_continuousOn
    (fun t u : ℝ => w ((1-t-u)/u) / (t*u^2))
    (numericData i 0) (numericData i 1) (1/10) (1/5)
    (fun t => (numericData i 2 : ℝ)+numericData i 3*t)
    (fun t => (numericData i 4 : ℝ)+numericData i 5*t)
    hab (by norm_num) hF (by fun_prop) (by fun_prop)
  intro t ht
  obtain ⟨_, _, hl, hlu, hu⟩ := row_endpoints i t ht.1 ht.2
  exact ⟨hl, hlu.trans hu, hl.trans hlu, hu⟩

/-- Pages 261, 281 and 282: the source lower kernel is below the full kernel.
Same proof as Buchstab564.row_kernel_buchstab_lower. -/
theorem row_kernel_lower' (w : ℝ → ℝ)
    (hinit : ∀ s : ℝ, 2 ≤ s → s ≤ 3 → w s = buchstabInitial s)
    (hglobal : ∀ s : ℝ, 3 ≤ s → 0.5607 ≤ w s)
    (i : Fin 16) (t u : ℝ)
    (htl : (numericData i 0 : ℝ) ≤ t) (htu : t ≤ (numericData i 1 : ℝ))
    (hul : (numericData i 2 : ℝ)+numericData i 3*t ≤ u)
    (huu : u ≤ (numericData i 4 : ℝ)+numericData i 5*t) :
    kernel i t u ≤ w ((1-t-u)/u) / (t*u^2) := by
  obtain ⟨ht, hu, hv, _⟩ := row_kernel_bounds i t u htl htu hul huu
  have hr := row_buchstab_range i t u htl htu hul huu
  by_cases hk : isLog i = true
  · simp only [hk, ↓reduceIte] at hr
    rw [hinit _ hr.1 hr.2]
    simpa only [kernel, hk, ↓reduceIte] using
      (initial_kernel_high t u ht hu hv hr.1).ge
  · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hr
    simpa only [kernel, hk, Bool.false_eq_true, ↓reduceIte] using
      div_le_div_of_nonneg_right (hglobal _ hr) (mul_pos ht (sq_pos_of_pos hu)).le

/-- Pages 281 and 282: each printed lower integral is below the full Buchstab row integral.
Same proof as Buchstab564.row_integral_buchstab_lower. -/
theorem row_integral_lower' (w : ℝ → ℝ) (hw : ContinuousOn w (Set.Ici 1))
    (hinit : ∀ s : ℝ, 2 ≤ s → s ≤ 3 → w s = buchstabInitial s)
    (hglobal : ∀ s : ℝ, 3 ≤ s → 0.5607 ≤ w s) (i : Fin 16) :
    sourceIntegral i ≤ fullRow w i := by
  dsimp [sourceIntegral, fullRow]
  have hab : (numericData i 0 : ℝ) ≤ numericData i 1 := by
    fin_cases i <;> norm_num [numericData]
  apply intervalIntegral.integral_mono_on hab
    ((source_inner_continuousOn i).intervalIntegrable_of_Icc hab)
    ((full_inner_continuousOn' w hw i).intervalIntegrable_of_Icc hab)
  intro t ht
  obtain ⟨ht1, ht2, hl, hlu, hu⟩ := row_endpoints i t ht.1 ht.2
  have hk : ContinuousOn (kernel i t) (Set.Icc ((numericData i 2 : ℝ)+numericData i 3*t)
      ((numericData i 4 : ℝ)+numericData i 5*t)) :=
    (kernel_continuousOn i).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun u hu' => ⟨⟨ht1,ht2⟩,⟨hl.trans hu'.1,hu'.2.trans hu⟩⟩)
  have hf : ContinuousOn (fun u : ℝ => w ((1-t-u)/u) / (t*u^2))
      (Set.Icc ((numericData i 2 : ℝ)+numericData i 3*t)
      ((numericData i 4 : ℝ)+numericData i 5*t)) :=
    (full_kernel_continuousOn' w hw).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun u hu' => ⟨⟨ht1,ht2⟩,⟨hl.trans hu'.1,hu'.2.trans hu⟩⟩)
  apply intervalIntegral.integral_mono_on hlu (hk.intervalIntegrable_of_Icc hlu)
    (hf.intervalIntegrable_of_Icc hlu)
  intro u hu'
  exact row_kernel_lower' w hinit hglobal i t u ht.1 ht.2 hu'.1 hu'.2

/-- Jia page 261 display 40 and page 262 Lemma 21: the defining properties of the
Buchstab function, continuity from one, the value 1/u on one to two, and the
delay integral equation u w u = 1 + integral of w from 1 to u - 1 for u at least two.
These are exactly the hypotheses of Decomp578c.lemma21_rough_asymptotic. -/
def IsBuchstab (w : ℝ → ℝ) : Prop :=
  ContinuousOn w (Set.Ici 1) ∧ (∀ u : ℝ, 1 ≤ u → u ≤ 2 → w u = 1 / u) ∧
    (∀ u : ℝ, 2 ≤ u → u * w u = 1 + ∫ s in (1 : ℝ)..(u - 1), w s)

/-- Jia page 280, the main term of the arithmetic B model after Lemma 21 on page 262:
each pair p, q of a source region contributes w of log t over log q times t over log q,
where t = Y / (p q) is the cofactor length. Same finite index set as roughModel. -/
def buchstabMain (labels : Finset ℕ) (w : ℝ → ℝ) (Y : ℝ) : ℝ :=
  ∑ p ∈ range (⌊2 * Y⌋₊ + 1), ∑ q ∈ range (⌊2 * Y⌋₊ + 1),
    if p.Prime ∧ q.Prime ∧ regionIndex Y p q ∈ labels then
      w (Real.log (Y / ((p : ℝ) * q)) / Real.log q) * ((Y / ((p : ℝ) * q)) / Real.log q)
    else 0

/-- Jia page 261 display 40: the Buchstab function exists, by the explicit construction
Buchstab578.buchstab_exists. -/
theorem isBuchstab_exists : ∃ w : ℝ → ℝ, IsBuchstab w :=
  Buchstab578.buchstab_exists

/-- Jia page 261 display 40 and page 262 Lemma 20: the global numerical lower bound
w s at least 0.5607 for every s at least three, by uniqueness Buchstab578.solution_eq_buchstab
and the grid propagation Decomp578e.global_three_from_grid. -/
theorem buchstab_global_lower (w : ℝ → ℝ) (hw : IsBuchstab w) :
    ∀ s : ℝ, 3 ≤ s → (0.5607 : ℝ) ≤ w s := by
  intro s hs
  rw [Buchstab578.solution_eq_buchstab w hw.2.1 hw.2.2 s (by linarith)]
  exact (Decomp578e.global_three_from_grid s hs).1

/-- Jia page 261 display 40: the delay equation gives the explicit second segment
w s = (1 + log (s - 1)) / s on two to three. -/
theorem buchstab_initial_segment (w : ℝ → ℝ) (hw : IsBuchstab w) :
    ∀ s : ℝ, 2 ≤ s → s ≤ 3 → w s = buchstabInitial s := by
  intro s hs2 hs3
  obtain ⟨_, h12, hdelay⟩ := hw
  have hd := hdelay s hs2
  have hint : (∫ x in (1 : ℝ)..(s - 1), w x) = ∫ x in (1 : ℝ)..(s - 1), x⁻¹ := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    rw [h12 x hx.1 (by linarith [hx.2]), one_div]
  rw [hint, integral_inv_of_pos (by norm_num) (by linarith), div_one] at hd
  rw [buchstabInitial_eq_log hs2]
  have hs0 : (0 : ℝ) < s := by linarith
  field_simp
  linarith


private lemma region_pq_log_bounds (Y p q a b c d e f : ℝ) (hY : 1 < Y)
    (hp : 0 < p) (hq : 0 < q)
    (ha : 1/3 ≤ a) (hb : b ≤ 1/2) (hc : c ≤ 0) (he : e < 0)
    (hql : 1/10 ≤ b * c + d) (hqu : a * e + f ≤ 1/5)
    (hplo : Y ^ a < p) (hphi : p ≤ Y ^ b)
    (hqlo : p ^ c * Y ^ d < q) (hqhi : q < p ^ e * Y ^ f) :
    Y ^ (1/3 : ℝ) < p ∧ p ≤ Y ^ (1/2 : ℝ) ∧
      Y ^ (1/10 : ℝ) < q ∧ q ≤ Y ^ (1/5 : ℝ) := by
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := hY.le
  have hple : Y ^ (1/3:ℝ) ≤ Y ^ a := Real.rpow_le_rpow_of_exponent_le hY1 ha
  have hpge : p ≤ Y ^ (1/2:ℝ) := hphi.trans (Real.rpow_le_rpow_of_exponent_le hY1 hb)
  have hpc : Y ^ (b * c) ≤ p ^ c := by
    have h1 : (Y ^ b) ^ c ≤ p ^ c := Real.rpow_le_rpow_of_nonpos hp hphi hc
    rwa [← Real.rpow_mul hY0.le b c] at h1
  have hYd : 0 < Y ^ d := Real.rpow_pos_of_pos hY0 d
  have hqle : Y ^ (1/10:ℝ) < q := by
    have h1 : Y ^ (b * c + d) < q := by
      calc Y ^ (b * c + d) = Y ^ (b * c) * Y ^ d := by rw [Real.rpow_add hY0]
        _ ≤ p ^ c * Y ^ d := mul_le_mul_of_nonneg_right hpc hYd.le
        _ < q := hqlo
    exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hY1 hql) h1
  have hpe : p ^ e < Y ^ (a * e) := by
    have h1 : p ^ e < (Y ^ a) ^ e :=
      Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos hY0 a) hplo he
    rwa [← Real.rpow_mul hY0.le a e] at h1
  have hYf : 0 ≤ Y ^ f := (Real.rpow_pos_of_pos hY0 f).le
  have hqge : q ≤ Y ^ (1/5:ℝ) := by
    have h1 : q < Y ^ (a * e + f) := by
      calc q < p ^ e * Y ^ f := hqhi
        _ ≤ Y ^ (a * e) * Y ^ f := mul_le_mul_of_nonneg_right hpe.le hYf
        _ = Y ^ (a * e + f) := by rw [Real.rpow_add hY0]
    exact h1.le.trans (Real.rpow_le_rpow_of_exponent_le hY1 hqu)
  exact ⟨lt_of_le_of_lt hple hplo, hpge, hqle, hqge⟩

set_option maxHeartbeats 2000000 in
private lemma regionIndex_labels11_bounds (Y : ℝ) (hY : 1 < Y) (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime)
    (hreg : regionIndex Y p q ∈ labels11) :
    Y ^ (1/3:ℝ) < (p:ℝ) ∧ (p:ℝ) ≤ Y ^ (1/2:ℝ) ∧
      Y ^ (1/10:ℝ) < (q:ℝ) ∧ (q:ℝ) ≤ Y ^ (1/5:ℝ) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq.pos
  unfold regionIndex at hreg
  split_ifs at hreg with hex
  · obtain ⟨_, hplo, hphi, hqlo, hqhi⟩ := Nat.find_spec hex
    have hmem := hreg
    simp only [labels11, mem_insert, mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h | h
    · rw [h] at hplo hphi hqlo hqhi
      exact region_pq_log_bounds Y (p:ℝ) (q:ℝ)
        ((regionData 33 0 : ℚ) : ℝ) ((regionData 33 1 : ℚ) : ℝ)
        ((regionData 33 2 : ℚ) : ℝ) ((regionData 33 3 : ℚ) : ℝ)
        ((regionData 33 4 : ℚ) : ℝ) ((regionData 33 5 : ℚ) : ℝ)
        hY hp0 hq0 (by simp only [regionData]; norm_num) (by simp only [regionData]; norm_num)
        (by simp only [regionData]; norm_num) (by simp only [regionData]; norm_num)
        (by simp only [regionData]; norm_num) (by simp only [regionData]; norm_num)
        hplo hphi hqlo hqhi
    · rw [h] at hplo hphi hqlo hqhi
      exact region_pq_log_bounds Y (p:ℝ) (q:ℝ)
        ((regionData 36 0 : ℚ) : ℝ) ((regionData 36 1 : ℚ) : ℝ)
        ((regionData 36 2 : ℚ) : ℝ) ((regionData 36 3 : ℚ) : ℝ)
        ((regionData 36 4 : ℚ) : ℝ) ((regionData 36 5 : ℚ) : ℝ)
        hY hp0 hq0 (by simp only [regionData]; norm_num) (by simp only [regionData]; norm_num)
        (by simp only [regionData]; norm_num) (by simp only [regionData]; norm_num)
        (by simp only [regionData]; norm_num) (by simp only [regionData]; norm_num)
        hplo hphi hqlo hqhi
    · rw [h] at hplo hphi hqlo hqhi
      exact region_pq_log_bounds Y (p:ℝ) (q:ℝ)
        ((regionData 38 0 : ℚ) : ℝ) ((regionData 38 1 : ℚ) : ℝ)
        ((regionData 38 2 : ℚ) : ℝ) ((regionData 38 3 : ℚ) : ℝ)
        ((regionData 38 4 : ℚ) : ℝ) ((regionData 38 5 : ℚ) : ℝ)
        hY hp0 hq0 (by simp only [regionData]; norm_num) (by simp only [regionData]; norm_num)
        (by simp only [regionData]; norm_num) (by simp only [regionData]; norm_num)
        (by simp only [regionData]; norm_num) (by simp only [regionData]; norm_num)
        hplo hphi hqlo hqhi
    · rw [h] at hplo hphi hqlo hqhi
      exact region_pq_log_bounds Y (p:ℝ) (q:ℝ)
        ((regionData 40 0 : ℚ) : ℝ) ((regionData 40 1 : ℚ) : ℝ)
        ((regionData 40 2 : ℚ) : ℝ) ((regionData 40 3 : ℚ) : ℝ)
        ((regionData 40 4 : ℚ) : ℝ) ((regionData 40 5 : ℚ) : ℝ)
        hY hp0 hq0 (by simp only [regionData]; norm_num) (by simp only [regionData]; norm_num)
        (by simp only [regionData]; norm_num) (by simp only [regionData]; norm_num)
        (by simp only [regionData]; norm_num) (by simp only [regionData]; norm_num)
        hplo hphi hqlo hqhi
    · rw [h] at hplo hphi hqlo hqhi
      exact region_pq_log_bounds Y (p:ℝ) (q:ℝ)
        ((regionData 42 0 : ℚ) : ℝ) ((regionData 42 1 : ℚ) : ℝ)
        ((regionData 42 2 : ℚ) : ℝ) ((regionData 42 3 : ℚ) : ℝ)
        ((regionData 42 4 : ℚ) : ℝ) ((regionData 42 5 : ℚ) : ℝ)
        hY hp0 hq0 (by simp only [regionData]; norm_num) (by simp only [regionData]; norm_num)
        (by simp only [regionData]; norm_num) (by simp only [regionData]; norm_num)
        (by simp only [regionData]; norm_num) (by simp only [regionData]; norm_num)
        hplo hphi hqlo hqhi
    · rw [h] at hplo hphi hqlo hqhi
      exact region_pq_log_bounds Y (p:ℝ) (q:ℝ)
        ((regionData 46 0 : ℚ) : ℝ) ((regionData 46 1 : ℚ) : ℝ)
        ((regionData 46 2 : ℚ) : ℝ) ((regionData 46 3 : ℚ) : ℝ)
        ((regionData 46 4 : ℚ) : ℝ) ((regionData 46 5 : ℚ) : ℝ)
        hY hp0 hq0 (by simp only [regionData]; norm_num) (by simp only [regionData]; norm_num)
        (by simp only [regionData]; norm_num) (by simp only [regionData]; norm_num)
        (by simp only [regionData]; norm_num) (by simp only [regionData]; norm_num)
        hplo hphi hqlo hqhi
    · rw [h] at hplo hphi hqlo hqhi
      exact region_pq_log_bounds Y (p:ℝ) (q:ℝ)
        ((regionData 49 0 : ℚ) : ℝ) ((regionData 49 1 : ℚ) : ℝ)
        ((regionData 49 2 : ℚ) : ℝ) ((regionData 49 3 : ℚ) : ℝ)
        ((regionData 49 4 : ℚ) : ℝ) ((regionData 49 5 : ℚ) : ℝ)
        hY hp0 hq0 (by simp only [regionData]; norm_num) (by simp only [regionData]; norm_num)
        (by simp only [regionData]; norm_num) (by simp only [regionData]; norm_num)
        (by simp only [regionData]; norm_num) (by simp only [regionData]; norm_num)
        hplo hphi hqlo hqhi
  · simp [labels11] at hreg

private lemma sifted_multiples_card_fsm (L U d : ℕ) (z : ℝ) (hd : 0 < d)
    (hrough : ∀ r : ℕ, r.Prime → (r:ℝ) < z → ¬ r ∣ d) :
    ((Ioc L U).filter (fun a => d ∣ a ∧
      ∀ r : ℕ, r.Prime → (r:ℝ) < z → ¬ r ∣ a)).card =
    ((Ioc (L / d) (U / d)).filter (fun m =>
      ∀ r : ℕ, r.Prime → (r:ℝ) < z → ¬ r ∣ m)).card := by
  classical
  symm
  apply Finset.card_bij (fun m _ => m * d)
  · intro m hm
    obtain ⟨hmI, hmR⟩ := mem_filter.mp hm
    obtain ⟨hL, hU⟩ := mem_Ioc.mp hmI
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mp hL,
      (Nat.le_div_iff_mul_le hd).mp hU⟩, dvd_mul_left d m, ?_⟩
    intro r hr hrz hrmd
    rcases hr.dvd_mul.mp hrmd with hrm | hrd
    · exact hmR r hr hrz hrm
    · exact hrough r hr hrz hrd
  · intro m hm k hk hmk
    exact Nat.eq_of_mul_eq_mul_right hd hmk
  · intro a ha
    obtain ⟨haI, hda, haR⟩ := mem_filter.mp ha
    obtain ⟨m, rfl⟩ := hda
    refine ⟨m, mem_filter.mpr ⟨?_, ?_⟩, Nat.mul_comm m d⟩
    · apply mem_Ioc.mpr
      constructor
      · apply (Nat.div_lt_iff_lt_mul hd).mpr
        simpa only [Nat.mul_comm] using (mem_Ioc.mp haI).1
      · apply (Nat.le_div_iff_mul_le hd).mpr
        simpa only [Nat.mul_comm] using (mem_Ioc.mp haI).2
    · intro r hr hrz hrm
      exact haR r hr hrz (dvd_mul_of_dvd_right hrm d)

private lemma roughCount_eq_sieved_card (Y : ℝ) (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hqp : q ≤ p) :
    roughCount Y (p * q) q =
      (Sieve565.sieved (Ioc ⌊Y / ((p:ℝ) * q)⌋₊ ⌊2 * (Y / ((p:ℝ) * q))⌋₊) 1 (q:ℝ)).card := by
  unfold roughCount
  have hrough : ∀ r : ℕ, r.Prime → (r:ℝ) < (q:ℝ) → ¬ r ∣ p * q := by
    intro r hr hrq hrd
    have hrq' : r < q := by exact_mod_cast hrq
    rcases hr.dvd_mul.mp hrd with hrp | hrq
    · have he : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
      omega
    · have he : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp hrq
      omega
  have hc := sifted_multiples_card_fsm ⌊Y⌋₊ ⌊2 * Y⌋₊ (p * q) (q:ℝ)
    (Nat.mul_pos hp.pos hq.pos) hrough
  have hfloor1 : ⌊Y⌋₊ / (p*q) = ⌊Y / ((p:ℝ) * q)⌋₊ := by
    have h := (Nat.floor_div_natCast (K := ℝ) Y (p*q)).symm
    simpa only [Nat.cast_mul] using h
  have hfloor2 : ⌊2*Y⌋₊ / (p*q) = ⌊2 * (Y / ((p:ℝ) * q))⌋₊ := by
    have h := (Nat.floor_div_natCast (K := ℝ) (2*Y) (p*q)).symm
    have he : (2*Y) / (((p*q : ℕ)) : ℝ) = 2 * (Y / ((p:ℝ) * q)) := by
      rw [Nat.cast_mul]; field_simp
    calc ⌊2*Y⌋₊ / (p*q) = ⌊(2*Y) / (((p*q : ℕ)) : ℝ)⌋₊ := h
      _ = ⌊2 * (Y / ((p:ℝ) * q))⌋₊ := by rw [he]
  have hmem : (Ioc (⌊Y⌋₊ / (p*q)) (⌊2*Y⌋₊ / (p*q))).filter
      (fun m => ∀ r : ℕ, r.Prime → (r:ℝ) < (q:ℝ) → ¬ r ∣ m)
      = Sieve565.sieved (Ioc (⌊Y⌋₊ / (p*q)) (⌊2*Y⌋₊ / (p*q))) 1 (q:ℝ) := by
    ext m
    simp only [Sieve565.sieved, mem_filter]
    constructor
    · rintro ⟨hm, hR⟩
      exact ⟨hm, fun r hr hrz h1 hrm => hR r hr hrz hrm⟩
    · rintro ⟨hm, hR⟩
      exact ⟨hm, fun r hr hrz hrm => hR r hr hrz hr.not_dvd_one hrm⟩
  rw [hc, hmem, hfloor1, hfloor2]

private lemma log_le_rpow_three_tenths (Y : ℝ) (hY : 1 < Y) (hlog : 1000 ≤ Real.log Y) :
    Real.log Y ≤ Y ^ (3 / 10 : ℝ) := by
  have hY0 : 0 < Y := by linarith
  have h1 : Real.log Y ≤ 4 * Y ^ (1 / 4 : ℝ) := by
    have h := Real.log_le_rpow_div (x := Y) hY0.le (by norm_num : (0:ℝ) < 1/4)
    calc Real.log Y ≤ Y ^ (1/4:ℝ) / (1/4:ℝ) := h
      _ = 4 * Y ^ (1/4:ℝ) := by ring
  have h4 : (4:ℝ) ≤ Y ^ (1 / 20 : ℝ) := by
    rw [Real.le_rpow_iff_log_le (by norm_num : (0:ℝ) < 4) hY0]
    have hlog4 : Real.log 4 ≤ 4 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
      linarith
    nlinarith [hlog]
  have hmul : 4 * Y ^ (1 / 4 : ℝ) ≤ Y ^ (1 / 4 : ℝ) * Y ^ (1 / 20 : ℝ) := by
    have hYq : 0 ≤ Y ^ (1 / 4 : ℝ) := Real.rpow_nonneg hY0.le _
    calc 4 * Y ^ (1 / 4 : ℝ) = Y ^ (1 / 4 : ℝ) * 4 := by ring
      _ ≤ Y ^ (1 / 4 : ℝ) * Y ^ (1 / 20 : ℝ) := mul_le_mul_of_nonneg_left h4 hYq
  have hsum : Y ^ (1 / 4 : ℝ) * Y ^ (1 / 20 : ℝ) = Y ^ (3 / 10 : ℝ) := by
    rw [← Real.rpow_add hY0]
    norm_num
  linarith [h1, hmul, hsum]


private lemma pair_rough_lower (w : ℝ → ℝ) (hw : IsBuchstab w)
    (C : ℝ) (hC : 0 < C)
    (hdens : ∀ X : ℝ, C ≤ X → ∀ z : ℕ, X ^ (1/10:ℝ) ≤ (z:ℝ) →
      ∀ a b : ℕ, 1 ≤ a → (b:ℝ) ≤ X →
      |∑ n ∈ Ioc a b, (BHP1997.Task308.roughIndicator n z -
          ModelCount583.sourceBuchstab (Real.log n / Real.log z) / Real.log z)| ≤
        C * b * Real.log X ^ (-(2:ℝ)))
    (Y : ℝ) (hY : 1 < Y) (hlog1000 : 1000 ≤ Real.log Y) (hCY : C ≤ Y)
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hreg : regionIndex Y p q ∈ labels11) :
    w (Real.log (Y / ((p:ℝ) * q)) / Real.log (q:ℝ)) *
        ((Y / ((p:ℝ) * q)) / Real.log (q:ℝ)) -
      (2 * C + 200 * Real.log 2 + 10) * (Y / ((p:ℝ) * q)) / (Real.log Y)^2
      ≤ (roughCount Y (p * q) q : ℝ) := by
  obtain ⟨hPlo, hPhi, hQlo, hQhi⟩ := regionIndex_labels11_bounds Y hY p q hp hq hreg
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := hY.le
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hq1 : (1:ℝ) < q := by exact_mod_cast hq.one_lt
  have hlogY : 0 < Real.log Y := Real.log_pos hY
  have hlogq : 0 < Real.log (q:ℝ) := Real.log_pos hq1
  have hY15 : Y ^ (1/5:ℝ) ≤ Y ^ (1/3:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  have hqplt : (q:ℝ) < (p:ℝ) := by linarith [hQhi, hY15, hPlo]
  have hqp : q ≤ p := by exact_mod_cast hqplt.le
  set t : ℝ := Y / ((p:ℝ) * q) with htdef
  have hpqpos : 0 < (p:ℝ) * q := mul_pos hp0 hq0
  have htpos : 0 < t := by rw [htdef]; positivity
  have hlp : Real.log (p:ℝ) ≤ (1/2) * Real.log Y := by
    have h := Real.log_le_log hp0 hPhi
    rwa [Real.log_rpow hY0] at h
  have hlq : Real.log (q:ℝ) ≤ (1/5) * Real.log Y := by
    have h := Real.log_le_log hq0 hQhi
    rwa [Real.log_rpow hY0] at h
  have hlogt_eq : Real.log t = Real.log Y - Real.log (p:ℝ) - Real.log (q:ℝ) := by
    rw [htdef, Real.log_div hY0.ne' hpqpos.ne', Real.log_mul hp0.ne' hq0.ne']
    ring
  have hY310_t : Y ^ (3/10:ℝ) ≤ t := by
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hY0 _) htpos).mp
    rw [Real.log_rpow hY0, hlogt_eq]
    linarith
  have htlog : Real.log Y ≤ t :=
    le_trans (log_le_rpow_three_tenths Y hY (by linarith)) hY310_t
  have hY15_310 : Y ^ (1/5:ℝ) ≤ Y ^ (3/10:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  have hqt : (q:ℝ) ≤ t := hQhi.trans (hY15_310.trans hY310_t)
  set a : ℕ := ⌊t⌋₊ with ha
  set b : ℕ := ⌊2 * t⌋₊ with hb
  have ha1 : 1 ≤ a := by
    rw [ha]
    apply Nat.le_floor
    rw [Nat.cast_one]
    linarith
  have hab : a ≤ b := by
    rw [ha, hb]; exact Nat.floor_mono (by linarith [htpos])
  have hb_le_Y : (b:ℝ) ≤ Y := by
    have hb_le : (b:ℝ) ≤ 2*t := by
      rw [hb]; exact Nat.floor_le (by positivity)
    have hpq4 : (4:ℝ) ≤ (p:ℝ) * q := by
      have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp.two_le
      have hq2 : (2:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq.two_le
      nlinarith
    have ht_le : t ≤ Y / 4 := by
      rw [htdef, div_le_div_iff₀ hpqpos (by norm_num : (0:ℝ) < 4)]
      have h := mul_le_mul_of_nonneg_left hpq4 hY0.le
      nlinarith
    linarith
  have hzq : Y ^ (1/10:ℝ) ≤ (q:ℝ) := hQlo.le
  set S : ℝ := ∑ n ∈ Ioc a b,
    ModelCount583.sourceBuchstab (Real.log n / Real.log (q:ℝ)) / Real.log (q:ℝ) with hSdef
  have hD := hdens Y hCY q hzq a b ha1 hb_le_Y
  rw [Finset.sum_sub_distrib] at hD
  have hsieve : roughCount Y (p*q) q =
      (Sieve565.sieved (Ioc a b) 1 (q:ℝ)).card := by
    simpa [htdef, ha, hb] using roughCount_eq_sieved_card Y p q hp hq hqp
  have hsumR : (∑ n ∈ Ioc a b, BHP1997.Task308.roughIndicator n q) =
      (roughCount Y (p * q) q : ℝ) := by
    rw [hsieve]
    exact ModelCount583.rough_indicator_sum_eq_sieved_card (Ioc a b) q
  rw [hsumR] at hD
  have hRD : |(roughCount Y (p * q) q : ℝ) - S| ≤
      C * b * Real.log Y ^ (-(2:ℝ)) := by
    rw [hSdef]
    exact hD
  set s : ℝ := Real.log t / Real.log (q:ℝ) with hsdef
  have hs1 : 1 ≤ s := by
    rw [hsdef, le_div_iff₀ hlogq]
    simpa using Real.log_le_log hq0 hqt
  have hterm : ∀ n ∈ Ioc a b,
      |ModelCount583.sourceBuchstab (Real.log n / Real.log (q:ℝ)) / Real.log (q:ℝ)
        - w s / Real.log (q:ℝ)| ≤
      (Real.log 2 / Real.log (q:ℝ)) / Real.log (q:ℝ) := by
    intro n hn
    obtain ⟨hna, hnb⟩ := mem_Ioc.mp hn
    have hna_floor : ⌊t⌋₊ < n := by simpa [ha] using hna
    have hnt : t < n := Nat.lt_of_floor_lt hna_floor
    have hnb_floor : n ≤ ⌊2*t⌋₊ := by simpa [hb] using hnb
    have hnb2 : (n:ℝ) ≤ 2*t :=
      (Nat.cast_le.mpr hnb_floor).trans (Nat.floor_le (by positivity))
    have hnpos : 0 < (n:ℝ) := by
      have hn0 : 0 < n := by omega
      exact_mod_cast hn0
    have hlogn_lo : Real.log t ≤ Real.log (n:ℝ) := Real.log_le_log htpos hnt.le
    have hlogn_hi : Real.log (n:ℝ) ≤ Real.log (2*t) := Real.log_le_log hnpos hnb2
    have hlog2t : Real.log (2*t) = Real.log 2 + Real.log t := by
      rw [Real.log_mul (by norm_num) htpos.ne']
    have hu_ge : s ≤ Real.log (n:ℝ) / Real.log (q:ℝ) := by
      rw [hsdef]
      exact div_le_div_of_nonneg_right hlogn_lo hlogq.le
    have hu_le : Real.log (n:ℝ) / Real.log (q:ℝ) ≤ s + Real.log 2 / Real.log (q:ℝ) := by
      have h := div_le_div_of_nonneg_right hlogn_hi hlogq.le
      rw [hlog2t] at h
      have he : (Real.log 2 + Real.log t) / Real.log (q:ℝ) =
          s + Real.log 2 / Real.log (q:ℝ) := by rw [hsdef]; ring
      rwa [he] at h
    have hlip := LeanLab.BHP1997.Decomp514a.two_density_buchstab_lipschitz
      ModelCount583.sourceBuchstab_isBuchstab ModelCount583.sourceBuchstab_zeroBelowOne
      hs1 hu_ge
    have hsw : ModelCount583.sourceBuchstab s = w s := by
      have hsource : ModelCount583.sourceBuchstab s = Buchstab578.buchstab s := by
        unfold ModelCount583.sourceBuchstab
        rw [if_neg (by linarith : ¬ s < 1)]
      rw [hsource, Buchstab578.solution_eq_buchstab w hw.2.1 hw.2.2 s hs1]
    have hclose : |ModelCount583.sourceBuchstab (Real.log (n:ℝ) / Real.log (q:ℝ)) - w s| ≤
        Real.log 2 / Real.log (q:ℝ) := by
      rw [← hsw, abs_sub_comm]
      exact hlip.trans (by linarith [hu_le])
    calc |ModelCount583.sourceBuchstab (Real.log n / Real.log (q:ℝ)) / Real.log (q:ℝ)
          - w s / Real.log (q:ℝ)|
        = |ModelCount583.sourceBuchstab (Real.log (n:ℝ) / Real.log (q:ℝ)) - w s| /
            Real.log (q:ℝ) := by
          rw [← sub_div, abs_div, abs_of_pos hlogq]
      _ ≤ (Real.log 2 / Real.log (q:ℝ)) / Real.log (q:ℝ) :=
          div_le_div_of_nonneg_right hclose hlogq.le
  have hSdiff : |S - ∑ n ∈ Ioc a b, w s / Real.log (q:ℝ)| ≤
      (∑ n ∈ Ioc a b, (Real.log 2 / Real.log (q:ℝ)) / Real.log (q:ℝ)) := by
    rw [hSdef, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
  have hsumw : (∑ n ∈ Ioc a b, w s / Real.log (q:ℝ)) =
      ((b - a : ℕ) : ℝ) * (w s / Real.log (q:ℝ)) := by
    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
  have hsumerr : (∑ n ∈ Ioc a b, (Real.log 2 / Real.log (q:ℝ)) / Real.log (q:ℝ)) =
      ((b - a : ℕ) : ℝ) * ((Real.log 2 / Real.log (q:ℝ)) / Real.log (q:ℝ)) := by
    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
  have hN_le : ((b - a : ℕ) : ℝ) ≤ 2*t := by
    have hb_le : (b:ℝ) ≤ 2*t := by
      rw [hb]; exact Nat.floor_le (by positivity)
    rw [Nat.cast_sub hab]
    have : (0:ℝ) ≤ a := Nat.cast_nonneg a
    linarith
  have hN_close : |((b - a : ℕ) : ℝ) - t| ≤ 1 := by
    have ha_le : (a:ℝ) ≤ t := by rw [ha]; exact Nat.floor_le htpos.le
    have ha_lt : t < (a:ℝ) + 1 := by rw [ha]; exact Nat.lt_floor_add_one t
    have hb_le : (b:ℝ) ≤ 2*t := by rw [hb]; exact Nat.floor_le (by positivity)
    have hb_lt : 2*t < (b:ℝ) + 1 := by rw [hb]; exact Nat.lt_floor_add_one (2*t)
    rw [Nat.cast_sub hab, abs_le]
    constructor <;> linarith
  have hw_bound : |w s| ≤ 1 := by
    have hwb : w s = Buchstab578.buchstab s :=
      Buchstab578.solution_eq_buchstab w hw.2.1 hw.2.2 s hs1
    rw [hwb]
    have hb := Bounds578.buchstab_basic_bounds s hs1
    rw [abs_le]
    constructor <;> linarith [hb.1, hb.2]
  have hWN_close : |((b - a : ℕ) : ℝ) * (w s / Real.log (q:ℝ)) -
      w s * t / Real.log (q:ℝ)| ≤ 1 / Real.log (q:ℝ) := by
    have he : ((b - a : ℕ) : ℝ) * (w s / Real.log (q:ℝ)) -
        w s * t / Real.log (q:ℝ) =
        w s * (((b - a : ℕ) : ℝ) - t) / Real.log (q:ℝ) := by
      field_simp [hlogq.ne']
    rw [he, abs_div, abs_mul, abs_of_pos hlogq]
    calc |w s| * |((b - a : ℕ) : ℝ) - t| / Real.log (q:ℝ)
        ≤ 1 * 1 / Real.log (q:ℝ) := by
          apply div_le_div_of_nonneg_right _ hlogq.le
          exact mul_le_mul hw_bound hN_close (abs_nonneg _) (by norm_num)
      _ = 1 / Real.log (q:ℝ) := by ring
  have hS_close : |S - w s * t / Real.log (q:ℝ)| ≤
      2*t * Real.log 2 / (Real.log (q:ℝ))^2 + 1 / Real.log (q:ℝ) := by
    have hSdiff' : |S - ((b - a : ℕ) : ℝ) * (w s / Real.log (q:ℝ))| ≤
        ((b - a : ℕ) : ℝ) * ((Real.log 2 / Real.log (q:ℝ)) / Real.log (q:ℝ)) := by
      simpa only [hsumw, hsumerr] using hSdiff
    have htri : |S - w s * t / Real.log (q:ℝ)| ≤
        |S - ((b - a : ℕ) : ℝ) * (w s / Real.log (q:ℝ))| +
        |((b - a : ℕ) : ℝ) * (w s / Real.log (q:ℝ)) - w s * t / Real.log (q:ℝ)| := by
      calc |S - w s * t / Real.log (q:ℝ)|
          = |(S - ((b - a : ℕ) : ℝ) * (w s / Real.log (q:ℝ))) +
              (((b - a : ℕ) : ℝ) * (w s / Real.log (q:ℝ)) - w s * t / Real.log (q:ℝ))| := by
            congr 1; ring
        _ ≤ _ := abs_add_le _ _
    have herr_nn : 0 ≤ (Real.log 2 / Real.log (q:ℝ)) / Real.log (q:ℝ) := by
      have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      positivity
    calc |S - w s * t / Real.log (q:ℝ)|
        ≤ |S - ((b - a : ℕ) : ℝ) * (w s / Real.log (q:ℝ))| +
          |((b - a : ℕ) : ℝ) * (w s / Real.log (q:ℝ)) - w s * t / Real.log (q:ℝ)| := htri
      _ ≤ ((b - a : ℕ) : ℝ) * ((Real.log 2 / Real.log (q:ℝ)) / Real.log (q:ℝ)) +
          1 / Real.log (q:ℝ) := add_le_add hSdiff' hWN_close
      _ ≤ 2*t * ((Real.log 2 / Real.log (q:ℝ)) / Real.log (q:ℝ)) + 1 / Real.log (q:ℝ) := by
          have := mul_le_mul_of_nonneg_right hN_le herr_nn
          linarith
      _ = 2*t * Real.log 2 / (Real.log (q:ℝ))^2 + 1 / Real.log (q:ℝ) := by
          field_simp [hlogq.ne']
  have hlogpow : Real.log Y ^ (-(2:ℝ)) = 1 / (Real.log Y)^2 := by
    rw [Real.rpow_neg hlogY.le, Real.rpow_two]
    ring
  have hRD' : |(roughCount Y (p * q) q : ℝ) - S| ≤
      2*C*t / (Real.log Y)^2 := by
    have hb_le : (b:ℝ) ≤ 2*t := by
      rw [hb]; exact Nat.floor_le (by positivity)
    calc |(roughCount Y (p * q) q : ℝ) - S|
        ≤ C * b * Real.log Y ^ (-(2:ℝ)) := hRD
      _ = C * b / (Real.log Y)^2 := by rw [hlogpow]; ring
      _ ≤ 2*C*t / (Real.log Y)^2 := by
          have hcb : C * b ≤ C * (2*t) := mul_le_mul_of_nonneg_left hb_le hC.le
          have hpos : 0 ≤ 1 / (Real.log Y)^2 := by positivity
          calc C * b / (Real.log Y)^2 = (C * b) * (1 / (Real.log Y)^2) := by ring
            _ ≤ (C * (2*t)) * (1 / (Real.log Y)^2) := mul_le_mul_of_nonneg_right hcb hpos
            _ = 2*C*t / (Real.log Y)^2 := by ring
  have hqlog : (1/10) * Real.log Y ≤ Real.log (q:ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hY0 (1/10:ℝ)) hQlo.le
    rwa [Real.log_rpow hY0] at h
  have hinvlogq : 1 / Real.log (q:ℝ) ≤ 10 / Real.log Y := by
    have h1 : 1 / Real.log (q:ℝ) ≤ 1 / ((1/10) * Real.log Y) :=
      one_div_le_one_div_of_le (by positivity) hqlog
    calc 1 / Real.log (q:ℝ) ≤ 1 / ((1/10) * Real.log Y) := h1
      _ = 10 / Real.log Y := by field_simp
  have hinvsq : 1 / (Real.log (q:ℝ))^2 ≤ 100 / (Real.log Y)^2 := by
    have hsq := mul_le_mul hinvlogq hinvlogq (by positivity) (by positivity)
    calc 1 / (Real.log (q:ℝ))^2 = (1 / Real.log (q:ℝ)) * (1 / Real.log (q:ℝ)) := by ring
      _ ≤ (10 / Real.log Y) * (10 / Real.log Y) := hsq
      _ = 100 / (Real.log Y)^2 := by ring
  have herr_absorb : 2*t * Real.log 2 / (Real.log (q:ℝ))^2 + 1 / Real.log (q:ℝ)
      ≤ (200*Real.log 2 + 10) * t / (Real.log Y)^2 := by
    have hlog2nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h1 : 2*t * Real.log 2 / (Real.log (q:ℝ))^2
        ≤ 200*t * Real.log 2 / (Real.log Y)^2 := by
      have hcoef : 0 ≤ 2*t * Real.log 2 := by positivity
      calc 2*t * Real.log 2 / (Real.log (q:ℝ))^2
          = (2*t * Real.log 2) * (1 / (Real.log (q:ℝ))^2) := by ring
        _ ≤ (2*t * Real.log 2) * (100 / (Real.log Y)^2) :=
            mul_le_mul_of_nonneg_left hinvsq hcoef
        _ = 200*t * Real.log 2 / (Real.log Y)^2 := by ring
    have h2 : 1 / Real.log (q:ℝ) ≤ 10*t / (Real.log Y)^2 := by
      have hlogY2 : 0 < (Real.log Y)^2 := sq_pos_of_pos hlogY
      calc 1 / Real.log (q:ℝ) ≤ 10 / Real.log Y := hinvlogq
        _ = 10 * Real.log Y / (Real.log Y)^2 := by field_simp [hlogY.ne']
        _ ≤ 10 * t / (Real.log Y)^2 := by
            apply div_le_div_of_nonneg_right _ hlogY2.le
            linarith [htlog]
    have hsum := add_le_add h1 h2
    have heq : 200*t * Real.log 2 / (Real.log Y)^2 + 10*t / (Real.log Y)^2 =
        (200*Real.log 2 + 10) * t / (Real.log Y)^2 := by ring
    linarith [hsum, heq]
  have hS_low : w s * t / Real.log (q:ℝ) -
      (2*t * Real.log 2 / (Real.log (q:ℝ))^2 + 1 / Real.log (q:ℝ)) ≤ S := by
    have := (abs_le.mp hS_close).1
    linarith
  have hR_low : S - 2*C*t / (Real.log Y)^2 ≤ (roughCount Y (p * q) q : ℝ) := by
    have := (abs_le.mp hRD').1
    linarith
  have hgoal_eq : (2*C + 200*Real.log 2 + 10) * t / (Real.log Y)^2 =
      2*C*t / (Real.log Y)^2 + (200*Real.log 2 + 10) * t / (Real.log Y)^2 := by ring
  have hgoal_norm : w s * (t / Real.log (q:ℝ)) = w s * t / Real.log (q:ℝ) := by ring
  linarith [hS_low, hR_low, herr_absorb, hgoal_eq, hgoal_norm]

/-- LEAF: Jia pages 280 and 281 with Lemma 21 on page 262, applied to each cofactor count
S of B_pq and q over regions 33, 36, 38, 40, 42, 46 and 49, then summed; the Lemma 21 error
is absorbed by the Mertens bound for the sum of t over log q over these regions. HARD -/
theorem rough11_lemma21_sum (w : ℝ → ℝ) (hw : IsBuchstab w) (η : ℝ) (hη : 0 < η) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      buchstabMain labels11 w Y - η * (Y / Real.log Y) ≤ roughModel labels11 Y := by
  obtain ⟨C, hC, hdens⟩ :=
    ModelCount583.rough_density_actual (1/10) 2 (by norm_num) (by norm_num)
  have hlog2nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  set E0 : ℝ := 2*C + 200*Real.log 2 + 10 with hE0def
  have hE0nn : 0 ≤ E0 := by rw [hE0def]; positivity
  set K : ℝ := E0 * 36 with hKdef
  have hKnn : 0 ≤ K := by rw [hKdef]; positivity
  set T : ℝ := max (max 280 (C+1)) (max 1000 (K / η)) with hTdef
  have hT280 : 280 ≤ T := le_trans (le_max_left 280 (C+1)) (le_max_left _ _)
  have hTC : C + 1 ≤ T := le_trans (le_max_right 280 (C+1)) (le_max_left _ _)
  have hT1000 : 1000 ≤ T := le_trans (le_max_left 1000 (K/η)) (le_max_right _ _)
  have hTK : K / η ≤ T := le_trans (le_max_right 1000 (K/η)) (le_max_right _ _)
  refine ⟨Real.exp T, ?_⟩
  intro Y hY
  have hYlog : T ≤ Real.log Y := by
    have h := Real.log_le_log (Real.exp_pos T) hY
    rwa [Real.log_exp] at h
  have hlogY : 0 < Real.log Y := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos T) hY
  have hY1 : 1 < Y := by
    have h : (1:ℝ) < Real.exp T := by
      have := Real.add_one_lt_exp (x := T) (by linarith)
      linarith
    exact h.trans_le hY
  have hY1le : 1 ≤ Y := hY1.le
  have hlog1000 : 1000 ≤ Real.log Y := by linarith
  have hlog280 : 280 ≤ Real.log Y := by linarith
  have hCY : C ≤ Y := by
    have h1 : T + 1 ≤ Real.exp T := Real.add_one_le_exp T
    have h2 : C + 1 ≤ Real.exp T := by linarith
    have h3 : Real.exp T ≤ Y := hY
    linarith
  set M : ℕ := ⌊2*Y⌋₊ + 1 with hMdef
  set Pset := Decomp588b.powerPrimes Y (1/3) (1/2) with hPsetdef
  set Qset := Decomp588b.powerPrimes Y (1/10) (1/5) with hQsetdef
  have hPsub : Pset ⊆ range M := by
    intro p hp
    rw [hPsetdef, Decomp588b.mem_powerPrimes hY0.le] at hp
    obtain ⟨hpp, hplo, hphi⟩ := hp
    have hpY : (p:ℝ) ≤ Y := by
      have hle := Real.rpow_le_rpow_of_exponent_le hY1le (by norm_num : (1/2:ℝ) ≤ 1)
      rw [Real.rpow_one] at hle
      exact hphi.trans hle
    rw [hMdef, Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.le_floor (by linarith [hY0]))
  have hQsub : Qset ⊆ range M := by
    intro q hq
    rw [hQsetdef, Decomp588b.mem_powerPrimes hY0.le] at hq
    obtain ⟨hqp, hqlo, hqhi⟩ := hq
    have hqY : (q:ℝ) ≤ Y := by
      have hle := Real.rpow_le_rpow_of_exponent_le hY1le (by norm_num : (1/5:ℝ) ≤ 1)
      rw [Real.rpow_one] at hle
      exact hqhi.trans hle
    rw [hMdef, Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.le_floor (by linarith [hY0]))
  have hterm2 : ∀ p q : ℕ,
      (if p.Prime ∧ q.Prime ∧ regionIndex Y p q ∈ labels11
        then (1:ℝ) / ((p:ℝ) * (q:ℝ)) else 0)
      ≤ (if p ∈ Pset then (1:ℝ) / (p:ℝ) else 0) *
        (if q ∈ Qset then (1:ℝ) / (q:ℝ) else 0) := by
    intro p q
    by_cases hc : p.Prime ∧ q.Prime ∧ regionIndex Y p q ∈ labels11
    · have hc0 := hc
      obtain ⟨hpp, hqp, hreg⟩ := hc
      obtain ⟨hPlo, hPhi, hQlo, hQhi⟩ :=
        regionIndex_labels11_bounds Y hY1 p q hpp hqp hreg
      have hpP : p ∈ Pset := by
        rw [hPsetdef, Decomp588b.mem_powerPrimes hY0.le]
        exact ⟨hpp, hPlo, hPhi⟩
      have hqQ : q ∈ Qset := by
        rw [hQsetdef, Decomp588b.mem_powerPrimes hY0.le]
        exact ⟨hqp, hQlo, hQhi⟩
      simp only [if_pos hc0, if_pos hpP, if_pos hqQ, one_div_mul_one_div]
      exact le_rfl
    · rw [if_neg hc]
      have h1 : 0 ≤ (if p ∈ Pset then (1:ℝ) / (p:ℝ) else 0) := by
        split_ifs <;> positivity
      have h2 : 0 ≤ (if q ∈ Qset then (1:ℝ) / (q:ℝ) else 0) := by
        split_ifs <;> positivity
      exact mul_nonneg h1 h2
  have hRsum_bound : (∑ p ∈ range M, ∑ q ∈ range M,
      (if p.Prime ∧ q.Prime ∧ regionIndex Y p q ∈ labels11
        then (1:ℝ) / ((p:ℝ) * (q:ℝ)) else 0)) ≤ 36 := by
    have hsum_le : (∑ p ∈ range M, ∑ q ∈ range M,
        (if p.Prime ∧ q.Prime ∧ regionIndex Y p q ∈ labels11
          then (1:ℝ) / ((p:ℝ) * (q:ℝ)) else 0))
        ≤ (∑ p ∈ range M, (if p ∈ Pset then (1:ℝ) / (p:ℝ) else 0)) *
          (∑ q ∈ range M, (if q ∈ Qset then (1:ℝ) / (q:ℝ) else 0)) := by
      calc (∑ p ∈ range M, ∑ q ∈ range M,
          (if p.Prime ∧ q.Prime ∧ regionIndex Y p q ∈ labels11
            then (1:ℝ) / ((p:ℝ) * (q:ℝ)) else 0))
          ≤ ∑ p ∈ range M, ∑ q ∈ range M,
              ((if p ∈ Pset then (1:ℝ) / (p:ℝ) else 0) *
                (if q ∈ Qset then (1:ℝ) / (q:ℝ) else 0)) :=
            Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun q _ => hterm2 p q))
        _ = (∑ p ∈ range M, (if p ∈ Pset then (1:ℝ) / (p:ℝ) else 0)) *
              (∑ q ∈ range M, (if q ∈ Qset then (1:ℝ) / (q:ℝ) else 0)) := by
            rw [Finset.sum_mul_sum]
    have hsumP : (∑ p ∈ range M, (if p ∈ Pset then (1:ℝ) / (p:ℝ) else 0))
        = ∑ p ∈ Pset, (1:ℝ) / (p:ℝ) := by
      rw [← Finset.sum_filter]
      congr 1
      ext p
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hPsub h, h⟩⟩
    have hsumQ : (∑ q ∈ range M, (if q ∈ Qset then (1:ℝ) / (q:ℝ) else 0))
        = ∑ q ∈ Qset, (1:ℝ) / (q:ℝ) := by
      rw [← Finset.sum_filter]
      congr 1
      ext q
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hQsub h, h⟩⟩
    have hPle : (∑ p ∈ Pset, (1:ℝ) / (p:ℝ)) ≤ 6 := by
      rw [hPsetdef]
      exact Decomp588c.power_prime_sum_le_six (Y := Y) (a := 1/3) (b := 1/2) hY1
        (by norm_num) (by norm_num) (by nlinarith)
    have hQle : (∑ q ∈ Qset, (1:ℝ) / (q:ℝ)) ≤ 6 := by
      rw [hQsetdef]
      exact Decomp588c.power_prime_sum_le_six (Y := Y) (a := 1/10) (b := 1/5) hY1
        (by norm_num) (by norm_num) (by nlinarith)
    have hPnn : 0 ≤ ∑ p ∈ Pset, (1:ℝ) / (p:ℝ) := by
      apply Finset.sum_nonneg
      intro p hp
      exact one_div_nonneg.mpr (Nat.cast_nonneg p)
    have hQnn : 0 ≤ ∑ q ∈ Qset, (1:ℝ) / (q:ℝ) := by
      apply Finset.sum_nonneg
      intro q hq
      exact one_div_nonneg.mpr (Nat.cast_nonneg q)
    calc (∑ p ∈ range M, ∑ q ∈ range M,
        (if p.Prime ∧ q.Prime ∧ regionIndex Y p q ∈ labels11
          then (1:ℝ) / ((p:ℝ) * (q:ℝ)) else 0))
        ≤ (∑ p ∈ range M, (if p ∈ Pset then (1:ℝ) / (p:ℝ) else 0)) *
            (∑ q ∈ range M, (if q ∈ Qset then (1:ℝ) / (q:ℝ) else 0)) := hsum_le
      _ = (∑ p ∈ Pset, (1:ℝ) / (p:ℝ)) * (∑ q ∈ Qset, (1:ℝ) / (q:ℝ)) := by
          rw [hsumP, hsumQ]
      _ ≤ 6 * 6 := mul_le_mul hPle hQle hQnn (by norm_num)
      _ = 36 := by norm_num
  have hErr_bound : (∑ p ∈ range M, ∑ q ∈ range M,
      if p.Prime ∧ q.Prime ∧ regionIndex Y p q ∈ labels11
      then E0 * ((Y / ((p:ℝ) * (q:ℝ))) / (Real.log Y)^2) else 0)
      ≤ η * (Y / Real.log Y) := by
    have hfactor : (∑ p ∈ range M, ∑ q ∈ range M,
        if p.Prime ∧ q.Prime ∧ regionIndex Y p q ∈ labels11
        then E0 * ((Y / ((p:ℝ) * (q:ℝ))) / (Real.log Y)^2) else 0)
        = (E0 * (Y / (Real.log Y)^2)) *
          (∑ p ∈ range M, ∑ q ∈ range M,
            if p.Prime ∧ q.Prime ∧ regionIndex Y p q ∈ labels11
            then (1:ℝ) / ((p:ℝ) * (q:ℝ)) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      by_cases hc : p.Prime ∧ q.Prime ∧ regionIndex Y p q ∈ labels11
      · simp only [if_pos hc]
        ring
      · simp [hc]
    calc (∑ p ∈ range M, ∑ q ∈ range M,
        if p.Prime ∧ q.Prime ∧ regionIndex Y p q ∈ labels11
        then E0 * ((Y / ((p:ℝ) * (q:ℝ))) / (Real.log Y)^2) else 0)
        = (E0 * (Y / (Real.log Y)^2)) *
          (∑ p ∈ range M, ∑ q ∈ range M,
            if p.Prime ∧ q.Prime ∧ regionIndex Y p q ∈ labels11
            then (1:ℝ) / ((p:ℝ) * (q:ℝ)) else 0) := hfactor
      _ ≤ (E0 * (Y / (Real.log Y)^2)) * 36 := by
          apply mul_le_mul_of_nonneg_left hRsum_bound
          positivity
      _ = K * (Y / (Real.log Y)^2) := by rw [hKdef]; ring
      _ ≤ η * (Y / Real.log Y) := by
          have hKle : K ≤ η * Real.log Y := by
            have h := (div_le_iff₀ hη).mp hTK
            nlinarith [h, hYlog, hη]
          have hfac : 0 ≤ Y / (Real.log Y)^2 := by positivity
          have h1 : K * (Y / (Real.log Y)^2) ≤ (η * Real.log Y) * (Y / (Real.log Y)^2) :=
            mul_le_mul_of_nonneg_right hKle hfac
          have heq : (η * Real.log Y) * (Y / (Real.log Y)^2) = η * (Y / Real.log Y) := by
            field_simp [hlogY.ne']
          linarith [h1, heq]
  have hpair : ∀ p ∈ range M, ∀ q ∈ range M,
      (if p.Prime ∧ q.Prime ∧ regionIndex Y p q ∈ labels11
        then w (Real.log (Y / ((p:ℝ) * q)) / Real.log (q:ℝ)) *
          ((Y / ((p:ℝ) * q)) / Real.log (q:ℝ)) else 0)
      - (if p.Prime ∧ q.Prime ∧ regionIndex Y p q ∈ labels11
        then E0 * ((Y / ((p:ℝ) * q)) / (Real.log Y)^2) else 0)
      ≤ (if p.Prime ∧ q.Prime ∧ regionIndex Y p q ∈ labels11
        then (roughCount Y (p * q) q : ℝ) else 0) := by
    intro p hpM q hqM
    by_cases hc : p.Prime ∧ q.Prime ∧ regionIndex Y p q ∈ labels11
    · have hc0 := hc
      obtain ⟨hpp, hqp, hreg⟩ := hc
      simp only [if_pos hc0]
      simpa only [hE0def, mul_div_assoc] using
        pair_rough_lower w hw C hC hdens Y hY1 hlog1000 hCY p q hpp hqp hreg
    · simp only [if_neg hc]
      simp
  have hsum := Finset.sum_le_sum (fun p hp =>
    Finset.sum_le_sum (fun q hq => hpair p hp q hq))
  have hBsum : (∑ p ∈ range M, ∑ q ∈ range M,
      (if p.Prime ∧ q.Prime ∧ regionIndex Y p q ∈ labels11
        then w (Real.log (Y / ((p:ℝ) * q)) / Real.log (q:ℝ)) *
          ((Y / ((p:ℝ) * q)) / Real.log (q:ℝ)) else 0))
      = buchstabMain labels11 w Y := by
    rw [hMdef]
    rfl
  have hRsumM : (∑ p ∈ range M, ∑ q ∈ range M,
      (if p.Prime ∧ q.Prime ∧ regionIndex Y p q ∈ labels11
        then (roughCount Y (p * q) q : ℝ) else 0))
      = roughModel labels11 Y := by
    rw [hMdef]
    rfl
  have hsum' : buchstabMain labels11 w Y -
      (∑ p ∈ range M, ∑ q ∈ range M,
        if p.Prime ∧ q.Prime ∧ regionIndex Y p q ∈ labels11
        then E0 * ((Y / ((p:ℝ) * q)) / (Real.log Y)^2) else 0)
      ≤ roughModel labels11 Y := by
    rw [← hBsum, ← hRsumM]
    simpa only [Finset.sum_sub_distrib] using hsum
  have hErr_bound' : (∑ p ∈ range M, ∑ q ∈ range M,
      if p.Prime ∧ q.Prime ∧ regionIndex Y p q ∈ labels11
      then E0 * ((Y / ((p:ℝ) * q)) / (Real.log Y)^2) else 0)
      ≤ η * (Y / Real.log Y) := hErr_bound
  linarith [hsum', hErr_bound']


private lemma log_log_sub_integral {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    Real.log (Real.log b) - Real.log (Real.log a) =
      ∫ x in a..b, 1 / (x * Real.log x) := by
  have ha0 : 0 < a := by linarith
  have hcont : ContinuousOn (fun x : ℝ => 1 / (x * Real.log x)) (Set.Icc a b) := by
    apply ContinuousOn.div continuousOn_const
    · apply ContinuousOn.mul continuousOn_id
      apply ContinuousOn.log continuousOn_id
      intro x hx
      simpa using (ne_of_gt (show 0 < x by linarith [hx.1, ha]))
    · intro x hx
      apply mul_ne_zero
      · linarith [hx.1]
      · exact (Real.log_pos (by linarith [hx.1])).ne'
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y : ℝ => Real.log (Real.log y))
      (1 / (x * Real.log x)) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx2 : 2 ≤ x := ha.trans hx.1
    have hx0 : x ≠ 0 := by linarith
    have hx1 : x ≠ 1 := by linarith
    have hxm1 : x ≠ -1 := by linarith
    have hl : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    have h := Real.hasDerivAt_log_log hx0 hx1 hxm1
    convert h using 1
    field_simp [hx0, hl]
  have hint : IntervalIntegrable (fun x : ℝ => 1 / (x * Real.log x)) MeasureTheory.volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm

private lemma sum_Ioc_mul_eq_by_parts (a : ℕ → ℝ) (f : ℕ → ℝ) (L V : ℕ) (hLV : L ≤ V) :
    ∑ n ∈ Ioc L V, a n * f n =
      (∑ n ∈ Ioc L V, a n) * f V -
        ∑ k ∈ Ico L V, (∑ n ∈ Ioc L k, a n) * (f (k+1) - f k) := by
  induction V, hLV using Nat.le_induction with
  | base => simp
  | succ V hLV ih =>
    have h1 : Ioc L (V+1) = insert (V+1) (Ioc L V) := by
      ext n
      simp only [mem_Ioc, mem_insert]
      omega
    have h2 : Ico L (V+1) = insert V (Ico L V) := by
      ext n
      simp only [mem_Ico, mem_insert]
      omega
    have hnot1 : V+1 ∉ Ioc L V := by simp
    have hnot2 : V ∉ Ico L V := by simp
    rw [h1, Finset.sum_insert hnot1, h2, Finset.sum_insert hnot2, ih]
    rw [Finset.sum_insert hnot1]
    ring

private lemma prime_recip_prefix_error (L k : ℕ) (hL : 2 ≤ L) (hLk : L ≤ k)
    (hR1 : Real.log (Real.log (k:ℝ)) - Real.log (Real.log (L:ℝ)) ≤ 1) :
    |(∑ p ∈ (Ioc L k).filter Nat.Prime, (1:ℝ) / (p:ℝ)) -
      (Real.log (Real.log (k:ℝ)) - Real.log (Real.log (L:ℝ)))| ≤
      15 / Real.log (L:ℝ) := by
  have hL2R : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hlogL : 0 < Real.log (L:ℝ) := Real.log_pos (by linarith)
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < Real.log (L:ℝ) + Real.log 2 := by linarith
  have hR0 : 0 ≤ Real.log (Real.log (k:ℝ)) - Real.log (Real.log (L:ℝ)) := by
    have hle : Real.log (L:ℝ) ≤ Real.log (k:ℝ) :=
      Real.log_le_log (by linarith) (by exact_mod_cast hLk)
    have := Real.log_le_log hlogL hle
    linarith
  have hb := Decomp588d.reciprocal_block_bounds L k hL hLk
  rw [Decomp588d.E_block_eq L k hLk] at hb
  obtain ⟨hbL, hbU⟩ := hb
  have hcoef : Real.log (L:ℝ) / (Real.log (L:ℝ) + Real.log 2) =
      1 - Real.log 2 / (Real.log (L:ℝ) + Real.log 2) := by
    field_simp [hden.ne']
    ring
  set invL : ℝ := 1 / Real.log (L:ℝ) with hinvL
  have hinvLpos : 0 < invL := by rw [hinvL]; positivity
  set R : ℝ := Real.log (Real.log (k:ℝ)) - Real.log (Real.log (L:ℝ)) with hRdef
  have hcoef_le : Real.log 2 / (Real.log (L:ℝ) + Real.log 2) ≤ invL := by
    rw [hinvL, div_le_div_iff₀ hden hlogL]
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hlog2 hlogL.le, hlog2pos, hlogL]
  have hδR : Real.log 2 / (Real.log (L:ℝ) + Real.log 2) * R ≤ invL := by
    have := mul_le_mul hcoef_le hR1 hR0 hinvLpos.le
    simpa using this
  have hLbound' : (1 - Real.log 2 / (Real.log (L:ℝ) + Real.log 2)) * R -
      14 * invL ≤ ∑ p ∈ (Ioc L k).filter Nat.Prime, (1:ℝ) / (p:ℝ) := by
    have h := hbL
    rw [show (14:ℝ) / Real.log (L:ℝ) = 14 * invL by rw [hinvL]; ring] at h
    rwa [show Real.log (L:ℝ) / (Real.log (L:ℝ) + Real.log 2) =
      1 - Real.log 2 / (Real.log (L:ℝ) + Real.log 2) by exact hcoef] at h
  have hUbound' : ∑ p ∈ (Ioc L k).filter Nat.Prime, (1:ℝ) / (p:ℝ) ≤
      R + 14 * invL := by
    have h := hbU
    rwa [show (14:ℝ) / Real.log (L:ℝ) = 14 * invL by rw [hinvL]; ring] at h
  have hrearr : (1 - Real.log 2 / (Real.log (L:ℝ) + Real.log 2)) * R - 14 * invL =
      R - Real.log 2 / (Real.log (L:ℝ) + Real.log 2) * R - 14 * invL := by ring
  have h15 : (15:ℝ) / Real.log (L:ℝ) = 15 * invL := by rw [hinvL]; ring
  have hsum_low : R - 15 * invL ≤
      ∑ p ∈ (Ioc L k).filter Nat.Prime, (1:ℝ) / (p:ℝ) := by
    linarith [hLbound', hrearr, hδR]
  have hsum_up : ∑ p ∈ (Ioc L k).filter Nat.Prime, (1:ℝ) / (p:ℝ) ≤
      R + 15 * invL := by
    linarith [hUbound', hinvLpos]
  rw [h15, abs_le]
  constructor <;> linarith [hsum_low, hsum_up]

private lemma sum_Ioc_sub_succ (q : ℕ → ℝ) (L V : ℕ) (hLV : L ≤ V) :
    ∑ n ∈ Ioc L V, (q n - q (n-1)) = q V - q L := by
  induction V, hLV using Nat.le_induction with
  | base => simp
  | succ V hLV ih =>
    rw [Finset.sum_Ioc_succ_top hLV, ih]
    simp only [Nat.add_sub_cancel]
    ring

private lemma sum_Ioc_eq_sum_Ico_succ (f : ℕ → ℝ) (L V : ℕ) (hLV : L ≤ V) :
    ∑ j ∈ Ioc L V, f j = ∑ k ∈ Ico L V, f (k+1) := by
  induction V, hLV using Nat.le_induction with
  | base => simp
  | succ V hLV ih =>
    rw [Finset.sum_Ioc_succ_top hLV, Finset.sum_Ico_succ_top hLV, ih]

private lemma integral_Ico_sum (f : ℝ → ℝ) (L V : ℕ) (hLV : L ≤ V)
    (hf : ContinuousOn f (Set.Icc (L:ℝ) (V:ℝ))) :
    (∫ x in (L:ℝ)..(V:ℝ), f x) =
      ∑ k ∈ Ico L V, ∫ x in (k:ℝ)..((k+1:ℕ):ℝ), f x := by
  have hint : ∀ k ∈ Ico L V, IntervalIntegrable f MeasureTheory.volume (k:ℝ) ((k+1:ℕ):ℝ) := by
    intro k hk
    obtain ⟨hkL, hkV⟩ := Finset.mem_Ico.mp hk
    have hkc : (L:ℝ) ≤ (k:ℝ) := by exact_mod_cast hkL
    have hk1nat : k + 1 ≤ V := by omega
    have hk1 : ((k+1:ℕ):ℝ) ≤ (V:ℝ) := by exact_mod_cast hk1nat
    have hle : (k:ℝ) ≤ ((k+1:ℕ):ℝ) := by push_cast; linarith
    exact (hf.mono (Set.Icc_subset_Icc hkc hk1)).intervalIntegrable_of_Icc hle
  have hint' : ∀ k ∈ Set.Ico L V,
      IntervalIntegrable f MeasureTheory.volume (k:ℝ) ((k+1:ℕ):ℝ) := by
    intro k hk
    exact hint k (Finset.mem_Ico.mpr ⟨hk.1, hk.2⟩)
  have h := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (a := fun k : ℕ => (k:ℝ)) (f := f) (μ := MeasureTheory.volume) (m := L) (n := V) hLV hint' 
  simpa using h.symm

private lemma Q_by_parts (G : ℝ → ℝ) (L V : ℕ) (hL : 2 ≤ L) (hLV : L ≤ V) :
    (Real.log (Real.log (V:ℝ)) - Real.log (Real.log (L:ℝ))) * G (V:ℝ) -
      ∑ k ∈ Ico L V, (Real.log (Real.log (k:ℝ)) - Real.log (Real.log (L:ℝ))) *
        (G ((k+1:ℕ):ℝ) - G (k:ℝ))
    = ∑ k ∈ Ioc L V, G (k:ℝ) *
        ∫ x in (((k:ℕ):ℝ) - 1)..(k:ℝ), 1 / (x * Real.log x) := by
  let q : ℕ → ℝ := fun n => Real.log (Real.log (n:ℝ)) - Real.log (Real.log (L:ℝ))
  have hqL : q L = 0 := by dsimp [q]; ring
  have htel : ∀ k, L ≤ k → ∑ n ∈ Ioc L k, (q n - q (n-1)) = q k := by
    intro k hk
    rw [sum_Ioc_sub_succ q L k hk, hqL]
    ring
  have hsp := sum_Ioc_mul_eq_by_parts (fun n => q n - q (n-1)) (fun n => G (n:ℝ)) L V hLV
  have hsp2 : ∑ n ∈ Ioc L V, (q n - q (n-1)) * G (n:ℝ) =
      q V * G (V:ℝ) -
        ∑ k ∈ Ico L V, q k * (G ((k+1:ℕ):ℝ) - G (k:ℝ)) := by
    rw [hsp, htel V hLV]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [htel k (Finset.mem_Ico.mp hk).1]
  have hqdiff : ∀ n ∈ Ioc L V, q n - q (n-1) =
      ∫ x in (((n:ℕ):ℝ) - 1)..(n:ℝ), 1 / (x * Real.log x) := by
    intro n hn
    obtain ⟨hLn, hVn⟩ := mem_Ioc.mp hn
    have hn3 : 3 ≤ n := by omega
    have hsub : ((n-1:ℕ):ℝ) = (n:ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]
      norm_num
    have h2le : (2:ℝ) ≤ ((n-1:ℕ):ℝ) := by
      rw [hsub]
      have : (3:ℝ) ≤ n := by exact_mod_cast hn3
      linarith
    have hle : ((n-1:ℕ):ℝ) ≤ (n:ℝ) := by
      rw [hsub]; linarith
    have h := log_log_sub_integral (a := ((n-1:ℕ):ℝ)) (b := (n:ℝ)) h2le hle
    have hqeq : q n - q (n-1) =
        Real.log (Real.log (n:ℝ)) - Real.log (Real.log ((n-1:ℕ):ℝ)) := by
      dsimp [q]; ring
    rw [hqeq]
    simpa only [hsub] using h
  have hleft : ∑ n ∈ Ioc L V, (q n - q (n-1)) * G (n:ℝ) =
      ∑ k ∈ Ioc L V, G (k:ℝ) *
        ∫ x in (((k:ℕ):ℝ) - 1)..(k:ℝ), 1 / (x * Real.log x) := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [hqdiff n hn]
    ring
  rw [← hsp2, hleft]


private lemma continuousOn_inv_mul_log {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ContinuousOn (fun x : ℝ => 1 / (x * Real.log x)) (Set.Icc a b) := by
  apply ContinuousOn.div continuousOn_const
  · apply ContinuousOn.mul continuousOn_id
    apply ContinuousOn.log continuousOn_id
    intro x hx
    simpa using (ne_of_gt (show 0 < x by linarith [hx.1, ha]))
  · intro x hx
    have hx2 : 2 ≤ x := le_trans ha hx.1
    exact mul_ne_zero (by linarith) (Real.log_pos (by linarith)).ne'

private lemma continuousOn_of_lipschitz_icc (G : ℝ → ℝ) (L V : ℕ) (M1 : ℝ) (hM1 : 0 ≤ M1)
    (hGlip : ∀ x ∈ Set.Icc (L:ℝ) (V:ℝ), ∀ y ∈ Set.Icc (L:ℝ) (V:ℝ),
      |G x - G y| ≤ M1 * |x - y|) :
    ContinuousOn G (Set.Icc (L:ℝ) (V:ℝ)) := by
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  refine ⟨ε / (M1 + 1), by positivity, fun a ha hab => ?_⟩
  have h1 : |G a - G b| ≤ M1 * |a - b| := hGlip a ha b hb
  have h2 : |a - b| < ε / (M1 + 1) := by
    have := hab
    rw [Real.dist_eq] at this
    exact this
  have hcoef : M1 / (M1 + 1) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have h2m : M1 * |a - b| ≤ M1 * (ε / (M1 + 1)) :=
    mul_le_mul_of_nonneg_left h2.le hM1
  have h2e : M1 * (ε / (M1 + 1)) ≤ ε := by
    have heq : M1 * (ε / (M1 + 1)) = (M1 / (M1 + 1)) * ε := by ring
    rw [heq]
    calc (M1 / (M1 + 1)) * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right hcoef hε.le
      _ = ε := by ring
  have hcoef_lt : M1 / (M1 + 1) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have h2e_lt : M1 * (ε / (M1 + 1)) < ε := by
    have heq : M1 * (ε / (M1 + 1)) = (M1 / (M1 + 1)) * ε := by ring
    rw [heq]
    calc (M1 / (M1 + 1)) * ε < 1 * ε :=
          mul_lt_mul_of_pos_right hcoef_lt hε
      _ = ε := by ring
  have h3 : M1 * |a - b| < ε := lt_of_le_of_lt h2m h2e_lt
  rw [Real.dist_eq]
  linarith

private lemma Q_sum_close_integral (G : ℝ → ℝ) (L V : ℕ) (hL : 2 ≤ L) (hLV : L ≤ V)
    (M1 : ℝ) (hM1 : 0 ≤ M1)
    (hGlip : ∀ x ∈ Set.Icc (L:ℝ) (V:ℝ), ∀ y ∈ Set.Icc (L:ℝ) (V:ℝ),
      |G x - G y| ≤ M1 * |x - y|)
    (hR1 : Real.log (Real.log (V:ℝ)) - Real.log (Real.log (L:ℝ)) ≤ 1) :
    |(Real.log (Real.log (V:ℝ)) - Real.log (Real.log (L:ℝ))) * G (V:ℝ) -
      ∑ k ∈ Ico L V, (Real.log (Real.log (k:ℝ)) - Real.log (Real.log (L:ℝ))) *
        (G ((k+1:ℕ):ℝ) - G (k:ℝ))
      - ∫ x in (L:ℝ)..(V:ℝ), G x / (x * Real.log x)| ≤ M1 := by
  rcases eq_or_lt_of_le hLV with hEq | hlt
  · subst V
    have hz : (Real.log (Real.log (L:ℝ)) - Real.log (Real.log (L:ℝ))) * G (L:ℝ) = 0 := by ring
    rw [hz]
    simp only [Finset.Ico_self, Finset.sum_empty, sub_zero,
      intervalIntegral.integral_same, abs_zero]
    exact hM1
  · have hLVle : L ≤ V := hlt.le
    have hL2R : (2:ℝ) ≤ L := by exact_mod_cast hL
    have hV2R : (2:ℝ) ≤ V := le_trans hL2R (by exact_mod_cast hLVle)
    have hLVreal : (L:ℝ) ≤ (V:ℝ) := by exact_mod_cast hLVle
    have hGcont : ContinuousOn G (Set.Icc (L:ℝ) (V:ℝ)) :=
      continuousOn_of_lipschitz_icc G L V M1 hM1 hGlip
    have hf0cont : ContinuousOn (fun x : ℝ => 1 / (x * Real.log x)) (Set.Icc (L:ℝ) (V:ℝ)) :=
      continuousOn_inv_mul_log hL2R hLVreal
    have hfcont : ContinuousOn (fun x : ℝ => G x / (x * Real.log x)) (Set.Icc (L:ℝ) (V:ℝ)) := by
      have hmul : ContinuousOn (fun x : ℝ => G x * (1 / (x * Real.log x)))
          (Set.Icc (L:ℝ) (V:ℝ)) := hGcont.mul hf0cont
      convert hmul using 1
      ext x
      ring
    have hQ := Q_by_parts G L V hL hLVle
    have hreidx : ∑ k ∈ Ioc L V, G (k:ℝ) *
        ∫ x in (((k:ℕ):ℝ) - 1)..(k:ℝ), 1 / (x * Real.log x)
        = ∑ k ∈ Ico L V, G ((k+1:ℕ):ℝ) *
          ∫ x in (k:ℝ)..((k+1:ℕ):ℝ), 1 / (x * Real.log x) := by
      rw [sum_Ioc_eq_sum_Ico_succ (fun j : ℕ => G (j:ℝ) *
        ∫ x in (((j:ℕ):ℝ) - 1)..(j:ℝ), 1 / (x * Real.log x)) L V hLVle]
      apply Finset.sum_congr rfl
      intro k hk
      have hk_eq : ((((k+1:ℕ):ℝ)) - 1) = (k:ℝ) := by push_cast; ring
      rw [hk_eq]
    have hsplit := integral_Ico_sum (fun x : ℝ => G x / (x * Real.log x)) L V hLVle hfcont
    have hAeq : (Real.log (Real.log (V:ℝ)) - Real.log (Real.log (L:ℝ))) * G (V:ℝ) -
        ∑ k ∈ Ico L V, (Real.log (Real.log (k:ℝ)) - Real.log (Real.log (L:ℝ))) *
          (G ((k+1:ℕ):ℝ) - G (k:ℝ))
        = ∑ k ∈ Ico L V, G ((k+1:ℕ):ℝ) *
          ∫ x in (k:ℝ)..((k+1:ℕ):ℝ), 1 / (x * Real.log x) := by
      rw [hQ, hreidx]
    have hdiff : (Real.log (Real.log (V:ℝ)) - Real.log (Real.log (L:ℝ))) * G (V:ℝ) -
        ∑ k ∈ Ico L V, (Real.log (Real.log (k:ℝ)) - Real.log (Real.log (L:ℝ))) *
          (G ((k+1:ℕ):ℝ) - G (k:ℝ))
        - ∫ x in (L:ℝ)..(V:ℝ), G x / (x * Real.log x)
        = ∑ k ∈ Ico L V, ∫ x in (k:ℝ)..((k+1:ℕ):ℝ),
            (G ((k+1:ℕ):ℝ) - G x) / (x * Real.log x) := by
      rw [hAeq, hsplit, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨hkL, hkV⟩ := Finset.mem_Ico.mp hk
      have hkc : (L:ℝ) ≤ (k:ℝ) := by exact_mod_cast hkL
      have hk1nat : k + 1 ≤ V := by omega
      have hk1 : ((k+1:ℕ):ℝ) ≤ (V:ℝ) := by exact_mod_cast hk1nat
      have hle : (k:ℝ) ≤ ((k+1:ℕ):ℝ) := by push_cast; linarith
      have hsub : Set.Icc (k:ℝ) ((k+1:ℕ):ℝ) ⊆ Set.Icc (L:ℝ) (V:ℝ) :=
        Set.Icc_subset_Icc hkc hk1
      have hcont_g : ContinuousOn (fun x : ℝ => G x / (x * Real.log x))
          (Set.Icc (k:ℝ) ((k+1:ℕ):ℝ)) := hfcont.mono hsub
      have hcont_c : ContinuousOn (fun x : ℝ => G ((k+1:ℕ):ℝ) * (1 / (x * Real.log x)))
          (Set.Icc (k:ℝ) ((k+1:ℕ):ℝ)) :=
        continuousOn_const.mul (hf0cont.mono hsub)
      have hIg : IntervalIntegrable (fun x : ℝ => G x / (x * Real.log x))
          MeasureTheory.volume (k:ℝ) ((k+1:ℕ):ℝ) :=
        hcont_g.intervalIntegrable_of_Icc hle
      have hIc : IntervalIntegrable (fun x : ℝ => G ((k+1:ℕ):ℝ) * (1 / (x * Real.log x)))
          MeasureTheory.volume (k:ℝ) ((k+1:ℕ):ℝ) :=
        hcont_c.intervalIntegrable_of_Icc hle
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hIc hIg]
      apply intervalIntegral.integral_congr
      intro x hx
      ring
    rw [hdiff]
    calc |∑ k ∈ Ico L V, ∫ x in (k:ℝ)..((k+1:ℕ):ℝ),
          (G ((k+1:ℕ):ℝ) - G x) / (x * Real.log x)|
        ≤ ∑ k ∈ Ico L V, |∫ x in (k:ℝ)..((k+1:ℕ):ℝ),
          (G ((k+1:ℕ):ℝ) - G x) / (x * Real.log x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Ico L V, ∫ x in (k:ℝ)..((k+1:ℕ):ℝ),
          1 / (x * Real.log x) * M1 := by
          apply Finset.sum_le_sum
          intro k hk
          obtain ⟨hkL, hkV⟩ := Finset.mem_Ico.mp hk
          have hkc : (L:ℝ) ≤ (k:ℝ) := by exact_mod_cast hkL
          have hk1nat : k + 1 ≤ V := by omega
          have hk1 : ((k+1:ℕ):ℝ) ≤ (V:ℝ) := by exact_mod_cast hk1nat
          have hle : (k:ℝ) ≤ ((k+1:ℕ):ℝ) := by push_cast; linarith
          have hsub : Set.Icc (k:ℝ) ((k+1:ℕ):ℝ) ⊆ Set.Icc (L:ℝ) (V:ℝ) :=
            Set.Icc_subset_Icc hkc hk1
          have hf0sub : ContinuousOn (fun x : ℝ => 1 / (x * Real.log x))
              (Set.Icc (k:ℝ) ((k+1:ℕ):ℝ)) := hf0cont.mono hsub
          have hf0int : IntervalIntegrable (fun x : ℝ => 1 / (x * Real.log x))
              MeasureTheory.volume (k:ℝ) ((k+1:ℕ):ℝ) :=
            hf0sub.intervalIntegrable_of_Icc hle
          have hcont_abs : ContinuousOn
              (fun x : ℝ => |(G ((k+1:ℕ):ℝ) - G x) / (x * Real.log x)|)
              (Set.Icc (k:ℝ) ((k+1:ℕ):ℝ)) := by
            have hnum : ContinuousOn (fun x : ℝ => G ((k+1:ℕ):ℝ) - G x)
                (Set.Icc (k:ℝ) ((k+1:ℕ):ℝ)) := continuousOn_const.sub (hGcont.mono hsub)
            have hden : ContinuousOn (fun x : ℝ => x * Real.log x)
                (Set.Icc (k:ℝ) ((k+1:ℕ):ℝ)) := by
              apply ContinuousOn.mul continuousOn_id
              apply ContinuousOn.log continuousOn_id
              intro x hx
              have hx2 : 2 ≤ x := le_trans hL2R (le_trans hkc hx.1)
              simpa using (ne_of_gt (show 0 < x by linarith))
            exact (hnum.div hden (fun x hx => by
              have hx2 : 2 ≤ x := le_trans hL2R (le_trans hkc hx.1)
              exact mul_ne_zero (by linarith) (Real.log_pos (by linarith)).ne')).abs
          have hIabs := intervalIntegral.abs_integral_le_integral_abs
            (μ := MeasureTheory.volume) hle
            (f := fun x : ℝ => (G ((k+1:ℕ):ℝ) - G x) / (x * Real.log x))
          have hboundint : ContinuousOn (fun x : ℝ => 1 / (x * Real.log x) * M1)
              (Set.Icc (k:ℝ) ((k+1:ℕ):ℝ)) :=
            hf0sub.mul continuousOn_const
          have hIabs_int : IntervalIntegrable
              (fun x : ℝ => |(G ((k+1:ℕ):ℝ) - G x) / (x * Real.log x)|)
              MeasureTheory.volume (k:ℝ) ((k+1:ℕ):ℝ) :=
            hcont_abs.intervalIntegrable_of_Icc hle
          have hboundint_int : IntervalIntegrable
              (fun x : ℝ => 1 / (x * Real.log x) * M1)
              MeasureTheory.volume (k:ℝ) ((k+1:ℕ):ℝ) :=
            hboundint.intervalIntegrable_of_Icc hle
          refine hIabs.trans (intervalIntegral.integral_mono_on hle
            hIabs_int hboundint_int ?_)
          intro x hx
          have hx2 : 2 ≤ x := le_trans hL2R (le_trans hkc hx.1)
          have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
          have hxI : x ∈ Set.Icc (L:ℝ) (V:ℝ) := hsub hx
          have hkpI : ((k+1:ℕ):ℝ) ∈ Set.Icc (L:ℝ) (V:ℝ) := by
            refine ⟨?_, hk1⟩
            exact_mod_cast (le_trans hkL (Nat.le_succ k))
          have hlip := hGlip ((k+1:ℕ):ℝ) hkpI x hxI
          have hdist : |((k+1:ℕ):ℝ) - x| ≤ 1 := by
            rw [abs_of_nonneg (by linarith [hx.2])]
            push_cast
            linarith [hx.1]
          have hgl : |G ((k+1:ℕ):ℝ) - G x| ≤ M1 := by
            have := mul_le_mul_of_nonneg_left hdist hM1
            simpa using hlip.trans this
          rw [abs_div, abs_of_pos (mul_pos (by linarith) hlogx)]
          have hdiv := div_le_div_of_nonneg_right hgl (by positivity : 0 ≤ x * Real.log x)
          convert hdiv using 1
          ring
      _ = M1 * ∫ x in (L:ℝ)..(V:ℝ), 1 / (x * Real.log x) := by
          have hsum_int : ∑ k ∈ Ico L V, ∫ x in (k:ℝ)..((k+1:ℕ):ℝ),
              1 / (x * Real.log x) * M1
              = M1 * ∑ k ∈ Ico L V, ∫ x in (k:ℝ)..((k+1:ℕ):ℝ),
                1 / (x * Real.log x) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k hk
            rw [intervalIntegral.integral_mul_const, mul_comm]
          rw [hsum_int]
          congr 1
          rw [integral_Ico_sum (fun x : ℝ => 1 / (x * Real.log x)) L V hLVle hf0cont]
      _ = M1 * (Real.log (Real.log (V:ℝ)) - Real.log (Real.log (L:ℝ))) := by
          rw [log_log_sub_integral (a := (L:ℝ)) (b := (V:ℝ)) hL2R hLVreal]
      _ ≤ M1 := by
          have := mul_le_mul_of_nonneg_left hR1 hM1
          simpa using this


private lemma prime_sum_abel_approx
    (L V : ℕ) (hL : 2 ≤ L) (hLV : L ≤ V)
    (G : ℝ → ℝ) (M0 M1 Vg : ℝ) (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1) (hVg : 0 ≤ Vg)
    (hGbound : ∀ x ∈ Set.Icc (L:ℝ) (V:ℝ), |G x| ≤ M0)
    (hGlip : ∀ x ∈ Set.Icc (L:ℝ) (V:ℝ), ∀ y ∈ Set.Icc (L:ℝ) (V:ℝ),
      |G x - G y| ≤ M1 * |x - y|)
    (hvar : ∑ k ∈ Ico L V, |G ((k+1:ℕ):ℝ) - G (k:ℝ)| ≤ Vg)
    (hR1 : Real.log (Real.log (V:ℝ)) - Real.log (Real.log (L:ℝ)) ≤ 1) :
    |(∑ p ∈ (Ioc L V).filter Nat.Prime, G (p:ℝ) / (p:ℝ)) -
      (∫ x in (L:ℝ)..(V:ℝ), G x / (x * Real.log x))| ≤
      15 / Real.log (L:ℝ) * (M0 + Vg) + M1 := by
  have hL2R : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hLVreal : (L:ℝ) ≤ (V:ℝ) := by exact_mod_cast hLV
  have hlogL : 0 < Real.log (L:ℝ) := Real.log_pos (by linarith)
  let q : ℕ → ℝ := fun n => Real.log (Real.log (n:ℝ)) - Real.log (Real.log (L:ℝ))
  let a : ℕ → ℝ := fun n => if n.Prime then 1 / (n:ℝ) else 0
  let P : ℕ → ℝ := fun k => ∑ n ∈ Ioc L k, a n
  have hPfilter : ∀ k, P k = ∑ p ∈ (Ioc L k).filter Nat.Prime, (1:ℝ) / (p:ℝ) := by
    intro k
    simp [P, a, Finset.sum_filter]
  have hE_bound : ∀ k, L ≤ k → k ≤ V → |P k - q k| ≤ 15 / Real.log (L:ℝ) := by
    intro k hLk hkV
    rw [hPfilter k]
    have hRk_le : Real.log (Real.log (k:ℝ)) - Real.log (Real.log (L:ℝ)) ≤ 1 := by
      have hk2 : (2:ℝ) ≤ k := by exact_mod_cast (le_trans hL hLk)
      have hk0 : 0 < Real.log (k:ℝ) := Real.log_pos (by linarith)
      have hV2 : (2:ℝ) ≤ V := by exact_mod_cast (le_trans hL hLV)
      have hV0 : 0 < Real.log (V:ℝ) := Real.log_pos (by linarith)
      have hle : Real.log (k:ℝ) ≤ Real.log (V:ℝ) :=
        Real.log_le_log (by linarith) (by exact_mod_cast hkV)
      have hloglog : Real.log (Real.log (k:ℝ)) ≤ Real.log (Real.log (V:ℝ)) :=
        Real.log_le_log hk0 hle
      linarith
    exact prime_recip_prefix_error L k hL hLk hRk_le
  have hsum_eq : (∑ p ∈ (Ioc L V).filter Nat.Prime, G (p:ℝ) / (p:ℝ)) =
      ∑ n ∈ Ioc L V, a n * G (n:ℝ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hp : n.Prime
    · simp only [a, hp, if_true]
      ring
    · simp [a, hp]
  have hSP : (∑ p ∈ (Ioc L V).filter Nat.Prime, G (p:ℝ) / (p:ℝ)) =
      P V * G (V:ℝ) -
        ∑ k ∈ Ico L V, P k * (G ((k+1:ℕ):ℝ) - G (k:ℝ)) := by
    rw [hsum_eq]
    exact sum_Ioc_mul_eq_by_parts a (fun n => G (n:ℝ)) L V hLV
  have hsplit : (∑ p ∈ (Ioc L V).filter Nat.Prime, G (p:ℝ) / (p:ℝ)) =
      (q V * G (V:ℝ) -
        ∑ k ∈ Ico L V, q k * (G ((k+1:ℕ):ℝ) - G (k:ℝ)))
      + ((P V - q V) * G (V:ℝ) -
        ∑ k ∈ Ico L V, (P k - q k) * (G ((k+1:ℕ):ℝ) - G (k:ℝ))) := by
    rw [hSP]
    have hsumsplit : (∑ k ∈ Ico L V, P k * (G ((k+1:ℕ):ℝ) - G (k:ℝ))) =
        (∑ k ∈ Ico L V, q k * (G ((k+1:ℕ):ℝ) - G (k:ℝ))) +
        (∑ k ∈ Ico L V, (P k - q k) * (G ((k+1:ℕ):ℝ) - G (k:ℝ))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    have hPV : P V = q V + (P V - q V) := by ring
    rw [hPV, hsumsplit]
    ring
  have hQbound := Q_sum_close_integral G L V hL hLV M1 hM1 hGlip hR1
  have hEpart : |(P V - q V) * G (V:ℝ) -
      ∑ k ∈ Ico L V, (P k - q k) * (G ((k+1:ℕ):ℝ) - G (k:ℝ))| ≤
      15 / Real.log (L:ℝ) * (M0 + Vg) := by
    have hGV : |G (V:ℝ)| ≤ M0 := hGbound (V:ℝ) ⟨hLVreal, le_rfl⟩
    have hEV : |P V - q V| ≤ 15 / Real.log (L:ℝ) := hE_bound V hLV le_rfl
    have hEk : ∀ k ∈ Ico L V, |P k - q k| ≤ 15 / Real.log (L:ℝ) := by
      intro k hk
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
      exact hE_bound k h1 (le_of_lt h2)
    have hfacnn : 0 ≤ 15 / Real.log (L:ℝ) := by positivity
    have htri : |(P V - q V) * G (V:ℝ) -
        ∑ k ∈ Ico L V, (P k - q k) * (G ((k+1:ℕ):ℝ) - G (k:ℝ))| ≤
        |(P V - q V) * G (V:ℝ)| +
        |∑ k ∈ Ico L V, (P k - q k) * (G ((k+1:ℕ):ℝ) - G (k:ℝ))| := by
      calc |(P V - q V) * G (V:ℝ) -
            ∑ k ∈ Ico L V, (P k - q k) * (G ((k+1:ℕ):ℝ) - G (k:ℝ))|
          = |(P V - q V) * G (V:ℝ) +
              -(∑ k ∈ Ico L V, (P k - q k) * (G ((k+1:ℕ):ℝ) - G (k:ℝ)))| := by ring_nf
        _ ≤ |(P V - q V) * G (V:ℝ)| +
              |-(∑ k ∈ Ico L V, (P k - q k) * (G ((k+1:ℕ):ℝ) - G (k:ℝ)))| := abs_add_le _ _
        _ = |(P V - q V) * G (V:ℝ)| +
              |∑ k ∈ Ico L V, (P k - q k) * (G ((k+1:ℕ):ℝ) - G (k:ℝ))| := by rw [abs_neg]
    have hterm1 : |(P V - q V) * G (V:ℝ)| ≤ 15 / Real.log (L:ℝ) * M0 := by
      rw [abs_mul]
      exact mul_le_mul hEV hGV (abs_nonneg _) hfacnn
    have hterm2 : |∑ k ∈ Ico L V, (P k - q k) * (G ((k+1:ℕ):ℝ) - G (k:ℝ))| ≤
        15 / Real.log (L:ℝ) * Vg := by
      calc |∑ k ∈ Ico L V, (P k - q k) * (G ((k+1:ℕ):ℝ) - G (k:ℝ))|
          ≤ ∑ k ∈ Ico L V, |(P k - q k) * (G ((k+1:ℕ):ℝ) - G (k:ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Ico L V, (15 / Real.log (L:ℝ)) *
              |G ((k+1:ℕ):ℝ) - G (k:ℝ)| := by
            apply Finset.sum_le_sum
            intro k hk
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hEk k hk) (abs_nonneg _)
        _ = (15 / Real.log (L:ℝ)) *
              ∑ k ∈ Ico L V, |G ((k+1:ℕ):ℝ) - G (k:ℝ)| := by
            rw [Finset.mul_sum]
        _ ≤ (15 / Real.log (L:ℝ)) * Vg :=
            mul_le_mul_of_nonneg_left hvar hfacnn
    calc |(P V - q V) * G (V:ℝ) -
          ∑ k ∈ Ico L V, (P k - q k) * (G ((k+1:ℕ):ℝ) - G (k:ℝ))|
        ≤ |(P V - q V) * G (V:ℝ)| +
          |∑ k ∈ Ico L V, (P k - q k) * (G ((k+1:ℕ):ℝ) - G (k:ℝ))| := htri
      _ ≤ 15 / Real.log (L:ℝ) * M0 + 15 / Real.log (L:ℝ) * Vg :=
          add_le_add hterm1 hterm2
      _ = 15 / Real.log (L:ℝ) * (M0 + Vg) := by ring
  have htri2 : |(∑ p ∈ (Ioc L V).filter Nat.Prime, G (p:ℝ) / (p:ℝ)) -
      (∫ x in (L:ℝ)..(V:ℝ), G x / (x * Real.log x))| ≤
      |(q V * G (V:ℝ) -
        ∑ k ∈ Ico L V, q k * (G ((k+1:ℕ):ℝ) - G (k:ℝ)))
        - (∫ x in (L:ℝ)..(V:ℝ), G x / (x * Real.log x))| +
      |(P V - q V) * G (V:ℝ) -
        ∑ k ∈ Ico L V, (P k - q k) * (G ((k+1:ℕ):ℝ) - G (k:ℝ))| := by
    rw [hsplit]
    have hre : ((q V * G (V:ℝ) -
          ∑ k ∈ Ico L V, q k * (G ((k+1:ℕ):ℝ) - G (k:ℝ))) +
        ((P V - q V) * G (V:ℝ) -
          ∑ k ∈ Ico L V, (P k - q k) * (G ((k+1:ℕ):ℝ) - G (k:ℝ)))) -
          (∫ x in (L:ℝ)..(V:ℝ), G x / (x * Real.log x))
        = ((q V * G (V:ℝ) -
            ∑ k ∈ Ico L V, q k * (G ((k+1:ℕ):ℝ) - G (k:ℝ))) -
            (∫ x in (L:ℝ)..(V:ℝ), G x / (x * Real.log x))) +
            ((P V - q V) * G (V:ℝ) -
            ∑ k ∈ Ico L V, (P k - q k) * (G ((k+1:ℕ):ℝ) - G (k:ℝ))) := by
          ring_nf
    rw [hre]
    exact abs_add_le _ _
  linarith [htri2, hQbound, hEpart]


private lemma w_eq_sourceBuchstab (w : ℝ → ℝ) (hw : IsBuchstab w) {s : ℝ} (hs : 1 ≤ s) :
    w s = ModelCount583.sourceBuchstab s := by
  have hsource : ModelCount583.sourceBuchstab s = Buchstab578.buchstab s := by
    unfold ModelCount583.sourceBuchstab
    rw [if_neg (by linarith : ¬ s < 1)]
  rw [hsource, Buchstab578.solution_eq_buchstab w hw.2.1 hw.2.2 s hs]

private lemma w_lip_on_ge_one (w : ℝ → ℝ) (hw : IsBuchstab w) {u v : ℝ}
    (hu : 1 ≤ u) (huv : u ≤ v) : |w u - w v| ≤ v - u := by
  have h1 := w_eq_sourceBuchstab w hw hu
  have hv : 1 ≤ v := le_trans hu huv
  have h2 := w_eq_sourceBuchstab w hw hv
  rw [h1, h2]
  exact LeanLab.BHP1997.Decomp514a.two_density_buchstab_lipschitz
    ModelCount583.sourceBuchstab_isBuchstab ModelCount583.sourceBuchstab_zeroBelowOne hu huv

private lemma w_abs_le_one (w : ℝ → ℝ) (hw : IsBuchstab w) {s : ℝ} (hs : 1 ≤ s) :
    |w s| ≤ 1 := by
  have hwb : w s = Buchstab578.buchstab s :=
    Buchstab578.solution_eq_buchstab w hw.2.1 hw.2.2 s hs
  rw [hwb]
  have hb := Bounds578.buchstab_basic_bounds s hs
  rw [abs_le]
  constructor <;> linarith [hb.1, hb.2]

private lemma floor_power_bounds (Y u : ℝ) (hY : 1 < Y) (hlogY : 1000 ≤ Real.log Y)
    (hu1 : 1/10 ≤ u) (hu2 : u ≤ 1/5) :
    let N := ⌊Y ^ u⌋₊
    2 ≤ N ∧ (N:ℝ) ≤ Y ^ u ∧ Y ^ u ≤ 2 * (N:ℝ) ∧
      (1/20) * Real.log Y ≤ Real.log (N:ℝ) ∧
      (1/10) * Real.log Y - 1 ≤ Real.log (N:ℝ) ∧
      Real.log (N:ℝ) ≤ (1/5) * Real.log Y := by
  have hY0 : 0 < Y := by linarith
  have hlogpos : 0 < Real.log Y := Real.log_pos hY
  have hpowge2 : (2:ℝ) ≤ Y ^ u := by
    rw [Real.le_rpow_iff_log_le (by norm_num : (0:ℝ) < 2) hY0]
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      linarith
    nlinarith [hu1, hlogY]
  have hNge2 : 2 ≤ ⌊Y ^ u⌋₊ := by
    apply Nat.le_floor
    simpa using hpowge2
  have hNpos : (0:ℝ) < (⌊Y ^ u⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊Y ^ u⌋₊)
  have hNle : (⌊Y ^ u⌋₊ : ℝ) ≤ Y ^ u := Nat.floor_le (Real.rpow_nonneg hY0.le u)
  have hpow_lt : Y ^ u < (⌊Y ^ u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (Y ^ u)
  have hpow_le2N : Y ^ u ≤ 2 * (⌊Y ^ u⌋₊ : ℝ) := by
    have hN1 : (1:ℝ) ≤ (⌊Y ^ u⌋₊ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ⌊Y ^ u⌋₊)
    linarith
  have hlogN_low : (1/20) * Real.log Y ≤ Real.log (⌊Y ^ u⌋₊ : ℝ) := by
    have hlelog : Real.log (Y ^ u) ≤ Real.log (2 * (⌊Y ^ u⌋₊ : ℝ)) :=
      Real.log_le_log (Real.rpow_pos_of_pos hY0 u) hpow_le2N
    rw [Real.log_rpow hY0, Real.log_mul (by norm_num) hNpos.ne'] at hlelog
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      linarith
    nlinarith [hu1, hlogY]
  have hlogN_up : Real.log (⌊Y ^ u⌋₊ : ℝ) ≤ (1/5) * Real.log Y := by
    have h := Real.log_le_log hNpos hNle
    rw [Real.log_rpow hY0] at h
    nlinarith [hu2, hlogpos]
  have hlogN_low2 : (1/10) * Real.log Y - 1 ≤ Real.log (⌊Y ^ u⌋₊ : ℝ) := by
    have hlelog : Real.log (Y ^ u) ≤ Real.log (2 * (⌊Y ^ u⌋₊ : ℝ)) :=
      Real.log_le_log (Real.rpow_pos_of_pos hY0 u) hpow_le2N
    rw [Real.log_rpow hY0, Real.log_mul (by norm_num) hNpos.ne'] at hlelog
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      linarith
    nlinarith [hu1, hlog2]
  exact ⟨hNge2, hNle, hpow_le2N, hlogN_low, hlogN_low2, hlogN_up⟩

private lemma log_ratio_le_one (A B : ℝ) (hA : 1 < A) (hB : 1 < B)
    (hAB : A ≤ (11/5) * B) : Real.log A - Real.log B ≤ 1 := by
  have hApos : 0 < A := by linarith
  have hBpos : 0 < B := by linarith
  have hdiv : A / B ≤ 11/5 := by
    rw [div_le_iff₀ hBpos]
    linarith
  have heq : Real.log A - Real.log B = Real.log (A / B) := by
    rw [Real.log_div hApos.ne' hBpos.ne']
  rw [heq]
  have hle : Real.log (A / B) ≤ Real.log (11/5) :=
    Real.log_le_log (by positivity) hdiv
  have hlog : Real.log (11/5) ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 11/5)]
    linarith [Real.exp_one_gt_d9]
  exact hle.trans hlog

private lemma sum_Ico_sub_succ (q : ℕ → ℝ) (L V : ℕ) (hLV : L ≤ V) :
    ∑ k ∈ Ico L V, (q k - q (k+1)) = q L - q V := by
  induction V, hLV using Nat.le_induction with
  | base => simp
  | succ V hLV ih =>
    rw [Finset.sum_Ico_succ_top hLV, ih]
    ring

private lemma abs_log_sub_le_div {L x y : ℝ} (hL : 0 < L) (hxL : L ≤ x) (hyL : L ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / L := by
  have hx0 : 0 < x := lt_of_lt_of_le hL hxL
  have hy0 : 0 < y := lt_of_lt_of_le hL hyL
  rcases le_total x y with hxy | hyx
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    rw [Real.log_div hy0.ne' hx0.ne'] at hlog
    have he : y / x - 1 = (y - x) / x := by
      field_simp [hx0.ne']
    rw [he] at hlog
    have hle : (y - x) / x ≤ (y - x) / L := by
      rw [div_le_div_iff₀ hx0 hL]
      nlinarith [sub_nonneg.mpr hxy, hxL]
    have hnonneg : 0 ≤ Real.log y - Real.log x := by
      have := Real.log_le_log hx0 hxy
      linarith
    have h1 : |Real.log x - Real.log y| = Real.log y - Real.log x := by
      rw [abs_of_nonpos (by linarith)]; ring
    have h2 : |x - y| = y - x := by
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [h1, h2]
    linarith
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
    rw [Real.log_div hx0.ne' hy0.ne'] at hlog
    have he : x / y - 1 = (x - y) / y := by
      field_simp [hy0.ne']
    rw [he] at hlog
    have hle : (x - y) / y ≤ (x - y) / L := by
      rw [div_le_div_iff₀ hy0 hL]
      nlinarith [sub_nonneg.mpr hyx, hyL]
    have hnonneg : 0 ≤ Real.log x - Real.log y := by
      have := Real.log_le_log hy0 hyx
      linarith
    have h1 : |Real.log x - Real.log y| = Real.log x - Real.log y :=
      abs_of_nonneg hnonneg
    have h2 : |x - y| = x - y := abs_of_nonneg (by linarith)
    rw [h1, h2]
    linarith

private lemma abs_integral_bounded_Icc {f : ℝ → ℝ} {a b M : ℝ}
    (hsub : Set.uIoc a b ⊆ Set.Icc (1/20:ℝ) (1/5))
    (hb : ∀ u ∈ Set.Icc (1/20:ℝ) (1/5), |f u| ≤ M) :
    |∫ u in a..b, f u| ≤ M * |b - a| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (C := M) (f := f)
    (fun x hx => by
      have hx' := hsub hx
      simpa [Real.norm_eq_abs] using hb x hx')
  simpa [Real.norm_eq_abs] using h

private lemma w_lip_abs (w : ℝ → ℝ) (hw : IsBuchstab w) {u v : ℝ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) : |w u - w v| ≤ |u - v| := by
  rcases le_total u v with h | h
  · have h' := w_lip_on_ge_one w hw hu h
    rw [abs_of_nonpos (by linarith : u - v ≤ 0)]
    linarith
  · have h' := w_lip_on_ge_one w hw hv h
    rw [abs_of_nonneg (by linarith : 0 ≤ u - v), abs_sub_comm]
    exact h'

private lemma integral_log_subst (w : ℝ → ℝ) (hw : IsBuchstab w)
    (Y t L V : ℝ) (hY : 1 < Y) (hLY : 1 ≤ Real.log Y)
    (hL : 2 ≤ L) (hLV : L ≤ V)
    (ht2 : t ≤ 1/2)
    (hLlo : (1/20) * Real.log Y ≤ Real.log L)
    (hVhi : Real.log V ≤ (1/5) * Real.log Y) :
    (∫ x in L..V, w ((1-t-Real.log x/Real.log Y)/(Real.log x/Real.log Y)) /
      (x*(Real.log x)^2))
      = (1/Real.log Y) * ∫ u in (Real.log L/Real.log Y)..(Real.log V/Real.log Y),
          w ((1-t-u)/u)/u^2 := by
  have hY0 : 0 < Y := by linarith
  have hlogY : 0 < Real.log Y := by linarith
  have hL0 : 0 < L := by linarith
  have hV0 : 0 < V := by linarith
  let f : ℝ → ℝ := fun x => Real.log x / Real.log Y
  let g : ℝ → ℝ := fun u => w ((1 - t - u)/u) / u^2
  have hfderiv : ∀ x ∈ Set.uIcc L V, HasDerivAt f (1/(x*Real.log Y)) x := by
    intro x hx
    rw [Set.uIcc_of_le hLV] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hd := (Real.hasDerivAt_log hx0).div_const (Real.log Y)
    convert hd using 1
    field_simp [hx0, hlogY.ne']
  have hfcont : ContinuousOn (fun x : ℝ => 1/(x*Real.log Y)) (Set.uIcc L V) := by
    rw [Set.uIcc_of_le hLV]
    apply ContinuousOn.div continuousOn_const (continuousOn_id.mul continuousOn_const)
    intro x hx
    exact mul_ne_zero (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (hL.trans hx.1))) hlogY.ne'
  have hs_cont : ContinuousOn (fun u : ℝ => (1 - t - u)/u) (Set.Icc (1/20:ℝ) (1/5)) := by
    apply ContinuousOn.div (by fun_prop) continuousOn_id
    intro u hu
    exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/20) hu.1)
  have hs_mem : Set.MapsTo (fun u : ℝ => (1 - t - u)/u) (Set.Icc (1/20:ℝ) (1/5))
      (Set.Ici (1:ℝ)) := by
    intro u hu
    simp only [Set.mem_Ici]
    have hu0 : 0 < u := by linarith [hu.1]
    rw [le_div_iff₀ hu0]
    linarith [ht2, hu.2]
  have hg_Icc : ContinuousOn g (Set.Icc (1/20:ℝ) (1/5)) := by
    apply ContinuousOn.div
    · exact hw.1.comp hs_cont hs_mem
    · fun_prop
    · intro u hu
      exact pow_ne_zero 2 (by linarith [hu.1])
  have himage_sub : f '' (Set.uIcc L V) ⊆ Set.Icc (1/20:ℝ) (1/5) := by
    rintro y ⟨x, hx, rfl⟩
    rw [Set.uIcc_of_le hLV] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hlogx_lo : (1/20)*Real.log Y ≤ Real.log x :=
      le_trans hLlo (Real.log_le_log hL0 hx.1)
    have hlogx_hi : Real.log x ≤ (1/5)*Real.log Y :=
      le_trans (Real.log_le_log hx0 hx.2) hVhi
    change (1/20 : ℝ) ≤ Real.log x / Real.log Y ∧ Real.log x / Real.log Y ≤ 1/5
    constructor
    · rw [le_div_iff₀ hlogY]; linarith
    · rw [div_le_iff₀ hlogY]; linarith
  have hgcont : ContinuousOn g (f '' (Set.uIcc L V)) := hg_Icc.mono himage_sub
  have hcomp := intervalIntegral.integral_comp_mul_deriv' (a := L) (b := V)
    (f := f) (f' := fun x : ℝ => 1/(x*Real.log Y)) (g := g) hfderiv hfcont hgcont
  have heq : (∫ x in L..V, w ((1-t-Real.log x/Real.log Y)/(Real.log x/Real.log Y)) /
      (x*(Real.log x)^2)) =
      ∫ x in L..V, (1/Real.log Y) * ((g ∘ f) x * (1/(x*Real.log Y))) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hLV] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith [hx.1])
    dsimp [g, f]
    field_simp [hx0.ne', hlogx.ne', hlogY.ne']
  rw [heq, intervalIntegral.integral_const_mul, hcomp]

/-- LEAF: Jia pages 280 and 281, the prime number theorem Riemann sum step: the double prime
sum of the Lemma 21 main term over regions 33, 36, 38, 40, 42, 46 and 49 is at least the
Buchstab integral over the nine printed subdomains, rows two to ten, times Y over log Y. HARD -/
theorem buchstabMain11_riemann (w : ℝ → ℝ) (hw : IsBuchstab w) (η : ℝ) (hη : 0 < η) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      ((∑ i ∈ (Finset.univ.filter (fun i : Fin 16 => i.val < 9)), fullRow w i) - η) *
        (Y / Real.log Y) ≤ buchstabMain labels11 w Y := by
  sorry

/-- Jia pages 280 and 281: generic assembly of a family transfer from a Buchstab lower
integral, the summed Lemma 21 step and the Riemann sum step. -/
theorem family_from_buchstab (labels : Finset ℕ) (I S : ℝ) (w : ℝ → ℝ) (hIS : I ≤ S)
    (h21 : ∀ η : ℝ, 0 < η → ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      buchstabMain labels w Y - η * (Y / Real.log Y) ≤ roughModel labels Y)
    (hR : ∀ η : ℝ, 0 < η → ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      (S - η) * (Y / Real.log Y) ≤ buchstabMain labels w Y)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → 2 ≤ Y →
      (I - δ) * Y / Real.log Y ≤ roughModel labels Y := by
  obtain ⟨Y1, h1⟩ := h21 (δ / 2) (by linarith)
  obtain ⟨Y2, h2⟩ := hR (δ / 2) (by linarith)
  refine ⟨max Y1 Y2, fun Y hY hY2 => ?_⟩
  have a := h1 Y ((le_max_left _ _).trans hY)
  have b := h2 Y ((le_max_right _ _).trans hY)
  have hq : 0 ≤ Y / Real.log Y := div_nonneg (by linarith) (Real.log_nonneg (by linarith))
  have c : (I - δ) * (Y / Real.log Y) ≤ (S - δ / 2) * (Y / Real.log Y) - δ / 2 * (Y / Real.log Y) := by
    nlinarith
  rw [mul_div_assoc]
  linarith

/-- Jia Lemma 27 pages 280 and 281: Decomp564b.rough11_to_integral from the leaves.
CONDITIONAL ON rough11_lemma21_sum and buchstabMain11_riemann. Same type as the parent. -/
theorem rough11_to_integral_from_leaves (δ : ℝ) (hδ : 0 < δ) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → 2 ≤ Y →
      (integral11 - δ) * Y / Real.log Y ≤ roughModel labels11 Y := by
  obtain ⟨w, hw⟩ := isBuchstab_exists
  have hrow : integral11 ≤
      ∑ i ∈ (Finset.univ.filter (fun i : Fin 16 => i.val < 9)), fullRow w i :=
    sum_le_sum fun i _ => row_integral_lower' w hw.1
      (buchstab_initial_segment w hw) (buchstab_global_lower w hw) i
  exact family_from_buchstab labels11 _ _ w hrow (rough11_lemma21_sum w hw)
    (buchstabMain11_riemann w hw) δ hδ

#print axioms full_kernel_continuousOn'
#print axioms full_inner_continuousOn'
#print axioms row_kernel_lower'
#print axioms row_integral_lower'
#print axioms isBuchstab_exists
#print axioms buchstab_global_lower
#print axioms buchstab_initial_segment
#print axioms rough11_lemma21_sum
#print axioms buchstabMain11_riemann
#print axioms family_from_buchstab
#print axioms rough11_to_integral_from_leaves
end
end LeanLab.Languasco2004.Feed564bRough
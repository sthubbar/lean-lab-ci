/-
Jia 1996 page 262 Lemma 21 and page 261 displays 40 and 41.
Source https://doi.org/10.4064/aa-77-3-207-287.
Split of Decomp588a.rough_below_square_root into two cited leaves:
the uniform Buchstab count of rough integers up to x, the source Lemma 5 of reference 9,
and the Lipschitz regularity of the Buchstab function from displays 40 and 41.
The dyadic interval form is then proved from the leaves.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Languasco2004.Sieve565
import LeanLab.Languasco2004.Buchstab578
import LeanLab.Languasco2004.Rough588aMain_q5t3

namespace LeanLab.Languasco2004.Rough588a
open Real Finset intervalIntegral
noncomputable section
attribute [local instance] Classical.propDecidable

/-- LEAF: Jia page 262 Lemma 21, the cited Lemma 5 of reference 9 in its initial segment form. HARD.
Uniform Buchstab asymptotic for the count of integers in the range one to x free of primes below z,
for z at least Z and z squared at most 2 x. This is the de Bruijn form, Tenenbaum III.6 Theorem 3,
where the term z over log z is absorbed by the tolerance since z squared is at most 2 x.
The proof is the induction on u through the Buchstab identity with the prime number theorem base. -/
theorem rough_initial_asymptotic :
    ∀ w : ℝ → ℝ, ContinuousOn w (Set.Ici 1) →
      (∀ u : ℝ, 1 ≤ u → u ≤ 2 → w u = 1 / u) →
      (∀ u : ℝ, 2 ≤ u → u * w u = 1 + ∫ s in (1 : ℝ)..(u - 1), w s) →
    ∀ η : ℝ, 0 < η → ∃ X Z : ℝ, 1 < X ∧ 1 < Z ∧
      ∀ x z : ℝ, X ≤ x → Z ≤ z → z ^ 2 ≤ 2 * x →
        |((Sieve565.sieved (Ioc 0 ⌊x⌋₊) 1 z).card : ℝ) -
            w (log x / log z) * (x / log z)| ≤ η * (x / log z) := by
  exact rough_initial_asymptotic_aux_q5t3

/- ---------- helpers for buchstab_lipschitz: the Buchstab solution is Lipschitz with constant two -/

/-- Uniform magnitude bound: the constructed solution lies in the unit interval. -/
private lemma buchstab_abs_le_one_aux : ∀ n : ℕ, ∀ u : ℝ, 1 ≤ u → u ≤ (n : ℝ) + 2 →
    |Buchstab578.buchstab u| ≤ 1 := by
  intro n
  induction n with
  | zero =>
    intro u hu1 hu2
    rw [Buchstab578.buchstab_initial u hu1 (by simpa using hu2), abs_of_pos (by positivity)]
    exact (div_le_one (by linarith : (0 : ℝ) < u)).mpr hu1
  | succ n ih =>
    intro u hu1 huK
    by_cases hsmall : u ≤ (n : ℝ) + 2
    · exact ih u hu1 hsmall
    · push Not at hsmall
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have huK' : u ≤ (n : ℝ) + 3 := by
        push_cast at huK
        linarith
      have hu2 : 2 ≤ u := by linarith
      have hu0 : 0 < u := by linarith
      have hrec := Buchstab578.buchstab_recurrence u hu2
      have hInt : |∫ s in (1 : ℝ)..(u - 1), Buchstab578.buchstab s| ≤ u - 2 := by
        have hb : ∀ x ∈ Set.uIoc (1 : ℝ) (u - 1), ‖Buchstab578.buchstab x‖ ≤ 1 := by
          intro x hx
          rw [Set.uIoc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] at hx
          have hx1 : 1 ≤ x := le_of_lt hx.1
          have hxn : x ≤ (n : ℝ) + 2 := by linarith [hx.2, huK']
          simpa [Real.norm_eq_abs] using ih x hx1 hxn
        have h := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (1 : ℝ)) (b := u - 1) (f := Buchstab578.buchstab) (C := 1) hb
        rw [Real.norm_eq_abs, show (u - 1) - 1 = u - 2 from by ring,
          abs_of_nonneg (by linarith : (0 : ℝ) ≤ u - 2), one_mul] at h
        exact h
      have hkey : Buchstab578.buchstab u
          = (1 + ∫ s in (1 : ℝ)..(u - 1), Buchstab578.buchstab s) / u := by
        rw [eq_div_iff (ne_of_gt hu0), mul_comm]
        exact hrec
      rw [hkey, abs_div, abs_of_pos hu0, div_le_one hu0]
      have h1 : |1 + ∫ s in (1 : ℝ)..(u - 1), Buchstab578.buchstab s|
          ≤ 1 + |∫ s in (1 : ℝ)..(u - 1), Buchstab578.buchstab s| := by
        simpa using abs_add_le (1 : ℝ) (∫ s in (1 : ℝ)..(u - 1), Buchstab578.buchstab s)
      linarith

/-- The constructed solution is bounded by one on the whole half line. -/
private lemma buchstab_abs_le_one (u : ℝ) (hu : 1 ≤ u) : |Buchstab578.buchstab u| ≤ 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (u - 2)
  exact buchstab_abs_le_one_aux n u hu (by linarith)

/-- On the initial segment one to two the two reciprocal values differ by at most the gap. -/
private lemma buchstab_lip_le_two {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) (hv : v ≤ 2) :
    |Buchstab578.buchstab v - Buchstab578.buchstab u| ≤ v - u := by
  have h1 : Buchstab578.buchstab u = 1 / u := Buchstab578.buchstab_initial u hu (by linarith)
  have h2 : Buchstab578.buchstab v = 1 / v := Buchstab578.buchstab_initial v (by linarith) hv
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have huv1 : (1 : ℝ) ≤ u * v := by nlinarith
  have heq : (1 : ℝ) / v - 1 / u = (u - v) / (u * v) := by
    field_simp
  rw [h1, h2, heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < u * v),
    abs_of_nonpos (by linarith : u - v ≤ 0), div_le_iff₀ (by positivity : (0 : ℝ) < u * v)]
  nlinarith

/-- Above two the integrated recurrence controls the increment by the interval length. -/
private lemma buchstab_lip_ge_two {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v) :
    |Buchstab578.buchstab v - Buchstab578.buchstab u| ≤ v - u := by
  rcases eq_or_lt_of_le huv with h | hlt
  · rw [h, sub_self, sub_self, abs_zero]
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hIu : IntervalIntegrable Buchstab578.buchstab MeasureTheory.volume (1 : ℝ) (u - 1) :=
    Buchstab578.buchstab_continuous.intervalIntegrable (1 : ℝ) (u - 1)
  have hIv : IntervalIntegrable Buchstab578.buchstab MeasureTheory.volume (u - 1) (v - 1) :=
    Buchstab578.buchstab_continuous.intervalIntegrable (u - 1) (v - 1)
  have hrec_u := Buchstab578.buchstab_recurrence u hu
  have hrec_v := Buchstab578.buchstab_recurrence v (by linarith)
  have hsplit : (∫ s in (1 : ℝ)..(v - 1), Buchstab578.buchstab s)
      = (∫ s in (1 : ℝ)..(u - 1), Buchstab578.buchstab s)
        + ∫ s in (u - 1)..(v - 1), Buchstab578.buchstab s :=
    (intervalIntegral.integral_add_adjacent_intervals hIu hIv).symm
  have hconst : (∫ s in (u - 1)..(v - 1), Buchstab578.buchstab u)
      = (v - u) * Buchstab578.buchstab u := by
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  have hkey : v * (Buchstab578.buchstab v - Buchstab578.buchstab u)
      = ∫ s in (u - 1)..(v - 1), (Buchstab578.buchstab s - Buchstab578.buchstab u) := by
    have hc : IntervalIntegrable (fun _ : ℝ => Buchstab578.buchstab u) MeasureTheory.volume
        (u - 1) (v - 1) :=
      continuous_const.intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hIv hc, hconst]
    linarith
  have hvupos : (0 : ℝ) < v - u := by linarith
  have hbound : |∫ s in (u - 1)..(v - 1),
      (Buchstab578.buchstab s - Buchstab578.buchstab u)| ≤ 2 * (v - u) := by
    have hb : ∀ x ∈ Set.uIoc (u - 1) (v - 1),
        ‖Buchstab578.buchstab x - Buchstab578.buchstab u‖ ≤ 2 := by
      intro x hx
      rw [Set.uIoc_of_le (by linarith : u - 1 ≤ v - 1)] at hx
      have hx1 : 1 ≤ x := by linarith [hx.1]
      have h1 := buchstab_abs_le_one x hx1
      have h2 := buchstab_abs_le_one u (by linarith)
      rw [Real.norm_eq_abs, abs_sub_le_iff]
      obtain ⟨hx', hx''⟩ := abs_le.mp h1
      obtain ⟨hu', hu''⟩ := abs_le.mp h2
      constructor <;> linarith
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := u - 1) (b := v - 1) (f := fun s => Buchstab578.buchstab s - Buchstab578.buchstab u)
      (C := 2) hb
    rw [Real.norm_eq_abs, show (v - 1) - (u - 1) = v - u from by ring,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ v - u)] at h
    exact h
  have hstep : v * |Buchstab578.buchstab v - Buchstab578.buchstab u| ≤ 2 * (v - u) := by
    have habs : |v * (Buchstab578.buchstab v - Buchstab578.buchstab u)|
        = v * |Buchstab578.buchstab v - Buchstab578.buchstab u| := by
      rw [abs_mul, abs_of_pos hv0]
    rw [← habs, hkey]
    exact hbound
  have hfin : |Buchstab578.buchstab v - Buchstab578.buchstab u| ≤ 2 * (v - u) / v := by
    rw [le_div_iff₀ hv0, mul_comm]
    exact hstep
  refine hfin.trans ?_
  rw [div_le_iff₀ hv0]
  nlinarith

/-- The constructed solution is two-Lipschitz on the half line. -/
private lemma buchstab_abs_sub_le (u v : ℝ) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    |Buchstab578.buchstab u - Buchstab578.buchstab v| ≤ 2 * |u - v| := by
  rcases le_total u v with huv | hvu
  · have hmain : |Buchstab578.buchstab v - Buchstab578.buchstab u| ≤ v - u := by
      by_cases hv2 : v ≤ 2
      · exact buchstab_lip_le_two hu huv hv2
      · push Not at hv2
        by_cases hu2 : 2 ≤ u
        · exact buchstab_lip_ge_two hu2 huv
        · push Not at hu2
          have h1 := buchstab_lip_le_two hu hu2.le le_rfl
          have h2 := buchstab_lip_ge_two le_rfl hv2.le
          calc |Buchstab578.buchstab v - Buchstab578.buchstab u|
              = |(Buchstab578.buchstab v - Buchstab578.buchstab 2)
                  + (Buchstab578.buchstab 2 - Buchstab578.buchstab u)| := by
                congr 1
                ring
            _ ≤ |Buchstab578.buchstab v - Buchstab578.buchstab 2|
                  + |Buchstab578.buchstab 2 - Buchstab578.buchstab u| := abs_add_le _ _
            _ ≤ (v - 2) + (2 - u) := by linarith
            _ = v - u := by ring
    have hnv : |u - v| = v - u := by
      rw [abs_of_nonpos (by linarith : u - v ≤ 0)]
      ring
    rw [hnv, abs_sub_comm]
    linarith
  · have hmain : |Buchstab578.buchstab u - Buchstab578.buchstab v| ≤ u - v := by
      by_cases hu2 : u ≤ 2
      · exact buchstab_lip_le_two hv hvu hu2
      · push Not at hu2
        by_cases hv2 : 2 ≤ v
        · exact buchstab_lip_ge_two hv2 hvu
        · push Not at hv2
          have h1 := buchstab_lip_le_two hv hv2.le le_rfl
          have h2 := buchstab_lip_ge_two le_rfl hu2.le
          calc |Buchstab578.buchstab u - Buchstab578.buchstab v|
              = |(Buchstab578.buchstab u - Buchstab578.buchstab 2)
                  + (Buchstab578.buchstab 2 - Buchstab578.buchstab v)| := by
                congr 1
                ring
            _ ≤ |Buchstab578.buchstab u - Buchstab578.buchstab 2|
                  + |Buchstab578.buchstab 2 - Buchstab578.buchstab v| := abs_add_le _ _
            _ ≤ (u - 2) + (2 - v) := by linarith
            _ = u - v := by ring
    have hnp : |u - v| = u - v := abs_of_nonneg (by linarith : (0 : ℝ) ≤ u - v)
    rw [hnp]
    linarith

/-- LEAF: Jia page 261 displays 40 and 41, Lipschitz regularity of the Buchstab function. MEDIUM.
On the segment one to two w is 1 over u with derivative bounded by one, and beyond two
display 41 gives the derivative as w of u minus one minus w of u, all over u, which is bounded
once w is bounded by one, itself an induction on display 41. -/
theorem buchstab_lipschitz :
    ∀ w : ℝ → ℝ, ContinuousOn w (Set.Ici 1) →
      (∀ u : ℝ, 1 ≤ u → u ≤ 2 → w u = 1 / u) →
      (∀ u : ℝ, 2 ≤ u → u * w u = 1 + ∫ s in (1 : ℝ)..(u - 1), w s) →
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u v : ℝ, 1 ≤ u → 1 ≤ v → |w u - w v| ≤ L * |u - v| := by
  intro w hw hi hr
  refine ⟨2, by norm_num, ?_⟩
  intro u v hu hv
  have hbu : w u = Buchstab578.buchstab u := Buchstab578.solution_eq_buchstab w hi hr u hu
  have hbv : w v = Buchstab578.buchstab v := Buchstab578.solution_eq_buchstab w hi hr v hv
  rw [hbu, hbv]
  exact buchstab_abs_sub_le u v hu hv

/-- Page 262 Lemma 21 support: the dyadic rough count is a difference of two initial counts. -/
theorem dyadic_card_sub {t : ℝ} (ht : 0 ≤ t) (z : ℝ) :
    ((Sieve565.sieved (Ioc ⌊t⌋₊ ⌊2 * t⌋₊) 1 z).card : ℝ) =
      ((Sieve565.sieved (Ioc 0 ⌊2 * t⌋₊) 1 z).card : ℝ) -
        ((Sieve565.sieved (Ioc 0 ⌊t⌋₊) 1 z).card : ℝ) := by
  have hab : ⌊t⌋₊ ≤ ⌊2 * t⌋₊ := Nat.floor_mono (by linarith)
  have hU : Ioc 0 ⌊2 * t⌋₊ = Ioc 0 ⌊t⌋₊ ∪ Ioc ⌊t⌋₊ ⌊2 * t⌋₊ :=
    (Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hab).symm
  have hD : Disjoint (Ioc 0 ⌊t⌋₊) (Ioc ⌊t⌋₊ ⌊2 * t⌋₊) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact absurd (mem_Ioc.mp ha).2 (not_le.mpr (mem_Ioc.mp hb).1)
  have hc : (Sieve565.sieved (Ioc 0 ⌊2 * t⌋₊) 1 z).card =
      (Sieve565.sieved (Ioc 0 ⌊t⌋₊) 1 z).card +
        (Sieve565.sieved (Ioc ⌊t⌋₊ ⌊2 * t⌋₊) 1 z).card := by
    unfold Sieve565.sieved
    rw [hU, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter hD)]
  rw [hc]; push_cast; ring

/-- Jia page 262 Lemma 21 below the square root cutoff, proved from the two leaves above.
CONDITIONAL ON rough_initial_asymptotic and buchstab_lipschitz.
Same type as Decomp588a.rough_below_square_root. -/
theorem rough_below_square_root_from_leaves :
    ∀ w : ℝ → ℝ, ContinuousOn w (Set.Ici 1) →
      (∀ u : ℝ, 1 ≤ u → u ≤ 2 → w u = 1 / u) →
      (∀ u : ℝ, 2 ≤ u → u * w u = 1 + ∫ s in (1 : ℝ)..(u - 1), w s) →
    ∀ η : ℝ, 0 < η → ∃ T Z : ℝ, 1 < T ∧ 1 < Z ∧
      ∀ t z : ℝ, T ≤ t → Z ≤ z → z ≤ t → z ^ 2 ≤ 2 * t →
        |((Sieve565.sieved (Ioc ⌊t⌋₊ ⌊2 * t⌋₊) 1 z).card : ℝ) -
            w (log t / log z) * (t / log z)| ≤ η * (t / log z) := by
  intro w hw hi hr η hη
  obtain ⟨X, Z, hX, hZ, hA⟩ := rough_initial_asymptotic w hw hi hr (η / 8) (by positivity)
  obtain ⟨L, hL0, hL⟩ := buchstab_lipschitz w hw hi hr
  set K : ℝ := 4 * L * log 2 / η
  refine ⟨X, max Z (exp K), hX, hZ.trans_le (le_max_left _ _), ?_⟩
  intro t z ht hz hzt hsq
  have hz1 : 1 < z := hZ.trans_le ((le_max_left _ _).trans hz)
  have hlz : 0 < log z := Real.log_pos hz1
  have hKz : K ≤ log z := by
    have := (le_max_right Z (exp K)).trans hz
    calc K = log (exp K) := (Real.log_exp K).symm
      _ ≤ log z := Real.log_le_log (exp_pos K) this
  have ht0 : 0 < t := by linarith
  have h2t : X ≤ 2 * t := by linarith
  have hE1 := hA t z ht ((le_max_left _ _).trans hz) hsq
  have hE2 := hA (2 * t) z h2t ((le_max_left _ _).trans hz) (by linarith)
  have hu1 : 1 ≤ log t / log z :=
    (le_div_iff₀ hlz).mpr (by simpa using Real.log_le_log (by linarith) hzt)
  have hlog2t : log (2 * t) = log 2 + log t := Real.log_mul (by norm_num) ht0.ne'
  have hu2 : log (2 * t) / log z = log t / log z + log 2 / log z := by
    rw [hlog2t, add_div, add_comm]
  have hl2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hu2' : 1 ≤ log (2 * t) / log z := by
    rw [hu2]; have : 0 ≤ log 2 / log z := by positivity
    linarith
  have hLip := hL _ _ hu2' hu1
  rw [hu2, add_sub_cancel_left, abs_of_pos (by positivity : 0 < log 2 / log z)] at hLip
  rw [← hu2] at hLip
  have hsmall : L * (log 2 / log z) ≤ η / 4 := by
    rw [← mul_div_assoc, div_le_iff₀ hlz]
    have hK : 4 * L * log 2 / η ≤ log z := hKz
    rw [div_le_iff₀ hη] at hK
    nlinarith
  set M : ℝ := t / log z with hM
  have hM0 : 0 < M := by positivity
  have h2M : 2 * t / log z = 2 * M := by rw [hM]; ring
  rw [h2M] at hE2
  rw [dyadic_card_sub ht0.le z]
  set w1 := w (log t / log z)
  set w2 := w (log (2 * t) / log z)
  set P1 := ((Sieve565.sieved (Ioc 0 ⌊t⌋₊) 1 z).card : ℝ)
  set P2 := ((Sieve565.sieved (Ioc 0 ⌊2 * t⌋₊) 1 z).card : ℝ)
  have hd : |w2 - w1| ≤ η / 4 := hLip.trans hsmall
  have hdM : |(w2 - w1) * M| ≤ η / 4 * M := by
    rw [abs_mul, abs_of_pos hM0]
    exact mul_le_mul_of_nonneg_right hd hM0.le
  rw [abs_le] at hE1 hE2 hdM ⊢
  constructor <;> nlinarith [hE1.1, hE1.2, hE2.1, hE2.2, hdM.1, hdM.2]

#print axioms rough_initial_asymptotic
#print axioms buchstab_lipschitz
#print axioms dyadic_card_sub
#print axioms rough_below_square_root_from_leaves
end
end LeanLab.Languasco2004.Rough588a

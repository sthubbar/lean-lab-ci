import LeanLab.ChirreHagen2025.Decomp536aSplitMassP2
import LeanLab.KadiriLumley2014.CountParts399

/-!
Split of the LEAF `Decomp536aSplitMassP2.high_inverse_square_mass`, burst-20261122,
session S132. Ramare 2013 page 118 Lemma 4.2.
The tail of the sum of 1/gamma ^ 2 above T0 = 2.44 * 10 ^ 12 is cut into dyadic shells
2 ^ k T0 < |gamma| <= 2 ^ (k + 1) T0. The Jensen estimates in Part 2 give the finite and full inverse-square mass bounds.
The separate shell count uses Rosser's estimate for the zero count.
AI wrote this Lean code. Goldbach is open.
-/
namespace LeanLab.ChirreHagen2025.Decomp536aSplitMassP4

open Real LeanLab.KadiriLumley2014.Task259 LeanLab.KadiriLumley2014.Task399

/-- Ramaré 2013 page 118 Lemma 4.2, bound for a dyadic shell.
Apply the cumulative envelope at twice the lower height.
CONDITIONAL on the cited zero count in Rosser 1941 Theorem 19. -/
theorem shell_zero_count (T : ℝ) (hT : 2.44 * 10 ^ 12 ≤ T) (s : Finset ℂ)
    (hs : ∀ z ∈ s, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ T < |z.im| ∧ |z.im| ≤ 2 * T) :
    (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ)) ≤ T * Real.log T := by
  classical
  let U := 2 * T + 1
  have hT30 : (30 : ℝ) ≤ T := (by norm_num : (30 : ℝ) ≤ 2.44 * 10 ^ 12).trans hT
  have hT0 : 0 < T := by linarith
  have hU0 : 0 < U := by dsimp [U]; linarith
  have hlogT : 1 ≤ Real.log T :=
    (Real.le_log_iff_exp_le hT0).2 (by linarith [Real.exp_one_lt_d9])
  have hlogU0 : 0 < Real.log U := Real.log_pos (by dsimp [U]; linarith)
  have hlogU : Real.log U ≤ 2 * Real.log T := by
    have h := Real.log_le_log hU0 (show U ≤ 3 * T by dsimp [U]; linarith)
    rw [Real.log_mul (by norm_num) hT0.ne'] at h
    linarith [Real.log_le_log (show (0 : ℝ) < 3 by norm_num) (show 3 ≤ T by linarith)]
  have hloglog := (Real.log_le_sub_one_of_pos hlogU0).trans (show Real.log U - 1 ≤ 2 * Real.log T by linarith)
  have hscaled : 0 < U / (2 * Real.pi) := by positivity
  have hdiv : U / (2 * Real.pi) ≤ T / 3 + 1 / 6 := by
    have h := div_le_div_of_nonneg_left hU0.le (show (0 : ℝ) < 6 by norm_num)
      (show 6 ≤ 2 * Real.pi by linarith [Real.pi_gt_three])
    exact h.trans_eq (by dsimp [U]; ring)
  have hlogscaled := Real.log_le_log hscaled (hdiv.trans (by linarith : T / 3 + 1 / 6 ≤ T))
  have hmain : U / (2 * Real.pi) * Real.log (U / (2 * Real.pi)) ≤
      (T / 3 + 1 / 6) * Real.log T :=
    (mul_le_mul_of_nonneg_left hlogscaled hscaled.le).trans
      (mul_le_mul_of_nonneg_right hdiv (by linarith))
  have hc := (abs_le.mp (published_zero_count U (by dsimp [U]; linarith))).2
  unfold countMain countRemainder at hc
  have hbudget : zeroCount U ≤ T * Real.log T / 2 := by
    have hslack := mul_nonneg (show 0 ≤ T / 6 - 3 by linarith)
      (show 0 ≤ Real.log T - 1 by linarith)
    nlinarith only [hc, hmain, hscaled, hlogU, hloglog, hT30, hlogT, hslack]
  have hpos (u : Finset ℂ)
      (hu : ∀ z ∈ u, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im < U) :
      (∑ z ∈ u, (analyticOrderNatAt riemannZeta z : ℝ)) ≤ T * Real.log T / 2 := by
    let Z := {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}
    let e : {z // z ∈ u} ↪ Z :=
      ⟨fun z => ⟨z, (hu z z.2).1, (hu z z.2).2.1, (hu z z.2).2.2.1⟩,
        fun _ _ hh => Subtype.ext (congrArg (fun z : Z => (z : ℂ)) hh)⟩
    have hsubset : u.attach.map e ⊆ positiveZerosBelow U := by
      intro z hz
      obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hz
      exact mem_positiveZerosBelow.mpr (hu w w.2).2.2.2
    have hsum : (∑ z ∈ positiveZerosBelow U, (analyticOrderNatAt riemannZeta (z : ℂ) : ℝ)) =
        zeroCount U := by
      rw [zeroCount_eq_finite (le_refl U)]
      apply Finset.sum_congr rfl
      intro z hz
      rw [ite_eq_left (mem_positiveZerosBelow.mp hz).2]
    rw [← hsum] at hbudget
    have h := (Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun z : Z => (analyticOrderNatAt riemannZeta (z : ℂ) : ℝ))
      hsubset (fun _ _ _ => Nat.cast_nonneg _)).trans hbudget
    rw [Finset.sum_map] at h
    change (∑ z ∈ u.attach, (analyticOrderNatAt riemannZeta (z : ℂ) : ℝ)) ≤ _ at h
    simpa only [Finset.sum_attach u (fun z : ℂ => (analyticOrderNatAt riemannZeta z : ℝ))]
      using h
  rw [← Finset.sum_filter_add_sum_filter_not s (fun z : ℂ => 0 < z.im)]
  have hplus := hpos (s.filter (fun z => 0 < z.im)) (by
    intro z h
    obtain ⟨hz, hp⟩ := Finset.mem_filter.mp h
    obtain ⟨hzero, hlo, hhi, _, hheight⟩ := hs z hz
    rw [abs_of_pos hp] at hheight
    exact ⟨hzero, hlo, hhi, hp, by dsimp [U]; linarith⟩)
  let u := s.filter (fun z => ¬ 0 < z.im)
  let reflect : ℂ → ℂ := fun z => 1 - z
  have hminus := hpos (u.image reflect) (by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hzin, hnonpos⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzero, hlo, hhi, hheightLo, hheightHi⟩ := hs z hzin
    rw [abs_of_nonpos (le_of_not_gt hnonpos)] at hheightLo hheightHi
    refine ⟨LeanLab.PNTPort.ZetaZeros.zeta_one_sub_eq_zero hlo hhi hzero, ?_, ?_, ?_, ?_⟩
    · simp only [reflect, Complex.sub_re, Complex.one_re]; linarith
    · simp only [reflect, Complex.sub_re, Complex.one_re]; linarith
    · simpa [reflect] using hT0.trans hheightLo
    · simpa [reflect] using (show -z.im < U by dsimp [U]; linarith))
  have hinj : Set.InjOn reflect (u : Set ℂ) := by
    intro a _ b _ hab
    have h := congrArg reflect hab
    simpa [reflect] using h
  rw [Finset.sum_image hinj] at hminus
  have hsum : (∑ z ∈ u, (analyticOrderNatAt riemannZeta (reflect z) : ℝ)) =
      ∑ z ∈ u, (analyticOrderNatAt riemannZeta z : ℝ) := by
    apply Finset.sum_congr rfl
    intro z hz
    obtain ⟨_, hlo, hhi, _, _⟩ := hs z (Finset.mem_filter.mp hz).1
    exact_mod_cast LeanLab.PNTPort.ZetaZeros.ord_one_sub hlo hhi
  rw [hsum] at hminus
  change _ + (∑ z ∈ u, (analyticOrderNatAt riemannZeta z : ℝ)) ≤ _
  linarith

/-- Proved: log (2.44 * 10 ^ 12) <= 29. -/
theorem log_T0_le : Real.log (2.44 * 10 ^ 12) ≤ 29 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 : (2.7 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have h2 : (2.7 : ℝ) ^ 29 ≤ exp 1 ^ 29 := pow_le_pow_left₀ (by norm_num) h1 29
  rw [← Real.exp_nat_mul] at h2
  norm_num at h2 ⊢
  linarith

/-- Proved: the shell bound log X/X <= 0.0002 (3/4) ^ K for X = 2 ^ K * 2.44 * 10 ^ 12. -/
theorem shell_term_le (K : ℕ) :
    Real.log (2 ^ K * (2.44 * 10 ^ 12)) / (2 ^ K * (2.44 * 10 ^ 12)) ≤
      0.0002 * (3 / 4 : ℝ) ^ K := by
  have hX : (0 : ℝ) < 2 ^ K * (2.44 * 10 ^ 12) := by positivity
  rw [div_le_iff₀ hX]
  have hlog : Real.log (2 ^ K * (2.44 * 10 ^ 12)) ≤ K + 29 := by
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    have := log_T0_le
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    nlinarith
  have hpow : (3 / 4 : ℝ) ^ K * 2 ^ K = (3 / 2) ^ K := by
    rw [← mul_pow]; norm_num
  have hb : 1 + (K : ℝ) * (1 / 2) ≤ (3 / 2 : ℝ) ^ K := by
    have := one_add_mul_le_pow (a := (1 / 2 : ℝ)) (by norm_num) K
    norm_num at this ⊢
    linarith
  have : 0.0002 * (3 / 4 : ℝ) ^ K * (2 ^ K * (2.44 * 10 ^ 12)) =
      0.0002 * (2.44 * 10 ^ 12) * (3 / 2) ^ K := by
    rw [← hpow]; ring
  rw [this]
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  nlinarith

/-- Ramaré 2013 page 118 Lemma 4.2. The Jensen estimate gives the finite
dyadic geometric budget. -/
theorem mass_le_of_bounded (K : ℕ) (s : Finset ℂ)
    (hs : ∀ z ∈ s, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ 2.44 * 10 ^ 12 < |z.im| ∧
      |z.im| ≤ 2 ^ K * (2.44 * 10 ^ 12)) :
    (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) / z.im ^ 2) ≤
      0.0008 - 0.0008 * (3 / 4 : ℝ) ^ K := by
  exact Decomp536aSplitMassP2.high_inverse_square_mass_bounded K s hs

/-- Exact statement of `Decomp536aSplitMassP2.high_inverse_square_mass`.
The Jensen estimate gives the full inverse-square mass bound. -/
theorem high_inverse_square_mass_of_leaves (s : Finset ℂ)
    (hs : ∀ z ∈ s, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ 2.44 * 10 ^ 12 < |z.im|) :
    (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) / z.im ^ 2) ≤ 0.0008 := by
  exact Decomp536aSplitMassP2.high_inverse_square_mass s hs

end LeanLab.ChirreHagen2025.Decomp536aSplitMassP4

#print axioms LeanLab.ChirreHagen2025.Decomp536aSplitMassP4.log_T0_le
#print axioms LeanLab.ChirreHagen2025.Decomp536aSplitMassP4.shell_term_le
#print axioms LeanLab.ChirreHagen2025.Decomp536aSplitMassP4.mass_le_of_bounded
#print axioms LeanLab.ChirreHagen2025.Decomp536aSplitMassP4.high_inverse_square_mass_of_leaves

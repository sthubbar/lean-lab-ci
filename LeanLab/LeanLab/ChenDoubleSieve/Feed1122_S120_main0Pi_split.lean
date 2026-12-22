import LeanLab.ChenDoubleSieve.Decomp275b
import LeanLab.ChenDoubleSieve.Section3
import LeanLab.BS2022GRH.PortedMertens
import LeanLab.PNTPort.BVMax.PrimesUncond
import LeanLab.AlmostPrimeSums.Decomp1527b

/-!
Feed split of `main0Pi_lower` in Feed1122_Decomp348a_main0_lower, Wu 2004 page 38.
Source: https://arxiv.org/pdf/0705.1652, page 6 Lemmas 2.2 and 2.3, page 38 before equation 10.2.
The linear sieve lower bound, Lemma 2.2, is applied to the sequence of N minus p,
p prime at most N, of total size pi of N, with density one over phi of d, sifting
level N to the kappa one and level of distribution N to the half over log N to the B.
It leaves the remainder sum over squarefree d below the level dividing the sifting
product of the absolute values of the count of N minus p divisible by d minus
pi of N over phi of d. Lemma 2.3, the Bombieri Vinogradov theorem, bounds that sum.
The remainder is written inline in both leaves.
AI wrote the Lean code. Binary Goldbach is open.
-/
noncomputable section
open Real Finset Filter Set
open scoped Classical Topology
namespace LeanLab.ChenDoubleSieve.Feed1122.S120
open LeanLab.ChenDoubleSieve.Task275
open Wu04Functional (IsLinearSieve IsBuchstab)

private theorem eq_of_hasDerivAt_eq_on_Ioo {g h g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hgcont : ContinuousOn g (Set.Icc a b)) (hhcont : ContinuousOn h (Set.Icc a b))
    (hg : ∀ t ∈ Set.Ioo a b, HasDerivAt g (g' t) t)
    (hh : ∀ t ∈ Set.Ioo a b, HasDerivAt h (g' t) t)
    (ha : g a = h a) : g b = h b := by
  let d : ℝ → ℝ := g - h
  have hdcont : ContinuousOn d (Set.Icc a b) := hgcont.sub hhcont
  have hdiff : DifferentiableOn ℝ d (interior (Set.Icc a b)) := by
    intro t ht
    rw [interior_Icc] at ht
    exact ((hg t ht).sub (hh t ht)).differentiableAt.differentiableWithinAt
  have hd0 : ∀ t ∈ interior (Set.Icc a b), deriv d t = 0 := by
    intro t ht
    rw [interior_Icc] at ht
    have hd := ((hg t ht).sub (hh t ht)).deriv
    dsimp [d]
    rw [hd]
    ring
  have hle : d a ≤ d b :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b) hdcont hdiff
      (fun t ht => by rw [hd0 t ht]) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hge : d b ≤ d a :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b) hdcont hdiff
      (fun t ht => by rw [hd0 t ht]) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hda : d a = 0 := by simp [d, ha]
  have hzero : d b = 0 := le_antisymm (by simpa [hda] using hge) (by simpa [hda] using hle)
  exact sub_eq_zero.mp hzero

private theorem linearSieve_eq_jr1965 (F f : ℝ → ℝ) (h : IsLinearSieve F f) :
    ∀ u : ℝ, 0 < u →
      f u = LeanLab.AlmostPrimeSums.RosserDelay759.jr1965f u ∧
        F u = LeanLab.AlmostPrimeSums.RosserDelay759.jr1965F u := by
  have hstep : ∀ n : ℕ, ∀ u : ℝ, 0 < u → u ≤ (n : ℝ) + 2 →
      f u = LeanLab.AlmostPrimeSums.RosserDelay759.jr1965f u ∧
        F u = LeanLab.AlmostPrimeSums.RosserDelay759.jr1965F u := by
    intro n
    induction n with
    | zero =>
      intro u hu hu2
      have hu2' : u ≤ 2 := by simpa using hu2
      obtain ⟨hF, hf⟩ := h.2.2.1 u hu hu2'
      refine ⟨?_, ?_⟩
      · rw [hf, LeanLab.AlmostPrimeSums.RosserDelay759.jr1965f_initial hu2']
      · rw [hF, LeanLab.AlmostPrimeSums.RosserDelay759.jr1965F_initial hu2']
    | succ n ih =>
      intro u hu hu_le
      by_cases hle : u ≤ (n : ℝ) + 2
      · exact ih u hu hle
      have hgt : (n : ℝ) + 2 < u := lt_of_not_ge hle
      have hu_le' : u ≤ (n : ℝ) + 3 := by
        have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        rw [hcast] at hu_le
        linarith
      have ha_pos : 0 < (n : ℝ) + 2 := by positivity
      have hfa : f ((n : ℝ) + 2) =
          LeanLab.AlmostPrimeSums.RosserDelay759.jr1965f ((n : ℝ) + 2) :=
        (ih ((n : ℝ) + 2) ha_pos le_rfl).1
      have hFa : F ((n : ℝ) + 2) =
          LeanLab.AlmostPrimeSums.RosserDelay759.jr1965F ((n : ℝ) + 2) :=
        (ih ((n : ℝ) + 2) ha_pos le_rfl).2
      have hf_cont : ContinuousOn (fun t : ℝ => t * f t) (Set.Icc ((n : ℝ) + 2) u) := by
        refine continuousOn_id.mul (h.2.1.mono ?_)
        intro t ht
        exact Set.mem_Ioi.mpr (lt_of_lt_of_le ha_pos ht.1)
      have hjf_cont : ContinuousOn
          (fun t : ℝ => t * LeanLab.AlmostPrimeSums.RosserDelay759.jr1965f t)
          (Set.Icc ((n : ℝ) + 2) u) := by
        refine continuousOn_id.mul
          (LeanLab.AlmostPrimeSums.RosserDelay759.continuousOn_jr1965f.mono ?_)
        intro t ht
        exact Set.mem_Ioi.mpr (lt_of_lt_of_le ha_pos ht.1)
      have hf_eq : f u = LeanLab.AlmostPrimeSums.RosserDelay759.jr1965f u := by
        have hmul := eq_of_hasDerivAt_eq_on_Ioo (g := fun t : ℝ => t * f t)
          (h := fun t : ℝ => t * LeanLab.AlmostPrimeSums.RosserDelay759.jr1965f t)
          (g' := fun t : ℝ => LeanLab.AlmostPrimeSums.RosserDelay759.jr1965F (t - 1))
          hgt.le hf_cont hjf_cont
          (by
            intro t ht
            have ht2 : 2 < t := by linarith [ht.1]
            have hd := (h.2.2.2 t ht2).2
            have hEqF : F (t - 1) =
                LeanLab.AlmostPrimeSums.RosserDelay759.jr1965F (t - 1) :=
              (ih (t - 1) (by linarith [ht.1]) (by linarith [ht.1, ht.2, hu_le'])).2
            rwa [hEqF] at hd)
          (by
            intro t ht
            exact LeanLab.AlmostPrimeSums.RosserDelay759.hasDerivAt_mul_jr1965f
              (by linarith [ht.1] : 2 < t))
          (by simp [hfa])
        exact mul_left_cancel₀ (ne_of_gt hu) hmul
      have hF_cont : ContinuousOn (fun t : ℝ => t * F t) (Set.Icc ((n : ℝ) + 2) u) := by
        refine continuousOn_id.mul (h.1.mono ?_)
        intro t ht
        exact Set.mem_Ioi.mpr (lt_of_lt_of_le ha_pos ht.1)
      have hjF_cont : ContinuousOn
          (fun t : ℝ => t * LeanLab.AlmostPrimeSums.RosserDelay759.jr1965F t)
          (Set.Icc ((n : ℝ) + 2) u) := by
        refine continuousOn_id.mul
          (LeanLab.AlmostPrimeSums.RosserDelay759.continuousOn_jr1965F.mono ?_)
        intro t ht
        exact Set.mem_Ioi.mpr (lt_of_lt_of_le ha_pos ht.1)
      have hF_eq : F u = LeanLab.AlmostPrimeSums.RosserDelay759.jr1965F u := by
        have hmul := eq_of_hasDerivAt_eq_on_Ioo (g := fun t : ℝ => t * F t)
          (h := fun t : ℝ => t * LeanLab.AlmostPrimeSums.RosserDelay759.jr1965F t)
          (g' := fun t : ℝ => LeanLab.AlmostPrimeSums.RosserDelay759.jr1965f (t - 1))
          hgt.le hF_cont hjF_cont
          (by
            intro t ht
            have ht2 : 2 < t := by linarith [ht.1]
            have hd := (h.2.2.2 t ht2).1
            have hEqf : f (t - 1) =
                LeanLab.AlmostPrimeSums.RosserDelay759.jr1965f (t - 1) :=
              (ih (t - 1) (by linarith [ht.1]) (by linarith [ht.1, ht.2, hu_le'])).1
            rwa [hEqf] at hd)
          (by
            intro t ht
            exact LeanLab.AlmostPrimeSums.RosserDelay759.hasDerivAt_mul_jr1965F
              (by linarith [ht.1] : 2 < t))
          (by simp [hFa])
        exact mul_left_cancel₀ (ne_of_gt hu) hmul
      exact ⟨hf_eq, hF_eq⟩
  intro u hu
  obtain ⟨n, hn⟩ := exists_nat_gt u
  exact hstep n u hu (by
    have hle : u ≤ (n : ℝ) := le_of_lt hn
    push_cast
    linarith)

private theorem lowerLogWeight759_le_three {u : ℝ} (hu : 1 ≤ u) :
    LeanLab.AlmostPrimeSums.Decomp1527b.lowerLogWeight759 u ≤ 3 := by
  unfold LeanLab.AlmostPrimeSums.Decomp1527b.lowerLogWeight759
  split_ifs with h
  · have hexp : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  · have hu0 : 0 < u := by linarith
    have hexp : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [div_le_iff₀ hu0]
    nlinarith [Real.exp_pos (-u)]

private theorem jr_mainSum_lower_global (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : BoundingSieve) (z D : ℝ), 2 ≤ z → z ^ 2 ≤ D →
      (∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z) →
      LeanLab.AlmostPrimeSums.Decomp1527b.LinearDensity s K →
      (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) *
        (LeanLab.AlmostPrimeSums.RosserDelay759.jr1965f (log D / log z) -
          C * log D ^ (-(1 / 3 : ℝ))) ≤
          s.mainSum (LeanLab.AlmostPrimeSums.Decomp1527b.rosserWeight D false) := by
  obtain ⟨C, hC, hbound⟩ :=
    LeanLab.AlmostPrimeSums.Decomp1527b.allStopping535_global_comparison759 K hK
  refine ⟨3 * C, by positivity, ?_⟩
  intro s z D hz hzD hP hden
  let u := log D / log z
  let V := ∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)
  have hz0 : 0 < z := by linarith
  have hD : 1 < D := by nlinarith
  have hD0 : 0 < D := by linarith
  have hlz : 0 < log z := log_pos (by linarith)
  have hLow : 2 ≤ u := by
    apply (le_div_iff₀ hlz).mpr
    have h := log_le_log (pow_pos hz0 2) hzD
    simpa only [log_pow, Nat.cast_ofNat] using h
  have hV : 0 ≤ V := Finset.prod_nonneg fun p hp =>
    (sub_pos.mpr (s.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp))).le
  have hfilter := Finset.filter_eq_self.mpr hP
  have hstop := LeanLab.AlmostPrimeSums.RosserRecursion759.subsetMain535_eq_stopping s D z false
  simp only [hfilter, LeanLab.AlmostPrimeSums.RosserRecursion759.subsetMain535_eq_mainSum,
    LeanLab.AlmostPrimeSums.RosserRecursion759.prefixVolume535,
    Bool.false_eq_true, ite_false] at hstop
  rw [hstop]
  have h := hbound s false D z hz hD (by simp) (fun _ => hLow) hden
  simp only [LeanLab.AlmostPrimeSums.RosserRecursion759.prefixVolume535, hfilter,
    LeanLab.AlmostPrimeSums.Decomp1527b.jrResidual759,
    LeanLab.AlmostPrimeSums.Decomp1527b.jrWeight759,
    Bool.false_eq_true, ite_false] at h
  change LeanLab.AlmostPrimeSums.RosserRecursion759.allStopping535 s false D z ≤ V *
    (1 - LeanLab.AlmostPrimeSums.RosserDelay759.jr1965f u +
      C * log D ^ (-(1 / 3 : ℝ)) *
        LeanLab.AlmostPrimeSums.Decomp1527b.lowerLogWeight759 u) at h
  have he : C * log D ^ (-(1 / 3 : ℝ)) *
        LeanLab.AlmostPrimeSums.Decomp1527b.lowerLogWeight759 u ≤
      C * log D ^ (-(1 / 3 : ℝ)) * 3 :=
    mul_le_mul_of_nonneg_left (lowerLogWeight759_le_three (by linarith : (1 : ℝ) ≤ u))
      (mul_nonneg hC.le (Real.rpow_nonneg (log_pos hD).le _))
  have hh := mul_le_mul_of_nonneg_left he hV
  change V * (LeanLab.AlmostPrimeSums.RosserDelay759.jr1965f u -
      (3 * C) * log D ^ (-(1 / 3 : ℝ))) ≤
    V + -LeanLab.AlmostPrimeSums.RosserRecursion759.allStopping535 s false D z
  linarith only [h, hh]

private theorem mertensConst_nn_f :
    0 ≤ Real.log 4 + 6 + LeanLab.BS2022GRH.PortedMertens.Mertens.E₁ := by
  have h1 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h2 : (0 : ℝ) ≤ LeanLab.BS2022GRH.PortedMertens.Mertens.E₁ :=
    tsum_nonneg LeanLab.BS2022GRH.PortedMertens.Mertens.E₁.summand_nonneg
  linarith


private theorem primeBlock_le_f {X Y : ℕ} (hX : 2 ≤ X) (hXY : X ≤ Y) :
    (∑ p ∈ (Finset.Ioc X Y).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
      ≤ Real.log (Real.log (Y : ℝ) / Real.log (X : ℝ)) +
        (Real.log 4 + 6 + LeanLab.BS2022GRH.PortedMertens.Mertens.E₁) / Real.log (X : ℝ) +
        (Real.log 4 + 6 + LeanLab.BS2022GRH.PortedMertens.Mertens.E₁) / Real.log (X : ℝ) := by
  set C : ℝ := Real.log 4 + 6 + LeanLab.BS2022GRH.PortedMertens.Mertens.E₁ with hC
  have hCre : 0 ≤ C := by rw [hC]; exact mertensConst_nn_f
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hlogY : 0 < Real.log (Y : ℝ) :=
    Real.log_pos (by linarith [show (2 : ℝ) ≤ (Y : ℝ) by exact_mod_cast (le_trans hX hXY)])
  have hE : ∀ z : ℕ, 2 ≤ z →
      |LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (z : ℝ)| ≤ C / Real.log (z : ℝ) := by
    intro z hz
    rw [hC]
    exact LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p.abs_le (by exact_mod_cast hz)
  have hSY : (∑ p ∈ (Finset.Ioc 0 Y).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
      = Real.log (Real.log (Y : ℝ)) + LeanLab.BS2022GRH.PortedMertens.Mertens.M +
        LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (Y : ℝ) := by
    unfold LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p
    rw [Nat.floor_natCast]
    ring
  have hSX : (∑ p ∈ (Finset.Ioc 0 X).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
      = Real.log (Real.log (X : ℝ)) + LeanLab.BS2022GRH.PortedMertens.Mertens.M +
        LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (X : ℝ) := by
    unfold LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p
    rw [Nat.floor_natCast]
    ring
  have hun : (Finset.Ioc 0 Y).filter Nat.Prime
      = (Finset.Ioc 0 X).filter Nat.Prime ∪ (Finset.Ioc X Y).filter Nat.Prime := by
    rw [← Finset.filter_union, Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le X) hXY]
  have hdisj : Disjoint ((Finset.Ioc 0 X).filter Nat.Prime)
      ((Finset.Ioc X Y).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_filter, Finset.mem_Ioc] at ha hb
    omega
  have hsplit : (∑ p ∈ (Finset.Ioc X Y).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
      = Real.log (Real.log (Y : ℝ)) - Real.log (Real.log (X : ℝ)) +
        (LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (Y : ℝ) -
          LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (X : ℝ)) := by
    rw [hun, Finset.sum_union hdisj] at hSY
    linarith [hSY, hSX]
  have hlogdiv : Real.log (Real.log (Y : ℝ)) - Real.log (Real.log (X : ℝ))
      = Real.log (Real.log (Y : ℝ) / Real.log (X : ℝ)) := by
    rw [Real.log_div hlogY.ne' hlogX.ne']
  have hEY : LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (Y : ℝ) ≤ C / Real.log (Y : ℝ) :=
    (abs_le.mp (hE Y (le_trans hX hXY))).2
  have hEX : -(C / Real.log (X : ℝ)) ≤ LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (X : ℝ) :=
    (abs_le.mp (hE X hX)).1
  have hCY : C / Real.log (Y : ℝ) ≤ C / Real.log (X : ℝ) :=
    div_le_div_of_nonneg_left hCre hlogX
      (Real.log_le_log (by linarith) (by exact_mod_cast hXY))
  have hstep1 : LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (Y : ℝ) -
      LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (X : ℝ)
      ≤ C / Real.log (Y : ℝ) + C / Real.log (X : ℝ) := by linarith [hEY, hEX]
  have hstep2 : C / Real.log (Y : ℝ) + C / Real.log (X : ℝ)
      ≤ C / Real.log (X : ℝ) + C / Real.log (X : ℝ) := by linarith [hCY]
  rw [hsplit, hlogdiv, hC]
  linarith [hstep1, hstep2]


private theorem lowerDensity_nonneg_S120 {N : ℕ} :
    0 ≤ (∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), (1 - 1 / ((p : ℝ) - 1))) := by
  refine Finset.prod_nonneg (fun p hp => ?_)
  have hp2 : 2 ≤ p := (Wu41.mem_PS.mp hp).1.two_le
  have hp1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by
    have h : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hle : 1 / ((p : ℝ) - 1) ≤ 1 := by
    rw [div_le_iff₀ hpos]
    linarith
  linarith


private theorem local_factor_split_f {p : ℝ} (hp : 3 ≤ p) :
    (1 - 1 / (p - 1))⁻¹ = (1 - 1 / p)⁻¹ * (1 + 1 / (p * (p - 2))) := by
  have h1 : p - 1 ≠ 0 := by intro h; linarith
  have h2 : p - 2 ≠ 0 := by intro h; linarith
  have h0 : p ≠ 0 := by intro h; linarith
  have h3 : 1 - 1 / (p - 1) = (p - 2) / (p - 1) := by field_simp; ring
  have h4 : 1 - 1 / p = (p - 1) / p := by field_simp
  rw [h3, h4, inv_div, inv_div]
  field_simp
  ring

private theorem extra_factor_tail_f :
    ∀ (S : Finset ℕ) (w : ℝ), 2 ≤ w →
      (∀ p ∈ S, p.Prime ∧ 2 < p ∧ w ≤ (p : ℝ)) →
      ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤ 1 + 6 / log w := by
  intro S w hw hS
  set a : ℕ := max 3 ⌈w⌉₊ with ha
  have ha3 : 3 ≤ a := le_max_left _ _
  have hwa : w ≤ (a : ℝ) := le_trans (Nat.le_ceil w) (by exact_mod_cast le_max_right _ _)
  set b : ℕ := S.sup id + 1 with hb
  have hsub : S ⊆ Finset.image (fun i => a + i) (range b) := by
    intro p hp
    obtain ⟨hpp, h2p, hwp⟩ := hS p hp
    have hap : a ≤ p := by
      apply max_le (by omega)
      exact Nat.ceil_le.mpr hwp
    have hpb : p ≤ S.sup id := Finset.le_sup (f := id) hp
    simp only [Finset.mem_image, Finset.mem_range]
    exact ⟨p - a, by omega, by omega⟩
  set g : ℕ → ℝ := fun n => 1 / ((n : ℝ) - 2) with hg
  have hterm : ∀ n : ℕ, 3 ≤ n → 1 / ((n : ℝ) * ((n : ℝ) - 2)) ≤ g n - g (n + 1) := by
    intro n hn
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [hg]; push_cast
    have h1 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    have h2 : (0 : ℝ) < (n : ℝ) + 1 - 2 := by linarith
    rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hnn : ∀ p ∈ S, 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 2)) := by
    intro p hp
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
    have : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    positivity
  set T := ∑ p ∈ S, 1 / ((p : ℝ) * ((p : ℝ) - 2)) with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg hnn
  have hTle : T ≤ g a := by
    have e1 : T ≤ ∑ n ∈ Finset.image (fun i => a + i) (range b), 1 / ((n : ℝ) * ((n : ℝ) - 2)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro n hn _
      simp only [Finset.mem_image, Finset.mem_range] at hn
      obtain ⟨i, _, rfl⟩ := hn
      have h3 : (3 : ℝ) ≤ ((a + i : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ a + i)
      have : (0 : ℝ) < ((a + i : ℕ) : ℝ) - 2 := by linarith
      positivity
    rw [Finset.sum_image (fun x _ y _ h => by simpa using h)] at e1
    have e2 : ∑ i ∈ range b, 1 / (((a + i : ℕ) : ℝ) * (((a + i : ℕ) : ℝ) - 2)) ≤
        ∑ i ∈ range b, (g (a + i) - g (a + (i + 1))) :=
      Finset.sum_le_sum fun i _ => by
        have := hterm (a + i) (by omega); simpa [add_assoc] using this
    rw [Finset.sum_range_sub' (fun i => g (a + i))] at e2
    have hgpos : 0 ≤ g (a + b) := by
      simp only [hg]
      have : (3 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ a + b)
      apply div_nonneg zero_le_one; linarith
    simp only [add_zero] at e2
    linarith
  have ha' : (3 : ℝ) ≤ a := by exact_mod_cast ha3
  have hga1 : g a ≤ 1 := by
    simp only [hg]; rw [div_le_one (by linarith)]; linarith
  have hga3 : g a ≤ 3 / w := by
    simp only [hg]
    have hw0 : 0 < w := by linarith
    rw [div_le_div_iff₀ (by linarith) hw0]; nlinarith
  have hlog : 0 < log w := log_pos (by linarith)
  have hlogw : log w ≤ w := le_trans (log_le_sub_one_of_pos (by linarith)) (by linarith)
  have h3w : 3 / w ≤ 3 / log w := div_le_div_of_nonneg_left (by norm_num) hlog hlogw
  have hprod : ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤ exp T := by
    rw [hT, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun p hp => by linarith [hnn p hp])
      (fun p _ => by rw [add_comm]; exact Real.add_one_le_exp _)
  have hexp : exp T ≤ 1 + 2 * T := by
    have h := Real.abs_exp_sub_one_le (x := T) (by rw [abs_of_nonneg hT0]; linarith)
    rw [abs_of_nonneg hT0] at h
    linarith [le_abs_self (exp T - 1)]
  have h2T : 2 * T ≤ 6 / log w := by
    have hT3 : T ≤ 3 / log w := by linarith
    calc 2 * T ≤ 2 * (3 / log w) := by linarith
      _ = 6 / log w := by ring
  linarith


private theorem exp_le_one_add_two_mul_f {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    exp x ≤ 1 + 2 * x := by
  have h := Real.abs_exp_sub_one_le (abs_le.mpr ⟨by linarith, h1⟩)
  rw [abs_of_nonneg h0] at h
  linarith [le_abs_self (exp x - 1)]

private theorem neg_log_one_sub_le_f {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    -log (1 - x) ≤ x + 2 * x ^ 2 := by
  have hpos : (0 : ℝ) < 1 - x := by linarith
  have h1' : -log (1 - x) = log (1 / (1 - x)) := by
    rw [log_div (one_ne_zero : (1:ℝ) ≠ 0) hpos.ne', log_one, zero_sub]
  have h2 : log (1 / (1 - x)) ≤ x / (1 - x) := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 / (1 - x) by positivity)
    have h3 : 1 / (1 - x) - 1 = x / (1 - x) := by field_simp; ring
    linarith
  have h4 : x / (1 - x) ≤ x + 2 * x ^ 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith
  linarith [h1', h2]


set_option maxHeartbeats 800000 in
/- The log-ratio estimate behind the Mertens block bound. -/

private theorem log_ratio_le_f {X Y L L' : ℝ} (hX2 : 2 ≤ X) (hY3 : 3 ≤ Y)
    (hlogX1 : Real.log 2 ≤ Real.log X) (hlogX2 : L - 2 / L ≤ Real.log X)
    (hlogY : Real.log Y ≤ L' + Real.log 2) (hL : Real.log 2 ≤ L) (hLL' : L < L') :
    Real.log (Real.log Y / Real.log X) ≤ Real.log (L' / L) + 8 / L := by
  have hL0 : 0 < L := lt_of_lt_of_le (log_pos (by norm_num)) hL
  have hL'0 : 0 < L' := by linarith
  have hlogX : 0 < Real.log X := lt_of_lt_of_le (log_pos (by norm_num)) hlogX1
  have hlogY : 0 < Real.log Y :=
    lt_of_lt_of_le (log_pos (by norm_num : (1:ℝ) < 3)) (Real.log_le_log (by norm_num) hY3)
  have hlog2lt : Real.log 2 < 6931471808 / 10000000000 := by
    have h := Real.log_two_lt_d9
    rw [show (6931471808 / 10000000000 : ℝ) = 0.6931471808 by norm_num]; exact h
  have hlog2gt : 6931471803 / 10000000000 < Real.log 2 := by
    have h := Real.log_two_gt_d9
    rw [show (6931471803 / 10000000000 : ℝ) = 0.6931471803 by norm_num]; exact h
  have hmain : Real.log Y / Real.log X ≤ (L' / L) * (1 + 8 / L) := by
    rw [div_le_iff₀ hlogX]
    have hcoeff : 0 ≤ (L' / L) * (1 + 8 / L) := by positivity
    rcases le_total L 2 with hcase | hcase
    · -- L ≤ 2: log X ≥ log 2
      have hR : (L' / L) * (1 + 8 / L) * Real.log 2 ≤ (L' / L) * (1 + 8 / L) * Real.log X :=
        mul_le_mul_of_nonneg_left hlogX1 hcoeff
      have hgoal : Real.log Y ≤ (L' / L) * (1 + 8 / L) * Real.log 2 := by
        have hcalc : (L' / L) * (1 + 8 / L) * Real.log 2 =
            L' * (L + 8) * Real.log 2 / L ^ 2 := by field_simp
        rw [hcalc, le_div_iff₀ (by positivity : (0:ℝ) < L ^ 2)]
        have h2 : (L' + Real.log 2) * L ^ 2 ≤ L' * (L + 8) * Real.log 2 := by
          have e1 : L ^ 2 * L' ≤ 2 * L * L' := by
            have hsq : L ^ 2 ≤ 2 * L := by nlinarith
            exact mul_le_mul_of_nonneg_right hsq (by linarith)
          have e2 : L ^ 2 * Real.log 2 ≤ L * L' * Real.log 2 := by
            have h1 : L ^ 2 ≤ L * L' := by nlinarith
            exact mul_le_mul_of_nonneg_right h1 (by linarith [hlog2gt])
          have e3 : 2 * L * L' + L * L' * Real.log 2 ≤ L' * (L + 8) * Real.log 2 := by
            have hLle : L ≤ 4 * Real.log 2 := by linarith [hlog2gt]
            nlinarith
          nlinarith
        nlinarith
      exact le_trans hgoal hR
    · -- 2 ≤ L: log X ≥ L - 2/L
      have hpos : 0 < L - 2 / L := by
        rw [sub_pos, div_lt_iff₀ hL0]; nlinarith
      have hR : (L' / L) * (1 + 8 / L) * (L - 2 / L) ≤ (L' / L) * (1 + 8 / L) * Real.log X :=
        mul_le_mul_of_nonneg_left hlogX2 hcoeff
      have hgoal : Real.log Y ≤ (L' / L) * (1 + 8 / L) * (L - 2 / L) := by
        have hcalc : (L' / L) * (1 + 8 / L) * (L - 2 / L) =
            L' * (1 + 8 / L - 2 / L ^ 2 - 16 / L ^ 3) := by field_simp; ring
        rw [hcalc]
        have e1 : 2 / L ≤ 1 := (div_le_one hL0).mpr hcase
        have e2 : 16 / L ^ 2 ≤ 4 := by
          rw [div_le_iff₀ (by positivity : (0:ℝ) < L ^ 2)]; nlinarith
        have h3 : Real.log 2 ≤ 8 - 2 / L - 16 / L ^ 2 := by linarith [hlog2lt, e1, e2]
        have hEq : L * (8 / L - 2 / L ^ 2 - 16 / L ^ 3) = 8 - 2 / L - 16 / L ^ 2 := by
          field_simp
        have hfactor : 0 ≤ 8 / L - 2 / L ^ 2 - 16 / L ^ 3 := by
          have : L * (8 / L - 2 / L ^ 2 - 16 / L ^ 3) ≥ Real.log 2 := by rw [hEq]; exact h3
          nlinarith [hL0, hlog2gt]
        have h2 : L' + Real.log 2 ≤ L' * (1 + 8 / L - 2 / L ^ 2 - 16 / L ^ 3) := by
          have h4 : Real.log 2 ≤ L' * (8 / L - 2 / L ^ 2 - 16 / L ^ 3) := by
            have : L' * (8 / L - 2 / L ^ 2 - 16 / L ^ 3) ≥ L * (8 / L - 2 / L ^ 2 - 16 / L ^ 3) :=
              mul_le_mul_of_nonneg_right (le_of_lt hLL') hfactor
            linarith [h3, hEq]
          nlinarith
        nlinarith
      exact le_trans hgoal hR
  have h1 : Real.log (Real.log Y / Real.log X) ≤ Real.log ((L' / L) * (1 + 8 / L)) :=
    Real.log_le_log (by positivity) hmain
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div hL'0.ne' hL0.ne'] at h1
  rw [Real.log_div hL'0.ne' hL0.ne']
  have h2 : Real.log (1 + 8 / L) ≤ 8 / L := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + 8 / L by positivity)
    linarith
  linarith


private theorem one_le_prod_f {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => by linarith [hf i (Finset.mem_insert_of_mem hi)])
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have ha' : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    nlinarith

private theorem one_add_sum_le_prod_f {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) : 1 + ∑ i ∈ s, g i ≤ ∏ i ∈ s, (1 + g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h1 : 0 ≤ ∏ i ∈ s, (1 + g i) :=
      Finset.prod_nonneg (fun i hi => by linarith [hg i (Finset.mem_insert_of_mem hi)])
    have h2 : 1 ≤ ∏ i ∈ s, (1 + g i) := one_le_prod_f s (fun i => 1 + g i)
      (fun i hi => by linarith [hg i (Finset.mem_insert_of_mem hi)])
    have h3 : 0 ≤ g a := hg a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    nlinarith


set_option maxHeartbeats 1000000 in
/- Mertens block bound: product over primes in a block, explicit `K`. -/

private theorem mertens_block_inv_f :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Finset ℕ) (w w' : ℝ), 2 ≤ w → w < w' →
      (∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < w') →
      ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ≤ log w' / log w * (1 + K / log w) := by
  set C : ℝ := Real.log 4 + 6 + LeanLab.BS2022GRH.PortedMertens.Mertens.E₁ with hC
  have hCnn : 0 ≤ C := mertensConst_nn_f
  have hC10 : C ≤ 10 := by
    rw [hC]
    have hE : LeanLab.BS2022GRH.PortedMertens.Mertens.E₁ ≤ (5 * Real.log 2 + 3) / 4 :=
      LeanLab.BS2022GRH.PortedMertens.Mertens.E₁.le
    have hl2 : Real.log 2 < 6931471808 / 10000000000 := by
      have h := Real.log_two_lt_d9
      rw [show (6931471808 / 10000000000 : ℝ) = 0.6931471808 by norm_num]; exact h
    have hl1 : Real.log 2 < 1 := by linarith
    have hl4 : Real.log 4 < 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      linarith
    linarith
  set K4 : ℝ := 32 + 4 * C with hK4
  have hK4nn : 0 ≤ K4 := by rw [hK4]; linarith
  set C6 : ℝ := Real.exp (K4 / Real.log 2) with hC6
  have hC6pos : 0 < C6 := by rw [hC6]; exact Real.exp_pos _
  refine ⟨(C6 + 2) * K4, mul_nonneg (by linarith [hC6pos]) hK4nn, fun S w w' hw hww' hS => ?_⟩
  have hw0 : 0 < w := by linarith
  have hL : 0 < log w := log_pos (by linarith)
  have hL' : 0 < log w' := log_pos (by linarith)
  have hceilw : ⌈w⌉₊ ≤ ⌈w'⌉₊ := Nat.ceil_le_ceil (le_of_lt hww')
  have hY3 : 3 ≤ ⌈w'⌉₊ := by
    have h1 : (2 : ℝ) < (⌈w'⌉₊ : ℝ) := lt_of_lt_of_le (by linarith : (2:ℝ) < w') (Nat.le_ceil w')
    have h1n : 2 < ⌈w'⌉₊ := by exact_mod_cast h1
    omega
  have hX2 : 2 ≤ max 2 (⌈w⌉₊ - 1) := le_max_left _ _
  have hXY : max 2 (⌈w⌉₊ - 1) ≤ ⌈w'⌉₊ := by
    rcases le_total ⌈w⌉₊ 3 with h | h
    · rw [max_eq_left (by omega : ⌈w⌉₊ - 1 ≤ 2)]
      exact le_trans (by norm_num : (2:ℕ) ≤ 3) hY3
    · have hsub1 : ⌈w⌉₊ - 1 ≤ ⌈w'⌉₊ := (by omega : ⌈w⌉₊ - 1 ≤ ⌈w⌉₊).trans hceilw
      calc max 2 (⌈w⌉₊ - 1) = ⌈w⌉₊ - 1 := max_eq_right (by omega : 2 ≤ ⌈w⌉₊ - 1)
        _ ≤ ⌈w'⌉₊ := hsub1
  have hsub : S ⊆ (Finset.Ioc (max 2 (⌈w⌉₊ - 1)) ⌈w'⌉₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpp, hp3, hwp, hpw'⟩ := hS p hp
    have hqp : ⌈w⌉₊ ≤ p := Nat.ceil_le.mpr hwp
    have hpY : p ≤ ⌈w'⌉₊ := by
      have h1 : (p : ℝ) < (⌈w'⌉₊ : ℝ) := lt_of_lt_of_le hpw' (Nat.le_ceil w')
      exact_mod_cast h1.le
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, hpY⟩, hpp⟩
    rcases le_total ⌈w⌉₊ 3 with h | h
    · rw [max_eq_left (by omega : ⌈w⌉₊ - 1 ≤ 2)]; omega
    · rw [max_eq_right (by omega : 2 ≤ ⌈w⌉₊ - 1)]; omega

  have hsum1 : (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ≤
      ∑ p ∈ (Finset.Ioc (max 2 (⌈w⌉₊ - 1)) ⌈w'⌉₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
  have hblock := primeBlock_le_f hX2 hXY
  rw [← hC] at hblock
  have hblock := primeBlock_le_f hX2 hXY
  rw [← hC] at hblock
  have hsum : (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ≤
      Real.log (Real.log (⌈w'⌉₊ : ℝ) / Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ)) +
        C / Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) +
        C / Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) :=
    hsum1.trans hblock
  have hXw : (w - 1 : ℝ) ≤ ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) := by
    have h1 : (w : ℝ) ≤ (⌈w⌉₊ : ℝ) := Nat.le_ceil w
    rcases le_total ⌈w⌉₊ 3 with h | h
    · have hw3 : w ≤ (3 : ℝ) := Nat.ceil_le.mp h
      have hcast : ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) = 2 := by
        rw [max_eq_left (by omega : ⌈w⌉₊ - 1 ≤ 2)]; norm_num
      rw [hcast]; linarith
    · have hcast : ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) = (⌈w⌉₊ : ℝ) - 1 := by
        rw [max_eq_right (by omega : 2 ≤ ⌈w⌉₊ - 1), Nat.cast_sub (by omega : 1 ≤ ⌈w⌉₊), Nat.cast_one]
      rw [hcast]; linarith
  have hYle : (⌈w'⌉₊ : ℝ) ≤ w' + 1 := by
    have h0 : (0 : ℝ) ≤ w' := by linarith
    exact (Nat.ceil_lt_add_one h0).le
  have hlogX_lo1 : Real.log 2 ≤ Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hX2)
  set X' : ℝ := Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) with hX'def
  have hlogX_lo2 : log w - 2 / log w ≤ X' := by
    rw [hX'def]
    have h1 : Real.log (w - 1) ≤ Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) hXw
    have h4 : Real.log (w - 1) = log w + Real.log (1 - 1 / w) := by
      have heq : (w - 1 : ℝ) = w * (1 - 1 / w) := by field_simp [hw0.ne']
      have hne2 : (1 : ℝ) - 1 / w ≠ 0 := by
        rw [show (1 : ℝ) - 1 / w = (w - 1) / w by field_simp [hw0.ne']]
        exact div_ne_zero (by linarith) hw0.ne'
      rw [heq, Real.log_mul hw0.ne' hne2]
    have h2 : -2 / w ≤ Real.log (1 - 1 / w) := by
      have hx : 1 / w ≤ 1 / 2 := by rw [div_le_iff₀ hw0]; linarith
      have h := neg_log_one_sub_le_f (x := 1 / w) (by positivity) hx
      rw [show (1 : ℝ) - 1 / w = (w - 1) / w by field_simp] at h
      rw [Real.log_div (show (w - 1 : ℝ) ≠ 0 by linarith) hw0.ne'] at h
      rw [show 2 * (1 / w) ^ 2 = 2 / w ^ 2 by ring] at h
      have h3 : 2 / w ^ 2 ≤ 1 / w :=
        (div_le_div_iff₀ (by positivity : (0:ℝ) < w ^ 2) hw0).mpr (by nlinarith)
      have h7 : 1 / w + 2 / w ^ 2 ≤ 2 / w := by
        have h8 : 1 / w + 2 / w ^ 2 ≤ 1 / w + 1 / w := add_le_add_right h3 (1 / w)
        have h9 : 1 / w + 1 / w = 2 / w := by ring
        rw [h9] at h8; exact h8
      have h6 : -(Real.log (w - 1) - Real.log w) ≤ 2 / w := le_trans h h7
      simp only [div_eq_mul_inv] at h6 h4 ⊢
      linarith [h6, h4]
    have h5 : 2 / w ≤ 2 / log w := by
      rw [div_le_div_iff₀ hw0 hL]
      have h6 : log w ≤ w := le_trans (log_le_sub_one_of_pos hw0) (by linarith)
      linarith
    simp only [div_eq_mul_inv] at h1 h2 h4 h5 ⊢
    linarith [h1, h2, h4, h5]
  have hlogY : Real.log (⌈w'⌉₊ : ℝ) ≤ log w' + Real.log 2 := by
    calc Real.log (⌈w'⌉₊ : ℝ) ≤ Real.log (w' + 1) := Real.log_le_log (by positivity) hYle
      _ ≤ Real.log (2 * w') := Real.log_le_log (by linarith) (by linarith)
      _ = log w' + Real.log 2 := by rw [Real.log_mul (by norm_num) (by linarith), add_comm]
  have hratio := log_ratio_le_f (X := ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ)) (Y := (⌈w'⌉₊ : ℝ))
    (L := log w) (L' := log w')
    (by exact_mod_cast hX2) (by exact_mod_cast hY3) hlogX_lo1 hlogX_lo2 hlogY
    (log_le_log (by norm_num) hw) (log_lt_log (by linarith) hww')
  have hlogX_half : log w / 2 ≤ X' := by
    rw [hX'def]
    have hA : Real.log (w - 1) ≤ Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) hXw
    have hB : log w - Real.log 2 ≤ Real.log (w - 1) := by
      have h0 : Real.log (w / 2) ≤ Real.log (w - 1) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_div hw0.ne' (by norm_num)] at h0
      linarith
    rcases le_total (log w) (2 * Real.log 2) with h | h
    · have hC : Real.log 2 ≤ Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hX2)
      linarith
    · linarith
  have hC1 : C / X' ≤ 2 * C / log w := by
    have h := div_le_div_of_nonneg_left hCnn (by positivity : (0:ℝ) < log w / 2) hlogX_half
    have h2 : C / (log w / 2) = 2 * C / log w := by ring
    rw [h2] at h; exact h
  have hsum2 : (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ≤ Real.log (log w' / log w) + (8 + 4 * C) / log w := by
    have h8 : Real.log (Real.log (⌈w'⌉₊ : ℝ) / X') ≤ Real.log (log w' / log w) + 8 / log w := hratio
    have h9 : 2 * C / log w + 2 * C / log w = 4 * C / log w := by ring
    have hstep : Real.log (Real.log (⌈w'⌉₊ : ℝ) / X') + C / X' + C / X' ≤
        Real.log (log w' / log w) + (8 + 4 * C) / log w := by
      rw [add_div]
      simp only [div_eq_mul_inv] at h8 hC1 h9 ⊢
      linarith [h8, hC1, h9]
    exact hsum.trans hstep
  have hT : (∑ p ∈ S, 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤ 6 / log w := by
    have hprod := extra_factor_tail_f S w hw
      (fun p hp => ⟨(hS p hp).1, by have h3 := (hS p hp).2.1; omega, (hS p hp).2.2.1⟩)
    have hbern := one_add_sum_le_prod_f S (fun p => 1 / ((p : ℝ) * ((p : ℝ) - 2)))
      (fun p hp => by
        have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
        apply div_nonneg zero_le_one
        nlinarith)
    have hlogw : log w ≤ w := le_trans (log_le_sub_one_of_pos hw0) (by linarith)
    linarith
  have hsumsq : (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 12 / log w := by
    have hle : ∀ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 / ((p : ℝ) * ((p : ℝ) - 2)) := by
      intro p hp
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
      rw [div_le_div_iff₀ (by nlinarith [h3]) (by nlinarith [h3])]
      nlinarith
    calc (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ≤ ∑ p ∈ S, 2 / ((p : ℝ) * ((p : ℝ) - 2)) :=
          Finset.sum_le_sum hle
      _ = 2 * (∑ p ∈ S, 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun p _ => by ring)
      _ ≤ 12 / log w := by
          simp only [div_eq_mul_inv] at hT ⊢
          linarith
  have hfin : (8 + 4 * C) / log w + 2 * (12 / log w) ≤ K4 / log w := by
    have h24 : 2 * (12 / log w) = 24 / log w := by ring
    rw [h24, ← add_div, hK4]
    have hEq : (8 + 4 * C) + 24 = 32 + 4 * C := by ring
    rw [hEq]
  have hlogprod : Real.log (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) ≤
      Real.log (log w' / log w) + K4 / log w := by
    have hne : ∀ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ≠ 0 := by
      intro p hp
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
      exact inv_ne_zero (by
        intro h
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        field_simp [hp0] at h
        linarith)
    rw [Real.log_prod hne]
    have hterm : ∀ p ∈ S, Real.log ((1 - 1 / (p : ℝ))⁻¹) ≤ 1 / (p : ℝ) + 2 / (p : ℝ) ^ 2 := by
      intro p hp
      rw [Real.log_inv]
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
      have hx : 1 / (p : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by linarith [h3])]
        linarith
      have h := neg_log_one_sub_le_f (x := 1 / (p : ℝ))
        (div_nonneg zero_le_one (by linarith [h3])) hx
      have h3' : 2 * (1 / (p : ℝ)) ^ 2 = 2 / (p : ℝ) ^ 2 := by ring
      rw [h3'] at h
      exact h
    have h1 := mul_le_mul_of_nonneg_left hsumsq (by norm_num : (0:ℝ) ≤ 2)
    calc (∑ p ∈ S, Real.log ((1 - 1 / (p : ℝ))⁻¹))
        ≤ ∑ p ∈ S, (1 / (p : ℝ) + 2 / (p : ℝ) ^ 2) := Finset.sum_le_sum hterm
      _ = (∑ p ∈ S, 1 / (p : ℝ)) + 2 * (∑ p ∈ S, 1 / (p : ℝ) ^ 2) := by
          rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun p _ => by ring)
      _ ≤ (Real.log (log w' / log w) + (8 + 4 * C) / log w) + 2 * (12 / log w) := by
          simp only [div_eq_mul_inv] at hsum2 h1 ⊢
          linarith [hsum2, h1]
      _ ≤ Real.log (log w' / log w) + K4 / log w := by
          simp only [div_eq_mul_inv] at hfin ⊢
          linarith [hfin]
  have hpos' : ∀ p ∈ S, (0 : ℝ) < (1 - 1 / (p : ℝ))⁻¹ := by
    intro p hp
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
    have hp0 : (0 : ℝ) < p := by linarith
    rw [inv_pos, sub_pos, div_lt_one hp0]
    linarith
  have hprodpos : 0 < ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ := Finset.prod_pos hpos'
  have hld : Real.log (log w' / log w) = Real.log (log w') - Real.log (log w) :=
    Real.log_div hL'.ne' hL.ne'
  have hprod_le : ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ≤ (log w' / log w) * Real.exp (K4 / log w) := by
    have h1 : ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ =
        Real.exp (Real.log (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹)) := (Real.exp_log hprodpos).symm
    rw [h1, ← Real.exp_log (div_pos hL' hL), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    exact hlogprod
  rcases le_total K4 (log w) with hcase | hcase
  · have hexp : Real.exp (K4 / log w) ≤ 1 + 2 * (K4 / log w) :=
      exp_le_one_add_two_mul_f (div_nonneg hK4nn hL.le) ((div_le_one hL).mpr hcase)
    have hgoal : (log w' / log w) * Real.exp (K4 / log w) ≤
        (log w' / log w) * (1 + ((C6 + 2) * K4) / log w) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hK : 2 * (K4 / log w) ≤ ((C6 + 2) * K4) / log w := by
        rw [show 2 * (K4 / log w) = (2 * K4) / log w by ring, div_le_div_iff₀ hL hL]
        have h0 : 0 ≤ K4 * log w := mul_nonneg hK4nn hL.le
        nlinarith [hC6pos, h0]
      linarith [hexp, hK]
    exact hprod_le.trans hgoal
  · have hlog2gt : 6931471803 / 10000000000 < Real.log 2 := by
      have h := Real.log_two_gt_d9
      rw [show (6931471803 / 10000000000 : ℝ) = 0.6931471803 by norm_num]; exact h
    have hC6' : Real.exp (K4 / log w) ≤ C6 := by
      rw [hC6]
      apply Real.exp_le_exp.mpr
      rw [div_le_div_iff₀ hL (log_pos (by norm_num))]
      have hlog2w : Real.log 2 ≤ log w := log_le_log (by norm_num) hw
      nlinarith [hK4nn, hlog2w]
    have hgoal : (log w' / log w) * Real.exp (K4 / log w) ≤
        (log w' / log w) * (1 + ((C6 + 2) * K4) / log w) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hK : C6 ≤ 1 + ((C6 + 2) * K4) / log w := by
        have h1 : C6 * log w ≤ (C6 + 2) * K4 := by
          have h0 : 0 ≤ C6 * (K4 - log w) := mul_nonneg hC6pos.le (by linarith)
          nlinarith
        have h2 : C6 ≤ ((C6 + 2) * K4) / log w := (le_div_iff₀ hL).mpr h1
        linarith
      linarith [hC6', hK]
    exact hprod_le.trans hgoal


set_option maxHeartbeats 800000 in
/- The totient-weighted LinearDensity product bound, combining the block bound and the
convergent tail. -/


private theorem linearDensity_prod_f :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Finset ℕ) (w w' : ℝ), 2 ≤ w → w < w' →
      (∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < w') →
      ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤ log w' / log w * (1 + K / log w) := by
  obtain ⟨K1, hK1, hM⟩ := mertens_block_inv_f
  refine ⟨K1 + 6 + K1 * 6 / log 2, by positivity, fun S w w' hw hww' hS => ?_⟩
  have hL : 0 < log w := log_pos (by linarith)
  have hL' : 0 < log w' := log_pos (by linarith)
  have hsplit : ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ =
      (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) * ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp =>
      local_factor_split_f (by exact_mod_cast (hS p hp).2.1))
  have hA := hM S w w' hw hww'
    (fun p hp => ⟨(hS p hp).1, (hS p hp).2.1, (hS p hp).2.2.1, (hS p hp).2.2.2⟩)
  have hB := extra_factor_tail_f S w hw
    (fun p hp => ⟨(hS p hp).1, by have h3 := (hS p hp).2.1; omega, (hS p hp).2.2.1⟩)
  have hBnn : 0 ≤ ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
    refine Finset.prod_nonneg (fun p hp => ?_)
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
    have : 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 2)) := by
      apply div_nonneg zero_le_one; nlinarith
    linarith
  have hR1 : 0 ≤ log w' / log w * (1 + K1 / log w) := by positivity
  rw [hsplit]
  calc (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) * ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))
      ≤ (log w' / log w * (1 + K1 / log w)) * (1 + 6 / log w) :=
        mul_le_mul hA hB hBnn hR1
    _ ≤ log w' / log w * (1 + (K1 + 6 + K1 * 6 / log 2) / log w) := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hq : K1 * 6 / log w / log w ≤ K1 * 6 / log 2 / log w := by
          apply div_le_div_of_nonneg_right _ hL.le
          exact div_le_div_of_nonneg_left (by positivity) (log_pos (by norm_num))
            (log_le_log (by norm_num) hw)
        have e1 : (1 + K1 / log w) * (1 + 6 / log w) =
            1 + (K1 + 6) / log w + K1 * 6 / log w / log w := by
          field_simp; ring
        have e2 : 1 + (K1 + 6 + K1 * 6 / log 2) / log w =
            1 + (K1 + 6) / log w + K1 * 6 / log 2 / log w := by
          field_simp; ring
        rw [e1, e2]; linarith


private theorem PS_squarefree_f (N : ℕ) (z : ℝ) :
    Squarefree (∏ p ∈ Wu41.PS N 0 z, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (Wu41.mem_PS.mp hp).1 (Wu41.mem_PS.mp hq).1).mpr hpq)
  · intro p hp
    exact (Wu41.mem_PS.mp hp).1.squarefree

private theorem PS_primeFactors_f (N : ℕ) (z : ℝ) :
    (∏ p ∈ Wu41.PS N 0 z, p).primeFactors = Wu41.PS N 0 z :=
  Nat.primeFactors_prod (fun p hp => (Wu41.mem_PS.mp hp).1)

private theorem PS_primeFactors_ge_three_f (N : ℕ) (z : ℝ) (hN : Even N) {p : ℕ}
    (hp : p ∈ (∏ p ∈ Wu41.PS N 0 z, p).primeFactors) : 3 ≤ p := by
  rw [PS_primeFactors_f] at hp
  have hcop := (Wu41.mem_PS.mp hp).2.2.2
  have hpP := (Wu41.mem_PS.mp hp).1
  by_contra hlt
  have hp2 : 2 ≤ p := hpP.two_le
  have h2 : p = 2 := by omega
  subst h2
  exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop (even_iff_two_dvd.mp hN)

private theorem sieve_instance_f (N : ℕ) (z : ℝ) (hN : Even N) :
    ∃ s : BoundingSieve,
      s.prodPrimes = ∏ p ∈ Wu41.PS N 0 z, p ∧
      s.totalMass = (Nat.primeCounting N : ℝ) ∧
      (∀ p ∈ s.prodPrimes.primeFactors, s.nu p = 1 / ((p : ℝ) - 1)) ∧
      (∀ d ∈ s.prodPrimes.divisors, s.nu d = 1 / (d.totient : ℝ)) ∧
      (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) =
        ∏ p ∈ Wu41.PS N 0 z, (1 - 1 / ((p : ℝ) - 1)) := by
  classical
  set P : ℕ := ∏ p ∈ Wu41.PS N 0 z, p with hP
  have hsq : Squarefree P := by rw [hP]; exact PS_squarefree_f N z
  have hpf : P.primeFactors = Wu41.PS N 0 z := by rw [hP]; exact PS_primeFactors_f N z
  let nu : ArithmeticFunction ℝ := ⟨fun d => 1 / (d.totient : ℝ), by simp⟩
  have hnu : ∀ d, nu d = 1 / (d.totient : ℝ) := fun d => rfl
  have hnu_mult : nu.IsMultiplicative := by
    refine ⟨by simp [nu], fun {m n} hmn => ?_⟩
    rw [hnu, hnu, hnu, Nat.totient_mul hmn]
    push_cast
    rw [one_div_mul_one_div]
  have hmemP : ∀ p : ℕ, p.Prime → p ∣ P → p ∈ Wu41.PS N 0 z := by
    intro p hp hd
    rw [← hpf]
    exact Nat.mem_primeFactors.mpr ⟨hp, hd, hsq.ne_zero⟩
  refine ⟨BoundingSieve.mk (primeSequence N) P hsq (fun _ => 1) (fun _ => zero_le_one)
    (Nat.primeCounting N : ℝ) nu hnu_mult ?_ ?_, rfl, rfl, ?_, ?_, ?_⟩
  · intro p hp hpd
    have hp3 : 3 ≤ p := PS_primeFactors_ge_three_f N z hN
      (Nat.mem_primeFactors.mpr ⟨hp, hpd, hsq.ne_zero⟩)
    rw [hnu, Nat.totient_prime hp]
    have h1 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
    positivity
  · intro p hp hpd
    have hp3 : 3 ≤ p := PS_primeFactors_ge_three_f N z hN
      (Nat.mem_primeFactors.mpr ⟨hp, hpd, hsq.ne_zero⟩)
    rw [hnu, Nat.totient_prime hp]
    have h2 : (2 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ p - 1)
    rw [div_lt_one (by linarith)]
    linarith
  · intro p hp
    have hpp : p.Prime := by
      have : p ∈ P.primeFactors := hp
      rw [hpf] at this
      exact (Wu41.mem_PS.mp this).1
    show nu p = 1 / ((p : ℝ) - 1)
    rw [hnu, Nat.totient_prime hpp, Nat.cast_sub hpp.one_lt.le, Nat.cast_one]
  · intro d _
    show nu d = 1 / (d.totient : ℝ)
    rw [hnu]
  · show (∏ p ∈ P.primeFactors, (1 - nu p)) = ∏ p ∈ Wu41.PS N 0 z, (1 - 1 / ((p : ℝ) - 1))
    rw [hpf]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hpp := (Wu41.mem_PS.mp hp).1
    rw [hnu, Nat.totient_prime hpp, Nat.cast_sub hpp.one_lt.le, Nat.cast_one]


private theorem sifted_coprime_primorial_f {N : ℕ} {n : ℕ} {z : ℝ}
    (hz : 0 < z) (h : Wu41.Sifted N z n) :
    Nat.gcd n (∏ p ∈ Wu41.PS N 0 z, p) = 1 := by
  by_contra hne
  obtain ⟨q, hqprime, hqdvd⟩ := Nat.exists_prime_and_dvd hne
  have hqP : q ∣ ∏ p ∈ Wu41.PS N 0 z, p := Nat.dvd_trans hqdvd (Nat.gcd_dvd_right _ _)
  obtain ⟨r, hrPS, hqr⟩ := (Prime.dvd_finsetProd_iff hqprime.prime (fun p => p)).mp hqP
  have hqeq : q = r := (Nat.prime_dvd_prime_iff_eq hqprime (Wu41.mem_PS.mp hrPS).1).mp hqr
  have hqPS : q ∈ Wu41.PS N 0 z := by rw [hqeq]; exact hrPS
  have hr := Wu41.mem_PS.mp hqPS
  have hqn : ¬ q ∣ n := h q hqprime hr.2.2.1 ((Nat.Prime.coprime_iff_not_dvd hqprime).mp hr.2.2.2)
  exact hqn (Nat.dvd_trans hqdvd (Nat.gcd_dvd_left _ _))

private theorem rosserWeight_eq_zero_of_big_f {P : ℕ} {D z : ℝ} (hD : 1 < D) (hzD : z ≤ D)
    (hP : ∀ p ∈ P.primeFactors, (p : ℝ) < z) (hP0 : P ≠ 0) {r : ℕ} (hrP : r ∣ P) (hr : D < (r : ℝ)) :
    LeanLab.AlmostPrimeSums.Decomp1527b.rosserWeight D false r = 0 := by
  by_contra hw
  rcases LeanLab.AlmostPrimeSums.Decomp1527b.rosserWeight_support D hD false r hw with hlt | hprime
  · linarith
  · have hrp : r ∈ P.primeFactors := Nat.mem_primeFactors.mpr ⟨hprime, hrP, hP0⟩
    have := hP r hrp
    linarith

private theorem rosser_sum_filter_eq_f {P Q : ℕ} {D z : ℝ} (hD : 1 < D) (hzD : z ≤ D)
    (hQD : D < (Q : ℝ) + 1) (hP : ∀ p ∈ P.primeFactors, (p : ℝ) < z) (hP0 : P ≠ 0) (n : ℕ) :
    ∑ r ∈ ((Finset.Icc 1 Q).filter (fun r => r ∣ P)).filter (fun r => r ∣ n),
        LeanLab.AlmostPrimeSums.Decomp1527b.rosserWeight D false r
    = ∑ d ∈ (Nat.gcd n P).divisors,
        LeanLab.AlmostPrimeSums.Decomp1527b.rosserWeight D false d := by
  set w := LeanLab.AlmostPrimeSums.Decomp1527b.rosserWeight D false with hw
  have hset : ((Finset.Icc 1 Q).filter (fun r => r ∣ P)).filter (fun r => r ∣ n)
      = (Nat.gcd n P).divisors.filter (fun r => r ≤ Q) := by
    ext r
    have hgcd0 : Nat.gcd n P ≠ 0 := by
      intro h
      rw [Nat.gcd_eq_zero_iff] at h
      exact hP0 h.2
    constructor
    · intro hr
      rcases Finset.mem_filter.mp hr with ⟨hr1, hrn⟩
      rcases Finset.mem_filter.mp hr1 with ⟨hIcc, hrP⟩
      rcases Finset.mem_Icc.mp hIcc with ⟨h1, hQ⟩
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hrn hrP, hgcd0⟩, hQ⟩
    · intro hr
      rcases Finset.mem_filter.mp hr with ⟨hd, hQ⟩
      rcases Nat.mem_divisors.mp hd with ⟨hdvd, -⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, hQ⟩,
        hdvd.trans (Nat.gcd_dvd_right _ _)⟩, hdvd.trans (Nat.gcd_dvd_left _ _)⟩
      have hr0 : 1 ≤ r := by
        by_contra hle
        have : r = 0 := by omega
        rw [this] at hdvd
        exact hgcd0 (by simpa using hdvd)
      exact hr0
  rw [hset]
  have hzero : ∀ r ∈ (Nat.gcd n P).divisors.filter (fun r => ¬ r ≤ Q),
      w r = 0 := by
    intro r hr
    have hrQ : Q < r := by
      have := (Finset.mem_filter.mp hr).2
      omega
    have hrdvd : r ∣ P := by
      have := (Finset.mem_filter.mp hr).1
      exact (Nat.dvd_of_mem_divisors this).trans (Nat.gcd_dvd_right _ _)
    have hrD : D < (r : ℝ) := by
      have h1 : (Q : ℝ) < r := by exact_mod_cast hrQ
      have h2 : (Q : ℝ) + 1 ≤ r := by exact_mod_cast (by omega : Q + 1 ≤ r)
      linarith
    exact rosserWeight_eq_zero_of_big_f hD hzD hP hP0 hrdvd hrD
  rw [← Finset.sum_filter_add_sum_filter_not (Nat.gcd n P).divisors (fun r => r ≤ Q) w]
  have h2 : ∑ r ∈ (Nat.gcd n P).divisors.filter (fun r => ¬ r ≤ Q), w r = 0 :=
    Finset.sum_eq_zero hzero
  rw [h2, add_zero]


private theorem rpow_neg_third_anti_f {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    b ^ (-(1 / 3 : ℝ)) ≤ a ^ (-(1 / 3 : ℝ)) := by
  rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_neg_eq_inv_rpow]
  apply Real.rpow_le_rpow (inv_nonneg.mpr (le_trans ha.le hab))
    (by rwa [inv_le_inv₀ (lt_of_lt_of_le ha hab) ha])
    (by norm_num)

private theorem rpow_neg_third_le_f {t C δ : ℝ} (ht : 0 < t) (hC : 0 < C) (hδ : 0 < δ)
    (h : (C / δ) ^ 3 ≤ t) : C * t ^ (-(1 / 3 : ℝ)) ≤ δ := by
  have hcd : 0 < C / δ := div_pos hC hδ
  rw [Real.rpow_neg_eq_inv_rpow]
  have h1 : t⁻¹ ^ (1 / 3 : ℝ) ≤ ((C / δ) ^ 3)⁻¹ ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (inv_nonneg.mpr ht.le) (by rwa [inv_le_inv₀ ht (pow_pos hcd 3)]) (by norm_num)
  have h2 : ((C / δ) ^ 3)⁻¹ ^ (1 / 3 : ℝ) = δ / C := by
    rw [Real.inv_rpow (pow_nonneg hcd.le 3), ← Real.rpow_natCast, ← Real.rpow_mul hcd.le]
    norm_num
  have h3 : C * (t⁻¹ ^ (1 / 3 : ℝ)) ≤ C * (δ / C) := mul_le_mul_of_nonneg_left (by rw [h2] at h1; exact h1) hC.le
  have h4 : C * (δ / C) = δ := by rw [mul_comm, div_mul_cancel₀ δ hC.ne']
  linarith

private theorem tendsto_two_kappa_log_f :
    Tendsto (fun N : ℕ => 2 * kappa1 * log (N : ℝ)) atTop atTop := by
  have hk : 0 < 2 * kappa1 := by norm_num [kappa1]
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop.mpr fun M => ?_
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (tendsto_atTop.mp hlog (M / (2 * kappa1) + 1))
  refine eventually_atTop.mpr ⟨N0, fun N hN => ?_⟩
  have h2 := hN0 N hN
  have h3 : M / (2 * kappa1) ≤ log (N : ℝ) - 1 := by linarith
  rw [div_le_iff₀ hk] at h3
  linarith


private theorem gcd_eq_one_iff_sifted_f {N n : ℕ} {z : ℝ} (hz : 0 < z) :
    Nat.gcd n (∏ p ∈ Wu41.PS N 0 z, p) = 1 ↔ Wu41.Sifted N z n := by
  constructor
  · intro hgcd q hqprime hqz hqN
    by_contra hqdvd
    have hqP : q ∣ ∏ p ∈ Wu41.PS N 0 z, p := by
      apply (Prime.dvd_finsetProd_iff hqprime.prime (fun p => p)).mpr
      refine ⟨q, ?_, dvd_refl q⟩
      rw [Wu41.mem_PS]
      exact ⟨hqprime, Nat.cast_nonneg q, hqz, (Nat.Prime.coprime_iff_not_dvd hqprime).mpr hqN⟩
    have hqgcd : q ∣ Nat.gcd n (∏ p ∈ Wu41.PS N 0 z, p) := Nat.dvd_gcd hqdvd hqP
    rw [hgcd] at hqgcd
    exact Nat.Prime.ne_one hqprime (Nat.eq_one_of_dvd_one hqgcd)
  · intro hS
    exact sifted_coprime_primorial_f hz hS


private theorem M_eq_filter_dvd (N : ℕ) (z D : ℝ) :
    (Finset.Icc 1 ⌊D⌋₊).filter (fun q => Squarefree q ∧ q.Coprime N ∧
        ∀ r : ℕ, r.Prime → r ∣ q → (r : ℝ) < z) =
      (Finset.Icc 1 ⌊D⌋₊).filter (fun r : ℕ => r ∣ ∏ p ∈ Wu41.PS N 0 z, p) := by
  classical
  ext q
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hI, hsq, hcop, hr⟩
    refine ⟨hI, ?_⟩
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    refine Finset.prod_dvd_prod_of_subset (q.primeFactors) (Wu41.PS N 0 z) (fun p => p) ?_
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpq : p ∣ q := Nat.dvd_of_mem_primeFactors hp
    rw [Wu41.mem_PS]
    exact ⟨hpp, Nat.cast_nonneg p, hr p hpp hpq, hcop.coprime_dvd_left hpq⟩
  · rintro ⟨hI, hqP⟩
    have hP0 : (∏ p ∈ Wu41.PS N 0 z, p) ≠ 0 := (PS_squarefree_f N z).ne_zero
    have hsq : Squarefree q := (PS_squarefree_f N z).squarefree_of_dvd hqP
    have hpf_sub : ∀ p ∈ q.primeFactors, p ∈ Wu41.PS N 0 z := by
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpq : p ∣ q := Nat.dvd_of_mem_primeFactors hp
      have hpP : p ∣ ∏ p ∈ Wu41.PS N 0 z, p := hpq.trans hqP
      have hpMem : p ∈ (∏ p ∈ Wu41.PS N 0 z, p).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpp, hpP, hP0⟩
      rwa [PS_primeFactors_f N z] at hpMem
    refine ⟨hI, hsq, ?_, ?_⟩
    · apply Nat.coprime_of_dvd
      intro k hkp hkq hkN
      have hkMem : k ∈ q.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hkp, hkq, hsq.ne_zero⟩
      have hkCop : k.Coprime N := (Wu41.mem_PS.mp (hpf_sub k hkMem)).2.2.2
      have hdvd1 : k ∣ 1 := by
        have := Nat.dvd_gcd (dvd_refl k) hkN
        rwa [hkCop] at this
      exact hkp.ne_one (Nat.eq_one_of_dvd_one hdvd1)
    · intro r hrp hrq
      have hrMem : r ∈ q.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hrp, hrq, hsq.ne_zero⟩
      exact (Wu41.mem_PS.mp (hpf_sub r hrMem)).2.2.1

/-- LEAF: Wu 2004 page 6 Lemma 2.2 equation 2.5, single weight Rosser form:
Iwaniec 1980 Rosser's sieve Theorem 1; Opera de Cribro 2010 Theorems 11.12 and 11.18,
kappa 1, beta 2. Class HARD. Shifted primes, density 1 / phi q, sifting primes below
z = N ^ kappa1 not dividing N, level D. The weights are bounded by one, live on the
squarefree q at most D with such primes, satisfy the lower bound sieve inequality for
every n, and have density sum at least V(z) times f(s) minus delta, s = log D / log z,
uniformly in D for large N. For s at most 2 zero weights work since f vanishes there. -/
private theorem linear_sieve_lower_weights_S120 (F f : ℝ → ℝ) (h : IsLinearSieve F f) :
    ∀ δ : ℝ, 0 < δ → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N → ∀ D : ℝ, 1 < D →
      ∃ w : ℕ → ℝ, (∀ q, |w q| ≤ 1) ∧
        (∀ q, w q ≠ 0 → q ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun q => Squarefree q ∧
          q.Coprime N ∧ ∀ r : ℕ, r.Prime → r ∣ q → (r : ℝ) < (N : ℝ) ^ kappa1)) ∧
        (∀ n : ℕ, ∑ q ∈ ((Finset.Icc 1 ⌊D⌋₊).filter (fun q => Squarefree q ∧
            q.Coprime N ∧ ∀ r : ℕ, r.Prime → r ∣ q → (r : ℝ) < (N : ℝ) ^ kappa1)).filter
              (fun q => q ∣ n), w q ≤
          if Wu41.Sifted N ((N : ℝ) ^ kappa1) n then 1 else 0) ∧
        (∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), (1 - 1 / ((p : ℝ) - 1))) * (f (log D / log ((N : ℝ) ^ kappa1)) - δ) ≤
          ∑ q ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun q => Squarefree q ∧
            q.Coprime N ∧ ∀ r : ℕ, r.Prime → r ∣ q → (r : ℝ) < (N : ℝ) ^ kappa1),
            w q / (Nat.totient q : ℝ) := by
  intro δ hδ
  obtain ⟨K, hK, hLD⟩ := linearDensity_prod_f
  obtain ⟨C, hC, hmain⟩ := jr_mainSum_lower_global K hK
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp
    (tendsto_atTop.mp tendsto_two_kappa_log_f ((C / δ) ^ 3))
  refine ⟨max (max N1 4096) 2, ?_⟩
  intro N hE hN D hD1
  have hN1' : N1 ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN4096 : 4096 ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlogN : 0 < log (N : ℝ) :=
    log_pos (by exact_mod_cast (show 1 < N by omega))
  let z : ℝ := (N : ℝ) ^ kappa1
  have hz2 : 2 ≤ z := by
    have h1 : (4096 : ℝ) ^ kappa1 = 2 := by
      rw [show kappa1 = (1 : ℝ) / 12 by norm_num [kappa1],
        show (4096 : ℝ) = 2 ^ (12 : ℕ) by norm_num,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [show z = (N : ℝ) ^ kappa1 from rfl, ← h1]
    exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hN4096)
      (by norm_num [kappa1])
  have hzpos : 0 < z := by linarith
  have hlogz : 0 < log z := log_pos (by linarith)
  set u : ℝ := log D / log z with hu_def
  by_cases hu2 : u ≤ 2
  · have hu0 : 0 < u := by
      rw [hu_def]
      exact div_pos (log_pos hD1) hlogz
    have hfu : f u = 0 := (h.2.2.1 u hu0 hu2).2
    refine ⟨fun _ => 0, ?_, ?_, ?_, ?_⟩
    · intro q
      simp
    · intro q hq
      exact absurd rfl hq
    · intro n
      simp only [Pi.zero_apply, Finset.sum_const_zero]
      split_ifs <;> norm_num
    · simp only [Pi.zero_apply, zero_div, Finset.sum_const_zero]
      rw [hfu]
      have hVnn : 0 ≤ (∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), (1 - 1 / ((p : ℝ) - 1))) := lowerDensity_nonneg_S120
      nlinarith
  · have hu2' : 2 < u := lt_of_not_ge hu2
    have hu0 : 0 < u := by rw [hu_def]; exact div_pos (log_pos hD1) hlogz
    have hlogD : 0 < log D := log_pos hD1
    have hD2 : z ^ 2 ≤ D := by
      have hlt : 2 * log z < log D := by
        have := (lt_div_iff₀ hlogz).mp hu2'
        linarith
      have h1 : Real.exp (2 * log z) < Real.exp (log D) := Real.exp_lt_exp.mpr hlt
      rw [Real.exp_log (by linarith : 0 < D)] at h1
      have h2 : Real.exp (2 * log z) = z ^ 2 := by
        rw [show (2 : ℝ) * log z = log z + log z by ring, Real.exp_add,
          Real.exp_log hzpos]
        ring
      linarith
    have hzD : z ≤ D := le_trans (by nlinarith [hz2]) hD2
    obtain ⟨s, hsP, hsX, hsnu_p, hsnu_d, hsV⟩ := sieve_instance_f N z hE
    have hLDs : LeanLab.AlmostPrimeSums.Decomp1527b.LinearDensity s K := by
      intro w w' hw hww'
      rw [hsP, PS_primeFactors_f]
      have hnu_eq : (∏ p ∈ (Wu41.PS N 0 z).filter
            (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < w'), (1 - s.nu p)⁻¹) =
          ∏ p ∈ (Wu41.PS N 0 z).filter
            (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < w'),
            (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
        apply Finset.prod_congr rfl
        intro p hp
        have hpP : p ∈ s.prodPrimes.primeFactors := by
          rw [hsP, PS_primeFactors_f]
          exact (Finset.mem_filter.mp hp).1
        rw [hsnu_p p hpP]
      rw [hnu_eq]
      apply hLD _ _ _ hw hww'
      intro p hp
      have hpPS : p ∈ Wu41.PS N 0 z := (Finset.mem_filter.mp hp).1
      have hm := Wu41.mem_PS.mp hpPS
      have hpP : p ∈ (∏ r ∈ Wu41.PS N 0 z, r).primeFactors := by
        rw [PS_primeFactors_f]
        exact hpPS
      refine ⟨hm.1, PS_primeFactors_ge_three_f N z hE hpP,
        (Finset.mem_filter.mp hp).2.1, (Finset.mem_filter.mp hp).2.2⟩
    have hPsmall : ∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z := by
      intro p hp
      rw [hsP, PS_primeFactors_f] at hp
      exact (Wu41.mem_PS.mp hp).2.2.1
    set P : ℕ := ∏ p ∈ Wu41.PS N 0 z, p with hPdef
    have hP0 : P ≠ 0 := by
      rw [hPdef]
      exact (PS_squarefree_f N z).ne_zero
    have hPpf : ∀ p ∈ P.primeFactors, (p : ℝ) < z := by
      intro p hp
      rw [hPdef, PS_primeFactors_f] at hp
      exact (Wu41.mem_PS.mp hp).2.2.1
    have hlogz_eq : log z = kappa1 * log (N : ℝ) := by
      rw [show z = (N : ℝ) ^ kappa1 from rfl, Real.log_rpow hNpos]
    have htpos : 0 < 2 * kappa1 * log (N : ℝ) := by
      have hk : 0 < kappa1 := by norm_num [kappa1]
      positivity
    have hlogD_ge : 2 * kappa1 * log (N : ℝ) ≤ log D := by
      have h1 : 2 * log z < log D := by
        have := (lt_div_iff₀ hlogz).mp hu2'
        linarith
      rw [hlogz_eq] at h1
      linarith
    have hN1le : (C / δ) ^ 3 ≤ 2 * kappa1 * log (N : ℝ) := hN1 N hN1'
    have hCL : C * log D ^ (-(1 / 3 : ℝ)) ≤ δ := by
      have h1 := rpow_neg_third_anti_f htpos hlogD_ge
      have h2 := rpow_neg_third_le_f htpos hC hδ hN1le
      exact le_trans (mul_le_mul_of_nonneg_left h1 hC.le) h2
    let M : Finset ℕ := (Finset.Icc 1 ⌊D⌋₊).filter (fun q => Squarefree q ∧
      q.Coprime N ∧ ∀ r : ℕ, r.Prime → r ∣ q → (r : ℝ) < (N : ℝ) ^ kappa1)
    let w : ℕ → ℝ := fun q => if q ∈ M then
      LeanLab.AlmostPrimeSums.Decomp1527b.rosserWeight D false q else 0
    refine ⟨w, ?_, ?_, ?_, ?_⟩
    · intro q
      by_cases hq : q ∈ M
      · simp only [w, if_pos hq]
        exact LeanLab.AlmostPrimeSums.Decomp1527b.abs_rosserWeight_le_one D false q
      · simp only [w, if_neg hq, abs_zero]
        norm_num
    · intro q hq
      by_contra hqM
      apply hq
      simp only [w]
      split_ifs with h
      · exact absurd h hqM
      · rfl
    · intro n
      change ∑ q ∈ M.filter (fun q => q ∣ n), w q ≤
        if Wu41.Sifted N ((N : ℝ) ^ kappa1) n then 1 else 0
      have hM_eq : M = (Finset.Icc 1 ⌊D⌋₊).filter (fun r : ℕ => r ∣ P) := by
        rw [hPdef]
        exact M_eq_filter_dvd N z D
      have hsum_eq : ∑ q ∈ M.filter (fun q => q ∣ n), w q =
          ∑ q ∈ M.filter (fun q => q ∣ n),
            LeanLab.AlmostPrimeSums.Decomp1527b.rosserWeight D false q := by
        apply Finset.sum_congr rfl
        intro q hq
        have hqM : q ∈ M := (Finset.mem_filter.mp hq).1
        simp only [w, if_pos hqM]
      rw [hsum_eq, hM_eq]
      rw [rosser_sum_filter_eq_f hD1 hzD (Nat.lt_floor_add_one D) hPpf hP0 n]
      have hle := LeanLab.AlmostPrimeSums.Decomp1527b.rosser_lower_le D (Nat.gcd n P)
      have hiff := gcd_eq_one_iff_sifted_f (N := N) (n := n) (z := z) hzpos
      by_cases hS : Wu41.Sifted N z n
      · rw [if_pos hS]
        have hg : Nat.gcd n P = 1 := hiff.mpr hS
        rw [hg] at hle ⊢
        simpa using hle
      · rw [if_neg hS]
        have hg : Nat.gcd n P ≠ 1 := fun h => hS (hiff.mp h)
        rw [if_neg hg] at hle
        simpa using hle
    · change (∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), (1 - 1 / ((p : ℝ) - 1))) * (f u - δ) ≤ ∑ q ∈ M, w q / (Nat.totient q : ℝ)
      have huniq := (linearSieve_eq_jr1965 F f h u hu0).1
      have hfu : f u = LeanLab.AlmostPrimeSums.RosserDelay759.jr1965f (log D / log z) := by
        rw [← hu_def]
        exact huniq
      have hsumM : (∑ q ∈ M, w q / (Nat.totient q : ℝ)) =
          s.mainSum (LeanLab.AlmostPrimeSums.Decomp1527b.rosserWeight D false) := by
        have hM_eq : M = (Finset.Icc 1 ⌊D⌋₊).filter (fun r : ℕ => r ∣ P) := by
          rw [hPdef]
          exact M_eq_filter_dvd N z D
        have hsum_eq : (∑ q ∈ M, w q / (Nat.totient q : ℝ)) =
            ∑ q ∈ M, LeanLab.AlmostPrimeSums.Decomp1527b.rosserWeight D false q /
              (Nat.totient q : ℝ) := by
          apply Finset.sum_congr rfl
          intro q hq
          have hqM : q ∈ M := hq
          simp [w, hqM]
        rw [hsum_eq, hM_eq]
        unfold BoundingSieve.mainSum
        rw [hsP]
        have hMsub : ((Finset.Icc 1 ⌊D⌋₊).filter (fun r : ℕ => r ∣ P)) ⊆ P.divisors := by
          intro r hr
          rcases Finset.mem_filter.mp hr with ⟨-, hrP⟩
          exact Nat.mem_divisors.mpr ⟨hrP, hP0⟩
        have hzero : ∀ r ∈ P.divisors,
            r ∉ ((Finset.Icc 1 ⌊D⌋₊).filter (fun r : ℕ => r ∣ P)) →
            (LeanLab.AlmostPrimeSums.Decomp1527b.rosserWeight D false r) /
              (Nat.totient r : ℝ) = 0 := by
          intro r hr hrn
          have hrP : r ∣ P := Nat.dvd_of_mem_divisors hr
          have hr0 : r ≠ 0 := by
            intro h0
            rw [h0] at hrP
            exact hP0 (Nat.eq_zero_of_zero_dvd hrP)
          have hrQ : ⌊D⌋₊ < r := by
            by_contra hle
            apply hrn
            refine Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hr0, by omega⟩, hrP⟩
          have hrD : D < (r : ℝ) := by
            have h3 : (⌊D⌋₊ : ℝ) + 1 ≤ (r : ℝ) := by
              exact_mod_cast (Nat.succ_le_of_lt hrQ)
            have h2 := Nat.lt_floor_add_one D
            linarith
          rw [rosserWeight_eq_zero_of_big_f hD1 hzD hPpf hP0 hrP hrD, zero_div]
        rw [Finset.sum_subset hMsub hzero]
        apply Finset.sum_congr rfl
        intro d hd
        rw [hsnu_d d (by rwa [hsP])]
        ring
      have hVeq : (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) = (∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), (1 - 1 / ((p : ℝ) - 1))) := by
        rw [hsV]
      have hbound := hmain s z D hz2 hD2 hPsmall hLDs
      rw [hVeq] at hbound
      rw [← hfu] at hbound
      rw [hsumM]
      have hVnn : 0 ≤ (∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), (1 - 1 / ((p : ℝ) - 1))) := lowerDensity_nonneg_S120
      have hstep : (∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), (1 - 1 / ((p : ℝ) - 1))) * (f u - δ) ≤
          (∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), (1 - 1 / ((p : ℝ) - 1))) * (f u - C * log D ^ (-(1 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith [hCL]) hVnn
      exact le_trans hstep hbound

/-! ### Mertens product bound and theta comparison -/

private theorem oddFactor_nonneg_S120 (N : ℕ) : 0 ≤ oddFactor N := by
  refine Finset.prod_nonneg (fun p hp => ?_)
  have hp2 : 2 < p := (Finset.mem_filter.mp hp).2
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  exact div_nonneg (by linarith) (by linarith)

private theorem prod_one_sub_prime_le_S120 :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 3 ≤ z →
      (∏ p ∈ (Finset.range ⌈z⌉₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) ≤ C / Real.log z := by
  set C0 : ℝ := Real.log 4 + 6 + LeanLab.BS2022GRH.PortedMertens.Mertens.E₁ with hC0
  have hC0nn : 0 ≤ C0 := by rw [hC0]; exact mertensConst_nn_f
  refine ⟨2 * Real.exp (|LeanLab.BS2022GRH.PortedMertens.Mertens.M| + C0), by positivity, fun z hz => ?_⟩
  have hzpos : 0 < z := by linarith
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
    have h := Real.log_three_near_10
    rw [abs_le] at h
    linarith [h.1]
  have hlogz1 : (1 : ℝ) ≤ Real.log z := le_trans hlog3 (Real.log_le_log (by norm_num) hz)
  have hfloor3 : 3 ≤ ⌊z⌋₊ := Nat.le_floor (by exact_mod_cast hz)
  set A := (Finset.range ⌈z⌉₊).filter Nat.Prime with hA
  set B := (Finset.Ioc 0 ⌊z⌋₊).filter Nat.Prime with hB
  have hAB : A ⊆ B := by
    intro p hp
    simp only [hA, hB, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hp ⊢
    exact ⟨⟨hp.2.pos, Nat.le_floor (le_of_lt (Nat.lt_ceil.mp hp.1))⟩, hp.2⟩
  have hBA : B ⊆ insert ⌊z⌋₊ A := by
    intro p hp
    simp only [hB, Finset.mem_filter, Finset.mem_Ioc] at hp
    rcases hp with ⟨⟨hpos, hle⟩, hpprime⟩
    by_cases hpeq : p = ⌊z⌋₊
    · exact Finset.mem_insert.mpr (Or.inl hpeq)
    · refine Finset.mem_insert.mpr (Or.inr ?_)
      simp only [hA, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.lt_ceil.mpr ?_, hpprime⟩
      have hplt : p < ⌊z⌋₊ := lt_of_le_of_ne hle hpeq
      have hcast : (p : ℝ) < (⌊z⌋₊ : ℝ) := by exact_mod_cast hplt
      have hfl : (⌊z⌋₊ : ℝ) ≤ z := Nat.floor_le hzpos.le
      linarith
  let fq : ℕ → ℝ := fun p => 1 - 1 / (p : ℝ)
  have hfq_bounds : ∀ p : ℕ, 2 ≤ p → 0 ≤ fq p ∧ fq p ≤ 1 := by
    intro p hp2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have hpos : 0 ≤ 1 / (p : ℝ) := by positivity
    have hle : 1 / (p : ℝ) ≤ 1 := by
      rw [div_le_one hp0]
      exact_mod_cast (by omega : 1 ≤ p)
    constructor <;> dsimp [fq] <;> linarith
  have hA_nonneg : 0 ≤ ∏ p ∈ A, fq p :=
    Finset.prod_nonneg (fun p hp => (hfq_bounds p (Finset.mem_filter.mp hp).2.two_le).1)
  have hD_ge : (1 / 2 : ℝ) * ∏ p ∈ A, fq p ≤ ∏ p ∈ insert ⌊z⌋₊ A, fq p := by
    by_cases hmA : ⌊z⌋₊ ∈ A
    · rw [Finset.insert_eq_of_mem hmA]
      nlinarith [hA_nonneg]
    · rw [Finset.prod_insert hmA]
      have hfm : (1 / 2 : ℝ) ≤ fq ⌊z⌋₊ := by
        have hm0 : (0 : ℝ) < (⌊z⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊z⌋₊)
        have hle2 : (2 : ℝ) ≤ (⌊z⌋₊ : ℝ) := by
          exact_mod_cast (show 2 ≤ ⌊z⌋₊ by omega)
        have hle : 1 / (⌊z⌋₊ : ℝ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) hle2
        dsimp [fq]
        linarith
      exact mul_le_mul_of_nonneg_right hfm hA_nonneg
  have hD_le_B : ∏ p ∈ insert ⌊z⌋₊ A, fq p ≤ ∏ p ∈ B, fq p := by
    have hprod_sdiff := Finset.prod_sdiff hBA (f := fq)
    have hBnn : 0 ≤ ∏ x ∈ B, fq x :=
      Finset.prod_nonneg (fun x hx => (hfq_bounds x (Finset.mem_filter.mp hx).2.two_le).1)
    have hdiff0 : ∀ x ∈ (insert ⌊z⌋₊ A) \ B, 0 ≤ fq x := by
      intro x hx
      have hxD : x ∈ insert ⌊z⌋₊ A := (Finset.mem_sdiff.mp hx).1
      have hx2 : 2 ≤ x := by
        rcases Finset.mem_insert.mp hxD with rfl | hxA
        · omega
        · exact (Finset.mem_filter.mp hxA).2.two_le
      exact (hfq_bounds x hx2).1
    have hdiff1 : ∀ x ∈ (insert ⌊z⌋₊ A) \ B, fq x ≤ 1 := by
      intro x hx
      have hxD : x ∈ insert ⌊z⌋₊ A := (Finset.mem_sdiff.mp hx).1
      have hx2 : 2 ≤ x := by
        rcases Finset.mem_insert.mp hxD with rfl | hxA
        · omega
        · exact (Finset.mem_filter.mp hxA).2.two_le
      exact (hfq_bounds x hx2).2
    have hdiff_le_one : ∏ x ∈ (insert ⌊z⌋₊ A) \ B, fq x ≤ 1 :=
      Finset.prod_le_one₀ hdiff0 hdiff1
    calc ∏ x ∈ insert ⌊z⌋₊ A, fq x
        = (∏ x ∈ (insert ⌊z⌋₊ A) \ B, fq x) * ∏ x ∈ B, fq x := hprod_sdiff.symm
      _ ≤ 1 * ∏ x ∈ B, fq x := mul_le_mul_of_nonneg_right hdiff_le_one hBnn
      _ = ∏ x ∈ B, fq x := one_mul _
  have hprodA_le : ∏ p ∈ A, fq p ≤ 2 * ∏ p ∈ B, fq p := by
    have h := le_trans hD_ge hD_le_B
    linarith
  set Ssum : ℝ := ∑ p ∈ B, (1 : ℝ) / (p : ℝ) with hSsum
  have hEeq : LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p z
      = Ssum - Real.log (Real.log z) - LeanLab.BS2022GRH.PortedMertens.Mertens.M := by
    unfold LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p
    rw [← hB, ← hSsum]
  have hEabs : |LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p z|
      ≤ C0 / Real.log z := by
    rw [hC0]
    exact LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p.abs_le (by linarith : (2 : ℝ) ≤ z)
  have hElow : -(C0 / Real.log z) ≤ LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p z :=
    (abs_le.mp hEabs).1
  have hSsum_ge : Real.log (Real.log z) + LeanLab.BS2022GRH.PortedMertens.Mertens.M
      - C0 / Real.log z ≤ Ssum := by
    linarith [hEeq, hElow]
  have hBpos : ∀ p ∈ B, 0 < fq p := by
    intro p hp
    have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have hle : 1 / (p : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp2)
    dsimp [fq]
    linarith
  have hlog_eq : Real.log (∏ p ∈ B, fq p) = ∑ p ∈ B, Real.log (fq p) :=
    Real.log_prod (fun p hp => ne_of_gt (hBpos p hp))
  have hlog_term : ∀ p ∈ B, Real.log (fq p) ≤ - (1 / (p : ℝ)) := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by
      have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
      exact_mod_cast (by omega : 0 < p)
    have h := Real.log_le_sub_one_of_pos (hBpos p hp)
    dsimp [fq]
    linarith
  have hlogsum_le : Real.log (∏ p ∈ B, fq p) ≤ - Ssum := by
    rw [hlog_eq, hSsum]
    calc ∑ p ∈ B, Real.log (fq p) ≤ ∑ p ∈ B, -(1 / (p : ℝ)) :=
          Finset.sum_le_sum hlog_term
      _ = -∑ p ∈ B, (1 : ℝ) / (p : ℝ) := by
          simpa using (Finset.sum_neg_distrib (s := B)
            (f := fun p : ℕ => (1 : ℝ) / (p : ℝ)))
  have hCzle : C0 / Real.log z ≤ C0 := by
    rw [div_le_iff₀ hlogz]
    have : C0 ≤ C0 * Real.log z := by nlinarith [hC0nn, hlogz1]
    simpa using this
  have hprodB_le : ∏ p ∈ B, fq p ≤
      Real.exp (|LeanLab.BS2022GRH.PortedMertens.Mertens.M| + C0) / Real.log z := by
    rw [← Real.exp_log (Finset.prod_pos (fun p hp => hBpos p hp))]
    have hexp : Real.exp (|LeanLab.BS2022GRH.PortedMertens.Mertens.M| + C0) / Real.log z
        = Real.exp (|LeanLab.BS2022GRH.PortedMertens.Mertens.M| + C0
            - Real.log (Real.log z)) := by
      rw [Real.exp_sub, Real.exp_log hlogz]
    rw [hexp, Real.exp_le_exp]
    have hMabs : -LeanLab.BS2022GRH.PortedMertens.Mertens.M
        ≤ |LeanLab.BS2022GRH.PortedMertens.Mertens.M| := neg_le_abs _
    linarith [hlogsum_le, hSsum_ge, hCzle, hMabs]
  have hAprod : ∏ p ∈ A, fq p ≤
      2 * (Real.exp (|LeanLab.BS2022GRH.PortedMertens.Mertens.M| + C0) / Real.log z) :=
    le_trans hprodA_le (mul_le_mul_of_nonneg_left hprodB_le (by norm_num))
  have hEq : ∏ p ∈ A, fq p =
      ∏ p ∈ (Finset.range ⌈z⌉₊).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
    rw [hA]
  calc ∏ p ∈ (Finset.range ⌈z⌉₊).filter Nat.Prime, (1 - 1 / (p : ℝ))
      = ∏ p ∈ A, fq p := hEq.symm
    _ ≤ 2 * (Real.exp (|LeanLab.BS2022GRH.PortedMertens.Mertens.M| + C0) / Real.log z) := hAprod
    _ = (2 * Real.exp (|LeanLab.BS2022GRH.PortedMertens.Mertens.M| + C0)) / Real.log z := by ring

private theorem odd_prod_le_S120 (z : ℝ) (hz : 3 ≤ z) :
    (∏ p ∈ (Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p),
        (1 - 1 / ((p : ℝ) - 1)))
      ≤ 2 * ∏ p ∈ (Finset.range ⌈z⌉₊).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
  set A := (Finset.range ⌈z⌉₊).filter Nat.Prime with hA
  set O := (Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p) with hO
  have h2A : 2 ∈ A := by
    simp only [hA, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_ceil.mpr (lt_of_lt_of_le (by norm_num : (2 : ℝ) < 3) hz), Nat.prime_two⟩
  have herase : A.erase 2 = O := by
    ext p
    simp only [hA, hO, Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hne, hpz, hp⟩
      exact ⟨hpz, hp, by have := hp.two_le; omega⟩
    · rintro ⟨hpz, hp, hp2⟩
      exact ⟨by omega, hpz, hp⟩
  have hprod_erase :
      (1 - 1 / ((2 : ℕ) : ℝ)) * ∏ p ∈ A.erase 2, (1 - 1 / (p : ℝ))
        = ∏ p ∈ A, (1 - 1 / (p : ℝ)) := by
    rw [mul_comm]
    exact Finset.prod_erase_mul A (fun p : ℕ => 1 - 1 / (p : ℝ)) h2A
  have hprodO_h : ∏ p ∈ O, (1 - 1 / (p : ℝ)) =
      2 * ∏ p ∈ A, (1 - 1 / (p : ℝ)) := by
    rw [← herase]
    have h12 : (1 - 1 / ((2 : ℕ) : ℝ)) = (1 / 2 : ℝ) := by norm_num
    rw [h12] at hprod_erase
    linarith
  have hpoint : ∀ p ∈ O,
      (1 - 1 / ((p : ℝ) - 1)) = (1 - 1 / (p : ℝ)) * (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    intro p hp
    have hp2 : (2 : ℝ) < p := by
      have := (Finset.mem_filter.mp hp).2.2
      exact_mod_cast this
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hOterm_nonneg : ∀ p ∈ O, 0 ≤ (1 - 1 / (p : ℝ)) := by
    intro p hp
    have hp2 : (2 : ℝ) < p := by
      have := (Finset.mem_filter.mp hp).2.2
      exact_mod_cast this
    have hp0 : (0 : ℝ) < p := by linarith
    have hle : 1 / (p : ℝ) ≤ 1 := by
      rw [div_le_one hp0]
      linarith
    linarith
  have hOpos : ∀ p ∈ O, 0 ≤ (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    intro p hp
    have hp2 : (2 : ℝ) < p := by
      have := (Finset.mem_filter.mp hp).2.2
      exact_mod_cast this
    have hp1 : 0 < (p : ℝ) - 1 := by linarith
    have hle : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    linarith
  have hOle := Finset.prod_le_one₀ hOpos (fun p _ => by
    have h : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
    linarith)
  have hprodO_le_h : ∏ p ∈ O, (1 - 1 / ((p : ℝ) - 1))
      ≤ ∏ p ∈ O, (1 - 1 / (p : ℝ)) := by
    calc ∏ p ∈ O, (1 - 1 / ((p : ℝ) - 1))
        = ∏ p ∈ O, ((1 - 1 / (p : ℝ)) * (1 - 1 / ((p : ℝ) - 1) ^ 2)) :=
            Finset.prod_congr rfl hpoint
      _ = (∏ p ∈ O, (1 - 1 / (p : ℝ))) * ∏ p ∈ O, (1 - 1 / ((p : ℝ) - 1) ^ 2) :=
            Finset.prod_mul_distrib
      _ ≤ (∏ p ∈ O, (1 - 1 / (p : ℝ))) * 1 := by
            apply mul_le_mul_of_nonneg_left hOle
            exact Finset.prod_nonneg hOterm_nonneg
      _ = ∏ p ∈ O, (1 - 1 / (p : ℝ)) := mul_one _
  have hfinal : ∏ p ∈ O, (1 - 1 / ((p : ℝ) - 1))
      ≤ 2 * ∏ p ∈ A, (1 - 1 / (p : ℝ)) := by
    calc ∏ p ∈ O, (1 - 1 / ((p : ℝ) - 1))
        ≤ ∏ p ∈ O, (1 - 1 / (p : ℝ)) := hprodO_le_h
      _ = 2 * ∏ p ∈ A, (1 - 1 / (p : ℝ)) := hprodO_h
  simpa [hA, hO] using hfinal

private theorem prod_PS_le_S120 :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 531441 ≤ N → Even N →
      (∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), (1 - 1 / ((p : ℝ) - 1)))
        ≤ C * oddFactor N / Real.log N := by
  obtain ⟨C1, hC1pos, hC1⟩ := prod_one_sub_prime_le_S120
  have hk1pos : 0 < kappa1 := by norm_num [kappa1]
  refine ⟨2 * C1 / kappa1, div_pos (mul_pos (by norm_num) hC1pos) hk1pos, fun N hN hEven => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  set z : ℝ := (N : ℝ) ^ kappa1 with hzdef
  have hz3 : 3 ≤ z := by
    have h3 : ((531441 : ℝ) ^ kappa1) = 3 := by
      rw [show kappa1 = (1 : ℝ) / 12 by norm_num [kappa1],
        show (531441 : ℝ) = 3 ^ (12 : ℕ) by norm_num,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    have hNr : (531441 : ℝ) ≤ N := by exact_mod_cast hN
    rw [hzdef, ← h3]
    exact Real.rpow_le_rpow (by norm_num) hNr (by norm_num [kappa1])
  set O := (Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p) with hO
  have hPS : Wu41.PS N 0 z = O.filter (fun p : ℕ => ¬ p ∣ N) := by
    ext p
    rw [Wu41.mem_PS]
    simp only [hO, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hp, -, hpz, hcop⟩
      refine ⟨⟨Nat.lt_ceil.mpr hpz, hp, ?_⟩, ?_⟩
      · have hne : p ≠ 2 := by
          rintro rfl
          exact (Nat.Prime.coprime_iff_not_dvd hp).mp hcop (even_iff_two_dvd.mp hEven)
        have := hp.two_le
        omega
      · exact (Nat.Prime.coprime_iff_not_dvd hp).mp hcop
    · rintro ⟨⟨hpz, hp, hp2⟩, hnd⟩
      exact ⟨hp, by positivity, Nat.lt_ceil.mp hpz, (Nat.Prime.coprime_iff_not_dvd hp).mpr hnd⟩
  let g : ℕ → ℝ := fun p => 1 - 1 / ((p : ℝ) - 1)
  have hgpos : ∀ p ∈ O, 0 < g p := by
    intro p hp
    have hp2 : (2 : ℝ) < p := by
      have := (Finset.mem_filter.mp hp).2.2
      exact_mod_cast this
    have hp1 : 0 < (p : ℝ) - 1 := by linarith
    have hlt : 1 / ((p : ℝ) - 1) < 1 := by
      rw [div_lt_one hp1]
      linarith
    dsimp [g]
    linarith
  have hsplit := Finset.prod_filter_mul_prod_filter_not (s := O)
    (p := fun p : ℕ => p ∣ N) (f := g)
  have hQpos : 0 < ∏ p ∈ O.filter (fun p => p ∣ N), g p :=
    Finset.prod_pos (fun p hp => hgpos p (Finset.mem_filter.mp hp).1)
  have hV_div : (∏ p ∈ Wu41.PS N 0 z, g p)
      = (∏ p ∈ O, g p) / (∏ p ∈ O.filter (fun p => p ∣ N), g p) := by
    rw [hPS, ← hsplit]
    field_simp [hQpos.ne']
  have hQ_sub : O.filter (fun p => p ∣ N) ⊆
      N.primeFactors.filter (fun p : ℕ => 2 < p) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpO, hpdvd⟩
    rcases Finset.mem_filter.mp hpO with ⟨-, hpprime, hp2⟩
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hpprime, hpdvd, by omega⟩, hp2⟩
  have hQinv_le : ∏ p ∈ O.filter (fun p => p ∣ N), (g p)⁻¹ ≤ oddFactor N := by
    calc ∏ p ∈ O.filter (fun p => p ∣ N), (g p)⁻¹
        = ∏ p ∈ O.filter (fun p => p ∣ N), (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
            apply Finset.prod_congr rfl
            intro p hp
            have hp2 : (2 : ℝ) < p := by
              have := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2
              exact_mod_cast this
            dsimp [g]
            have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
            have hg_eq : 1 - 1 / ((p : ℝ) - 1) = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
              field_simp
              ring
            rw [hg_eq, inv_div]
      _ ≤ ∏ p ∈ N.primeFactors.filter (fun p : ℕ => 2 < p),
            (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
            refine Finset.prod_le_prod_of_subset_of_one_le₀ hQ_sub ?_ ?_
            · intro p hp
              have hp2 : (2 : ℝ) < p := by
                have := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2
                exact_mod_cast this
              exact div_nonneg (by linarith) (by linarith)
            · intro p hp _
              have hp2 : (2 : ℝ) < p := by
                have := (Finset.mem_filter.mp hp).2
                exact_mod_cast this
              rw [le_div_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) - 2)]
              linarith
      _ = oddFactor N := rfl
  have hV_le : (∏ p ∈ Wu41.PS N 0 z, g p) ≤ (∏ p ∈ O, g p) * oddFactor N := by
    rw [hV_div]
    have h1 : (∏ p ∈ O.filter (fun p => p ∣ N), g p)⁻¹ ≤ oddFactor N := by
      rw [← Finset.prod_inv_distrib]
      exact hQinv_le
    have hO_nn : 0 ≤ ∏ p ∈ O, g p := Finset.prod_nonneg (fun p hp => (hgpos p hp).le)
    calc (∏ p ∈ O, g p) / (∏ p ∈ O.filter (fun p => p ∣ N), g p)
        = (∏ p ∈ O, g p) * (∏ p ∈ O.filter (fun p => p ∣ N), g p)⁻¹ := by
            rw [div_eq_mul_inv]
      _ ≤ (∏ p ∈ O, g p) * oddFactor N := mul_le_mul_of_nonneg_left h1 hO_nn
  have hO_le : ∏ p ∈ O, g p ≤
      2 * ∏ p ∈ (Finset.range ⌈z⌉₊).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
    simpa [hO, g] using odd_prod_le_S120 z hz3
  have hbase := hC1 z hz3
  have hlogz_eq : Real.log z = kappa1 * Real.log (N : ℝ) := by
    rw [hzdef]
    exact Real.log_rpow hNpos kappa1
  have hV_le_C : (∏ p ∈ Wu41.PS N 0 z, g p) ≤ (2 * C1 / kappa1) * oddFactor N / Real.log N := by
    calc ∏ p ∈ Wu41.PS N 0 z, g p
        ≤ (∏ p ∈ O, g p) * oddFactor N := hV_le
      _ ≤ (2 * (∏ p ∈ (Finset.range ⌈z⌉₊).filter Nat.Prime, (1 - 1 / (p : ℝ))))
            * oddFactor N :=
          mul_le_mul_of_nonneg_right hO_le (oddFactor_nonneg_S120 N)
      _ ≤ (2 * (C1 / Real.log z)) * oddFactor N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbase (by norm_num))
            (oddFactor_nonneg_S120 N)
      _ = (2 * C1 / kappa1) * oddFactor N / Real.log N := by
          rw [hlogz_eq]
          have hk1 : kappa1 ≠ 0 := by norm_num [kappa1]
          field_simp [hk1, hlogN.ne']
  simpa [hzdef, g] using hV_le_C

private theorem log_rpow_lt_sixth_S120 (B : ℝ) : ∃ N1 : ℕ, ∀ N : ℕ, N1 ≤ N →
    (Real.log (N : ℝ)) ^ B < (N : ℝ) ^ (1 / 6 : ℝ) := by
  have h1 := (isLittleO_log_rpow_rpow_atTop B (show (0 : ℝ) < 1 / 6 by norm_num)).def
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have h2 := tendsto_natCast_atTop_atTop.eventually h1
  have h3 := tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1 : ℝ))
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 (h2.and h3)
  refine ⟨N1, fun N hN => ?_⟩
  obtain ⟨hb, hgt⟩ := hN1 N hN
  have hp : 0 < (N : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp] at hb
  have := le_abs_self ((Real.log (N : ℝ)) ^ B)
  linarith

private theorem pi_mul_prodPS_le_theta_S120 :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → Even N →
      (Nat.primeCounting N : ℝ) *
          (∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), (1 - 1 / ((p : ℝ) - 1)))
        ≤ C * Θ N := by
  obtain ⟨C1, hC1pos, hC1⟩ := prod_PS_le_S120
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      (Nat.primeCounting N : ℝ) ≤ (Real.log 4 + 1) * (N : ℝ) / Real.log (N : ℝ) := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [h] with N hN
    simpa [Nat.floor_natCast] using hN
  obtain ⟨Npi, hNpi⟩ := Filter.eventually_atTop.mp hev
  have htwin : 0 < LeanLab.ChenExplicit.twinC := LeanLab.ChenExplicit.twinC_pos
  refine ⟨(Real.log 4 + 1) * C1 / LeanLab.ChenExplicit.twinC, by positivity,
    max 531441 Npi, fun N hN hEven => ?_⟩
  have hNbig : 531441 ≤ N := le_trans (le_max_left _ _) hN
  have hNpi' : Npi ≤ N := le_trans (le_max_right _ _) hN
  have hNr1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hNr1
  have hpi := hNpi N hNpi'
  have hV := hC1 N hNbig hEven
  have hVnn : (0 : ℝ) ≤ (∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1),
      (1 - 1 / ((p : ℝ) - 1))) := lowerDensity_nonneg_S120
  have hlog4nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hAnn : 0 ≤ (Real.log 4 + 1) * (N : ℝ) / Real.log (N : ℝ) := by positivity
  calc (Nat.primeCounting N : ℝ) *
        (∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), (1 - 1 / ((p : ℝ) - 1)))
      ≤ ((Real.log 4 + 1) * (N : ℝ) / Real.log (N : ℝ)) *
          (C1 * oddFactor N / Real.log (N : ℝ)) :=
        mul_le_mul hpi hV hVnn hAnn
    _ = ((Real.log 4 + 1) * C1 / LeanLab.ChenExplicit.twinC) * Θ N := by
        rw [Θ, CN]
        field_simp [hlogN.ne', htwin.ne']

/-- LEAF: Wu 2004 page 6 Lemma 2.2, the linear sieve lower bound, applied on page 38
to the sequence of N minus p of size pi of N with sifting level N to the kappa one
and level N to the half over log N to the B. The relative error of the sieve
is absorbed into eta Theta N, and the remainder sum over squarefree d up to the level
dividing the sifting product is kept. Class HARD. -/
theorem linear_sieve_piN (F f : ℝ → ℝ) (h : IsLinearSieve F f) :
    ∀ η : ℝ, 0 < η → ∀ B : ℝ, 0 < B → ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N →
        (Nat.primeCounting N : ℝ) *
            (∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), (1 - 1 / ((p : ℝ) - 1))) *
            f (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (1 : ℕ)) /
              log ((N : ℝ) ^ kappa1))
          - η * Θ N
          - ∑ d ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B⌋₊).filter
              (fun d => Squarefree d ∧ d ∣ ∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), p),
              |(#((primeSequence N).filter (fun a => d ∣ a)) : ℝ) -
                (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|
          ≤ sieveTerms N 0 := by
  intro η hη B hB
  obtain ⟨C0, hC0pos, Nθ, hθ⟩ := pi_mul_prodPS_le_theta_S120
  set δ : ℝ := η / (2 * C0) with hδdef
  have hδpos : 0 < δ := by rw [hδdef]; positivity
  obtain ⟨Nlin, hlin⟩ := linear_sieve_lower_weights_S120 F f h δ hδpos
  obtain ⟨Nlog, hNlog⟩ := log_rpow_lt_sixth_S120 B
  refine ⟨max (max Nlin Nθ) (max Nlog 4096), fun N hEven hN => ?_⟩
  have hNlin : Nlin ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNθ : Nθ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNlog' : Nlog ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN4096 : 4096 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNr1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hNr1
  set D : ℝ := (N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B with hDdef
  have hlogsmall : (Real.log (N : ℝ)) ^ B < (N : ℝ) ^ (1 / 6 : ℝ) := hNlog N hNlog'
  have hBpowpos : 0 < (Real.log (N : ℝ)) ^ B := Real.rpow_pos_of_pos hlogN B
  have hD1 : 1 < D := by
    rw [hDdef, lt_div_iff₀ hBpowpos]
    have hstrict : (Real.log (N : ℝ)) ^ B < (N : ℝ) ^ (1 / 2 : ℝ) :=
      lt_of_lt_of_le hlogsmall
        (Real.rpow_le_rpow_of_exponent_le (le_of_lt hNr1) (by norm_num))
    simpa using hstrict
  obtain ⟨w, hw_abs, hw_supp, hw_sieve, hw_dens⟩ := hlin N hEven hNlin D hD1
  let M : Finset ℕ := (Finset.Icc 1 ⌊D⌋₊).filter (fun q => Squarefree q ∧ q.Coprime N ∧
    ∀ r : ℕ, r.Prime → r ∣ q → (r : ℝ) < (N : ℝ) ^ kappa1)
  have hw_dens' : (∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), (1 - 1 / ((p : ℝ) - 1))) *
      (f (log D / log ((N : ℝ) ^ kappa1)) - δ) ≤
        ∑ q ∈ M, w q / (Nat.totient q : ℝ) := by
    simpa [M] using hw_dens
  have hw_sieve' : ∀ n : ℕ, ∑ q ∈ M.filter (fun q => q ∣ n), w q ≤
      if Wu41.Sifted N ((N : ℝ) ^ kappa1) n then 1 else 0 := by
    intro n
    simpa [M] using hw_sieve n
  have hM_eq : M = (Finset.Icc 1 ⌊D⌋₊).filter (fun d => Squarefree d ∧
      d ∣ ∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), p) := by
    have h1 : M = (Finset.Icc 1 ⌊D⌋₊).filter
        (fun r : ℕ => r ∣ ∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), p) := by
      simpa [M] using M_eq_filter_dvd N ((N : ℝ) ^ kappa1) D
    rw [h1]
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hI, hd⟩
      exact ⟨hI, (PS_squarefree_f N ((N : ℝ) ^ kappa1)).squarefree_of_dvd hd, hd⟩
    · rintro ⟨hI, -, hd⟩
      exact ⟨hI, hd⟩
  have hsieve_eq : sieveTerms N 0 =
      ∑ a ∈ primeSequence N,
        if Wu41.Sifted N ((N : ℝ) ^ kappa1) a then (1 : ℝ) else 0 := by
    have h1 : sieveTerms N 0 = (Wu41.S (primeSequence N) 1 N ((N : ℝ) ^ kappa1) : ℝ) := rfl
    have h2 : (Wu41.S (primeSequence N) 1 N ((N : ℝ) ^ kappa1) : ℝ)
        = (#((primeSequence N).filter
            (fun a => Wu41.Sifted N ((N : ℝ) ^ kappa1) a)) : ℝ) := by
      unfold Wu41.S
      congr 2
      ext a
      simp
    rw [h1, h2, Finset.sum_boole]
  have hterm_le : ∀ a ∈ primeSequence N,
      (∑ q ∈ M, if q ∣ a then w q else 0) ≤
        if Wu41.Sifted N ((N : ℝ) ^ kappa1) a then (1 : ℝ) else 0 := by
    intro a ha
    rw [← Finset.sum_filter]
    exact hw_sieve' a
  have hswap :
      (∑ a ∈ primeSequence N, ∑ q ∈ M, (if q ∣ a then w q else 0))
        = ∑ q ∈ M, w q * (#((primeSequence N).filter (fun a => q ∣ a)) : ℝ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q hq
    calc ∑ a ∈ primeSequence N, (if q ∣ a then w q else 0)
        = ∑ a ∈ primeSequence N, w q * (if q ∣ a then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl
            intro a ha
            split_ifs <;> ring
      _ = w q * ∑ a ∈ primeSequence N, (if q ∣ a then (1 : ℝ) else 0) := by
            rw [Finset.mul_sum]
      _ = w q * (#((primeSequence N).filter (fun a => q ∣ a)) : ℝ) := by
            rw [Finset.sum_boole]
  have hcount_ge :
      (∑ q ∈ M, w q * (#((primeSequence N).filter (fun a => q ∣ a)) : ℝ))
        ≤ ∑ a ∈ primeSequence N,
            if Wu41.Sifted N ((N : ℝ) ^ kappa1) a then (1 : ℝ) else 0 := by
    rw [← hswap]
    exact Finset.sum_le_sum hterm_le
  let r : ℕ → ℝ := fun q => (#((primeSequence N).filter (fun a => q ∣ a)) : ℝ)
      - (Nat.primeCounting N : ℝ) / (q.totient : ℝ)
  have hsplit_count :
      (∑ q ∈ M, w q * (#((primeSequence N).filter (fun a => q ∣ a)) : ℝ))
        = (Nat.primeCounting N : ℝ) * (∑ q ∈ M, w q / (Nat.totient q : ℝ))
          + ∑ q ∈ M, w q * r q := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    dsimp [r]
    ring
  have herr_bound : -(∑ q ∈ M, |r q|) ≤ ∑ q ∈ M, w q * r q := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro q hq
    have hwq := hw_abs q
    have h1 : |w q * r q| ≤ |r q| := by
      rw [abs_mul]
      nlinarith [abs_nonneg (r q), hwq]
    calc -( |r q| )
        ≤ -|w q * r q| := by linarith
      _ ≤ w q * r q := neg_abs_le _
  have hmain :
      (Nat.primeCounting N : ℝ) *
        ((∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), (1 - 1 / ((p : ℝ) - 1))) *
          (f (log D / log ((N : ℝ) ^ kappa1)) - δ))
        ≤ (Nat.primeCounting N : ℝ) * (∑ q ∈ M, w q / (Nat.totient q : ℝ)) :=
    mul_le_mul_of_nonneg_left hw_dens' (by positivity)
  have hcomb :
      (Nat.primeCounting N : ℝ) *
          ((∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), (1 - 1 / ((p : ℝ) - 1))) *
            (f (log D / log ((N : ℝ) ^ kappa1)) - δ))
        - (∑ q ∈ M, |r q|) ≤ sieveTerms N 0 := by
    have h1 : (Nat.primeCounting N : ℝ) *
        (∑ q ∈ M, w q / (Nat.totient q : ℝ)) + ∑ q ∈ M, w q * r q ≤ sieveTerms N 0 := by
      rw [hsieve_eq]
      have hc := hcount_ge
      rw [hsplit_count] at hc
      exact hc
    linarith [hmain, herr_bound, h1]
  have hTheta_nonneg : 0 ≤ Θ N := by
    rw [Θ, CN]
    have hodd := oddFactor_nonneg_S120 N
    have htc := LeanLab.ChenExplicit.twinC_pos.le
    exact div_nonneg (mul_nonneg (mul_nonneg hodd htc) (by positivity)) (by positivity)
  have hXVδ : (Nat.primeCounting N : ℝ) *
      (∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), (1 - 1 / ((p : ℝ) - 1))) * δ ≤ η * Θ N := by
    have hθN := hθ N hNθ hEven
    have h1 := mul_le_mul_of_nonneg_right hθN hδpos.le
    have h2 : (C0 * Θ N) * δ = (η / 2) * Θ N := by
      rw [hδdef]
      field_simp [hC0pos.ne']
    have h3 : (η / 2) * Θ N ≤ η * Θ N := by nlinarith [hη, hTheta_nonneg]
    linarith
  have hR_target :
      (∑ d ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B⌋₊).filter
          (fun d => Squarefree d ∧
            d ∣ ∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), p),
          |(#((primeSequence N).filter (fun a => d ∣ a)) : ℝ) -
            (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|)
        = ∑ q ∈ M, |r q| := by
    rw [← hDdef, ← hM_eq]
  have hu : log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (1 : ℕ)) /
        log ((N : ℝ) ^ kappa1)
      = log D / log ((N : ℝ) ^ kappa1) := by
    rw [hDdef]
    simp
  rw [hR_target, hu]
  have hcomb' : (Nat.primeCounting N : ℝ) *
        (∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), (1 - 1 / ((p : ℝ) - 1))) *
          f (log D / log ((N : ℝ) ^ kappa1)) - η * Θ N - ∑ q ∈ M, |r q|
      ≤ sieveTerms N 0 := by
    have h1 : (Nat.primeCounting N : ℝ) *
          (∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), (1 - 1 / ((p : ℝ) - 1))) *
            f (log D / log ((N : ℝ) ^ kappa1)) - η * Θ N - ∑ q ∈ M, |r q|
        = (Nat.primeCounting N : ℝ) *
            ((∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), (1 - 1 / ((p : ℝ) - 1))) *
              (f (log D / log ((N : ℝ) ^ kappa1)) - δ))
          - ∑ q ∈ M, |r q|
          + ((Nat.primeCounting N : ℝ) *
              (∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), (1 - 1 / ((p : ℝ) - 1))) * δ
            - η * Θ N) := by ring
    have h2 : (Nat.primeCounting N : ℝ) *
          (∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), (1 - 1 / ((p : ℝ) - 1))) * δ
        - η * Θ N ≤ 0 := by linarith [hXVδ]
    linarith [hcomb, h1, h2]
  exact hcomb'

section Helpers120
open LeanLab.PNTPort.BVMax

/-- The sieve remainder of `primeSequence N` at modulus `d` is `π(N; d, N)`. -/
private theorem card_dvd_primeSequence (N d : ℕ) (hd : 1 ≤ d) :
    (((primeSequence N).filter (fun m => d ∣ m)).card : ℝ) = piN N d N := by
  unfold primeSequence piN
  rw [filter_image, card_image_of_injOn]
  · congr 2
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Function.comp]
    constructor
    · rintro ⟨⟨hp, hpr⟩, hdvd⟩
      exact ⟨⟨hpr.one_lt.le, by omega⟩, ((Nat.modEq_iff_dvd' (by omega)).mpr hdvd), hpr⟩
    · rintro ⟨⟨h1, h2⟩, hmod, hpr⟩
      exact ⟨⟨by omega, hpr⟩, (Nat.modEq_iff_dvd' (by omega)).mp hmod⟩
  · intro a ha b hb he
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
    simp only at he
    omega

/-- The Bombieri-Vinogradov mean value bound for the difference sequence
`{N - p : p ≤ N prime}`, unconditional through `bvPi`. -/
private theorem bvSequence_piN (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 2 ≤ N →
      ∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊).filter
          (fun d => Nat.Coprime N d),
        |((((primeSequence N).filter (fun m => d ∣ m)).card : ℕ) : ℝ) -
          liD (N : ℝ) / (d.totient : ℝ)| ≤ K * N / Real.log N ^ A := by
  obtain ⟨B, hB, K, hK⟩ := bvPi A hA
  refine ⟨B, hB, |K|, abs_nonneg K, fun N hN => ?_⟩
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set a : ℕ → ℕ := fun d => if Nat.Coprime N d then N else 1 with ha
  have hacop : ∀ d, Nat.Coprime (a d) d := by
    intro d; simp only [ha]; split_ifs with h
    · exact h
    · exact Nat.coprime_one_left d
  have hbv := hK N hN2 a hacop (fun _ => (N : ℝ)) (fun _ => ⟨by positivity, le_rfl⟩)
  refine le_trans ?_ (le_trans hbv ?_)
  · have hEq : ∀ d ∈ (Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊).filter
        (fun d => Nat.Coprime N d),
      |((((primeSequence N).filter (fun m => d ∣ m)).card : ℕ) : ℝ) -
          liD (N : ℝ) / (d.totient : ℝ)|
        = |piAP (N : ℝ) d (a d) - liD (N : ℝ) / (d.totient : ℝ)| := by
      intro d hd
      rw [mem_filter] at hd
      have had : a d = N := by simp only [ha]; rw [if_pos hd.2]
      rw [had, card_dvd_primeSequence N d (by rw [Finset.mem_Icc] at hd; omega)]
      simp only [piAP, Nat.floor_natCast]
    calc ∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊).filter
            (fun d => Nat.Coprime N d),
          |((((primeSequence N).filter (fun m => d ∣ m)).card : ℕ) : ℝ) -
              liD (N : ℝ) / (d.totient : ℝ)|
        = ∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊).filter
            (fun d => Nat.Coprime N d),
          |piAP (N : ℝ) d (a d) - liD (N : ℝ) / (d.totient : ℝ)| :=
          sum_congr rfl hEq
      _ ≤ ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊,
          |piAP (N : ℝ) d (a d) - liD (N : ℝ) / (d.totient : ℝ)| :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
      (by positivity)

private theorem totient_mul_card_divisors_ge120 (q : ℕ) (hq : q ≠ 0) :
    q ≤ q.divisors.card * q.totient := by
  have hBpos : 0 < ∏ p ∈ q.primeFactors, (p - 1) :=
    Finset.prod_pos (fun p hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt)
  have h1 : q.totient * ∏ p ∈ q.primeFactors, p = q * ∏ p ∈ q.primeFactors, (p - 1) :=
    Nat.totient_mul_prod_primeFactors q
  have hcard : q.divisors.card = ∏ p ∈ q.primeFactors, (q.factorization p + 1) :=
    Nat.card_divisors hq
  have hterm : ∀ p ∈ q.primeFactors, p ≤ (q.factorization p + 1) * (p - 1) := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have hmem : p ∈ q.factorization.support := by
      rw [Nat.support_factorization]; exact hp
    have hk : 1 ≤ q.factorization p := by
      have h0 : q.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hmem
      omega
    have hsub : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
    have hsub1 : 1 ≤ p - 1 := by omega
    nlinarith [hk, hsub1, hsub]
  have hprod : ∏ p ∈ q.primeFactors, p
      ≤ ∏ p ∈ q.primeFactors, ((q.factorization p + 1) * (p - 1)) :=
    Finset.prod_le_prod hterm
  rw [Finset.prod_mul_distrib] at hprod
  have h2 : q * ∏ p ∈ q.primeFactors, (p - 1)
      ≤ (q.totient * ∏ p ∈ q.primeFactors, (q.factorization p + 1)) *
        ∏ p ∈ q.primeFactors, (p - 1) := by
    calc q * ∏ p ∈ q.primeFactors, (p - 1)
        = q.totient * ∏ p ∈ q.primeFactors, p := h1.symm
      _ ≤ q.totient * ((∏ p ∈ q.primeFactors, (q.factorization p + 1)) *
            ∏ p ∈ q.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ hprod
      _ = (q.totient * ∏ p ∈ q.primeFactors, (q.factorization p + 1)) *
            ∏ p ∈ q.primeFactors, (p - 1) := by ring
  have h3 : q ≤ q.totient * ∏ p ∈ q.primeFactors, (q.factorization p + 1) :=
    Nat.le_of_mul_le_mul_right h2 hBpos
  rw [hcard]
  calc q ≤ q.totient * ∏ p ∈ q.primeFactors, (q.factorization p + 1) := h3
    _ = (∏ p ∈ q.primeFactors, (q.factorization p + 1)) * q.totient := by ring

private theorem inv_totient_le120 (q : ℕ) (hq : 0 < q) :
    (1 : ℝ) / (q.totient : ℝ) ≤ (q.divisors.card : ℝ) / (q : ℝ) := by
  have hq0 : q ≠ 0 := by omega
  have hphi : (0 : ℝ) < (q.totient : ℝ) := by
    have : 0 < q.totient := Nat.totient_pos.mpr hq
    exact_mod_cast this
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hge : (q : ℝ) ≤ (q.divisors.card : ℝ) * (q.totient : ℝ) := by
    exact_mod_cast totient_mul_card_divisors_ge120 q hq0
  refine (div_le_div_iff₀ hphi hqR).mpr ?_
  simpa using hge

private theorem harmonic_sum_le120 (n : ℕ) :
    (∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
  have h := harmonic_le_one_add_log n
  have heq : (∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ)) = ((harmonic n : ℚ) : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [one_div]
  rw [heq]
  exact h

private theorem sum_inv_totient_le120 (Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q.totient : ℝ)) ≤
      (1 + Real.log (Q : ℝ)) ^ 2 := by
  rcases Nat.eq_zero_or_pos Q with hQ | hQ
  · rw [hQ]; simp
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hlogQ : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQ1
  have hA : ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q.totient : ℝ)
      ≤ ∑ q ∈ Finset.Icc 1 Q, (q.divisors.card : ℝ) / (q : ℝ) := by
    apply Finset.sum_le_sum
    intro q hq
    exact inv_totient_le120 q (Finset.mem_Icc.mp hq).1
  refine hA.trans ?_
  have hB : ∑ q ∈ Finset.Icc 1 Q, (q.divisors.card : ℝ) / (q : ℝ)
      = ∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ Finset.Icc 1 Q,
          (if d ∣ q then (1 : ℝ) / (q : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro q hq
    obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
    have hdiv : q.divisors = (Finset.Icc 1 Q).filter (fun d => d ∣ q) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hdvd, -⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega),
          le_trans (Nat.le_of_dvd (by omega) hdvd) hqQ⟩, hdvd⟩
      · rintro ⟨⟨hd1, -⟩, hdvd⟩
        exact ⟨hdvd, by omega⟩
    rw [hdiv, Finset.card_filter]
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases h : d ∣ q <;> simp [h]
  rw [hB, Finset.sum_comm]
  have hD : ∀ d ∈ Finset.Icc 1 Q,
      (∑ q ∈ Finset.Icc 1 Q, (if d ∣ q then (1 : ℝ) / (q : ℝ) else 0))
        ≤ (1 : ℝ) / (d : ℝ) * (1 + Real.log (Q : ℝ)) := by
    intro d hd
    obtain ⟨hd1, hdQ⟩ := Finset.mem_Icc.mp hd
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    let f : ℕ → ℕ := fun m => d * m
    have hinj : Set.InjOn f (Finset.Icc 1 (Q / d) : Set ℕ) := by
      intro a _ b _ hab
      have : d * a = d * b := hab
      exact Nat.mul_left_cancel (by omega) this
    have hsub : (Finset.Icc 1 Q).filter (fun q => d ∣ q) ⊆
        (Finset.Icc 1 (Q / d)).image f := by
      intro q hq
      obtain ⟨hqI, hdvd⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hqI
      have hdle : d ≤ q := Nat.le_of_dvd (by omega) hdvd
      have hq1' : 1 ≤ q / d := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < d)]
        simpa using hdle
      refine Finset.mem_image.mpr ⟨q / d, Finset.mem_Icc.mpr ⟨hq1', Nat.div_le_div_right hqQ⟩, ?_⟩
      exact Nat.mul_div_cancel' hdvd
    have hstep1 : ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => d ∣ q), (1 : ℝ) / (q : ℝ)
        ≤ ∑ m ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / (d * m : ℕ) := by
      have h1 : ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => d ∣ q), (1 : ℝ) / (q : ℝ)
          ≤ ∑ q ∈ (Finset.Icc 1 (Q / d)).image f, (1 : ℝ) / (q : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
      rwa [Finset.sum_image hinj] at h1
    have hstep2 : ∑ m ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / (d * m : ℕ)
        ≤ (1 / (d : ℝ)) * (∑ m ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / (m : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have heq : (1 : ℝ) / (d * m : ℕ) = (1 / (d : ℝ)) * (1 / (m : ℝ)) := by
        push_cast
        field_simp
      rw [heq]
    have hstep3 : (1 / (d : ℝ)) * (∑ m ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / (m : ℝ))
        ≤ (1 / (d : ℝ)) * (1 + Real.log ((Q / d : ℕ) : ℝ)) := by
      apply mul_le_mul_of_nonneg_left (harmonic_sum_le120 (Q / d))
      positivity
    have hstep4 : (1 / (d : ℝ)) * (1 + Real.log ((Q / d : ℕ) : ℝ))
        ≤ (1 / (d : ℝ)) * (1 + Real.log (Q : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases Nat.eq_zero_or_pos (Q / d) with h0 | h0
      · rw [h0]
        simp only [Nat.cast_zero, Real.log_zero]
        linarith
      · have hpos : (0 : ℝ) < ((Q / d : ℕ) : ℝ) := by exact_mod_cast h0
        have hle : ((Q / d : ℕ) : ℝ) ≤ (Q : ℝ) := by
          exact_mod_cast Nat.div_le_self Q d
        linarith [Real.log_le_log hpos hle]
    calc ∑ q ∈ Finset.Icc 1 Q, (if d ∣ q then (1 : ℝ) / (q : ℝ) else 0)
        = ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => d ∣ q), (1 : ℝ) / (q : ℝ) :=
          (Finset.sum_filter ..).symm
      _ ≤ _ := hstep1
      _ ≤ _ := hstep2
      _ ≤ _ := hstep3
      _ ≤ _ := hstep4
  refine (Finset.sum_le_sum hD).trans ?_
  have hE : ∑ d ∈ Finset.Icc 1 Q, (1 / (d : ℝ)) * (1 + Real.log (Q : ℝ))
      = (∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ)) * (1 + Real.log (Q : ℝ)) :=
    (Finset.sum_mul ..).symm
  rw [hE]
  have hH : (∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ)) ≤ 1 + Real.log (Q : ℝ) :=
    harmonic_sum_le120 Q
  have hc : (0 : ℝ) ≤ 1 + Real.log (Q : ℝ) := by linarith
  nlinarith [hH, hc]

/-- `pi N` as the `q = 1` count of the lab's Bombieri-Vinogradov port. -/
private theorem primeCounting_eq_piAP (N : ℕ) :
    (Nat.primeCounting N : ℝ) = piAP (N : ℝ) 1 1 := by
  unfold piAP piN
  rw [Nat.floor_natCast]
  congr 1
  rw [Nat.primeCounting, ← Nat.primesBelow_card_eq_primeCounting']
  congr 1
  ext n
  simp only [Nat.primesBelow, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc,
    Nat.mod_one, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h2.one_lt.le, by omega⟩, h2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, h3⟩

/-- The prime number theorem with a fifth log power saving, in the `liD` form. -/
private theorem primeCounting_sub_liD :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 2 ≤ N →
      1 ≤ Real.sqrt (N : ℝ) / Real.log (N : ℝ) ^ B →
      |(Nat.primeCounting N : ℝ) - liD (N : ℝ)| ≤ K * N / Real.log N ^ (5 : ℝ) := by
  obtain ⟨B, hB, K, hK⟩ := pi_sub_liD 5 (by norm_num)
  refine ⟨B, hB, |K|, abs_nonneg K, fun N hN hQ => ?_⟩
  have h := hK (N : ℝ) (by exact_mod_cast hN) hQ (N : ℝ) (by positivity) le_rfl
  rw [primeCounting_eq_piAP]
  refine h.trans ?_
  have hnum : K * (N : ℝ) ≤ |K| * (N : ℝ) :=
    mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
  have hden : (0 : ℝ) < Real.log (N : ℝ) ^ (5 : ℝ) :=
    Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < N))) 5
  exact div_le_div_of_nonneg_right hnum hden.le

/-- Every modulus dividing the product of the primes of `PS N 0 z` is coprime to `N`. -/
private theorem coprime_of_dvd_prod_PS (N d : ℕ) (z : ℝ)
    (hd : d ∣ ∏ p ∈ Wu41.PS N 0 z, p) : d.Coprime N := by
  have hprod : (∏ p ∈ Wu41.PS N 0 z, p).Coprime N := by
    apply Nat.Coprime.prod_left
    intro p hp
    exact (Wu41.mem_PS.mp hp).2.2.2
  exact Nat.Coprime.coprime_dvd_left hd hprod

end Helpers120

section Leaf120
open LeanLab.PNTPort.BVMax

/-- LEAF: Wu 2004 page 6 Lemma 2.3, the Bombieri Vinogradov theorem, at the level
N to the half over log N to the B on page 38: for B large the remainder sum of the
linear sieve is at most eta Theta N for N large. Class MEDIUM. -/
theorem remainder_piN_small :
    ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 < B ∧ ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N →
        ∑ d ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B⌋₊).filter
            (fun d => Squarefree d ∧ d ∣ ∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), p),
            |(#((primeSequence N).filter (fun a => d ∣ a)) : ℝ) -
              (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|
          ≤ η * Θ N := by
  intro η hη
  obtain ⟨Bv, hBv, Kv, hKv0, hbv⟩ := bvSequence_piN 3 (by norm_num)
  obtain ⟨Bp, hBp, Kp, hKp0, hpi⟩ := primeCounting_sub_liD
  have htwin : 0 < LeanLab.ChenExplicit.twinC := LeanLab.ChenExplicit.twinC_pos
  set c : ℝ := η * LeanLab.ChenExplicit.twinC / 2 with hcdef
  have hcpos : 0 < c := by positivity
  set B : ℝ := max Bv Bp with hBdef
  have hB : 0 < B := lt_of_lt_of_le hBv (le_max_left _ _)
  have hBvB : Bv ≤ B := le_max_left _ _
  have ev1 : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ^ Bp ≤ Real.sqrt N := by
    have h := (isLittleO_log_rpow_rpow_atTop Bp (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (by norm_num : (0 : ℝ) < 1)
    have h2 : ∀ᶠ x : ℝ in atTop, Real.log x ^ Bp ≤ Real.sqrt x := by
      filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
      have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hl _),
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hx
      rw [Real.sqrt_eq_rpow]; exact hx
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h2
  have ev2 : ∀ᶠ N : ℕ in atTop, (Kv + 4 * Kp) / c ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop _)
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (ev1.and (ev2.and (eventually_ge_atTop 3)))
  refine ⟨B, hB, N0, fun N hEven hN => ?_⟩
  obtain ⟨e1, e2, e3⟩ := hN0 N hN
  have hNR : (3 : ℝ) ≤ N := by exact_mod_cast e3
  have hNpos : (0 : ℝ) < N := by linarith
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have hlog1 : 1 ≤ Real.log N := by
    have h := Real.log_three_near_10
    rw [abs_le] at h
    have h3' : Real.log 3 ≤ Real.log N := Real.log_le_log (by norm_num) hNR
    nlinarith [h.1]
  have hlogB : 0 < Real.log N ^ B := Real.rpow_pos_of_pos hlog _
  have hlogBv : 0 < Real.log N ^ Bv := Real.rpow_pos_of_pos hlog _
  have hlogBp : 0 < Real.log N ^ Bp := Real.rpow_pos_of_pos hlog _
  have hlog2 : 0 < Real.log N ^ 2 := by positivity
  have hlog3 : 0 < Real.log N ^ 3 := by positivity
  have hQp : 1 ≤ Real.sqrt (N : ℝ) / Real.log N ^ Bp := by
    rw [le_div_iff₀ hlogBp, one_mul]; exact e1
  set Q : ℕ := ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B⌋₊ with hQdef
  have hQQb : Q ≤ ⌊Real.sqrt (N : ℝ) / Real.log N ^ Bv⌋₊ := by
    have hmono : (N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B ≤
        Real.sqrt (N : ℝ) / Real.log N ^ Bv := by
      rw [Real.sqrt_eq_rpow]
      exact div_le_div_of_nonneg_left (by positivity) hlogBv
        (Real.rpow_le_rpow_of_exponent_le hlog1 hBvB)
    rw [hQdef]
    exact Nat.floor_le_floor hmono
  set S : Finset ℕ := (Finset.Icc 1 Q).filter
    (fun d => Squarefree d ∧ d ∣ ∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), p) with hSdef
  have hSsub : S ⊆ (Finset.Icc 1 ⌊Real.sqrt (N : ℝ) / Real.log N ^ Bv⌋₊).filter
      (fun d => Nat.Coprime N d) := by
    intro d hd
    simp only [hSdef, Finset.mem_filter, Finset.mem_Icc] at hd
    obtain ⟨⟨hd1, hdQ⟩, -, hddvd⟩ := hd
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hd1, le_trans hdQ hQQb⟩,
        (coprime_of_dvd_prod_PS N d _ hddvd).symm⟩
  have hbound1 : ∑ d ∈ S, |(#((primeSequence N).filter (fun a => d ∣ a)) : ℝ) -
        liD (N : ℝ) / (d.totient : ℝ)| ≤ Kv * N / Real.log N ^ 3 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSsub
      (fun _ _ _ => abs_nonneg _)) ?_
    have h := hbv N (by omega)
    have h3eq : Real.log (N : ℝ) ^ (3 : ℝ) = Real.log N ^ 3 := Real.rpow_natCast _ 3
    rwa [h3eq] at h
  have hQle : (Q : ℝ) ≤ N := by
    rw [hQdef]
    have hlB : 1 ≤ Real.log N ^ B := Real.one_le_rpow hlog1 hB.le
    have hsq : (N : ℝ) ^ (1 / 2 : ℝ) ≤ N :=
      Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
    have hpos : 0 ≤ (N : ℝ) ^ (1 / 2 : ℝ) / Real.log N ^ B := by positivity
    calc (⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B⌋₊ : ℝ)
        ≤ (N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B := Nat.floor_le hpos
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) / 1 := div_le_div_of_nonneg_left (by positivity) one_pos hlB
      _ ≤ N := by rw [div_one]; exact hsq
  have hSQ : ∑ d ∈ S, (1 : ℝ) / (d.totient : ℝ) ≤ 4 * Real.log N ^ 2 := by
    have h1 : ∑ d ∈ S, (1 : ℝ) / (d.totient : ℝ) ≤
        ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d.totient : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => by positivity)
    have h2 := sum_inv_totient_le120 Q
    have hlQ : Real.log (Q : ℝ) ≤ Real.log N := by
      rcases Nat.eq_zero_or_pos Q with h0 | h0
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; exact hlog.le
      · exact Real.log_le_log (by exact_mod_cast h0) hQle
    have hlQ0 : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
    have h3 : (1 + Real.log (Q : ℝ)) ^ 2 ≤ 4 * Real.log N ^ 2 := by nlinarith
    linarith
  have hEp : |liD (N : ℝ) - (Nat.primeCounting N : ℝ)| ≤ Kp * N / Real.log N ^ 5 := by
    have h := hpi N (by omega) hQp
    rw [abs_sub_comm] at h
    have h5eq : Real.log (N : ℝ) ^ (5 : ℝ) = Real.log N ^ 5 := Real.rpow_natCast _ 5
    rwa [h5eq] at h
  have hterm : ∀ d ∈ S, |(#((primeSequence N).filter (fun a => d ∣ a)) : ℝ) -
        (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|
      ≤ |(#((primeSequence N).filter (fun a => d ∣ a)) : ℝ) -
          liD (N : ℝ) / (d.totient : ℝ)|
        + |liD (N : ℝ) - (Nat.primeCounting N : ℝ)| * (1 / (d.totient : ℝ)) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.filter_subset _ _ hd)).1
    have hphi : (0 : ℝ) < (d.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hd1
    have heq : liD (N : ℝ) / (d.totient : ℝ) - (Nat.primeCounting N : ℝ) / (d.totient : ℝ) =
        (liD (N : ℝ) - (Nat.primeCounting N : ℝ)) * (1 / (d.totient : ℝ)) := by ring
    calc |(#((primeSequence N).filter (fun a => d ∣ a)) : ℝ) -
          (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|
        ≤ |(#((primeSequence N).filter (fun a => d ∣ a)) : ℝ) -
            liD (N : ℝ) / (d.totient : ℝ)| +
          |liD (N : ℝ) / (d.totient : ℝ) -
            (Nat.primeCounting N : ℝ) / (d.totient : ℝ)| := abs_sub_le _ _ _
      _ = _ := by
          rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (d.totient : ℝ))]
  have hmain : ∑ d ∈ S, |(#((primeSequence N).filter (fun a => d ∣ a)) : ℝ) -
        (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|
      ≤ ∑ d ∈ S, |(#((primeSequence N).filter (fun a => d ∣ a)) : ℝ) -
            liD (N : ℝ) / (d.totient : ℝ)|
        + |liD (N : ℝ) - (Nat.primeCounting N : ℝ)| * ∑ d ∈ S, (1 / (d.totient : ℝ)) := by
    calc ∑ d ∈ S, |(#((primeSequence N).filter (fun a => d ∣ a)) : ℝ) -
          (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|
        ≤ ∑ d ∈ S, (|(#((primeSequence N).filter (fun a => d ∣ a)) : ℝ) -
              liD (N : ℝ) / (d.totient : ℝ)|
            + |liD (N : ℝ) - (Nat.primeCounting N : ℝ)| * (1 / (d.totient : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = ∑ d ∈ S, |(#((primeSequence N).filter (fun a => d ∣ a)) : ℝ) -
              liD (N : ℝ) / (d.totient : ℝ)|
            + ∑ d ∈ S, |liD (N : ℝ) - (Nat.primeCounting N : ℝ)| * (1 / (d.totient : ℝ)) :=
          Finset.sum_add_distrib
      _ = _ := by rw [Finset.mul_sum]
  refine hmain.trans ?_
  have hstep1 : ∑ d ∈ S, |(#((primeSequence N).filter (fun a => d ∣ a)) : ℝ) -
          liD (N : ℝ) / (d.totient : ℝ)|
        + |liD (N : ℝ) - (Nat.primeCounting N : ℝ)| * ∑ d ∈ S, (1 / (d.totient : ℝ))
      ≤ Kv * N / Real.log N ^ 3 +
        (Kp * N / Real.log N ^ 5) * (4 * Real.log N ^ 2) := by
    refine add_le_add hbound1 ?_
    have hE0 : (0 : ℝ) ≤ |liD (N : ℝ) - (Nat.primeCounting N : ℝ)| := abs_nonneg _
    have h4 : (0 : ℝ) ≤ 4 * Real.log N ^ 2 := by positivity
    calc |liD (N : ℝ) - (Nat.primeCounting N : ℝ)| * ∑ d ∈ S, (1 / (d.totient : ℝ))
        ≤ |liD (N : ℝ) - (Nat.primeCounting N : ℝ)| * (4 * Real.log N ^ 2) :=
          mul_le_mul_of_nonneg_left hSQ hE0
      _ ≤ (Kp * N / Real.log N ^ 5) * (4 * Real.log N ^ 2) :=
          mul_le_mul_of_nonneg_right hEp h4
  have harith : Kv * N / Real.log N ^ 3 +
        (Kp * N / Real.log N ^ 5) * (4 * Real.log N ^ 2) =
      (Kv + 4 * Kp) * N / Real.log N ^ 3 := by
    field_simp
  rw [harith] at hstep1
  refine hstep1.trans ?_
  have hc' : Kv + 4 * Kp ≤ c * Real.log N := by
    have h := (div_le_iff₀ hcpos).mp e2
    linarith
  have hA : (Kv + 4 * Kp) * N / Real.log N ^ 3 ≤ c * N / Real.log N ^ 2 := by
    rw [div_le_div_iff₀ hlog3 hlog2]
    have h1 : (Kv + 4 * Kp) * (N : ℝ) ≤ (c * Real.log N) * (N : ℝ) :=
      mul_le_mul_of_nonneg_right hc' (by positivity)
    calc ((Kv + 4 * Kp) * (N : ℝ)) * Real.log N ^ 2
        ≤ ((c * Real.log N) * (N : ℝ)) * Real.log N ^ 2 :=
          mul_le_mul_of_nonneg_right h1 hlog2.le
      _ = (c * (N : ℝ)) * Real.log N ^ 3 := by ring
  refine hA.trans ?_
  have hof := LeanLab.ChenExplicit.one_le_oddFactor N
  have hT : LeanLab.ChenExplicit.twinC * N / Real.log N ^ 2 ≤
      oddFactor N * LeanLab.ChenExplicit.twinC * N / Real.log N ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hof
      (by positivity : (0 : ℝ) ≤ LeanLab.ChenExplicit.twinC * (N : ℝ))
    refine div_le_div_of_nonneg_right ?_ hlog2.le
    calc LeanLab.ChenExplicit.twinC * (N : ℝ)
        = 1 * (LeanLab.ChenExplicit.twinC * (N : ℝ)) := by ring
      _ ≤ oddFactor N * (LeanLab.ChenExplicit.twinC * (N : ℝ)) := h1
      _ = oddFactor N * LeanLab.ChenExplicit.twinC * (N : ℝ) := by ring
  have hc2 : c * N / Real.log N ^ 2 =
      (η / 2) * (LeanLab.ChenExplicit.twinC * N / Real.log N ^ 2) := by
    rw [hcdef]; ring
  have hT2 : η * Θ N =
      η * (oddFactor N * LeanLab.ChenExplicit.twinC * N / Real.log N ^ 2) := by
    rw [Θ, CN]
  rw [hc2, hT2]
  calc (η / 2) * (LeanLab.ChenExplicit.twinC * N / Real.log N ^ 2)
      ≤ η * (LeanLab.ChenExplicit.twinC * N / Real.log N ^ 2) := by
        have hx : (0 : ℝ) ≤ LeanLab.ChenExplicit.twinC * (N : ℝ) / Real.log N ^ 2 := by
          positivity
        nlinarith [hη, hx]
    _ ≤ η * (oddFactor N * LeanLab.ChenExplicit.twinC * N / Real.log N ^ 2) :=
        mul_le_mul_of_nonneg_left hT hη.le

end Leaf120

/-- Assembly of Wu 2004 page 38: Lemma 2.2 at size pi of N with Lemma 2.3. -/
theorem main0Pi_lower_of_leaves (F f : ℝ → ℝ) (h : IsLinearSieve F f) :
    ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 < B ∧ ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N →
        (Nat.primeCounting N : ℝ) *
            (∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), (1 - 1 / ((p : ℝ) - 1))) *
            f (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (1 : ℕ)) /
              log ((N : ℝ) ^ kappa1))
          - η * Θ N ≤ sieveTerms N 0 := by
  intro η hη
  obtain ⟨B, hB, N1, hN1⟩ := remainder_piN_small (η / 2) (by positivity)
  obtain ⟨N0, hN0⟩ := linear_sieve_piN F f h (η / 2) (by positivity) B hB
  refine ⟨B, hB, max N0 N1, fun N hE hN => ?_⟩
  have h1 := hN0 N hE (le_trans (le_max_left _ _) hN)
  have h2 := hN1 N hE (le_trans (le_max_right _ _) hN)
  linarith

end LeanLab.ChenDoubleSieve.Feed1122.S120

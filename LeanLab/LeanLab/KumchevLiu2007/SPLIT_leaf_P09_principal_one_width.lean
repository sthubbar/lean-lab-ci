import LeanLab.KumchevLiu2007.SPLIT_P09_principal_one_width

/-!
Split leaves for the principal distinct semiprime one-width energy bound.
The centered coefficient is the distinct semiprime indicator with the smooth
model subtracted. The leaves bound the low and the middle frequency band
energies of the weight part and of the model part separately; the assembly
combines them by Mellin windowing at the enlarged cutoff.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.BHP1997.Gallagher605
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF. Step 1 of the split proof. The low frequency band on the weight
side: for sufficiently large X, with Y = windowY X ε and P = (log X) ^ B,
the mean square of the Dirichlet polynomial of the distinct semiprime
indicator over frequencies of absolute value at most P to the 64 is at most
one quarter of Y times P to the minus 4. -/
theorem leaf_P09_principal_low_weight (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop,
      (∫ t in Icc (-((Real.log X ^ B) ^ (64 : ℕ))) ((Real.log X ^ B) ^ (64 : ℕ)),
        ‖logPolynomial (squareWindow (windowY X ε))
          (fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m)) t‖ ^ 2) ≤
        (windowY X ε / 4) * (Real.log X ^ B) ^ (-4 : ℤ) := by
  sorry

/-- LEAF. Step 2 of the split proof. The low frequency band on the model
side: for sufficiently large X, with Y = windowY X ε, P = (log X) ^ B and
the smooth model coefficient built from f2Weight at the cutoff
Task506b.z0 X B ε, the mean square of the model Dirichlet polynomial over
frequencies of absolute value at most P to the 64 is at most one quarter of
Y times P to the minus 4. -/
theorem leaf_P09_principal_low_model (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop,
      (∫ t in Icc (-((Real.log X ^ B) ^ (64 : ℕ))) ((Real.log X ^ B) ^ (64 : ℕ)),
        ‖logPolynomial (squareWindow (windowY X ε))
          (fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
            1 / Real.log (m : ℝ) : ℝ) : ℂ)) t‖ ^ 2) ≤
        (windowY X ε / 4) * (Real.log X ^ B) ^ (-4 : ℤ) := by
  sorry

/-- LEAF. Step 3 of the split proof. The middle frequency band on the
weight side, the hard step: for sufficiently large X, with Y = windowY X ε,
P = (log X) ^ B and the enlarged cutoff
T' = highCutoff Y P * P ^ 2, the mean square of the distinct semiprime
indicator Dirichlet polynomial over frequencies in Icc (-T') T' outside the
low band Icc (-P^64) (P^64) is at most one quarter of Y times P to the
minus 4. -/
theorem leaf_P09_principal_middle_weight (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop,
      (∫ t in Icc (-(highCutoff (windowY X ε) (Real.log X ^ B) * (Real.log X ^ B) ^ 2))
                  (highCutoff (windowY X ε) (Real.log X ^ B) * (Real.log X ^ B) ^ 2) \
                Icc (-((Real.log X ^ B) ^ (64 : ℕ))) ((Real.log X ^ B) ^ (64 : ℕ)),
        ‖logPolynomial (squareWindow (windowY X ε))
          (fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m)) t‖ ^ 2) ≤
        (windowY X ε / 4) * (Real.log X ^ B) ^ (-4 : ℤ) := by
  sorry

private lemma continuous_logPolynomial_norm_sq_p09w (S : Finset ℕ) (c : ℕ → ℂ) :
    Continuous (fun t : ℝ => ‖logPolynomial S c t‖ ^ 2) := by
  have hc : Continuous (fun t : ℝ => logPolynomial S c t) := by
    unfold logPolynomial LeanLab.PNTPort.LargeSieve.e
    fun_prop
  exact (hc.norm).pow 2


private theorem model_weighted_poly_energy_p09w
    (Y T P64 : ℝ) (w : ℕ → ℝ)
    (hY4 : 4 ≤ Real.sqrt Y)
    (hTpos : 0 < T) (hP64pos : 0 < P64) (hP64leT : P64 ≤ T)
    (hTleR : T ≤ Real.sqrt Y)
    (hsmallT : T ≤ (2 / 3) * (((squareWindow Y).min' (squareWindow_nonempty_k7q2 hY4) : ℝ) - 1))
    (hw0 : ∀ m ∈ squareWindow Y, 0 ≤ w m)
    (hw2 : ∀ m ∈ squareWindow Y, w m ≤ 2)
    (hwmono : ∀ m ∈ squareWindow Y, ∀ l ∈ squareWindow Y, m ≤ l → w m ≤ w l) :
    (∫ t in (Set.Icc (-T) T \ Set.Icc (-P64) P64),
      ‖∑ m ∈ squareWindow Y, ((w m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t)‖ ^ 2)
      ≤ 2 * (66 * Real.sqrt Y) ^ 2 / P64 := by
  classical
  let S := squareWindow Y
  let R := Real.sqrt Y
  have hRpos : 0 < R := by dsimp [R]; linarith
  have hne : S.Nonempty := squareWindow_nonempty_k7q2 hY4
  let a : ℕ := S.min' hne
  let b : ℕ := S.max' hne
  have hS_eq : S = Finset.Icc a b := squareWindow_eq_Icc_k7q2 hY4
  have hS_eq' : squareWindow Y = Finset.Icc a b := by simpa [S] using hS_eq
  have ha_mem : a ∈ S := Finset.min'_mem S hne
  have hb_mem : b ∈ S := Finset.max'_mem S hne
  have hmem_info : ∀ m ∈ S, R / 2 ≤ (m : ℝ) ∧ (m : ℝ) < R := by
    intro m hm
    have hm' := hm
    simp only [S, squareWindow, Finset.mem_filter, Finset.mem_range] at hm'
    exact ⟨hm'.2.1, hm'.2.2⟩
  have haR : R / 2 ≤ (a : ℝ) := (hmem_info a ha_mem).1
  have hbR : (b : ℝ) < R := (hmem_info b hb_mem).2
  have ha2 : 2 ≤ a := by
    have h2 : (2 : ℝ) ≤ (a : ℝ) := by linarith
    exact_mod_cast h2
  have hab : a ≤ b := Finset.min'_le S b hb_mem
  have hb_lt_2a : b < 2 * a := by
    have hreal : (b : ℝ) < 2 * (a : ℝ) := by linarith
    exact_mod_cast hreal
  have hb_le : b ≤ 2 * a - 1 := by omega
  have hw0I : ∀ m ∈ Finset.Icc a b, 0 ≤ w m := by
    intro m hm
    apply hw0 m
    rw [hS_eq']
    exact hm
  have hw2I : ∀ m ∈ Finset.Icc a b, w m ≤ 2 := by
    intro m hm
    apply hw2 m
    rw [hS_eq']
    exact hm
  have hwmonoI : ∀ m ∈ Finset.Icc a b, ∀ l ∈ Finset.Icc a b, m ≤ l → w m ≤ w l := by
    intro m hm l hl hml
    apply hwmono m _ l _ hml
    · rw [hS_eq']; exact hm
    · rw [hS_eq']; exact hl
  have hbound_pos : ∀ u : ℝ, 0 < u → u ≤ T → 
      ‖∑ m ∈ S, ((w m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * u)‖ ≤ 66 * R / u := by
    intro u hu huT
    have hsmallu : u ≤ (2 / 3) * ((a : ℝ) - 1) := le_trans huT hsmallT
    have hphase : (∑ m ∈ S, ((w m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * u)) =
        ∑ m ∈ Finset.Icc a b, ((w m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (u * Real.log (m : ℝ)) := by
      dsimp [S]
      rw [hS_eq']
      apply Finset.sum_congr rfl
      intro m hm
      congr 2
      ring
    rw [hphase]
    by_cases hwhole : b + 2 ≤ 2 * a
    · have habel := abel_weighted_sum_le_x4f9 (a := a) (b := b) (t := u) (w := w)
        ha2 hab hwhole hsmallu hu hw0I hwmonoI hw2I
      refine habel.trans ?_
      have hbRle : (b : ℝ) ≤ R := le_of_lt hbR
      calc
        64 * (b : ℝ) / u ≤ 64 * R / u := by gcongr
        _ ≤ 66 * R / u := by
              have hRu : 0 ≤ R / u := by positivity
              have : (64 : ℝ) * (R / u) ≤ 66 * (R / u) := by nlinarith
              simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using this
    · have hb_eq : b = 2 * a - 1 := by omega
      have hbpos : 1 ≤ b := by omega
      have hablo : a ≤ b - 1 := by omega
      have hcondlo : (b - 1) + 2 ≤ 2 * a := by omega
      have hw0lo : ∀ m ∈ Finset.Icc a (b - 1), 0 ≤ w m := by
        intro m hm
        apply hw0I m
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, by
          have := (Finset.mem_Icc.mp hm).2; omega⟩
      have hw2lo : ∀ m ∈ Finset.Icc a (b - 1), w m ≤ 2 := by
        intro m hm
        apply hw2I m
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, by
          have := (Finset.mem_Icc.mp hm).2; omega⟩
      have hwmonolo : ∀ m ∈ Finset.Icc a (b - 1), ∀ l ∈ Finset.Icc a (b - 1),
          m ≤ l → w m ≤ w l := by
        intro m hm l hl hml
        have hmI := Finset.mem_Icc.mp hm
        have hlI := Finset.mem_Icc.mp hl
        apply hwmonoI m (Finset.mem_Icc.mpr ⟨hmI.1, by omega⟩)
          l (Finset.mem_Icc.mpr ⟨hlI.1, by omega⟩) hml
      have habel := abel_weighted_sum_le_x4f9 (a := a) (b := b - 1) (t := u) (w := w)
        ha2 hablo hcondlo hsmallu hu hw0lo hwmonolo hw2lo
      let term : ℕ → ℂ := fun m => ((w m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (u * Real.log (m : ℝ))
      have hsplit : ∑ m ∈ Finset.Icc a b, term m =
          (∑ m ∈ Finset.Icc a (b - 1), term m) + term b := by
        have hb1 : b - 1 + 1 = b := by omega
        have h := Finset.sum_Icc_succ_top (a := a) (b := b - 1)
          (by omega : a ≤ b - 1 + 1) term
        simpa [hb1] using h
      have hlower : ‖∑ m ∈ Finset.Icc a (b - 1), term m‖ ≤ 64 * ((b - 1 : ℕ) : ℝ) / u := habel
      have htop : ‖term b‖ ≤ 2 := by
        have hwb0 : 0 ≤ w b := hw0 b hb_mem
        have hwb2 : w b ≤ 2 := hw2 b hb_mem
        dsimp [term]
        rw [norm_mul, LeanLab.PNTPort.LargeSieve.norm_e, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hwb0]
        exact hwb2
      have hsum_norm : ‖∑ m ∈ Finset.Icc a b, term m‖ ≤
          ‖∑ m ∈ Finset.Icc a (b - 1), term m‖ + ‖term b‖ := by
        rw [hsplit]
        exact norm_add_le _ _
      have htop_le : (2 : ℝ) ≤ 2 * R / u := by
        have huR : u ≤ R := le_trans huT hTleR
        rw [le_div_iff₀ hu]
        linarith
      have hlole : 64 * ((b - 1 : ℕ) : ℝ) / u ≤ 64 * R / u := by
        have hb1R : ((b - 1 : ℕ) : ℝ) ≤ R := by
          have hcast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
            rw [Nat.cast_sub hbpos]; norm_num
          linarith
        gcongr
      calc
        ‖∑ m ∈ Finset.Icc a b, term m‖
            ≤ 64 * ((b - 1 : ℕ) : ℝ) / u + 2 := by linarith
        _ ≤ 64 * R / u + 2 * R / u := by linarith
        _ = 66 * R / u := by ring
  have hconj_neg : ∀ u : ℝ,
      (∑ m ∈ S, ((w m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * (-u))) =
        starRingEnd ℂ (∑ m ∈ S, ((w m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * u)) := by
    intro u
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [map_mul, Complex.conj_ofReal]
    congr 2
    rw [show Real.log (m : ℝ) * (-u) = -(Real.log (m : ℝ) * u) by ring,
      LeanLab.PNTPort.LargeSieve.e_neg]
  have hpoint : ∀ t : ℝ, t ≠ 0 → |t| ≤ T →
      ‖∑ m ∈ S, ((w m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t)‖ ≤ 66 * R / |t| := by
    intro t ht0 htT
    rcases lt_or_gt_of_ne ht0 with htneg | htpos
    · have hupos : 0 < -t := by linarith
      have huT : -t ≤ T := by
        have h := htT
        rwa [abs_of_neg htneg] at h
      have hb := hbound_pos (-t) hupos huT
      have heq : ‖∑ m ∈ S, ((w m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t)‖ =
          ‖∑ m ∈ S, ((w m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * (-t))‖ := by
        have hh := congrArg norm (hconj_neg t)
        rw [Complex.norm_conj] at hh
        exact hh.symm
      rw [heq]
      simpa [abs_of_neg htneg] using hb
    · have htT' : t ≤ T := by
        have h := htT
        rwa [abs_of_pos htpos] at h
      have hb := hbound_pos t htpos htT'
      simpa [abs_of_pos htpos] using hb
  let f : ℝ → ℝ := fun t =>
    ‖∑ m ∈ S, ((w m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t)‖ ^ 2
  have hfcont : Continuous f := by
    have : f = fun t : ℝ => ‖logPolynomial S (fun m => ((w m : ℝ) : ℂ)) t‖ ^ 2 := by
      funext t
      rfl
    rw [this]
    exact continuous_logPolynomial_norm_sq_p09w S _
  have hfnonneg : ∀ t : ℝ, 0 ≤ f t := fun t => sq_nonneg _
  have hfeven : ∀ t : ℝ, f (-t) = f t := by
    intro t
    dsimp [f]
    rw [hconj_neg t, Complex.norm_conj]
  have hIle := setIntegral_abs_band_le_two_k7q2 hP64pos hP64leT hfcont hfnonneg
  have hIcc_pos_eq : (∫ t in Set.Icc P64 T, f t) = ∫ t in P64..T, f t := by
    rw [intervalIntegral.integral_of_le hP64leT, integral_Icc_eq_integral_Ioc]
  have hpos_int : (∫ t in Set.Icc P64 T, f t) ≤ (66 * R) ^ 2 / P64 := by
    rw [hIcc_pos_eq]
    let g : ℝ → ℝ := fun t => (66 * R) ^ 2 / t ^ 2
    have hgcont : ContinuousOn g (Set.Icc P64 T) := by
      apply ContinuousOn.div continuousOn_const (continuousOn_pow 2)
      intro t ht
      have htpos : 0 < t := lt_of_lt_of_le hP64pos ht.1
      exact pow_ne_zero 2 htpos.ne'
    have hfint : IntervalIntegrable f MeasureTheory.volume P64 T :=
      hfcont.intervalIntegrable _ _
    have hgcont' : ContinuousOn g (Set.uIcc P64 T) := by
      rwa [Set.uIcc_of_le hP64leT]
    have hgint : IntervalIntegrable g MeasureTheory.volume P64 T :=
      hgcont'.intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on hP64leT hfint hgint
      (fun t ht => by
        have htpos : 0 < t := lt_of_lt_of_le hP64pos ht.1
        have htT : t ≤ T := ht.2
        have hpt := hpoint t htpos.ne' (by rw [abs_of_pos htpos]; exact htT)
        dsimp [f, g]
        rw [abs_of_pos htpos] at hpt
        have hpow := pow_le_pow_left₀ (norm_nonneg _) hpt 2
        have hrewrite : (66 * R / t) ^ 2 = (66 * R) ^ 2 / t ^ 2 := by ring
        exact hrewrite ▸ hpow)
    refine hmono.trans ?_
    have hg_eval : (∫ t in P64..T, g t) = (66 * R) ^ 2 * (1 / P64 - 1 / T) := by
      have hg_eq : g = fun t : ℝ => (66 * R) ^ 2 * (1 / t ^ 2) := by
        funext t; dsimp [g]; ring
      rw [hg_eq, intervalIntegral.integral_const_mul,
        interval_integral_inv_sq_x4f9 hP64pos hP64leT]
    rw [hg_eval]
    have hcoef : 0 ≤ (66 * R) ^ 2 := by positivity
    have hsub : (1 / P64 - 1 / T) ≤ 1 / P64 := by
      have : 0 ≤ 1 / T := by positivity
      linarith
    calc
      (66 * R) ^ 2 * (1 / P64 - 1 / T) ≤ (66 * R) ^ 2 * (1 / P64) :=
        mul_le_mul_of_nonneg_left hsub hcoef
      _ = (66 * R) ^ 2 / P64 := by ring
  have hneg_int : (∫ t in Set.Icc (-T) (-P64), f t) ≤ (66 * R) ^ 2 / P64 := by
    have hIcc_eq : (∫ t in Set.Icc (-T) (-P64), f t) = ∫ t in (-T)..(-P64), f t := by
      have hle : -T ≤ -P64 := by linarith
      rw [intervalIntegral.integral_of_le hle, integral_Icc_eq_integral_Ioc]
    rw [hIcc_eq]
    have hcomp := intervalIntegral.integral_comp_neg (a := P64) (b := T) (f := f)
    have hfun : (fun u : ℝ => f (-u)) = f := funext hfeven
    rw [← hcomp, hfun, ← hIcc_pos_eq]
    exact hpos_int
  calc
    (∫ t in (Set.Icc (-T) T \ Set.Icc (-P64) P64),
      ‖∑ m ∈ squareWindow Y, ((w m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t)‖ ^ 2)
        = ∫ t in (Set.Icc (-T) T \ Set.Icc (-P64) P64), f t := by
          rfl
    _ ≤ (∫ t in Set.Icc P64 T, f t) + (∫ t in Set.Icc (-T) (-P64), f t) := hIle
    _ ≤ (66 * R) ^ 2 / P64 + (66 * R) ^ 2 / P64 := add_le_add hpos_int hneg_int
    _ = 2 * (66 * R) ^ 2 / P64 := by ring

/-- LEAF. Step 4 of the split proof. The middle frequency band on the model
side: for sufficiently large X, with Y = windowY X ε, P = (log X) ^ B, the
smooth model coefficient built from f2Weight at the cutoff Task506b.z0 X B ε
and the enlarged cutoff T' = highCutoff Y P * P ^ 2, the mean square of the
model Dirichlet polynomial over frequencies in Icc (-T') T' outside the low
band Icc (-P^64) (P^64) is at most one quarter of Y times P to the minus 4.
This is the summation by parts step for the smooth coefficient. -/
theorem leaf_P09_principal_middle_model (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop,
      (∫ t in Icc (-(highCutoff (windowY X ε) (Real.log X ^ B) * (Real.log X ^ B) ^ 2))
                  (highCutoff (windowY X ε) (Real.log X ^ B) * (Real.log X ^ B) ^ 2) \
                Icc (-((Real.log X ^ B) ^ (64 : ℕ))) ((Real.log X ^ B) ^ (64 : ℕ)),
        ‖logPolynomial (squareWindow (windowY X ε))
          (fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
            1 / Real.log (m : ℝ) : ℝ) : ℂ)) t‖ ^ 2) ≤
        (windowY X ε / 4) * (Real.log X ^ B) ^ (-4 : ℤ) := by
  have hPe : ∀ᶠ X : ℝ in atTop, (1000 : ℝ) ≤ Real.log X ^ B :=
    ((tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop).eventually
      (Filter.eventually_ge_atTop (1000 : ℝ))
  have hXbig : ∀ᶠ X : ℝ in atTop, (10000 : ℝ) ≤ X :=
    Filter.eventually_ge_atTop (10000 : ℝ)
  have hT'le1000 : ∀ᶠ X : ℝ in atTop,
      highCutoff (windowY X ε) (Real.log X ^ B) * (Real.log X ^ B) ^ 2 ≤
        Real.sqrt (windowY X ε) / 1000 := by
    have hlittle := (isLittleO_log_rpow_rpow_atTop (4 * B)
      (by norm_num : (0 : ℝ) < 7 / 96)).bound (by norm_num : (0 : ℝ) < 1 / 1000)
    filter_upwards [hlittle, hXbig] with X hX hXbigX
    have hXpos : 0 < X := by linarith
    have hlog0 : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    have hval : (Real.log X) ^ (4 * B : ℝ) ≤ (1 / 1000) * X ^ (7 / 96 : ℝ) := by
      have h := hX
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0 _),
        Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _)] at h
      exact h
    have hYpos : 0 < windowY X ε := Real.rpow_pos_of_pos hXpos _
    have hTeq : highCutoff (windowY X ε) (Real.log X ^ B) * (Real.log X ^ B) ^ 2 =
        (windowY X ε) ^ (3 / 8 : ℝ) * (Real.log X ^ B) ^ 4 := by
      unfold highCutoff
      rw [Real.sqrt_eq_rpow]
      have hsub : (windowY X ε) ^ (1 / 2 : ℝ) / (windowY X ε) ^ (1 / 8 : ℝ) =
          (windowY X ε) ^ (3 / 8 : ℝ) := by
        rw [← Real.rpow_sub hYpos]
        congr 1
        norm_num
      rw [show (windowY X ε) ^ (1 / 2 : ℝ) * (Real.log X ^ B) ^ 2 /
            (windowY X ε) ^ (1 / 8 : ℝ) * (Real.log X ^ B) ^ 2 =
          ((windowY X ε) ^ (1 / 2 : ℝ) / (windowY X ε) ^ (1 / 8 : ℝ)) *
            ((Real.log X ^ B) ^ 2 * (Real.log X ^ B) ^ 2) from by ring,
        hsub]
      ring
    have hsplit : (windowY X ε) ^ (1 / 2 : ℝ) =
        (windowY X ε) ^ (3 / 8 : ℝ) * (windowY X ε) ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_add hYpos]
      norm_num
    have hY18eq : (windowY X ε) ^ (1 / 8 : ℝ) =
        X ^ (((7 / 12 + ε / 2) * (1 / 8)) : ℝ) := by
      rw [show windowY X ε = X ^ (7 / 12 + ε / 2 : ℝ) from rfl, ← Real.rpow_mul hXpos.le]
    have hpow_le : X ^ (7 / 96 : ℝ) ≤ X ^ (((7 / 12 + ε / 2) * (1 / 8)) : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ X)
      nlinarith only [hε]
    have hkey : (Real.log X) ^ (4 * B : ℝ) * 1000 ≤ (windowY X ε) ^ (1 / 8 : ℝ) := by
      rw [hY18eq]
      nlinarith only [hval, hpow_le]
    have hP4eq : (Real.log X ^ B) ^ (4 : ℕ) = (Real.log X) ^ (4 * B : ℝ) := by
      rw [← Real.rpow_natCast ((Real.log X) ^ B) 4, ← Real.rpow_mul hlog0]
      congr 1
      ring
    rw [hTeq, Real.sqrt_eq_rpow, le_div_iff₀ (by norm_num : (0 : ℝ) < 1000), hsplit, hP4eq]
    calc (windowY X ε) ^ (3 / 8 : ℝ) * (Real.log X) ^ (4 * B : ℝ) * 1000
        = (windowY X ε) ^ (3 / 8 : ℝ) * ((Real.log X) ^ (4 * B : ℝ) * 1000) := by ring
      _ ≤ (windowY X ε) ^ (3 / 8 : ℝ) * (windowY X ε) ^ (1 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_left hkey (Real.rpow_nonneg hYpos.le _)
  have hP64leT : ∀ᶠ X : ℝ in atTop,
      (Real.log X ^ B) ^ (64 : ℕ) ≤
        highCutoff (windowY X ε) (Real.log X ^ B) * (Real.log X ^ B) ^ 2 := by
    have hlittle := (isLittleO_log_rpow_rpow_atTop (60 * B)
      (by norm_num : (0 : ℝ) < 7 / 32)).bound one_pos
    filter_upwards [hlittle, hXbig] with X hX hXbigX
    have hXpos : 0 < X := by linarith
    have hlog0 : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    have hval : (Real.log X) ^ (60 * B : ℝ) ≤ X ^ (7 / 32 : ℝ) := by
      have h := hX
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0 _),
        Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _), one_mul] at h
      exact h
    have hYpos : 0 < windowY X ε := Real.rpow_pos_of_pos hXpos _
    have hY38eq : (windowY X ε) ^ (3 / 8 : ℝ) =
        X ^ (((7 / 12 + ε / 2) * (3 / 8)) : ℝ) := by
      rw [show windowY X ε = X ^ (7 / 12 + ε / 2 : ℝ) from rfl, ← Real.rpow_mul hXpos.le]
    have hpow_le : X ^ (7 / 32 : ℝ) ≤ X ^ (((7 / 12 + ε / 2) * (3 / 8)) : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ X)
      nlinarith only [hε]
    have hL60 : (Real.log X) ^ (60 * B : ℝ) ≤ (windowY X ε) ^ (3 / 8 : ℝ) := by
      rw [hY38eq]
      exact hval.trans hpow_le
    have hP60eq : (Real.log X ^ B) ^ (60 : ℕ) = (Real.log X) ^ (60 * B : ℝ) := by
      rw [← Real.rpow_natCast ((Real.log X) ^ B) 60, ← Real.rpow_mul hlog0]
      congr 1
      push_cast
      ring
    have hP4eq : (Real.log X ^ B) ^ (4 : ℕ) = (Real.log X) ^ (4 * B : ℝ) := by
      rw [← Real.rpow_natCast ((Real.log X) ^ B) 4, ← Real.rpow_mul hlog0]
      congr 1
      push_cast
      ring
    have hTeq : highCutoff (windowY X ε) (Real.log X ^ B) * (Real.log X ^ B) ^ 2 =
        (windowY X ε) ^ (3 / 8 : ℝ) * (Real.log X ^ B) ^ 4 := by
      unfold highCutoff
      rw [Real.sqrt_eq_rpow]
      have hsub : (windowY X ε) ^ (1 / 2 : ℝ) / (windowY X ε) ^ (1 / 8 : ℝ) =
          (windowY X ε) ^ (3 / 8 : ℝ) := by
        rw [← Real.rpow_sub hYpos]
        congr 1
        norm_num
      rw [show (windowY X ε) ^ (1 / 2 : ℝ) * (Real.log X ^ B) ^ 2 /
            (windowY X ε) ^ (1 / 8 : ℝ) * (Real.log X ^ B) ^ 2 =
          ((windowY X ε) ^ (1 / 2 : ℝ) / (windowY X ε) ^ (1 / 8 : ℝ)) *
            ((Real.log X ^ B) ^ 2 * (Real.log X ^ B) ^ 2) from by ring,
        hsub]
      ring
    have hP64split : (Real.log X ^ B) ^ (64 : ℕ) =
        (Real.log X ^ B) ^ (60 : ℕ) * (Real.log X ^ B) ^ (4 : ℕ) := by
      rw [← pow_add]
    rw [hP64split, hTeq, hP60eq, hP4eq]
    exact mul_le_mul_of_nonneg_right hL60 (Real.rpow_nonneg hlog0 _)
  have hloglog : ∀ᶠ X : ℝ in atTop,
      Real.log (Real.log X) ≤ (7 / (480 * B)) * Real.log X := by
    have hsmall := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by norm_num : (0 : ℝ) < 1)).bound
      (c := 7 / (480 * B)) (by positivity)
    filter_upwards [Real.tendsto_log_atTop.eventually hsmall,
      Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (Real.exp 1))]
      with X hX hL1
    have hy : (1 : ℝ) ≤ Real.log X := by
      have h := Real.add_one_le_exp (1 : ℝ)
      linarith
    have hy0 : 0 ≤ Real.log X := by linarith
    rwa [Real.rpow_one, Real.rpow_one,
      Real.norm_of_nonneg (Real.log_nonneg hy), Real.norm_of_nonneg hy0] at hX
  have hzexp : ∀ᶠ X : ℝ in atTop, Real.exp 1 ≤ Task506b.z0 X B ε := by
    have hlittle := (isLittleO_log_rpow_rpow_atTop (2 * B)
      (by norm_num : (0 : ℝ) < 7 / 48)).bound (c := 1 / (3 * Real.exp 1))
      (by positivity)
    filter_upwards [hlittle, hXbig] with X hX hXbigX
    have hXpos : 0 < X := by linarith
    have hX1 : 1 ≤ X := by linarith
    have hlog0 : 0 ≤ Real.log X := Real.log_nonneg hX1
    have hval : (Real.log X) ^ (2 * B : ℝ) ≤ (1 / (3 * Real.exp 1)) * X ^ (7 / 48 : ℝ) := by
      have h := hX
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0 _),
        Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _)] at h
      exact h
    have hX748 : X ^ (7 / 48 : ℝ) ≤ X ^ (((7 / 12 + ε / 2) * (1 / 4)) : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le hX1
      nlinarith only [hε]
    have hzval : X ^ (((7 / 12 + ε / 2) * (1 / 4)) : ℝ) =
        (X ^ (7 / 12 + ε / 2 : ℝ)) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_mul hXpos.le]
    have hP2 : (Real.log X ^ B) ^ (2 : ℕ) = (Real.log X) ^ (2 * B : ℝ) := by
      rw [← Real.rpow_natCast ((Real.log X) ^ B) 2, ← Real.rpow_mul hlog0]
      congr 1
      push_cast
      ring
    rw [show Task506b.z0 X B ε = (windowY X ε) ^ (1 / 4 : ℝ) *
        (Real.log X ^ B) ^ (-2 : ℤ) from rfl,
      show windowY X ε = X ^ (7 / 12 + ε / 2 : ℝ) from rfl, ← hzval,
      zpow_neg, zpow_ofNat, ← div_eq_mul_inv,
      le_div_iff₀ (pow_pos (Real.rpow_pos_of_pos (Real.log_pos
        (by linarith : (1 : ℝ) < X)) B) 2), hP2]
    have hepos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have he3 : (0 : ℝ) < 3 * Real.exp 1 := by positivity
    have h3 : 3 * Real.exp 1 * (Real.log X) ^ (2 * B : ℝ) ≤ X ^ (7 / 48 : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hval he3.le
      have he : 3 * Real.exp 1 * ((1 / (3 * Real.exp 1)) * X ^ (7 / 48 : ℝ)) =
          X ^ (7 / 48 : ℝ) := by
        field_simp
      rw [he] at h
      linarith
    have h4 : Real.exp 1 * (Real.log X) ^ (2 * B : ℝ) ≤
        3 * Real.exp 1 * (Real.log X) ^ (2 * B : ℝ) := by
      have hpos := Real.rpow_nonneg hlog0 (2 * B)
      nlinarith [hepos, hpos]
    exact (h4.trans h3).trans hX748
  filter_upwards [hPe, hXbig, hT'le1000, hP64leT, hloglog, hzexp]
    with X hPeX hXbigX hT'le1000X hP64leTX hloglogX hzexpX
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hlog0 : 0 ≤ Real.log X := Real.log_nonneg hX1
  set Y : ℝ := windowY X ε with hYdef
  set P : ℝ := Real.log X ^ B with hPdef
  set T' : ℝ := highCutoff Y P * P ^ 2 with hTdef
  set R : ℝ := Real.sqrt Y with hRdef
  have hYeq : Y = X ^ (7 / 12 + ε / 2 : ℝ) := by rw [hYdef]; rfl
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hXpos _
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1 (by linarith [hε])
  have hY16 : 16 ≤ Y := by
    have h1 : X ^ (1 / 2 : ℝ) ≤ Y := by
      rw [hYeq]
      apply Real.rpow_le_rpow_of_exponent_le hX1
      nlinarith only [hε]
    have h2 : X ^ (1 / 2 : ℝ) = Real.sqrt X := by rw [Real.sqrt_eq_rpow]
    have hsqrt100 : (100 : ℝ) ≤ Real.sqrt X := by
      have h := Real.sqrt_le_sqrt hXbigX
      have h100 : Real.sqrt (10000 : ℝ) = 100 := by
        rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith [h, h100]
    linarith [h1, h2, hsqrt100]
  have hRpos : 0 < R := Real.sqrt_pos.mpr hYpos
  have hR4 : 4 ≤ R := by
    have h := Real.sqrt_le_sqrt hY16
    have h16 : Real.sqrt (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith [h, h16]
  have hRbase : R = Y ^ (1 / 2 : ℝ) := by rw [hRdef, Real.sqrt_eq_rpow]
  have hP1000 : 1000 ≤ P := hPeX
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hTeq : T' = Y ^ (3 / 8 : ℝ) * P ^ 4 := by
    rw [hTdef]
    unfold highCutoff
    rw [Real.sqrt_eq_rpow]
    have hsub : (Y ^ (1 / 2 : ℝ)) / Y ^ (1 / 8 : ℝ) = Y ^ (3 / 8 : ℝ) := by
      rw [← Real.rpow_sub hYpos]
      congr 1
      norm_num
    rw [show Y ^ (1 / 2 : ℝ) * P ^ 2 / Y ^ (1 / 8 : ℝ) * P ^ 2 =
        (Y ^ (1 / 2 : ℝ) / Y ^ (1 / 8 : ℝ)) * (P ^ 2 * P ^ 2) from by ring, hsub]
    ring
  have hTpos : 0 < T' := by
    rw [hTeq]
    exact mul_pos (Real.rpow_pos_of_pos hYpos _) (pow_pos hP0 4)
  have hP64pos : 0 < P ^ (64 : ℕ) := pow_pos hP0 _
  have hP64leT : P ^ (64 : ℕ) ≤ T' := hP64leTX
  have hT'leR : T' ≤ R := by
    have hle : T' ≤ R / 1000 := hT'le1000X
    linarith [hle, hRpos]
  have hne : (squareWindow Y).Nonempty := squareWindow_nonempty_k7q2 hR4
  let a : ℕ := (squareWindow Y).min' hne
  let b : ℕ := (squareWindow Y).max' hne
  have hS_eq : squareWindow Y = Finset.Icc a b := squareWindow_eq_Icc_k7q2 hR4
  have ha_mem : a ∈ squareWindow Y := Finset.min'_mem (squareWindow Y) hne
  have hb_mem : b ∈ squareWindow Y := Finset.max'_mem (squareWindow Y) hne
  have ha_ge_half : R / 2 ≤ (a : ℝ) := by
    have h := ha_mem
    simp only [squareWindow, Finset.mem_filter] at h
    simpa [← hRdef] using h.2.1
  have hb_lt_R : (b : ℝ) < R := by
    have h := hb_mem
    simp only [squareWindow, Finset.mem_filter] at h
    simpa [← hRdef] using h.2.2
  have hba : a ≤ b := Finset.min'_le (squareWindow Y) b hb_mem
  have ha2 : 2 ≤ a := by
    have h2 : (2 : ℝ) ≤ (a : ℝ) := by linarith [ha_ge_half, hR4]
    exact_mod_cast h2
  have hbpos : 0 < b := by omega
  have hlogb_le : Real.log (b : ℝ) ≤ Real.log R := by
    apply Real.log_le_log (by exact_mod_cast hbpos)
    exact le_of_lt hb_lt_R
  have hlogR_eq : Real.log R = (7 / 24 + ε / 4 : ℝ) * Real.log X := by
    rw [hRbase, Real.log_rpow hYpos, hYeq, Real.log_rpow hXpos]
    ring
  have hzdef : Task506b.z0 X B ε = Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) := rfl
  have hLpos : 0 < Real.log X := Real.log_pos (by linarith : (1 : ℝ) < X)
  have hlogz : Real.log (Task506b.z0 X B ε) =
      (7 / 48 + ε / 8 : ℝ) * Real.log X - 2 * B * Real.log (Real.log X) := by
    have hlogP : Real.log P = B * Real.log (Real.log X) := by
      rw [hPdef, Real.log_rpow hLpos]
    rw [hzdef, Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hYpos _))
        (ne_of_gt (zpow_pos hP0 _)), Real.log_rpow hYpos,
      Real.log_zpow, hYeq, Real.log_rpow hXpos, hlogP]
    ring
  have hlb : Real.log (b : ℝ) ≤ 5 / 2 * Real.log (Task506b.z0 X B ε) := by
    rw [hlogz]
    have h1 : Real.log (b : ℝ) ≤ (7 / 24 + ε / 4 : ℝ) * Real.log X := by
      have h2 := hlogb_le
      rwa [hlogR_eq] at h2
    have h2' : 5 * B * Real.log (Real.log X) ≤ (7 / 96 : ℝ) * Real.log X := by
      have h : 5 * B * Real.log (Real.log X) ≤
          5 * B * ((7 / (480 * B)) * Real.log X) :=
        mul_le_mul_of_nonneg_left hloglogX (by positivity)
      have hB0 : B ≠ 0 := ne_of_gt hB
      have heq : 5 * B * ((7 / (480 * B)) * Real.log X) = (7 / 96 : ℝ) * Real.log X := by
        field_simp [hB0]
        ring
      rw [heq] at h
      linarith
    have hε0 := hε
    nlinarith only [h1, h2', hε0, hB, hlog0]
  have hzexp' : Real.exp 1 ≤ Task506b.z0 X B ε := hzexpX
  have hz2le : Task506b.z0 X B ε ^ 2 ≤ R / 2 := by
    rw [hzdef, mul_pow]
    have hY14 : (Y ^ (1 / 4 : ℝ)) ^ 2 = Y ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (Y ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hYpos.le]
      norm_num
    have hP2inv : ((Real.log X ^ B) ^ (-2 : ℤ)) ^ 2 = (Real.log X ^ B) ^ (-4 : ℤ) := by
      rw [← zpow_natCast ((Real.log X ^ B) ^ (-2 : ℤ)) 2, ← zpow_mul]
      norm_num
    have hP4inv : (Real.log X ^ B) ^ (-4 : ℤ) = (P ^ 4)⁻¹ := by
      rw [hPdef, zpow_neg, zpow_ofNat]
    rw [hY14, hP2inv, hP4inv, hRbase]
    have hP4ge : (16 : ℝ) ≤ P ^ 4 := by
      have h1 : (16 : ℝ) ≤ (1000 : ℝ) ^ 4 := by norm_num
      have h2 : (1000 : ℝ) ^ 4 ≤ P ^ 4 := pow_le_pow_left₀ (by norm_num) hP1000 4
      linarith
    have hP4invle : (P ^ 4)⁻¹ ≤ (16 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num : (0 : ℝ) < 16) hP4ge
    calc Y ^ (1 / 2 : ℝ) * (P ^ 4)⁻¹ ≤ Y ^ (1 / 2 : ℝ) * (16 : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left hP4invle (Real.rpow_nonneg hYpos.le _)
      _ ≤ (Y ^ (1 / 2 : ℝ)) / 2 := by
          rw [div_eq_mul_inv]
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hYpos.le _)
          norm_num
  have hza : Task506b.z0 X B ε ^ 2 ≤ (a : ℝ) := by
    linarith [hz2le, ha_ge_half]
  let wfun : ℕ → ℝ := fun m => f2Weight (Task506b.z0 X B ε) (m : ℝ) - 1 / Real.log (m : ℝ)
  obtain ⟨hw0I, hw2I, hwmonoI⟩ :=
    model_weight_props_k7q2 (z0 := Task506b.z0 X B ε) (a := a) (b := b)
      hzexp' ha2 hza hlb
  have hw0S : ∀ m ∈ squareWindow Y, 0 ≤ wfun m := by
    intro m hm
    apply hw0I m
    rwa [hS_eq] at hm
  have hw2S : ∀ m ∈ squareWindow Y, wfun m ≤ 2 := by
    intro m hm
    apply hw2I m
    rwa [hS_eq] at hm
  have hwmonoS : ∀ m ∈ squareWindow Y, ∀ l ∈ squareWindow Y, m ≤ l → wfun m ≤ wfun l := by
    intro m hm l hl hml
    apply hwmonoI m (by rwa [hS_eq] at hm) l (by rwa [hS_eq] at hl) hml
  have hT'small : T' ≤ (2 / 3) * ((a : ℝ) - 1) := by
    have hle : T' ≤ R / 1000 := hT'le1000X
    nlinarith only [hle, ha_ge_half, hR4]
  have hModel := model_weighted_poly_energy_p09w Y T' (P ^ (64 : ℕ)) wfun
    hR4 hTpos hP64pos hP64leT hT'leR hT'small hw0S hw2S hwmonoS
  calc (∫ t in Icc (-T') T' \ Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ)),
          ‖logPolynomial (squareWindow Y)
            (fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
              1 / Real.log (m : ℝ) : ℝ) : ℂ)) t‖ ^ 2)
        = ∫ t in (Set.Icc (-T') T' \ Set.Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ))),
            ‖∑ m ∈ squareWindow Y, ((wfun m : ℝ) : ℂ) *
              LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t)‖ ^ 2 := rfl
      _ ≤ 2 * (66 * R) ^ 2 / P ^ (64 : ℕ) := hModel
      _ ≤ (Y / 4) * P ^ (-4 : ℤ) := by
          rw [zpow_neg, zpow_ofNat]
          have h2 : (Y / 4) * (P ^ 4)⁻¹ = Y / (4 * P ^ 4) := by
            rw [div_eq_mul_inv Y 4, div_eq_mul_inv Y (4 * P ^ 4), mul_inv]
            ring
          have hP60 : (34848 : ℝ) ≤ P ^ (60 : ℕ) := by
            have h1 : (1000 : ℝ) ^ (60 : ℕ) ≤ P ^ (60 : ℕ) :=
              pow_le_pow_left₀ (by norm_num) hP1000 60
            have h2' : (34848 : ℝ) ≤ (1000 : ℝ) ^ (60 : ℕ) := by norm_num
            linarith
          have h66 : (66 * R) ^ 2 = 4356 * Y := by
            rw [mul_pow, hRdef, Real.sq_sqrt hYpos.le]
            norm_num
          have h64split : P ^ (64 : ℕ) = P ^ (60 : ℕ) * P ^ (4 : ℕ) := by
            rw [← pow_add]
          have hP4pos : (0 : ℝ) < P ^ (4 : ℕ) := pow_pos hP0 4
          have hle : 2 * (4356 * Y) * (4 * P ^ (4 : ℕ)) ≤ Y * (P ^ (60 : ℕ) * P ^ (4 : ℕ)) := by
            have h1 : 2 * (4356 * Y) * (4 * P ^ (4 : ℕ)) = Y * (34848 * P ^ (4 : ℕ)) := by ring
            rw [h1]
            apply mul_le_mul_of_nonneg_left _ hYpos.le
            exact mul_le_mul_of_nonneg_right hP60 (pow_nonneg hP0.le _)
          rw [h2, div_le_div_iff₀ (pow_pos hP0 64) (by positivity : (0 : ℝ) < 4 * P ^ 4),
            h66, h64split]
          exact hle

private theorem continuous_norm_sq_logPolynomial {S : Finset ℕ} {c : ℕ → ℂ} :
    Continuous fun t : ℝ => ‖logPolynomial S c t‖ ^ 2 := by
  unfold logPolynomial LeanLab.PNTPort.LargeSieve.e
  fun_prop

private theorem logPolynomial_sub (S : Finset ℕ) (w g : ℕ → ℂ) (t : ℝ) :
    logPolynomial S (fun m => w m - g m) t =
      logPolynomial S w t - logPolynomial S g t := by
  unfold logPolynomial
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun m _ => sub_mul (w m) (g m) _)

private theorem norm_sub_sq_le (a b : ℂ) :
    ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h1 : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
  have h2 : (‖a‖ + ‖b‖) ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have h3 := pow_le_pow_left₀ (norm_nonneg (a - b)) h1 2
  linarith

/-- The assembly of the split. The centered coefficient splits into the
weight part minus the model part; the low and middle band mean squares are
controlled by the four leaves above; the Mellin window at the enlarged
cutoff brings the bound to the relative square energy at the single
relative width equal to exp of one over the cutoff minus one. -/
theorem leaf_P09_principal_one_width_split (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ K X0 : ℝ, 0 < K ∧ ∀ X : ℝ, X0 ≤ X →
      let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      relativeSquareEnergy Y (Real.exp (1 / T) - 1)
        (fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) - ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
          1 / Real.log (m : ℝ) : ℝ) : ℂ)) ≤
        K * (Y / T) ^ 2 * P ^ (-4 : ℤ) := by
  obtain ⟨D, hD, htail⟩ := leaf_mellin_tail
  obtain ⟨XM, hmodel⟩ := eventual_semiprime_model_norm_bound B ε hB hε hε'
  have hPge1 : ∀ᶠ X : ℝ in atTop, (1 : ℝ) ≤ Real.log X ^ B :=
    ((tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop (1 : ℝ))
  obtain ⟨X0a, hX0⟩ := Filter.eventually_atTop.mp
    ((leaf_tail_budget B ε hB hε).and
      ((blockSquareWidth_eventually B ε hB hε).and
        (hPge1.and
          ((leaf_P09_principal_low_weight B ε hB hε hε').and
            ((leaf_P09_principal_low_model B ε hB hε hε').and
              ((leaf_P09_principal_middle_weight B ε hB hε hε').and
                (leaf_P09_principal_middle_model B ε hB hε hε')))))))
  refine ⟨32 + 8 * D, max X0a XM, by positivity, ?_⟩
  intro X hX
  have hXa : X0a ≤ X := (le_max_left X0a XM).trans hX
  have hXm : XM ≤ X := (le_max_right X0a XM).trans hX
  obtain ⟨⟨hY, hPpos, hT1, _⟩, ⟨⟨_, hP4Y, _⟩, ⟨hP1, ⟨hloww, ⟨hlowm, ⟨hmidw, hmidmm⟩⟩⟩⟩⟩⟩ :=
    hX0 X hXa
  let Y := windowY X ε
  let P := Real.log X ^ B
  let T := highCutoff Y P
  let T' := T * P ^ 2
  let δ := Real.exp (1 / T) - 1
  let w : ℕ → ℂ := fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m)
  let g : ℕ → ℂ := fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
      1 / Real.log (m : ℝ) : ℝ) : ℂ)
  let c : ℕ → ℂ := fun m => w m - g m
  let F : ℝ → ℝ := fun t => ‖logPolynomial (squareWindow Y) c t‖ ^ 2
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hT0 : 0 < T := zero_lt_one.trans_le hT1
  have hT'1 : 1 ≤ T' := by
    have hP2 : (1 : ℝ) ≤ P ^ 2 := one_le_pow₀ hP1
    dsimp [T']
    nlinarith
  have hT'0 : 0 < T' := zero_lt_one.trans_le hT'1
  have hδ : 0 < δ := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hδle : δ ≤ 2 / T := by
    have h1T : 0 < 1 / T := by positivity
    have h1Tle : 1 / T ≤ 1 := (div_le_one hT0).mpr hT1
    have habs : |1 / T| ≤ 1 := by rwa [abs_of_pos h1T]
    have h := Real.abs_exp_sub_one_le habs
    rw [abs_of_pos h1T] at h
    calc δ ≤ |δ| := le_abs_self _
      _ ≤ 2 * (1 / T) := h
      _ = 2 / T := by ring
  have hc : ∀ m ∈ squareWindow Y, ‖c m‖ ≤ 4 := by
    intro m hm
    have hw : ‖w m‖ ≤ 1 := by
      show ‖(if IsSquare m then (0 : ℂ) else blockSquareSemiprimeWeight X B ε m)‖ ≤ 1
      unfold blockSquareSemiprimeWeight
      split_ifs <;> simp
    have hg : ‖g m‖ ≤ 3 := hmodel X hXm m hm
    dsimp only [c]
    exact (norm_sub_le _ _).trans (by linarith)
  let s := Icc (-T') T'
  let low := Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ))
  have hcont : Continuous F := by
    unfold F logPolynomial LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hIs : IntegrableOn F s := hcont.integrableOn_Icc
  have hIlow : IntegrableOn F low := hcont.integrableOn_Icc
  have hcontw : Continuous fun t : ℝ => ‖logPolynomial (squareWindow Y) w t‖ ^ 2 :=
    continuous_norm_sq_logPolynomial
  have hcontm : Continuous fun t : ℝ => ‖logPolynomial (squareWindow Y) g t‖ ^ 2 :=
    continuous_norm_sq_logPolynomial
  have hIntWw : IntegrableOn (fun t : ℝ => ‖logPolynomial (squareWindow Y) w t‖ ^ 2) low :=
    hcontw.integrableOn_Icc
  have hIntWm : IntegrableOn (fun t : ℝ => ‖logPolynomial (squareWindow Y) g t‖ ^ 2) low :=
    hcontm.integrableOn_Icc
  have hIntWs : IntegrableOn (fun t : ℝ => ‖logPolynomial (squareWindow Y) w t‖ ^ 2) s :=
    hcontw.integrableOn_Icc
  have hIntMs : IntegrableOn (fun t : ℝ => ‖logPolynomial (squareWindow Y) g t‖ ^ 2) s :=
    hcontm.integrableOn_Icc
  have hms : MeasurableSet (s \ low) := measurableSet_Icc.diff measurableSet_Icc
  have hIntWd : IntegrableOn (fun t : ℝ => ‖logPolynomial (squareWindow Y) w t‖ ^ 2) (s \ low) :=
    hIntWs.mono_set Set.sdiff_subset
  have hIntMd : IntegrableOn (fun t : ℝ => ‖logPolynomial (squareWindow Y) g t‖ ^ 2) (s \ low) :=
    hIntMs.mono_set Set.sdiff_subset
  have hIntFd : IntegrableOn F (s \ low) := hIs.mono_set Set.sdiff_subset
  have hpt : ∀ t : ℝ, F t ≤ 2 * (‖logPolynomial (squareWindow Y) w t‖ ^ 2 +
      ‖logPolynomial (squareWindow Y) g t‖ ^ 2) := by
    intro t
    have hdecomp : logPolynomial (squareWindow Y) c t =
        logPolynomial (squareWindow Y) w t - logPolynomial (squareWindow Y) g t := by
      have hc' : c = fun m => w m - g m := rfl
      rw [hc']
      exact logPolynomial_sub _ _ _ _
    rw [show F t = ‖logPolynomial (squareWindow Y) c t‖ ^ 2 from rfl, hdecomp]
    exact norm_sub_sq_le _ _
  have hlowF : (∫ t in low, F t) ≤ Y * P ^ (-4 : ℤ) := by
    have hmono : (∫ t in low, F t) ≤ ∫ t in low, 2 * (‖logPolynomial (squareWindow Y) w t‖ ^ 2 +
        ‖logPolynomial (squareWindow Y) g t‖ ^ 2) :=
      setIntegral_mono_on hIlow ((hIntWw.add hIntWm).const_mul 2) measurableSet_Icc
        (fun t _ => hpt t)
    have hsum : (∫ t in low, 2 * (‖logPolynomial (squareWindow Y) w t‖ ^ 2 +
          ‖logPolynomial (squareWindow Y) g t‖ ^ 2)) =
        2 * ((∫ t in low, ‖logPolynomial (squareWindow Y) w t‖ ^ 2) +
          ∫ t in low, ‖logPolynomial (squareWindow Y) g t‖ ^ 2) := by
      rw [integral_const_mul, integral_add hIntWw hIntWm]
    rw [hsum] at hmono
    calc (∫ t in low, F t) ≤ 2 * ((∫ t in low, ‖logPolynomial (squareWindow Y) w t‖ ^ 2) +
            ∫ t in low, ‖logPolynomial (squareWindow Y) g t‖ ^ 2) := hmono
      _ ≤ 2 * ((Y / 4) * P ^ (-4 : ℤ) + (Y / 4) * P ^ (-4 : ℤ)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact add_le_add hloww hlowm
      _ = Y * P ^ (-4 : ℤ) := by ring
  have hmidF : (∫ t in s \ low, F t) ≤ Y * P ^ (-4 : ℤ) := by
    have hmono : (∫ t in s \ low, F t) ≤ ∫ t in s \ low, 2 * (‖logPolynomial (squareWindow Y) w t‖ ^ 2 +
        ‖logPolynomial (squareWindow Y) g t‖ ^ 2) :=
      setIntegral_mono_on hIntFd ((hIntWd.add hIntMd).const_mul 2) hms
        (fun t _ => hpt t)
    have hsum : (∫ t in s \ low, 2 * (‖logPolynomial (squareWindow Y) w t‖ ^ 2 +
          ‖logPolynomial (squareWindow Y) g t‖ ^ 2)) =
        2 * ((∫ t in s \ low, ‖logPolynomial (squareWindow Y) w t‖ ^ 2) +
          ∫ t in s \ low, ‖logPolynomial (squareWindow Y) g t‖ ^ 2) := by
      rw [integral_const_mul, integral_add hIntWd hIntMd]
    rw [hsum] at hmono
    calc (∫ t in s \ low, F t) ≤ 2 * ((∫ t in s \ low, ‖logPolynomial (squareWindow Y) w t‖ ^ 2) +
            ∫ t in s \ low, ‖logPolynomial (squareWindow Y) g t‖ ^ 2) := hmono
      _ ≤ 2 * ((Y / 4) * P ^ (-4 : ℤ) + (Y / 4) * P ^ (-4 : ℤ)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact add_le_add hmidw hmidmm
      _ = Y * P ^ (-4 : ℤ) := by ring
  have hmeas : MeasurableSet (s ∩ low) := measurableSet_Icc.inter measurableSet_Icc
  have hpart := setIntegral_sdiff hmeas hIs (inter_subset_left : s ∩ low ⊆ s)
  have hset : s \ (s ∩ low) = s \ low := by
    ext t
    by_cases ht : t ∈ s <;> simp [ht]
  rw [hset] at hpart
  have hinter : (∫ t in s ∩ low, F t) ≤ ∫ t in low, F t :=
    setIntegral_mono_set hIlow (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall inter_subset_right)
  have hband : (∫ t in s, F t) ≤ 2 * Y * P ^ (-4 : ℤ) := by linarith
  have hcentral : 4 * Y * (δ ^ 2 * ∫ t in s, F t) ≤
      32 * (Y / T) ^ 2 * P ^ (-4 : ℤ) := by
    have hδsq : δ ^ 2 ≤ (2 / T) ^ 2 := pow_le_pow_left₀ hδ.le hδle 2
    have hint_nn : 0 ≤ ∫ t in s, F t := setIntegral_nonneg measurableSet_Icc (fun _ _ => sq_nonneg _)
    calc 4 * Y * (δ ^ 2 * ∫ t in s, F t)
        ≤ 4 * Y * ((2 / T) ^ 2 * (2 * Y * P ^ (-4 : ℤ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul hδsq hband hint_nn (by positivity)
      _ = 32 * (Y / T) ^ 2 * P ^ (-4 : ℤ) := by ring
  have hratio : Real.sqrt Y / T' = Y ^ (1 / 8 : ℝ) / P ^ 4 := by
    have hM0 : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY0
    have hH0 : 0 < Y ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hY0 _
    dsimp [T', T, highCutoff]
    field_simp [hM0.ne', hH0.ne', hPpos.ne']
  have hratio_ge1 : 1 ≤ Real.sqrt Y / T' := by
    rw [hratio, one_le_div (pow_pos hPpos 4)]
    exact hP4Y.trans (Real.rpow_le_rpow_of_exponent_le hY (by norm_num))
  have hratio_sq : Real.sqrt Y / T' + (Real.sqrt Y / T') ^ 2 ≤
      2 * (Real.sqrt Y / T') ^ 2 := by
    have h1 : Real.sqrt Y / T' ≤ (Real.sqrt Y / T') ^ 2 := by
      simpa only [pow_one] using pow_le_pow_right₀ hratio_ge1 (show (1 : ℕ) ≤ 2 by norm_num)
    linarith
  have htail_scale : Y * (Real.sqrt Y / T') ^ 2 = (Y / T) ^ 2 * P ^ (-4 : ℤ) := by
    dsimp [T']
    rw [zpow_neg, zpow_ofNat, div_pow, mul_pow, Real.sq_sqrt hY0.le]
    field_simp [hT0.ne', hPpos.ne']
  have htail_bound : 4 * Y * (∫ t in {t : ℝ | T' < |t|}, F t / t ^ 2) ≤
      8 * D * (Y / T) ^ 2 * P ^ (-4 : ℤ) := by
    have hlast := htail Y T' hY hT'1 c hc
    calc 4 * Y * (∫ t in {t : ℝ | T' < |t|}, F t / t ^ 2)
        ≤ 4 * Y * (D * (Real.sqrt Y / T' + (Real.sqrt Y / T') ^ 2)) :=
          mul_le_mul_of_nonneg_left hlast (by positivity)
      _ ≤ 4 * Y * (D * (2 * (Real.sqrt Y / T') ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio_sq hD.le) (by positivity)
      _ = 8 * D * (Y * (Real.sqrt Y / T') ^ 2) := by ring
      _ = 8 * D * (Y / T) ^ 2 * P ^ (-4 : ℤ) := by rw [htail_scale]; ring
  change relativeSquareEnergy Y δ c ≤ (32 + 8 * D) * (Y / T) ^ 2 * P ^ (-4 : ℤ)
  calc relativeSquareEnergy Y δ c
      ≤ 4 * Y * (δ ^ 2 * (∫ t in s, F t) + ∫ t in {t : ℝ | T' < |t|}, F t / t ^ 2) :=
        leaf_mellin_window hY0 hT'0 hδ c
    _ = 4 * Y * (δ ^ 2 * (∫ t in s, F t)) +
        4 * Y * (∫ t in {t : ℝ | T' < |t|}, F t / t ^ 2) := by ring
    _ ≤ 32 * (Y / T) ^ 2 * P ^ (-4 : ℤ) + 8 * D * (Y / T) ^ 2 * P ^ (-4 : ℤ) :=
        add_le_add hcentral htail_bound
    _ = (32 + 8 * D) * (Y / T) ^ 2 * P ^ (-4 : ℤ) := by ring

end LeanLab.KumchevLiu2007.BlockSplit628

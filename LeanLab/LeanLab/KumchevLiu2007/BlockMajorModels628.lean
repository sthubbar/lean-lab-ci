/-
Kumchev and Liu 2007, arXiv 0801.0130.
The model definitions reuse the formulas of Prep1121KLMajorArc.
The proof imports the model definitions without a BlockInputs628 dependency.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Kernel634Base

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 5, the function T1 after hypothesis (A2.2), with the weight
f1(u) = 1/log u of page 15 on the interval I1 of page 2 display 5. -/
noncomputable def T1 (X Y β : ℝ) : ℂ :=
  ∑ m ∈ primeWindow X Y, ((1 / Real.log (m : ℝ) : ℝ) : ℂ) *
    fourier (m : ℤ) (β : AddCircle (1 : ℝ))

/-- P0088 page 5, the function T2 after hypothesis (A2.2), with the weight
f2 of page 15 and z0 = Y^(1/4) P^(-2) of page 8 display 34. -/
noncomputable def T2 (Y P β : ℝ) : ℂ :=
  ∑ m ∈ squareWindow Y, ((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ) *
    fourier ((m ^ 2 : ℕ) : ℤ) (β : AddCircle (1 : ℝ))

/-- P0088 page 4 display 15. The pairs q, a with q at most P, a from 0 to q and
a coprime to q, which index the major arcs meeting the period interval. -/
noncomputable def arcPairs (P : ℝ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 ⌊P⌋₊) ×ˢ Finset.range (⌊P⌋₊ + 1)).filter
    (fun v => v.2 ≤ v.1 ∧ Nat.Coprime v.2 v.1)

/-- P0088 page 4 display 15, the closed arc M(q, a) of width R^(-1) in q alpha. -/
def arc (R : ℝ) (v : ℕ × ℕ) : Set ℝ := {α | |(v.1 : ℝ) * α - v.2| ≤ R⁻¹}

/-- P0088 page 5, S1* on M: mu(q)/phi(q) T1(alpha - a/q) on M(q, a), Q = H/P. -/
noncomputable def S1star (X Y H P α : ℝ) : ℂ :=
  ∑ v ∈ arcPairs P, (arc (H / P) v).indicator
    (fun α => ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
      T1 X Y (α - v.2 / v.1)) α

/-- P0088 page 5, S2* on M: S(q, a)/phi(q) T2(alpha - a/q) on M(q, a), with S(q, a)
of page 3 display 8. -/
noncomputable def S2star (Y H P α : ℝ) : ℂ :=
  ∑ v ∈ arcPairs P, (arc (H / P) v).indicator
    (fun α => U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ) *
      T2 Y P (α - v.2 / v.1)) α

/-- P0088 page 7 display 28, left side: the integral of S1 S2 e(-alpha n) over the
major arcs M in one period. -/
noncomputable def majorIntegral (X Y H P : ℝ) (n : ℕ) : ℂ :=
  ∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs H P,
    fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) * (primeSum X Y α * roughSum Y P α)

/-- P0088 page 7 display 28, first term: S1* S2* over M0, where M0 of display 23
has width 1/(q Q0), Q0 = Y P^(-3) of display 14, written as majorArcs (Y P^(-2)) P. -/
noncomputable def termA (X Y H P : ℝ) (n : ℕ) : ℂ :=
  ∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs (Y * P ^ (-2 : ℤ)) P,
    fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) * (S1star X Y H P α * S2star Y H P α)

/-- P0088 page 7 display 28, second term, bounded in display 20. -/
noncomputable def termB (X Y H P : ℝ) (n : ℕ) : ℂ :=
  ∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs H P,
    fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) *
      (primeSum X Y α * (roughSum Y P α - S2star Y H P α))

/-- P0088 page 7 display 28, third term over m0 = M minus M0, bounded in display 24. -/
noncomputable def termC (X Y H P : ℝ) (n : ℕ) : ℂ :=
  ∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P),
    fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) * (primeSum X Y α * S2star Y H P α)

/-- P0088 page 7 display 28, fourth term over M0, bounded in display 26. -/
noncomputable def termD (X Y H P : ℝ) (n : ℕ) : ℂ :=
  ∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs (Y * P ^ (-2 : ℤ)) P,
    fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) *
      ((primeSum X Y α - S1star X Y H P α) * S2star Y H P α)

/-- The Fourier factor has norm one. -/
private theorem fourier_shift_memLp_top (k : ℤ) (c : ℝ) :
    MemLp (fun α : ℝ => fourier k ((α - c : ℝ) : AddCircle (1 : ℝ))) ⊤ volume := by
  apply memLp_top_of_bound (by fun_prop) 1
  exact Filter.Eventually.of_forall (fun α => by simp [fourier_apply, Circle.norm_coe])

/-- Page 5 display 21: the finite model sum T1 is essentially bounded. -/
private theorem T1_memLp_top (X Y c : ℝ) : MemLp (fun α => T1 X Y (α - c)) ⊤ volume := by
  unfold T1
  exact memLp_finsetSum _ (fun m _ => (fourier_shift_memLp_top (m : ℤ) c).const_mul _)

/-- Page 5 display 21: the finite model sum T2 is essentially bounded. -/
private theorem T2_memLp_top (Y P c : ℝ) : MemLp (fun α => T2 Y P (α - c)) ⊤ volume := by
  unfold T2
  exact memLp_finsetSum _ (fun m _ => (fourier_shift_memLp_top ((m ^ 2 : ℕ) : ℤ) c).const_mul _)

/-- Page 4 display 15: each closed major arc is measurable. -/
private theorem measurableSet_arc (R : ℝ) (v : ℕ × ℕ) : MeasurableSet (arc R v) := by
  unfold arc
  exact measurableSet_le (by fun_prop) measurable_const

/-- Page 5 display 16: the piecewise model S1star is essentially bounded. -/
private theorem S1star_memLp_top (X Y H P : ℝ) : MemLp (S1star X Y H P) ⊤ volume := by
  unfold S1star
  exact memLp_finsetSum _ (fun v _ =>
    ((T1_memLp_top X Y (v.2 / v.1)).const_mul _).indicator
      (measurableSet_arc (H / P) v).nullMeasurableSet)

/-- Page 5 display 17: the piecewise model S2star is essentially bounded. -/
theorem S2star_memLp_top (Y H P : ℝ) : MemLp (S2star Y H P) ⊤ volume := by
  unfold S2star
  exact memLp_finsetSum _ (fun v _ =>
    ((T2_memLp_top Y P (v.2 / v.1)).const_mul _).indicator
      (measurableSet_arc (H / P) v).nullMeasurableSet)

/-- Page 4 display 13: the prime sum is essentially bounded. -/
private theorem primeSum_memLp_top (X Y : ℝ) : MemLp (primeSum X Y) ⊤ volume := by
  unfold primeSum
  simpa only [sub_zero] using
    memLp_finsetSum ((primeWindow X Y).filter Nat.Prime)
      (fun m _ => fourier_shift_memLp_top (m : ℤ) 0)

/-- Page 4 display 13: the rough sum is essentially bounded. -/
theorem roughSum_memLp_top (Y P : ℝ) : MemLp (roughSum Y P) ⊤ volume := by
  unfold roughSum
  simpa only [sub_zero] using memLp_finsetSum (squareWindow Y)
    (fun m _ => (fourier_shift_memLp_top ((m ^ 2 : ℕ) : ℤ) 0).const_mul
      (roughWeight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) m))

/-- Page 4 display 15: increasing H narrows the major arcs. -/
private theorem majorArcs_antitone {H K P : ℝ} (hH : 0 < H) (hP : 0 < P) (hHK : H ≤ K) :
    majorArcs K P ⊆ majorArcs H P := by
  rintro α ⟨q, hq, hqP, a, hcop, hα⟩
  exact ⟨q, hq, hqP, a, hcop, hα.trans
    (inv_anti₀ (div_pos hH hP) (div_le_div_of_nonneg_right hHK hP.le))⟩

/-- P0088 page 7 display 28. Subtract the principal model on the inner arcs
and split at the inner arcs. This is the exact four term identity for the
sealed major error. -/
theorem major_error_decomposition {X B ε H : ℝ} (hX : 3 ≤ X)
    (hB : 0 < B)
    (hlo : X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H)
    (hhi : H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ))
    (n : ℕ) :
    let Y := windowY X ε
    let P := Real.log X ^ B
    majorError X Y H P n =
      (termA X Y H P n - series2 n P * (singInt X Y P n : ℂ)) +
        termB X Y H P n + termC X Y H P n + termD X Y H P n := by
  dsimp only
  have hdecomp : let Y := windowY X ε; let P := Real.log X ^ B
      majorIntegral X Y H P n =
        termA X Y H P n + termB X Y H P n + termC X Y H P n + termD X Y H P n := by
    let Y := windowY X ε
    let P := Real.log X ^ B
    have hX0 : 0 < X := by linarith
    have hL1 : 1 ≤ Real.log X := by
      rw [Real.le_log_iff_exp_le hX0]
      exact Real.exp_one_lt_three.le.trans hX
    have hP1 : 1 ≤ P := Real.one_le_rpow hL1 hB.le
    have hP : 0 < P := by linarith
    have hY : 0 < Y := Real.rpow_pos_of_pos hX0 _
    have hH : 0 < H := lt_of_lt_of_le (mul_pos
      (Real.rpow_pos_of_pos hX0 _) (zpow_pos hP _)) hlo
    have hHK : H ≤ Y * P ^ (-2 : ℤ) := hhi.trans
      (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hP1 (by norm_num)) hY.le)
    have hsub : majorArcs (Y * P ^ (-2 : ℤ)) P ⊆ majorArcs H P :=
      majorArcs_antitone hH hP hHK
    let e : ℝ → ℂ := fun α => fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ))
    let p : ℝ → ℂ := primeSum X Y
    let r : ℝ → ℂ := roughSum Y P
    let s : ℝ → ℂ := S1star X Y H P
    let t : ℝ → ℂ := S2star Y H P
    let M := Set.Ioc (0 : ℝ) 1 ∩ majorArcs H P
    let M0 := Set.Ioc (0 : ℝ) 1 ∩ majorArcs (Y * P ^ (-2 : ℤ)) P
    have he : MemLp e ⊤ volume := by
      simpa only [sub_zero] using fourier_shift_memLp_top (-(n : ℤ)) 0
    have hp : MemLp p ⊤ volume := primeSum_memLp_top X Y
    have hr : MemLp r ⊤ volume := roughSum_memLp_top Y P
    have hs : MemLp s ⊤ volume := S1star_memLp_top X Y H P
    have ht : MemLp t ⊤ volume := S2star_memLp_top Y H P
    have hint (f : ℝ → ℂ) (hf : MemLp f ⊤ volume) (U : Set ℝ)
        (hU : U ⊆ Set.Ioc (0 : ℝ) 1) : IntegrableOn f U := by
      have hper : IntegrableOn f (Set.Ioc (0 : ℝ) 1) :=
        MemLp.integrable (by simp) (hf.mono_measure Measure.restrict_le_self)
      exact hper.mono_set hU
    have hB : IntegrableOn (fun α => e α * (p α * (r α - t α))) M :=
      hint _ (he.mul (r := ⊤) (hp.mul (r := ⊤) (hr.sub ht))) _ Set.inter_subset_left
    have hpt : IntegrableOn (fun α => e α * (p α * t α)) M :=
      hint _ (he.mul (r := ⊤) (hp.mul (r := ⊤) ht)) _ Set.inter_subset_left
    have hst : IntegrableOn (fun α => e α * (s α * t α)) M0 :=
      hint _ (he.mul (r := ⊤) (hs.mul (r := ⊤) ht)) _ Set.inter_subset_left
    have hD : IntegrableOn (fun α => e α * ((p α - s α) * t α)) M0 :=
      hint _ (he.mul (r := ⊤) ((hp.sub hs).mul (r := ⊤) ht)) _ Set.inter_subset_left
    have hsplit := integral_inter_add_sdiff
      (measurableSet_majorArcs (Y * P ^ (-2 : ℤ)) P) hpt
    have hset0 : M ∩ majorArcs (Y * P ^ (-2 : ℤ)) P = M0 := by
      ext α
      constructor
      · exact fun h => ⟨h.1.1, h.2⟩
      · exact fun h => ⟨⟨h.1, hsub h.2⟩, h.2⟩
    have hsetC : M \ majorArcs (Y * P ^ (-2 : ℤ)) P =
        Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) := by
      ext α
      simp only [M, Set.mem_sdiff, Set.mem_inter_iff]
      tauto
    rw [hset0, hsetC] at hsplit
    change (∫ α in M, e α * (p α * r α)) =
      (∫ α in M0, e α * (s α * t α)) +
      (∫ α in M, e α * (p α * (r α - t α))) +
      (∫ α in Set.Ioc (0 : ℝ) 1 ∩
        (majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P), e α * (p α * t α)) +
      (∫ α in M0, e α * ((p α - s α) * t α))
    have hfirst : (∫ α in M, e α * (p α * r α)) =
        (∫ α in M, e α * (p α * (r α - t α))) +
        (∫ α in M, e α * (p α * t α)) := by
      rw [← integral_add hB hpt]
      congr 1
      ext α
      ring
    have hsecond : (∫ α in M0, e α * (p α * t α)) =
        (∫ α in M0, e α * (s α * t α)) +
        (∫ α in M0, e α * ((p α - s α) * t α)) := by
      rw [← integral_add hst hD]
      congr 1
      ext α
      ring
    rw [hfirst, ← hsplit, hsecond]
    ring
  have h := majorError_eq_major_integral X (windowY X ε) H (Real.log X ^ B) n
  simp_rw [Task556d.representationPolynomial_eq_prime_mul_rough] at h
  change majorError X (windowY X ε) H (Real.log X ^ B) n =
    majorIntegral X (windowY X ε) H (Real.log X ^ B) n - _ at h
  rw [h, hdecomp]
  ring

/-- P0088 page 5 display 16 and page 6 display 24. With the nonprime factor
bounded in mean square on a subset of the period, bound its integral against
the prime sum and the unit Fourier factor by Cauchy's inequality. -/
theorem prime_pair_integral_le {X Y P D : ℝ} (hXY : 0 ≤ X - Y) (hY : 1 ≤ Y)
    {S : Set ℝ} (hSI : S ⊆ Set.Ioc (0 : ℝ) 1)
    (G : ℝ → ℂ) (hG : MemLp G ⊤ volume)
    (hD : 0 ≤ D) (henergy : (∫ α in S, ‖G α‖ ^ 2) ≤ D * P ^ (-(1 / 2 : ℝ)))
    (hP : 0 < P) (n : ℕ) :
    ‖∫ α in S, fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) * (primeSum X Y α * G α)‖ ≤
      Real.sqrt (2 * D) * Real.sqrt Y * P ^ (-(1 / 4 : ℝ)) := by
  have : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hSI).trans_lt measure_Ioc_lt_top).ne
  have hf := ((primeSum_memLp_top X Y).norm.mono_measure
    (Measure.restrict_le_self (s := S))).mono_exponent (p := ENNReal.ofReal 2) le_top
  have hg := (hG.norm.mono_measure
    (Measure.restrict_le_self (s := S))).mono_exponent (p := ENNReal.ofReal 2) le_top
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun α => norm_nonneg (primeSum X Y α))
    (Filter.Eventually.of_forall fun α => norm_nonneg (G α)) hf hg
  have hnorm : ‖∫ α in S, fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) * (primeSum X Y α * G α)‖ ≤
      ∫ α in S, ‖primeSum X Y α‖ * ‖G α‖ := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1
    ext α
    have h1 : ‖fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ))‖ = 1 := Circle.norm_coe _
    rw [norm_mul, norm_mul, h1, one_mul]
  have hmono : (∫ α in S, ‖primeSum X Y α‖ ^ 2) ≤ 2 * Y := by
    calc
      _ ≤ ∫ α in Set.Ioc (0 : ℝ) 1, ‖primeSum X Y α‖ ^ 2 := by
        apply setIntegral_mono_set
        · exact ((continuous_finsetSum ((primeWindow X Y).filter Nat.Prime)
            (fun m _ => (fourier (m : ℤ)).continuous.comp (AddCircle.continuous_mk' 1))).norm.pow
            2).integrableOn_Ioc
        · exact Filter.Eventually.of_forall fun α => by positivity
        · exact Filter.Eventually.of_forall hSI
      _ ≤ 2 * Y := by
        rw [← intervalIntegral.integral_of_le zero_le_one]
        exact Task556d.primeSum_parseval_le hXY hY
  simp only [Real.rpow_two] at hH
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hH
  have hp : Real.sqrt (P ^ (-(1 / 2 : ℝ))) = P ^ (-(1 / 4 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hP.le]
    norm_num
  calc
    _ ≤ _ := hnorm
    _ ≤ _ := hH
    _ ≤ Real.sqrt (2 * Y) * Real.sqrt (D * P ^ (-(1 / 2 : ℝ))) :=
      mul_le_mul (Real.sqrt_le_sqrt hmono) (Real.sqrt_le_sqrt henergy)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul hD, hp,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      ring

/-- P0088 page 6 display 26. Drop the unit Fourier factor when estimating
the inner major arc prime correction. -/
theorem inner_prime_correction_norm_le (X Y H P : ℝ) (n : ℕ) :
    ‖termD X Y H P n‖ ≤
      ∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs (Y * P ^ (-2 : ℤ)) P,
        ‖(primeSum X Y α - S1star X Y H P α) * S2star Y H P α‖ := by
  unfold termD
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  congr 1
  ext α
  rw [norm_mul, show ‖fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ))‖ = 1 from
    Circle.norm_coe _, one_mul]

#print axioms fourier_shift_memLp_top
#print axioms T1_memLp_top
#print axioms T2_memLp_top
#print axioms measurableSet_arc
#print axioms S1star_memLp_top
#print axioms primeSum_memLp_top
#print axioms majorArcs_antitone

end LeanLab.KumchevLiu2007.BlockSplit628

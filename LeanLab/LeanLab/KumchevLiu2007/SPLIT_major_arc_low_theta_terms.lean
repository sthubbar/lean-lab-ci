/-
Kumchev and Liu 2007, P0088. The low theta2 major arc LEAF
Task768c.leaf_major_arc_block_low_theta, page 7 display 28 on blocks of the
low slice, split as Task628.major_arc_block splits it: the four term identity
of display 28, proved here for every positive block length, and the bounds of
displays 27, 20, 24 and 26 for the four terms on the low slice blocks.
The private measurability helpers of BlockMajorModels628 are copied, since
that file keeps them private.

No paper error is claimed. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.BlockMajorModels628

namespace LeanLab.KumchevLiu2007.Task768e

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: P0088 page 7 display 27, the first term of display 28 against S2(n, P) I(n), low theta2 slice. Class HARD.
CITED. Same body as BlockSplit628.block_inner_model_tail with the block
length from Y ^ (2/3 + eta) P ^ (-4) to below X ^ (7/18 + eps) P ^ (-4) and at
most Y P ^ (-4); page 15 checks A1.2 and A2.2 for theta2 above 1/2. -/
theorem leaf_termA_low_theta :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ,
          X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ n : ℕ,
          ‖termA X (windowY X ε) H (Real.log X ^ B) n -
            series2 n (Real.log X ^ B) * (singInt X (windowY X ε) (Real.log X ^ B) n : ℂ)‖ ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  sorry

/-- LEAF: P0088 page 6 display 20, the second term of display 28, low theta2 slice. Class HARD.
CITED. Gallagher's lemma with hypothesis A2.2; the edge term needs only H at
most about Y P ^ (-4). Same body as BlockSplit628.bound_termB on the low
slice blocks. -/
theorem leaf_termB_low_theta :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ,
          X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ n : ℕ, ‖termB X (windowY X ε) H (Real.log X ^ B) n‖ ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  sorry

/-- LEAF: P0088 page 6 display 24, the third term of display 28 over M minus M0, low theta2 slice. Class HARD.
CITED. Same body as BlockSplit628.bound_termC on the low slice blocks. -/
theorem leaf_termC_low_theta :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ,
          X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ n : ℕ, ‖termC X (windowY X ε) H (Real.log X ^ B) n‖ ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  sorry

/-- LEAF: P0088 page 7 display 26, the fourth term of display 28 over M0, low theta2 slice. Class HARD.
CITED. Hypothesis A1.2 for the primes, Siegel Walfisz in short intervals.
Same body as BlockSplit628.block_inner_prime_correction on the low slice
blocks; that existing leaf is closed only through the refuted
prime_short_interval_character, so this piece is open. -/
theorem leaf_termD_low_theta :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ,
          X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩
            majorArcs (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ)) (Real.log X ^ B),
          ‖(primeSum X (windowY X ε) α -
              S1star X (windowY X ε) H (Real.log X ^ B) α) *
            S2star (windowY X ε) H (Real.log X ^ B) α‖) ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  sorry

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

/-- P0088 page 7 display 28, the four term identity of
BlockSplit628.major_error_decomposition, for every positive block length H.
The 7/18 lower bound of the original is used there only to get H positive. -/
theorem major_error_decomposition_pos {X B ε H : ℝ} (hX : 3 ≤ X)
    (hB : 0 < B)
    (hHpos : 0 < H)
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
    have hH : 0 < H := hHpos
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

/-- P0088 page 7 display 28 squared on the blocks of the low theta2 slice,
from the four term LEAFs above, by the proof of Task628.major_arc_block.
Exact twin of Task768c.leaf_major_arc_block_low_theta. -/
theorem major_arc_block_low_theta_of_terms (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∀ η : ℝ, 0 < η →
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
          ∀ n : ℕ, ‖majorError X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2 ≤
            C * windowY X ε / Real.log X ^ A := by
  refine ⟨2 * A + 1, by linarith, ?_⟩
  intro B hB ε hε hε56 η hη
  have hBpos : 0 < B := by linarith
  obtain ⟨C1, X1, hC1, h27⟩ := leaf_termA_low_theta B hBpos ε hε hε56 η hη
  obtain ⟨C2, X2, hC2, h20⟩ := leaf_termB_low_theta B hBpos ε hε hε56 η hη
  obtain ⟨C3, X3, hC3, h24⟩ := leaf_termC_low_theta B hBpos ε hε hε56 η hη
  obtain ⟨C4, X4, hC4, h26⟩ := leaf_termD_low_theta B hBpos ε hε hε56 η hη
  set K := C1 + C2 + C3 + C4 with hK
  have hKpos : 0 < K := by positivity
  refine ⟨K ^ 2, max (max X1 (max X2 X3)) (max X4 3), by positivity,
    le_trans (by norm_num) (le_max_right _ _ |>.trans (le_max_right _ _)), ?_⟩
  intro X H hX hlo hmid hhi n
  have hX1 : X1 ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hX2 : X2 ≤ X := le_trans (le_max_left _ _ |>.trans (le_max_right _ _ |>.trans
    (le_max_left _ _))) hX
  have hX3 : X3 ≤ X := le_trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans
    (le_max_left _ _))) hX
  have hX4 : X4 ≤ X := le_trans (le_max_left _ _ |>.trans (le_max_right _ _)) hX
  have hX5 : (3 : ℝ) ≤ X := le_trans (le_max_right _ _ |>.trans (le_max_right _ _)) hX
  set Y := windowY X ε with hY
  set L := Real.log X with hLdef
  have hXpos : 0 < X := by linarith
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hXpos]
    exact Real.exp_one_lt_three.le.trans hX5
  have hLpos : 0 < L := by linarith
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hXpos _
  have hYnn : 0 ≤ Y := hYpos.le
  have hHpos : 0 < H := lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hYpos _)
    (zpow_pos (Real.rpow_pos_of_pos hLpos _) _)) hlo
  set E := ‖majorError X Y H (L ^ B) n‖ with hE
  set R := (L ^ B) ^ (-(1 / 4 : ℝ)) with hR
  have hsplit : majorError X Y H (L ^ B) n =
      (termA X Y H (L ^ B) n - series2 n (L ^ B) * (singInt X Y (L ^ B) n : ℂ)) +
        termB X Y H (L ^ B) n + termC X Y H (L ^ B) n + termD X Y H (L ^ B) n := by
    exact major_error_decomposition_pos hX5 hBpos hHpos hhi n
  have hbound : E ≤ K * Real.sqrt Y * R := by
    rw [hE, hsplit]
    have a1 := h27 X H hX1 hlo hmid hhi n
    have a2 := h20 X H hX2 hlo hmid hhi n
    have a3 := h24 X H hX3 hlo hmid hhi n
    have a4 := (inner_prime_correction_norm_le X Y H (L ^ B) n).trans
      (h26 X H hX4 hlo hmid hhi)
    calc _ ≤ ‖termA X Y H (L ^ B) n - series2 n (L ^ B) * (singInt X Y (L ^ B) n : ℂ)‖ +
          ‖termB X Y H (L ^ B) n‖ + ‖termC X Y H (L ^ B) n‖ + ‖termD X Y H (L ^ B) n‖ :=
            norm_add₄_le
      _ ≤ C1 * Real.sqrt Y * R + C2 * Real.sqrt Y * R + C3 * Real.sqrt Y * R +
          C4 * Real.sqrt Y * R := by gcongr
      _ = K * Real.sqrt Y * R := by rw [hK]; ring
  have hRsq : R ^ 2 ≤ L ^ (-A) := by
    have h1 : R = L ^ (B * (-(1 / 4 : ℝ))) := by rw [hR, ← Real.rpow_mul hLpos.le]
    have h2 : R ^ 2 = L ^ (-(B / 2)) := by
      rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
      congr 1
      push_cast
      ring
    rw [h2]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hEnn : 0 ≤ E := norm_nonneg _
  calc E ^ 2 ≤ (K * Real.sqrt Y * R) ^ 2 := pow_le_pow_left₀ hEnn hbound 2
    _ = K ^ 2 * Y * R ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hYnn]
    _ ≤ K ^ 2 * Y * L ^ (-A) := by gcongr
    _ = K ^ 2 * Y / L ^ A := by rw [Real.rpow_neg hLpos.le, div_eq_mul_inv]

end LeanLab.KumchevLiu2007.Task768e

#print axioms LeanLab.KumchevLiu2007.Task768e.major_error_decomposition_pos
#print axioms LeanLab.KumchevLiu2007.Task768e.major_arc_block_low_theta_of_terms

/-
Kumchev and Liu 2007, P0088. The second term of display 28 on the low theta2 slice,
page 6 display 20 with the Fourier energy before it.

The original leaf is Task768e.leaf_termB_low_theta, blocks H between
Y^(2/3+eta) P^(-4) and Y P^(-4), eps at most 5/6. In the standard slice the chain is
bound_termB, from block_square_correction_mean_square, from arc_localization and
block_square_character_energy, from block_square_character_short_energy, from
block_square_character_relative_energy, which is hypothesis A2.2 of pages 4 and 5
for the corrected square coefficients. This file copies that chain to the low slice.

LEAF: leaf_square_relative_energy_low, hypothesis A2.2 itself, page 15. Class HARD.
Everything else is PROVED here: the Saffari and Vaughan transfer from A2.2 to the
short energy, Gallagher's lemma to the Fourier energy, the localization to the
major arcs and the sum over characters and arcs, and the Cauchy step of display 20.
The only unproved declaration of the file is that leaf.

Where the copies differ from the standard slice. The lower bound on H enters only
through H > 0, through sqrt Y at most H P^(-1) after a log power adjustment, and
through 8 P^2 sqrt Y at most H, all derived from H at least Y^(2/3+eta) P^(-4)
as in ev_low of Task768k. The bound of the coefficients by three needs only that
the rough cutoff lies between e and sqrt m^2, which holds for every eps above 0.
The upper bound H at most Y P^(-4) is used as before, and the edge window below
Y/4 is handled by square_lower_edge. The hypothesis eps at most 7/18 of the copied
lemmas is replaced by eps at most 5/6 and is never used beyond positivity. The
hypothesis H below X^(7/18+eps) P^(-4) is carried along and not used by any proof.

Truth check of the leaf. The statement is the statement of
BlockSplit628.block_square_character_relative_energy with the low slice block
range. The coefficient is c_m = roughWeight(m) chi(m) minus the principal model f2Weight(m)
without any character factor, and the model is subtracted only when chi is the trivial
character. For chi principal modulo q the rough weight vanishes on m sharing a factor
with q, since the cutoff exceeds P, so chi(m) roughWeight(m) = roughWeight(m)
and the subtraction of f2Weight(m) is consistent. Hence the false form, the smooth
weight restricted by the character, is not used. Size check: a window of
delta t at most R squares, R = q H/P, holds at most R/sqrt Y + 1 values of m, the
trivial bound of the integral is R^2 and the leaf claims a saving of P^(-4), which
is the saving of display 24 on the standard slice. On the low slice the m window has
length at least Y^(1/6+eta) P^(-5), so a mean square saving of P^(-4) is the
variance of rough numbers in short intervals, which is of size equal to the length
and so far below P^(-4) times the length squared. The page 15 claim of A2.2 for
theta2 above 1/2 covers this range. No contradiction found.

No paper error is claimed. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_low_theta_termC
import LeanLab.KumchevLiu2007.SPLIT_block_inner_model_tail
import LeanLab.KumchevLiu2007.BlockSquareCharacters628
import LeanLab.KumchevLiu2007.SquareWindowPrefix628
import LeanLab.KumchevLiu2007.Gallagher634
import LeanLab.KumchevLiu2007.SPLIT_major_arc_low_theta_terms

namespace LeanLab.KumchevLiu2007.Task768b

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: P0088 page 4 and 5 hypothesis A2.2 for the corrected square coefficients, page 15, low theta2 slice. Class HARD.
CITED. Same statement as BlockSplit628.block_square_character_relative_energy
with the block length from Y^(2/3+eta) P^(-4) to below X^(7/18+eps) P^(-4) and at
most Y P^(-4), eps at most 5/6. The coefficient is the rough weight times chi minus
the principal model f2Weight without character factor when chi is trivial. -/
theorem leaf_square_relative_energy_low :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ χ : DirichletCharacter ℂ q, ∀ δ : ℝ, 0 < δ →
        δ ≤ (q : ℝ) * (H / Real.log X ^ B) / windowY X ε →
          (∫ t in windowY X ε / 4..windowY X ε,
              ‖∑ m ∈ (squareWindow (windowY X ε)).filter
                  (fun m : ℕ => t < (m : ℝ) ^ 2 ∧
                    (m : ℝ) ^ 2 ≤ t + δ * t),
                (roughWeight (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) m * χ m -
                  (if χ = 1 then ((f2Weight
                      (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ)
                   else 0))‖ ^ 2) ≤
            C * ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  sorry

/-- Page 15 Lemma 3.4 parameter margin on the low slice: eventually a block of length
at least Y^(2/3+eta) P^(-4) is longer than the square root of Y. Same proof as
Task628.block_root_eventually. -/
theorem block_root_low (B ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ X0 : ℝ, 3 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        Real.sqrt (windowY X ε) ≤ H := by
  have hd : 0 < 7 / 72 + ε / 12 + η * (7 / 12 + ε / 2) := by positivity
  have ht := (isLittleO_log_rpow_rpow_atTop (4 * B) hd).bound one_pos
  obtain ⟨X0, ht⟩ := Filter.eventually_atTop.mp ht
  refine ⟨max 3 X0, le_max_left _ _, ?_⟩
  intro X H hX hH
  have hX3 : 3 ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hP : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hL _
  have h := ht X ((le_max_right _ _).trans hX)
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at h
  have he : (Real.log X ^ B) ^ (4 : ℕ) = Real.log X ^ (4 * B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    congr 1
    norm_num
    ring
  have hroot : Real.sqrt (windowY X ε) = X ^ (7 / 24 + ε / 4) := by
    rw [Real.sqrt_eq_rpow, windowY, ← Real.rpow_mul hX0.le]
    congr 1
    ring
  have hlow : windowY X ε ^ (2 / 3 + η) =
      X ^ (7 / 18 + (ε / 3 + η * (7 / 12 + ε / 2))) := by
    unfold windowY
    rw [← Real.rpow_mul hX0.le]
    congr 1
    ring
  refine le_trans ?_ hH
  rw [hroot, hlow, zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hP 4), he]
  calc X ^ (7 / 24 + ε / 4) * Real.log X ^ (4 * B) ≤
      X ^ (7 / 24 + ε / 4) * X ^ (7 / 72 + ε / 12 + η * (7 / 12 + ε / 2)) := by gcongr
    _ = X ^ (7 / 18 + (ε / 3 + η * (7 / 12 + ε / 2))) := by
      rw [← Real.rpow_add hX0]
      congr 1
      ring


open Filter Asymptotics in
private theorem f2_ranges_wide :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
      ∀ m2 ∈ squareWindow (windowY X ε),
        Real.exp 1 ≤ windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
          windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ≤ Real.sqrt (m2 : ℝ) := by
  intro B hB ε hε
  have h1 := (isLittleO_log_rpow_rpow_atTop (B * 2) (by norm_num : (0:ℝ) < 7 / 48)).bound
    (by norm_num : (0:ℝ) < 1 / 3)
  have h2 := (tendsto_rpow_atTop hB).eventually_ge_atTop 2
  have h3 := Real.tendsto_log_atTop.eventually (h2)
  obtain ⟨X1, hX1⟩ := eventually_atTop.1 (h1.and h3)
  refine ⟨max X1 3, fun X hX m2 hm2 => ?_⟩
  obtain ⟨hA, hP2⟩ := hX1 X (le_trans (le_max_left _ _) hX)
  have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  have hX0 : 0 < X := by linarith
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  set Y := windowY X ε with hYdef
  set P := Real.log X ^ B with hPdef
  have hP : 0 < P := Real.rpow_pos_of_pos hlog _
  have hY : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hP2' : (2 : ℝ) ≤ P := hP2
  have hz : Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) = Y ^ (1 / 4 : ℝ) / P ^ 2 := by
    rw [zpow_neg]; simp [div_eq_mul_inv]
  have hPsq : P ^ 2 = Real.log X ^ (B * 2) := by
    rw [hPdef, ← Real.rpow_natCast, ← Real.rpow_mul hlog.le]
    norm_num
  have hY4 : X ^ (7 / 48 : ℝ) ≤ Y ^ (1 / 4 : ℝ) := by
    rw [hYdef, windowY, ← Real.rpow_mul hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at hA
  have hY4nn : 0 ≤ Y ^ (1 / 4 : ℝ) := Real.rpow_nonneg hY.le _
  rw [hz]
  constructor
  · rw [le_div_iff₀ (by positivity), hPsq]
    have he : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
    have hl0 : 0 ≤ Real.log X ^ (B * 2) := Real.rpow_nonneg hlog.le _
    nlinarith
  · -- m2 at least sqrt Y / 2, so sqrt m2 at least sqrt (sqrt Y / 2)
    have hm : Real.sqrt Y / 2 ≤ (m2 : ℝ) := (Finset.mem_filter.1 hm2).2.1
    have hsq : Real.sqrt Y = (Y ^ (1 / 4 : ℝ)) ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hY.le]; norm_num
    have hlhs : 0 ≤ Y ^ (1 / 4 : ℝ) / P ^ 2 := by positivity
    rw [Real.le_sqrt hlhs (by positivity : (0:ℝ) ≤ m2)]
    have hP4 : (4 : ℝ) ≤ P ^ 2 := by nlinarith
    rw [div_pow]
    have hden : 0 < (P ^ 2) ^ 2 := by positivity
    rw [div_le_iff₀ hden]
    have h16 : 16 ≤ (P ^ 2) ^ 2 := by nlinarith
    rw [hsq] at hm
    have hm0 : 0 ≤ (m2 : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h16 hm0]

private theorem block_trig_continuous (S : Finset ℕ) (w : ℕ → ℂ) (k : ℕ → ℤ) :
    Continuous (fun β : ℝ => ∑ m ∈ S, w m * fourier (k m) (β : AddCircle (1 : ℝ))) :=
  continuous_finsetSum _ (fun m _ =>
    continuous_const.mul ((fourier (k m)).continuous.comp (AddCircle.continuous_mk' 1)))

private theorem block_cont_roughSum (Y P : ℝ) : Continuous (roughSum Y P) := by
  unfold roughSum
  exact block_trig_continuous _ _ _

private theorem mem_arcPairs_bounds {P : ℝ} (hP : 0 ≤ P) {v : ℕ × ℕ} (hv : v ∈ arcPairs P) :
    1 ≤ v.1 ∧ (v.1 : ℝ) ≤ P ∧ v.2 ≤ v.1 ∧ Nat.Coprime v.2 v.1 := by
  unfold arcPairs at hv
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hv
  obtain ⟨⟨⟨h1, h2⟩, _⟩, h3, h4⟩ := hv
  refine ⟨h1, ?_, h3, h4⟩
  exact (Nat.cast_le.mpr h2).trans (Nat.floor_le hP)

private theorem arc_disjoint {P R : ℝ} (hP : 0 ≤ P) (hR : 2 * P < R) {v w : ℕ × ℕ}
    (hv : v ∈ arcPairs P) (hw : w ∈ arcPairs P) {α : ℝ}
    (hav : α ∈ arc R v) (haw : α ∈ arc R w) : v = w := by
  obtain ⟨hv1, hvP, hv2, hvc⟩ := mem_arcPairs_bounds hP hv
  obtain ⟨hw1, hwP, hw2, hwc⟩ := mem_arcPairs_bounds hP hw
  unfold arc at hav haw
  simp only [Set.mem_ofPred_eq] at hav haw
  have hRpos : 0 < R := by linarith
  have key : |((w.1 * v.2 : ℕ) : ℝ) - ((v.1 * w.2 : ℕ) : ℝ)| < 1 := by
    have e : ((w.1 * v.2 : ℕ) : ℝ) - ((v.1 * w.2 : ℕ) : ℝ) =
        (v.1 : ℝ) * ((w.1 : ℝ) * α - w.2) - (w.1 : ℝ) * ((v.1 : ℝ) * α - v.2) := by
      push_cast; ring
    rw [e]
    calc _ ≤ |(v.1 : ℝ) * ((w.1 : ℝ) * α - w.2)| + |(w.1 : ℝ) * ((v.1 : ℝ) * α - v.2)| :=
          abs_sub _ _
      _ = (v.1 : ℝ) * |(w.1 : ℝ) * α - w.2| + (w.1 : ℝ) * |(v.1 : ℝ) * α - v.2| := by
          rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
      _ ≤ P * R⁻¹ + P * R⁻¹ := by
          gcongr
      _ = 2 * P / R := by ring
      _ < 1 := by rw [div_lt_one hRpos]; exact hR
  have heq : w.1 * v.2 = v.1 * w.2 := by
    have : ((w.1 * v.2 : ℕ) : ℤ) = ((v.1 * w.2 : ℕ) : ℤ) := by
      have h := key
      rw [← Int.cast_natCast (R := ℝ), ← Int.cast_natCast (R := ℝ) (v.1 * w.2), ← Int.cast_sub,
        ← Int.cast_abs] at h
      have h' : |((w.1 * v.2 : ℕ) : ℤ) - ((v.1 * w.2 : ℕ) : ℤ)| < 1 := by exact_mod_cast h
      have := abs_lt.mp h'
      omega
    exact_mod_cast this
  have h1 : v.1 ∣ w.1 := by
    have : v.1 ∣ v.2 * w.1 := ⟨w.2, by rw [mul_comm v.2, heq]⟩
    exact (Nat.Coprime.dvd_of_dvd_mul_left hvc.symm this)
  have h2 : w.1 ∣ v.1 := by
    have : w.1 ∣ w.2 * v.1 := ⟨v.2, by rw [heq]; ring⟩
    exact (Nat.Coprime.dvd_of_dvd_mul_left hwc.symm this)
  have hq : v.1 = w.1 := Nat.dvd_antisymm h1 h2
  have ha : v.2 = w.2 := by
    rw [hq] at heq
    exact Nat.eq_of_mul_eq_mul_left (by omega) heq
  exact Prod.ext hq ha

private theorem cover {H P α : ℝ} (_hP : 0 ≤ P) (hR : 1 < H / P) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hM : α ∈ majorArcs H P) : ∃ v ∈ arcPairs P, α ∈ arc (H / P) v := by
  obtain ⟨q, hq1, hqP, a, hcop, hab⟩ := hM
  have hinv : (H / P)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  have hlt := (abs_lt.mp (lt_of_le_of_lt hab hinv))
  obtain ⟨hα0, hα1⟩ := hα
  have hqα : (q : ℝ) * α ≤ q := by
    have : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    nlinarith
  have hqα0 : 0 < (q : ℝ) * α := mul_pos (by exact_mod_cast hq1) hα0
  have ha0 : (0 : ℤ) ≤ a := by
    have : (-1 : ℝ) < a := by linarith
    have : (-1 : ℤ) < a := by exact_mod_cast this
    omega
  have haq : a ≤ (q : ℤ) := by
    have : (a : ℝ) < q + 1 := by linarith
    have : a < (q : ℤ) + 1 := by exact_mod_cast this
    omega
  refine ⟨(q, a.toNat), ?_, ?_⟩
  · unfold arcPairs
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    have hqf : q ≤ ⌊P⌋₊ := Nat.le_floor hqP
    refine ⟨⟨⟨hq1, hqf⟩, by omega⟩, by omega, ?_⟩
    have : IsCoprime ((a.toNat : ℕ) : ℤ) (q : ℤ) := by rwa [Int.toNat_of_nonneg ha0]
    exact Nat.isCoprime_iff_coprime.mp this
  · unfold arc
    simp only [Set.mem_ofPred_eq]
    have : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by
      have : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha0
      exact_mod_cast this
    rw [this]; exact hab

private theorem S2star_on_arc {Y H P α : ℝ} (hP : 0 ≤ P) (hR : 2 * P < H / P) {v : ℕ × ℕ}
    (hv : v ∈ arcPairs P) (hα : α ∈ arc (H / P) v) :
    S2star Y H P α = U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ) *
      T2 Y P (α - v.2 / v.1) := by
  unfold S2star
  rw [Finset.sum_eq_single v]
  · rw [Set.indicator_of_mem hα]
  · intro w hw hwv
    rw [Set.indicator_of_notMem]
    intro hαw
    exact hwv (arc_disjoint hP hR hw hv hαw hα)
  · intro h; exact absurd hv h

private theorem arc_eq_Icc {R : ℝ} (_hR : 0 < R) {v : ℕ × ℕ} (hv : 1 ≤ v.1) :
    arc R v = Set.Icc ((v.2 : ℝ) / v.1 + -((v.1 : ℝ) * R)⁻¹) ((v.2 : ℝ) / v.1 + ((v.1 : ℝ) * R)⁻¹) := by
  have hq : (0 : ℝ) < v.1 := by exact_mod_cast hv
  ext α
  simp only [arc, Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
  have key : ((v.1 : ℝ) * R)⁻¹ = R⁻¹ / v.1 := by rw [mul_inv]; ring
  rw [key]
  have e1 : (v.1 : ℝ) * α - v.2 = (α - v.2 / v.1) * v.1 := by field_simp
  rw [e1]
  generalize hd : α - v.2 / v.1 = d
  have hα : α = v.2 / v.1 + d := by rw [← hd]; ring
  rw [hα]
  constructor
  · rintro ⟨h1, h2⟩
    have a1 : -R⁻¹ / v.1 ≤ d := (div_le_iff₀ hq).mpr h1
    have a2 : d ≤ R⁻¹ / v.1 := (le_div_iff₀ hq).mpr h2
    rw [neg_div] at a1
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have a1 : -R⁻¹ / v.1 ≤ d := by rw [neg_div]; linarith
    have a2 : d ≤ R⁻¹ / v.1 := by linarith
    exact ⟨(div_le_iff₀ hq).mp a1, (le_div_iff₀ hq).mp a2⟩

private theorem arc_measurable (R : ℝ) (v : ℕ × ℕ) : MeasurableSet (arc R v) := by
  unfold arc
  exact measurableSet_le (by fun_prop) measurable_const

private theorem cont_T2 (Y P : ℝ) : Continuous (fun β : ℝ => T2 Y P β) := by
  unfold T2
  exact block_trig_continuous _ _ _

private theorem integral_bound {Y H P : ℝ} (hP : 0 ≤ P) (hR1 : 1 < H / P) (hR : 2 * P < H / P) :
    (∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs H P,
        ‖roughSum Y P α - S2star Y H P α‖ ^ 2) ≤
      ∑ v ∈ arcPairs P,
        ∫ β in -((v.1 : ℝ) * (H / P))⁻¹..((v.1 : ℝ) * (H / P))⁻¹,
          ‖roughSum Y P ((v.2 : ℝ) / v.1 + β) -
            U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ) * T2 Y P β‖ ^ 2 := by
  set R := H / P with hRdef
  have hRpos : 0 < R := by linarith
  set f : ℝ → ℝ := fun α => ‖roughSum Y P α - S2star Y H P α‖ ^ 2 with hf
  let g : ℕ × ℕ → ℝ → ℝ := fun v α =>
    ‖roughSum Y P α - U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ) * T2 Y P (α - v.2 / v.1)‖ ^ 2
  have hg : ∀ v, Continuous (g v) := fun v => by
    have h1 := block_cont_roughSum Y P
    have h2 := cont_T2 Y P
    simp only [g]
    fun_prop
  have hfg : ∀ v ∈ arcPairs P, Set.EqOn f (g v) (arc R v) := by
    intro v hv α hα
    simp only [hf, g]
    rw [S2star_on_arc hP hR hv hα]
  have hint : ∀ v ∈ arcPairs P, IntegrableOn f (arc R v) := by
    intro v hv
    have h1 := (mem_arcPairs_bounds hP hv).1
    have : IntegrableOn (g v) (arc R v) := by
      rw [arc_eq_Icc hRpos h1]
      exact (hg v).integrableOn_Icc
    exact this.congr_fun (hfg v hv).symm (arc_measurable R v)
  have hdisj : Set.Pairwise (↑(arcPairs P)) (Function.onFun Disjoint fun v => arc R v) := by
    intro v hv w hw hvw
    rw [Function.onFun, Set.disjoint_left]
    intro α hαv hαw
    exact hvw (arc_disjoint hP hR hv hw hαv hαw)
  have hU : IntegrableOn f (⋃ v ∈ arcPairs P, arc R v) :=
    (integrableOn_finset_iUnion).mpr hint
  calc (∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs H P, f α)
      ≤ ∫ α in ⋃ v ∈ arcPairs P, arc R v, f α := by
        apply setIntegral_mono_set hU
        · exact Filter.Eventually.of_forall (fun α => by positivity)
        · apply Filter.Eventually.of_forall
          intro α hα
          obtain ⟨v, hv, hαv⟩ := cover hP hR1 hα.1 hα.2
          exact Set.mem_biUnion hv hαv
    _ = ∑ v ∈ arcPairs P, ∫ α in arc R v, f α :=
        integral_biUnion_finset _ (fun v _ => arc_measurable R v) hdisj hint
    _ = _ := by
        apply Finset.sum_congr rfl
        intro v hv
        have h1 := (mem_arcPairs_bounds hP hv).1
        rw [setIntegral_congr_fun (arc_measurable R v) (hfg v hv), arc_eq_Icc hRpos h1,
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le]
        · have e : ∀ β : ℝ, ‖roughSum Y P ((v.2 : ℝ) / v.1 + β) -
              U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ) * T2 Y P β‖ ^ 2 =
              g v ((v.2 : ℝ) / v.1 + β) := fun β => by simp only [g, add_sub_cancel_left]
          simp_rw [e]
          rw [intervalIntegral.integral_comp_add_left (g v) ((v.2 : ℝ) / v.1)]
        · have : 0 < ((v.1 : ℝ) * R)⁻¹ := inv_pos.mpr (mul_pos (by exact_mod_cast h1) hRpos)
          linarith

private theorem card_arcPairs_le {P : ℝ} (hP : 1 ≤ P) : ((arcPairs P).card : ℝ) ≤ 2 * P ^ 2 := by
  have hc : (arcPairs P).card ≤ ⌊P⌋₊ * (⌊P⌋₊ + 1) := by
    unfold arcPairs
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product, Nat.card_Icc, Finset.card_range, Nat.add_sub_cancel]
  have hf : (⌊P⌋₊ : ℝ) ≤ P := Nat.floor_le (by linarith)
  have hf0 : (0 : ℝ) ≤ ⌊P⌋₊ := Nat.cast_nonneg _
  calc ((arcPairs P).card : ℝ) ≤ ((⌊P⌋₊ * (⌊P⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast hc
    _ = (⌊P⌋₊ : ℝ) * ((⌊P⌋₊ : ℝ) + 1) := by push_cast; ring
    _ ≤ P * (P + P) := by gcongr
    _ = 2 * P ^ 2 := by ring
/-- Page 15 coefficient bound by three for the corrected square defect. Same proof as
BlockSplit628.eventual_square_defect_bound without the hypothesis eps at most 7/18. -/
theorem defect_bound_wide (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∃ X0 : ℝ, ∀ X ≥ X0, ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
      ∀ m ∈ squareWindow (windowY X ε),
        ‖roughWeight (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) m * χ m -
          (if χ = 1 then ((f2Weight (windowY X ε ^ (1 / 4 : ℝ) *
            (Real.log X ^ B) ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ) else 0)‖ ≤ 3 := by
  obtain ⟨X0, hX0⟩ := f2_ranges_wide B hB ε hε
  refine ⟨X0, ?_⟩
  intro X hX q χ m hm
  obtain ⟨h1, h2⟩ := hX0 X hX m hm
  let z := windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)
  have hrough : ‖roughWeight z m * χ m‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (roughWeight_norm_le_one z m) (norm_nonneg _)).trans
      (by simpa using DirichletCharacter.norm_le_one χ m)
  have hf2 : ‖(if χ = 1 then (f2Weight z m : ℂ) else 0)‖ ≤ 2 := by
    split_ifs
    · simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_f2Weight_le_two z m h1 h2
    · simp
  exact (norm_sub_le _ _).trans (by linarith)

/-- P0088 page 6 before display 20, Saffari and Vaughan page 25. The single character
short energy on the low slice, from hypothesis A2.2 as the leaf above. Copy of
BlockSplit628.block_square_character_short_energy. -/
theorem short_energy_low :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ χ : DirichletCharacter ℂ q,
          (∫ t in (windowY X ε / 4 - (q : ℝ) * (H / Real.log X ^ B) / 2)..windowY X ε,
              ‖∑ m ∈ (squareWindow (windowY X ε)).filter
                  (fun m : ℕ => t < (m : ℝ) ^ 2 ∧
                    (m : ℝ) ^ 2 ≤ t + (q : ℝ) * (H / Real.log X ^ B) / 2),
                (roughWeight (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) m * χ m -
                  (if χ = 1 then ((f2Weight
                      (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ)
                   else 0))‖ ^ 2) ≤
            C * ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  intro B hB ε hε hε' η hη
  obtain ⟨C, X0, hC, hrel⟩ := leaf_square_relative_energy_low B hB ε hε hε' η hη
  obtain ⟨X1, hX13, hroot⟩ := block_root_low (5 * B / 4) ε η hε hη
  obtain ⟨X2, hcoeff⟩ := defect_bound_wide B ε hB hε
  refine ⟨81 + 1728 * C, max X0 (max X1 X2), by positivity, ?_⟩
  intro X H hX hlo hmid hhi q hq hqP χ
  have hX1 : X1 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hX2 : X2 ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hX3 : 3 ≤ X := hX13.trans hX1
  have hXpos : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  let Y := windowY X ε
  let P := Real.log X ^ B
  let R := (q : ℝ) * (H / P)
  let w := R / 2
  let z := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  let S := squareWindow Y
  let c : ℕ → ℂ := fun m => roughWeight z m * χ m -
      (if χ = 1 then (f2Weight z m : ℂ) else 0)
  have hY : 0 < Y := Real.rpow_pos_of_pos hXpos _
  have hP : 0 < P := Real.rpow_pos_of_pos hL _
  have hH : 0 < H := (mul_pos (Real.rpow_pos_of_pos hY _) (zpow_pos hP _)).trans_le hlo
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hR : 0 < R := mul_pos (by linarith) (div_pos hH hP)
  have hw : 0 < w := by dsimp [w]; positivity
  have hwR : w ≤ R := by dsimp [w]; linarith
  have hP1 : 1 ≤ P := by
    have h1 : 1 ≤ Real.log X := (Real.le_log_iff_exp_le hXpos).mpr
      ((by have := Real.exp_one_lt_d9; norm_num at this; linarith : Real.exp 1 ≤ 3).trans hX3)
    exact Real.one_le_rpow h1 hB.le
  have hpinv : P ^ (-4 : ℤ) ≤ 1 := by
    rw [zpow_neg, zpow_ofNat]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hP1)
  have hSH : R ≤ H := by
    dsimp [R]
    rw [← mul_div_assoc, div_le_iff₀ hP]
    exact (mul_le_mul_of_nonneg_right hqP hH.le).trans_eq (mul_comm P H)
  have hRY : R ≤ Y := (hSH.trans hhi).trans
    ((mul_le_mul_of_nonneg_left hpinv hY.le).trans_eq (mul_one _))
  have hR_pow : R / Y ≤ P ^ (-4 : ℤ) := by
    rw [div_le_iff₀ hY, mul_comm]
    exact hSH.trans hhi
  have hLog : (Real.log X ^ (5 * B / 4)) ^ (-4 : ℤ) * P = P ^ (-4 : ℤ) := by
    dsimp [P]
    rw [← Real.rpow_intCast, ← Real.rpow_mul hL.le, ← Real.rpow_intCast,
      ← Real.rpow_mul hL.le, ← Real.rpow_add hL]
    push_cast
    congr 1
    ring
  have hRoot : Real.sqrt Y ≤ R := by
    have h := hroot X (H / P) hX1 (by
      rw [le_div_iff₀ hP, mul_assoc, hLog]
      exact hlo)
    exact h.trans ((one_mul (H / P)).symm ▸ mul_le_mul_of_nonneg_right hq' (div_pos hH hP).le)
  have hS (m : ℕ) (hm : m ∈ S) : Real.sqrt Y / 2 ≤ (m : ℝ) ∧ (m : ℝ) ^ 2 ≤ Y := by
    have hm' := (Finset.mem_filter.mp hm).2
    exact ⟨hm'.1, le_trans (pow_le_pow_left₀ (Nat.cast_nonneg m) hm'.2.le 2) (Real.sq_sqrt hY.le).le⟩
  have hLow := square_lower_edge S c hY hw.le (by norm_num : (0 : ℝ) ≤ 3)
    (fun m hm => (hS m hm).1) (fun m hm => hcoeff X hX2 χ m hm)
  have hScale : w * ((w / Real.sqrt Y + 2) * 3) ^ 2 ≤ 81 * R ^ 2 * P ^ (-4 : ℤ) := by
    have hs : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY
    have hn : 1 ≤ R / Real.sqrt Y := (le_div_iff₀ hs).mpr (by simpa using hRoot)
    have hwdiv : w / Real.sqrt Y ≤ R / Real.sqrt Y := div_le_div_of_nonneg_right hwR hs.le
    have hsize : (w / Real.sqrt Y + 2) * 3 ≤ 9 * (R / Real.sqrt Y) := by linarith
    calc
      _ ≤ R * (9 * (R / Real.sqrt Y)) ^ 2 :=
        mul_le_mul hwR (pow_le_pow_left₀ (by positivity) hsize 2) (sq_nonneg _) hR.le
      _ = 81 * R ^ 2 * (R / Y) := by
        rw [mul_pow, div_pow, Real.sq_sqrt hY.le]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hR_pow (by positivity)
  have hInterior := finite_square_window_interior_transfer S c hY hR hRY
    (show 0 ≤ C * R ^ 2 * P ^ (-4 : ℤ) by positivity) (fun m hm => (hS m hm).2)
    (fun δ hδ hδ' => hrel X H ((le_max_left _ _).trans hX) hlo hmid hhi q hq hqP χ δ hδ hδ')
  change (∫ t in (Y / 4 - w)..Y,
    ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m‖ ^ 2) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (Eq33RouteD.short_sum_sq_intervalIntegrable S c w (Y / 4 - w) (Y / 4))
    (Eq33RouteD.short_sum_sq_intervalIntegrable S c w (Y / 4) Y)]
  calc
    _ ≤ 81 * R ^ 2 * P ^ (-4 : ℤ) + 1728 * (C * R ^ 2 * P ^ (-4 : ℤ)) :=
      add_le_add (hLow.trans hScale) hInterior
    _ = _ := by ring

/-- P0088 page 6 before display 20. Gallagher's lemma on the low slice: the Fourier
energy of one character on the arc, from the short energy. Copy of
BlockSplit628.block_square_character_energy. -/
theorem energy_low :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ χ : DirichletCharacter ℂ q,
          (∫ β in -((q : ℝ) * (H / Real.log X ^ B))⁻¹..((q : ℝ) * (H / Real.log X ^ B))⁻¹,
              ‖∑ m ∈ squareWindow (windowY X ε),
                (roughWeight (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) m * χ m -
                  (if χ = 1 then ((Task556a.f2Weight
                      (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ)
                   else 0)) * fourier ((m ^ 2 : ℕ) : ℤ) (β : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * (Real.log X ^ B) ^ (-4 : ℤ) := by
  intro B hB ε hε hε' η hη
  obtain ⟨C, X0, hC, hshort⟩ := short_energy_low B hB ε hε hε' η hη
  refine ⟨π ^ 2 * C, max 3 X0, by positivity, ?_⟩
  intro X H hX hlo hmid hhi q hq hqP χ
  have hX3 : 3 ≤ X := (le_max_left _ _).trans hX
  let Y := windowY X ε
  let P := Real.log X ^ B
  have hX0' : 0 < X := by linarith
  have hY : 0 < Y := Real.rpow_pos_of_pos hX0' _
  have hP : 0 < P := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  have hH : 0 < H :=
    (mul_pos (Real.rpow_pos_of_pos hY _) (zpow_pos hP _)).trans_le hlo
  let R := (q : ℝ) * (H / P)
  have hR : 0 < R := mul_pos (by exact_mod_cast hq) (div_pos hH hP)
  let c : ℕ → ℂ := fun m =>
    roughWeight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) m * χ m -
      (if χ = 1 then ((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ)
       else 0)
  let f : ℕ → ℝ := fun m => (m : ℝ) ^ 2
  have hf : ∀ m ∈ squareWindow Y, Y / 4 ≤ f m ∧ f m ≤ Y := by
    intro m hm
    have hwin := (Finset.mem_filter.mp hm).2
    have hs := Real.sq_sqrt hY.le
    have hr := Real.sqrt_nonneg Y
    dsimp [f]
    constructor <;> nlinarith [hwin.1, hwin.2, sq_nonneg (m : ℝ)]
  have hb : (2 : ℝ) * (R / 2) * R⁻¹ ≤ 1 := by
    field_simp
    ring_nf
    exact le_rfl
  have h := LeanLab.BHP1997.Gallagher605.gallagher_window_smoothing
    (squareWindow Y) c f (show 0 < R / 2 by positivity)
    (T := R⁻¹) (inv_pos.mpr hR).le (by linarith [hb])
  rw [Task634.frequencyWindow_energy_interval (squareWindow Y) c f (R / 2)
    (Y / 4) Y (by positivity) (by linarith) hf] at h
  have he (β : ℝ) (m : ℕ) :
      LeanLab.PNTPort.LargeSieve.e (f m * β) =
        (fourier ((m ^ 2 : ℕ) : ℤ) (β : AddCircle (1 : ℝ)) : ℂ) := by
    rw [Task556d.fourier_nat_eq_e, Nat.cast_pow]
  simp_rw [he] at h
  have hs := hshort X H ((le_max_right _ _).trans hX) hlo hmid hhi q hq hqP χ
  have hScale : π ^ 2 / (4 * (R / 2) ^ 2) = (π / R) ^ 2 := by
    field_simp [hR.ne']
    norm_num
  rw [hScale] at h
  calc
    _ ≤ _ := h
    _ ≤ (π / R) ^ 2 * (C * R ^ 2 * P ^ (-4 : ℤ)) :=
      mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = _ := by
      have hp : (π / R) ^ 2 * (C * R ^ 2) = π ^ 2 * C := by
        field_simp [hR.ne']
      rw [← mul_assoc, hp]

/-- P0088 page 4 display 15 and page 5 display 16 to 19, low slice. The mean square over
the major arcs is at most the sum over the arcs of the mean squares in beta. Copy of
BlockSplit628.arc_localization, with 2 P^2 less than H derived from the low slice. -/
theorem arc_localization_low :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η →
      ∃ X0 : ℝ, ∀ X H : ℝ, X0 ≤ X →
        windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs H (Real.log X ^ B),
          ‖roughSum (windowY X ε) (Real.log X ^ B) α -
            S2star (windowY X ε) H (Real.log X ^ B) α‖ ^ 2) ≤
          ∑ v ∈ arcPairs (Real.log X ^ B),
            ∫ β in -((v.1 : ℝ) * (H / Real.log X ^ B))⁻¹..((v.1 : ℝ) * (H / Real.log X ^ B))⁻¹,
              ‖roughSum (windowY X ε) (Real.log X ^ B) ((v.2 : ℝ) / v.1 + β) -
                U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ) *
                  T2 (windowY X ε) (Real.log X ^ B) β‖ ^ 2 := by
  intro B hB ε hε η hη
  obtain ⟨X0, hL⟩ := Task768k.ev_low (η := η) hB hε hη
  refine ⟨X0, fun X H hX hlo => ?_⟩
  obtain ⟨hX3, hbig⟩ := hL X hX
  have hXpos : 0 < X := by linarith
  have hlog1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]
    exact Real.exp_one_lt_three.le.trans hX3
  set P := Real.log X ^ B with hPdef
  set Y := windowY X ε with hYdef
  have hP1 : 1 ≤ P := Real.one_le_rpow hlog1 hB.le
  have hP : 0 < P := by linarith
  have hY1 : 1 ≤ Y := Real.one_le_rpow (by linarith) (by linarith)
  have hsY1 : 1 ≤ Real.sqrt Y := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hY1
  have hz : P ^ (-4 : ℤ) = (P ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
  have hH8 : 8 * P ^ 2 * Real.sqrt Y ≤ H := by
    refine le_trans ?_ hlo
    rw [hz]
    have h4 : 0 < P ^ 4 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ h4]
    calc 8 * P ^ 2 * Real.sqrt Y * P ^ 4 = 8 * P ^ 6 * Real.sqrt Y := by ring
      _ ≤ _ := hbig
  have hRP : 2 * P < H / P := by
    rw [lt_div_iff₀ hP]
    nlinarith [mul_le_mul_of_nonneg_left hsY1 (by positivity : (0 : ℝ) ≤ 8 * P ^ 2)]
  have hR1 : 1 < H / P := by linarith
  exact integral_bound hP.le hR1 hRP

/-- P0088 pages 5 and 6 displays 18 to 20 on the low slice. Sum the single character mean
squares over characters and over the distinct major arcs. Copy of
BlockSplit628.block_square_correction_mean_square. -/
theorem correction_mean_square_low :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs H (Real.log X ^ B),
          ‖roughSum (windowY X ε) (Real.log X ^ B) α -
            S2star (windowY X ε) H (Real.log X ^ B) α‖ ^ 2) ≤
            C * (Real.log X ^ B) ^ (-(1 / 2 : ℝ)) := by
  intro B hB ε hε hε' η hη
  obtain ⟨C1, X1, hC1, k1⟩ := energy_low B hB ε hε hε' η hη
  obtain ⟨X2, k2⟩ := arc_localization_low B hB ε hε η hη
  obtain ⟨X3, k3⟩ := Filter.eventually_atTop.mp (roughWeight_eventually_coprime B ε hε)
  refine ⟨2 * C1, max (max X1 X2) (max X3 3), by positivity, ?_⟩
  intro X H hX hlo hmid hhi
  have hX1 : X1 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX2 : X2 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX3 : X3 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX3' : (3 : ℝ) ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hL1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hP1 : 1 ≤ Real.log X ^ B := Real.one_le_rpow hL1 hB.le
  have hcopX := k3 X hX3
  set P := Real.log X ^ B with hPdef
  set Y := windowY X ε with hYdef
  have hP0 : 0 < P := by linarith
  have hP4 : 0 < P ^ (-4 : ℤ) := zpow_pos hP0 _
  have hH : 0 < H := lt_of_lt_of_le (by
    have : 0 < Y ^ (2 / 3 + η) := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (by linarith) _) _
    positivity) hlo
  have harc : ∀ v ∈ arcPairs P,
      (∫ β in -((v.1 : ℝ) * (H / P))⁻¹..((v.1 : ℝ) * (H / P))⁻¹,
        ‖roughSum Y P ((v.2 : ℝ) / v.1 + β) -
          U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ) * T2 Y P β‖ ^ 2) ≤
        P * (C1 * P ^ (-4 : ℤ)) := by
    intro v hv
    obtain ⟨hvp, -, hcop⟩ := Finset.mem_filter.mp hv
    have hq := (Finset.mem_Icc.mp (Finset.mem_product.mp hvp).1)
    have hq1 : 1 ≤ v.1 := hq.1
    have hqP : (v.1 : ℝ) ≤ P := (Nat.cast_le.mpr hq.2).trans (Nat.floor_le hP0.le)
    have : NeZero v.1 := ⟨by omega⟩
    have hr : -((v.1 : ℝ) * (H / P))⁻¹ ≤ ((v.1 : ℝ) * (H / P))⁻¹ := by
      have : 0 ≤ ((v.1 : ℝ) * (H / P))⁻¹ := by positivity
      linarith
    have hW : ∀ χ : DirichletCharacter ℂ v.1, Continuous (fun β : ℝ =>
        ‖∑ m ∈ squareWindow Y,
          (roughWeight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) m * χ m -
            (if χ = 1 then ((Task556a.f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ)
             else 0)) * fourier ((m ^ 2 : ℕ) : ℤ) (β : AddCircle (1 : ℝ))‖ ^ 2) := fun χ =>
      (block_trig_continuous _ _ (fun m => ((m ^ 2 : ℕ) : ℤ))).norm.pow 2
    have hT2 : Continuous (fun β : ℝ => T2 Y P β) := by
      unfold T2
      exact block_trig_continuous _ _ (fun m => ((m ^ 2 : ℕ) : ℤ))
    have hL : Continuous (fun β : ℝ => ‖roughSum Y P ((v.2 : ℝ) / v.1 + β) -
          U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ) * T2 Y P β‖ ^ 2) :=
      (((block_cont_roughSum Y P).comp (continuous_const.add continuous_id)).sub
        (continuous_const.mul hT2)).norm.pow 2
    have hcard : (Finset.univ : Finset (DirichletCharacter ℂ v.1)).card = Nat.totient v.1 := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ v.1
    have htot : ((Nat.totient v.1 : ℕ) : ℝ) ≤ P :=
      (Nat.cast_le.mpr (Nat.totient_le v.1)).trans hqP
    calc _ ≤ ∫ β in -((v.1 : ℝ) * (H / P))⁻¹..((v.1 : ℝ) * (H / P))⁻¹,
          ∑ χ : DirichletCharacter ℂ v.1,
            ‖∑ m ∈ squareWindow Y,
              (roughWeight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) m * χ m -
                (if χ = 1 then ((Task556a.f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ)
                 else 0)) * fourier ((m ^ 2 : ℕ) : ℤ) (β : AddCircle (1 : ℝ))‖ ^ 2 := by
          refine intervalIntegral.integral_mono_on hr (hL.intervalIntegrable _ _)
            ((continuous_finsetSum _ fun χ _ => hW χ).intervalIntegrable _ _) ?_
          intro β _
          exact char_orthogonality_18 Y P v.1 v.2 hq1 hcop
            (fun m hm => hcopX v.1 (by omega) hqP m hm) β
      _ = ∑ χ : DirichletCharacter ℂ v.1, ∫ β in -((v.1 : ℝ) * (H / P))⁻¹..((v.1 : ℝ) * (H / P))⁻¹,
            ‖∑ m ∈ squareWindow Y,
              (roughWeight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) m * χ m -
                (if χ = 1 then ((Task556a.f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ)
                 else 0)) * fourier ((m ^ 2 : ℕ) : ℤ) (β : AddCircle (1 : ℝ))‖ ^ 2 :=
          intervalIntegral.integral_finsetSum fun χ _ => (hW χ).intervalIntegrable _ _
      _ ≤ ∑ _χ : DirichletCharacter ℂ v.1, C1 * P ^ (-4 : ℤ) :=
          Finset.sum_le_sum fun χ _ => k1 X H hX1 hlo hmid hhi v.1 hq1 hqP χ
      _ = (Nat.totient v.1 : ℝ) * (C1 * P ^ (-4 : ℤ)) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ P * (C1 * P ^ (-4 : ℤ)) := by gcongr
  have hcardA := card_arcPairs_le hP1
  calc _ ≤ _ := k2 X H hX2 hlo
    _ ≤ ∑ _v ∈ arcPairs P, P * (C1 * P ^ (-4 : ℤ)) := Finset.sum_le_sum harc
    _ = ((arcPairs P).card : ℝ) * (P * (C1 * P ^ (-4 : ℤ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * P ^ 2) * (P * (C1 * P ^ (-4 : ℤ))) := by gcongr
    _ = 2 * C1 * P ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, zpow_neg]
        field_simp
    _ ≤ 2 * C1 * P ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num))
          (by positivity)

/-- P0088 page 6 display 20 on the low theta2 slice. The square discrepancy enters by its
mean square. The statement of Task768e.leaf_termB_low_theta; the proof of
BlockSplit628.bound_termB with the mean square of correction_mean_square_low. -/
theorem termB_low_theta :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ,
          X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ n : ℕ, ‖termB X (windowY X ε) H (Real.log X ^ B) n‖ ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  intro B hB ε hε hε' η hη
  obtain ⟨C, X0, hC, hbound⟩ := correction_mean_square_low B hB ε hε hε' η hη
  refine ⟨Real.sqrt (2 * C), max X0 3, by positivity, ?_⟩
  intro X H hX hlo hmid hhi n
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hX1 : 1 ≤ X := by linarith
  let Y := windowY X ε
  let P := Real.log X ^ B
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1 (by linarith)
  have hYX : Y ≤ X := Task768k.windowY_le_wide hX1 hε'
  have hP : 0 < P := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  exact prime_pair_integral_le (sub_nonneg.mpr hYX) hY1
    (S := Set.Ioc (0 : ℝ) 1 ∩ majorArcs H P) Set.inter_subset_left
    (fun α => roughSum Y P α - S2star Y H P α)
    ((roughSum_memLp_top Y P).sub (S2star_memLp_top Y H P)) hC.le
    (hbound X H ((le_max_left _ _).trans hX) hlo hmid hhi) hP n

/-- The statement of Task768e.leaf_termB_low_theta is exactly the statement of
termB_low_theta, so the term B leaf of the low slice reduces to
leaf_square_relative_energy_low. -/
theorem leaf_termB_low_theta_reduced : type_of% @LeanLab.KumchevLiu2007.Task768e.leaf_termB_low_theta :=
  termB_low_theta

end LeanLab.KumchevLiu2007.Task768b

#print axioms LeanLab.KumchevLiu2007.Task768b.leaf_termB_low_theta_reduced
#print axioms LeanLab.KumchevLiu2007.Task768b.termB_low_theta
#print axioms LeanLab.KumchevLiu2007.Task768b.correction_mean_square_low
#print axioms LeanLab.KumchevLiu2007.Task768b.energy_low
#print axioms LeanLab.KumchevLiu2007.Task768b.short_energy_low
#print axioms LeanLab.KumchevLiu2007.Task768b.arc_localization_low
#print axioms LeanLab.KumchevLiu2007.Task768b.defect_bound_wide
#print axioms LeanLab.KumchevLiu2007.Task768b.block_root_low

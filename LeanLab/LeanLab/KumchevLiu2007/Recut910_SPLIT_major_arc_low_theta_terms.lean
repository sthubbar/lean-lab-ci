/-
Kumchev and Liu, P0088, page 6 displays 25 and 26 and page 7 display 28.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_block_inner_prime_correction
import LeanLab.KumchevLiu2007.SPLIT_block_inner_model_tail
import LeanLab.KumchevLiu2007.Eq33RouteF

namespace LeanLab.KumchevLiu2007.Recut910

open Real Complex MeasureTheory Finset Task556a Task556d BlockSplit628
open scoped BigOperators
attribute [local instance] Classical.propDecidable

open private eventually_small arc_eq_Icc from
  LeanLab.KumchevLiu2007.SPLIT_block_inner_prime_correction

/-- LEAF: HARD. Corrected A1.2 above the square root of X.
Kumchev and Liu, journal pages 339 and 352. https://doi.org/10.1007/s00605-008-0047-1
Perelli, Pintz and Salerno, Bombieri's theorem in short intervals. II,
Inventiones Mathematicae 79, 1985, pages 1 to 9. Use page 1 display 1.1
and the theorem on page 2. https://doi.org/10.1007/BF01388653
Apply character orthogonality after subdividing into intervals of the
published length. Use classical Siegel Walfisz on prefixes for lengths
comparable to the endpoint. Remove the higher prime powers and use Abel
summation with reciprocal logarithm. CITED. -/
theorem leaf_high_prime_defect (A B ε : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) (hεhi : ε ≤ 5 / 6) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, ∀ u v : ℝ,
        max (X - windowY X ε) (Real.sqrt X) ≤ u → u ≤ v → v ≤ X →
        ‖∑ m ∈ (primeWindow X (windowY X ε)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
            ((if m.Prime then χ m else 0) -
              (if χ = 1 then ((1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0))‖ ≤
          C * windowY X ε * Real.log X ^ (-A) := by
  sorry

/-- LEAF: MEDIUM. Kumchev and Liu, journal page 336 display 5 and page 339
hypothesis A1.2. The integers below the square root contribute a bounded
multiple of the square root, even when the lower end of the window is zero.
CONDITIONAL ON the cited high-start estimate. -/
theorem leaf_full_prime_defect (A B ε : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) (hεhi : ε ≤ 5 / 6) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, ∀ u v : ℝ, X - windowY X ε ≤ u → u ≤ v → v ≤ X →
        ‖∑ m ∈ (primeWindow X (windowY X ε)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
            ((if m.Prime then χ m else 0) -
              (if χ = 1 then ((1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0))‖ ≤
          C * windowY X ε * Real.log X ^ (-A) := by
  classical
  obtain ⟨C, T, hC, hHigh⟩ := leaf_high_prime_defect A B ε hA hB hε hεhi
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp
    (Eq33RouteF.log_rpow_le_eventually A (1 / 12) (1 / 6) (by norm_num) (by norm_num))
  refine ⟨C + 1, max (max T U) 2, by positivity, ?_⟩
  intro X hX q hq hqP χ u v hu huv hv
  have hXT : T ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hXU : U ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hX2 : (2 : ℝ) ≤ X := (le_max_right _ _).trans hX
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  let Y := windowY X ε
  let R := Real.sqrt X
  have hR1 : 1 ≤ R := Real.one_le_sqrt.mpr hX1
  have hRX : R ≤ X := Real.sqrt_le_self_iff.mpr (Or.inr hX1)
  let S := (primeWindow X Y).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v)
  let c (m : ℕ) : ℂ := (if m.Prime then χ m else 0) -
    (if χ = 1 then ((1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0)
  have hHighSet : S.filter (fun m : ℕ => R ≤ (m : ℝ)) =
      (primeWindow X Y).filter (fun m : ℕ => max u R ≤ (m : ℝ) ∧ (m : ℝ) < max v R) := by
    ext m
    simp only [S, Finset.mem_filter, max_le_iff, lt_max_iff]
    constructor
    · rintro ⟨⟨hm, hu, hv⟩, hr⟩
      exact ⟨hm, ⟨hu, hr⟩, Or.inl hv⟩
    · rintro ⟨hm, ⟨hu, hr⟩, hv | hr'⟩
      · exact ⟨⟨hm, hu, hv⟩, hr⟩
      · exact False.elim ((not_lt_of_ge hr) hr')
  have hH := hHigh X hXT q hq hqP χ (max u R) (max v R)
    (max_le_max hu le_rfl) (max_le_max huv le_rfl) (max_le hv hRX)
  have hhigh : ‖∑ m ∈ S.filter (fun m : ℕ => R ≤ (m : ℝ)), c m‖ ≤
      C * Y * Real.log X ^ (-A) := by
    rw [hHighSet]
    exact hH
  have hnorm (m : ℕ) : ‖c m‖ ≤ 3 := by
    have hp : ‖(if m.Prime then χ m else 0 : ℂ)‖ ≤ 1 := by
      split
      · exact DirichletCharacter.norm_le_one χ _
      · simp
    have hw : ‖((1 / Real.log (m : ℝ) : ℝ) : ℂ)‖ ≤ 2 := by
      by_cases hm : 2 ≤ m
      · have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
        have hlog : (1 / 2 : ℝ) ≤ Real.log (m : ℝ) :=
          (show (1 / 2 : ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9]).trans
            (Real.log_le_log (by norm_num) hm')
        have hpos : 0 < Real.log (m : ℝ) := by linarith
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpos)]
        exact (div_le_iff₀ hpos).mpr (by linarith)
      · have hm' : m = 0 ∨ m = 1 := by omega
        rcases hm' with rfl | rfl <;> simp
    have hs : ‖(if χ = 1 then ((1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0)‖ ≤ 2 := by
      split
      · exact hw
      · simp
    exact (norm_sub_le _ _).trans (by linarith)
  have hcard : ((S.filter (fun m : ℕ => ¬R ≤ (m : ℝ))).card : ℝ) ≤ 2 * R := by
    have hsub : S.filter (fun m : ℕ => ¬R ≤ (m : ℝ)) ⊆ Finset.range ⌈R⌉₊ := by
      intro m hm
      exact Finset.mem_range.mpr (Nat.lt_ceil.mpr (lt_of_not_ge (Finset.mem_filter.mp hm).2))
    have hc : ((S.filter (fun m : ℕ => ¬R ≤ (m : ℝ))).card : ℝ) ≤
        ((Finset.range ⌈R⌉₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    rw [Finset.card_range] at hc
    exact hc.trans (by linarith [Nat.ceil_lt_add_one (show 0 ≤ R by linarith)])
  have hscale : 6 * R ≤ Y * Real.log X ^ (-A) := by
    rw [Real.rpow_neg hL.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hL _)]
    calc
      (6 * R) * Real.log X ^ A ≤ (6 * R) * ((1 / 6 : ℝ) * X ^ (1 / 12 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hU X hXU) (by positivity)
      _ = X ^ (7 / 12 : ℝ) := by
        dsimp [R]
        rw [Real.sqrt_eq_rpow]
        calc
          _ = X ^ (1 / 2 : ℝ) * X ^ (1 / 12 : ℝ) := by ring
          _ = _ := by rw [← Real.rpow_add hX0]; norm_num
      _ ≤ Y := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hlow : ‖∑ m ∈ S.filter (fun m : ℕ => ¬R ≤ (m : ℝ)), c m‖ ≤
      Y * Real.log X ^ (-A) := by
    calc
      _ ≤ ∑ _m ∈ S.filter (fun m : ℕ => ¬R ≤ (m : ℝ)), (3 : ℝ) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => hnorm m)
      _ = ((S.filter (fun m : ℕ => ¬R ≤ (m : ℝ))).card : ℝ) * 3 := by simp
      _ ≤ 6 * R := by linarith
      _ ≤ _ := hscale
  change ‖∑ m ∈ S, c m‖ ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not S (fun m : ℕ => R ≤ (m : ℝ)) c]
  exact (norm_add_le _ _).trans ((add_le_add hhigh hlow).trans_eq (by ring))

/-- LEAF: EASY. P0088 page 4 display 14 and page 6 display 23.
Powers of the logarithmic cutoff fit inside the block and window scales. -/
theorem leaf_block_scales (B ε η : ℝ) (hB : 0 < B) (hε : 0 < ε) (hη : 0 < η) :
    ∃ X0 : ℝ, ∀ X H : ℝ, X0 ≤ X →
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      let P := Real.log X ^ B
      let Y := windowY X ε
      1 < Real.log X ∧ 2 ≤ P ∧ 2 * P ^ 2 < H ∧ P ^ 10 ≤ Y ∧
        Real.exp 1 ≤ Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) := by
  obtain ⟨S, hS⟩ := eventually_small B
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop).eventually_ge_atTop (2 : ℝ))
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp
    ((Eq33RouteF.log_rpow_le_eventually (2 * B) (7 / 48) (1 / 4) (by norm_num) (by norm_num)).and
      (Eq33RouteF.log_rpow_le_eventually (10 * B) (7 / 12) 1 (by norm_num) one_pos))
  refine ⟨max S (max T U), ?_⟩
  intro X H hX hlo
  dsimp only
  let P := Real.log X ^ B
  let Y := windowY X ε
  have hST : S ≤ X := (le_max_left _ _).trans hX
  have hTU : max T U ≤ X := (le_max_right _ _).trans hX
  obtain ⟨hX3, hsmall⟩ := hS X hST
  have hX0 : 0 < X := by linarith
  have hX1 : 1 < X := by linarith
  have hL : 1 < Real.log X := (Real.lt_log_iff_exp_lt hX0).mpr
    (Real.exp_one_lt_three.trans_le hX3)
  have hP2 : 2 ≤ P := hT X ((le_max_left _ _).trans hTU)
  have hP : 0 < P := by linarith
  change 4 * P ^ 6 ≤ X ^ (1 / 4 : ℝ) at hsmall
  have hpow (n : ℕ) : P ^ n = Real.log X ^ ((n : ℝ) * B) := by
    dsimp [P]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ Real.log X), mul_comm]
  have hpres := hU X ((le_max_right _ _).trans hTU)
  have htwo : P ^ 2 ≤ 1 / 4 * X ^ (7 / 48 : ℝ) := by simpa [hpow 2] using hpres.1
  have hten : P ^ 10 ≤ X ^ (7 / 12 : ℝ) := by simpa [hpow 10] using hpres.2
  have hY : X ^ (7 / 12 : ℝ) ≤ Y :=
    Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith)
  have hcut : X ^ (7 / 48 : ℝ) ≤ Y ^ (1 / 4 : ℝ) := by
    dsimp only [Y, windowY]
    rw [← Real.rpow_mul hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith)
  refine ⟨hL, hP2, ?_, hten.trans hY, ?_⟩
  · have hbase : X ^ (7 / 18 : ℝ) ≤ Y ^ (2 / 3 + η) := by
      dsimp only [Y, windowY]
      rw [← Real.rpow_mul hX0.le]
      exact Real.rpow_le_rpow_of_exponent_le hX1.le
        (by nlinarith [mul_nonneg hε.le hη.le])
    change Y ^ (2 / 3 + η) * P ^ (-4 : ℤ) ≤ H at hlo
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hlo
    apply lt_of_mul_lt_mul_right _ (pow_nonneg hP.le 4)
    calc
      (2 * P ^ 2) * P ^ 4 = 2 * P ^ 6 := by ring
      _ ≤ X ^ (1 / 4 : ℝ) := by linarith [pow_nonneg hP.le 6]
      _ < X ^ (7 / 18 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hX1 (by norm_num)
      _ ≤ H * P ^ 4 := hbase.trans hlo
  · change Real.exp 1 ≤ Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc
      _ ≤ 4 * P ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_three]) (by positivity)
      _ ≤ X ^ (7 / 48 : ℝ) := by linarith
      _ ≤ _ := hcut

/-- LEAF: EASY. P0088 page 4 display 15. Count the candidate numerators
and denominators of the reduced fractions. -/
theorem leaf_arc_count {P : ℝ} (hP : 1 ≤ P) : ((arcPairs P).card : ℝ) ≤ 2 * P ^ 2 := by
  have hc : (arcPairs P).card ≤ ⌊P⌋₊ * (⌊P⌋₊ + 1) := by
    unfold arcPairs
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product, Nat.card_Icc, Finset.card_range, Nat.add_sub_cancel]
  have hf : (⌊P⌋₊ : ℝ) ≤ P := Nat.floor_le (by linarith)
  calc
    _ ≤ ((⌊P⌋₊ * (⌊P⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast hc
    _ = (⌊P⌋₊ : ℝ) * ((⌊P⌋₊ : ℝ) + 1) := by push_cast; ring
    _ ≤ P * (P + P) := by gcongr
    _ = _ := by ring

/-- LEAF: MEDIUM. P0088 page 5 square model and page 6 display 22.
The sum of the absolute coefficients gives a uniform bound for the square model. -/
theorem leaf_square_model_sup (Y H P : ℝ) (hY : 1 ≤ Y) (hP : 2 ≤ P)
    (hz : Real.exp 1 ≤ Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (α : ℝ) :
    ‖S2star Y H P α‖ ≤ 8 * P ^ 2 * Real.sqrt Y := by
  classical
  let z := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  have hY0 : 0 ≤ Y := by linarith
  have hzsq : z ^ 2 = Real.sqrt Y / P ^ 4 := by
    dsimp [z]
    rw [zpow_neg, zpow_ofNat, mul_pow, inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul hY0, Real.sqrt_eq_rpow]
    norm_num
    ring
  have hT (β : ℝ) : ‖T2 Y P β‖ ≤ 4 * Real.sqrt Y := by
    unfold T2
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _m ∈ squareWindow Y, (2 : ℝ) := by
        refine sum_le_sum fun m hm => ?_
        have hmlo := (mem_filter.mp hm).2.1
        have hzm : z ≤ Real.sqrt (m : ℝ) := by
          apply Real.le_sqrt_of_sq_le
          rw [hzsq]
          refine (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num) ?_).trans hmlo
          have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hP 4
          norm_num at h
          linarith
        simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, fourier_apply, Circle.norm_coe,
          mul_one] using BlockSplit628.abs_f2Weight_le_two z (m : ℝ) hz hzm
      _ = (squareWindow Y).card * (2 : ℝ) := by simp
      _ ≤ _ := by
        have hcount := BlockSplit628.squareWindow_card_le Y
        have hroot := Real.one_le_sqrt.mpr hY
        linarith
  have hcard := leaf_arc_count (show 1 ≤ P by linarith)
  unfold S2star
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _v ∈ arcPairs P, 4 * Real.sqrt Y := by
      refine sum_le_sum fun v _ => ?_
      by_cases hv : α ∈ arc (H / P) v
      · rw [Set.indicator_of_mem hv, norm_mul, norm_div, Complex.norm_natCast]
        have hcoef : ‖U1534.gaussS v.1 v.2‖ / (v.1.totient : ℝ) ≤ 1 :=
          div_le_one_of_le₀ (BlockSplit628.gaussS_norm_le _ _) (by positivity)
        simpa only [one_mul] using
          mul_le_mul hcoef (hT (α - v.2 / (v.1 : ℝ))) (norm_nonneg _) zero_le_one
      · simp only [Set.indicator_of_notMem hv, norm_zero]
        positivity
    _ = (arcPairs P).card * (4 * Real.sqrt Y) := by simp
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 4 * Real.sqrt Y by positivity)
      nlinarith only [h]

/-- LEAF: MEDIUM. P0088 page 6 display 23.
Cover the inner arcs in one period by reduced fractions and use the largest
individual arc width. -/
theorem leaf_inner_arc_volume (Y P : ℝ) (hP : 1 ≤ P) (hsmall : P ^ 3 < Y) :
    volume (Set.Ioc (0 : ℝ) 1 ∩ majorArcs (Y * P ^ (-2 : ℤ)) P) ≤
      ENNReal.ofReal (4 * P ^ 5 / Y) := by
  have hP0 : 0 < P := by linarith
  have hY : 0 < Y := (by positivity : 0 < P ^ 3).trans hsmall
  let R := Y * P ^ (-2 : ℤ) / P
  have hR : 0 < R := by dsimp [R]; positivity
  have hwidth : R⁻¹ = P ^ 3 / Y := by
    dsimp [R]
    rw [zpow_neg, zpow_two]
    field_simp
  have hwidth1 : R⁻¹ < 1 := by rw [hwidth]; exact (div_lt_one hY).mpr hsmall
  have hcover : Set.Ioc (0 : ℝ) 1 ∩ majorArcs (Y * P ^ (-2 : ℤ)) P ⊆
      ⋃ v ∈ arcPairs P, arc R v := by
    rintro α ⟨⟨hα0, hα1⟩, q, hq1, hqP, a, ha, hclose⟩
    change |(q : ℝ) * α - (a : ℝ)| ≤ R⁻¹ at hclose
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    have hql : 0 < (q : ℝ) * α := mul_pos hq0 hα0
    have hqu : (q : ℝ) * α ≤ q := by nlinarith
    have habs := abs_lt.mp (hclose.trans_lt hwidth1)
    have ha0 : 0 ≤ a := by
      have h : (-1 : ℝ) < (a : ℝ) := by linarith
      have hi : (-1 : ℤ) < a := by exact_mod_cast h
      omega
    have haq : a ≤ (q : ℤ) := by
      have h : (a : ℝ) < (q : ℝ) + 1 := by linarith
      have hi : a < (q : ℤ) + 1 := by exact_mod_cast h
      omega
    lift a to ℕ using ha0
    have haq' : a ≤ q := by exact_mod_cast haq
    have hfq : q ≤ ⌊P⌋₊ := Nat.le_floor hqP
    have hv : (q, a) ∈ arcPairs P := by
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, hfq⟩,
          Finset.mem_range.mpr (by omega)⟩,
          haq', Nat.isCoprime_iff_coprime.mp ha⟩
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨(q, a), hv, by simpa [arc] using hclose⟩
  have hterm (v : ℕ × ℕ) (hv : v ∈ arcPairs P) :
      volume (arc R v) ≤ ENNReal.ofReal (2 * R⁻¹) := by
    have hq1 : 1 ≤ v.1 :=
      (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hv).1).1).1
    have hqR : (1 : ℝ) ≤ v.1 := by exact_mod_cast hq1
    rw [arc_eq_Icc R v hq1, Real.volume_Icc]
    apply ENNReal.ofReal_le_ofReal
    have hw := div_le_self (inv_nonneg.mpr hR.le) hqR
    linarith
  calc
    _ ≤ volume (⋃ v ∈ arcPairs P, arc R v) := measure_mono hcover
    _ ≤ ∑ v ∈ arcPairs P, volume (arc R v) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _v ∈ arcPairs P, ENNReal.ofReal (2 * R⁻¹) :=
      Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (((arcPairs P).card : ℝ) * (2 * R⁻¹)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      simp
    _ ≤ ENNReal.ofReal (4 * P ^ 5 / Y) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (2 * P ^ 2) * (2 * R⁻¹) :=
          mul_le_mul_of_nonneg_right (leaf_arc_count hP) (by positivity)
        _ = _ := by rw [hwidth]; ring

/-- P0088 page 6 display 26 and page 7 display 28.
Journal page 342 displays 27 and 29.
CONDITIONAL ON the cited high-start prime discrepancy. -/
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
  classical
  intro B hB ε hε hεhi η hη
  obtain ⟨C, T, hC, hdefect⟩ := leaf_full_prime_defect (12 * B) B ε (by positivity) hB hε hεhi
  obtain ⟨U, hscales⟩ := leaf_block_scales B ε η hB hε hη
  let D := C * (1 + 4 * Real.pi) + 1
  refine ⟨32 * D, max T U, by dsimp [D]; positivity, ?_⟩
  intro X H hX hlo _ hhi
  let Y := windowY X ε
  let P := Real.log X ^ B
  obtain ⟨hL, hP2, hH, hten, hz⟩ := hscales X H ((le_max_right _ _).trans hX) hlo
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  have hY1 : 1 ≤ Y := (one_le_pow₀ hP1).trans hten
  have hY0 : 0 < Y := by linarith
  have hwidth : P ^ 3 < Y :=
    (pow_lt_pow_right₀ (show 1 < P by linarith) (show (3 : ℕ) < 10 by decide)).trans_le hten
  have hpowneg : Real.log X ^ (-(12 * B)) = P ^ (-12 : ℤ) := by
    dsimp [P]
    rw [← Real.rpow_mul_intCast (by linarith : 0 ≤ Real.log X)]
    push_cast
    ring_nf
  have hsmallp (q : ℕ) (hq : 1 ≤ q) (hqP : (q : ℝ) ≤ P) :
      (((primeWindow X Y).filter (fun m => m.Prime ∧ ¬m.Coprime q)).card : ℝ) ≤ P := by
    have hsub : (primeWindow X Y).filter (fun m => m.Prime ∧ ¬m.Coprime q) ⊆ Icc 1 q := by
      intro m hm
      obtain ⟨_, hp, hc⟩ := mem_filter.mp hm
      have hd : m ∣ q := by
        by_contra hn
        exact hc ((Nat.Prime.coprime_iff_not_dvd hp).mpr hn)
      exact mem_Icc.mpr ⟨hp.one_lt.le, Nat.le_of_dvd (by omega) hd⟩
    have h := card_le_card hsub
    rw [Nat.card_Icc] at h
    simp at h
    exact (Nat.cast_le.mpr h).trans hqP
  have hPabsorb : P ≤ Y * P ^ (-9 : ℤ) := by
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith only [hten]
  let S := Set.Ioc (0 : ℝ) 1 ∩ majorArcs (Y * P ^ (-2 : ℤ)) P
  have hprime (α : ℝ) (hα : α ∈ S) :
      ‖primeSum X Y α - S1star X Y H P α‖ ≤ D * Y * P ^ (-9 : ℤ) := by
    have hchar (q : ℕ) (hq : 1 ≤ q) (hqP : (q : ℝ) ≤ P)
        (χ : DirichletCharacter ℂ q) (u v : ℝ)
        (hu : X - Y ≤ u) (huv : u ≤ v) (hv : v ≤ X) :
        ‖∑ m ∈ (primeWindow X Y).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
            ((if m.Prime then χ m else 0) -
              (if χ = 1 then ((1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0))‖ ≤ C * Y * P ^ (-12 : ℤ) := by
      rw [hpowneg.symm]
      exact hdefect X ((le_max_left _ _).trans hX) q hq hqP χ u v hu huv hv
    have h := inner_prime_discrepancy_of_prefix X Y H P (C * Y * P ^ (-12 : ℤ)) P
      hY1 hP1 (by positivity) hH hhi hchar hsmallp α hα
    have hPsum : P ^ (-12 : ℤ) * P ^ 3 = P ^ (-9 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ hP0.ne']
      norm_num
    calc
      _ ≤ _ := h
      _ = C * (1 + 4 * Real.pi) * Y * P ^ (-9 : ℤ) + P := by
        rw [← hPsum]
        ring
      _ ≤ _ := by dsimp [D]; linarith only [hPabsorb]
  let K := (D * Y * P ^ (-9 : ℤ)) * (8 * P ^ 2 * Real.sqrt Y)
  have hSm : MeasurableSet S := measurableSet_Ioc.inter (measurableSet_majorArcs _ _)
  have hvol := leaf_inner_arc_volume Y P hP1 hwidth
  have _ : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr (hvol.trans_lt ENNReal.ofReal_lt_top).ne
  have hvol' : volume.real S ≤ 4 * P ^ 5 / Y := by
    rw [measureReal_def, ← ENNReal.toReal_ofReal (show 0 ≤ 4 * P ^ 5 / Y by positivity)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
  have hK : 0 ≤ K := by dsimp [K, D]; positivity
  have hEq : (4 * P ^ 5 / Y) * K = 32 * D * Real.sqrt Y * P ^ (-2 : ℤ) := by
    dsimp [K]
    rw [show P ^ (-9 : ℤ) = (P ^ 9)⁻¹ by rw [zpow_neg, zpow_ofNat],
      show P ^ (-2 : ℤ) = (P ^ 2)⁻¹ by rw [zpow_neg, zpow_ofNat]]
    field_simp
    ring
  change (∫ α in S, ‖(primeSum X Y α - S1star X Y H P α) * S2star Y H P α‖) ≤ _
  calc
    _ ≤ ∫ _ in S, K := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (integrable_const K) (ae_restrict_of_forall_mem hSm fun α hα => ?_)
      dsimp only
      rw [norm_mul]
      exact mul_le_mul (hprime α hα) (leaf_square_model_sup Y H P hY1 hP2 hz α)
        (norm_nonneg _) (by dsimp [D]; positivity)
    _ = volume.real S * K := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ (4 * P ^ 5 / Y) * K := mul_le_mul_of_nonneg_right hvol' hK
    _ = 32 * D * Real.sqrt Y * P ^ (-2 : ℤ) := hEq
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [D]; positivity)
      rw [← Real.rpow_intCast]
      exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)

#print axioms leaf_high_prime_defect
#print axioms leaf_full_prime_defect
#print axioms leaf_block_scales
#print axioms leaf_arc_count
#print axioms leaf_square_model_sup
#print axioms leaf_inner_arc_volume
#print axioms BlockSplit628.inner_prime_discrepancy_of_prefix
#print axioms leaf_termD_low_theta

end LeanLab.KumchevLiu2007.Recut910

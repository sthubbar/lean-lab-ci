/-
Kumchev and Liu 2007, P0088 page 5 hypothesis A2.2 and page 15.
These estimates concern the uncentered principal semiprime contribution.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Decomp542a
import LeanLab.KumchevLiu2007.Eq33RouteF
import LeanLab.KumchevLiu2007.SPLIT_leaf_a22_p2_corr_principal

namespace LeanLab.KumchevLiu2007.F2981.S3RoughCorr

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d
open LeanLab.KumchevLiu2007.Prep1121KLMajor LeanLab.KumchevLiu2007.Split1122KLA22Parts
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable
open private one_char_one_eq_one sq_energy_kl indicator_integral_le_kl indicator_intervalIntegrable_kl
  overlap_eq_u_kl sq_integral_le_integral_sq primes_top_slice_lower from
  LeanLab.KumchevLiu2007.SPLIT_leaf_a22_prime_corr_principal

/-- An eventual lower bound for the top prime slice needed in the
principal off-diagonal obstruction. -/
theorem prime_top_slice_card_lower :
    ∃ X1 : ℝ, 1 ≤ X1 ∧ ∀ x : ℝ, X1 ≤ x →
      x / (16 * Real.log x) ≤
        (((Nat.primesLE ⌊7 * x / 8⌋₊) \ (Nat.primesLE ⌊3 * x / 4⌋₊)).card : ℝ) :=
  primes_top_slice_lower

set_option maxHeartbeats 1200000 in
/-- Lower bound for the off-diagonal sum at modulus one from an indicated subset. -/
theorem offdiag_indicator_one_lower_bound
    {Y u : ℝ} (hY1 : 1 ≤ Y) (hu0 : 0 ≤ u)
    (good : ℕ → Prop) [DecidablePred good] (T : Finset ℕ)
    (hTS : ∀ m ∈ T, m ∈ squareWindow Y)
    (hTgood : ∀ m ∈ T, good m)
    (hTint : ∀ m ∈ T, Y / 4 + u ≤ (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ Y) :
    ((T.card : ℝ) * u) ^ 2 / (3 * Y / 4) - ((squareWindow Y).card : ℝ) * u ≤
      (∑ m ∈ squareWindow Y,
        ∑ n ∈ (squareWindow Y).filter (fun n : ℕ => n ≠ m),
          ((if good m then (1 : DirichletCharacter ℂ 1) m else 0) *
           (starRingEnd ℂ) (if good n then (1 : DirichletCharacter ℂ 1) n else 0)).re *
          (∫ t in Y / 4..Y,
            (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
            (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0))) := by
  classical
  let S : Finset ℕ := squareWindow Y
  let c : ℕ → ℂ := fun m => if good m then (1 : DirichletCharacter ℂ 1) m else 0
  let w (m : ℕ) (t : ℝ) : ℝ :=
    if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0
  let Nfun (t : ℝ) : ℝ := ∑ m ∈ S.filter good, w m t
  have hY0 : 0 ≤ Y := by linarith
  have hab : Y / 4 ≤ Y := by linarith
  have hab' : Y / 4 < Y := by linarith
  have hcoeff (m : ℕ) :
      (if good m then (1 : DirichletCharacter ℂ 1) m else 0) = (if good m then (1 : ℂ) else 0) := by
    simp [one_char_one_eq_one]
  -- pointwise identification of the complex sum
  have hsum_eq : ∀ t : ℝ,
      (∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m) =
        (Nfun t : ℂ) := by
    intro t
    have hR : (Nfun t : ℂ) =
        ∑ m ∈ S, if (t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u ∧ good m)
          then (1 : ℂ) else 0 := by
      dsimp [Nfun, w]
      rw [Finset.sum_filter]
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro m hm
      by_cases hp : good m <;>
        by_cases hw : (t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) <;>
        simp [hp, hw]
    rw [hR, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m hm
    by_cases hp : good m <;>
      by_cases hw : (t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) <;>
      simp [c, hp, hw, hcoeff]
  have hnorm : ∀ t : ℝ,
      ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2 =
        (Nfun t) ^ 2 := by
    intro t
    rw [hsum_eq t, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  -- expansion identity
  have hexp := sq_energy_kl S c u (Y / 4) Y
  have hint_eq : (∫ t in Y / 4..Y,
      ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2) =
      ∫ t in Y / 4..Y, (Nfun t) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t _
    exact hnorm t
  -- diagonal bound
  have hdiag_le : (∑ m ∈ S, ‖c m‖ ^ 2 *
      (∫ t in Y / 4..Y, w m t)) ≤ (S.card : ℝ) * u := by
    calc (∑ m ∈ S, ‖c m‖ ^ 2 * (∫ t in Y / 4..Y, w m t))
        ≤ ∑ m ∈ S, u := by
          apply Finset.sum_le_sum
          intro m hm
          have hc2 : ‖c m‖ ^ 2 ≤ 1 := by
            dsimp [c]
            rw [hcoeff m]
            split_ifs <;> simp
          have hw0 : 0 ≤ ∫ t in Y / 4..Y, w m t := by
            apply intervalIntegral.integral_nonneg hab
            intro t ht
            dsimp [w]
            split_ifs <;> norm_num
          have hwu : (∫ t in Y / 4..Y, w m t) ≤ u := by
            dsimp [w]
            exact indicator_integral_le_kl m u (Y / 4) Y hu0 hab
          calc ‖c m‖ ^ 2 * (∫ t in Y / 4..Y, w m t)
              ≤ 1 * (∫ t in Y / 4..Y, w m t) :=
                mul_le_mul_of_nonneg_right hc2 hw0
            _ = (∫ t in Y / 4..Y, w m t) := one_mul _
            _ ≤ u := hwu
      _ = (S.card : ℝ) * u := by simp [Finset.sum_const, nsmul_eq_mul]
  -- integral lower bound from T
  have hIntW : ∀ m : ℕ, IntervalIntegrable (w m) volume (Y / 4) Y := by
    intro m
    dsimp [w]
    exact indicator_intervalIntegrable_kl m u (Y / 4) Y
  have hIntN : (T.card : ℝ) * u ≤ ∫ t in Y / 4..Y, Nfun t := by
    have hTsub : T ⊆ S.filter good := by
      intro m hm
      exact Finset.mem_filter.mpr ⟨hTS m hm, hTgood m hm⟩
    have hsumint : (∫ t in Y / 4..Y, Nfun t) =
        ∑ m ∈ S.filter good, ∫ t in Y / 4..Y, w m t := by
      dsimp [Nfun]
      rw [intervalIntegral.integral_finsetSum (fun m _ => hIntW m)]
    rw [hsumint]
    calc (T.card : ℝ) * u = ∑ m ∈ T, u := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ m ∈ T, ∫ t in Y / 4..Y, w m t := by
          apply Finset.sum_congr rfl
          intro m hm
          dsimp [w]
          exact (overlap_eq_u_kl hY0 hu0 (hTint m hm).1 (hTint m hm).2).symm
      _ ≤ ∑ m ∈ S.filter good, ∫ t in Y / 4..Y, w m t := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hTsub
          intro m hm hnot
          apply intervalIntegral.integral_nonneg hab
          intro t ht
          dsimp [w]
          split_ifs <;> norm_num
  have hIntNfun : IntervalIntegrable Nfun volume (Y / 4) Y := by
    have h := IntervalIntegrable.sum (S.filter good) (fun m _ => hIntW m)
    have hfun : (∑ m ∈ S.filter good, w m) = Nfun := by
      funext t
      simp [Nfun, Finset.sum_apply]
    rwa [hfun] at h
  have hIntNfun2 : IntervalIntegrable (fun t : ℝ => (Nfun t) ^ 2) volume (Y / 4) Y := by
    have h := Eq33RouteD.short_sum_sq_intervalIntegrable S c u (Y / 4) Y
    have hfun : (fun t : ℝ => ‖∑ m ∈ S.filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2) =
        fun t : ℝ => (Nfun t) ^ 2 := by
      funext t
      rw [hnorm t]
    rwa [hfun] at h
  have hTnonneg : 0 ≤ (T.card : ℝ) * u := mul_nonneg (Nat.cast_nonneg _) hu0
  have hCS := sq_integral_le_integral_sq hab' hIntNfun hIntNfun2
  have hCS' : ((T.card : ℝ) * u) ^ 2 / (3 * Y / 4) ≤
      ∫ t in Y / 4..Y, (Nfun t) ^ 2 := by
    have hsq : ((T.card : ℝ) * u) ^ 2 ≤ (∫ t in Y / 4..Y, Nfun t) ^ 2 :=
      pow_le_pow_left₀ hTnonneg hIntN 2
    have hden : Y - Y / 4 = 3 * Y / 4 := by ring
    calc ((T.card : ℝ) * u) ^ 2 / (3 * Y / 4)
        = ((T.card : ℝ) * u) ^ 2 / (Y - Y / 4) := by rw [hden]
      _ ≤ (∫ t in Y / 4..Y, Nfun t) ^ 2 / (Y - Y / 4) :=
          div_le_div_of_nonneg_right hsq (by linarith)
      _ ≤ ∫ t in Y / 4..Y, (Nfun t) ^ 2 := hCS
  -- finish
  have hoff_eq : (∑ m ∈ S,
        ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
          (c m * (starRingEnd ℂ) (c n)).re *
          (∫ t in Y / 4..Y, w m t * w n t)) =
      (∫ t in Y / 4..Y, (Nfun t) ^ 2) -
        (∑ m ∈ S, ‖c m‖ ^ 2 * (∫ t in Y / 4..Y, w m t)) := by
    linarith [hexp, hint_eq]
  have hgoal := hoff_eq
  rw [hgoal]
  linarith [hCS', hdiag_le]

end LeanLab.KumchevLiu2007.F2981.S3RoughCorr

namespace LeanLab.KumchevLiu2007.Task889

open Filter Finset Real Task556a F2981.S3RoughCorr
open scoped BigOperators Topology

/-- The top prime slice provides a set of ordered semiprime products with
quadratic cardinality in the prime count. -/
theorem ordered_prime_slice_product_mass :
    ∃ R₀ : ℝ, 2 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∃ T : Finset ℕ,
      R ^ 2 / (512 * Real.log R ^ 2) ≤ (T.card : ℝ) ∧
      ∀ m ∈ T, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ m = p * q ∧
        3 * R / 4 < (p : ℝ) ∧ (q : ℝ) ≤ 7 * R / 8 := by
  classical
  obtain ⟨R₀, _, hprime⟩ := prime_top_slice_card_lower
  refine ⟨max R₀ 2, le_max_right _ _, ?_⟩
  intro R hR
  have hR2 : 2 ≤ R := (le_max_right _ _).trans hR
  have hRpos : 0 < R := by linarith
  have hlog : 0 < Real.log R := Real.log_pos (by linarith)
  let U := Nat.primesLE ⌊7 * R / 8⌋₊ \ Nat.primesLE ⌊3 * R / 4⌋₊
  let S := (U ×ˢ U).filter (fun pq : ℕ × ℕ => pq.1 ≤ pq.2)
  let f (pq : ℕ × ℕ) := pq.1 * pq.2
  let T := S.image f
  have hU (p : ℕ) (hp : p ∈ U) :
      p.Prime ∧ 3 * R / 4 < (p : ℝ) ∧ (p : ℝ) ≤ 7 * R / 8 := by
    change p ∈ Nat.primesLE ⌊7 * R / 8⌋₊ \ Nat.primesLE ⌊3 * R / 4⌋₊ at hp
    rcases Finset.mem_sdiff.mp hp with ⟨hp, hnot⟩
    obtain ⟨hpUpper, hpp⟩ := Nat.mem_primesLE.mp hp
    refine ⟨hpp, ?_, (Nat.cast_le.mpr hpUpper).trans (Nat.floor_le (by positivity))⟩
    by_contra! hpLower
    exact hnot (Nat.mem_primesLE.mpr ⟨Nat.le_floor hpLower, hpp⟩)
  have hinj : Set.InjOn f (↑S : Set (ℕ × ℕ)) := by
    rintro ⟨p, q⟩ hpq ⟨r, s⟩ hrs heq
    obtain ⟨hpqU, hpqLe⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hpq)
    obtain ⟨hrsU, hrsLe⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hrs)
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpqU
    obtain ⟨hr, hs⟩ := Finset.mem_product.mp hrsU
    obtain ⟨hpr, hqs⟩ := Task542a.ordered_prime_products_injective p q r s
      (hU p hp).1 (hU q hq).1 (hU r hr).1 (hU s hs).1 hpqLe hrsLe heq
    exact Prod.ext hpr hqs
  have hcard : T.card = S.card := Finset.card_image_of_injOn hinj
  have hcover : U ×ˢ U ⊆ S ∪ S.image Prod.swap := by
    rintro ⟨p, q⟩ hpq
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
    rcases le_total p q with hpqLe | hqpLe
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpq, hpqLe⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(q, p), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq, hp⟩, hqpLe⟩, rfl⟩)
  have hcardNat : U.card ^ 2 ≤ 2 * T.card := calc
    _ = (U ×ˢ U).card := by rw [Finset.card_product, pow_two]
    _ ≤ (S ∪ S.image Prod.swap).card := Finset.card_le_card hcover
    _ ≤ S.card + (S.image Prod.swap).card := Finset.card_union_le _ _
    _ ≤ _ := by
      have h : (S.image Prod.swap).card ≤ S.card := Finset.card_image_le
      omega
  have hcardR : (U.card : ℝ) ^ 2 ≤ 2 * (T.card : ℝ) := by exact_mod_cast hcardNat
  have hmass : R / (16 * Real.log R) ≤ (U.card : ℝ) :=
    hprime R ((le_max_left _ _).trans hR)
  have hmassSq := pow_le_pow_left₀ (by positivity : 0 ≤ R / (16 * Real.log R)) hmass 2
  have hmassEq : (R / (16 * Real.log R)) ^ 2 = 2 * (R ^ 2 / (512 * Real.log R ^ 2)) := by
    field_simp [hlog.ne']; ring
  rw [hmassEq] at hmassSq
  refine ⟨T, by linarith [hmassSq.trans hcardR], ?_⟩
  intro m hm
  obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨hpqU, hpqLe⟩ := Finset.mem_filter.mp hpq
  obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpqU
  exact ⟨p, q, (hU p hp).1, (hU q hq).1, hpqLe, rfl, (hU p hp).2.1, (hU q hq).2.2⟩

set_option maxHeartbeats 1800000 in
/-- The isolated principal semiprime off-diagonal leaf is false.
The positive uncentered terms from one top slice already exceed its bound. -/
theorem principal_semiprime_offdiagonal_false :
    ¬ (type_of% @leaf_a22_p2_corr_principal_offdiagonal) := by
  classical
  intro h
  obtain ⟨C, X₀, hC, hbound⟩ := h 2 (by norm_num) (1 / 6) (by norm_num) (by norm_num)
  obtain ⟨R₀, _, hproducts⟩ := ordered_prime_slice_product_mass
  have hlog := ((tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0)).comp
    Real.tendsto_log_atTop).eventually_gt_atTop (512 ^ 2 * (C + 1))
  have hroot := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).eventually_ge_atTop R₀
  have hsmall := Eq33RouteF.log_rpow_le_eventually 18 (1 / 3) (1 / 2) (by norm_num) (by norm_num)
  have hAll : ∀ᶠ X : ℝ in atTop,
      max X₀ 2 ≤ X ∧ 2 ≤ Real.log X ∧
        512 ^ 2 * (C + 1) < Real.log X ^ (4 : ℕ) ∧ R₀ ≤ X ^ (1 / 6 : ℝ) ∧
        Real.log X ^ (18 : ℝ) ≤ (1 / 2) * X ^ (1 / 3 : ℝ) :=
    (eventually_ge_atTop _).and ((Real.tendsto_log_atTop.eventually_ge_atTop 2).and
      (hlog.and (hroot.and hsmall)))
  obtain ⟨X, hX, hL2, hlogX, hR, hsmallX⟩ := hAll.exists
  let L := Real.log X
  let P := L ^ (2 : ℕ)
  let Y := windowY X (1 / 6)
  let R := X ^ (1 / 6 : ℝ)
  let H := Y * P ^ (-4 : ℤ)
  let W := H / P
  let δ := W / Y
  let z := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  let good (m : ℕ) := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ z ≤ (p : ℝ) ∧ p ≤ q ∧ m = p * q
  have hX2 : 2 ≤ X := (le_max_right _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hL : 0 < L := by linarith
  have hP : 0 < P := by positivity
  have hP4 : 4 ≤ P := by dsimp [P]; nlinarith
  have hYeq : Y = X ^ (2 / 3 : ℝ) := by
    unfold Y windowY
    norm_num
  have hY1 : 1 ≤ Y := Real.one_le_rpow (by linarith) (by norm_num : (0 : ℝ) ≤ 7 / 12 + (1 / 6) / 2)
  have hY : 0 < Y := by linarith
  have hR0 : 0 < R := Real.rpow_pos_of_pos hX0 _
  have hR2 : R ^ 2 = Real.sqrt Y := by
    rw [hYeq, Real.sqrt_eq_rpow, ← Real.rpow_mul hX0.le]
    dsimp only [R]
    rw [← Real.rpow_mul_natCast hX0.le]
    norm_num
  have hzR : Y ^ (1 / 4 : ℝ) = R := by
    rw [hYeq, ← Real.rpow_mul hX0.le]
    norm_num [R]
  have hlogR : Real.log R = L / 6 := by
    change Real.log (X ^ (1 / 6 : ℝ)) = L / 6
    rw [Real.log_rpow hX0]
    ring
  have hHlo : X ^ (7 / 18 + 1 / 6 : ℝ) * (Real.log X ^ (2 : ℝ)) ^ (-4 : ℤ) ≤ H := by
    rw [Real.rpow_two]
    apply mul_le_mul_of_nonneg_right _ (zpow_nonneg hP.le _)
    rw [hYeq]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hHhi : H ≤ windowY X (1 / 6) * (Real.log X ^ (2 : ℝ)) ^ (-4 : ℤ) := by
    simp [H, Y, P, L]
  have hqP : ((1 : ℕ) : ℝ) ≤ Real.log X ^ (2 : ℝ) := by
    rw [Real.rpow_two, Nat.cast_one]
    exact (by norm_num : (1 : ℝ) ≤ 4).trans hP4
  have hH : 0 < H := by dsimp [H]; positivity
  have hW : 0 < W := by dsimp [W]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδY : δ * Y = W := div_mul_cancel₀ _ hY.ne'
  have hWval : W = Y / P ^ 5 := by
    dsimp only [W, H]
    rw [zpow_neg, zpow_ofNat]
    field_simp
  have hup := hbound X H ((le_max_left _ _).trans hX) hHlo hHhi 1 le_rfl hqP
    δ hδ (by simp [δ, W, P, L, Y]) W
    (by change δ * Y ≤ W; exact hδY.le)
    (by change W ≤ 3 * (δ * Y); rw [hδY]; linarith)
  simp only [Nat.cast_one, one_mul, Real.rpow_two] at hup
  change (∑ m ∈ squareWindow Y, ∑ n ∈ (squareWindow Y).filter (fun n : ℕ => n ≠ m),
    ((if good m then (1 : DirichletCharacter ℂ 1) m else 0) *
      (starRingEnd ℂ) (if good n then (1 : DirichletCharacter ℂ 1) n else 0)).re *
      (∫ t in Y / 4..Y,
        (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + W then (1 : ℝ) else 0) *
        (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + W then (1 : ℝ) else 0))) ≤
    C * W ^ 2 * P ^ (-4 : ℤ) at hup
  obtain ⟨T, hTcard, hT⟩ := hproducts R hR
  have hzSmall : z ≤ 3 * R / 4 := by
    have hP2 : (16 : ℝ) ≤ P ^ 2 := by nlinarith
    have hinv : P ^ (-2 : ℤ) ≤ 1 / 16 := by
      simpa only [one_div, zpow_neg, zpow_ofNat] using
        (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 16) hP2)
    dsimp only [z]
    rw [hzR]
    nlinarith [mul_le_mul_of_nonneg_left hinv hR0.le]
  have hWsmall : W ≤ Y / 32 := by
    rw [hWval, div_le_div_iff₀ (pow_pos hP 5) (by norm_num)]
    have hp5 : (32 : ℝ) ≤ P ^ 5 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hP4 5
      norm_num at h ⊢
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hp5 hY.le]
  have hTm (m : ℕ) (hm : m ∈ T) : m ∈ squareWindow Y ∧ good m ∧
      Y / 4 + W ≤ (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ Y := by
    obtain ⟨p, q, hp, hq, hpq, rfl, hpR, hqR⟩ := hT m hm
    have hpqR : (p : ℝ) ≤ q := by exact_mod_cast hpq
    have hmlo : (9 / 16 : ℝ) * Real.sqrt Y ≤ ((p * q : ℕ) : ℝ) := by
      rw [← hR2, Nat.cast_mul]
      nlinarith [mul_le_mul hpR.le (hpR.le.trans hpqR) (by positivity)
        (show (0 : ℝ) ≤ p by positivity)]
    have hmhi : ((p * q : ℕ) : ℝ) ≤ (49 / 64 : ℝ) * Real.sqrt Y := by
      rw [← hR2, Nat.cast_mul]
      nlinarith [mul_le_mul (hpqR.trans hqR) hqR (by positivity : (0 : ℝ) ≤ q)
        (by positivity : 0 ≤ 7 * R / 8)]
    have hmlt : ((p * q : ℕ) : ℝ) < Real.sqrt Y := by
      linarith [Real.sqrt_pos.mpr hY]
    have hmem : p * q ∈ squareWindow Y :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hmlt.le)),
        by linarith [Real.sqrt_nonneg Y], hmlt⟩
    have hmlosq := pow_le_pow_left₀ (by positivity : 0 ≤ (9 / 16 : ℝ) * Real.sqrt Y) hmlo 2
    rw [mul_pow, Real.sq_sqrt hY.le] at hmlosq
    have hmhigsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hmlt.le 2
    rw [Real.sq_sqrt hY.le] at hmhigsq
    exact ⟨hmem, ⟨p, q, hp, hq, hzSmall.trans hpR.le, hpq, rfl⟩, by linarith, hmhigsq⟩
  have hoff := offdiag_indicator_one_lower_bound hY1 hW.le good T
    (fun m hm => (hTm m hm).1) (fun m hm => (hTm m hm).2.1)
    (fun m hm => (hTm m hm).2.2)
  have hcard : Real.sqrt Y / (512 * L ^ 2) ≤ (T.card : ℝ) := by
    refine le_trans ?_ hTcard
    rw [hR2, hlogR]
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg Y) (by positivity) (by nlinarith)
  have hmass : W ^ 2 / (512 ^ 2 * L ^ 4) ≤ ((T.card : ℝ) * W) ^ 2 / (3 * Y / 4) := by
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt Y / (512 * L ^ 2) * W)
      (mul_le_mul_of_nonneg_right hcard hW.le) 2
    calc
      _ = (Real.sqrt Y / (512 * L ^ 2) * W) ^ 2 / Y := by
        have hquot : (Real.sqrt Y / (512 * L ^ 2)) ^ 2 = Y / ((512 * L ^ 2) ^ 2) := by
          rw [div_pow, Real.sq_sqrt hY.le]
        rw [mul_pow, hquot]
        field_simp
      _ ≤ ((T.card : ℝ) * W) ^ 2 / Y := div_le_div_of_nonneg_right hsq hY.le
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have hscale : 2 * P ^ 9 ≤ Real.sqrt Y := by
    have he : Real.sqrt Y = X ^ (1 / 3 : ℝ) := by
      rw [hYeq, Real.sqrt_eq_rpow, ← Real.rpow_mul hX0.le]
      norm_num
    rw [he]
    change 2 * (L ^ (2 : ℕ)) ^ 9 ≤ X ^ (1 / 3 : ℝ)
    rw [← pow_mul, show (2 : ℕ) * 9 = 18 by decide]
    have hs : L ^ (18 : ℕ) ≤ (1 / 2) * X ^ (1 / 3 : ℝ) := calc
      _ = Real.log X ^ (18 : ℝ) := by rw [← Real.rpow_natCast]; norm_num [L]
      _ ≤ _ := hsmallX
    linarith only [hs]
  have hdiag : ((squareWindow Y).card : ℝ) * W ≤ W ^ 2 / P ^ 4 := by
    have hcardY := BlockSplit628.squareWindow_card_le Y
    have hroot : 1 ≤ Real.sqrt Y := Real.one_le_sqrt.mpr hY1
    have hc : ((squareWindow Y).card : ℝ) ≤ 2 * Real.sqrt Y := by linarith
    have hprod : 2 * Real.sqrt Y * P ^ 4 ≤ W := by
      rw [hWval, le_div_iff₀ (pow_pos hP 5)]
      calc
        _ = (2 * P ^ 9) * Real.sqrt Y := by ring
        _ ≤ _ := by simpa only [Real.mul_self_sqrt hY.le] using
          mul_le_mul_of_nonneg_right hscale (Real.sqrt_nonneg Y)
    calc
      _ ≤ (2 * Real.sqrt Y) * W := mul_le_mul_of_nonneg_right hc hW.le
      _ ≤ _ := by
        apply (le_div_iff₀ (pow_pos hP 4)).mpr
        nlinarith [mul_le_mul_of_nonneg_right hprod hW.le]
  have hstrict : (C + 1) * (W ^ 2 / P ^ 4) < W ^ 2 / (512 ^ 2 * L ^ 4) := by
    change (C + 1) * (W ^ 2 / (L ^ (2 : ℕ)) ^ 4) < _
    rw [← pow_mul, show 2 * 4 = 8 by norm_num, ← mul_div_assoc,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    have hl : (512 : ℝ) ^ 2 * (C + 1) < L ^ (4 : ℕ) := hlogX
    convert mul_lt_mul_of_pos_right hl (show 0 < W ^ 2 * L ^ 4 by positivity) using 1 <;> ring
  have hUpper := hoff.trans hup
  have hform : C * W ^ 2 * P ^ (-4 : ℤ) = C * (W ^ 2 / P ^ 4) := by
    rw [zpow_neg, zpow_ofNat, div_eq_mul_inv]
    ring
  rw [hform] at hUpper
  linarith only [hUpper, hmass, hdiag, hstrict]

end LeanLab.KumchevLiu2007.Task889

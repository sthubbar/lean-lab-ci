/-
Pintz 2018, page 20, display 7.15.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.LPZ2007.SPLIT_Eq25_major_to_R3_836

namespace LeanLab.LPZ2007

open Finset LeanLab.Perelli1996

/-- The absolute mass over the cofactors of a conductor lcm is bounded by
an absolute constant times the classical singular series at an even target. -/
theorem eq25_absolute_cofactor_mass839 :
    ∃ C : ℝ, 0 < C ∧ ∀ {r s n : ℕ} (χ : DirichletCharacter ℂ r)
      (ψ : DirichletCharacter ℂ s), 0 < r → 0 < s → χ.IsPrimitive → ψ.IsPrimitive →
      0 < n → Even n →
      (∑' t : ℕ, ‖eq25CharacterTerm χ ψ n (Nat.lcm r s * t)‖) ≤ C * sing n := by
  classical
  let w (p : Nat.Primes) : ℝ := 3 / ((p : ℝ) - 1) ^ 2
  have hw0 (p : Nat.Primes) : 0 ≤ w p := by unfold w; positivity
  have hw : Summable w := by
    have hbound : Summable (fun p : Nat.Primes => (12 : ℝ) / (p : ℝ) ^ 2) := by
      have hnat : Summable (fun k : ℕ => (12 : ℝ) / (k : ℝ) ^ 2) := by
        simpa only [div_eq_mul_inv] using
          (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left (12 : ℝ)
      exact hnat.subtype _
    refine hbound.of_nonneg_of_le hw0 (fun p => ?_)
    unfold w
    calc
      _ = 3 * (1 / ((p : ℝ) - 1) ^ 2) := by ring
      _ ≤ 3 * (4 / (p : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (inv_sub_one_sq_le (by exact_mod_cast p.2.two_le)) (by norm_num)
      _ = _ := by ring
  refine ⟨Real.exp (∑' p, w p), Real.exp_pos _, ?_⟩
  intro r s n χ ψ hr hs hχ hψ hn heven
  let L := Nat.lcm r s
  have hL : 0 < L := Nat.lcm_pos hr hs
  let a (p : ℕ) : ℝ := if p ∣ n then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2
  let b (t : ℕ) : ℝ := if L.Coprime t then ‖Series320.coefficient n t‖ else 0
  have hb (t : ℕ) : 0 ≤ b t := by unfold b; split_ifs <;> positivity
  have hbs : Summable (fun t : ℕ => ‖b t‖) := by
    refine (Series320.summable_norm_coefficient n hn).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro t
    rw [Real.norm_of_nonneg (hb t)]
    unfold b
    split_ifs <;> simp [norm_nonneg]
  have hb1 : b 1 = 1 := by simp [b, Series320.coefficient_one]
  have hbm {u v : ℕ} (huv : u.Coprime v) : b (u * v) = b u * b v := by
    unfold b
    simp only [Nat.coprime_mul_iff_right]
    split_ifs <;> simp_all [Series320.coefficient_mul n u v huv]
  have hp1 (p : Nat.Primes) : 0 < (p : ℝ) - 1 := by
    have hp : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
    linarith
  have ha (p : Nat.Primes) : 0 ≤ a p := by
    have hp : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
    unfold a
    split_ifs
    · exact div_nonneg (Nat.cast_nonneg _) (hp1 p).le
    · refine sub_nonneg.mpr ((div_le_one (pow_pos (hp1 p) 2)).mpr ?_)
      nlinarith only [hp, sq_nonneg ((p : ℝ) - 2)]
  have ha_eq (p : Nat.Primes) : a p = singF n p := by
    unfold a singF
    split_ifs
    · field_simp [(hp1 p).ne']
      ring
    · rfl
  have ha_prod : HasProd (fun p : Nat.Primes => a p) (sing n) :=
    ((sing_multipliable hn.ne').congr (fun p => (ha_eq p).symm)).hasProd
  have hlocal (p : Nat.Primes) : (∑' e : ℕ, b ((p : ℕ) ^ e)) = 1 + b p := by
    rw [tsum_eq_sum (s := {0, 1}) ?_, sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one, hb1]
    intro e he
    have he2 : 2 ≤ e := by simp only [mem_insert, mem_singleton] at he; omega
    have hsq : ¬ Squarefree ((p : ℕ) ^ e) := by
      rw [Nat.squarefree_pow_iff p.2.ne_one (by omega)]
      simp only [not_and]
      intro _
      omega
    simp [b, Series320.coefficient_nonsquarefree n _ hsq]
  have hb_prod : HasProd (fun p : Nat.Primes => 1 + b p) (∑' t, b t) := by
    have h := EulerProduct.eulerProduct_hasProd hb1 hbm hbs (by simp [b, Series320.coefficient_zero])
    simpa only [hlocal] using h
  let primesL := L.primeFactors.subtype Nat.Prime
  have hprimesL (p : Nat.Primes) : p ∈ primesL ↔ (p : ℕ) ∣ L := by
    have hmem : p ∈ primesL ↔ (p : ℕ) ∈ L.primeFactors :=
      @Finset.mem_subtype ℕ Nat.Prime _ L.primeFactors p
    exact hmem.trans ⟨Nat.dvd_of_mem_primeFactors, fun h => p.2.mem_primeFactors h hL.ne'⟩
  have hbase_prod : HasProd (fun p : Nat.Primes => if (p : ℕ) ∣ L then a p else 1)
      (∏ p ∈ L.primeFactors, a p) := by
    have hprod : (∏ p ∈ primesL, if (p : ℕ) ∣ L then a p else 1) = ∏ p ∈ L.primeFactors, a p := by
      calc
        _ = ∏ p ∈ primesL, a p := prod_congr rfl fun p hp => ite_eq_left ((hprimesL p).mp hp)
        _ = _ := Finset.prod_subtype_of_mem a fun _ hp => Nat.prime_of_mem_primeFactors hp
    rw [← hprod]
    exact hasProd_prod_of_ne_finset_one (fun p hp => ite_eq_right ((hprimesL p).not.mp hp))
  have hprime_bound (p : Nat.Primes) : 1 + ‖Series320.coefficient n p‖ ≤ a p * Real.exp (w p) := by
    have hcoef : Series320.coefficient n p = ((a p - 1 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, ha_eq p]
      have h : (1 : ℂ) + Series320.coefficient n p = (singF n p : ℂ) :=
        Series320.coefficient_prime n p p.2
      linear_combination h
    rw [hcoef, Complex.norm_real, Real.norm_eq_abs]
    have hw_exp : 1 + w p ≤ Real.exp (w p) := by
      simpa only [add_comm] using Real.add_one_le_exp (w p)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hw_exp (ha p))
    by_cases hpn : (p : ℕ) ∣ n
    · have hpa : 1 ≤ a p := by
        dsimp [a]
        rw [ite_eq_left hpn, le_div_iff₀ (hp1 p)]
        linarith
      rw [abs_of_nonneg (sub_nonneg.mpr hpa)]
      have hw' := mul_nonneg (ha p) (hw0 p)
      linarith only [hw']
    · have hpne : (p : ℕ) ≠ 2 := fun h => hpn (h.symm ▸ even_iff_two_dvd.mp heven)
      have hp3 : (3 : ℝ) ≤ (p : ℕ) := by
        exact_mod_cast (show 3 ≤ (p : ℕ) by have := p.2.two_le; omega)
      rw [show a p = 1 - 1 / ((p : ℝ) - 1) ^ 2 by simp [a, hpn]]
      have hneg : 1 - 1 / ((p : ℝ) - 1) ^ 2 - 1 ≤ 0 := by
        linarith only [show 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 by positivity]
      rw [abs_of_nonpos hneg]
      unfold w
      have hpos := hp1 p
      field_simp [hpos.ne']
      nlinarith only [hp3, sq_nonneg ((p : ℝ) - 3)]
  have hfactor (p : Nat.Primes) :
      (if (p : ℕ) ∣ L then a p else 1) * (1 + b p) ≤ a p * Real.exp (w p) := by
    by_cases hpL : (p : ℕ) ∣ L
    · have hnot : ¬ L.Coprime (p : ℕ) := fun hc => (p.2.coprime_iff_not_dvd.mp hc.symm) hpL
      simp only [b, ite_eq_left hpL, ite_eq_right hnot, add_zero, mul_one]
      exact le_mul_of_one_le_right (ha p) (Real.one_le_exp (hw0 p))
    · have hcop : L.Coprime (p : ℕ) := (p.2.coprime_iff_not_dvd.mpr hpL).symm
      simpa only [b, ite_eq_right hpL, ite_eq_left hcop, one_mul] using hprime_bound p
  have hcomparison : (∏ p ∈ L.primeFactors, a p) * (∑' t, b t) ≤
      sing n * Real.exp (∑' p, w p) := by
    refine le_of_tendsto_of_tendsto' (hbase_prod.mul hb_prod) (ha_prod.mul hw.hasSum.rexp) ?_
    intro u
    refine Finset.prod_le_prod₀ (fun p _ => ?_) (fun p _ => hfactor p)
    exact mul_nonneg (by split_ifs <;> first | exact ha p | exact zero_le_one)
      (add_nonneg zero_le_one (hb p))
  have habs (t : ℕ) : ‖eq25CharacterTerm χ ψ n (L * t)‖ = ‖eq25CharacterTerm χ ψ n L‖ * b t := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [eq25CharacterTerm, b, Series320.coefficient_zero]
    by_cases hcop : L.Coprime t
    · rw [eq25_lcm_coprime_factor836 hr hs ht χ ψ hcop n, eq25_pole_character_term, norm_mul]
      simp only [b, ite_eq_left hcop]
      rfl
    · rw [eq25_shared_lcm_factor_vanish836 hr hs χ ψ ht hcop n]
      simp only [b, ite_eq_right hcop, norm_zero, mul_zero]
  change (∑' t, ‖eq25CharacterTerm χ ψ n (L * t)‖) ≤ _
  calc
    _ = ∑' t, ‖eq25CharacterTerm χ ψ n L‖ * b t := tsum_congr habs
    _ = ‖eq25CharacterTerm χ ψ n L‖ * ∑' t, b t := tsum_mul_left
    _ ≤ (∏ p ∈ L.primeFactors, a p) * ∑' t, b t :=
      mul_le_mul_of_nonneg_right (eq25_base_local_bound836 χ ψ hr hs hχ hψ n)
        (tsum_nonneg hb)
    _ ≤ Real.exp (∑' p, w p) * sing n := by simpa only [mul_comm] using hcomparison

open MeasureTheory in
/-- Pintz 2018 pages 28 and 29, display 9.2.
A pair on the original cells is bounded by the singular series times
its two conductor-width square-root energies. -/
theorem eq25_short_pair_l2_bound839 :
    ∃ C : ℝ, 0 < C ∧ ∀ {r s n : ℕ} (χ : DirichletCharacter ℂ r)
      (ψ : DirichletCharacter ℂ s), 0 < r → 0 < s → χ.IsPrimitive → ψ.IsPrimitive →
      0 < n → Even n → ∀ {X P : ℝ}, 0 < X → 0 ≤ P → ∀ (u v : ℝ → ℂ),
      Continuous u → Continuous v →
      ‖eq25ShortPair836 χ ψ X P n u v‖ ≤
        C * sing n * (√(∫ η in -(P / (X * r))..(P / (X * r)), ‖u η‖ ^ 2) *
          √(∫ η in -(P / (X * s))..(P / (X * s)), ‖v η‖ ^ 2)) := by
  classical
  obtain ⟨C, hC, hcoeff⟩ := eq25_absolute_cofactor_mass839
  refine ⟨C, hC, ?_⟩
  intro r s n χ ψ hr hs hχ hψ hn heven X P hX hP u v hu hv
  let L := Nat.lcm r s
  have hL : 0 < L := Nat.lcm_pos hr hs
  let δ (q : ℕ) : ℝ := P / (X * q)
  let E (f : ℝ → ℂ) (q : ℕ) : ℝ := √(∫ η in -δ q..δ q, ‖f η‖ ^ 2)
  let I (q : ℕ) : ℂ := ∫ η in -δ q..δ q, u η * v η * e (-(n * η))
  have hδ (q : ℕ) : 0 ≤ δ q := by unfold δ; positivity
  have hends (q : ℕ) : -δ q ≤ δ q := by linarith [hδ q]
  have hE {f : ℝ → ℂ} (hf : Continuous f) {k q : ℕ} (hk : 0 < k) (hkq : k ≤ q) :
      E f q ≤ E f k := by
    have hδ_le : δ q ≤ δ k := by
      unfold δ
      apply div_le_div_of_nonneg_left hP (by positivity)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hkq) hX.le
    exact Real.sqrt_le_sqrt (intervalIntegral.integral_mono_interval
      (neg_le_neg hδ_le) (hends q) hδ_le
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) ((hf.norm.pow 2).intervalIntegrable _ _))
  have hLp (f : ℝ → ℂ) (hf : Continuous f) (q : ℕ) :
      MemLp f (ENNReal.ofReal (2 : ℝ)) (volume.restrict (Set.Ioc (-δ q) (δ q))) := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -δ q) (b := δ q)).exists_bound_of_continuousOn hf.continuousOn
    refine MemLp.of_bound hf.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
    exact hM η ⟨hη.1.le, hη.2⟩
  have hI (q : ℕ) : ‖I q‖ ≤ E u q * E v q := by
    unfold I E
    refine (intervalIntegral.norm_integral_le_integral_norm (hends q)).trans ?_
    simp only [norm_mul, MinorBessel.norm_e, mul_one]
    rw [intervalIntegral.integral_of_le (hends q), intervalIntegral.integral_of_le (hends q),
      intervalIntegral.integral_of_le (hends q)]
    simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using
      integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two (hLp u hu q) (hLp v hv q)
  show ‖eq25ShortPair836 χ ψ X P n u v‖ ≤ C * sing n * (E u r * E v s)
  have hshort : eq25ShortPair836 χ ψ X P n u v =
      ∑ d ∈ range ⌊P⌋₊, eq25CharacterTerm χ ψ n (d + 1) * I (d + 1) := by
    simpa only [I, δ, Nat.cast_succ] using eq25_short_pair_centered836 hX hP χ ψ n u v
  rw [hshort, eq25_finite_cofactor_regroup836 hr hs χ ψ n hP I]
  have hsum := (eq25_summable_regroup836 hr hs χ ψ hn).1
  change Summable (fun t : ℕ => ‖eq25CharacterTerm χ ψ n (L * t)‖) at hsum
  calc
    _ ≤ ∑ t ∈ range (⌊P / L⌋₊ + 1), ‖eq25CharacterTerm χ ψ n (L * t) * I (L * t)‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ range (⌊P / L⌋₊ + 1), ‖eq25CharacterTerm χ ψ n (L * t)‖ * (E u r * E v s) := by
      apply sum_le_sum
      intro t _
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp [eq25CharacterTerm]
      have hLt : L ≤ L * t := Nat.le_mul_of_pos_right _ ht
      have hrL : r ≤ L := Nat.le_of_dvd hL (Nat.dvd_lcm_left _ _)
      have hsL : s ≤ L := Nat.le_of_dvd hL (Nat.dvd_lcm_right _ _)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ((hI _).trans ?_) (norm_nonneg _)
      exact mul_le_mul (hE hu hr (hrL.trans hLt)) (hE hv hs (hsL.trans hLt))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = (∑ t ∈ range (⌊P / L⌋₊ + 1), ‖eq25CharacterTerm χ ψ n (L * t)‖) * (E u r * E v s) := by
      rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((hsum.sum_le_tsum _ (fun t _ => norm_nonneg _)).trans (hcoeff χ ψ hr hs hχ hψ hn heven))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Pintz 2018 pages 28 and 29, display 9.2.
The binary integral of the squared primitive model is bounded by the
classical singular series times the square of the sum of its square-root energies. -/
theorem eq25_cell_model_l1_energy_bound839 :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : ℕ} (r : Fin (K + 1) → ℕ)
      (χ : (i : Fin (K + 1)) → DirichletCharacter ℂ (r i))
      (u : Fin (K + 1) → ℝ → ℂ) (X P : ℝ) (n : ℕ),
      0 < X → 0 ≤ P → 0 < n → Even n →
      (∀ i, 0 < r i) → (∀ i, (χ i).IsPrimitive) → (∀ i, Continuous (u i)) →
      ‖∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
        (∑ i, Aw i * eq25CellCoefficient836 t (χ i) * u i (α - (t.2 : ℝ) / (t.1 + 1))) ^ 2 *
          e (-(n * α))‖ ≤
        C * sing n * (∑ i, √(∫ η in -(P / (X * r i))..(P / (X * r i)), ‖u i η‖ ^ 2)) ^ 2 := by
  obtain ⟨C, hC, hpair⟩ := eq25_short_pair_l2_bound839
  refine ⟨C, hC, ?_⟩
  intro K r χ u X P n hX hP hn heven hr hχ hu
  let E (i : Fin (K + 1)) := √(∫ η in -(P / (X * r i))..(P / (X * r i)), ‖u i η‖ ^ 2)
  have hAw (i : Fin (K + 1)) : ‖Aw i‖ = 1 := by unfold Aw; split_ifs <;> simp
  rw [eq25_expand_cell_modes836 r χ u hu X P n]
  calc
    _ ≤ ∑ i, ∑ j, ‖Aw i * Aw j * eq25ShortPair836 (χ i) (χ j) X P n (u i) (u j)‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ i, ∑ j, C * sing n * (E i * E j) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      simpa only [norm_mul, hAw, one_mul] using
        hpair (χ i) (χ j) (hr i) (hr j) (hχ i) (hχ j) hn heven hX hP (u i) (u j) (hu i) (hu j)
    _ = ∑ i, ((C * sing n) * E i) * (∑ j, E j) := by
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      exact sum_congr rfl (fun j _ => by ring)
    _ = _ := by rw [← sum_mul, ← mul_sum]; ring

end LeanLab.LPZ2007

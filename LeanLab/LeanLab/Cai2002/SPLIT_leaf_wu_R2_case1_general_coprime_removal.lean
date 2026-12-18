import LeanLab.Cai2002.SPLIT_leaf_wu_R2_large_dyadic_case1_general

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

private theorem priv_R2_removal_pointwise_general (g : ℕ → ℝ) (hg : ∀ n, |g n| ≤ 1) (L m : ℕ) {f : ℕ}
    (χ : DirichletCharacter ℂ f) (z h : ℝ) :
    ‖wuEm g L m χ z h‖ ≤
      ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime m), (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ +
        ∑ l ∈ Icc 1 L, ∑ n ∈ ((range (⌊z + h⌋₊ + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).filter
              (fun n => ¬ n.Coprime m),
            ArithmeticFunction.vonMangoldt n := by
  set W : ℕ → Finset ℕ := fun l => (range (⌊z + h⌋₊ + 1)).filter (fun n =>
    z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h) with hW
  set a : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) with ha
  set T := (Icc 1 L).filter (fun l => l.Coprime m) with hT
  have hE : wuEm g L m χ z h = ∑ l ∈ T, (g l : ℂ) * χ (l : ZMod f) *
      ∑ n ∈ (W l).filter (fun n => n.Coprime m), a n := by
    unfold wuEm
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [hW, Finset.filter_filter]
    simp only [and_assoc]
    rfl
  have hsplit : ∀ l, ∑ n ∈ W l, a n = ∑ n ∈ (W l).filter (fun n => n.Coprime m), a n +
      ∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m), a n :=
    fun l => (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  set R := ∑ l ∈ T, (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m), a n
  have hE' : ∑ l ∈ T, (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ W l, a n = wuEm g L m χ z h + R := by
    rw [hE, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [hsplit l, mul_add]
  have hR : ‖R‖ ≤ ∑ l ∈ Icc 1 L, ∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m),
      ArithmeticFunction.vonMangoldt n := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun l => l.Coprime m) (Icc 1 L)) ?_).trans' ?_
    · intro l _ _
      exact Finset.sum_nonneg (fun n _ => ArithmeticFunction.vonMangoldt_nonneg)
    · refine Finset.sum_le_sum (fun l _ => ?_)
      rw [norm_mul, norm_mul]
      have hgl : ‖(g l : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hg l
      have hχl : ‖χ (l : ZMod f)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
      have hin : ‖∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m), a n‖ ≤
          ∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m), ArithmeticFunction.vonMangoldt n := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => ?_))
        rw [ha, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
          (DirichletCharacter.norm_le_one χ _)
      have h0 : 0 ≤ ‖∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m), a n‖ := norm_nonneg _
      calc ‖(g l : ℂ)‖ * ‖χ (l : ZMod f)‖ * ‖∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m), a n‖
          ≤ 1 * 1 * ‖∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m), a n‖ := by
            gcongr
        _ ≤ _ := by rw [one_mul, one_mul]; exact hin
  have : wuEm g L m χ z h = ∑ l ∈ T, (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ W l, a n - R := by
    rw [hE']; ring
  rw [this]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl hR)


open Classical in
/-- LEAF: pointwise removal of the coprimality condition on the inner von Mangoldt index.
The norm of the restricted sum is at most the norm of the sum with the inner restriction
removed, plus the nonnegative sum of von Mangoldt weights over non-coprime inner indices. -/
theorem leaf_wu_R2_case1_general_removal_pointwise
    (g : ℕ → ℝ) (hg : ∀ n, |g n| ≤ 1) (L m : ℕ) {f : ℕ}
    (χ : DirichletCharacter ℂ f) (z h : ℝ) :
    ‖wuEm g L m χ z h‖ ≤
      ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime m), (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ +
        ∑ l ∈ Icc 1 L, ∑ n ∈ ((range (⌊z + h⌋₊ + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).filter
              (fun n => ¬ n.Coprime m),
            ArithmeticFunction.vonMangoldt n := by
  exact priv_R2_removal_pointwise_general g hg L m χ z h

private theorem priv_nonCoprime_vm_sum_le :
    ∀ m N : ℕ, 1 ≤ m →
      ∑ n ∈ (range (N + 1)).filter (fun n => ¬ n.Coprime m), ArithmeticFunction.vonMangoldt n ≤
        (m.primeFactors.card : ℝ) * Real.log (N + 1) := by
  intro m N hm
  classical
  set S : Finset ℕ := (range (N + 1)).filter (fun n => ¬ n.Coprime m) with hS
  set M : ℕ := ∏ p ∈ m.primeFactors, p ^ Nat.log p (N + 1) with hM
  have hmne : m ≠ 0 := by omega
  have hMne : M ≠ 0 := by
    rw [hM]
    exact Finset.prod_ne_zero_iff.mpr (fun p hp =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hfilter : ∑ n ∈ S, ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ S.filter (fun n => IsPrimePow n), ArithmeticFunction.vonMangoldt n := by
    symm
    refine Finset.sum_filter_of_ne (s := S)
      (f := fun n => ArithmeticFunction.vonMangoldt n) (p := fun n => IsPrimePow n) ?_
    intro n _ hnz
    exact ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hnz
  have hsub : S.filter (fun n => IsPrimePow n) ⊆ M.divisors := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnS, hnP⟩ := hn
    rw [hS, Finset.mem_filter] at hnS
    obtain ⟨hnrange, hnnotcop⟩ := hnS
    rw [Finset.mem_range] at hnrange
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hnP
    have hnotcop' : ¬ Nat.Coprime p m := by
      intro hc
      apply hnnotcop
      rw [Nat.coprime_pow_left_iff hk]
      exact hc
    have hpm : p ∣ m := by
      by_contra hndvd
      exact hnotcop' ((hp.coprime_iff_not_dvd).mpr hndvd)
    have hp_mem : p ∈ m.primeFactors := by
      rw [Nat.mem_primeFactors]
      exact ⟨hp, hpm, hmne⟩
    have hklog : k ≤ Nat.log p (N + 1) :=
      Nat.le_log_of_pow_le hp.one_lt (by omega : p ^ k ≤ N + 1)
    have hdvd : p ^ k ∣ M := by
      refine (pow_dvd_pow p hklog).trans ?_
      rw [hM]
      exact Finset.dvd_prod_of_mem (fun q => q ^ Nat.log q (N + 1)) hp_mem
    rw [Nat.mem_divisors]
    exact ⟨hdvd, hMne⟩
  have hsum_le : ∑ n ∈ S.filter (fun n => IsPrimePow n), ArithmeticFunction.vonMangoldt n ≤
      Real.log (M : ℝ) := by
    calc ∑ n ∈ S.filter (fun n => IsPrimePow n), ArithmeticFunction.vonMangoldt n
        ≤ ∑ n ∈ M.divisors, ArithmeticFunction.vonMangoldt n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ = Real.log (M : ℝ) := ArithmeticFunction.vonMangoldt_sum
  have hlogM : Real.log (M : ℝ) =
      ∑ p ∈ m.primeFactors, (Nat.log p (N + 1) : ℝ) * Real.log (p : ℝ) := by
    have hcast : (M : ℝ) = ∏ p ∈ m.primeFactors, ((p : ℝ) ^ Nat.log p (N + 1)) := by
      rw [hM, Nat.cast_prod]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      simp only [Nat.cast_pow]
    rw [hcast, Real.log_prod]
    · refine Finset.sum_congr rfl (fun p hp => ?_)
      exact Real.log_pow (p : ℝ) (Nat.log p (N + 1))
    · intro p hp
      exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hlogM_bound : Real.log (M : ℝ) ≤
      (m.primeFactors.card : ℝ) * Real.log ((N : ℝ) + 1) := by
    rw [hlogM]
    calc ∑ p ∈ m.primeFactors, (Nat.log p (N + 1) : ℝ) * Real.log (p : ℝ)
        ≤ ∑ p ∈ m.primeFactors, Real.log ((N : ℝ) + 1) := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          have hpprime := Nat.prime_of_mem_primeFactors hp
          have hpow_le_nat : p ^ Nat.log p (N + 1) ≤ N + 1 :=
            Nat.pow_log_le_self p (by omega : N + 1 ≠ 0)
          have hpow_le : ((p : ℝ) ^ Nat.log p (N + 1)) ≤ ((N : ℝ) + 1) := by
            exact_mod_cast hpow_le_nat
          have hppos : 0 < (p : ℝ) := by exact_mod_cast hpprime.pos
          have hle := Real.log_le_log (pow_pos hppos _) hpow_le
          simpa only [Real.log_pow] using hle
      _ = (m.primeFactors.card : ℝ) * Real.log ((N : ℝ) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [hfilter]
  exact hsum_le.trans hlogM_bound



private lemma priv_nonCoprime_vm_sum_log_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ x → ∀ N : ℕ,
      (N : ℝ) ≤ 2 * x + 1 →
      ∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ n.Coprime m),
          (ArithmeticFunction.vonMangoldt n : ℝ) ≤ C * Real.log x ^ 2 := by
  refine ⟨6 / Real.log 2, by positivity, ?_⟩
  intro x hx m hm1 hmx N hN
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlogx0 : 0 < Real.log x := lt_of_lt_of_le hlog2 hlogx
  have hcard : (m.primeFactors.card : ℝ) ≤ Real.log x / Real.log 2 := by
    have h2 : 2 ^ m.primeFactors.card ≤ m := by
      calc 2 ^ m.primeFactors.card ≤ ∏ p ∈ m.primeFactors, p := Finset.pow_card_le_prod _ _ _
            (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
        _ ≤ m := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)
    have h2r : (2 : ℝ) ^ m.primeFactors.card ≤ x :=
      (by exact_mod_cast h2 : ((2 : ℝ) ^ m.primeFactors.card) ≤ m).trans hmx
    have := Real.log_le_log (by positivity) h2r
    rw [Real.log_pow] at this
    rw [le_div_iff₀ hlog2]; exact this
  have hlogN : Real.log ((N : ℝ) + 1) ≤ 3 * Real.log x := by
    have hNle : (N : ℝ) + 1 ≤ 4 * x := by linarith
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    calc Real.log ((N : ℝ) + 1) ≤ Real.log (4 * x) := Real.log_le_log hpos hNle
      _ = Real.log 4 + Real.log x := Real.log_mul (by norm_num) (by linarith)
      _ = 2 * Real.log 2 + Real.log x := by rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
      _ ≤ 3 * Real.log x := by linarith
  have hsum := priv_nonCoprime_vm_sum_le m N hm1
  calc ∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ n.Coprime m),
        (ArithmeticFunction.vonMangoldt n : ℝ)
      ≤ (m.primeFactors.card : ℝ) * Real.log ((N : ℝ) + 1) := hsum
    _ ≤ (Real.log x / Real.log 2) * (3 * Real.log x) := by
        apply mul_le_mul hcard hlogN
        · exact Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) N; linarith)
        · positivity
    _ = (3 / Real.log 2) * Real.log x ^ 2 := by field_simp
    _ ≤ (6 / Real.log 2) * Real.log x ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)




private lemma priv_card_mul_window_le (L : ℕ) (hL : 1 ≤ L) (z h : ℝ) (hz : 0 < z) (hh : 0 ≤ h)
    (n : ℕ) (hn : 1 ≤ n) :
    (((Icc 1 L).filter (fun l => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).card : ℝ)
      ≤ h / (n : ℝ) + 1 := by
  classical
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set S := (Icc 1 L).filter (fun l => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h) with hS
  set a : ℕ := ⌊z / (n : ℝ)⌋₊ + 1 with ha
  set b : ℕ := ⌊(z + h) / (n : ℝ)⌋₊ with hb
  have hsub : S ⊆ Finset.Icc a b := by
    intro l hl
    rw [hS, Finset.mem_filter] at hl
    obtain ⟨hlI, hzl, hlh⟩ := hl
    rw [Finset.mem_Icc]
    constructor
    · rw [ha]
      have h1 : z / (n : ℝ) < (l : ℝ) := by
        rw [div_lt_iff₀ hnpos]
        simpa [Nat.cast_mul] using hzl
      have h2 : ⌊z / (n : ℝ)⌋₊ < l :=
        (Nat.floor_lt (div_nonneg hz.le hnpos.le)).mpr h1
      omega
    · rw [hb]
      apply Nat.le_floor
      have hle : ((l * n : ℕ) : ℝ) ≤ z + h := hlh
      rw [Nat.cast_mul] at hle
      exact (le_div_iff₀ hnpos).mpr hle
  have hcard := Finset.card_le_card hsub
  by_cases hab : a ≤ b
  · have hIcc : ((Finset.Icc a b).card : ℝ) = (b : ℝ) + 1 - (a : ℝ) := by
      rw [Nat.card_Icc]
      have hle : a ≤ b + 1 := by omega
      rw [Nat.cast_sub hle]
      push_cast
      ring
    have hb_le : (b : ℝ) ≤ (z + h) / (n : ℝ) := by
      rw [hb]
      exact Nat.floor_le (div_nonneg (by linarith) hnpos.le)
    have ha_gt : z / (n : ℝ) < (a : ℝ) := by
      rw [ha]
      push_cast
      exact Nat.lt_floor_add_one (z / (n : ℝ))
    have hrhs : (z + h) / (n : ℝ) + 1 - z / (n : ℝ) = h / (n : ℝ) + 1 := by
      field_simp
      ring
    calc (((Icc 1 L).filter (fun l => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).card : ℝ)
        ≤ ((Finset.Icc a b).card : ℝ) := by exact_mod_cast hcard
      _ = (b : ℝ) + 1 - (a : ℝ) := hIcc
      _ ≤ (z + h) / (n : ℝ) + 1 - z / (n : ℝ) := by linarith
      _ = h / (n : ℝ) + 1 := hrhs
  · have hempty : Finset.Icc a b = ∅ := Finset.Icc_eq_empty_of_lt (Nat.lt_of_not_le hab)
    have hSempty : S = ∅ := by
      by_contra hne
      obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hl' := Finset.mem_Icc.mp (hsub hl)
      exact hab (le_trans hl'.1 hl'.2)
    rw [hSempty]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

open Classical in
/-- LEAF: the character-free count for the removal error. For x at least 2, m and L
bounded by x, and a short window (z, z + h] inside (x/2, x], the sum over l at most L
and non-coprime n in the window of the von Mangoldt weight is at most a constant times
log x cubed times (h L / x + 1). -/
theorem leaf_wu_R2_case1_general_removal_count :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ m L : ℕ, 1 ≤ m → (m : ℝ) ≤ x → (L : ℝ) ≤ x →
      ∀ z h : ℝ, x / 2 < z → z ≤ x → 0 ≤ h → h ≤ x →
        ∑ l ∈ Icc 1 L, ∑ n ∈ ((range (⌊z + h⌋₊ + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).filter
              (fun n => ¬ n.Coprime m),
            ArithmeticFunction.vonMangoldt n ≤ C * Real.log x ^ 3 * (h * L / x + 1) := by
  obtain ⟨C1, hC1, H1⟩ := priv_nonCoprime_vm_sum_log_bound
  refine ⟨2 * C1 / Real.log 2, by positivity, ?_⟩
  intro x hx m L hm1 hmx hLx z h hz1 hz2 hh0 hhhx
  have hxpos : 0 < x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hN : ((⌊z + h⌋₊ : ℕ) : ℝ) ≤ 2 * x + 1 := by
    have hz0 : 0 ≤ z + h := by linarith
    have h1 : (⌊z + h⌋₊ : ℝ) ≤ z + h := Nat.floor_le hz0
    linarith
  by_cases hL0 : L = 0
  · subst L
    have hsum0 : ∑ l ∈ (Icc 1 0 : Finset ℕ), ∑ n ∈ ((range (⌊z + h⌋₊ + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).filter
              (fun n => ¬ n.Coprime m),
            ArithmeticFunction.vonMangoldt n = 0 := by simp
    rw [hsum0]
    have : (0 : ℝ) ≤ 2 * C1 / Real.log 2 * Real.log x ^ 3 * (h * (0 : ℕ) / x + 1) := by positivity
    simpa using this
  · have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr hL0
    have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
    set Nset : Finset ℕ := (range (⌊z + h⌋₊ + 1)).filter (fun n => ¬ n.Coprime m) with hNset
    have hswap : ∑ l ∈ Icc 1 L, ∑ n ∈ ((range (⌊z + h⌋₊ + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).filter
              (fun n => ¬ n.Coprime m),
            ArithmeticFunction.vonMangoldt n
        = ∑ n ∈ Nset, ∑ l ∈ Icc 1 L,
            if z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h then
              ArithmeticFunction.vonMangoldt n else 0 := by
      have h1 : ∀ l ∈ Icc 1 L,
          ∑ n ∈ ((range (⌊z + h⌋₊ + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).filter
              (fun n => ¬ n.Coprime m),
            ArithmeticFunction.vonMangoldt n
          = ∑ n ∈ range (⌊z + h⌋₊ + 1),
              if z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ ¬ n.Coprime m
              then ArithmeticFunction.vonMangoldt n else 0 := by
        intro l _
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun n hn => ?_)
        by_cases hP : z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h
        · by_cases hQ : ¬ n.Coprime m <;> simp [hP, hQ]
        · by_cases hQ : ¬ n.Coprime m <;> simp [hP, hQ]
      rw [Finset.sum_congr rfl h1]
      rw [Finset.sum_comm]
      have h2 : ∀ n : ℕ,
          (∑ l ∈ Icc 1 L,
            (if z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ ¬ n.Coprime m
             then ArithmeticFunction.vonMangoldt n else 0))
          = if ¬ n.Coprime m then
              (∑ l ∈ Icc 1 L,
                (if z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h
                 then ArithmeticFunction.vonMangoldt n else 0))
            else 0 := by
        intro n
        by_cases hQ : ¬ n.Coprime m
        · simp [hQ]
        · simp [hQ]
      simp_rw [h2]
      rw [← Finset.sum_filter, ← hNset]
    have hcard_bound : ∀ n : ℕ, 1 ≤ n →
        (((Icc 1 L).filter (fun l => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).card : ℝ)
          ≤ 2 * h * (L : ℝ) / x + 1 := by
      intro n hn
      by_cases hne : ((Icc 1 L).filter (fun l => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).Nonempty
      · obtain ⟨l0, hl0⟩ := hne
        rw [Finset.mem_filter, Finset.mem_Icc] at hl0
        have hl0L : (l0 : ℝ) ≤ L := by exact_mod_cast hl0.1.2
        have hl0pos : (0 : ℝ) < l0 := by exact_mod_cast hl0.1.1
        have hnposR : (0 : ℝ) < n := by exact_mod_cast hn
        have hprod : x / 2 < (l0 : ℝ) * n := by
          have h1 : ((l0 * n : ℕ) : ℝ) = (l0 : ℝ) * n := by push_cast; ring
          rw [← h1]
          exact lt_trans hz1 hl0.2.1
        have hln_le : (l0 : ℝ) * n ≤ (L : ℝ) * n :=
          mul_le_mul_of_nonneg_right hl0L hnposR.le
        have hn_gt : x / (2 * L) < (n : ℝ) := by
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * L)]
          nlinarith
        have hdiv_le : h / (n : ℝ) ≤ 2 * h * (L : ℝ) / x := by
          rw [div_le_div_iff₀ hnposR hxpos]
          have h2 : x < 2 * L * n := by
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * L)] at hn_gt
            nlinarith
          nlinarith [hh0]
        have hc := priv_card_mul_window_le L hL1 z h (by linarith) hh0 n hn
        linarith
      · have hempty : ((Icc 1 L).filter (fun l => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)) = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp hne
        rw [hempty]
        simp only [Finset.card_empty, Nat.cast_zero]
        positivity
    have hinner : ∀ n ∈ Nset,
        ∑ l ∈ Icc 1 L,
            (if z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h then
              ArithmeticFunction.vonMangoldt n else 0)
          ≤ (2 * h * (L : ℝ) / x + 1) * ArithmeticFunction.vonMangoldt n := by
      intro n hn
      rw [hNset, Finset.mem_filter] at hn
      by_cases hn0 : n = 0
      · subst n
        have hzero : ∀ l : ℕ, ¬ (z < ((l * 0 : ℕ) : ℝ) ∧ ((l * 0 : ℕ) : ℝ) ≤ z + h) := by
          intro l
          simp only [Nat.mul_zero, Nat.cast_zero, not_and, not_le]
          intro hlt
          linarith
        have : ∑ l ∈ Icc 1 L,
            (if z < ((l * 0 : ℕ) : ℝ) ∧ ((l * 0 : ℕ) : ℝ) ≤ z + h then
              ArithmeticFunction.vonMangoldt 0 else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro l hl
          rw [if_neg (hzero l)]
        rw [this]
        exact mul_nonneg (by positivity) ArithmeticFunction.vonMangoldt_nonneg
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        have hcard := hcard_bound n hn1
        have heq : ∑ l ∈ Icc 1 L,
            (if z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h then
              ArithmeticFunction.vonMangoldt n else 0)
            = (((Icc 1 L).filter (fun l => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).card : ℝ)
              * ArithmeticFunction.vonMangoldt n := by
          rw [← Finset.sum_filter]
          rw [Finset.sum_const, nsmul_eq_mul]
        rw [heq]
        exact mul_le_mul_of_nonneg_right hcard ArithmeticFunction.vonMangoldt_nonneg
    calc ∑ l ∈ Icc 1 L, ∑ n ∈ ((range (⌊z + h⌋₊ + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).filter
              (fun n => ¬ n.Coprime m),
            ArithmeticFunction.vonMangoldt n
        = ∑ n ∈ Nset, ∑ l ∈ Icc 1 L,
            (if z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h then
              ArithmeticFunction.vonMangoldt n else 0) := hswap
      _ ≤ ∑ n ∈ Nset, (2 * h * (L : ℝ) / x + 1) * ArithmeticFunction.vonMangoldt n :=
          Finset.sum_le_sum hinner
      _ = (2 * h * (L : ℝ) / x + 1) * ∑ n ∈ Nset, ArithmeticFunction.vonMangoldt n := by
          rw [Finset.mul_sum]
      _ ≤ (2 * h * (L : ℝ) / x + 1) * (C1 * Real.log x ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact H1 x hx m hm1 hmx ⌊z + h⌋₊ hN
      _ ≤ (2 * C1 / Real.log 2) * Real.log x ^ 3 * (h * (L : ℝ) / x + 1) := by
          have hA0 : 0 ≤ h * (L : ℝ) / x := by positivity
          have h1 : 2 * h * (L : ℝ) / x + 1 ≤ 2 * (h * (L : ℝ) / x + 1) := by
            have heq : 2 * h * (L : ℝ) / x = 2 * (h * (L : ℝ) / x) := by ring
            linarith
          have hlog3 : Real.log x ^ 3 = Real.log x ^ 2 * Real.log x := by ring
          have h2 : C1 * Real.log x ^ 2 ≤ (C1 / Real.log 2) * Real.log x ^ 3 := by
            rw [hlog3]
            have h3 : C1 ≤ (C1 / Real.log 2) * Real.log x := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
              nlinarith [hC1, hlogx2]
            have := mul_le_mul_of_nonneg_right h3 (sq_nonneg (Real.log x))
            nlinarith
          have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
          have hfac : 2 * (h * (L : ℝ) / x + 1) * ((C1 / Real.log 2) * Real.log x ^ 3)
              = (2 * C1 / Real.log 2) * Real.log x ^ 3 * (h * (L : ℝ) / x + 1) := by
            field_simp
          calc ((2 * h * (L : ℝ) / x + 1) * (C1 * Real.log x ^ 2))
              ≤ 2 * (h * (L : ℝ) / x + 1) * ((C1 / Real.log 2) * Real.log x ^ 3) := hmul
            _ = (2 * C1 / Real.log 2) * Real.log x ^ 3 * (h * (L : ℝ) / x + 1) := hfac

private lemma priv_prim_card_le (f : ℕ) (hf : 1 ≤ f) (P : DirichletCharacter ℂ f → Prop)
    [DecidablePred P] :
    (((Finset.univ : Finset (DirichletCharacter ℂ f)).filter P).card : ℝ) ≤ f.totient := by
  have : NeZero f := ⟨by omega⟩
  have h1 := Finset.card_filter_le (Finset.univ : Finset (DirichletCharacter ℂ f)) P
  have h2 : (Finset.univ : Finset (DirichletCharacter ℂ f)).card = f.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ f
  exact_mod_cast h2 ▸ h1

open Classical in
theorem leaf_wu_R2_case1_general_block_card :
    ∀ Q' : ℝ, 1 ≤ Q' →
      ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
        (((univ : Finset (DirichletCharacter ℂ f)).filter
          (fun χ => χ.IsPrimitive)).card : ℝ) ≤ 4 * Q' ^ 2 := by
  intro Q' hQ'
  classical
  set N : ℕ := ⌊2 * Q'⌋₊ with hN
  set Blk := (Icc 2 N).filter (fun f : ℕ => Q' < (f : ℝ)) with hBlk
  have hNle : (N : ℝ) ≤ 2 * Q' := by
    rw [hN]
    exact Nat.floor_le (by linarith)
  have hterm : ∀ f ∈ Blk,
      (((univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive)).card : ℝ)
        ≤ 2 * Q' := by
    intro f hf
    rw [hBlk, Finset.mem_filter, Finset.mem_Icc] at hf
    have hf1 : 1 ≤ f := by omega
    have hcard := priv_prim_card_le f hf1 (fun χ => χ.IsPrimitive)
    have htot : (f.totient : ℝ) ≤ (f : ℝ) := by exact_mod_cast Nat.totient_le f
    have hfN : (f : ℝ) ≤ (N : ℝ) := by exact_mod_cast hf.1.2
    linarith
  calc ∑ f ∈ Blk, (((univ : Finset (DirichletCharacter ℂ f)).filter
          (fun χ => χ.IsPrimitive)).card : ℝ)
      ≤ ∑ f ∈ Blk, (2 * Q') := Finset.sum_le_sum hterm
    _ = (Blk.card : ℝ) * (2 * Q') := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Q') * (2 * Q') := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hsub : Blk ⊆ Finset.Icc 2 N := by
          intro f hf
          rw [hBlk, Finset.mem_filter] at hf
          exact hf.1
        have hcardblk : Blk.card ≤ N := by
          calc Blk.card ≤ (Finset.Icc 2 N).card := Finset.card_le_card hsub
            _ = N + 1 - 2 := Nat.card_Icc 2 N
            _ ≤ N := by omega
        have : (Blk.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcardblk
        linarith
    _ = 4 * Q' ^ 2 := by ring

private theorem priv_error_algebra_counterexample :
    (0 < (1 / 10 : ℝ)) ∧ (3 / 5 + 1 / 10 ≤ (1 : ℝ)) ∧ ((1 : ℝ) ≤ 1) ∧
      (0 < (1 : ℝ)) ∧ (0 < (1 : ℝ)) ∧ (0 < (1 : ℝ)) ∧
      ¬ (∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ Q' : ℝ, 1 ≤ Q' →
        Q' ≤ x ^ ((1 : ℝ) - 1 / 2) / Real.log x ^ (1 : ℝ) →
        4 * Q' ^ 2 * ((1 : ℝ) * Real.log x ^ 3 *
            (x ^ 1 * ((⌊x ^ ((5 * 1 - 3) / 2 - 1 / 10)⌋₊ : ℕ) : ℝ) / x + 1)) ≤
          K * Q' * x ^ 1 / Real.log x ^ ((1 : ℝ) + 5)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rintro ⟨K, x0, hK, H⟩
  set s : ℝ := max 3 (max (K + 1) x0) with hs
  set x : ℝ := s ^ 4 with hx
  set Q : ℝ := x ^ ((1 : ℝ) - 1 / 2) / Real.log x ^ (1 : ℝ) with hQ
  have hs3 : 3 ≤ s := by
    simpa [hs] using le_max_left 3 (max (K + 1) x0)
  have hsK : K < s := by
    have hK1 : K + 1 ≤ s := by
      exact le_trans (le_max_left (K + 1) x0) (by
        simpa [hs] using le_max_right 3 (max (K + 1) x0))
    linarith
  have hsx0 : x0 ≤ s := by
    exact le_trans (le_max_right (K + 1) x0) (by
      simpa [hs] using le_max_right 3 (max (K + 1) x0))
  have hspos : 0 < s := by linarith
  have hxpos : 0 < x := by
    simp only [hx]
    positivity
  have hx0 : x0 ≤ x := by
    have hspow : s ≤ s ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    simpa [hx] using hspow.trans hsx0
  have hlogx : Real.log x = 4 * Real.log s := by
    simp only [hx, Real.log_pow]
  have hlogxpos : 0 < Real.log x := by
    rw [hlogx]
    exact Real.log_pos (by linarith)
  have hsqrt : x ^ ((1 : ℝ) - 1 / 2) = s ^ 2 := by
    calc
      x ^ ((1 : ℝ) - 1 / 2) = ((s ^ 2) ^ 2) ^ ((1 : ℝ) - 1 / 2) := by
        simp only [hx]
        congr 1
        ring
      _ = (s ^ 2) ^ (2 * ((1 : ℝ) - 1 / 2)) :=
        (Real.rpow_mul (by positivity) 2 ((1 : ℝ) - 1 / 2)).symm
      _ = s ^ 2 := by
        have he : (2 : ℝ) * ((1 : ℝ) - 1 / 2) = 1 := by ring
        rw [he, Real.rpow_one]
  have hlogs_le : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hspos
  have hlogs4 : 4 * Real.log s ≤ s ^ 2 := by
    have hsquare : 4 * (s - 1) ≤ s ^ 2 := by
      nlinarith [sq_nonneg (s - 2)]
    linarith
  have hQ1 : 1 ≤ Q := by
    simp only [hQ]
    rw [hsqrt, hlogx]
    apply (le_div_iff₀ (by linarith : 0 < 4 * Real.log s)).2
    linarith
  have hQupper : Q ≤ x ^ ((1 : ℝ) - 1 / 2) / Real.log x ^ (1 : ℝ) := by
    simp only [hQ]
  have hH := H x hx0 Q hQ1 hQupper
  have hinner : 1 ≤ x ^ 1 * ((⌊x ^ ((5 * 1 - 3) / 2 - 1 / 10)⌋₊ : ℕ) : ℝ) / x + 1 := by
    positivity
  have hmain : 4 * Q ^ 2 * Real.log x ^ 3 ≤
      K * Q * x ^ 1 / Real.log x ^ ((1 : ℝ) + 5) := by
    have hscale : 1 ≤ (1 : ℝ) * Real.log x ^ 3 *
        (x ^ 1 * ((⌊x ^ ((5 * 1 - 3) / 2 - 1 / 10)⌋₊ : ℕ) : ℝ) / x + 1) := by
      nlinarith
    have hfull : 4 * Q ^ 2 * ((1 : ℝ) * Real.log x ^ 3 *
        (x ^ 1 * ((⌊x ^ ((5 * 1 - 3) / 2 - 1 / 10)⌋₊ : ℕ) : ℝ) / x + 1)) ≤
        K * Q * x ^ 1 / Real.log x ^ ((1 : ℝ) + 5) := hH
    have hlog6 : 0 < Real.log x ^ ((1 : ℝ) + 5) := by positivity
    have hmul : 4 * Q ^ 2 * Real.log x ^ 3 * Real.log x ^ ((1 : ℝ) + 5) ≤
        K * Q * x ^ 1 := (div_le_iff₀ hlog6).mp hfull
    have hmul' : 4 * Q ^ 2 * Real.log x ^ 3 * Real.log x ^ ((1 : ℝ) + 5) ≤
        K * Q * x ^ 1 := by simpa [pow_add, Real.log x ^ 2, Real.log x ^ 3] using hmul
    have hQx : 0 < Q * x ^ 1 := by
      have : 0 < Q := div_pos (Real.rpow_pos_of_pos hxpos _) hlogxpos
      positivity
    have hdiv : (4 * Q ^ 2 * Real.log x ^ 3 * Real.log x ^ ((1 : ℝ) + 5)) /
        (Q * x ^ 1) ≤ K := (le_div_iff₀ hQx).mp hmul'
    have hdiv' : (4 * Q ^ 2 * Real.log x ^ 3 * Real.log x ^ ((1 : ℝ) + 5)) /
        (Q * x ^ 1) ≤ K := by simpa [pow_add] using hdiv
    rw [hQ, hsqrt] at hdiv'
    field_simp at hdiv'
    nlinarith
  have hlog3 : 1 < Real.log 3 := by
    have h := Real.log_three_gt_d9
    linarith
  have hlog1 : 1 ≤ Real.log s := by
    have hmono : Real.log 3 ≤ Real.log s := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hlogpow : 1 ≤ Real.log x ^ 8 := by
    rw [hlogx]
    have hfour : 1 ≤ 4 * Real.log s := by linarith
    exact pow_le_pow_left₀ (by norm_num) hfour 8
  have hxhalf : 1 ≤ x ^ ((1 : ℝ) - 1 / 2) := by
    rw [hsqrt]
    nlinarith [sq_nonneg (s - 1)]
  have hgrowth : K < x ^ ((1 : ℝ) - 1 / 2) * Real.log x ^ 8 := by
    have hprod : s ^ 2 * Real.log x ^ 8 ≥ s ^ 2 := by
      exact mul_le_mul_of_nonneg_left hlogpow (sq_nonneg s)
    have hss : s ^ 2 ≥ s := by
      nlinarith [sq_nonneg (s - 1)]
    rw [hsqrt] at hgrowth
    nlinarith
  have hcontra : 4 * x ^ ((1 : ℝ) - 1 / 2) * Real.log x ^ 8 ≤ K := by
    have hfrom := hmain
    rw [hQ, hsqrt] at hfrom
    field_simp at hfrom
    nlinarith
  linarith

/-- LEAF: the scalar bookkeeping that turns the block cardinality bound and the removal
count into the logarithmic saving. The product 4 Q'^2 times the count error is at most
K Q' x^theta / log x^(A + 5) for large x. -/
theorem leaf_wu_R2_case1_general_error_algebra
    (θ ε A C B : ℝ) (hε : 0 < ε) (hθ1 : 3 / 5 + ε ≤ θ) (hθ2 : θ ≤ 1)
    (hA : 0 < A) (hC : 0 < C) (hB : 0 < B) :
    ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ Q' : ℝ, 1 ≤ Q' →
      Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B →
      4 * Q' ^ 2 * (C * Real.log x ^ 3 *
          (x ^ θ * ((⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ : ℕ) : ℝ) / x + 1)) ≤
        K * Q' * x ^ θ / Real.log x ^ (A + 5) := by
  sorry

open Classical in
/-- ASSEMBLY: combine the pointwise removal, the character-free count, the block
cardinality bound and the logarithmic bookkeeping to obtain the target estimate. -/
theorem leaf_wu_R2_case1_general_coprime_removal_split : ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → ∀ B : ℝ, 0 < B → ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) → (∀ l : ℕ, x ^ (1 / 2 + ε) < (l : ℝ) → g l = 0) → ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ), (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧ 0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) → ∀ Q' : ℝ, 1 ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B → ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)), ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤ (∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)), ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)), (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n => Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) + K * Q' * x ^ θ / log x ^ (A + 5) := by
  intro θ ε A hε hθ1 hθ2 hA B hB
  obtain ⟨C, hC, HC⟩ := leaf_wu_R2_case1_general_removal_count
  obtain ⟨K, hK, xk, HK⟩ :=
    leaf_wu_R2_case1_general_error_algebra θ ε A C B hε hθ1 hθ2 hA hC hB
  refine ⟨K, hK, max xk (Real.exp 1), ?_⟩
  intro x hx g hg hgs M H Z hMHZ Q' hQ'1 hQQ
  have hxk : xk ≤ x := (le_max_left _ _).trans hx
  have hxe : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxe
  have hx1 : 1 ≤ x := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hx2 : 2 ≤ x := by
    have := Real.add_one_le_exp (1 : ℝ)
    have := Real.exp_one_gt_d9
    linarith
  have hL1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hxe
  have hLpos : 0 < Real.log x := by linarith
  have hLB : 1 ≤ Real.log x ^ B := Real.one_le_rpow hL1 hB.le
  set LL : ℕ := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ with hLL
  have hLLle : (LL : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) :=
    Nat.floor_le (Real.rpow_nonneg hxpos.le _)
  have hLLx : (LL : ℝ) ≤ x := hLLle.trans (by
    calc x ^ ((5 * θ - 3) / 2 - ε) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x := Real.rpow_one x)
  set Blk := (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)) with hBlk
  set Prim : (f : ℕ) → Finset (DirichletCharacter ℂ f) :=
    fun f => (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive)
    with hPrim
  set D0 : ℝ := C * Real.log x ^ 3 * (x ^ θ * (LL : ℝ) / x + 1) with hD0
  have hcount : ∀ f ∈ Blk, ∀ χ ∈ Prim f,
      ‖wuEm g LL (M f χ) χ (Z f χ) (H f χ)‖ ≤
        ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ)),
            (g l : ℂ) * χ (l : ZMod f) *
            ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ + D0 := by
    intro f _ χ _
    obtain ⟨hM1, hMQ, hH0, hHy, hZ1, hZ2⟩ := hMHZ f χ
    have hMx : (M f χ : ℝ) ≤ x := hMQ.trans
      ((div_le_self (Real.rpow_nonneg hxpos.le _) hLB).trans
        (by calc x ^ (θ - 1 / 2) ≤ x ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
              _ = x := Real.rpow_one x))
    have hHx : H f χ ≤ x := hHy.trans (by
      calc x ^ θ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hθ2
        _ = x := Real.rpow_one x)
    have hpt := leaf_wu_R2_case1_general_removal_pointwise g hg LL (M f χ) χ (Z f χ) (H f χ)
    have hraw := HC x hx2 (M f χ) LL hM1 hMx hLLx (Z f χ) (H f χ) hZ1 hZ2 hH0 hHx
    have hmono : H f χ * (LL : ℝ) / x + 1 ≤ x ^ θ * (LL : ℝ) / x + 1 := by
      have : H f χ * (LL : ℝ) / x ≤ x ^ θ * (LL : ℝ) / x := by gcongr
      linarith
    have hC3 : 0 ≤ C * Real.log x ^ 3 := by positivity
    have hD := mul_le_mul_of_nonneg_left hmono hC3
    exact hpt.trans (add_le_add le_rfl (hraw.trans hD))
  have hsum : ∑ f ∈ Blk, ∑ χ ∈ Prim f,
        ‖wuEm g LL (M f χ) χ (Z f χ) (H f χ)‖ ≤
      ∑ f ∈ Blk, ∑ χ ∈ Prim f,
        ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ)),
            (g l : ℂ) * χ (l : ZMod f) *
            ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ +
      (∑ f ∈ Blk, ((Prim f).card : ℝ)) * D0 := by
    calc ∑ f ∈ Blk, ∑ χ ∈ Prim f,
          ‖wuEm g LL (M f χ) χ (Z f χ) (H f χ)‖
        ≤ ∑ f ∈ Blk, ∑ χ ∈ Prim f,
            (‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ)),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ + D0) :=
          Finset.sum_le_sum (fun f hf => Finset.sum_le_sum (fun χ hχ => hcount f hf χ hχ))
      _ = (∑ f ∈ Blk, ∑ χ ∈ Prim f,
            ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ)),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) +
          ∑ f ∈ Blk, ∑ χ ∈ Prim f, D0 := by
          simp_rw [Finset.sum_add_distrib]
      _ = _ := by
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun f _ => ?_)
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard := leaf_wu_R2_case1_general_block_card Q' hQ'1
  have hD0 : 0 ≤ D0 := by positivity
  have herr : (∑ f ∈ Blk, ((Prim f).card : ℝ)) * D0 ≤ K * Q' * x ^ θ / Real.log x ^ (A + 5) :=
    (mul_le_mul_of_nonneg_right hcard hD0).trans (HK x hxk Q' hQ'1 hQQ)
  exact hsum.trans (add_le_add le_rfl herr)

end LeanLab.Cai2002

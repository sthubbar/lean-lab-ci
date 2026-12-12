/-
P0069 pages 3 and 51 to 53. A split of the slack normalization on the AssemblyC165 route.
The nonprincipal part of display 1.8 uses the two terms in the page 53 density.
The principal part and display 1.9 use the same normalizer.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.FourDensityMain517a
import LeanLab.BHP1997.SPLIT_upslack_raw_local_density

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- P0069, page 53 with Audit1624 and U-1624. The coefficient used for b1 in the lab: the raw
page 53 weight times a normalizing factor lam, on J, for Y = x^(11/20+eps) >= 2, and zero
elsewhere. -/
noncomputable def upperNormCoeff (ε : ℝ) (lam : ℝ → ℕ → ℝ) (x : ℝ) (m : ℕ) : ℝ :=
  if 2 ≤ x ^ (11 / 20 + ε) ∧ m ∈ rightInterval ε x then
    lam x m * upperRawWeight ε (x ^ (11 / 20 + ε)) m
  else 0

/-- P0069 page 53. The upper roughness test uses the ceiling of its real cutoff. -/
private theorem upperRough_eq_ceil_indicator {n : ℕ} (hn : n ≠ 0) (w : ℝ) :
    upperRough n w = Task308.roughIndicator n ⌈w⌉₊ := by
  by_cases h : ∀ p ∈ n.primeFactors, w ≤ (p : ℝ)
  · unfold upperRough
    rw [ite_eq_left h]
    symm
    refine (Task308.rough_indicator_support _ _).mpr (fun p hp hpw hpn => ?_)
    exact (not_lt_of_ge (Nat.ceil_le.mpr (h p (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩)))) hpw
  · unfold upperRough
    rw [ite_eq_right h]
    unfold Task308.roughIndicator
    rw [ite_eq_right]
    intro hok
    have h1 : Task308.roughIndicator n ⌈w⌉₊ = 1 := ite_eq_left hok
    apply h
    intro p hp
    obtain ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.ceil_le.mp (le_of_not_gt (fun hpw =>
      (Task308.rough_indicator_support _ _).mp h1 p hpp hpw hpn))

/-- P0069 page 53. The ordered deleted triples with frozen levels. -/
noncomputable def upperDeletedTriples (ε Y : ℝ) (N : ℕ) :
    Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
  ((Finset.Icc 1 N).sigma fun _ => (Finset.Icc 1 N).sigma fun _ => Finset.Icc 1 N).filter
    fun p => p.1.Prime ∧ p.2.1.Prime ∧ p.2.2.Prime ∧
      Y ^ upperC1 ε ≤ (p.2.2 : ℝ) ∧ p.2.2 < p.2.1 ∧ p.2.1 < p.1 ∧
      (p.1 : ℝ) < Y ^ upperC4 ε ∧
      ¬upperPrimeCovered ε (Real.log p.1 / Real.log Y) (Real.log p.2.1 / Real.log Y)
        (Real.log p.2.2 / Real.log Y)

/-- P0069 page 53. Product divisibility is equivalent to the three successive
prime factor tests once the factors are prime and the integer is positive. -/
private theorem mem_primeFactors_div_chain {m p₁ p₂ p₃ : ℕ} (hm : m ≠ 0)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) :
    (p₁ ∈ m.primeFactors ∧ p₂ ∈ (m / p₁).primeFactors ∧ p₃ ∈ (m / p₁ / p₂).primeFactors) ↔
      p₁ * p₂ * p₃ ∣ m := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    have hd₁ := (Nat.mem_primeFactors.mp h₁).2.1
    have hd₁₂ := (Nat.dvd_div_iff_mul_dvd hd₁).mp (Nat.mem_primeFactors.mp h₂).2.1
    rw [Nat.div_div_eq_div_mul] at h₃
    exact (Nat.dvd_div_iff_mul_dvd hd₁₂).mp (Nat.mem_primeFactors.mp h₃).2.1
  · intro hd
    have hd₁₂ := (Nat.dvd_mul_right (p₁ * p₂) p₃).trans hd
    have hd₁ := (Nat.dvd_mul_right p₁ p₂).trans hd₁₂
    have hm₁ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd₁) hp₁.pos
    have hm₁₂ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd₁₂)
      (Nat.mul_pos hp₁.pos hp₂.pos)
    refine ⟨Nat.mem_primeFactors.mpr ⟨hp₁, hd₁, hm⟩,
      Nat.mem_primeFactors.mpr ⟨hp₂, (Nat.dvd_div_iff_mul_dvd hd₁).mpr hd₁₂, hm₁.ne'⟩, ?_⟩
    rw [Nat.div_div_eq_div_mul]
    exact Nat.mem_primeFactors.mpr ⟨hp₃, (Nat.dvd_div_iff_mul_dvd hd₁₂).mpr hd, hm₁₂.ne'⟩

/-- LEAF. Class EASY. P0069 page 53.
After selecting the deleted prime triples, only triples whose product divides the
integer contribute. The remaining factor is tested for roughness at the last prime. -/
theorem upper_deleted_eq_rough_family (ε Y : ℝ) {m N : ℕ} (hm : m ≠ 0)
    (hcut : ∀ p : ℕ, (p : ℝ) < Y ^ upperC4 ε → p ≤ N) :
    upperK ε Y m - upperKept ε Y m =
      ∑ p ∈ upperDeletedTriples ε Y N, if p.1 * p.2.1 * p.2.2 ∣ m then
        Task308.roughIndicator (m / (p.1 * p.2.1 * p.2.2)) p.2.2 else 0 := by
  classical
  let S₁ := m.primeFactors.filter
    (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε)
  let S₂ := fun p₁ => (m / p₁).primeFactors.filter
    (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p₁ : ℝ))
  let S₃ := fun p₁ p₂ => (m / p₁ / p₂).primeFactors.filter
    (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p₂ : ℝ))
  let deleted := fun p : (Σ _ : ℕ, Σ _ : ℕ, ℕ) =>
    ¬upperPrimeCovered ε (Real.log p.1 / Real.log Y) (Real.log p.2.1 / Real.log Y)
      (Real.log p.2.2 / Real.log Y)
  let S := (S₁.sigma fun p₁ => (S₂ p₁).sigma fun p₂ => S₃ p₁ p₂).filter deleted
  have hmem {n p : ℕ} (hp : p ∈ n.primeFactors) (hh : (p : ℝ) < Y ^ upperC4 ε) :
      p ∈ Finset.Icc 1 N :=
    Finset.mem_Icc.mpr ⟨(Nat.mem_primeFactors.mp hp).1.one_lt.le, hcut p hh⟩
  have hS : S = (upperDeletedTriples ε Y N).filter (fun p => p.1 * p.2.1 * p.2.2 ∣ m) := by
    ext x
    rcases x with ⟨p₁, p₂, p₃⟩
    simp only [S, S₁, S₂, S₃, deleted, upperDeletedTriples, Finset.mem_filter, Finset.mem_sigma]
    constructor
    · rintro ⟨⟨⟨hp₁, hlo₁, hhi₁⟩, ⟨hp₂, hlo₂, hhi₂⟩, hp₃, hlo₃, hhi₃⟩, hdel⟩
      have pp₁ := (Nat.mem_primeFactors.mp hp₁).1
      have pp₂ := (Nat.mem_primeFactors.mp hp₂).1
      have pp₃ := (Nat.mem_primeFactors.mp hp₃).1
      exact ⟨⟨⟨hmem hp₁ hhi₁, hmem hp₂ (hhi₂.trans hhi₁), hmem hp₃ (hhi₃.trans (hhi₂.trans hhi₁))⟩, pp₁, pp₂, pp₃,
        hlo₃, by exact_mod_cast hhi₃, by exact_mod_cast hhi₂, hhi₁, hdel⟩,
        (mem_primeFactors_div_chain hm pp₁ pp₂ pp₃).mp ⟨hp₁, hp₂, hp₃⟩⟩
    · rintro ⟨⟨_, pp₁, pp₂, pp₃, hlo₃, hhi₃, hhi₂, hhi₁, hdel⟩, hd⟩
      obtain ⟨hp₁, hp₂, hp₃⟩ := (mem_primeFactors_div_chain hm pp₁ pp₂ pp₃).mpr hd
      have h₃₂ : (p₃ : ℝ) < p₂ := by exact_mod_cast hhi₃
      have h₂₁ : (p₂ : ℝ) < p₁ := by exact_mod_cast hhi₂
      exact ⟨⟨⟨hp₁, hlo₃.trans (h₃₂.trans h₂₁).le, hhi₁⟩,
        ⟨hp₂, hlo₃.trans h₃₂.le, h₂₁⟩, hp₃, hlo₃, h₃₂⟩, hdel⟩
  have heq : upperK ε Y m - upperKept ε Y m =
      ∑ p ∈ S, upperRough (m / p.1 / p.2.1 / p.2.2) p.2.2 := by
    unfold upperK upperKept
    simp only [← Finset.sum_sub_distrib]
    change (∑ p₁ ∈ S₁, ∑ p₂ ∈ S₂ p₁, ∑ p₃ ∈ S₃ p₁ p₂,
      (upperRough (m / p₁ / p₂ / p₃) (p₃ : ℝ) -
        (if upperPrimeCovered ε (Real.log p₁ / Real.log Y) (Real.log p₂ / Real.log Y)
            (Real.log p₃ / Real.log Y) then upperRough (m / p₁ / p₂ / p₃) (p₃ : ℝ) else 0)))
      = _
    change _ = ∑ p ∈ ((S₁.sigma fun p₁ => (S₂ p₁).sigma fun p₂ => S₃ p₁ p₂).filter deleted),
      upperRough (m / p.1 / p.2.1 / p.2.2) p.2.2
    conv_rhs =>
      rw [Finset.sum_filter]
      simp only [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ =>
      Finset.sum_congr rfl fun p₃ _ => ?_
    split_ifs <;> simp_all
  rw [heq, hS, ← Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hd := (Finset.mem_filter.mp hp).2
  have hpdata := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hprod : 0 < p.1 * p.2.1 * p.2.2 := by
    exact Nat.mul_pos (Nat.mul_pos hpdata.1.pos hpdata.2.1.pos) hpdata.2.2.1.pos
  have hdiv := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd) hprod
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.mul_assoc,
    upperRough_eq_ceil_indicator hdiv.ne']
  simp

/-- P0069 page 53. On the deleted region the outer prime product is at most
Y and the roughness cutoff exceeds the twentieth power of 2Y. -/
private theorem upper_deleted_family_bounds {ε Y : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hY : 2 ≤ Y) {p : Σ _ : ℕ, Σ _ : ℕ, ℕ} (hp : p ∈ upperDeletedTriples ε Y ⌊Y⌋₊) :
    1 ≤ p.1 * p.2.1 * p.2.2 ∧ p.1 * p.2.1 * p.2.2 ≤ ⌊Y⌋₊ ∧
      (2 * Y) ^ (1 / 20 : ℝ) ≤ (p.2.2 : ℝ) := by
  obtain ⟨_, hp₁, hp₂, hp₃, hlo, h₃₂, h₂₁, hhi, _⟩ := Finset.mem_filter.mp hp
  have h₂₁' : (p.2.1 : ℝ) ≤ p.1 := by exact_mod_cast h₂₁.le
  have h₃₂' : (p.2.2 : ℝ) ≤ p.2.1 := by exact_mod_cast h₃₂.le
  have hc : 3 * upperC4 ε ≤ 1 := by unfold upperC4; linarith
  have hc' : (1 / 10 : ℝ) ≤ upperC1 ε := by unfold upperC1; linarith
  refine ⟨Nat.mul_pos (Nat.mul_pos hp₁.pos hp₂.pos) hp₃.pos, Nat.le_floor ?_, ?_⟩
  · push_cast
    calc (p.1 : ℝ) * p.2.1 * p.2.2 ≤ Y ^ upperC4 ε * Y ^ upperC4 ε * Y ^ upperC4 ε := by
          exact mul_le_mul
            (mul_le_mul hhi.le (h₂₁'.trans hhi.le) (Nat.cast_nonneg _) (by positivity))
            (h₃₂'.trans (h₂₁'.trans hhi.le)) (Nat.cast_nonneg _) (by positivity)
      _ = (Y ^ upperC4 ε) ^ 3 := by ring
      _ = Y ^ (3 * upperC4 ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ Y)]
        push_cast
        ring_nf
      _ ≤ Y := by
        conv_rhs => rw [← Real.rpow_one Y]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) hc
  · calc (2 * Y) ^ (1 / 20 : ℝ) ≤ (Y ^ (2 : ℝ)) ^ (1 / 20 : ℝ) := by
          rw [Real.rpow_two]
          exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
      _ = Y ^ (1 / 10 : ℝ) := by rw [← Real.rpow_mul (by linarith : 0 ≤ Y)]; norm_num
      _ ≤ Y ^ upperC1 ε := Real.rpow_le_rpow_of_exponent_le (by linarith) hc'
      _ ≤ (p.2.2 : ℝ) := hlo

/-- P0069 page 53. The reciprocal product weights of the deleted triples
are bounded by the cube of the harmonic sum. -/
private theorem upper_deleted_reciprocal_sum (ε Y : ℝ) (N : ℕ) :
    ∑ p ∈ upperDeletedTriples ε Y N, (1 : ℝ) / ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ) ≤
      (1 + Real.log (N : ℝ)) ^ 3 := by
  unfold upperDeletedTriples
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => by positivity)).trans ?_
  simp only [Finset.sum_sigma]
  push_cast
  exact LowerShortC165.four_triple_reciprocal N

/-- LEAF. Class MEDIUM. P0069 pages 3 and 53, displays 1.8 and the b1 identity.
The raw upper weight saves every log power in prefix sums twisted by
a nonprincipal character of logarithmically bounded modulus. -/
theorem upper_raw_nonprincipal_prefix {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℂ) * χ (m : ZMod q)‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨K, hK, hfamily⟩ :=
    Rough514.rough_family_character_sum (c := 1 / 20) (by norm_num) (A + 3) (by linarith)
  let C := max 4 (max (K ^ 2) (max (Real.exp ((2 : ℝ) ^ (A + 1))) (32 * K * (2 : ℝ) ^ A)))
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro x hx q hq hqlog χ hχ t ht
  have hx4 : 4 ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := by linarith
  have hKx : K ^ 2 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hexp : Real.exp ((2 : ℝ) ^ (A + 1)) ≤ x :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have hC : 32 * K * (2 : ℝ) ^ A ≤ C :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  set Y := x ^ (11 / 20 + ε)
  set L := Real.log (2 * Y)
  have hY : 2 ≤ Y := Decomp514a.shortY_ge_of_sq_le hε hx1 (by linarith)
  have hYpos : 0 < Y := by linarith
  have hKY : K ≤ Y := Decomp514a.shortY_ge_of_sq_le hε hx1 hKx
  have hlogx : (2 : ℝ) ^ (A + 1) ≤ Real.log x :=
    (Real.le_log_iff_exp_le (by linarith)).mpr hexp
  have hlogx1 : 1 ≤ Real.log x :=
    (Real.one_le_rpow (by norm_num) (by linarith)).trans hlogx
  obtain ⟨hLlo, hLhi⟩ := Decomp514a.log_scale_bounds hε hε8 (by linarith) hlogx1
  obtain ⟨hqpow, _, hL1⟩ := Decomp514a.log_power_transfer hA hlogx hLlo hLhi
  have hqL : (q : ℝ) ≤ L ^ (A + 3) := hqlog.trans
    (hqpow.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)))
  have hL0 : 0 < L := by linarith
  have hlogx0 : 0 < Real.log x := by linarith
  have hLA : L ^ (-A) ≤ (2 : ℝ) ^ A * Real.log x ^ (-A) := by
    calc L ^ (-A) ≤ (Real.log x / 2) ^ (-A) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hLlo (by linarith)
      _ = Real.log x ^ (-A) / (2 : ℝ) ^ (-A) := Real.div_rpow hlogx0.le (by norm_num) _
      _ = _ := by rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]; ring
  have hbudget : (2 * L) ^ 3 * L ^ (-(A + 3)) ≤ 8 * ((2 : ℝ) ^ A * Real.log x ^ (-A)) := by
    calc (2 * L) ^ 3 * L ^ (-(A + 3)) = 8 * L ^ (-A) := by
          rw [mul_pow, ← Real.rpow_natCast L 3, mul_assoc, ← Real.rpow_add hL0]
          norm_num [show (3 : ℝ) + -(A + 3) = -A by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left hLA (by norm_num)
  by_cases ht0 : 0 ≤ t
  · rw [Decomp514a.rightInterval_filter_eq ε x t ht0]
    set J := ⌊Y⌋₊
    set U := min ⌊2 * Y⌋₊ ⌊t⌋₊
    have hU : (U : ℝ) ≤ 2 * Y :=
      (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by positivity))
    have hJ1 : 1 ≤ J := Nat.le_floor (by norm_num; linarith)
    have hJY : (J : ℝ) ≤ Y := Nat.floor_le hYpos.le
    have hJ0 : 0 < (J : ℝ) := by exact_mod_cast hJ1
    have hJlog : Real.log (J : ℝ) ≤ L :=
      Real.log_le_log hJ0 (by linarith)
    have hHarm : (1 + Real.log (J : ℝ)) ^ 3 ≤ (2 * L) ^ 3 :=
      pow_le_pow_left₀ (by linarith [Real.log_nonneg (by exact_mod_cast hJ1 : (1 : ℝ) ≤ J)])
        (by linarith) 3
    have hbasecut : (2 * Y) ^ (1 / 20 : ℝ) ≤ (⌈Y ^ upperC4 ε⌉₊ : ℝ) := by
      have hcut : (1 / 10 : ℝ) ≤ upperC4 ε := by unfold upperC4; linarith
      calc (2 * Y) ^ (1 / 20 : ℝ) ≤ (Y ^ (2 : ℝ)) ^ (1 / 20 : ℝ) := by
            rw [Real.rpow_two]
            exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
        _ = Y ^ (1 / 10 : ℝ) := by
          rw [← Real.rpow_mul hYpos.le]
          norm_num
        _ ≤ Y ^ upperC4 ε := Real.rpow_le_rpow_of_exponent_le (by linarith) hcut
        _ ≤ _ := Nat.le_ceil _
    let M := (2 * L) ^ 3
    have hM1 : 1 ≤ M := one_le_pow₀ (by linarith : (1 : ℝ) ≤ 2 * L)
    have hbase := hfamily (2 * Y) (by linarith) q hq hqL χ hχ
      ({()} : Finset Unit) (fun _ => 1) (fun _ => ⌈Y ^ upperC4 ε⌉₊) J U M
      (fun _ _ => ⟨le_rfl, hJ1, hbasecut⟩) hU (by simpa using hM1)
    simp only [Finset.sum_singleton, one_dvd, ↓reduceIte, Nat.div_one] at hbase
    have hdel := hfamily (2 * Y) (by linarith) q hq hqL χ hχ
      (upperDeletedTriples ε Y J) (fun p => p.1 * p.2.1 * p.2.2) (fun p => p.2.2) J U M
      (fun _ hp => upper_deleted_family_bounds hε hε8 hY hp) hU
      ((upper_deleted_reciprocal_sum ε Y J).trans hHarm)
    have hsplit : ∑ m ∈ Finset.Ioc J U,
        (upperRawWeight ε Y m : ℂ) * χ (m : ZMod q) =
      (∑ m ∈ Finset.Ioc J U, (Task308.roughIndicator m ⌈Y ^ upperC4 ε⌉₊ : ℂ) * χ (m : ZMod q)) +
      (∑ m ∈ Finset.Ioc J U, ((∑ p ∈ upperDeletedTriples ε Y J,
        if p.1 * p.2.1 * p.2.2 ∣ m then
          Task308.roughIndicator (m / (p.1 * p.2.1 * p.2.2)) p.2.2 else 0 : ℝ) : ℂ) *
          χ (m : ZMod q)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm0 : m ≠ 0 := by have := (Finset.mem_Ioc.mp hm).1; omega
      rw [show upperRawWeight ε Y m = upperRough m (Y ^ upperC4 ε) +
          (upperK ε Y m - upperKept ε Y m) by
        rw [upper_rough_four_term ε (by linarith)]
        unfold upperRawWeight
        ring]
      rw [upperRough_eq_ceil_indicator hm0]
      rw [upper_deleted_eq_rough_family ε Y hm0 (N := J)]
      · push_cast
        ring
      · intro p hp
        apply Nat.le_floor
        have hc₄ : upperC4 ε ≤ 1 := by unfold upperC4; linarith
        have hc : Y ^ upperC4 ε ≤ Y := by
          conv_rhs => rw [← Real.rpow_one Y]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) hc₄
        exact hp.le.trans hc
    rw [hsplit]
    refine (norm_add_le _ _).trans ((add_le_add hbase hdel).trans ?_)
    have hscale : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlogx0.le _
    calc K * M * (U : ℝ) * L ^ (-(A + 3)) + K * M * (U : ℝ) * L ^ (-(A + 3))
        = (2 * K * U) * (M * L ^ (-(A + 3))) := by ring
      _ ≤ (2 * K * (2 * Y)) * (8 * ((2 : ℝ) ^ A * Real.log x ^ (-A))) := by
        exact mul_le_mul (by gcongr) hbudget (by positivity) (by positivity)
      _ = (32 * K * (2 : ℝ) ^ A) * Y * Real.log x ^ (-A) := by ring
      _ ≤ C * Y * Real.log x ^ (-A) := by gcongr
  · have hempty : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro m hm
      linarith [(Finset.mem_filter.mp hm).2, Nat.cast_nonneg (α := ℝ) m]
    rw [hempty, Finset.sum_empty, norm_zero]
    positivity

/-- P0069 pages 3 and 51, partial summation inside J. If the normalizer
has increments bounded by H over Y, its total variation costs at most 2H. -/
private theorem upper_slack_weighted_prefix {ε x B H R : ℝ}
    (hY : 2 ≤ x ^ (11 / 20 + ε)) (hB : 0 ≤ B) (hH : 0 ≤ H) (hR : 0 ≤ R)
    (f : ℕ → ℝ) (a : ℕ → ℂ)
    (hf : ∀ m ∈ rightInterval ε x, |f m| ≤ B)
    (hΔ : ∀ i ∈ rightInterval ε x, i + 1 ∈ rightInterval ε x →
      |f (i + 1) - f i| ≤ H / x ^ (11 / 20 + ε))
    (ha : ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t), a m‖ ≤ R)
    (t : ℝ) (ht : t ≤ 2 * x ^ (11 / 20 + ε)) :
    ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t), (f m : ℂ) * a m‖ ≤
      (B + 2 * H) * R := by
  set Y := x ^ (11 / 20 + ε)
  have hnonneg : 0 ≤ (B + 2 * H) * R := by positivity
  by_cases ht0 : 0 ≤ t
  · have hfilter := Decomp514a.rightInterval_filter_eq ε x t ht0
    set L := ⌊Y⌋₊
    set U := min ⌊2 * Y⌋₊ ⌊t⌋₊
    change _ = Finset.Ioc L U at hfilter
    rw [hfilter]
    by_cases hLU : L < U
    · have hUtop : U ≤ ⌊2 * Y⌋₊ := min_le_left _ _
      have hU : (U : ℝ) ≤ 2 * Y :=
        (Nat.cast_le.mpr hUtop).trans (Nat.floor_le (by positivity))
      have hJ {m : ℕ} (hm₁ : L < m) (hm₂ : m ≤ U) : m ∈ rightInterval ε x :=
        Finset.mem_Ioc.mpr ⟨hm₁, hm₂.trans hUtop⟩
      have hprefix : ∀ i ∈ Finset.Ico (L + 1) U,
          ‖∑ m ∈ (Finset.Ioc L U).filter (fun m => m ≤ i), a m‖ ≤ R := by
        intro i hi
        have hiU := (Finset.mem_Ico.mp hi).2.le
        have hiTop : (i : ℝ) ≤ 2 * Y := (Nat.cast_le.mpr hiU).trans hU
        have heq : (Finset.Ioc L U).filter (fun m => m ≤ i) =
            (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ (i : ℝ)) := by
          ext m
          simp only [rightInterval, Finset.mem_filter, Finset.mem_Ioc, Nat.cast_le]
          exact ⟨fun h => ⟨⟨h.1.1, h.1.2.trans hUtop⟩, h.2⟩,
            fun h => ⟨⟨h.1.1, h.2.trans hiU⟩, h.2⟩⟩
        rw [heq]
        exact ha i hiTop
      have hfull := ha t ht
      rw [hfilter] at hfull
      have hAbel := Decomp514Abel.weighted_sum_norm_le (Finset.Ioc L U)
        (L := L + 1) (U := U)
        (fun m hm => ⟨(Finset.mem_Ioc.mp hm).1, (Finset.mem_Ioc.mp hm).2⟩)
        (fun m => (f m : ℂ)) a hfull hprefix
      have hvar : ∑ i ∈ Finset.Ico (L + 1) U, ‖(f (i + 1) : ℂ) - f i‖ ≤ 2 * H := by
        calc ∑ i ∈ Finset.Ico (L + 1) U, ‖(f (i + 1) : ℂ) - f i‖
            ≤ ∑ _i ∈ Finset.Ico (L + 1) U, H / Y := by
              refine Finset.sum_le_sum fun i hi => ?_
              obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
              rw [← Complex.ofReal_sub, Complex.norm_real]
              exact hΔ i (hJ hi₁ hi₂.le) (hJ (by omega) (by omega))
          _ = ((U - (L + 1) : ℕ) : ℝ) * (H / Y) := by simp [Nat.card_Ico]
          _ ≤ (2 * Y) * (H / Y) := by
            exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans hU)
              (by positivity)
          _ = 2 * H := by field_simp
      have hEnd : ‖(f U : ℂ)‖ ≤ B := by rw [Complex.norm_real]; exact hf U (hJ hLU le_rfl)
      exact hAbel.trans (mul_le_mul_of_nonneg_right (add_le_add hEnd hvar) hR)
    · rw [Finset.Ioc_eq_empty_of_le (le_of_not_gt hLU), Finset.sum_empty, norm_zero]
      exact hnonneg
  · have he : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro m hm
      linarith [(Finset.mem_filter.mp hm).2, Nat.cast_nonneg (α := ℝ) m]
    rwa [he, Finset.sum_empty, norm_zero]

/-- P0069 pages 3 and 53, lab normalization. A positive profile bounded below
gives a uniformly bounded reciprocal. -/
private theorem upper_slack_factor_bound {v c d : ℝ} (hc : 0 < c) (hd : c ≤ d) :
    |v / d| ≤ |v| / c := by
  rw [abs_div, abs_of_pos (hc.trans_le hd)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hc hd

/-- P0069 pages 3 and 53, lab normalization. A scaling profile with a lower
bound c and increments at most K over Y has reciprocal increments at most
the absolute target density times K over c squared Y. -/
private theorem upper_slack_factor_diff {v c d e S : ℝ} (hc : 0 < c)
    (hd : c ≤ d) (he : c ≤ e) (hS : 0 ≤ S) (hde : |d - e| ≤ S) :
    |v / d - v / e| ≤ (|v| / c ^ 2) * S := by
  have hd0 := hc.trans_le hd
  have he0 := hc.trans_le he
  have hprod : c ^ 2 ≤ d * e := by
    rw [pow_two]
    exact mul_le_mul hd he hc.le hd0.le
  rw [div_sub_div _ _ hd0.ne' he0.ne', abs_div,
    abs_of_pos (mul_pos hd0 he0), show v * e - d * v = v * (e - d) by ring,
    abs_mul, abs_sub_comm e d]
  calc |v| * |d - e| / (d * e) ≤ |v| * S / (d * e) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hde (abs_nonneg _)) (by positivity)
    _ ≤ |v| * S / c ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hprod
    _ = _ := by ring

/-- P0069 pages 3 and 53. Partial summation against the reciprocal of a
positive regular profile preserves a uniform prefix bound. -/
private theorem upper_slack_profile_weighted_prefix {ε x c K R : ℝ}
    (hY : 2 ≤ x ^ (11 / 20 + ε)) (hc : 0 < c) (v : ℝ) {D : ℕ → ℝ}
    (hD : ∀ m, c ≤ D m)
    (hLip : ∀ m ∈ rightInterval ε x, ∀ n ∈ rightInterval ε x,
      |D m - D n| ≤ K * |(m : ℝ) - n| / x ^ (11 / 20 + ε))
    (a : ℕ → ℂ) (hR : 0 ≤ R)
    (ha : ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t), a m‖ ≤ R)
    (t : ℝ) (ht : t ≤ 2 * x ^ (11 / 20 + ε)) :
    ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t), (↑(v / D m) : ℂ) * a m‖ ≤
      (|v| / c + 2 * (|v| / c ^ 2 * |K|)) * R := by
  set Y := x ^ (11 / 20 + ε)
  have hY0 : 0 < Y := by linarith
  let H := |v| / c ^ 2 * |K|
  refine upper_slack_weighted_prefix hY (by positivity) (show 0 ≤ H by dsimp [H]; positivity)
    hR (fun m => v / D m) a (fun m _ => upper_slack_factor_bound hc (hD m)) ?_ ha t ht
  intro i hi hi'
  have hd := hLip (i + 1) hi' i hi
  have hinc : |((i + 1 : ℕ) : ℝ) - i| = 1 := by push_cast; ring_nf; norm_num
  rw [hinc, mul_one] at hd
  have hle : |D (i + 1) - D i| ≤ |K| / Y :=
    hd.trans (div_le_div_of_nonneg_right (le_abs_self K) hY0.le)
  calc _ ≤ (|v| / c ^ 2) * (|K| / Y) :=
        upper_slack_factor_diff hc (hD (i + 1)) (hD i) (by positivity) hle
    _ = _ := by dsimp [H]; ring

/-- LEAF. Class EASY. P0069 pages 3 and 53, display 1.8.
The reciprocal profile preserves the nonprincipal prefix bound without
requiring the principal density asymptotic. -/
theorem upper_slack_nonprincipal_prefix_of_profile
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q))‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨C₀, hC₀, hraw⟩ := upper_raw_nonprincipal_prefix hε hε8 A hA
  let M := |v| / c + 2 * (|v| / c ^ 2 * |K|)
  let C := max (max 4 C₀) (M * C₀)
  refine ⟨C, fun x hx q hq hqA χ hχ t ht => ?_⟩
  have hx4 : 4 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hx0 : C₀ ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  set Y := x ^ (11 / 20 + ε)
  have hY : 2 ≤ Y := Decomp514a.shortY_ge_of_sq_le hε (by linarith) (by linarith)
  have hxlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  let a := fun m : ℕ => (upperRawWeight ε Y m : ℂ) * χ (m : ZMod q)
  have hterm : ∀ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
      (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q) =
        (↑(v / D x m) : ℂ) * a m := by
    intro m hm
    unfold upperNormCoeff
    rw [ite_eq_left ⟨hY, (Finset.mem_filter.mp hm).1⟩]
    push_cast
    exact mul_assoc _ _ _
  rw [Finset.sum_congr rfl hterm]
  have hR : 0 ≤ C₀ * Y * Real.log x ^ (-A) := by positivity
  calc _ ≤ M * (C₀ * Y * Real.log x ^ (-A)) :=
        upper_slack_profile_weighted_prefix hY hc v (hDc x) (hDLip x) a hR
          (hraw x hx0 q hq hqA χ hχ) t ht
    _ = (M * C₀) * Y * Real.log x ^ (-A) := by ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

/-- P0069 page 53. On the support of b1, every prime factor is at least
the lower sieve level. The deleted tuples have three large prime factors
and a cofactor rough at the last prime. -/
private theorem upper_raw_coprime {ε Y : ℝ} (hε : 0 < ε) (hY : 2 ≤ Y) {m q : ℕ}
    (hm : m ≠ 0) (hq : 1 ≤ q) (hqY : (q : ℝ) < Y ^ upperC1 ε)
    (hraw : upperRawWeight ε Y m ≠ 0) : m.Coprime q := by
  apply Nat.coprime_of_dvd
  intro p hp hpm hpq
  have hpY : (p : ℝ) < Y ^ upperC1 ε :=
    (Nat.cast_le.mpr (Nat.le_of_dvd hq hpq)).trans_lt hqY
  have hc : Y ^ upperC1 ε ≤ Y ^ upperC4 ε := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    unfold upperC1 upperC4
    norm_num
  have hb : upperRough m (Y ^ upperC4 ε) = 0 := by
    unfold upperRough
    rw [ite_eq_right]
    exact fun h => (not_le.mpr (hpY.trans_le hc)) (h p (Nat.mem_primeFactors.mpr ⟨hp, hpm, hm⟩))
  have hcut : ∀ n : ℕ, (n : ℝ) < Y ^ upperC4 ε → n ≤ ⌊Y⌋₊ := by
    intro n hn
    apply Nat.le_floor
    have h : Y ^ upperC4 ε ≤ Y := by
      conv_rhs => rw [← Real.rpow_one Y]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold upperC4; linarith)
    exact hn.le.trans h
  have hdel : upperK ε Y m - upperKept ε Y m = 0 := by
    rw [upper_deleted_eq_rough_family ε Y hm hcut]
    refine Finset.sum_eq_zero fun i hi => ?_
    split_ifs with hd <;> try rfl
    obtain ⟨_, hp₁, hp₂, hp₃, hlow, h₃₂, h₂₁, _, _⟩ := Finset.mem_filter.mp hi
    have h₃₂' : (i.2.2 : ℝ) ≤ i.2.1 := by exact_mod_cast h₃₂.le
    have h₂₁' : (i.2.1 : ℝ) ≤ i.1 := by exact_mod_cast h₂₁.le
    have hp₃Y := hpY.trans_le hlow
    have hnd₁ : ¬p ∣ i.1 := by
      intro hdvd
      have he := (Nat.prime_dvd_prime_iff_eq hp hp₁).mp hdvd
      exact (ne_of_lt (hp₃Y.trans_le (h₃₂'.trans h₂₁'))) (by exact_mod_cast he)
    have hnd₂ : ¬p ∣ i.2.1 := by
      intro hdvd
      have he := (Nat.prime_dvd_prime_iff_eq hp hp₂).mp hdvd
      exact (ne_of_lt (hp₃Y.trans_le h₃₂')) (by exact_mod_cast he)
    have hnd₃ : ¬p ∣ i.2.2 := by
      intro hdvd
      have he := (Nat.prime_dvd_prime_iff_eq hp hp₃).mp hdvd
      exact (ne_of_lt hp₃Y) (by exact_mod_cast he)
    have hnd : ¬p ∣ i.1 * i.2.1 * i.2.2 := by simp [hp.dvd_mul, hnd₁, hnd₂, hnd₃]
    set d := i.1 * i.2.1 * i.2.2
    have hdp : 0 < d := Nat.mul_pos (Nat.mul_pos hp₁.pos hp₂.pos) hp₃.pos
    have hn : m / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd) hdp).ne'
    have hdp' : p ∣ m / d := by
      have hh : p ∣ d * (m / d) := by rwa [Nat.mul_div_cancel' hd]
      exact (hp.dvd_mul.mp hh).resolve_left hnd
    have hp' : p ∈ (m / d).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdp', hn⟩
    have he : upperRough (m / d) (i.2.2 : ℝ) = 0 := by
      unfold upperRough
      rw [ite_eq_right]
      exact fun h => (not_le.mpr hp₃Y) (h p hp')
    simpa only [upperRough_eq_ceil_indicator hn, Nat.ceil_natCast] using he
  apply hraw
  have he : upperRawWeight ε Y m = upperRough m (Y ^ upperC4 ε) + (upperK ε Y m - upperKept ε Y m) := by
    rw [upper_rough_four_term ε (by linarith)]
    unfold upperRawWeight
    ring
  rw [he, hb, hdel, add_zero]

/-- P0069 page 3 with page 53. For large x each fixed log power of x lies
below the lower sieve level on J. -/
private theorem upper_rough_level_eventually {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (A : ℝ) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → Real.log x ^ A < (x ^ (11 / 20 + ε)) ^ upperC1 ε := by
  have hc : 0 < upperC1 ε := by unfold upperC1; linarith
  have hb : 0 < (11 / 20 + ε) * upperC1 ε := mul_pos (by linarith) hc
  have h := (isLittleO_log_rpow_rpow_atTop A hb).bound (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp h
  refine ⟨max X 2, fun x hx => ?_⟩
  have hx2 : 2 ≤ x := (le_max_right _ _).trans hx
  have h1 := hX x ((le_max_left _ _).trans hx)
  rw [← Real.rpow_mul (by linarith : 0 ≤ x)]
  have hpos : 0 < x ^ ((11 / 20 + ε) * upperC1 ε) :=
    Real.rpow_pos_of_pos (by linarith) _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos] at h1
  exact (le_abs_self _).trans_lt (h1.trans_lt (by linarith))

/-- LEAF. Class MEDIUM. P0069 pages 3 and 51 to 53, display 1.8.
A positive regular density profile with the centered raw principal prefix
estimate gives short distribution after division by the profile.
The nonprincipal prefix uses the proved rough family estimate. -/
theorem upper_slack_short_distribution_of_profile {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ} (hc : 0 < c) (hD : ∀ x m, c ≤ D x m)
    (hLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ n ∈ rightInterval ε x,
      |D x m - D x n| ≤ K * |(m : ℝ) - n| / x ^ (11 / 20 + ε))
    (hmain : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    Task308.ShortDistribution ε v (upperNormCoeff ε (fun x m => v / D x m)) := by
  intro A hA
  obtain ⟨X, hX⟩ := upper_rough_level_eventually hε hε8 A
  obtain ⟨C₁, hC₁⟩ := hmain A hA
  obtain ⟨C₂, _, hC₂⟩ := upper_raw_nonprincipal_prefix hε hε8 A hA
  let B := |v| / c
  let H := |v| / c ^ 2 * |K|
  let R₀ := max 1 (max C₁ C₂)
  let C := max (max 4 X) (max R₀ ((B + 2 * H) * R₀))
  refine ⟨C, ?_⟩
  intro x hx q hq hqA χ t ht
  have hx4 : 4 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hXx : X ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hR₀x : R₀ ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hC₁R : C₁ ≤ R₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hC₂R : C₂ ≤ R₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hCR : (B + 2 * H) * R₀ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  set Y := x ^ (11 / 20 + ε)
  have hY : 2 ≤ Y := Decomp514a.shortY_ge_of_sq_le hε (by linarith) (by linarith)
  have hY0 : 0 < Y := by linarith
  have hqY := hqA.trans_lt (hX x hXx)
  have hYlog : Real.log Y ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hxlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  let f := fun m => v / D x m
  let a := fun m : ℕ =>
    (upperRawWeight ε Y m : ℂ) * χ (m : ZMod q) -
      Thm2.delta χ * (D x m : ℂ) / Real.log Y
  have hba : ∀ t' : ℝ, t' ≤ 2 * Y →
      ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t'), a m‖ ≤
        R₀ * Y * Real.log x ^ (-A) := by
    intro t' ht'
    by_cases hχ : χ = 1
    · subst χ
      have he : ∀ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t'),
          a m = ((upperRawWeight ε Y m - D x m / Real.log Y : ℝ) : ℂ) := by
        intro m hm
        have hm0 : m ≠ 0 := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1; omega
        dsimp [a]
        simp only [Thm2.delta, ↓reduceIte, one_mul, Complex.ofReal_sub, Complex.ofReal_div]
        by_cases hr : upperRawWeight ε Y m = 0
        · simp [hr]
        · have h1 := upper_raw_coprime hε hY hm0 hq hqY hr
          rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime m q).mpr h1), mul_one]
      rw [Finset.sum_congr rfl he, ← Complex.ofReal_sum, Complex.norm_real]
      exact (hC₁ x (hC₁R.trans hR₀x) t' ht').trans (by gcongr)
    · have hd : Thm2.delta χ = 0 := by simp [Thm2.delta, hχ]
      simp only [a, hd, zero_mul, zero_div, sub_zero]
      exact (hC₂ x (hC₂R.trans hR₀x) q hq hqA χ hχ t' ht').trans (by gcongr)
  have hmul : ∀ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
      (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q) -
        Thm2.delta χ * (v : ℂ) / Real.log Y = (f m : ℂ) * a m := by
    intro m hm
    have hD0 : D x m ≠ 0 := (hc.trans_le (hD x m)).ne'
    have hDc : (D x m : ℂ) ≠ 0 := by exact_mod_cast hD0
    have hLc : (Real.log Y : ℂ) ≠ 0 := by exact_mod_cast hYlog
    unfold upperNormCoeff
    rw [ite_eq_left ⟨hY, (Finset.mem_filter.mp hm).1⟩]
    change ((v / D x m * upperRawWeight ε Y m : ℝ) : ℂ) * χ (m : ZMod q) -
      Thm2.delta χ * (v : ℂ) / Real.log Y = (f m : ℂ) * a m
    dsimp [f, a]
    push_cast
    field_simp [hDc, hLc]
  rw [Finset.sum_congr rfl hmul]
  have hR : 0 ≤ R₀ * Y * Real.log x ^ (-A) := by dsimp [R₀]; positivity
  calc _ ≤ (B + 2 * H) * (R₀ * Y * Real.log x ^ (-A)) :=
        upper_slack_profile_weighted_prefix hY hc v (hD x) (hLip x) a hR hba t ht
    _ = ((B + 2 * H) * R₀) * Y * Real.log x ^ (-A) := by ring
    _ ≤ _ := by gcongr

/-- LEAF. Class MEDIUM. P0069 pages 43 to 53, Lemmas 29, 33 and 34, and displays
5.18 to 5.23. For the coefficient recentered by the positive local profile,
the moving window satisfies display 1.9 at moduli up to Q.
CONDITIONAL on the paper inputs Theorem 4 and Lemma 9. -/
theorem upper_slack_window_of_profile
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ} (hc : 0 < c) (hD : ∀ x m, c ≤ D x m)
    (hLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ n ∈ rightInterval ε x,
      |D x m - D x n| ≤ K * |(m : ℝ) - n| / x ^ (11 / 20 + ε))
    (hmain : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    Task308.ShortMeanSquare ε v (upperNormCoeff ε (fun x m => v / D x m)) := by
  sorry

/-- LEAF. Class EASY. P0069 page 53, with the lab density slack.
If the profile eventually lies below the target density, the normalizer
is eventually at least one at each integer of J. -/
theorem upper_slack_factor_exists {ε v c : ℝ} {D : ℝ → ℕ → ℝ}
    (hc : 0 < c) (hD : ∀ x m, c ≤ D x m)
    (hle : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, D x m ≤ v) :
    (∀ x m, |v / D x m| ≤ |v| / c) ∧
      ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, 1 ≤ v / D x m := by
  obtain ⟨X, hX⟩ := hle
  refine ⟨fun x m => upper_slack_factor_bound hc (hD x m), X, fun x hx m hm => ?_⟩
  exact (le_div_iff₀ (hc.trans_le (hD x m))).mpr (by simpa using hX x hx m hm)

/-- P0069 page 53 with displays 1.8 and 1.9. The two estimates use the
same local profile and the same normalization. -/
theorem upper_slack_conditions_of_profile
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (lam : ℝ → ℕ → ℝ) (Λ : ℝ),
      (∀ x m, |lam x m| ≤ Λ) ∧
      (∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, 1 ≤ lam x m) ∧
      Task308.ShortDistribution ε
        (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε + δ) (upperNormCoeff ε lam) ∧
      Task308.ShortMeanSquare ε
        (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε + δ) (upperNormCoeff ε lam) := by
  obtain ⟨D, c, K, hc, hD, hLip, hconv, hmain⟩ :=
    upslack_raw_local_density_of_leaves h4 h9 hω hz hε hε8
  let v := ω (1 / upperC4 ε) / upperC4 ε + upperDeletedIntegral ω ε + δ
  obtain ⟨hb, hlo⟩ := upper_slack_factor_exists (v := v) hc hD (hconv δ hδ)
  exact ⟨fun x m => v / D x m, |v| / c, hb, hlo,
    upper_slack_short_distribution_of_profile hε hε8 v hc hD hLip hmain,
    upper_slack_window_of_profile h4 h9 hε hε8 v hc hD hLip hmain⟩

end LeanLab.BHP1997.DecompC165d

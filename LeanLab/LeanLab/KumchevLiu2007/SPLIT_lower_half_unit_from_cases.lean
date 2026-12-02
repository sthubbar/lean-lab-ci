/-
Kumchev and Liu 2007, arXiv 0801.0130.
The dyadic assembly follows the earlier Lemma34UnitWired1122 proof.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Lemma34MoebiusOpen
import LeanLab.KumchevLiu2007.SPLIT_lower_half_case_one
import LeanLab.KumchevLiu2007.SPLIT_lower_half_type_two
import LeanLab.KumchevLiu2007.SPLIT_lower_half_case_three_cuts

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Complex MeasureTheory Task556a Eq33RouteD
open scoped BigOperators Topology Classical

/-- Parameter step of P0088 page 11: for x at least 3 there is J at most 3 log x
with x below 2^J, the number of dyadic ranges of d. -/
private theorem lower_half_dyadic_count {x : ℝ} (hx : 3 ≤ x) :
    ∃ J : ℕ, x < (2 : ℝ) ^ J ∧ (J : ℝ) ≤ 3 * Real.log x := by
  have hX1 : 1 < x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  refine ⟨⌊Real.logb 2 x⌋₊ + 1, ?_, ?_⟩
  · have h1 : Real.logb 2 x < ((⌊Real.logb 2 x⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one _
    have h2 := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h1
    rwa [Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_natCast] at h2
  · push_cast
    have hlb : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hX1.le
    have h1 : (⌊Real.logb 2 x⌋₊ : ℝ) ≤ Real.logb 2 x := Nat.floor_le hlb
    have h2 : Real.logb 2 x ≤ 2 * Real.log x := by
      rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
      nlinarith [Real.log_two_gt_d9]
    linarith

/-- P0088 page 11: every divisor d of an n in the sum is positive and below 2^J
when x is below 2^J, since n is at most the square root of 3x, at most x. -/
private theorem lower_half_divisor_lt_pow {x : ℝ} (hx : 3 ≤ x) {J n d : ℕ} (hJ : x < (2 : ℝ) ^ J)
    (hn : n < ⌊Real.sqrt (3 * x)⌋₊ + 1) (hd : d ∈ n.divisors) :
    d ≠ 0 ∧ d < 2 ^ J := by
  have hdn : d ≤ n := Nat.divisor_le hd
  refine ⟨(Nat.pos_of_mem_divisors hd).ne', ?_⟩
  have h1 : (n : ℝ) ≤ Real.sqrt (3 * x) :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ hn)).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have h2 : Real.sqrt (3 * x) ≤ x := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have h3 : (d : ℝ) < (2 : ℝ) ^ J :=
    lt_of_le_of_lt ((Nat.cast_le.mpr hdn).trans (h1.trans h2)) hJ
  exact_mod_cast h3

/-- Page 11 of P0088. The Moebius terms outside the squarefree support vanish. -/
private theorem lower_half_moebius_rough (z : ℝ) {n : ℕ} (hn : 0 < n) :
    roughWeight z n = ∑ d ∈ n.divisors.filter
        (fun d : ℕ => Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z),
      ((ArithmeticFunction.moebius d : ℤ) : ℂ) := by
  rw [roughWeight_eq_moebius_sum z n hn]
  refine (Finset.sum_subset ?_ ?_).symm
  · intro d hd
    obtain ⟨hdiv, -, hp⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨hdiv, hp⟩
  · intro d hd hdn
    obtain ⟨hdiv, hp⟩ := Finset.mem_filter.mp hd
    have hnsq : ¬ Squarefree d := fun hs => hdn (Finset.mem_filter.mpr ⟨hdiv, hs, hp⟩)
    exact_mod_cast ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq

set_option maxHeartbeats 1600000 in
/-- P0088 pages 11 and 12, Lemma 3.4 for the lower-half application.
Split the Moebius expansion into dyadic blocks. Use the stronger phase
range for Case 1 and the printed phase range for Cases 2 and 3. -/
theorem lower_half_unit_from_cases (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ x y : ℝ, x0 ≤ x → x ^ (3 / 5 : ℝ) ≤ y → y ≤ x →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log x ^ (4 * B + A + 12) ≤ (q : ℝ) →
        (q : ℝ) ≤ y / Real.log x ^ (4 * B + A + 12) →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        ∀ z : ℝ, 2 ≤ z → z ≤ y / Real.sqrt x / Real.log x ^ (2 * B) →
        (∫ t in x..2 * x,
          ‖∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
              (fun k : ℕ => t < (k : ℝ) ^ 2 ∧ (k : ℝ) ^ 2 ≤ t + y),
            roughWeight z k * fourier ((k ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
          C * y ^ 2 / Real.log x ^ A := by
  obtain ⟨B1, hB1, h1⟩ := lower_half_case_one (A + 2) (by linarith)
  obtain ⟨B2, hB2, h2⟩ := lower_half_type_two (A + 10) (by linarith)
  obtain ⟨C3, hC3, h3⟩ := lower_half_case_three_cuts
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (A + 2) (by norm_num : (0 : ℝ) < 1)).bound
      (by norm_num : (0 : ℝ) < 1))
  refine ⟨max B1 B2, lt_max_of_lt_left hB1, fun B hB => ?_⟩
  have hxaB : B1 ≤ B := (le_max_left _ _).trans hB
  obtain ⟨C1, x1, hC1, hx1, k1⟩ := h1 B hxaB
  obtain ⟨C2, x2, hC2, hx2, k2⟩ := h2 B ((le_max_right _ _).trans hB)
  let C := C1 + C2 + C3 * C2 + C3
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨9 * C, max (max x1 x2) (max T 3),
    by positivity, hx1.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro x y hx hy1 hy2 α q a hcop hqP hqQ happ z hz2 hz
  have hxa : x1 ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hxb : x2 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hxT : T ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx3 : 3 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    linarith [Real.exp_one_lt_d9]
  have hL : 0 < Real.log x := lt_of_lt_of_le one_pos hL1
  have hBpos : 0 < B := hB1.trans_le hxaB
  have hqRange : Real.log x ^ B ≤ Real.log x ^ (4 * B + A + 12) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hys : Real.sqrt x ≤ y := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans hy1
  have hy0 : 0 ≤ y := (Real.sqrt_nonneg x).trans hys
  have hqP' : Real.log x ^ B ≤ (q : ℝ) := hqRange.trans hqP
  have hqQ' : (q : ℝ) ≤ y / Real.log x ^ B :=
    hqQ.trans (div_le_div_of_nonneg_left hy0 (Real.rpow_pos_of_pos hL _) hqRange)
  obtain ⟨J, hJ1, hJ2⟩ := lower_half_dyadic_count hx3
  -- the Moebius expansion and the dyadic cut, inside the integral
  have hrw : (∫ t in x..2 * x,
      ‖∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
          (fun k : ℕ => t < (k : ℝ) ^ 2 ∧ (k : ℝ) ^ 2 ≤ t + y),
        roughWeight z k * fourier ((k ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) =
      ∫ t in x..2 * x,
      ‖∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
          (fun k : ℕ => t < (k : ℝ) ^ 2 ∧ (k : ℝ) ^ 2 ≤ t + y),
        (∑ j ∈ Finset.range J, ∑ d ∈ (k.divisors.filter
            (fun d : ℕ => Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
            (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
        fourier ((k ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    refine congrArg (fun s : ℂ => ‖s‖ ^ 2) (Finset.sum_congr rfl fun k hk => ?_)
    obtain ⟨hkr, hkt, _⟩ := Finset.mem_filter.mp hk
    have hk0 : k ≠ 0 := by
      rintro rfl
      have : (0 : ℝ) < t := lt_of_lt_of_le hx0 ht.1
      norm_num at hkt
      linarith
    rw [lower_half_moebius_rough z (Nat.pos_of_ne_zero hk0),
      dyadic_partition _ J _ fun d hd =>
        lower_half_divisor_lt_pow hx3 hJ1 (Finset.mem_range.mp hkr) (Finset.mem_filter.mp hd).1]
  rw [hrw]
  let P := Real.log x ^ B
  let V := y / Real.sqrt x / P
  have hP : 0 < P := Real.rpow_pos_of_pos hL _
  have hP1 : 1 < P := by
    have he : Real.exp 1 < x := lt_of_lt_of_le Real.exp_one_lt_three hx3
    have hl : 1 < Real.log x := (Real.lt_log_iff_exp_lt hx0).mpr he
    exact Real.one_lt_rpow hl hBpos
  have hLP : Real.log x ^ (2 * B) = P ^ 2 := by
    rw [show 2 * B = B + B by ring, Real.rpow_add hL, sq]
  have hzPV : P * z ≤ V := by
    dsimp [V]
    rw [hLP] at hz
    have h := (le_div_iff₀ (sq_pos_of_pos hP)).mp hz
    rw [le_div_iff₀ hP]
    calc P * z * P = z * P ^ 2 := by ring
      _ ≤ y / Real.sqrt x := h
  have hV : 1 < V := by nlinarith [mul_le_mul_of_nonneg_left hz2 hP.le]
  have hLA2 : 0 < Real.log x ^ (A + 2) := Real.rpow_pos_of_pos hL _
  have hmax : ∀ c : ℝ, c ≤ C →
      c * y ^ 2 / Real.log x ^ (A + 2) ≤ C * y ^ 2 / Real.log x ^ (A + 2) :=
    fun c hc => (div_le_div_iff_of_pos_right hLA2).mpr
      (mul_le_mul_of_nonneg_right hc (sq_nonneg y))
  refine (dyadic_mean_square_le ((Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1))) J
    (fun j k => ∑ d ∈ (k.divisors.filter
        (fun d : ℕ => Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
        (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j),
      ((ArithmeticFunction.moebius d : ℤ) : ℂ))
    (fun k : ℕ => (fourier ((k ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)) : ℂ))
    y x (2 * x) (C * y ^ 2 / Real.log x ^ (A + 2)) (by linarith)
    (fun j _ => ?_)).trans ?_
  · have hD : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    by_cases c1 : (2 : ℝ) ^ j ≤ P
    · have he : 4 * B + (A + 2) + 10 = 4 * B + A + 12 := by ring
      exact (k1 x y hxa hy1 hy2 α q a hcop (he.symm ▸ hqP) (he.symm ▸ hqQ)
        happ z hz2 hz _ hD c1).trans
        (hmax C1 (by dsimp [C]; nlinarith [mul_pos hC3 hC2]))
    let E := C2 * y ^ 2 / Real.log x ^ (A + 10)
    have hE : 0 ≤ E := by dsimp [E]; positivity
    have hBound (M : ℝ) (hM₁ : P ≤ M) (hM₂ : M ≤ V) (am bk : ℕ → ℂ)
        (ha : ∀ m, ‖am m‖ ≤ 1) (hb : ∀ k : ℕ, k ≠ 0 → ‖bk k‖ ≤ (k.divisors.card : ℝ)) :=
      k2 x y hxb hys hy2 α q a hcop hqP' hqQ' happ am bk ha hb M hM₁ hM₂
    have hEL : Real.log x ^ (8 : ℕ) * E = C2 * y ^ 2 / Real.log x ^ (A + 2) := by
      dsimp [E]
      rw [show A + 10 = (A + 2) + (8 : ℝ) by ring, Real.rpow_add hL (A + 2) 8,
        Real.rpow_ofNat]
      field_simp
    have hEle : E ≤ C2 * y ^ 2 / Real.log x ^ (A + 2) := by
      rw [← hEL]
      exact le_mul_of_one_le_left hE (one_le_pow₀ hL1)
    by_cases c2 : (2 : ℝ) ^ j ≤ V
    · let am (m : ℕ) : ℂ := if Squarefree m ∧
          ∀ p : ℕ, p.Prime → p ∣ m → (p : ℝ) < z then
          ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0
      have ha (m : ℕ) : ‖am m‖ ≤ 1 := by
        dsimp [am]
        split_ifs
        · rw [Complex.norm_intCast]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        · simp
      have hb (k : ℕ) (hk : k ≠ 0) : ‖(1 : ℂ)‖ ≤ (k.divisors.card : ℝ) := by
        rw [norm_one]
        exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hk⟩
      refine le_trans ?_ (hEle.trans (hmax C2 (by dsimp [C]; nlinarith [mul_pos hC3 hC2])))
      refine le_of_eq_of_le ?_ (hBound _ (le_of_lt (lt_of_not_ge c1)) c2 am (fun _ => 1) ha hb)
      refine intervalIntegral.integral_congr fun t _ => ?_
      refine congrArg (fun u : ℂ => ‖u‖ ^ 2) (Finset.sum_congr rfl fun n _ => ?_)
      simp only [mul_one, am]
      rw [← Finset.sum_filter, Finset.filter_comm]
    · have hVD : V ≤ (2 : ℝ) ^ j := le_of_lt (lt_of_not_ge c2)
      by_cases hDsize : (2 : ℝ) ^ j ≤ Real.sqrt (3 * x)
      swap
      · have hz0 : (∫ t in x..2 * x,
            ‖∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
                (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y),
              (∑ d ∈ (n.divisors.filter
                  (fun d : ℕ => Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
                  (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j),
                ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
              fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) = 0 := by
          rw [← intervalIntegral.integral_zero]
          refine intervalIntegral.integral_congr fun t _ => ?_
          have hs : (∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
                (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y),
              (∑ d ∈ (n.divisors.filter
                  (fun d : ℕ => Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
                  (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j),
                ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
              fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) = 0 := by
            refine Finset.sum_eq_zero fun n hn => ?_
            have hn' := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
            have hnR : (n : ℝ) ≤ Real.sqrt (3 * x) :=
              (Nat.cast_le.mpr (Nat.le_of_lt_succ hn')).trans (Nat.floor_le (by positivity))
            rw [Finset.sum_eq_zero, zero_mul]
            intro d hd
            obtain ⟨hdn, hlo, _⟩ := Finset.mem_filter.mp hd
            have hdn' : (d : ℝ) ≤ n := by
              exact_mod_cast Nat.divisor_le (Finset.mem_filter.mp hdn).1
            exact False.elim (hDsize (hlo.trans (hdn'.trans hnR)))
          rw [hs, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
        rw [hz0]
        positivity
      have hRewrite : (∫ t in x..2 * x,
          ‖∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
              (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y),
            (∑ d ∈ (n.divisors.filter
                (fun d : ℕ => Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
                (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j),
              ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
            fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
              C3 * Real.log x ^ (8 : ℕ) * E + C3 := by
        refine le_of_eq_of_le ?_ (h3 x y α P V z _ E hx3 hys hy2 hP1 hz2 hzPV hVD hDsize hE hBound)
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le (by linarith)] at ht
        refine congrArg (fun u : ℂ => ‖u‖ ^ 2) (Finset.sum_congr rfl fun n hn => ?_)
        have hn0 : n ≠ 0 := by
          have hl := (Finset.mem_filter.mp hn).2.1
          rintro rfl
          norm_num at hl
          linarith [ht.1]
        rw [Case3Core1122.moebius_block_case3_factor z V _ hV hVD n hn0]
        congr 1
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f hf => ?_
        have hf0 := (Nat.pos_of_mem_divisors hf).ne'
        have hequiv := case_three_prime_cuts e f hf0 P V z hP1 (by linarith) hzPV
        dsimp only at hequiv
        apply if_congr ?_ rfl rfl
        constructor
        · rintro ⟨hse, hsf, hpz, ho, hlo, hhi, hVe, hc⟩
          obtain ⟨hez, hfz, heP, hf1, hof, hcf⟩ := hequiv.mp ⟨hpz, ho, hc⟩
          exact ⟨hse, hsf, hez, hfz, heP, hf1, hof, hlo, hhi, hVe, hcf⟩
        · rintro ⟨hse, hsf, hez, hfz, heP, hf1, hof, hlo, hhi, hVe, hcf⟩
          obtain ⟨hpz, ho, hc⟩ := hequiv.mpr ⟨hez, hfz, heP, hf1, hof, hcf⟩
          exact ⟨hse, hsf, hpz, ho, hlo, hhi, hVe, hc⟩
      refine hRewrite.trans ?_
      have hh := hT x hxT
      rw [Real.norm_of_nonneg hLA2.le, Real.rpow_one, Real.norm_of_nonneg hx0.le,
        one_mul] at hh
      have hy2x : x ≤ y ^ 2 := by
        nlinarith [Real.sq_sqrt hx0.le, Real.sqrt_nonneg x]
      have herr : 1 ≤ y ^ 2 / Real.log x ^ (A + 2) := (le_div_iff₀ hLA2).mpr
        (by simpa only [one_mul] using hh.trans hy2x)
      calc
        _ = C3 * (Real.log x ^ (8 : ℕ) * E) + C3 := by ring
        _ ≤ (C3 * C2 + C3) * y ^ 2 / Real.log x ^ (A + 2) := by
          rw [hEL]
          calc
            _ ≤ C3 * (C2 * y ^ 2 / Real.log x ^ (A + 2)) +
                C3 * (y ^ 2 / Real.log x ^ (A + 2)) :=
              add_le_add le_rfl (le_mul_of_one_le_right hC3.le herr)
            _ = _ := by ring
        _ ≤ _ := hmax _ (by dsimp [C]; linarith)
  · have hLA : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hL A
    have hpow : Real.log x ^ (A + 2) = Real.log x ^ A * Real.log x ^ 2 := by
      rw [Real.rpow_add hL, Real.rpow_two]
    rw [hpow]
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have hJsq : (J : ℝ) ^ 2 ≤ 9 * Real.log x ^ 2 := by nlinarith
    have hK : 0 ≤ C * y ^ 2 / (Real.log x ^ A * Real.log x ^ 2) :=
      div_nonneg (mul_nonneg hC.le (sq_nonneg y))
        (mul_pos hLA (pow_pos hL 2)).le
    calc
      _ ≤ 9 * Real.log x ^ 2 *
          (C * y ^ 2 / (Real.log x ^ A * Real.log x ^ 2)) :=
        mul_le_mul_of_nonneg_right hJsq hK
      _ = 9 * C * y ^ 2 / Real.log x ^ A := by
        field_simp

#print axioms lower_half_dyadic_count
#print axioms lower_half_divisor_lt_pow
#print axioms lower_half_moebius_rough

end LeanLab.KumchevLiu2007.BlockSplit628

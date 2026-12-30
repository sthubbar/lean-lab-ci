import LeanLab.KumchevLiu2007.SPLIT_P15_common
import LeanLab.KumchevLiu2007.P15ZeroCount947
import LeanLab.KumchevLiu2007.PrimeCharacterCorrections874
import LeanLab.Perelli1996.Decomp582a
import LeanLab.Perelli1996.SPLIT_pracharRegion1801
import LeanLab.HelfgottMajor.ZeroCount1623

/-!
P0088 page 15, the primitive character route with an explicit formula input.
Adapted from the P15 draft at commit 5de0c1a4d3.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Task556a

open Real Complex LeanLab.KumchevLiu2007
open LeanLab.KumchevLiu2007.Split1122A12Corr
  (primitive_reduction_tail primitiveCharacter_ne_one)
open LeanLab.HelfgottMajor.ZeroCount1623 (stripZeros_finite)
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- CONDITIONAL on Prachar chapter VIII Satz 6.2.
For logarithmically bounded conductors the Perelli form of Prachar's region
and Siegel's real zero bound give a gap of order log X to the minus five sixths. -/
theorem p15_L_zero_free_uniform_of_prachar
    (hPrachar : LeanLab.Perelli1996.PracharRegion1801.PracharSatz62)
    (B : ℝ) (hB : 0 < B) :
    ∃ c X0 : ℝ, 0 < c ∧ 3 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ X →
        ρ.re ≤ 1 - c * Real.log X ^ (-(5 / 6) : ℝ) := by
  let δ : ℝ := 1 / (2 * B)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨c, hc, hzero⟩ :=
    LeanLab.Perelli1996.PracharRegion1801.zero_free_region_19_of_satz62 hPrachar δ hδ
  let scale : ℝ := (2 : ℝ) ^ (4 / 5 : ℝ)
  have hscale : 1 ≤ scale := Real.one_le_rpow (by norm_num) (by norm_num)
  refine ⟨c / scale, max 3 (Real.exp 1), by positivity, le_max_left _ _, ?_⟩
  intro X hX q _ hq χ ρ hz _ hβ hheight
  have hX3 : (3 : ℝ) ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hL1 := (Real.le_log_iff_exp_le hX0).mpr ((le_max_right _ _).trans hX)
  have hL0 : 0 < Real.log X := by linarith
  have hρ1 : ρ ≠ 1 := by
    intro h
    simp [h] at hβ
  have hgap := le_of_not_gt fun hh => hzero q χ ρ hρ1 hh hz
  have hq1 : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqpow : (q : ℝ) ^ δ ≤ Real.log X ^ (5 / 6 : ℝ) := by
    refine (Real.rpow_le_rpow (by positivity) hq hδ.le).trans ?_
    rw [← Real.rpow_mul hL0.le, show B * δ = 1 / 2 by dsimp [δ]; field_simp [hB.ne']]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hlogheight : Real.log (|ρ.im| + 1) ≤ 2 * Real.log X := by
    have hheightSq : |ρ.im| + 1 ≤ X * X := by nlinarith
    have hh := Real.log_le_log (by positivity) hheightSq
    rwa [Real.log_mul hX0.ne' hX0.ne', ← two_mul] at hh
  have hheightPow : Real.log (|ρ.im| + 1) ^ (4 / 5 : ℝ) ≤
      scale * Real.log X ^ (5 / 6 : ℝ) := by
    calc
      _ ≤ (2 * Real.log X) ^ (4 / 5 : ℝ) :=
        Real.rpow_le_rpow (Real.log_nonneg (by linarith [abs_nonneg ρ.im]))
          hlogheight (by norm_num)
      _ = scale * Real.log X ^ (4 / 5 : ℝ) :=
        Real.mul_rpow (by norm_num) hL0.le
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)) (by positivity)
  have hden0 : 0 < max ((q : ℝ) ^ δ) (Real.log (|ρ.im| + 1) ^ (4 / 5 : ℝ)) :=
    (Real.rpow_pos_of_pos (by linarith) _).trans_le (le_max_left _ _)
  have hden : max ((q : ℝ) ^ δ) (Real.log (|ρ.im| + 1) ^ (4 / 5 : ℝ)) ≤
      scale * Real.log X ^ (5 / 6 : ℝ) :=
    max_le (hqpow.trans (le_mul_of_one_le_left (by positivity) hscale)) hheightPow
  refine hgap.trans (sub_le_sub_left (div_le_div_of_nonneg_left hc.le hden0 hden) 1) |>.trans_eq ?_
  rw [← div_div, div_eq_mul_inv, ← Real.rpow_neg hL0.le]

/-- CONDITIONAL on the fixed modulus density bound from Ramachandra
1973 page 170 Remark 1, Prachar chapter VIII Satz 6.2, and Davenport
chapter 19 page 117 displays 4 and 6. The total zero count and the
primitive character correction give the nonprincipal estimate on
P0088 pages 5 and 15. -/
theorem psc_leaf_siegel_walfisz_short_of_P15_and_formula
    (hExplicitFormula :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ Z ↔ DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
      ∀ n : ℕ, 2 ≤ n →
      ‖((∑ m ∈ Finset.range n,
          (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod q)) +
          (1 / 2 : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) +
        (∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < T),
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * (n : ℂ) ^ ρ / ρ) -
        ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < 1),
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / ρ‖ ≤
        D * ((n : ℝ) / T * Real.log ((q : ℝ) * n * T) ^ 2 +
          Real.log q + Real.log n))
    (hDensity : type_of% @LeanLab.Perelli1996.Decomp582a.leaf_zero_density)
    (hPrachar : LeanLab.Perelli1996.PracharRegion1801.PracharSatz62)
    (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
    (hε1 : ε ≤ 11 / 36) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ u v : ℝ,
        X - windowY X ε ≤ u → u ≤ v → v ≤ X →
        ‖∑ m ∈ (primeWindow X (windowY X ε)).filter
            (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
            ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ m‖ ≤
          C * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) := by
  obtain ⟨D, hD, hexp⟩ := hExplicitFormula
  obtain ⟨Cc, hCc, hcnt⟩ := p15_L_zero_count
  obtain ⟨Cd, hCd, hden⟩ := hDensity 3 (by norm_num)
  obtain ⟨c, X2, hc, hX2, hzf⟩ := p15_L_zero_free_uniform_of_prachar hPrachar B hB
  obtain ⟨C, X0, hC, hX0, habs⟩ := P15.p15_short_interval_abstract B ε hB hε hε1
    (70 * D) Cc Cd 22 c (by positivity) hCc.le hCd.le (by norm_num) hc
  obtain ⟨X1, hX1, hwin⟩ := psc_window_facts B ε hB hε hε1
  obtain ⟨X3, hX3⟩ := Filter.eventually_atTop.1 (psc_eventually_logpow_le 1 B 1 one_pos)
  obtain ⟨Ct, Xt, hCt, htail⟩ := primitive_reduction_tail (5 * B) (by positivity) B hB ε hε
    (by linarith)
  refine ⟨C + Ct + 1, max (max X0 X1) (max (max X2 X3) (max 16 Xt)), by linarith, ?_, ?_⟩
  · exact le_trans (by norm_num) ((le_max_left 16 Xt).trans
      ((le_max_right (max X2 X3) _).trans (le_max_right _ _)))
  intro X hX q hq1 hq χ hχ u v hu huv hv
  have hXX0 : X0 ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hXX1 : X1 ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hXX2 : X2 ≤ X :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hX
  have hXX3 : X3 ≤ X :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hX
  have hX16 : (16 : ℝ) ≤ X :=
    ((le_max_left 16 Xt).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hX
  have hXXt : Xt ≤ X :=
    ((le_max_right 16 Xt).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hX
  have htail' := htail X hXXt q hq1 hq χ u v hu huv hv
  obtain ⟨hY1, hY4, hL1, -, hsqrt⟩ := hwin X hXX1
  have hYeq : windowY X ε = X ^ (7 / 12 + ε / 2) := rfl
  have hX0' : 0 < X := by linarith
  have hLBX : Real.log X ^ B ≤ X := by
    have h := hX3 X hXX3
    rwa [one_mul, Real.rpow_one] at h
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log X := ⟨_, rfl⟩
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = windowY X ε := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = (Real.log X ^ B) ^ (-5 : ℤ) := ⟨_, rfl⟩
  rw [← hPdef] at hsqrt
  rw [← hYdef] at hY1 hY4 hsqrt hu
  rw [← hLdef] at hL1 hsqrt
  have hL0 : 0 ≤ L := by linarith
  have hLL : L ≤ L ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hL1 hL0
    rw [mul_one] at h
    rw [pow_two]
    exact h
  have hL2YP : L ^ 2 ≤ Y * P / 6 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt X := Real.one_le_sqrt.mpr (by linarith)
    have h2 : L ^ 2 ≤ Real.sqrt X * L ^ 2 := le_mul_of_one_le_left (sq_nonneg L) h1
    linarith
  -- the characters
  have : NeZero q := ⟨by omega⟩
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hprim : χ.primitiveCharacter.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hχ' : χ.primitiveCharacter ≠ 1 := primitiveCharacter_ne_one χ hχ
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqR1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hf1 : (1 : ℝ) ≤ (χ.conductor : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr χ.conductor_ne_zero
  have hfq : (χ.conductor : ℝ) ≤ q := by
    exact_mod_cast Nat.le_of_dvd (by omega) χ.conductor_dvd_level
  have hfLB : (χ.conductor : ℝ) ≤ Real.log X ^ B := hfq.trans hq
  have hfX : (χ.conductor : ℝ) ≤ X := hfLB.trans hLBX
  -- the integers
  have hu0 : 0 < u := by linarith
  obtain ⟨n1, hn1⟩ : ∃ n : ℕ, n = ⌈u⌉₊ := ⟨_, rfl⟩
  obtain ⟨n2, hn2⟩ : ∃ n : ℕ, n = ⌈v⌉₊ := ⟨_, rfl⟩
  have hn12 : n1 ≤ n2 := by rw [hn1, hn2]; exact Nat.ceil_mono huv
  have hn1u : u ≤ (n1 : ℝ) := by rw [hn1]; exact Nat.le_ceil u
  have hn1lt : (n1 : ℝ) < u + 1 := by rw [hn1]; exact Nat.ceil_lt_add_one hu0.le
  have hn2lt : (n2 : ℝ) < v + 1 := by rw [hn2]; exact Nat.ceil_lt_add_one (hu0.le.trans huv)
  have hn12r : (n1 : ℝ) ≤ n2 := by exact_mod_cast hn12
  have hn1X : X / 2 ≤ (n1 : ℝ) := by linarith
  have hn2X : (n2 : ℝ) ≤ 2 * X := by linarith
  have hn1two : 2 ≤ n1 := by
    have h : (2 : ℝ) ≤ n1 := by linarith
    exact_mod_cast h
  have hn2two : 2 ≤ n2 := hn1two.trans hn12
  have hlogn : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 2 * X → Real.log (n : ℝ) ≤ 2 * L := by
    intro n hn hnX
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h2 : (n : ℝ) ≤ X ^ 2 := by
      have h := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ X) hX0'.le
      rw [pow_two]
      linarith
    calc Real.log (n : ℝ) ≤ Real.log (X ^ 2) := Real.log_le_log hn0 h2
      _ = 2 * L := by
          rw [Real.log_pow, hLdef]
          norm_num
  -- the window is an interval of integers
  have hF : (primeWindow X (windowY X ε)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v) =
      Finset.Ico n1 n2 := by
    rw [hn1, hn2, Task556d.primeWindow_eq_Ico]
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil]
    have hleft : X - windowY X ε ≤ u := by simpa only [hYdef] using hu
    exact ⟨And.right, fun h => ⟨⟨hleft.trans h.1, h.2.trans_le hv⟩, h⟩⟩
  rw [hF, ← hYdef, ← hPdef]
  -- step 1: the primitive character
  have hred : ‖(∑ m ∈ Finset.Ico n1 n2, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ m) -
      ∑ m ∈ Finset.Ico n1 n2, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
        χ.primitiveCharacter m‖ ≤ Ct * Y * P := by
    have hF' : (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v) =
        Finset.Ico n1 n2 := by
      rw [hn1, hn2]
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil]
      exact ⟨And.right, fun h => ⟨Nat.lt_succ_of_le (Nat.le_floor (h.2.le.trans hv)), h⟩⟩
    have hPeq : Real.log X ^ (-(5 * B)) = P := by
      rw [hPdef, ← Real.rpow_intCast, ← Real.rpow_mul (by linarith)]
      congr 1
      push_cast
      ring
    rw [hF', hPeq, ← hYdef] at htail'
    rw [← Finset.sum_sub_distrib]
    simpa only [mul_sub] using htail'
  obtain ⟨χ', hχ'def⟩ : ∃ χ' : DirichletCharacter ℂ χ.conductor, χ' = χ.primitiveCharacter :=
    ⟨_, rfl⟩
  rw [← hχ'def] at hred hprim hχ'
  -- step 2: half weighted sums
  obtain ⟨H, hHdef⟩ : ∃ H : ℕ → ℂ, H = fun n : ℕ =>
      (∑ m ∈ Finset.range n, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
        χ' (m : ZMod χ.conductor)) +
      (1 / 2 : ℂ) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ' (n : ZMod χ.conductor) :=
    ⟨_, rfl⟩
  have hhalf : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 2 * X →
      ‖(1 / 2 : ℂ) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        χ' (n : ZMod χ.conductor)‖ ≤ L := by
    intro n hn hnX
    rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have h1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have h2 := DirichletCharacter.norm_le_one χ' (n : ZMod χ.conductor)
    have h3 : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log
    have h4 := hlogn n hn hnX
    rw [h1]
    calc 1 / 2 * ArithmeticFunction.vonMangoldt n * ‖χ' (n : ZMod χ.conductor)‖
        ≤ 1 / 2 * (2 * L) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (h3.trans h4) (by norm_num)) h2
            (norm_nonneg _) (by positivity)
      _ = L := by ring
  have hW : ∑ m ∈ Finset.Ico n1 n2, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
      χ' (m : ZMod χ.conductor) =
      (H n2 - H n1) -
        (1 / 2 : ℂ) * ((ArithmeticFunction.vonMangoldt n2 : ℝ) : ℂ) * χ' (n2 : ZMod χ.conductor) +
        (1 / 2 : ℂ) * ((ArithmeticFunction.vonMangoldt n1 : ℝ) : ℂ) * χ' (n1 : ZMod χ.conductor) := by
    rw [Finset.sum_Ico_eq_sub _ hn12, hHdef]
    ring
  -- step 3: the abstract core
  have hS : ‖H n2 - H n1‖ ≤ C * Y * P := by
    rw [hYdef, hPdef, hYeq]
    refine habs X hXX0 (χ.conductor : ℝ) hf1 hfLB (H n2 - H n1) (n1 : ℝ) (n2 : ℝ) hn1X hn12r
      ?_ ?_
    · rw [← hYeq, ← hYdef]
      linarith
    intro T hT2 hTX hQT
    have hT0 : 0 < T := by linarith
    have hmem : ∀ ρ : ℂ, ρ ∈ (stripZeros_finite χ' T).toFinset ↔
        DirichletCharacter.LFunction χ' ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T := by
      intro ρ
      rw [Set.Finite.mem_toFinset]
      rfl
    have hsub : ∀ ρ ∈ (stripZeros_finite χ' T).toFinset.filter (fun ρ => |ρ.im| < T),
        DirichletCharacter.LFunction χ' ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T :=
      fun ρ hρ => (hmem ρ).mp (Finset.mem_filter.mp hρ).1
    refine ⟨(stripZeros_finite χ' T).toFinset.filter (fun ρ => |ρ.im| < T),
      fun ρ => analyticOrderNatAt (DirichletCharacter.LFunction χ') ρ, ?_, ?_, ?_, ?_⟩
    · intro ρ hρ
      obtain ⟨hz, h0, h1, him⟩ := hsub ρ hρ
      exact ⟨h0, hzf X hXX2 χ.conductor hfLB χ' ρ hz h0 h1 (him.trans (by linarith))⟩
    · exact hcnt χ.conductor χ' hprim T hT2 _ hsub
    · intro σ hσ1 hσ2
      classical
      let W := ((stripZeros_finite χ' T).toFinset.filter (fun ρ => |ρ.im| < T)).filter
        (fun ρ => σ ≤ ρ.re)
      let family (ψ : DirichletCharacter ℂ χ.conductor) := if ψ = χ' then W else ∅
      have hfamily : ∀ ψ ρ, ρ ∈ family ψ →
          ψ.LFunction ρ = 0 ∧ σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T := by
        intro ψ ρ hρ
        by_cases hψ : ψ = χ'
        · subst ψ
          have hρW : ρ ∈ W := by simpa [family] using hρ
          obtain ⟨hρcut, hσρ⟩ := Finset.mem_filter.mp hρW
          obtain ⟨hz, _, hright, hheight⟩ := hsub ρ hρcut
          exact ⟨hz, hσρ, hright, hheight⟩
        · simp [family, hψ] at hρ
      have hqpow : (χ.conductor : ℝ) ≤ T ^ (4 - (3 : ℝ)) := by
        rw [show (4 : ℝ) - 3 = 1 by norm_num, Real.rpow_one]
        exact hQT
      have hcount := hden χ.conductor T σ hT2 hqpow hσ1 hσ2 family hfamily
      have hsum :
          (∑ ψ : DirichletCharacter ℂ χ.conductor,
            ∑ ρ ∈ family ψ, (analyticOrderNatAt ψ.LFunction ρ : ℝ)) =
            ∑ ρ ∈ W, (analyticOrderNatAt χ'.LFunction ρ : ℝ) := by
        rw [Finset.sum_eq_single χ']
        · simp [family]
        · intro ψ _ hψ
          simp [family, hψ]
        · simp
      rw [hsum, show 12 * (1 - σ) / 5 = 12 / 5 * (1 - σ) by ring] at hcount
      simpa only [W, Real.rpow_ofNat] using hcount
    · -- the explicit formula at one integer
      have hone : ∀ n : ℕ, 2 ≤ n → (n : ℝ) ≤ 2 * X →
          D * ((n : ℝ) / T * Real.log ((χ.conductor : ℝ) * n * T) ^ 2 +
            Real.log (χ.conductor : ℝ) + Real.log (n : ℝ)) ≤
          35 * D * (X * Real.log X ^ 2 / T) := by
        intro n hn hnX
        rw [← hLdef]
        have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        have hprod1 : 1 ≤ (χ.conductor : ℝ) * n * T := by
          have h1 : (1 : ℝ) ≤ (χ.conductor : ℝ) * n :=
            one_le_mul_of_one_le_of_one_le hf1 hn1'
          exact one_le_mul_of_one_le_of_one_le h1 (by linarith)
        have hprod : (χ.conductor : ℝ) * n * T ≤ X ^ 4 := by
          have h1 : (χ.conductor : ℝ) * n ≤ X * (2 * X) :=
            mul_le_mul hfX hnX (by linarith) hX0'.le
          have h2 : (χ.conductor : ℝ) * n * T ≤ X * (2 * X) * (X / 4) :=
            mul_le_mul h1 (by linarith) hT0.le (by positivity)
          have h3 : X * (2 * X) * (X / 4) ≤ X ^ 4 := by
            have hXc : 0 ≤ X ^ 3 := (pow_pos hX0' 3).le
            have h := mul_le_mul_of_nonneg_left (by linarith : (1 / 2 : ℝ) ≤ X) hXc
            calc X * (2 * X) * (X / 4) = X ^ 3 * (1 / 2) := by ring
              _ ≤ X ^ 3 * X := h
              _ = X ^ 4 := by ring
          linarith
        have hlog0 : 0 ≤ Real.log ((χ.conductor : ℝ) * n * T) := Real.log_nonneg hprod1
        have hlog4 : Real.log ((χ.conductor : ℝ) * n * T) ≤ 4 * L := by
          calc Real.log ((χ.conductor : ℝ) * n * T) ≤ Real.log (X ^ 4) :=
                Real.log_le_log (by linarith) hprod
            _ = 4 * L := by
                rw [Real.log_pow, hLdef]
                norm_num
        have hXLT : 0 ≤ X * L ^ 2 / T := by positivity
        have a1 : (n : ℝ) / T * Real.log ((χ.conductor : ℝ) * n * T) ^ 2 ≤
            32 * (X * L ^ 2 / T) := by
          calc (n : ℝ) / T * Real.log ((χ.conductor : ℝ) * n * T) ^ 2
              ≤ (2 * X / T) * (4 * L) ^ 2 :=
                mul_le_mul (div_le_div_of_nonneg_right hnX hT0.le)
                  (pow_le_pow_left₀ hlog0 hlog4 2) (sq_nonneg _) (by positivity)
            _ = 32 * (X * L ^ 2 / T) := by ring
        have a2 : L ≤ X * L ^ 2 / T := by
          rw [le_div_iff₀ hT0]
          have h3 : L * T ≤ L * X := mul_le_mul_of_nonneg_left (by linarith) hL0
          have h4 : X * L * 1 ≤ X * L * L :=
            mul_le_mul_of_nonneg_left hL1 (mul_nonneg hX0'.le hL0)
          calc L * T ≤ L * X := h3
            _ = X * L * 1 := by ring
            _ ≤ X * L * L := h4
            _ = X * L ^ 2 := by ring
        have a3 : Real.log (χ.conductor : ℝ) ≤ L := by
          rw [hLdef]
          exact Real.log_le_log (by linarith) hfX
        have a4 := hlogn n (by omega) hnX
        have a5 : (n : ℝ) / T * Real.log ((χ.conductor : ℝ) * n * T) ^ 2 +
            Real.log (χ.conductor : ℝ) + Real.log (n : ℝ) ≤ 35 * (X * L ^ 2 / T) := by
          linarith
        calc _ ≤ D * (35 * (X * L ^ 2 / T)) := mul_le_mul_of_nonneg_left a5 hD
          _ = _ := by ring
      have e2 := (hexp χ.conductor χ' hprim hχ' T hT2 _ hmem n2 hn2two).trans
        (hone n2 hn2two hn2X)
      have e1 := (hexp χ.conductor χ' hprim hχ' T hT2 _ hmem n1 hn1two).trans
        (hone n1 hn1two (hn12r.trans hn2X))
      rw [hHdef]
      have hid : ∀ (h2 h1 R : ℂ) (Zs : Finset ℂ) (w : ℂ → ℂ),
          (h2 - h1) + ∑ ρ ∈ Zs, w ρ * ((((n2 : ℝ) : ℂ)) ^ ρ / ρ - (((n1 : ℝ) : ℂ)) ^ ρ / ρ) =
          (h2 + (∑ ρ ∈ Zs, w ρ * (n2 : ℂ) ^ ρ / ρ) - R) -
          (h1 + (∑ ρ ∈ Zs, w ρ * (n1 : ℂ) ^ ρ / ρ) - R) := by
        intro h2 h1 R Zs w
        simp only [Complex.ofReal_natCast, mul_sub, Finset.sum_sub_distrib, mul_div_assoc]
        ring
      rw [hid _ _ (∑ ρ ∈ (stripZeros_finite χ' T).toFinset.filter (fun ρ => |ρ.im| < 1),
        (analyticOrderNatAt (DirichletCharacter.LFunction χ') ρ : ℂ) / ρ)]
      calc _ ≤ 35 * D * (X * Real.log X ^ 2 / T) + 35 * D * (X * Real.log X ^ 2 / T) :=
            (norm_sub_le _ _).trans (add_le_add e2 e1)
        _ = 70 * D * (X * Real.log X ^ 2 / T) := by ring
  -- assembly
  have hWn : ‖∑ m ∈ Finset.Ico n1 n2, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
      χ' (m : ZMod χ.conductor)‖ ≤ C * Y * P + 2 * L := by
    rw [hW]
    have h2 := hhalf n2 (by omega) hn2X
    have h1 := hhalf n1 (by omega) (hn12r.trans hn2X)
    calc _ ≤ ‖H n2 - H n1 - (1 / 2 : ℂ) * ((ArithmeticFunction.vonMangoldt n2 : ℝ) : ℂ) *
            χ' (n2 : ZMod χ.conductor)‖ + ‖(1 / 2 : ℂ) *
            ((ArithmeticFunction.vonMangoldt n1 : ℝ) : ℂ) * χ' (n1 : ZMod χ.conductor)‖ :=
          norm_add_le _ _
      _ ≤ (‖H n2 - H n1‖ + ‖(1 / 2 : ℂ) * ((ArithmeticFunction.vonMangoldt n2 : ℝ) : ℂ) *
            χ' (n2 : ZMod χ.conductor)‖) + ‖(1 / 2 : ℂ) *
            ((ArithmeticFunction.vonMangoldt n1 : ℝ) : ℂ) * χ' (n1 : ZMod χ.conductor)‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ _ := by linarith
  have hfin := norm_sub_le
    ((∑ m ∈ Finset.Ico n1 n2, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ m) -
      ∑ m ∈ Finset.Ico n1 n2, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
        χ' (m : ZMod χ.conductor))
    (-∑ m ∈ Finset.Ico n1 n2, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
        χ' (m : ZMod χ.conductor))
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at hfin
  have hYP : 0 ≤ Y * P := by
    have : 0 ≤ L ^ 2 := sq_nonneg L
    linarith
  calc _ ≤ Ct * Y * P + (C * Y * P + 2 * L) := hfin.trans (add_le_add hred hWn)
    _ ≤ C * Y * P + Ct * Y * P + Y * P := by linarith
    _ = (C + Ct + 1) * Y * P := by ring

end LeanLab.KumchevLiu2007.Task556a

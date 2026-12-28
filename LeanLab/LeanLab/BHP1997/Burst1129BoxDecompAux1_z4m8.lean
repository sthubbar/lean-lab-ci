/-
Helper module for BHP1997 Burst1129BoxReduceSplit, tag _z4m8.
-/
import LeanLab.BHP1997.Prep1122KeptWellspacedSplit52

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory
open scoped BigOperators
set_option maxRecDepth 4000
set_option maxHeartbeats 8000000

theorem blk_dirPoly_shift_target_z4m8 {q : ℕ} (a : ℕ → ℂ) (c₁ c₂ F : ℝ)
    (χ : DirichletCharacter ℂ q) (t T : ℝ) :
    Thm4.dirPoly a c₁ c₂ F χ (Thm4.half (t + T)) =
      Thm4.dirPoly (fun n => a n * (n : ℂ) ^ (-((T : ℂ) * I))) c₁ c₂ F χ (Thm4.half t) := by
  unfold Thm4.dirPoly Thm4.half
  refine Finset.sum_congr rfl fun n _ => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · have h1 : (1 / 2 + ((t + T : ℝ) : ℂ) * I) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this
    have h2 : (1 / 2 + (t : ℂ) * I) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this
    simp only [Nat.cast_zero]
    rw [Complex.zero_cpow h1, Complex.zero_cpow h2, div_zero, div_zero]
  · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hsplit : (n : ℂ) ^ (1 / 2 + ((t + T : ℝ) : ℂ) * I) =
        (n : ℂ) ^ (1 / 2 + (t : ℂ) * I) * (n : ℂ) ^ ((T : ℂ) * I) := by
      rw [← Complex.cpow_add _ _ hn']; congr 1; push_cast; ring
    have hne1 : (n : ℂ) ^ (1 / 2 + (t : ℂ) * I) ≠ 0 :=
      fun h => hn' ((Complex.cpow_eq_zero_iff _ _).mp h).1
    have hne2 : (n : ℂ) ^ ((T : ℂ) * I) ≠ 0 :=
      fun h => hn' ((Complex.cpow_eq_zero_iff _ _).mp h).1
    simp only []
    rw [hsplit, Complex.cpow_neg]
    field_simp

theorem shift_image_spaced_target_z4m8 (T0 : ℝ) {S : Finset ℝ}
    (hsp : ∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) :
    ∀ s ∈ S.image (fun t => t - T0), ∀ s' ∈ S.image (fun t => t - T0), s ≠ s' →
      1 ≤ |s - s'| := by
  intro s hs s' hs' hne
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp hs'
  have h := hsp t ht t' ht' (fun h => hne (by rw [h]))
  have e : t - T0 - (t' - T0) = t - t' := by ring
  rw [e]
  exact h

theorem shift_image_abs_target_z4m8 {a b T0 : ℝ} {S : Finset ℝ}
    (hS : ∀ t ∈ S, a ≤ t ∧ t ≤ b) (hT0 : T0 = (a + b) / 2) :
    ∀ s ∈ S.image (fun t => t - T0), |s| ≤ (b - a) / 2 := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
  rw [abs_le]
  constructor <;> linarith [(hS t ht).1, (hS t ht).2]

theorem blk_sum_shift_target_z4m8 {q : ℕ} (S : Finset ℝ) (T0 : ℝ) (a : ℕ → ℂ)
    (c₁ c₂ F : ℝ) (χ : DirichletCharacter ℂ q) :
    ∑ s ∈ S.image (fun t => t - T0),
      ‖Thm4.dirPoly (fun n => a n * (n : ℂ) ^ (-((T0 : ℂ) * I))) c₁ c₂ F χ
          (Thm4.half s)‖ ^ 2 =
      ∑ t ∈ S, ‖Thm4.dirPoly a c₁ c₂ F χ (Thm4.half t)‖ ^ 2 := by
  rw [Finset.sum_image (fun x _ y _ h => sub_left_injective h)]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  have hs : t - T0 + T0 = t := by ring
  rw [← blk_dirPoly_shift_target_z4m8 a c₁ c₂ F χ (t - T0) T0, hs]

theorem h5_uniform_single_z4m8 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (H5 : ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P → P ≤ x ^ (11 / 20 + ε) →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤
          K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) :
    ∃ K : ℝ → ℝ, ∀ A' : ℝ, 0 < A' → ∀ x : ℝ, 3 ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P → P ≤ x ^ (11 / 20 + ε) →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤
          K A' * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  classical
  have hupperC1 : 0 < upperC1 ε := by
    unfold upperC1
    norm_num at hε8 ⊢
    linarith
  let K0 : ℝ → ℝ := fun A' => if h : 0 < A' then Classical.choose (H5 A' h) else 0
  let C0 : ℝ → ℝ := fun A' =>
    if h : 0 < A' then Classical.choose (Classical.choose_spec (H5 A' h)) else 0
  have hH5 : ∀ A' : ℝ, 0 < A' → ∀ x : ℝ, C0 A' ≤ x → ∀ q : ℕ, 1 ≤ q →
      q ≤ sieveQ ε x →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P → P ≤ x ^ (11 / 20 + ε) →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤
          K0 A' * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
    intro A' hA'
    have hspec := Classical.choose_spec (H5 A' hA')
    have hspec2 := Classical.choose_spec hspec
    simpa [K0, C0, hA'] using hspec2
  let L0 : ℝ → ℝ := fun A' => Real.log (max (C0 A') 3)
  let K : ℝ → ℝ := fun A' =>
    if h : 0 < A' then
      max (max (K0 A') 0) (3 * Real.sqrt (max (C0 A') 3) * (L0 A') ^ A')
    else 0
  refine ⟨K, ?_⟩
  intro A' hA' x hx q hq hqQ P u v hPlo hPhi hPu hPv hP2 t ht0 htY
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    linarith [Real.exp_one_lt_d9]
  have hL0pos : 0 < Real.log x := by linarith
  have hY1 : 1 < x ^ (11 / 20 + ε) := by
    have hx1 : (1 : ℝ) < x := by linarith
    exact Real.one_lt_rpow hx1 (by norm_num at hε8 ⊢; linarith)
  have hP1 : 1 < P := lt_of_lt_of_le (Real.one_lt_rpow hY1 hupperC1) hPlo
  have hP0 : 0 ≤ P := by linarith
  have hKdef : K A' = max (max (K0 A') 0)
      (3 * Real.sqrt (max (C0 A') 3) * (L0 A') ^ A') := by simp [K, hA']
  have hK0le : max (K0 A') 0 ≤ K A' := by
    rw [hKdef]; exact le_max_left _ _
  have hKnonneg : 0 ≤ K A' := by
    rw [hKdef]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  by_cases hxC : C0 A' ≤ x
  · have hb := hH5 A' hA' x hxC q hq hqQ P u v hPlo hPhi hPu hPv hP2 t ht0 htY
    have hb' : ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
          (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
          (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤
        max (K0 A') 0 * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
      by_cases hK : 0 ≤ K0 A'
      · rw [max_eq_left hK]; exact hb
      · have hKn : K0 A' < 0 := lt_of_not_ge hK
        have hX : 0 < P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
          have hPp := Real.rpow_pos_of_pos (show 0 < P by linarith) (1 / 2 : ℝ)
          have hLp := Real.rpow_pos_of_pos hL0pos (-A')
          positivity
        have hneg : K0 A' * (P ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) < 0 :=
          mul_neg_of_neg_of_pos hKn hX
        have hbr : ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
              (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤
            K0 A' * (P ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) := by
          rw [show K0 A' * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') =
              K0 A' * (P ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) by ring] at hb
          exact hb
        have hzero : ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
              (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ = 0 :=
          le_antisymm (by linarith) (norm_nonneg _)
        rw [max_eq_right hKn.le, hzero]
        simp
    have hfac : 0 ≤ P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
      have hPp := Real.rpow_pos_of_pos (show 0 < P by linarith) (1 / 2 : ℝ)
      have hLp := Real.rpow_pos_of_pos hL0pos (-A')
      positivity
    calc ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
          (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
          (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖
        ≤ max (K0 A') 0 * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := hb'
      _ ≤ K A' * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
          rw [show max (K0 A') 0 * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') =
              max (K0 A') 0 * (P ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) by ring,
            show K A' * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') =
              K A' * (P ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) by ring]
          exact mul_le_mul_of_nonneg_right hK0le hfac
  · have hCgt : 3 < C0 A' := by
      by_contra hle
      push Not at hle
      linarith
    have hYx : x ^ (11 / 20 + ε) ≤ x := by
      calc x ^ (11 / 20 + ε) ≤ x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num at hε8 ⊢; linarith)
        _ = x := Real.rpow_one x
    have hPleC : P ≤ C0 A' := le_trans hPhi (le_trans hYx (by linarith))
    set S : Finset ℕ := (Finset.range (⌊v⌋₊ + 1)).filter
      (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v) with hSdef
    have hcardS : (S.card : ℝ) ≤ 3 * P := by
      have hcard_nat : S.card ≤ ⌊v⌋₊ + 1 := by
        calc S.card ≤ (Finset.range (⌊v⌋₊ + 1)).card := Finset.card_filter_le _ _
          _ = ⌊v⌋₊ + 1 := Finset.card_range _
      have hv0 : 0 ≤ v := by linarith
      have hfloor : (⌊v⌋₊ : ℝ) ≤ v := Nat.floor_le hv0
      have hcast : (S.card : ℝ) ≤ (⌊v⌋₊ : ℝ) + 1 := by exact_mod_cast hcard_nat
      nlinarith
    have hterm : ∀ p ∈ S,
        ‖(1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤ 1 := by
      intro p hp
      obtain ⟨hpf, hpp, -, -⟩ := Finset.mem_filter.mp hp
      have hp2 : 2 ≤ p := hpp.two_le
      have hp0nat : 0 < p := by omega
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0nat
      have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp0nat.ne'
      have hχ : ‖(1 : DirichletCharacter ℂ q) (p : ZMod q)‖ ≤ 1 :=
        DirichletCharacter.norm_le_one _ _
      have hcpow : 1 ≤ ‖(p : ℂ) ^ Thm4.half t‖ := by
        rw [Complex.norm_natCast_cpow_of_pos hp0nat]
        have hre : (Thm4.half t).re = 1 / 2 := by simp [Thm4.half]
        rw [hre]
        exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ p)) (by norm_num)
      have hcpow0 : 0 < ‖(p : ℂ) ^ Thm4.half t‖ := lt_of_lt_of_le zero_lt_one hcpow
      have hinv : ‖((p : ℂ) ^ Thm4.half t)⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ hcpow
      calc ‖(1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖
          = ‖(1 : DirichletCharacter ℂ q) (p : ZMod q) *
              ((p : ℂ) ^ Thm4.half t)⁻¹‖ := by rw [div_eq_mul_inv]
        _ = ‖(1 : DirichletCharacter ℂ q) (p : ZMod q)‖ *
              ‖((p : ℂ) ^ Thm4.half t)⁻¹‖ := norm_mul _ _
        _ ≤ 1 * 1 := mul_le_mul hχ hinv (norm_nonneg _) (by norm_num)
        _ = 1 := mul_one 1
    have hsum_card : ‖∑ p ∈ S, (1 : DirichletCharacter ℂ q) (p : ZMod q) /
        (p : ℂ) ^ Thm4.half t‖ ≤ (S.card : ℝ) := by
      calc _ ≤ ∑ p ∈ S, ‖(1 : DirichletCharacter ℂ q) (p : ZMod q) /
            (p : ℂ) ^ Thm4.half t‖ := norm_sum_le _ _
        _ ≤ ∑ p ∈ S, (1 : ℝ) := Finset.sum_le_sum hterm
        _ = (S.card : ℝ) := by simp
    have htriv : ‖∑ p ∈ S, (1 : DirichletCharacter ℂ q) (p : ZMod q) /
        (p : ℂ) ^ Thm4.half t‖ ≤ 3 * Real.sqrt (max (C0 A') 3) * P ^ (1 / 2 : ℝ) := by
      have hPle : P ≤ max (C0 A') 3 := le_trans hPleC (le_max_left _ _)
      have hCpos : 0 ≤ max (C0 A') 3 := le_of_lt (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
      have hsP0 : 0 ≤ Real.sqrt P := Real.sqrt_nonneg P
      have hle_sqrt : Real.sqrt P ≤ Real.sqrt (max (C0 A') 3) := Real.sqrt_le_sqrt hPle
      have hsqP : Real.sqrt P ^ 2 = P := Real.sq_sqrt hP0
      have hPle2 : P ≤ Real.sqrt (max (C0 A') 3) * Real.sqrt P := by
        calc P = Real.sqrt P * Real.sqrt P := (Real.mul_self_sqrt hP0).symm
          _ ≤ Real.sqrt (max (C0 A') 3) * Real.sqrt P :=
              mul_le_mul_of_nonneg_right hle_sqrt hsP0
      have hpow : P ^ (1 / 2 : ℝ) = Real.sqrt P := (Real.sqrt_eq_rpow P).symm
      rw [hpow]
      calc ‖∑ p ∈ S, (1 : DirichletCharacter ℂ q) (p : ZMod q) /
            (p : ℂ) ^ Thm4.half t‖
          ≤ 3 * P := le_trans hsum_card hcardS
        _ ≤ 3 * (Real.sqrt (max (C0 A') 3) * Real.sqrt P) := by linarith
        _ = 3 * Real.sqrt (max (C0 A') 3) * Real.sqrt P := by ring
    have hmax_ge : x ≤ max (C0 A') 3 := by
      have hlt : x < C0 A' := lt_of_not_ge hxC
      exact le_trans hlt.le (le_max_left _ _)
    have hLxle : Real.log x ≤ L0 A' := by
      apply Real.log_le_log hx0
      exact hmax_ge
    have hLcpos : 0 < L0 A' := lt_of_lt_of_le hL0pos hLxle
    have hpowle : (Real.log x) ^ A' ≤ (L0 A') ^ A' :=
      Real.rpow_le_rpow hL0pos.le hLxle (le_of_lt hA')
    have hratio : 1 ≤ (L0 A') ^ A' * (Real.log x) ^ (-A') := by
      have hnegEq : (Real.log x) ^ (-A') = ((Real.log x) ^ A')⁻¹ := Real.rpow_neg hL0pos.le A'
      have hdiv : 1 ≤ (L0 A') ^ A' / (Real.log x) ^ A' := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hL0pos A')]
        simpa using hpowle
      simpa [div_eq_mul_inv, hnegEq] using hdiv
    have hKL : 3 * Real.sqrt (max (C0 A') 3) ≤ K A' * Real.log x ^ (-A') := by
      have hbase : 3 * Real.sqrt (max (C0 A') 3) * (L0 A') ^ A' ≤ K A' := by
        rw [hKdef]; exact le_max_right _ _
      have hLnegpos : 0 < Real.log x ^ (-A') := Real.rpow_pos_of_pos hL0pos _
      have hmul := mul_le_mul_of_nonneg_right hbase hLnegpos.le
      have hstep : 3 * Real.sqrt (max (C0 A') 3) * 1 ≤
          3 * Real.sqrt (max (C0 A') 3) * ((L0 A') ^ A' * Real.log x ^ (-A')) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      calc 3 * Real.sqrt (max (C0 A') 3)
          = 3 * Real.sqrt (max (C0 A') 3) * 1 := by ring
        _ ≤ 3 * Real.sqrt (max (C0 A') 3) * ((L0 A') ^ A' * Real.log x ^ (-A')) := hstep
        _ = (3 * Real.sqrt (max (C0 A') 3) * (L0 A') ^ A') * Real.log x ^ (-A') := by ring
        _ ≤ K A' * Real.log x ^ (-A') := hmul
    calc ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
          (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
          (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖
        = ‖∑ p ∈ S, (1 : DirichletCharacter ℂ q) (p : ZMod q) /
            (p : ℂ) ^ Thm4.half t‖ := by rw [hSdef]
      _ ≤ 3 * Real.sqrt (max (C0 A') 3) * P ^ (1 / 2 : ℝ) := htriv
      _ = (3 * Real.sqrt (max (C0 A') 3)) * P ^ (1 / 2 : ℝ) := by ring
      _ ≤ (K A' * Real.log x ^ (-A')) * P ^ (1 / 2 : ℝ) := by
          exact mul_le_mul_of_nonneg_right hKL (Real.rpow_nonneg hP0 _)
      _ = K A' * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by ring

theorem h5_uniform_product_z4m8 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (H5 : ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P → P ≤ x ^ (11 / 20 + ε) →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤
          K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) :
    ∃ K : ℝ → ℝ, ∀ A' : ℝ, 0 < A' → ∀ x : ℝ, 3 ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ P₁ u₁ v₁ P₂ u₂ v₂ : ℝ,
        (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P₁ → P₁ ≤ x ^ (11 / 20 + ε) →
        P₁ ≤ u₁ → u₁ ≤ v₁ → v₁ ≤ 2 * P₁ →
        (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P₂ → P₂ ≤ x ^ (11 / 20 + ε) →
        P₂ ≤ u₂ → u₂ ≤ v₂ → v₂ ≤ 2 * P₂ →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖(∑ p ∈ (Finset.range (⌊v₁⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u₁ < (n : ℝ) ∧ (n : ℝ) ≤ v₁),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t) *
          (∑ p ∈ (Finset.range (⌊v₂⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u₂ < (n : ℝ) ∧ (n : ℝ) ≤ v₂),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t)‖ ≤
          K A' * (P₁ * P₂) ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  obtain ⟨Ks, hKs⟩ := h5_uniform_single_z4m8 hε hε8 H5
  refine ⟨fun A' => max (Ks (A' / 2)) 0 * max (Ks (A' / 2)) 0, ?_⟩
  intro A' hA' x hx q hq hqQ P₁ u₁ v₁ P₂ u₂ v₂ hP₁lo hP₁hi hP₁u hP₁v hP₁2
    hP₂lo hP₂hi hP₂u hP₂v hP₂2 t ht0 htY
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hY0 : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have hYlo_pos : 0 < (x ^ (11 / 20 + ε)) ^ upperC1 ε := Real.rpow_pos_of_pos hY0 _
  have hP₁pos : 0 < P₁ := lt_of_lt_of_le hYlo_pos hP₁lo
  have hP₂pos : 0 < P₂ := lt_of_lt_of_le hYlo_pos hP₂lo
  have hP₁0 : 0 ≤ P₁ := hP₁pos.le
  have hP₂0 : 0 ≤ P₂ := hP₂pos.le
  have hb1 := hKs (A' / 2) (by linarith) x hx q hq hqQ P₁ u₁ v₁
    hP₁lo hP₁hi hP₁u hP₁v hP₁2 t ht0 htY
  have hb2 := hKs (A' / 2) (by linarith) x hx q hq hqQ P₂ u₂ v₂
    hP₂lo hP₂hi hP₂u hP₂v hP₂2 t ht0 htY
  have hb1' : ‖∑ p ∈ (Finset.range (⌊v₁⌋₊ + 1)).filter
        (fun n : ℕ => n.Prime ∧ u₁ < (n : ℝ) ∧ (n : ℝ) ≤ v₁),
        (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤
      max (Ks (A' / 2)) 0 * P₁ ^ (1 / 2 : ℝ) * Real.log x ^ (-(A' / 2)) := by
    by_cases hK : 0 ≤ Ks (A' / 2)
    · rw [max_eq_left hK]; exact hb1
    · have hKn : Ks (A' / 2) < 0 := lt_of_not_ge hK
      have hX : 0 < P₁ ^ (1 / 2 : ℝ) * Real.log x ^ (-(A' / 2)) := by
        have hPp := Real.rpow_pos_of_pos hP₁pos (1 / 2 : ℝ)
        have hLp := Real.rpow_pos_of_pos hL0 (-(A' / 2))
        positivity
      have hneg : Ks (A' / 2) * (P₁ ^ (1 / 2 : ℝ) * Real.log x ^ (-(A' / 2))) < 0 :=
        mul_neg_of_neg_of_pos hKn hX
      have hbr : ‖∑ p ∈ (Finset.range (⌊v₁⌋₊ + 1)).filter
            (fun n : ℕ => n.Prime ∧ u₁ < (n : ℝ) ∧ (n : ℝ) ≤ v₁),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤
          Ks (A' / 2) * (P₁ ^ (1 / 2 : ℝ) * Real.log x ^ (-(A' / 2))) := by
        rw [show Ks (A' / 2) * P₁ ^ (1 / 2 : ℝ) * Real.log x ^ (-(A' / 2)) =
            Ks (A' / 2) * (P₁ ^ (1 / 2 : ℝ) * Real.log x ^ (-(A' / 2))) by ring] at hb1
        exact hb1
      have hzero : ‖∑ p ∈ (Finset.range (⌊v₁⌋₊ + 1)).filter
            (fun n : ℕ => n.Prime ∧ u₁ < (n : ℝ) ∧ (n : ℝ) ≤ v₁),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ = 0 :=
        le_antisymm (by linarith) (norm_nonneg _)
      rw [max_eq_right hKn.le, hzero]
      simp
  have hb2' : ‖∑ p ∈ (Finset.range (⌊v₂⌋₊ + 1)).filter
        (fun n : ℕ => n.Prime ∧ u₂ < (n : ℝ) ∧ (n : ℝ) ≤ v₂),
        (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤
      max (Ks (A' / 2)) 0 * P₂ ^ (1 / 2 : ℝ) * Real.log x ^ (-(A' / 2)) := by
    by_cases hK : 0 ≤ Ks (A' / 2)
    · rw [max_eq_left hK]; exact hb2
    · have hKn : Ks (A' / 2) < 0 := lt_of_not_ge hK
      have hX : 0 < P₂ ^ (1 / 2 : ℝ) * Real.log x ^ (-(A' / 2)) := by
        have hPp := Real.rpow_pos_of_pos hP₂pos (1 / 2 : ℝ)
        have hLp := Real.rpow_pos_of_pos hL0 (-(A' / 2))
        positivity
      have hneg : Ks (A' / 2) * (P₂ ^ (1 / 2 : ℝ) * Real.log x ^ (-(A' / 2))) < 0 :=
        mul_neg_of_neg_of_pos hKn hX
      have hbr : ‖∑ p ∈ (Finset.range (⌊v₂⌋₊ + 1)).filter
            (fun n : ℕ => n.Prime ∧ u₂ < (n : ℝ) ∧ (n : ℝ) ≤ v₂),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤
          Ks (A' / 2) * (P₂ ^ (1 / 2 : ℝ) * Real.log x ^ (-(A' / 2))) := by
        rw [show Ks (A' / 2) * P₂ ^ (1 / 2 : ℝ) * Real.log x ^ (-(A' / 2)) =
            Ks (A' / 2) * (P₂ ^ (1 / 2 : ℝ) * Real.log x ^ (-(A' / 2))) by ring] at hb2
        exact hb2
      have hzero : ‖∑ p ∈ (Finset.range (⌊v₂⌋₊ + 1)).filter
            (fun n : ℕ => n.Prime ∧ u₂ < (n : ℝ) ∧ (n : ℝ) ≤ v₂),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ = 0 :=
        le_antisymm (by linarith) (norm_nonneg _)
      rw [max_eq_right hKn.le, hzero]
      simp
  have hmul : ‖(∑ p ∈ (Finset.range (⌊v₁⌋₊ + 1)).filter
        (fun n : ℕ => n.Prime ∧ u₁ < (n : ℝ) ∧ (n : ℝ) ≤ v₁),
        (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t) *
      (∑ p ∈ (Finset.range (⌊v₂⌋₊ + 1)).filter
        (fun n : ℕ => n.Prime ∧ u₂ < (n : ℝ) ∧ (n : ℝ) ≤ v₂),
        (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t)‖ ≤
      (max (Ks (A' / 2)) 0 * P₁ ^ (1 / 2 : ℝ) * Real.log x ^ (-(A' / 2))) *
        (max (Ks (A' / 2)) 0 * P₂ ^ (1 / 2 : ℝ) * Real.log x ^ (-(A' / 2))) := by
    rw [norm_mul]
    exact mul_le_mul hb1' hb2' (norm_nonneg _) (by
      have hLp := Real.rpow_nonneg hL0.le (-(A' / 2))
      positivity)
  have heq : (max (Ks (A' / 2)) 0 * P₁ ^ (1 / 2 : ℝ) * Real.log x ^ (-(A' / 2))) *
        (max (Ks (A' / 2)) 0 * P₂ ^ (1 / 2 : ℝ) * Real.log x ^ (-(A' / 2))) =
      (max (Ks (A' / 2)) 0 * max (Ks (A' / 2)) 0) * (P₁ * P₂) ^ (1 / 2 : ℝ) *
        Real.log x ^ (-A') := by
    have hsqrt : P₁ ^ (1 / 2 : ℝ) * P₂ ^ (1 / 2 : ℝ) = (P₁ * P₂) ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow hP₁0 hP₂0]
    have hlog : Real.log x ^ (-(A' / 2)) * Real.log x ^ (-(A' / 2)) =
        Real.log x ^ (-A') := by
      rw [← Real.rpow_add hL0]
      congr 1
      ring
    calc (max (Ks (A' / 2)) 0 * P₁ ^ (1 / 2 : ℝ) * Real.log x ^ (-(A' / 2))) *
          (max (Ks (A' / 2)) 0 * P₂ ^ (1 / 2 : ℝ) * Real.log x ^ (-(A' / 2)))
        = (max (Ks (A' / 2)) 0 * max (Ks (A' / 2)) 0) *
            (P₁ ^ (1 / 2 : ℝ) * P₂ ^ (1 / 2 : ℝ)) *
            (Real.log x ^ (-(A' / 2)) * Real.log x ^ (-(A' / 2))) := by ring
      _ = (max (Ks (A' / 2)) 0 * max (Ks (A' / 2)) 0) * (P₁ * P₂) ^ (1 / 2 : ℝ) *
            Real.log x ^ (-A') := by rw [hsqrt, hlog]
  exact le_trans hmul (le_of_eq heq)

theorem div_chain_lemma_z4m8 {p1 p2 p3 n4 m : ℕ}
    (h : p1 * p2 * p3 * n4 = m) (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) :
    m / p1 = p2 * p3 * n4 ∧ m / p1 / p2 = p3 * n4 ∧ m / p1 / p2 / p3 = n4 := by
  subst h
  have h1 : p1 * p2 * p3 * n4 = p1 * (p2 * p3 * n4) := by ring
  have ha : p1 * p2 * p3 * n4 / p1 = p2 * p3 * n4 := by
    rw [h1, Nat.mul_div_cancel_left _ hp1]
  refine ⟨ha, ?_, ?_⟩
  · rw [ha]
    rw [show p2 * p3 * n4 = p2 * (p3 * n4) by ring, Nat.mul_div_cancel_left _ hp2]
  · rw [ha, show p2 * p3 * n4 = p2 * (p3 * n4) by ring,
      Nat.mul_div_cancel_left _ hp2]
    rw [show p3 * n4 = p3 * n4 by rfl, Nat.mul_div_cancel_left _ hp3]

theorem mul_eq_of_primeFactors_chain_z4m8 {m p1 p2 p3 : ℕ}
    (h1 : p1 ∈ m.primeFactors) (h2 : p2 ∈ (m / p1).primeFactors)
    (h3 : p3 ∈ (m / p1 / p2).primeFactors) :
    p1 * p2 * p3 * (m / p1 / p2 / p3) = m := by
  obtain ⟨hp1, hd1, -⟩ := Nat.mem_primeFactors.mp h1
  obtain ⟨hp2, hd2, -⟩ := Nat.mem_primeFactors.mp h2
  obtain ⟨hp3, hd3, -⟩ := Nat.mem_primeFactors.mp h3
  have e1 : p1 * (m / p1) = m := Nat.mul_div_cancel' hd1
  have e2 : p2 * (m / p1 / p2) = m / p1 := Nat.mul_div_cancel' hd2
  have e3 : p3 * (m / p1 / p2 / p3) = m / p1 / p2 := Nat.mul_div_cancel' hd3
  calc p1 * p2 * p3 * (m / p1 / p2 / p3)
      = p1 * (p2 * (p3 * (m / p1 / p2 / p3))) := by ring
    _ = p1 * (p2 * (m / p1 / p2)) := by rw [e3]
    _ = p1 * (m / p1) := by rw [e2]
    _ = m := e1

theorem sum_filter_primeFactors_eq_range_bound_z4m8 {m M : ℕ} (hm : m ≠ 0) (hM : m ≤ M)
    (Q : ℕ → Prop) [DecidablePred Q] (F : ℕ → ℂ) :
    (∑ p ∈ m.primeFactors.filter Q, F p) =
      ∑ p ∈ Finset.range (M + 1),
        if p.Prime ∧ p ∣ m ∧ Q p then F p else 0 := by
  classical
  have hsub : m.primeFactors ⊆ Finset.range (M + 1) := by
    intro p hp
    obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.mp hp
    have hle : p ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hpd
    exact Finset.mem_range.mpr (by omega)
  calc (∑ p ∈ m.primeFactors.filter Q, F p)
      = ∑ p ∈ m.primeFactors, if Q p then F p else 0 := by rw [Finset.sum_filter]
    _ = ∑ p ∈ m.primeFactors,
          (if p.Prime ∧ p ∣ m ∧ Q p then F p else 0) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.mp hp
        simp [hpp, hpd]
    _ = ∑ p ∈ Finset.range (M + 1),
          (if p.Prime ∧ p ∣ m ∧ Q p then F p else 0) := by
        refine Finset.sum_subset hsub (fun p hp hnot => ?_)
        have hnot' : ¬ (p.Prime ∧ p ∣ m ∧ Q p) := by
          rintro ⟨hpp, hpd, _⟩
          exact hnot (Nat.mem_primeFactors.mpr ⟨hpp, hpd, hm⟩)
        rw [if_neg hnot']

theorem tuple_cofactor_collapse_bound_z4m8 {m M p1 p2 p3 : ℕ} (hm : m ≠ 0) (hM : m ≤ M)
    (Q1 : ℕ → Prop) (Q2 : ℕ → ℕ → Prop) (Q3 : ℕ → ℕ → ℕ → Prop)
    (g : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (if p1.Prime ∧ Q1 p1 ∧ p2.Prime ∧ Q2 p1 p2 ∧ p3.Prime ∧ Q3 p1 p2 p3 ∧
        p1 ∣ m ∧ p2 ∣ (m / p1) ∧ p3 ∣ (m / p1 / p2)
      then g p1 p2 p3 (m / p1 / p2 / p3) else 0)
    = ∑ n4 ∈ Finset.range (M + 1),
        if p1.Prime ∧ Q1 p1 ∧ p2.Prime ∧ Q2 p1 p2 ∧ p3.Prime ∧ Q3 p1 p2 p3 ∧
            p1 * p2 * p3 * n4 = m
        then g p1 p2 p3 n4 else 0 := by
  classical
  by_cases hpre : p1.Prime ∧ Q1 p1 ∧ p2.Prime ∧ Q2 p1 p2 ∧ p3.Prime ∧ Q3 p1 p2 p3
  · obtain ⟨hp1, hq1, hp2, hq2, hp3, hq3⟩ := hpre
    by_cases hL : p1 ∣ m ∧ p2 ∣ (m / p1) ∧ p3 ∣ (m / p1 / p2)
    · obtain ⟨hd1, hd2, hd3⟩ := hL
      have hpos1 : 0 < p1 := by have := hp1.two_le; omega
      have hpos2 : 0 < p2 := by have := hp2.two_le; omega
      have hpos3 : 0 < p3 := by have := hp3.two_le; omega
      have hm1 : m / p1 ≠ 0 := by
        have : 0 < m / p1 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd1) hpos1
        omega
      have hm2 : m / p1 / p2 ≠ 0 := by
        have h0 : 0 < m / p1 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd1) hpos1
        have : 0 < m / p1 / p2 := Nat.div_pos (Nat.le_of_dvd h0 hd2) hpos2
        omega
      have hmem1 : p1 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp1, hd1, hm⟩
      have hmem2 : p2 ∈ (m / p1).primeFactors := Nat.mem_primeFactors.mpr ⟨hp2, hd2, hm1⟩
      have hmem3 : p3 ∈ (m / p1 / p2).primeFactors := Nat.mem_primeFactors.mpr ⟨hp3, hd3, hm2⟩
      have hmul : p1 * p2 * p3 * (m / p1 / p2 / p3) = m :=
        mul_eq_of_primeFactors_chain_z4m8 hmem1 hmem2 hmem3
      have hLHS : (if p1.Prime ∧ Q1 p1 ∧ p2.Prime ∧ Q2 p1 p2 ∧ p3.Prime ∧ Q3 p1 p2 p3 ∧
            p1 ∣ m ∧ p2 ∣ (m / p1) ∧ p3 ∣ (m / p1 / p2)
          then g p1 p2 p3 (m / p1 / p2 / p3) else 0)
          = g p1 p2 p3 (m / p1 / p2 / p3) := by
        refine if_pos ?_
        exact ⟨hp1, hq1, hp2, hq2, hp3, hq3, hd1, hd2, hd3⟩
      rw [hLHS]
      have hpos123 : 0 < p1 * p2 * p3 := by positivity
      have hcof_leM : m / p1 / p2 / p3 ≤ M := by
        have hle : 1 ≤ p1 * p2 * p3 := by omega
        have h1 : m / p1 / p2 / p3 ≤ p1 * p2 * p3 * (m / p1 / p2 / p3) := by
          calc m / p1 / p2 / p3 = 1 * (m / p1 / p2 / p3) := by ring
            _ ≤ (p1 * p2 * p3) * (m / p1 / p2 / p3) :=
                Nat.mul_le_mul_right _ hle
        omega
      have hsum_single : (∑ n4 ∈ Finset.range (M + 1),
          if p1.Prime ∧ Q1 p1 ∧ p2.Prime ∧ Q2 p1 p2 ∧ p3.Prime ∧
            Q3 p1 p2 p3 ∧ p1 * p2 * p3 * n4 = m
          then g p1 p2 p3 n4 else 0) =
          (if p1.Prime ∧ Q1 p1 ∧ p2.Prime ∧ Q2 p1 p2 ∧ p3.Prime ∧
            Q3 p1 p2 p3 ∧ p1 * p2 * p3 * (m / p1 / p2 / p3) = m
          then g p1 p2 p3 (m / p1 / p2 / p3) else 0) := by
        refine Finset.sum_eq_single (m / p1 / p2 / p3) ?_ ?_
        · intro n4 hn4 hne
          have hnot : ¬ (p1.Prime ∧ Q1 p1 ∧ p2.Prime ∧ Q2 p1 p2 ∧ p3.Prime ∧
              Q3 p1 p2 p3 ∧ p1 * p2 * p3 * n4 = m) := by
            rintro ⟨-, -, -, -, -, -, hprod⟩
            apply hne
            exact Nat.eq_of_mul_eq_mul_left hpos123 (hprod.trans hmul.symm)
          rw [if_neg hnot]
        · intro hnotmem
          exact absurd (Finset.mem_range.mpr (by omega)) hnotmem
      rw [hsum_single]
      rw [if_pos ⟨hp1, hq1, hp2, hq2, hp3, hq3, hmul⟩]
    · have hLHS0 : (if p1.Prime ∧ Q1 p1 ∧ p2.Prime ∧ Q2 p1 p2 ∧ p3.Prime ∧
          Q3 p1 p2 p3 ∧ p1 ∣ m ∧ p2 ∣ (m / p1) ∧ p3 ∣ (m / p1 / p2)
          then g p1 p2 p3 (m / p1 / p2 / p3) else 0) = 0 := by
        have hcond : ¬ (p1.Prime ∧ Q1 p1 ∧ p2.Prime ∧ Q2 p1 p2 ∧ p3.Prime ∧
            Q3 p1 p2 p3 ∧ p1 ∣ m ∧ p2 ∣ (m / p1) ∧ p3 ∣ (m / p1 / p2)) := by
          tauto
        rw [if_neg hcond]
      rw [hLHS0]
      refine (Finset.sum_eq_zero (s := Finset.range (M + 1))
        (f := fun n4 => if p1.Prime ∧ Q1 p1 ∧ p2.Prime ∧ Q2 p1 p2 ∧ p3.Prime ∧
          Q3 p1 p2 p3 ∧ p1 * p2 * p3 * n4 = m then g p1 p2 p3 n4 else 0)
        fun n4 hn4 => ?_).symm
      have hnot : ¬ (p1.Prime ∧ Q1 p1 ∧ p2.Prime ∧ Q2 p1 p2 ∧ p3.Prime ∧
          Q3 p1 p2 p3 ∧ p1 * p2 * p3 * n4 = m) := by
        rintro ⟨-, -, -, -, -, -, hprod⟩
        apply hL
        have hpos1 : 0 < p1 := by have := hp1.two_le; omega
        have hpos2 : 0 < p2 := by have := hp2.two_le; omega
        have hpos3 : 0 < p3 := by have := hp3.two_le; omega
        obtain ⟨h1, h2, -⟩ := div_chain_lemma_z4m8 hprod hpos1 hpos2 hpos3
        refine ⟨⟨p2 * p3 * n4, by rw [← hprod]; ring⟩, ?_, ?_⟩
        · rw [h1]; exact ⟨p3 * n4, by ring⟩
        · rw [h2]; exact ⟨n4, rfl⟩
      rw [if_neg hnot]
  · have hLHS0 : (if p1.Prime ∧ Q1 p1 ∧ p2.Prime ∧ Q2 p1 p2 ∧ p3.Prime ∧
        Q3 p1 p2 p3 ∧ p1 ∣ m ∧ p2 ∣ (m / p1) ∧ p3 ∣ (m / p1 / p2)
        then g p1 p2 p3 (m / p1 / p2 / p3) else 0) = 0 := by
      have hcond : ¬ (p1.Prime ∧ Q1 p1 ∧ p2.Prime ∧ Q2 p1 p2 ∧ p3.Prime ∧
          Q3 p1 p2 p3 ∧ p1 ∣ m ∧ p2 ∣ (m / p1) ∧ p3 ∣ (m / p1 / p2)) := by
        tauto
      rw [if_neg hcond]
    rw [hLHS0]
    refine (Finset.sum_eq_zero (s := Finset.range (M + 1))
      (f := fun n4 => if p1.Prime ∧ Q1 p1 ∧ p2.Prime ∧ Q2 p1 p2 ∧ p3.Prime ∧
        Q3 p1 p2 p3 ∧ p1 * p2 * p3 * n4 = m then g p1 p2 p3 n4 else 0)
      fun n4 hn4 => ?_).symm
    have hnot : ¬ (p1.Prime ∧ Q1 p1 ∧ p2.Prime ∧ Q2 p1 p2 ∧ p3.Prime ∧
        Q3 p1 p2 p3 ∧ p1 * p2 * p3 * n4 = m) := by
      rintro ⟨h1, h2, h3, h4, h5, h6, -⟩
      exact hpre ⟨h1, h2, h3, h4, h5, h6⟩
    rw [if_neg hnot]

theorem nested_prime_sum_eq_tuple_sum_bound_z4m8 {m M : ℕ} (hm : m ≠ 0) (hM : m ≤ M)
    (A B : ℝ) (g : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ p1 ∈ m.primeFactors.filter (fun p : ℕ => A ≤ (p:ℝ) ∧ (p:ℝ) < B),
      ∑ p2 ∈ (m / p1).primeFactors.filter (fun p : ℕ => A ≤ (p:ℝ) ∧ (p:ℝ) < (p1:ℝ)),
        ∑ p3 ∈ (m / p1 / p2).primeFactors.filter (fun p : ℕ => A ≤ (p:ℝ) ∧ (p:ℝ) < (p2:ℝ)),
          g p1 p2 p3 (m / p1 / p2 / p3))
    = ∑ p1 ∈ Finset.range (M + 1), ∑ p2 ∈ Finset.range (M + 1),
        ∑ p3 ∈ Finset.range (M + 1), ∑ n4 ∈ Finset.range (M + 1),
          if p1.Prime ∧ A ≤ (p1:ℝ) ∧ (p1:ℝ) < B ∧
             p2.Prime ∧ A ≤ (p2:ℝ) ∧ (p2:ℝ) < (p1:ℝ) ∧
             p3.Prime ∧ A ≤ (p3:ℝ) ∧ (p3:ℝ) < (p2:ℝ) ∧
             p1 * p2 * p3 * n4 = m
          then g p1 p2 p3 n4 else 0 := by
  classical
  let Q1 : ℕ → Prop := fun p => A ≤ (p : ℝ) ∧ (p : ℝ) < B
  let Q2 : ℕ → ℕ → Prop := fun p1 p2 => A ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ)
  let Q3 : ℕ → ℕ → ℕ → Prop := fun p1 p2 p3 => A ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ)
  have hR : (∑ p1 ∈ Finset.range (M + 1), ∑ p2 ∈ Finset.range (M + 1),
        ∑ p3 ∈ Finset.range (M + 1), ∑ n4 ∈ Finset.range (M + 1),
          if p1.Prime ∧ A ≤ (p1:ℝ) ∧ (p1:ℝ) < B ∧
             p2.Prime ∧ A ≤ (p2:ℝ) ∧ (p2:ℝ) < (p1:ℝ) ∧
             p3.Prime ∧ A ≤ (p3:ℝ) ∧ (p3:ℝ) < (p2:ℝ) ∧
             p1 * p2 * p3 * n4 = m then g p1 p2 p3 n4 else 0)
      = ∑ p1 ∈ Finset.range (M + 1), ∑ p2 ∈ Finset.range (M + 1),
        ∑ p3 ∈ Finset.range (M + 1),
          if p1.Prime ∧ Q1 p1 ∧ p2.Prime ∧ Q2 p1 p2 ∧ p3.Prime ∧ Q3 p1 p2 p3 ∧
              p1 ∣ m ∧ p2 ∣ (m / p1) ∧ p3 ∣ (m / p1 / p2)
            then g p1 p2 p3 (m / p1 / p2 / p3) else 0 := by
    refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ =>
      Finset.sum_congr rfl fun p3 _ => ?_
    have h := tuple_cofactor_collapse_bound_z4m8 (m := m) (M := M) (p1 := p1) (p2 := p2) (p3 := p3)
      hm hM Q1 Q2 Q3 g
    simpa [Q1, Q2, Q3, and_assoc] using h.symm
  have hL : (∑ p1 ∈ m.primeFactors.filter (fun p : ℕ => A ≤ (p:ℝ) ∧ (p:ℝ) < B),
      ∑ p2 ∈ (m / p1).primeFactors.filter (fun p : ℕ => A ≤ (p:ℝ) ∧ (p:ℝ) < (p1:ℝ)),
        ∑ p3 ∈ (m / p1 / p2).primeFactors.filter (fun p : ℕ => A ≤ (p:ℝ) ∧ (p:ℝ) < (p2:ℝ)),
          g p1 p2 p3 (m / p1 / p2 / p3))
      = ∑ p1 ∈ Finset.range (M + 1),
          if p1.Prime ∧ p1 ∣ m ∧ Q1 p1 then
            (∑ p2 ∈ (m / p1).primeFactors.filter (Q2 p1),
              ∑ p3 ∈ (m / p1 / p2).primeFactors.filter (Q3 p1 p2),
                g p1 p2 p3 (m / p1 / p2 / p3))
          else 0 := by
    simpa [Q1, Q2, Q3] using sum_filter_primeFactors_eq_range_bound_z4m8 (m := m) (M := M) hm hM Q1
      (fun p1 => ∑ p2 ∈ (m / p1).primeFactors.filter (Q2 p1),
        ∑ p3 ∈ (m / p1 / p2).primeFactors.filter (Q3 p1 p2),
          g p1 p2 p3 (m / p1 / p2 / p3))
  have hmid : (∑ p1 ∈ Finset.range (M + 1),
        if p1.Prime ∧ p1 ∣ m ∧ Q1 p1 then
          (∑ p2 ∈ (m / p1).primeFactors.filter (Q2 p1),
            ∑ p3 ∈ (m / p1 / p2).primeFactors.filter (Q3 p1 p2),
              g p1 p2 p3 (m / p1 / p2 / p3))
        else 0)
      = ∑ p1 ∈ Finset.range (M + 1), ∑ p2 ∈ Finset.range (M + 1),
        ∑ p3 ∈ Finset.range (M + 1),
          if p1.Prime ∧ Q1 p1 ∧ p2.Prime ∧ Q2 p1 p2 ∧ p3.Prime ∧ Q3 p1 p2 p3 ∧
              p1 ∣ m ∧ p2 ∣ (m / p1) ∧ p3 ∣ (m / p1 / p2)
            then g p1 p2 p3 (m / p1 / p2 / p3) else 0 := by
    refine Finset.sum_congr rfl fun p1 hp1r => ?_
    by_cases hp1c : p1.Prime ∧ p1 ∣ m ∧ Q1 p1
    · rw [if_pos hp1c]
      have hpos1 : 0 < p1 := by have := hp1c.1.two_le; omega
      have hm1 : m / p1 ≠ 0 := by
        have h0 : 0 < m / p1 :=
          Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hp1c.2.1) hpos1
        omega
      have hM1 : m / p1 ≤ M := le_trans (Nat.div_le_self m p1) hM
      refine (sum_filter_primeFactors_eq_range_bound_z4m8 (m := m / p1) (M := M) hm1 hM1
        (Q2 p1) (fun p2 => ∑ p3 ∈ (m / p1 / p2).primeFactors.filter (Q3 p1 p2),
          g p1 p2 p3 (m / p1 / p2 / p3))).trans ?_
      refine Finset.sum_congr rfl fun p2 hp2r => ?_
      by_cases hp2c : p2.Prime ∧ p2 ∣ (m / p1) ∧ Q2 p1 p2
      · rw [if_pos hp2c]
        have hpos2 : 0 < p2 := by have := hp2c.1.two_le; omega
        have h0 : 0 < m / p1 :=
          Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hp1c.2.1) hpos1
        have hm2 : m / p1 / p2 ≠ 0 := by
          have : 0 < m / p1 / p2 := Nat.div_pos (Nat.le_of_dvd h0 hp2c.2.1) hpos2
          omega
        have hM2 : m / p1 / p2 ≤ M :=
          le_trans (Nat.div_le_self (m / p1) p2) hM1
        refine (sum_filter_primeFactors_eq_range_bound_z4m8 (m := m / p1 / p2) (M := M) hm2 hM2
          (Q3 p1 p2) (fun p3 => g p1 p2 p3 (m / p1 / p2 / p3))).trans ?_
        refine Finset.sum_congr rfl fun p3 hp3r => ?_
        have hcondiff : (p1.Prime ∧ Q1 p1 ∧ p2.Prime ∧ Q2 p1 p2 ∧ p3.Prime ∧ Q3 p1 p2 p3 ∧
              p1 ∣ m ∧ p2 ∣ (m / p1) ∧ p3 ∣ (m / p1 / p2))
            ↔ (p3.Prime ∧ p3 ∣ (m / p1 / p2) ∧ Q3 p1 p2 p3) := by
          constructor
          · rintro ⟨-, -, -, -, hp3, hq3, -, -, hd3⟩
            exact ⟨hp3, hd3, hq3⟩
          · rintro ⟨hp3, hd3, hq3⟩
            exact ⟨hp1c.1, hp1c.2.2, hp2c.1, hp2c.2.2, hp3, hq3,
              hp1c.2.1, hp2c.2.1, hd3⟩
        by_cases h3 : (p3.Prime ∧ p3 ∣ (m / p1 / p2) ∧ Q3 p1 p2 p3)
        · rw [if_pos h3, if_pos (hcondiff.mpr h3)]
        · rw [if_neg h3, if_neg (fun h => h3 (hcondiff.mp h))]
      · rw [if_neg hp2c]
        symm
        refine Finset.sum_eq_zero fun p3 _ => ?_
        have hCL : ¬ (p1.Prime ∧ Q1 p1 ∧ p2.Prime ∧ Q2 p1 p2 ∧ p3.Prime ∧
            Q3 p1 p2 p3 ∧ p1 ∣ m ∧ p2 ∣ (m / p1) ∧ p3 ∣ (m / p1 / p2)) := by
          tauto
        rw [if_neg hCL]
    · rw [if_neg hp1c]
      symm
      refine Finset.sum_eq_zero fun p2 _ => ?_
      refine Finset.sum_eq_zero fun p3 _ => ?_
      have hCL : ¬ (p1.Prime ∧ Q1 p1 ∧ p2.Prime ∧ Q2 p1 p2 ∧ p3.Prime ∧
          Q3 p1 p2 p3 ∧ p1 ∣ m ∧ p2 ∣ (m / p1) ∧ p3 ∣ (m / p1 / p2)) := by
        tauto
      rw [if_neg hCL]
  rw [hL, hmid, ← hR]

theorem sum_rightInterval_upperKept_tuple_sum_z4m8 {ε x : ℝ} (hx : 0 < x) (w : ℕ → ℂ) :
    (∑ m ∈ rightInterval ε x, (upperKept ε (x ^ ((11 : ℝ) / 20 + ε)) m : ℂ) * w m) =
      ∑ p1 ∈ Finset.range (⌊2 * x ^ ((11 : ℝ) / 20 + ε)⌋₊ + 1),
        ∑ p2 ∈ Finset.range (⌊2 * x ^ ((11 : ℝ) / 20 + ε)⌋₊ + 1),
          ∑ p3 ∈ Finset.range (⌊2 * x ^ ((11 : ℝ) / 20 + ε)⌋₊ + 1),
            ∑ n4 ∈ Finset.range (⌊2 * x ^ ((11 : ℝ) / 20 + ε)⌋₊ + 1),
              if p1.Prime ∧
                  (x ^ ((11 : ℝ) / 20 + ε)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
                    (p1 : ℝ) < (x ^ ((11 : ℝ) / 20 + ε)) ^ upperC4 ε ∧
                  p2.Prime ∧
                    (x ^ ((11 : ℝ) / 20 + ε)) ^ upperC1 ε ≤ (p2 : ℝ) ∧
                      (p2 : ℝ) < (p1 : ℝ) ∧
                  p3.Prime ∧
                    (x ^ ((11 : ℝ) / 20 + ε)) ^ upperC1 ε ≤ (p3 : ℝ) ∧
                      (p3 : ℝ) < (p2 : ℝ) ∧
                  p1 * p2 * p3 * n4 ∈ rightInterval ε x ∧
                  upperPrimeCovered ε
                    (Real.log (p1 : ℝ) / Real.log (x ^ ((11 : ℝ) / 20 + ε)))
                    (Real.log (p2 : ℝ) / Real.log (x ^ ((11 : ℝ) / 20 + ε)))
                    (Real.log (p3 : ℝ) / Real.log (x ^ ((11 : ℝ) / 20 + ε)))
                then ((upperRough n4 (p3 : ℝ) : ℝ) : ℂ) * w (p1 * p2 * p3 * n4) else 0 := by
  classical
  set Y : ℝ := x ^ ((11 : ℝ) / 20 + ε) with hYdef
  set M : ℕ := ⌊2 * Y⌋₊ with hMdef
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hx _
  set A : ℝ := Y ^ upperC1 ε with hAdef
  set B : ℝ := Y ^ upperC4 ε with hBdef
  set Q1 : ℕ → Prop := fun p => A ≤ (p : ℝ) ∧ (p : ℝ) < B with hQ1def
  set Q2 : ℕ → ℕ → Prop := fun p1 p2 => A ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ) with hQ2def
  set Q3 : ℕ → ℕ → ℕ → Prop :=
    fun p1 p2 p3 => A ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ) with hQ3def
  set G : ℕ → ℕ → ℕ → ℕ → ℂ := fun p1 p2 p3 n4 =>
    (if upperPrimeCovered ε
        (Real.log (p1 : ℝ) / Real.log Y)
        (Real.log (p2 : ℝ) / Real.log Y)
        (Real.log (p3 : ℝ) / Real.log Y)
      then ((upperRough n4 (p3 : ℝ) : ℝ) : ℂ) else 0) *
      w (p1 * p2 * p3 * n4) with hGdef
  have hpoint : ∀ m ∈ rightInterval ε x,
      (upperKept ε Y m : ℂ) * w m =
        ∑ p1 ∈ Finset.range (M + 1), ∑ p2 ∈ Finset.range (M + 1),
          ∑ p3 ∈ Finset.range (M + 1), ∑ n4 ∈ Finset.range (M + 1),
            if p1.Prime ∧ Q1 p1 ∧ p2.Prime ∧ Q2 p1 p2 ∧ p3.Prime ∧ Q3 p1 p2 p3 ∧
                p1 * p2 * p3 * n4 = m
              then ((if upperPrimeCovered ε
                  (Real.log (p1 : ℝ) / Real.log Y)
                  (Real.log (p2 : ℝ) / Real.log Y)
                  (Real.log (p3 : ℝ) / Real.log Y)
                then ((upperRough n4 (p3 : ℝ) : ℝ) : ℂ) else 0) *
                  w (p1 * p2 * p3 * n4)) else 0 := by
    intro m hm
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hm
    have hm0 : m ≠ 0 := by omega
    have hMle : m ≤ M := by
      rw [hMdef]
      exact le_trans hhi (Nat.floor_le (by positivity))
    have hbase := nested_prime_sum_eq_tuple_sum_bound_z4m8 (m := m) (M := M) hm0 hMle A B
      (fun p1 p2 p3 n4 =>
        (if upperPrimeCovered ε
          (Real.log (p1 : ℝ) / Real.log (Y))
          (Real.log (p2 : ℝ) / Real.log (Y))
          (Real.log (p3 : ℝ) / Real.log (Y))
          then ((upperRough n4 (p3 : ℝ) : ℝ) : ℂ) else 0) *
          w (p1 * p2 * p3 * n4))
    have hleft : (upperKept ε Y m : ℂ) * w m =
        (∑ p1 ∈ m.primeFactors.filter Q1,
          ∑ p2 ∈ (m / p1).primeFactors.filter (Q2 p1),
            ∑ p3 ∈ (m / p1 / p2).primeFactors.filter (Q3 p1 p2),
              (if upperPrimeCovered ε
                (Real.log (p1 : ℝ) / Real.log Y)
                (Real.log (p2 : ℝ) / Real.log Y)
                (Real.log (p3 : ℝ) / Real.log Y)
                then ((upperRough (m / p1 / p2 / p3) (p3 : ℝ) : ℝ) : ℂ) else 0) *
                w (p1 * p2 * p3 * (m / p1 / p2 / p3))) := by
      unfold upperKept
      simp only [Q1, Q2, Q3, A, B]
      simp_rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p1 hp1 => Finset.sum_congr rfl fun p2 hp2 =>
        Finset.sum_congr rfl fun p3 hp3 => ?_
      have hprod : p1 * p2 * p3 * (m / p1 / p2 / p3) = m :=
        mul_eq_of_primeFactors_chain_z4m8 (Finset.mem_filter.mp hp1).1
          (Finset.mem_filter.mp hp2).1 (Finset.mem_filter.mp hp3).1
      by_cases hcov : upperPrimeCovered ε
          (Real.log (p1 : ℝ) / Real.log Y)
          (Real.log (p2 : ℝ) / Real.log Y)
          (Real.log (p3 : ℝ) / Real.log Y)
      · simp [hcov, hprod]
      · simp [hcov]
    rw [hleft, hbase]
    refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ =>
      Finset.sum_congr rfl fun p3 _ => Finset.sum_congr rfl fun n4 _ => ?_
    simp [Q1, Q2, Q3, A, B, G, hQ1def, hQ2def, hQ3def, hGdef, and_assoc]
  calc (∑ m ∈ rightInterval ε x, (upperKept ε Y m : ℂ) * w m)
      = ∑ m ∈ rightInterval ε x,
          ∑ p1 ∈ Finset.range (M + 1), ∑ p2 ∈ Finset.range (M + 1),
            ∑ p3 ∈ Finset.range (M + 1), ∑ n4 ∈ Finset.range (M + 1),
              if p1.Prime ∧ Q1 p1 ∧ p2.Prime ∧ Q2 p1 p2 ∧ p3.Prime ∧ Q3 p1 p2 p3 ∧
                  p1 * p2 * p3 * n4 = m
                then ((if upperPrimeCovered ε
                    (Real.log (p1 : ℝ) / Real.log Y)
                    (Real.log (p2 : ℝ) / Real.log Y)
                    (Real.log (p3 : ℝ) / Real.log Y)
                  then ((upperRough n4 (p3 : ℝ) : ℝ) : ℂ) else 0) *
                    w (p1 * p2 * p3 * n4)) else 0 :=
        Finset.sum_congr rfl hpoint
    _ = ∑ p1 ∈ Finset.range (M + 1), ∑ p2 ∈ Finset.range (M + 1),
          ∑ p3 ∈ Finset.range (M + 1), ∑ n4 ∈ Finset.range (M + 1),
            ∑ m ∈ rightInterval ε x,
              if p1.Prime ∧ Q1 p1 ∧ p2.Prime ∧ Q2 p1 p2 ∧ p3.Prime ∧ Q3 p1 p2 p3 ∧
                  p1 * p2 * p3 * n4 = m
                then ((if upperPrimeCovered ε
                    (Real.log (p1 : ℝ) / Real.log Y)
                    (Real.log (p2 : ℝ) / Real.log Y)
                    (Real.log (p3 : ℝ) / Real.log Y)
                  then ((upperRough n4 (p3 : ℝ) : ℝ) : ℂ) else 0) *
                    w (p1 * p2 * p3 * n4)) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p2 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p3 _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ p1 ∈ Finset.range (M + 1), ∑ p2 ∈ Finset.range (M + 1),
          ∑ p3 ∈ Finset.range (M + 1), ∑ n4 ∈ Finset.range (M + 1),
            if p1.Prime ∧ Q1 p1 ∧ p2.Prime ∧ Q2 p1 p2 ∧ p3.Prime ∧ Q3 p1 p2 p3 ∧
                p1 * p2 * p3 * n4 ∈ rightInterval ε x
              then ((if upperPrimeCovered ε
                  (Real.log (p1 : ℝ) / Real.log Y)
                  (Real.log (p2 : ℝ) / Real.log Y)
                  (Real.log (p3 : ℝ) / Real.log Y)
                then ((upperRough n4 (p3 : ℝ) : ℝ) : ℂ) else 0) *
                  w (p1 * p2 * p3 * n4)) else 0 := by
        refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ =>
          Finset.sum_congr rfl fun p3 _ => Finset.sum_congr rfl fun n4 _ => ?_
        by_cases hbig : p1.Prime ∧ Q1 p1 ∧ p2.Prime ∧ Q2 p1 p2 ∧ p3.Prime ∧ Q3 p1 p2 p3
        · have hcollapse : (∑ m ∈ rightInterval ε x,
              if p1.Prime ∧ Q1 p1 ∧ p2.Prime ∧ Q2 p1 p2 ∧ p3.Prime ∧ Q3 p1 p2 p3 ∧
                  p1 * p2 * p3 * n4 = m
                then ((if upperPrimeCovered ε
                    (Real.log (p1 : ℝ) / Real.log Y)
                    (Real.log (p2 : ℝ) / Real.log Y)
                    (Real.log (p3 : ℝ) / Real.log Y)
                  then ((upperRough n4 (p3 : ℝ) : ℝ) : ℂ) else 0) *
                    w (p1 * p2 * p3 * n4)) else 0) =
              if p1 * p2 * p3 * n4 ∈ rightInterval ε x then
                ((if upperPrimeCovered ε
                    (Real.log (p1 : ℝ) / Real.log Y)
                    (Real.log (p2 : ℝ) / Real.log Y)
                    (Real.log (p3 : ℝ) / Real.log Y)
                  then ((upperRough n4 (p3 : ℝ) : ℝ) : ℂ) else 0) *
                  w (p1 * p2 * p3 * n4)) else 0 := by
            by_cases hP : p1 * p2 * p3 * n4 ∈ rightInterval ε x
            · rw [if_pos hP]
              have hsingle := Finset.sum_eq_single (s := rightInterval ε x)
                (f := fun m => if p1.Prime ∧ Q1 p1 ∧ p2.Prime ∧ Q2 p1 p2 ∧
                  p3.Prime ∧ Q3 p1 p2 p3 ∧ p1 * p2 * p3 * n4 = m
                  then ((if upperPrimeCovered ε
                      (Real.log (p1 : ℝ) / Real.log Y)
                      (Real.log (p2 : ℝ) / Real.log Y)
                      (Real.log (p3 : ℝ) / Real.log Y)
                    then ((upperRough n4 (p3 : ℝ) : ℝ) : ℂ) else 0) *
                      w (p1 * p2 * p3 * n4)) else 0)
                (a := p1 * p2 * p3 * n4)
                (fun m hm hne => by
                  have hnot : ¬ (p1.Prime ∧ Q1 p1 ∧ p2.Prime ∧ Q2 p1 p2 ∧
                      p3.Prime ∧ Q3 p1 p2 p3 ∧ p1 * p2 * p3 * n4 = m) := by
                    tauto
                  rw [if_neg hnot])
                (fun hnotmem => absurd hP hnotmem)
              rw [hsingle]
              refine if_pos ?_
              rcases hbig with ⟨h1, h2, h3, h4, h5, h6⟩
              exact ⟨h1, h2, h3, h4, h5, h6, rfl⟩
            · rw [if_neg hP]
              refine Finset.sum_eq_zero fun m hm => ?_
              have hnot : ¬ (p1.Prime ∧ Q1 p1 ∧ p2.Prime ∧ Q2 p1 p2 ∧ p3.Prime ∧
                  Q3 p1 p2 p3 ∧ p1 * p2 * p3 * n4 = m) := by
                rintro ⟨-, -, -, -, -, -, hPm⟩
                apply hP
                rw [hPm]; exact hm
              rw [if_neg hnot]
          rw [hcollapse]
          by_cases hP : p1 * p2 * p3 * n4 ∈ rightInterval ε x
          · have hcond : p1.Prime ∧ Q1 p1 ∧ p2.Prime ∧ Q2 p1 p2 ∧ p3.Prime ∧
                Q3 p1 p2 p3 ∧ p1 * p2 * p3 * n4 ∈ rightInterval ε x := by
              rcases hbig with ⟨h1, h2, h3, h4, h5, h6⟩
              exact ⟨h1, h2, h3, h4, h5, h6, hP⟩
            rw [if_pos hP, if_pos hcond]
          · have hcond : ¬ (p1.Prime ∧ Q1 p1 ∧ p2.Prime ∧ Q2 p1 p2 ∧ p3.Prime ∧
                Q3 p1 p2 p3 ∧ p1 * p2 * p3 * n4 ∈ rightInterval ε x) := by
              intro h; exact hP h.2.2.2.2.2.2
            rw [if_neg hP, if_neg hcond]
        · have hzero : (∑ m ∈ rightInterval ε x,
              if p1.Prime ∧ Q1 p1 ∧ p2.Prime ∧ Q2 p1 p2 ∧ p3.Prime ∧ Q3 p1 p2 p3 ∧
                  p1 * p2 * p3 * n4 = m
                then ((if upperPrimeCovered ε
                    (Real.log (p1 : ℝ) / Real.log Y)
                    (Real.log (p2 : ℝ) / Real.log Y)
                    (Real.log (p3 : ℝ) / Real.log Y)
                  then ((upperRough n4 (p3 : ℝ) : ℝ) : ℂ) else 0) *
                    w (p1 * p2 * p3 * n4)) else 0) = 0 := by
            refine Finset.sum_eq_zero fun m hm => ?_
            have hnot : ¬ (p1.Prime ∧ Q1 p1 ∧ p2.Prime ∧ Q2 p1 p2 ∧ p3.Prime ∧
                Q3 p1 p2 p3 ∧ p1 * p2 * p3 * n4 = m) := by
              rintro ⟨h1,h2,h3,h4,h5,h6,-⟩
              exact hbig ⟨h1,h2,h3,h4,h5,h6⟩
            rw [if_neg hnot]
          rw [hzero]
          have hcond : ¬ (p1.Prime ∧ Q1 p1 ∧ p2.Prime ∧ Q2 p1 p2 ∧ p3.Prime ∧
              Q3 p1 p2 p3 ∧ p1 * p2 * p3 * n4 ∈ rightInterval ε x) := by
            intro h
            exact hbig ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
          rw [if_neg hcond]
    _ = ∑ p1 ∈ Finset.range (M + 1), ∑ p2 ∈ Finset.range (M + 1),
          ∑ p3 ∈ Finset.range (M + 1), ∑ n4 ∈ Finset.range (M + 1),
            if p1.Prime ∧
                (x ^ ((11 : ℝ) / 20 + ε)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
                  (p1 : ℝ) < (x ^ ((11 : ℝ) / 20 + ε)) ^ upperC4 ε ∧
                p2.Prime ∧
                  (x ^ ((11 : ℝ) / 20 + ε)) ^ upperC1 ε ≤ (p2 : ℝ) ∧
                    (p2 : ℝ) < (p1 : ℝ) ∧
                p3.Prime ∧
                  (x ^ ((11 : ℝ) / 20 + ε)) ^ upperC1 ε ≤ (p3 : ℝ) ∧
                    (p3 : ℝ) < (p2 : ℝ) ∧
                p1 * p2 * p3 * n4 ∈ rightInterval ε x ∧
                upperPrimeCovered ε
                  (Real.log (p1 : ℝ) / Real.log (x ^ ((11 : ℝ) / 20 + ε)))
                  (Real.log (p2 : ℝ) / Real.log (x ^ ((11 : ℝ) / 20 + ε)))
                  (Real.log (p3 : ℝ) / Real.log (x ^ ((11 : ℝ) / 20 + ε)))
              then ((upperRough n4 (p3 : ℝ) : ℝ) : ℂ) * w (p1 * p2 * p3 * n4) else 0 := by
        simp [Y, M, A, B, Q1, Q2, Q3, hMdef, hAdef, hBdef, hQ1def, hQ2def, hQ3def, and_assoc, ite_and]

theorem log_ge_sub_one_div_z4m8 {x : ℝ} (hx : 0 < x) :
    (x - 1) / x ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  have hx' : x ≠ 0 := hx.ne'
  have hfield : x⁻¹ - 1 = (1 - x) / x := by field_simp
  rw [hfield] at h
  have h1 : (1 - x) / x = -((x - 1) / x) := by ring
  linarith

theorem log_one_add_bounds_z4m8 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 10) :
    u / 2 ≤ Real.log (1 + u) ∧ Real.log (1 + u) ≤ u := by
  have hpos : 0 < 1 + u := by linarith
  constructor
  · have h := log_ge_sub_one_div_z4m8 hpos
    have heq : (1 + u - 1) / (1 + u) = u / (1 + u) := by ring
    rw [heq] at h
    have hge : u / 2 ≤ u / (1 + u) := by
      have hu : 0 ≤ u := hu0
      have he : u / (1 + u) - u / 2 = u * (1 - u) / (2 * (1 + u)) := by
        field_simp
        ring
      have hnn : 0 ≤ u * (1 - u) / (2 * (1 + u)) := by
        apply div_nonneg
        · exact mul_nonneg hu (by linarith)
        · positivity
      linarith
    linarith
  · have h := Real.log_le_sub_one_of_pos hpos
    linarith

theorem harmonic_icc_le_log_add_one_z4m8 (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
      by_cases hN : N = 0
      · subst hN; simp
      · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
        have hsplit : (∑ n ∈ Finset.Icc 1 (N + 1), (1 : ℝ) / n) =
            (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n) + (1 : ℝ) / ((N + 1 : ℕ) : ℝ) := by
          rw [Finset.sum_Icc_succ_top (a := 1) (b := N) (by omega) (fun n : ℕ => (1 : ℝ) / n)]
        rw [hsplit]
        have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
        have hstep : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ≤
            Real.log ((N + 1 : ℕ) : ℝ) - Real.log (N : ℝ) := by
          have hxpos : 0 < ((N + 1 : ℕ) : ℝ) / (N : ℝ) := by positivity
          have h := log_ge_sub_one_div_z4m8 hxpos
          have heq : ((((N + 1 : ℕ) : ℝ) / (N : ℝ)) - 1) /
              (((N + 1 : ℕ) : ℝ) / (N : ℝ)) = (1 : ℝ) / ((N + 1 : ℕ) : ℝ) := by
            have hN0 : (N : ℝ) ≠ 0 := by positivity
            have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hN0, hN1]
            push_cast
            ring
          rw [heq, Real.log_div (by positivity) (by positivity)] at h
          exact h
        calc (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n) + (1 : ℝ) / ((N + 1 : ℕ) : ℝ)
            ≤ (1 + Real.log (N : ℝ)) +
                (Real.log ((N + 1 : ℕ) : ℝ) - Real.log (N : ℝ)) := by
              exact add_le_add ih hstep
          _ = 1 + Real.log ((N + 1 : ℕ) : ℝ) := by ring

theorem harmonic_floor_le_log_add_one_z4m8 {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) / n) ≤ 1 + Real.log x := by
  have h := harmonic_icc_le_log_add_one_z4m8 ⌊x⌋₊
  have hx0 : 0 < x := by linarith
  have hfloor1 : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
    exact_mod_cast (show 1 ≤ ⌊x⌋₊ from (Nat.one_le_floor_iff x).mpr hx)
  have hmono : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x := by
    exact Real.log_le_log (by linarith) (Nat.floor_le hx0.le)
  linarith

theorem harmonic_short_interval_le_z4m8 {U V : ℝ} (hU : 0 < U) (hUV : U ≤ V) :
    (∑ n ∈ Finset.Ioc ⌊U⌋₊ ⌊V⌋₊, (1 : ℝ) / n) ≤ V / U - 1 + 1 / U := by
  have hsum : (∑ n ∈ Finset.Ioc ⌊U⌋₊ ⌊V⌋₊, (1 : ℝ) / n) ≤
      ((Finset.Ioc ⌊U⌋₊ ⌊V⌋₊).card : ℝ) * (1 / U) := by
    calc (∑ n ∈ Finset.Ioc ⌊U⌋₊ ⌊V⌋₊, (1 : ℝ) / n)
        ≤ ∑ _n ∈ Finset.Ioc ⌊U⌋₊ ⌊V⌋₊, (1 / U) := by
          apply Finset.sum_le_sum
          intro n hn
          have hmem := Finset.mem_Ioc.mp hn
          have hUn : U ≤ (n : ℝ) := by
            have hfloor : (⌊U⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt hmem.1
            have hlt : U < (⌊U⌋₊ : ℝ) + 1 := by
              have := Nat.sub_one_lt_floor U
              linarith
            linarith
          exact one_div_le_one_div_of_le hU hUn
      _ = ((Finset.Ioc ⌊U⌋₊ ⌊V⌋₊).card : ℝ) * (1 / U) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hle_floor : ⌊U⌋₊ ≤ ⌊V⌋₊ := Nat.floor_le_floor hUV
  have hcard_nat : (Finset.Ioc ⌊U⌋₊ ⌊V⌋₊).card = ⌊V⌋₊ - ⌊U⌋₊ := by
    rw [Finset.card_Ioc_eq_card_Icc_sub_one]
    simp
    omega
  have hcard_cast : ((Finset.Ioc ⌊U⌋₊ ⌊V⌋₊).card : ℝ) =
      (⌊V⌋₊ : ℝ) - (⌊U⌋₊ : ℝ) := by
    rw [hcard_nat]
    exact Nat.cast_sub hle_floor
  have h2 : (⌊V⌋₊ : ℝ) ≤ V := Nat.floor_le (by linarith)
  have h3 : U - 1 < (⌊U⌋₊ : ℝ) := Nat.sub_one_lt_floor U
  have hcardle : ((Finset.Ioc ⌊U⌋₊ ⌊V⌋₊).card : ℝ) ≤ V - U + 1 := by
    rw [hcard_cast]
    linarith
  have hmul := mul_le_mul_of_nonneg_right hcardle (by positivity : 0 ≤ 1 / U)
  have heq : (V - U + 1) * (1 / U) = V / U - 1 + 1 / U := by
    field_simp [hU.ne']
  linarith

theorem power_beats_log_z4m8 {x η A'' : ℝ} (hx : 1 < x) (hη : 0 < η) (hA'' : 1 ≤ A'')
    (ht : max ((4 * A'' / η) ^ 2) (2 * Real.log 2 / η) ≤ Real.log x) :
    2 * Real.log x ^ A'' ≤ x ^ η := by
  have hx0 : 0 < x := by linarith
  set t : ℝ := Real.log x with htdef
  have ht0 : 0 < t := Real.log_pos hx
  have h1 : (4 * A'' / η) ^ 2 ≤ t := le_trans (le_max_left _ _) ht
  have h2 : 2 * Real.log 2 / η ≤ t := le_trans (le_max_right _ _) ht
  have hsA : 0 ≤ 4 * A'' / η := by positivity
  have hsqrt : 4 * A'' / η ≤ Real.sqrt t := by
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq hsA] at this
  have hA_le : A'' ≤ η * Real.sqrt t / 4 := by
    have := mul_le_mul_of_nonneg_right hsqrt hη.le
    field_simp [hη.ne'] at this ⊢
    nlinarith [this]
  have hlog2_le : Real.log 2 ≤ η * t / 2 := by
    have := mul_le_mul_of_nonneg_right h2 hη.le
    field_simp [hη.ne'] at this
    nlinarith [this]
  have hlogt : Real.log t ≤ 2 * Real.sqrt t := by
    by_cases ht1 : 1 ≤ t
    · have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
      have := Real.log_le_sub_one_of_pos hs
      have htsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
      have hlogeq : Real.log t = 2 * Real.log (Real.sqrt t) := by
        have : t = Real.sqrt t ^ 2 := by rw [htsq]
        conv_lhs => rw [this]
        rw [Real.log_pow]
        norm_num
      rw [hlogeq]
      nlinarith [this, hs]
    · have htlt : t < 1 := lt_of_not_ge ht1
      have hneg : Real.log t ≤ 0 := Real.log_nonpos ht0.le htlt.le
      have hsnonneg : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
      nlinarith
  have hAlogt : A'' * Real.log t ≤ η * t / 2 := by
    have hA0 : 0 ≤ A'' := by linarith
    have hs0 : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
    have hprod1 : A'' * Real.log t ≤ A'' * (2 * Real.sqrt t) :=
      mul_le_mul_of_nonneg_left hlogt hA0
    have hprod2 : A'' * (2 * Real.sqrt t) ≤ (η * Real.sqrt t / 4) * (2 * Real.sqrt t) := by
      apply mul_le_mul_of_nonneg_right hA_le
      positivity
    have heq : (η * Real.sqrt t / 4) * (2 * Real.sqrt t) = η * t / 2 := by
      have htsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
      nlinarith [htsq]
    linarith
  have hexp := Real.exp_le_exp.mpr (show Real.log 2 + A'' * Real.log t ≤ η * t by linarith)
  have hleft : 2 * t ^ A'' = Real.exp (Real.log 2 + A'' * Real.log t) := by
    rw [Real.rpow_def_of_pos ht0, mul_comm (Real.log t) A'', Real.exp_add,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hright : x ^ η = Real.exp (η * t) := by
    rw [Real.rpow_def_of_pos hx0, ← htdef, mul_comm]
  rw [hleft, hright]
  exact hexp

theorem upperC1_pos_z4m8 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) : 0 < upperC1 ε := by
  unfold upperC1
  norm_num at hε8 ⊢
  try linarith

theorem upperC1_le_quarter_z4m8 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    upperC1 ε ≤ 1 / 4 := by
  unfold upperC1
  norm_num at hε8 ⊢
  try linarith

theorem upperC1_ge_tenth_z4m8 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    1 / 10 ≤ upperC1 ε := by
  unfold upperC1
  norm_num at hε8 ⊢
  try linarith

theorem upperC4_le_half_z4m8 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    upperC4 ε ≤ 1 / 2 := by
  unfold upperC4
  norm_num at hε8 ⊢
  try linarith

theorem grid_rho_le_z4m8 {Y δ : ℝ} {N : ℕ} (hY : 1 < Y) (hδ : 0 < δ) (hN : 0 < N)
    (hR : Real.log Y / Real.log (1 + δ) ≤ 2 * (N : ℝ)) :
    Y ^ ((1 : ℝ) / (N : ℝ)) ≤ (1 + δ) ^ 2 := by
  have hY0 : 0 < Y := by linarith
  have h1δ : 0 < 1 + δ := by linarith
  have hlogY : 0 < Real.log Y := Real.log_pos hY
  have hlog1δ : 0 < Real.log (1 + δ) := Real.log_pos (by linarith : (1 : ℝ) < 1 + δ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hle : Real.log Y ≤ (2 * Real.log (1 + δ)) * (N : ℝ) := by
    have := (div_le_iff₀ hlog1δ).mp hR
    linarith
  have hdiv : Real.log Y / (N : ℝ) ≤ 2 * Real.log (1 + δ) := by
    rw [div_le_iff₀ hNpos]
    linarith
  have hlogL : Real.log (Y ^ ((1 : ℝ) / (N : ℝ))) = Real.log Y / (N : ℝ) := by
    rw [Real.log_rpow hY0]
    field_simp [hNpos.ne']
  have hlogR : Real.log ((1 + δ) ^ 2) = 2 * Real.log (1 + δ) := by
    rw [Real.log_pow]
    norm_num
  have hposL : 0 < Y ^ ((1 : ℝ) / (N : ℝ)) := Real.rpow_pos_of_pos hY0 _
  have hposR : 0 < (1 + δ) ^ 2 := by positivity
  rw [← Real.log_le_log_iff hposL hposR, hlogL, hlogR]
  exact hdiv

theorem cell_sum_le_z4m8 {F G δ : ℝ} (hF : 0 < F) (hFG : F ≤ G)
    (hG : G ≤ (1 + 3 * δ) * F) (hFbig : 1 / δ ≤ F) (hδ : 0 < δ)
    (S : Finset ℕ) (hS : ∀ n ∈ S, F ≤ (n : ℝ) ∧ (n : ℝ) < G) :
    ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ≤ 6 * δ := by
  have hG0 : 0 < G := lt_of_lt_of_le hF hFG
  have hsub : S ⊆ Finset.Icc ⌊F⌋₊ ⌊G⌋₊ := by
    intro n hn
    obtain ⟨hnF, hnG⟩ := hS n hn
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · have h := Nat.le_floor (le_trans (Nat.floor_le hF.le) hnF)
      simpa using h
    · have h := Nat.le_floor (le_of_lt hnG)
      simpa using h
  have hfloors : ⌊F⌋₊ ≤ ⌊G⌋₊ := Nat.le_floor
    (le_trans (Nat.floor_le hF.le) hFG)
  have hcardNat : S.card ≤ ⌊G⌋₊ - ⌊F⌋₊ + 1 := by
    have h1 := Finset.card_le_card hsub
    have h2 : (Finset.Icc ⌊F⌋₊ ⌊G⌋₊).card = ⌊G⌋₊ - ⌊F⌋₊ + 1 := by
      simp
      omega
    omega
  have hcard : (S.card : ℝ) ≤ G - F + 2 := by
    have hcast : ((⌊G⌋₊ - ⌊F⌋₊ + 1 : ℕ) : ℝ) =
        (⌊G⌋₊ : ℝ) - (⌊F⌋₊ : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hfloors, Nat.cast_one]
    have h1 : (S.card : ℝ) ≤ (⌊G⌋₊ : ℝ) - (⌊F⌋₊ : ℝ) + 1 := by
      calc (S.card : ℝ) ≤ ((⌊G⌋₊ - ⌊F⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hcardNat
        _ = _ := hcast
    have h2 : (⌊G⌋₊ : ℝ) ≤ G := Nat.floor_le hG0.le
    have h3 : F - 1 < (⌊F⌋₊ : ℝ) := Nat.sub_one_lt_floor F
    linarith
  have hterm : ∀ n ∈ S, (1 : ℝ) / (n : ℝ) ≤ (1 : ℝ) / F := by
    intro n hn
    have hnF := (hS n hn).1
    exact one_div_le_one_div_of_le hF hnF
  have hsum : ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ≤ (S.card : ℝ) * (1 / F) := by
    calc ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ≤ ∑ _n ∈ S, (1 : ℝ) / F := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * (1 / F) := by rw [Finset.sum_const, nsmul_eq_mul]
  have h1F : 1 / F ≤ δ := by
    rw [div_le_iff₀ hF]
    rw [div_le_iff₀ hδ] at hFbig
    linarith
  calc ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ≤ (S.card : ℝ) * (1 / F) := hsum
    _ ≤ (G - F + 2) * (1 / F) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = G / F - 1 + 2 / F := by field_simp [hF.ne']; try ring
    _ ≤ 3 * δ + 2 * δ := by
        have hGF : G / F ≤ 1 + 3 * δ := by
          rw [div_le_iff₀ hF]
          linarith
        have h2F : 2 / F ≤ 2 * δ := by
          have h := mul_le_mul_of_nonneg_left h1F (by norm_num : (0:ℝ) ≤ 2)
          rw [show (2 : ℝ) / F = 2 * (1 / F) by ring]
          exact h
        linarith
    _ = 5 * δ := by ring
    _ ≤ 6 * δ := by linarith

theorem rightInterval_bounds_z4m8 {ε x : ℝ} (hx : 0 < x) {m : ℕ}
    (hm : m ∈ rightInterval ε x) :
    x ^ ((11 : ℝ) / 20 + ε) < (m : ℝ) ∧
      (m : ℝ) ≤ 2 * x ^ ((11 : ℝ) / 20 + ε) ∧ 1 ≤ m := by
  unfold rightInterval at hm
  obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hm
  have hYpos : 0 < x ^ ((11 : ℝ) / 20 + ε) := Real.rpow_pos_of_pos hx _
  have h3 : x ^ ((11 : ℝ) / 20 + ε) < (⌊x ^ ((11 : ℝ) / 20 + ε)⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have h4 : (⌊2 * x ^ ((11 : ℝ) / 20 + ε)⌋₊ : ℝ) ≤ 2 * x ^ ((11 : ℝ) / 20 + ε) :=
    Nat.floor_le (by positivity)
  have hmcast : ((⌊x ^ ((11 : ℝ) / 20 + ε)⌋₊ : ℕ) : ℝ) < (m : ℝ) := by
    exact_mod_cast h1
  have hmcast1 : ((⌊x ^ ((11 : ℝ) / 20 + ε)⌋₊ : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt h1 : (⌊x ^ ((11 : ℝ) / 20 + ε)⌋₊ : ℕ) + 1 ≤ m)
  have hm2 : (m : ℝ) ≤ (⌊2 * x ^ ((11 : ℝ) / 20 + ε)⌋₊ : ℝ) := by exact_mod_cast h2
  refine ⟨by linarith, by linarith, ?_⟩
  have : (⌊x ^ ((11 : ℝ) / 20 + ε)⌋₊ : ℕ) < m := h1
  omega

theorem cmp_const_z4m8 {ε lo1 lo2 lo3 h β1 β2 β3 : ℝ}
    (hh : 0 < h)
    (hβ1 : |β1 - lo1| ≤ h) (hβ2 : |β2 - lo2| ≤ h) (hβ3 : |β3 - lo3| ≤ h)
    (hsafe : ∀ c1 c2 c3 : ℤ,
      (|c1| ≤ 7 ∧ |c2| ≤ 7 ∧ |c3| ≤ 7 ∧ (c1, c2, c3) ≠ (0, 0, 0)) →
      ∀ k : ℝ,
        (k = 0 ∨ k = 1 / 2 ∨ k = upperC1 ε ∨
          k = (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε ∨
          k = 2 * (1 / 16 - 1 / 10 ^ 5) - ε ∨
          k = 2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ∨
          k = 2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) →
        21 * h < |(c1 : ℝ) * lo1 + (c2 : ℝ) * lo2 + (c3 : ℝ) * lo3 - k|)
    (c1 c2 c3 : ℤ) (hc1 : |c1| ≤ 7) (hc2 : |c2| ≤ 7) (hc3 : |c3| ≤ 7)
    (k : ℝ)
    (hk : k = 0 ∨ k = 1 / 2 ∨ k = upperC1 ε ∨
      k = (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε ∨
      k = 2 * (1 / 16 - 1 / 10 ^ 5) - ε ∨
      k = 2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ∨
      k = 2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) :
    (((c1 : ℝ) * β1 + (c2 : ℝ) * β2 + (c3 : ℝ) * β3 ≤ k) ↔
        ((c1 : ℝ) * lo1 + (c2 : ℝ) * lo2 + (c3 : ℝ) * lo3 ≤ k)) ∧
      ((k ≤ (c1 : ℝ) * β1 + (c2 : ℝ) * β2 + (c3 : ℝ) * β3) ↔
        (k ≤ (c1 : ℝ) * lo1 + (c2 : ℝ) * lo2 + (c3 : ℝ) * lo3)) := by
  set Lβ : ℝ := (c1 : ℝ) * β1 + (c2 : ℝ) * β2 + (c3 : ℝ) * β3 with hLβdef
  set Llo : ℝ := (c1 : ℝ) * lo1 + (c2 : ℝ) * lo2 + (c3 : ℝ) * lo3 with hLlodef
  have hc1r : |(c1 : ℝ)| ≤ 7 := by
    rw [abs_le]
    constructor
    · exact_mod_cast (abs_le.mp hc1).1
    · exact_mod_cast (abs_le.mp hc1).2
  have hc2r : |(c2 : ℝ)| ≤ 7 := by
    rw [abs_le]
    constructor
    · exact_mod_cast (abs_le.mp hc2).1
    · exact_mod_cast (abs_le.mp hc2).2
  have hc3r : |(c3 : ℝ)| ≤ 7 := by
    rw [abs_le]
    constructor
    · exact_mod_cast (abs_le.mp hc3).1
    · exact_mod_cast (abs_le.mp hc3).2
  have hb1 : |(c1 : ℝ) * (β1 - lo1)| ≤ 7 * h := by
    rw [abs_mul]
    exact mul_le_mul hc1r hβ1 (abs_nonneg _) (by norm_num)
  have hb2 : |(c2 : ℝ) * (β2 - lo2)| ≤ 7 * h := by
    rw [abs_mul]
    exact mul_le_mul hc2r hβ2 (abs_nonneg _) (by norm_num)
  have hb3 : |(c3 : ℝ) * (β3 - lo3)| ≤ 7 * h := by
    rw [abs_mul]
    exact mul_le_mul hc3r hβ3 (abs_nonneg _) (by norm_num)
  have hdiff : |Lβ - Llo| ≤ 21 * h := by
    have heq : Lβ - Llo = (c1 : ℝ) * (β1 - lo1) + (c2 : ℝ) * (β2 - lo2) +
        (c3 : ℝ) * (β3 - lo3) := by
      rw [hLβdef, hLlodef]
      ring
    rw [heq]
    have h12 : |(c1 : ℝ) * (β1 - lo1) + (c2 : ℝ) * (β2 - lo2)| ≤
        |(c1 : ℝ) * (β1 - lo1)| + |(c2 : ℝ) * (β2 - lo2)| := abs_add_le _ _
    have h123 := abs_add_le ((c1 : ℝ) * (β1 - lo1) + (c2 : ℝ) * (β2 - lo2))
      ((c3 : ℝ) * (β3 - lo3))
    linarith
  by_cases hzero : c1 = 0 ∧ c2 = 0 ∧ c3 = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hzero
    simp [Lβ, Llo]
  · have hne : (c1, c2, c3) ≠ (0, 0, 0) := by
      intro h
      exact hzero (by simpa using h)
    have hgap := hsafe c1 c2 c3 ⟨hc1, hc2, hc3, hne⟩ k hk
    have hLlo_le : Llo - 21 * h ≤ Lβ := by linarith [(abs_le.mp hdiff).1]
    have hLβ_le : Lβ ≤ Llo + 21 * h := by linarith [(abs_le.mp hdiff).2]
    by_cases hpos : 0 ≤ Llo - k
    · have habs : |Llo - k| = Llo - k := abs_of_nonneg hpos
      rw [habs] at hgap
      constructor
      · constructor <;> intro h <;> linarith
      · constructor <;> intro h <;> linarith
    · have hneg : Llo - k < 0 := lt_of_not_ge hpos
      have habs : |Llo - k| = -(Llo - k) := abs_of_neg hneg
      rw [habs] at hgap
      constructor
      · constructor <;> intro h <;> linarith
      · constructor <;> intro h <;> linarith

theorem abs_cmp_z4m8 {ε lo1 lo2 lo3 h β1 β2 β3 : ℝ}
    (hh : 0 < h)
    (hβ1 : |β1 - lo1| ≤ h) (hβ2 : |β2 - lo2| ≤ h) (hβ3 : |β3 - lo3| ≤ h)
    (hsafe : ∀ c1 c2 c3 : ℤ,
      (|c1| ≤ 7 ∧ |c2| ≤ 7 ∧ |c3| ≤ 7 ∧ (c1, c2, c3) ≠ (0, 0, 0)) →
      ∀ k : ℝ,
        (k = 0 ∨ k = 1 / 2 ∨ k = upperC1 ε ∨
          k = (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε ∨
          k = 2 * (1 / 16 - 1 / 10 ^ 5) - ε ∨
          k = 2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ∨
          k = 2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) →
        21 * h < |(c1 : ℝ) * lo1 + (c2 : ℝ) * lo2 + (c3 : ℝ) * lo3 - k|)
    (c1 c2 c3 : ℤ) (hc1 : |c1| ≤ 7) (hc2 : |c2| ≤ 7) (hc3 : |c3| ≤ 7)
    (k d : ℝ)
    (hplus : k + d = 0 ∨ k + d = 1 / 2 ∨ k + d = upperC1 ε ∨
      k + d = (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε ∨
      k + d = 2 * (1 / 16 - 1 / 10 ^ 5) - ε ∨
      k + d = 2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ∨
      k + d = 2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε))
    (hminus : k - d = 0 ∨ k - d = 1 / 2 ∨ k - d = upperC1 ε ∨
      k - d = (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε ∨
      k - d = 2 * (1 / 16 - 1 / 10 ^ 5) - ε ∨
      k - d = 2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ∨
      k - d = 2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) :
    |((c1 : ℝ) * β1 + (c2 : ℝ) * β2 + (c3 : ℝ) * β3) - k| ≤ d ↔
      |((c1 : ℝ) * lo1 + (c2 : ℝ) * lo2 + (c3 : ℝ) * lo3) - k| ≤ d := by
  have h1 := (cmp_const_z4m8 hh hβ1 hβ2 hβ3 hsafe c1 c2 c3 hc1 hc2 hc3 (k + d) hplus).1
  have h2 := (cmp_const_z4m8 hh hβ1 hβ2 hβ3 hsafe c1 c2 c3 hc1 hc2 hc3 (k - d) hminus).2
  rw [abs_le, abs_le]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hlo' : k - d ≤ (c1 : ℝ) * β1 + (c2 : ℝ) * β2 + (c3 : ℝ) * β3 := by linarith
    have hhi' : (c1 : ℝ) * β1 + (c2 : ℝ) * β2 + (c3 : ℝ) * β3 ≤ k + d := by linarith
    exact ⟨by linarith [h2.mp hlo'], by linarith [h1.mp hhi']⟩
  · rintro ⟨hlo, hhi⟩
    have hlo' : k - d ≤ (c1 : ℝ) * lo1 + (c2 : ℝ) * lo2 + (c3 : ℝ) * lo3 := by linarith
    have hhi' : (c1 : ℝ) * lo1 + (c2 : ℝ) * lo2 + (c3 : ℝ) * lo3 ≤ k + d := by linarith
    exact ⟨by linarith [h2.mpr hlo'], by linarith [h1.mpr hhi']⟩

theorem cmp_affine_z4m8 {ε lo1 lo2 lo3 h β1 β2 β3 : ℝ}
    (hh : 0 < h)
    (hβ1 : |β1 - lo1| ≤ h) (hβ2 : |β2 - lo2| ≤ h) (hβ3 : |β3 - lo3| ≤ h)
    (hsafe : ∀ c1 c2 c3 : ℤ,
      (|c1| ≤ 7 ∧ |c2| ≤ 7 ∧ |c3| ≤ 7 ∧ (c1, c2, c3) ≠ (0, 0, 0)) →
      ∀ k : ℝ,
        (k = 0 ∨ k = 1 / 2 ∨ k = upperC1 ε ∨
          k = (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε ∨
          k = 2 * (1 / 16 - 1 / 10 ^ 5) - ε ∨
          k = 2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ∨
          k = 2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) →
        21 * h < |(c1 : ℝ) * lo1 + (c2 : ℝ) * lo2 + (c3 : ℝ) * lo3 - k|)
    (m1 m2 m3 n1 n2 n3 : ℤ)
    (hd1 : |m1 - n1| ≤ 7) (hd2 : |m2 - n2| ≤ 7) (hd3 : |m3 - n3| ≤ 7) :
    (((m1 : ℝ) * β1 + (m2 : ℝ) * β2 + (m3 : ℝ) * β3) ≤
        ((n1 : ℝ) * β1 + (n2 : ℝ) * β2 + (n3 : ℝ) * β3)) ↔
      (((m1 : ℝ) * lo1 + (m2 : ℝ) * lo2 + (m3 : ℝ) * lo3) ≤
        ((n1 : ℝ) * lo1 + (n2 : ℝ) * lo2 + (n3 : ℝ) * lo3)) := by
  set Mβ : ℝ := (m1 : ℝ) * β1 + (m2 : ℝ) * β2 + (m3 : ℝ) * β3 with hMβ
  set Nβ : ℝ := (n1 : ℝ) * β1 + (n2 : ℝ) * β2 + (n3 : ℝ) * β3 with hNβ
  set Mlo : ℝ := (m1 : ℝ) * lo1 + (m2 : ℝ) * lo2 + (m3 : ℝ) * lo3 with hMlo
  set Nlo : ℝ := (n1 : ℝ) * lo1 + (n2 : ℝ) * lo2 + (n3 : ℝ) * lo3 with hNlo
  have h := (cmp_const_z4m8 hh hβ1 hβ2 hβ3 hsafe (m1 - n1) (m2 - n2) (m3 - n3)
    hd1 hd2 hd3 0 (Or.inl rfl)).1
  have hβeq : Mβ - Nβ =
      (((m1 - n1 : ℤ) : ℝ) * β1 + ((m2 - n2 : ℤ) : ℝ) * β2 + ((m3 - n3 : ℤ) : ℝ) * β3) := by
    rw [hMβ, hNβ]
    push_cast
    ring
  have hloeq : Mlo - Nlo =
      (((m1 - n1 : ℤ) : ℝ) * lo1 + ((m2 - n2 : ℤ) : ℝ) * lo2 +
        ((m3 - n3 : ℤ) : ℝ) * lo3) := by
    rw [hMlo, hNlo]
    push_cast
    ring
  constructor
  · intro hle
    have hsub : Mβ - Nβ ≤ 0 := by linarith
    have hlin : ((m1 - n1 : ℤ) : ℝ) * β1 + ((m2 - n2 : ℤ) : ℝ) * β2 +
        ((m3 - n3 : ℤ) : ℝ) * β3 ≤ 0 := by rwa [← hβeq]
    have hlo0 := h.mp hlin
    have hlolin : Mlo - Nlo ≤ 0 := by rwa [hloeq]
    linarith
  · intro hle
    have hsub : Mlo - Nlo ≤ 0 := by linarith
    have hlin : ((m1 - n1 : ℤ) : ℝ) * lo1 + ((m2 - n2 : ℤ) : ℝ) * lo2 +
        ((m3 - n3 : ℤ) : ℝ) * lo3 ≤ 0 := by rwa [← hloeq]
    have hβ0 := h.mpr hlin
    have hβlin : Mβ - Nβ ≤ 0 := by rwa [hβeq]
    linarith

theorem abs_int_sub_le_seven_z4m8 {a b : ℤ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a - b| ≤ 7 := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  rw [abs_le]
  constructor <;> omega

theorem abs_int_two_sub_le_seven_z4m8 {a b : ℤ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |2 * b - a| ≤ 7 := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  rw [abs_le]
  constructor <;> omega

theorem abs_int_four_three_le_seven_z4m8 {a b : ℤ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |4 * a + 3 * b| ≤ 7 := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  rw [abs_le]
  constructor <;> omega

theorem abs_int_four_one_le_seven_z4m8 {a b : ℤ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |4 * a + b| ≤ 7 := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  rw [abs_le]
  constructor <;> omega

theorem pairRegion_const_z4m8 {ε lo1 lo2 lo3 h β1 β2 β3 : ℝ}
    (hh : 0 < h)
    (hβ1 : |β1 - lo1| ≤ h) (hβ2 : |β2 - lo2| ≤ h) (hβ3 : |β3 - lo3| ≤ h)
    (hsafe : ∀ c1 c2 c3 : ℤ,
      (|c1| ≤ 7 ∧ |c2| ≤ 7 ∧ |c3| ≤ 7 ∧ (c1, c2, c3) ≠ (0, 0, 0)) →
      ∀ k : ℝ,
        (k = 0 ∨ k = 1 / 2 ∨ k = upperC1 ε ∨
          k = (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε ∨
          k = 2 * (1 / 16 - 1 / 10 ^ 5) - ε ∨
          k = 2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ∨
          k = 2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) →
        21 * h < |(c1 : ℝ) * lo1 + (c2 : ℝ) * lo2 + (c3 : ℝ) * lo3 - k|)
    (m1 m2 m3 n1 n2 n3 : ℤ)
    (hm1 : |m1| ≤ 1) (hm2 : |m2| ≤ 1) (hm3 : |m3| ≤ 1)
    (hn1 : |n1| ≤ 1) (hn2 : |n2| ≤ 1) (hn3 : |n3| ≤ 1) :
    upperPairRegion ε ((m1 : ℝ) * β1 + (m2 : ℝ) * β2 + (m3 : ℝ) * β3)
        ((n1 : ℝ) * β1 + (n2 : ℝ) * β2 + (n3 : ℝ) * β3) ↔
      upperPairRegion ε ((m1 : ℝ) * lo1 + (m2 : ℝ) * lo2 + (m3 : ℝ) * lo3)
        ((n1 : ℝ) * lo1 + (n2 : ℝ) * lo2 + (n3 : ℝ) * lo3) := by
  set Mb : ℝ := (m1 : ℝ) * β1 + (m2 : ℝ) * β2 + (m3 : ℝ) * β3 with hMb
  set Nb : ℝ := (n1 : ℝ) * β1 + (n2 : ℝ) * β2 + (n3 : ℝ) * β3 with hNb
  set Ml : ℝ := (m1 : ℝ) * lo1 + (m2 : ℝ) * lo2 + (m3 : ℝ) * lo3 with hMl
  set Nl : ℝ := (n1 : ℝ) * lo1 + (n2 : ℝ) * lo2 + (n3 : ℝ) * lo3 with hNl
  have hd1 : |n1 - m1| ≤ 7 := abs_int_sub_le_seven_z4m8 hn1 hm1
  have hd2 : |n2 - m2| ≤ 7 := abs_int_sub_le_seven_z4m8 hn2 hm2
  have hd3 : |n3 - m3| ≤ 7 := abs_int_sub_le_seven_z4m8 hn3 hm3
  have hNleMraw := cmp_affine_z4m8 hh hβ1 hβ2 hβ3 hsafe n1 n2 n3 m1 m2 m3 hd1 hd2 hd3
  have hNleM : (Nb ≤ Mb ↔ Nl ≤ Ml) := by
    simpa only [hMb, hNb, hMl, hNl] using hNleMraw
  have hMleHalfRaw := (cmp_const_z4m8 hh hβ1 hβ2 hβ3 hsafe m1 m2 m3 (by linarith [hm1]) (by linarith [hm2]) (by linarith [hm3])
    (1 / 2) (by simp)).1
  have hMleHalf : (Mb ≤ 1 / 2 ↔ Ml ≤ 1 / 2) := by
    simpa only [hMb, hMl] using hMleHalfRaw
  have hC1leNRaw := (cmp_const_z4m8 hh hβ1 hβ2 hβ3 hsafe n1 n2 n3 (by linarith [hn1]) (by linarith [hn2]) (by linarith [hn3])
    ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε)
    (by simp [upperC1])).2
  have hC1leN : (((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) ≤ Nb ↔
      ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) ≤ Nl) := by
    simpa only [hNb, hNl] using hC1leNRaw
  have hNlec2Raw := (cmp_const_z4m8 hh hβ1 hβ2 hβ3 hsafe n1 n2 n3 (by linarith [hn1]) (by linarith [hn2]) (by linarith [hn3])
    ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) (by simp)).1
  have hNlec2 : (Nb ≤ (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε ↔
      Nl ≤ (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) := by
    simpa only [hNb, hNl] using hNlec2Raw
  have hMlec2Raw := (cmp_const_z4m8 hh hβ1 hβ2 hβ3 hsafe m1 m2 m3 (by linarith [hm1]) (by linarith [hm2]) (by linarith [hm3])
    ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) (by simp)).1
  have hMlec2 : (Mb ≤ (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε ↔
      Ml ≤ (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) := by
    simpa only [hMb, hMl] using hMlec2Raw
  have hcA1 : |2 * n1 - m1| ≤ 7 := abs_int_two_sub_le_seven_z4m8 hm1 hn1
  have hcA2 : |2 * n2 - m2| ≤ 7 := abs_int_two_sub_le_seven_z4m8 hm2 hn2
  have hcA3 : |2 * n3 - m3| ≤ 7 := abs_int_two_sub_le_seven_z4m8 hm3 hn3
  have h2nmRaw := (cmp_const_z4m8 hh hβ1 hβ2 hβ3 hsafe
    (2 * n1 - m1) (2 * n2 - m2) (2 * n3 - m3) hcA1 hcA2 hcA3
    (2 * (1 / 16 - 1 / 10 ^ 5) - ε) (by simp)).1
  have heβA : (((2 * n1 - m1 : ℤ) : ℝ) * β1 + ((2 * n2 - m2 : ℤ) : ℝ) * β2 +
      ((2 * n3 - m3 : ℤ) : ℝ) * β3) = 2 * Nb - Mb := by
    rw [hNb, hMb]; push_cast; ring
  have helA : (((2 * n1 - m1 : ℤ) : ℝ) * lo1 + ((2 * n2 - m2 : ℤ) : ℝ) * lo2 +
      ((2 * n3 - m3 : ℤ) : ℝ) * lo3) = 2 * Nl - Ml := by
    rw [hNl, hMl]; push_cast; ring
  have h2nm : (2 * Nb - 2 * (1 / 16 - 1 / 10 ^ 5) + ε ≤ Mb ↔
      2 * Nl - 2 * (1 / 16 - 1 / 10 ^ 5) + ε ≤ Ml) := by
    have hlin : (2 * Nb - Mb ≤ 2 * (1 / 16 - 1 / 10 ^ 5) - ε ↔
        2 * Nl - Ml ≤ 2 * (1 / 16 - 1 / 10 ^ 5) - ε) := by
      rw [← heβA, ← helA]
      exact h2nmRaw
    have hb : (2 * Nb - 2 * (1 / 16 - 1 / 10 ^ 5) + ε ≤ Mb ↔
        2 * Nb - Mb ≤ 2 * (1 / 16 - 1 / 10 ^ 5) - ε) := by
      constructor <;> intro hh <;> linarith
    have hl : (2 * Nl - 2 * (1 / 16 - 1 / 10 ^ 5) + ε ≤ Ml ↔
        2 * Nl - Ml ≤ 2 * (1 / 16 - 1 / 10 ^ 5) - ε) := by
      constructor <;> intro hh <;> linarith
    exact hb.trans (hlin.trans hl.symm)
  have hcB1 : |4 * m1 + 3 * n1| ≤ 7 := abs_int_four_three_le_seven_z4m8 hm1 hn1
  have hcB2 : |4 * m2 + 3 * n2| ≤ 7 := abs_int_four_three_le_seven_z4m8 hm2 hn2
  have hcB3 : |4 * m3 + 3 * n3| ≤ 7 := abs_int_four_three_le_seven_z4m8 hm3 hn3
  have h43Raw := abs_cmp_z4m8 hh hβ1 hβ2 hβ3 hsafe
    (4 * m1 + 3 * n1) (4 * m2 + 3 * n2) (4 * m3 + 3 * n3) hcB1 hcB2 hcB3
    2 (2 * (1 / 16 - 1 / 10 ^ 5) - ε) (by simp) (by simp)
  have heβB : (((4 * m1 + 3 * n1 : ℤ) : ℝ) * β1 +
      ((4 * m2 + 3 * n2 : ℤ) : ℝ) * β2 + ((4 * m3 + 3 * n3 : ℤ) : ℝ) * β3) =
      4 * Mb + 3 * Nb := by
    rw [hMb, hNb]; push_cast; ring
  have helB : (((4 * m1 + 3 * n1 : ℤ) : ℝ) * lo1 +
      ((4 * m2 + 3 * n2 : ℤ) : ℝ) * lo2 + ((4 * m3 + 3 * n3 : ℤ) : ℝ) * lo3) =
      4 * Ml + 3 * Nl := by
    rw [hMl, hNl]; push_cast; ring
  have h43 : |4 * Mb + 3 * Nb - 2| ≤ 2 * (1 / 16 - 1 / 10 ^ 5) - ε ↔
      |4 * Ml + 3 * Nl - 2| ≤ 2 * (1 / 16 - 1 / 10 ^ 5) - ε := by
    simpa only [heβB, helB] using h43Raw
  have hcC1 : |4 * m1 + n1| ≤ 7 := abs_int_four_one_le_seven_z4m8 hm1 hn1
  have hcC2 : |4 * m2 + n2| ≤ 7 := abs_int_four_one_le_seven_z4m8 hm2 hn2
  have hcC3 : |4 * m3 + n3| ≤ 7 := abs_int_four_one_le_seven_z4m8 hm3 hn3
  have h41Raw := abs_cmp_z4m8 hh hβ1 hβ2 hβ3 hsafe
    (4 * m1 + n1) (4 * m2 + n2) (4 * m3 + n3) hcC1 hcC2 hcC3
    2 (2 * (1 / 16 - 1 / 10 ^ 5) - ε) (by simp) (by simp)
  have heβC : (((4 * m1 + n1 : ℤ) : ℝ) * β1 + ((4 * m2 + n2 : ℤ) : ℝ) * β2 +
      ((4 * m3 + n3 : ℤ) : ℝ) * β3) = 4 * Mb + Nb := by
    rw [hMb, hNb]; push_cast; ring
  have helC : (((4 * m1 + n1 : ℤ) : ℝ) * lo1 + ((4 * m2 + n2 : ℤ) : ℝ) * lo2 +
      ((4 * m3 + n3 : ℤ) : ℝ) * lo3) = 4 * Ml + Nl := by
    rw [hMl, hNl]; push_cast; ring
  have h41 : |4 * Mb + Nb - 2| ≤ 2 * (1 / 16 - 1 / 10 ^ 5) - ε ↔
      |4 * Ml + Nl - 2| ≤ 2 * (1 / 16 - 1 / 10 ^ 5) - ε := by
    simpa only [heβC, helC] using h41Raw
  unfold upperPairRegion
  simp only [hNleM, hMleHalf, hC1leN, hNlec2, hMlec2, h2nm, h43, h41]

theorem upperPrimeCovered_const_z4m8 {ε lo1 lo2 lo3 h β1 β2 β3 : ℝ}
    (hh : 0 < h)
    (hβ1 : |β1 - lo1| ≤ h) (hβ2 : |β2 - lo2| ≤ h) (hβ3 : |β3 - lo3| ≤ h)
    (hsafe : ∀ c1 c2 c3 : ℤ,
      (|c1| ≤ 7 ∧ |c2| ≤ 7 ∧ |c3| ≤ 7 ∧ (c1, c2, c3) ≠ (0, 0, 0)) →
      ∀ k : ℝ,
        (k = 0 ∨ k = 1 / 2 ∨ k = upperC1 ε ∨
          k = (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε ∨
          k = 2 * (1 / 16 - 1 / 10 ^ 5) - ε ∨
          k = 2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ∨
          k = 2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) →
        21 * h < |(c1 : ℝ) * lo1 + (c2 : ℝ) * lo2 + (c3 : ℝ) * lo3 - k|) :
    upperPrimeCovered ε β1 β2 β3 ↔ upperPrimeCovered ε lo1 lo2 lo3 := by
  have mk : ∀ (m1 m2 m3 n1 n2 n3 : ℤ),
      |m1| ≤ 1 → |m2| ≤ 1 → |m3| ≤ 1 → |n1| ≤ 1 → |n2| ≤ 1 → |n3| ≤ 1 →
      (upperPairRegion ε ((m1 : ℝ) * β1 + (m2 : ℝ) * β2 + (m3 : ℝ) * β3)
          ((n1 : ℝ) * β1 + (n2 : ℝ) * β2 + (n3 : ℝ) * β3) ↔
        upperPairRegion ε ((m1 : ℝ) * lo1 + (m2 : ℝ) * lo2 + (m3 : ℝ) * lo3)
          ((n1 : ℝ) * lo1 + (n2 : ℝ) * lo2 + (n3 : ℝ) * lo3)) :=
    fun m1 m2 m3 n1 n2 n3 hm1 hm2 hm3 hn1 hn2 hn3 =>
      pairRegion_const_z4m8 hh hβ1 hβ2 hβ3 hsafe m1 m2 m3 n1 n2 n3
        hm1 hm2 hm3 hn1 hn2 hn3
  have g0 : upperPairRegion ε β1 β2 ↔ upperPairRegion ε lo1 lo2 := by
    simpa using mk 1 0 0 0 1 0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have g1 : upperPairRegion ε β2 β1 ↔ upperPairRegion ε lo2 lo1 := by
    simpa using mk 0 1 0 1 0 0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have g2 : upperPairRegion ε β1 β3 ↔ upperPairRegion ε lo1 lo3 := by
    simpa using mk 1 0 0 0 0 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have g3 : upperPairRegion ε β3 β1 ↔ upperPairRegion ε lo3 lo1 := by
    simpa using mk 0 0 1 1 0 0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have g4 : upperPairRegion ε β2 β3 ↔ upperPairRegion ε lo2 lo3 := by
    simpa using mk 0 1 0 0 0 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have g5 : upperPairRegion ε β3 β2 ↔ upperPairRegion ε lo3 lo2 := by
    simpa using mk 0 0 1 0 1 0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have g6 : upperPairRegion ε (β1 + β2) β3 ↔ upperPairRegion ε (lo1 + lo2) lo3 := by
    simpa using mk 1 1 0 0 0 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have g7 : upperPairRegion ε β3 (β1 + β2) ↔ upperPairRegion ε lo3 (lo1 + lo2) := by
    simpa using mk 0 0 1 1 1 0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have g8 : upperPairRegion ε (β1 + β3) β2 ↔ upperPairRegion ε (lo1 + lo3) lo2 := by
    simpa using mk 1 0 1 0 1 0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have g9 : upperPairRegion ε β2 (β1 + β3) ↔ upperPairRegion ε lo2 (lo1 + lo3) := by
    simpa using mk 0 1 0 1 0 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have g10 : upperPairRegion ε (β2 + β3) β1 ↔ upperPairRegion ε (lo2 + lo3) lo1 := by
    simpa using mk 0 1 1 1 0 0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have g11 : upperPairRegion ε β1 (β2 + β3) ↔ upperPairRegion ε lo1 (lo2 + lo3) := by
    simpa using mk 1 0 0 0 1 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  unfold upperPrimeCovered
  simp only [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11]

theorem nat_interval_card_le_z4m8 {L U : ℝ} (hLU : U - L ≤ 42)
    (S : Finset ℕ) (hS : ∀ n ∈ S, L ≤ (n : ℝ) ∧ (n : ℝ) ≤ U) :
    S.card ≤ 44 := by
  classical
  rcases S.eq_empty_or_nonempty with hE | ⟨n0, hn0⟩
  · simp [hE]
  · have hn0L := (hS n0 hn0).1
    have hn0U := (hS n0 hn0).2
    have hn0nn : (0 : ℝ) ≤ (n0 : ℝ) := Nat.cast_nonneg n0
    have hUnn : 0 ≤ U := le_trans hn0nn hn0U
    have hLU0 : max L 0 ≤ U := max_le (le_trans hn0L hn0U) hUnn
    have hw : U - max L 0 ≤ 42 := by
      by_cases hL : 0 ≤ L
      · rw [max_eq_left hL]; exact hLU
      · rw [max_eq_right (le_of_not_ge hL)]; linarith
    have hsub : S ⊆ Finset.Icc ⌊max L 0⌋₊ ⌊U⌋₊ := by
      intro n hn
      have hnL := (hS n hn).1
      have hnU := (hS n hn).2
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · have hmaxn : max L 0 ≤ (n : ℝ) := max_le hnL (Nat.cast_nonneg n)
        have hle : ((⌊max L 0⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) :=
          le_trans (Nat.floor_le (le_max_right _ _)) hmaxn
        exact_mod_cast hle
      · exact Nat.le_floor hnU
    have hfl : ((⌊max L 0⌋₊ : ℕ) : ℝ) ≤ U :=
      le_trans (Nat.floor_le (le_max_right _ _)) hLU0
    have hfloors_le : ⌊max L 0⌋₊ ≤ ⌊U⌋₊ := Nat.le_floor hfl
    have hcardIcc : (Finset.Icc ⌊max L 0⌋₊ ⌊U⌋₊).card = ⌊U⌋₊ - ⌊max L 0⌋₊ + 1 := by
      simp
      omega
    have hcard1 : S.card ≤ ⌊U⌋₊ - ⌊max L 0⌋₊ + 1 := by
      rw [← hcardIcc]
      exact Finset.card_le_card hsub
    have hfloorU : (⌊U⌋₊ : ℝ) ≤ U := Nat.floor_le hUnn
    have hfloorL : max L 0 - 1 < (⌊max L 0⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have hdiff_real : (⌊U⌋₊ : ℝ) - (⌊max L 0⌋₊ : ℝ) < 43 := by linarith
    have hdiffNat : ⌊U⌋₊ - ⌊max L 0⌋₊ ≤ 43 := by
      have hcast : ((⌊U⌋₊ - ⌊max L 0⌋₊ : ℕ) : ℝ) =
          (⌊U⌋₊ : ℝ) - (⌊max L 0⌋₊ : ℝ) := by
        rw [Nat.cast_sub hfloors_le]
      have hlt : (⌊U⌋₊ - ⌊max L 0⌋₊ : ℕ) < 44 := by
        have : ((⌊U⌋₊ - ⌊max L 0⌋₊ : ℕ) : ℝ) < 44 := by rw [hcast]; linarith
        exact_mod_cast this
      omega
    omega

theorem one_var_filter_card_le_z4m8 {N : ℕ} (a : ℤ) (ha : a ≠ 0) (T : ℝ) :
    ((Finset.range N).filter (fun j : ℕ => |(a : ℝ) * (j : ℝ) - T| ≤ 21)).card ≤ 44 := by
  classical
  by_cases hpos : 0 < (a : ℝ)
  · have hain : 0 < a := by exact_mod_cast hpos
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hain
    apply nat_interval_card_le_z4m8 (L := (T - 21) / (a : ℝ)) (U := (T + 21) / (a : ℝ))
    · have hw : (T + 21) / (a : ℝ) - (T - 21) / (a : ℝ) = 42 / (a : ℝ) := by
        field_simp [hpos.ne']; ring
      rw [hw, div_le_iff₀ hpos]
      linarith
    · intro j hj
      have hmem := Finset.mem_filter.mp hj
      have hle := abs_le.mp hmem.2
      constructor
      · rw [div_le_iff₀ hpos]
        linarith
      · rw [le_div_iff₀ hpos]
        linarith
  · have hare : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    have haneg : (a : ℝ) < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hare
    have hnegint : a < 0 := by exact_mod_cast haneg
    have hneg1 : (1 : ℝ) ≤ -(a : ℝ) := by
      have : (1 : ℤ) ≤ -a := by omega
      exact_mod_cast this
    apply nat_interval_card_le_z4m8 (L := (T + 21) / (a : ℝ)) (U := (T - 21) / (a : ℝ))
    · have hw : (T - 21) / (a : ℝ) - (T + 21) / (a : ℝ) = 42 / (-(a : ℝ)) := by
        field_simp [haneg.ne']; ring
      rw [hw, div_le_iff₀ (by linarith : (0 : ℝ) < -(a : ℝ))]
      linarith
    · intro j hj
      have hmem := Finset.mem_filter.mp hj
      have hle := abs_le.mp hmem.2
      constructor
      · rw [div_le_iff_of_neg haneg]
        -- (T+21)/a ≤ j ↔ j*a ≤ T+21? careful multiply negative flips
        linarith
      · rw [le_div_iff_of_neg haneg]
        linarith

theorem triple_first_card_le_z4m8 {N : ℕ}
    (a b c : ℤ) (ha : a ≠ 0) (k : ℝ) :
    (((((Finset.range N ×ˢ Finset.range N) ×ˢ Finset.range N).filter
        (fun p : (ℕ × ℕ) × ℕ =>
          |(a : ℝ) * (p.1.1 : ℝ) + (b : ℝ) * (p.1.2 : ℝ) + (c : ℝ) * (p.2 : ℝ)
            - k * (N : ℝ)| ≤ 21)).card : ℕ) : ℝ) ≤ 44 * (N : ℝ) ^ 2 := by
  classical
  set R : Finset ℕ := Finset.range N with hR
  set T : Finset ((ℕ × ℕ) × ℕ) := (R ×ˢ R) ×ˢ R with hT
  set Q : Finset ((ℕ × ℕ) × ℕ) := T.filter (fun p : (ℕ × ℕ) × ℕ =>
      |(a : ℝ) * (p.1.1 : ℝ) + (b : ℝ) * (p.1.2 : ℝ) + (c : ℝ) * (p.2 : ℝ)
        - k * (N : ℝ)| ≤ 21) with hQ
  let G : ((ℕ × ℕ) × ℕ) → ℕ × ℕ := fun p => (p.1.2, p.2)
  have hmaps : (Q : Set ((ℕ × ℕ) × ℕ)).MapsTo G ↑(R ×ˢ R) := by
    intro p hp
    have hTp : p ∈ T := (Finset.mem_filter.mp hp).1
    rw [hT, Finset.mem_product] at hTp
    obtain ⟨h12, h3⟩ := hTp
    rw [Finset.mem_product] at h12
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨h12.2, h3⟩)
  have hcard := Finset.card_eq_sum_card_fiberwise (f := G) (s := Q) (t := R ×ˢ R) hmaps
  have hfiber : ∀ b ∈ R ×ˢ R,
      (((Q.filter (fun p : (ℕ × ℕ) × ℕ => G p = b)).card : ℕ) : ℝ) ≤ 44 := by
    intro b hb
    rcases b with ⟨j2, j3⟩
    obtain ⟨hj2, hj3⟩ := Finset.mem_product.mp hb
    set U : Finset ℕ := R.filter (fun j1 : ℕ =>
        |(a : ℝ) * (j1 : ℝ) - (k * (N : ℝ) - (b : ℝ) * (j2 : ℝ) - (c : ℝ) * (j3 : ℝ))|
          ≤ 21) with hUdef
    have hUcard : U.card ≤ 44 := by
      have h1 := one_var_filter_card_le_z4m8 (N := N) a ha
        (k * (N : ℝ) - (b : ℝ) * (j2 : ℝ) - (c : ℝ) * (j3 : ℝ))
      simpa only [U, R] using h1
    let f : ((ℕ × ℕ) × ℕ) → ℕ := fun p => p.1.1
    have hinj : Set.InjOn f (Q.filter (fun p : (ℕ × ℕ) × ℕ => G p = (j2, j3)) : Set _) := by
      intro p hp q hq heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
      rcases p with ⟨⟨p1, p2⟩, p3⟩
      rcases q with ⟨⟨q1, q2⟩, q3⟩
      simp only [G, Prod.mk.injEq] at hp hq
      simp only [f] at heq
      obtain ⟨hp2, hp3⟩ := hp.2
      obtain ⟨hq2, hq3⟩ := hq.2
      subst hp2; subst hp3; subst hq2; subst hq3; subst heq
      rfl
    have himg : (Q.filter (fun p : (ℕ × ℕ) × ℕ => G p = (j2, j3))).image f ⊆ U := by
      intro j hj
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
      simp only [Finset.mem_filter] at hp
      have hpQ : p ∈ Q := hp.1
      have hpG : G p = (j2, j3) := hp.2
      have hpT : p ∈ T := (Finset.mem_filter.mp hpQ).1
      have hpcond := (Finset.mem_filter.mp hpQ).2
      rcases p with ⟨⟨p1, p2⟩, p3⟩
      simp only [G, Prod.mk.injEq] at hpG
      obtain ⟨hp2, hp3⟩ := hpG
      have hp1R : p1 ∈ R := by
        rw [hT, Finset.mem_product, Finset.mem_product] at hpT
        exact hpT.1.1
      refine Finset.mem_filter.mpr ⟨hp1R, ?_⟩
      have heq : (a : ℝ) * (p1 : ℝ) -
            (k * (N : ℝ) - (b : ℝ) * (j2 : ℝ) - (c : ℝ) * (j3 : ℝ)) =
          (a : ℝ) * (p1 : ℝ) + (b : ℝ) * (j2 : ℝ) + (c : ℝ) * (j3 : ℝ)
            - k * (N : ℝ) := by ring
      rw [heq]
      simpa [hp2, hp3] using hpcond
    have hle : (Q.filter (fun p : (ℕ × ℕ) × ℕ => G p = (j2, j3))).card ≤ U.card := by
      calc (Q.filter (fun p : (ℕ × ℕ) × ℕ => G p = (j2, j3))).card
          = ((Q.filter (fun p : (ℕ × ℕ) × ℕ => G p = (j2, j3))).image f).card :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ U.card := Finset.card_le_card himg
    have hleR : (((Q.filter (fun p : (ℕ × ℕ) × ℕ => G p = (j2, j3))).card : ℕ) : ℝ) ≤
        (U.card : ℝ) := by exact_mod_cast hle
    have hUR : (U.card : ℝ) ≤ 44 := by exact_mod_cast hUcard
    exact le_trans hleR hUR
  have hsumle : (∑ b ∈ R ×ˢ R,
      (((Q.filter (fun p : (ℕ × ℕ) × ℕ => G p = b)).card : ℕ) : ℝ)) ≤
      ((R ×ˢ R).card : ℝ) * 44 := by
    calc (∑ b ∈ R ×ˢ R,
          (((Q.filter (fun p : (ℕ × ℕ) × ℕ => G p = b)).card : ℕ) : ℝ))
        ≤ ∑ _b ∈ R ×ˢ R, (44 : ℝ) := Finset.sum_le_sum hfiber
      _ = ((R ×ˢ R).card : ℝ) * 44 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcardconv : (Q.card : ℝ) = (∑ b ∈ R ×ˢ R,
      (((Q.filter (fun p : (ℕ × ℕ) × ℕ => G p = b)).card : ℕ) : ℝ)) := by
    rw [hcard]
    push_cast
    rfl
  have hRcard : ((R ×ˢ R).card : ℝ) = (N : ℝ) ^ 2 := by
    simp [R, Finset.card_product]
    ring
  have hQle : (Q.card : ℝ) ≤ 44 * (N : ℝ) ^ 2 := by
    calc (Q.card : ℝ) = _ := hcardconv
      _ ≤ ((R ×ˢ R).card : ℝ) * 44 := hsumle
      _ = 44 * (N : ℝ) ^ 2 := by rw [hRcard]; ring
  simpa only [Q, T, R] using hQle

theorem triple_swap12_card_z4m8 {N : ℕ} (a b c : ℤ) (k : ℝ) :
    (((Finset.range N ×ˢ Finset.range N) ×ˢ Finset.range N).filter
        (fun p : (ℕ × ℕ) × ℕ =>
          |(a : ℝ) * (p.1.1 : ℝ) + (b : ℝ) * (p.1.2 : ℝ) + (c : ℝ) * (p.2 : ℝ)
            - k * (N : ℝ)| ≤ 21)).card =
      (((Finset.range N ×ˢ Finset.range N) ×ˢ Finset.range N).filter
        (fun p : (ℕ × ℕ) × ℕ =>
          |(b : ℝ) * (p.1.1 : ℝ) + (a : ℝ) * (p.1.2 : ℝ) + (c : ℝ) * (p.2 : ℝ)
            - k * (N : ℝ)| ≤ 21)).card := by
  classical
  set R : Finset ℕ := Finset.range N with hR
  set T : Finset ((ℕ × ℕ) × ℕ) := (R ×ˢ R) ×ˢ R with hT
  let f : ((ℕ × ℕ) × ℕ) → ((ℕ × ℕ) × ℕ) := fun p => ((p.1.2, p.1.1), p.2)
  have hf : Function.Involutive f := by
    intro p; rcases p with ⟨⟨x, y⟩, z⟩; rfl
  refine Finset.card_bij (fun p _ => f p) ?_ ?_ ?_
  · intro p hp
    rcases p with ⟨⟨x, y⟩, z⟩
    simp only [T, R, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    obtain ⟨⟨⟨hx, hy⟩, hz⟩, hcond⟩ := hp
    refine ⟨⟨⟨hy, hx⟩, hz⟩, ?_⟩
    simpa [f, add_comm, add_left_comm, add_assoc] using hcond
  · intro p hp q hq hpq
    have h1 := congrArg f hpq
    rw [hf p, hf q] at h1
    exact h1
  · intro p hp
    refine ⟨f p, ?_, hf p⟩
    rcases p with ⟨⟨x, y⟩, z⟩
    simp only [T, R, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    obtain ⟨⟨⟨hx, hy⟩, hz⟩, hcond⟩ := hp
    refine ⟨⟨⟨hy, hx⟩, hz⟩, ?_⟩
    simpa [f, add_comm, add_left_comm, add_assoc] using hcond

theorem triple_swap13_card_z4m8 {N : ℕ} (a b c : ℤ) (k : ℝ) :
    (((Finset.range N ×ˢ Finset.range N) ×ˢ Finset.range N).filter
        (fun p : (ℕ × ℕ) × ℕ =>
          |(a : ℝ) * (p.1.1 : ℝ) + (b : ℝ) * (p.1.2 : ℝ) + (c : ℝ) * (p.2 : ℝ)
            - k * (N : ℝ)| ≤ 21)).card =
      (((Finset.range N ×ˢ Finset.range N) ×ˢ Finset.range N).filter
        (fun p : (ℕ × ℕ) × ℕ =>
          |(c : ℝ) * (p.1.1 : ℝ) + (b : ℝ) * (p.1.2 : ℝ) + (a : ℝ) * (p.2 : ℝ)
            - k * (N : ℝ)| ≤ 21)).card := by
  classical
  set R : Finset ℕ := Finset.range N with hR
  set T : Finset ((ℕ × ℕ) × ℕ) := (R ×ˢ R) ×ˢ R with hT
  let f : ((ℕ × ℕ) × ℕ) → ((ℕ × ℕ) × ℕ) := fun p => ((p.2, p.1.2), p.1.1)
  have hf : Function.Involutive f := by
    intro p; rcases p with ⟨⟨x, y⟩, z⟩; rfl
  refine Finset.card_bij (fun p _ => f p) ?_ ?_ ?_
  · intro p hp
    rcases p with ⟨⟨x, y⟩, z⟩
    simp only [T, R, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    obtain ⟨⟨⟨hx, hy⟩, hz⟩, hcond⟩ := hp
    refine ⟨⟨⟨hz, hy⟩, hx⟩, ?_⟩
    simpa [f, add_comm, add_left_comm, add_assoc] using hcond
  · intro p hp q hq hpq
    have h1 := congrArg f hpq
    rw [hf p, hf q] at h1
    exact h1
  · intro p hp
    refine ⟨f p, ?_, hf p⟩
    rcases p with ⟨⟨x, y⟩, z⟩
    simp only [T, R, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    obtain ⟨⟨⟨hx, hy⟩, hz⟩, hcond⟩ := hp
    refine ⟨⟨⟨hz, hy⟩, hx⟩, ?_⟩
    simpa [f, add_comm, add_left_comm, add_assoc] using hcond

theorem linear_form_triple_card_le_z4m8 {N : ℕ}
    (a b c : ℤ) (habc : (a, b, c) ≠ (0, 0, 0)) (k : ℝ) :
    (((((Finset.range N ×ˢ Finset.range N) ×ˢ Finset.range N).filter
        (fun p : (ℕ × ℕ) × ℕ =>
          |(a : ℝ) * (p.1.1 : ℝ) + (b : ℝ) * (p.1.2 : ℝ) + (c : ℝ) * (p.2 : ℝ)
            - k * (N : ℝ)| ≤ 21)).card : ℕ) : ℝ) ≤ 44 * (N : ℝ) ^ 2 := by
  by_cases ha : a ≠ 0
  · exact triple_first_card_le_z4m8 a b c ha k
  · have ha0 : a = 0 := by omega
    subst a
    by_cases hb : b ≠ 0
    · rw [triple_swap12_card_z4m8 (a := 0) (b := b) (c := c) (k := k)]
      have h1 := triple_first_card_le_z4m8 (N := N) b 0 c hb k
      simpa using h1
    · have hb0 : b = 0 := by omega
      subst b
      have hc : c ≠ 0 := by
        intro hc0
        apply habc
        simp [hc0]
      rw [triple_swap13_card_z4m8 (a := 0) (b := 0) (c := c) (k := k)]
      have h1 := triple_first_card_le_z4m8 (N := N) c 0 0 hc k
      simpa using h1

theorem dirPoly_product_pair_z4m8 {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ)
    (A B : Finset ℕ) {F : ℝ} (hF : 0 < F)
    (hApos : ∀ a ∈ A, 0 < a) (hBpos : ∀ b ∈ B, 0 < b)
    (hwin : ∀ a ∈ A, ∀ b ∈ B,
      (1 / 2 : ℝ) * F < ((a * b : ℕ) : ℝ) ∧ ((a * b : ℕ) : ℝ) < 3 * F) :
    Thm4.dirPoly (fun n => ∑ a ∈ A, ∑ b ∈ B, if a * b = n then (1 : ℂ) else 0)
        (1 / 2) 3 F χ s =
      ∑ a ∈ A, ∑ b ∈ B, χ ((a * b : ℕ) : ZMod q) / (((a * b : ℕ)) : ℂ) ^ s := by
  classical
  unfold Thm4.dirPoly
  set W : Finset ℕ := (Finset.range (⌊3 * F⌋₊ + 1)).filter
    (fun n : ℕ => (1 / 2 : ℝ) * F < (n : ℝ) ∧ (n : ℝ) < 3 * F) with hW
  have hstep : ∀ n : ℕ,
      (∑ a ∈ A, ∑ b ∈ B, if a * b = n then (1 : ℂ) else 0) *
          χ (n : ZMod q) / (n : ℂ) ^ s =
        ∑ a ∈ A, ∑ b ∈ B,
          if a * b = n then χ (n : ZMod q) / (n : ℂ) ^ s else 0 := by
    intro n
    rw [mul_div_assoc]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : a * b = n <;> simp [h]
  simp_rw [hstep]
  calc (∑ n ∈ W, ∑ a ∈ A, ∑ b ∈ B,
        if a * b = n then χ (n : ZMod q) / (n : ℂ) ^ s else 0)
      = ∑ a ∈ A, ∑ n ∈ W, ∑ b ∈ B,
          if a * b = n then χ (n : ZMod q) / (n : ℂ) ^ s else 0 :=
        Finset.sum_comm
    _ = ∑ a ∈ A, ∑ b ∈ B, ∑ n ∈ W,
          if a * b = n then χ (n : ZMod q) / (n : ℂ) ^ s else 0 := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a ∈ A, ∑ b ∈ B,
          χ ((a * b : ℕ) : ZMod q) / (((a * b : ℕ)) : ℂ) ^ s := by
        refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
        rw [Finset.sum_ite_eq]
        have hmemW : a * b ∈ W := by
          rw [hW, Finset.mem_filter]
          constructor
          · rw [Finset.mem_range]
            exact Nat.lt_succ_of_le (Nat.le_floor (hwin a ha b hb).2.le)
          · exact hwin a ha b hb
        simp [hmemW]

theorem two_mul_sieveQ_le_Y_z4m8 {ε x : ℝ} (hx : 0 < x)
    (hY1 : 1 ≤ x ^ ((11 : ℝ) / 20 + ε)) :
    2 * sieveQ ε x ≤ x ^ ((11 : ℝ) / 20 + ε) := by
  set Y : ℝ := x ^ ((11 : ℝ) / 20 + ε) with hYdef
  have hYpos : (0 : ℝ) < Y := Real.rpow_pos_of_pos hx _
  have harg : ((x ^ ((11 : ℝ) / 20 + ε)) ^
        ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) / 2 =
      Y ^ ((2 * (1 / 16 - 1 / 10 ^ 5)) / 2 : ℝ) / 2 := by
    rw [← hYdef, ← Real.rpow_mul hYpos.le]
    congr 2
    ring
  have hZnonneg : 0 ≤ Y ^ ((2 * (1 / 16 - 1 / 10 ^ 5)) / 2 : ℝ) / 2 := by positivity
  have hQle : (sieveQ ε x : ℝ) ≤ Y ^ ((2 * (1 / 16 - 1 / 10 ^ 5)) / 2 : ℝ) / 2 := by
    unfold sieveQ
    rw [harg]
    exact Nat.floor_le hZnonneg
  have h2Q : 2 * (sieveQ ε x : ℝ) ≤ Y ^ ((2 * (1 / 16 - 1 / 10 ^ 5)) / 2 : ℝ) := by
    linarith
  have hexp : ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5)) / 2 ≤ 1 := by norm_num
  have hrpow : Y ^ ((2 * (1 / 16 - 1 / 10 ^ 5)) / 2 : ℝ) ≤ Y := by
    calc Y ^ ((2 * (1 / 16 - 1 / 10 ^ 5)) / 2 : ℝ) ≤ Y ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hY1 hexp
      _ = Y := Real.rpow_one Y
  have hcast : ((2 * sieveQ ε x : ℕ) : ℝ) = 2 * (sieveQ ε x : ℝ) := by push_cast; ring
  -- conclude by casting back
  have hreal : ((2 * sieveQ ε x : ℕ) : ℝ) ≤ Y := by rw [hcast]; linarith
  exact_mod_cast hreal

theorem charTerm_mul_z4m8 {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) {u v : ℕ}
    (hu : 0 < u) (hv : 0 < v) :
    (χ (u : ZMod q) / (u : ℂ) ^ s) * (χ (v : ZMod q) / (v : ℂ) ^ s) =
      χ ((u * v : ℕ) : ZMod q) / (((u * v : ℕ)) : ℂ) ^ s := by
  have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have huv0 : ((u * v : ℕ) : ℂ) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    exact (Nat.mul_pos hu hv).ne'
  have hχ : χ (((u * v : ℕ) : ZMod q)) = χ (u : ZMod q) * χ (v : ZMod q) := by
    rw [show (((u * v : ℕ) : ZMod q)) = (u : ZMod q) * (v : ZMod q) by
      push_cast; ring, map_mul]
  rw [hχ, show ((u * v : ℕ) : ℂ) = (u : ℂ) * (v : ℂ) by push_cast; ring]
  rw [Complex.natCast_mul_natCast_cpow]
  field_simp

theorem charTerm_prod3_z4m8 {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ)
    {u v w : ℕ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    (χ (u : ZMod q) / (u : ℂ) ^ s) * (χ (v : ZMod q) / (v : ℂ) ^ s) *
        (χ (w : ZMod q) / (w : ℂ) ^ s) =
      χ (((u * v * w : ℕ)) : ZMod q) / ((((u * v * w : ℕ))) : ℂ) ^ s := by
  rw [charTerm_mul_z4m8 χ s hu hv]
  rw [charTerm_mul_z4m8 χ s (Nat.mul_pos hu hv) hw]

theorem product_g01_z4m8 {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ)
    (P1 P2 P3 Q : Finset ℕ) {F1 F2 FL : ℝ}
    (hF1 : 0 < F1) (hF2 : 0 < F2) (hFL : 0 < FL)
    (hP1pos : ∀ p ∈ P1, 0 < p) (hP2pos : ∀ p ∈ P2, 0 < p)
    (hP3pos : ∀ p ∈ P3, 0 < p) (hQpos : ∀ n ∈ Q, 0 < n)
    (hwin1 : ∀ p ∈ P1, (1 / 2 : ℝ) * F1 < (p : ℝ) ∧ (p : ℝ) < 3 * F1)
    (hwin2 : ∀ p ∈ P2, (1 / 2 : ℝ) * F2 < (p : ℝ) ∧ (p : ℝ) < 3 * F2)
    (hwinL : ∀ p ∈ P3, ∀ n ∈ Q,
      (1 / 2 : ℝ) * FL < ((p * n : ℕ) : ℝ) ∧ ((p * n : ℕ) : ℝ) < 3 * FL) :
    Thm4.dirPoly (fun n => ∑ a ∈ P1, ∑ b ∈ ({1} : Finset ℕ),
          if a * b = n then (1 : ℂ) else 0) (1 / 2) 3 F1 χ s *
        Thm4.dirPoly (fun n => ∑ a ∈ P2, ∑ b ∈ ({1} : Finset ℕ),
          if a * b = n then (1 : ℂ) else 0) (1 / 2) 3 F2 χ s *
        Thm4.dirPoly (fun n => ∑ a ∈ P3, ∑ b ∈ Q,
          if a * b = n then (1 : ℂ) else 0) (1 / 2) 3 FL χ s =
      ∑ p1 ∈ P1, ∑ p2 ∈ P2, ∑ p3 ∈ P3, ∑ n4 ∈ Q,
        χ (((p1 * p2 * p3 * n4 : ℕ)) : ZMod q) /
          ((((p1 * p2 * p3 * n4 : ℕ))) : ℂ) ^ s := by
  classical
  have hP1 : Thm4.dirPoly (fun n => ∑ a ∈ P1, ∑ b ∈ ({1} : Finset ℕ),
        if a * b = n then (1 : ℂ) else 0) (1 / 2) 3 F1 χ s =
      ∑ p1 ∈ P1, χ (p1 : ZMod q) / (p1 : ℂ) ^ s := by
    have h1 := dirPoly_product_pair_z4m8 χ s P1 ({1} : Finset ℕ) hF1 hP1pos
      (by intro b hb; simp at hb; subst b; norm_num)
      (by
        intro a ha b hb
        simp only [Finset.mem_singleton] at hb
        subst b
        simpa using hwin1 a ha)
    rw [h1]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Nat.mul_one]
  have hP2 : Thm4.dirPoly (fun n => ∑ a ∈ P2, ∑ b ∈ ({1} : Finset ℕ),
        if a * b = n then (1 : ℂ) else 0) (1 / 2) 3 F2 χ s =
      ∑ p2 ∈ P2, χ (p2 : ZMod q) / (p2 : ℂ) ^ s := by
    have h1 := dirPoly_product_pair_z4m8 χ s P2 ({1} : Finset ℕ) hF2 hP2pos
      (by intro b hb; simp at hb; subst b; norm_num)
      (by
        intro a ha b hb
        simp only [Finset.mem_singleton] at hb
        subst b
        simpa using hwin2 a ha)
    rw [h1]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Nat.mul_one]
  have hPL := dirPoly_product_pair_z4m8 χ s P3 Q hFL hP3pos hQpos hwinL
  rw [hP1, hP2, hPL]
  rw [Finset.sum_mul_sum]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p1 hp1 => ?_
  refine Finset.sum_congr rfl fun p2 hp2 => ?_
  refine Finset.sum_congr rfl fun p3 hp3 => ?_
  refine Finset.sum_congr rfl fun n4 hn4 => ?_
  have hp1 := hP1pos p1 hp1
  have hp2 := hP2pos p2 hp2
  have hp3 := hP3pos p3 hp3
  have hn4 := hQpos n4 hn4
  have hprod := charTerm_prod3_z4m8 χ s hp1 hp2 (Nat.mul_pos hp3 hn4)
  have hassoc : p1 * p2 * (p3 * n4) = p1 * p2 * p3 * n4 := by ring
  rw [← hassoc]
  exact hprod

theorem sum2_mul_sum2_z4m8 (A1 B1 A2 B2 : Finset ℕ)
    (f1 f2 : ℕ → ℕ → ℂ) :
    (∑ a1 ∈ A1, ∑ b1 ∈ B1, f1 a1 b1) * (∑ a2 ∈ A2, ∑ b2 ∈ B2, f2 a2 b2) =
      ∑ a1 ∈ A1, ∑ b1 ∈ B1, ∑ a2 ∈ A2, ∑ b2 ∈ B2, f1 a1 b1 * f2 a2 b2 := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a1 _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b1 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a2 _ => ?_
  rw [Finset.mul_sum]

theorem sum4_mul_sum2_z4m8 (A1 B1 A2 B2 A3 B3 : Finset ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → ℂ) (G : ℕ → ℕ → ℂ) :
    (∑ a1 ∈ A1, ∑ b1 ∈ B1, ∑ a2 ∈ A2, ∑ b2 ∈ B2, F a1 b1 a2 b2) *
        (∑ a3 ∈ A3, ∑ b3 ∈ B3, G a3 b3) =
      ∑ a1 ∈ A1, ∑ b1 ∈ B1, ∑ a2 ∈ A2, ∑ b2 ∈ B2,
        ∑ a3 ∈ A3, ∑ b3 ∈ B3, F a1 b1 a2 b2 * G a3 b3 := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a1 _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b1 _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a2 _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b2 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a3 _ => ?_
  rw [Finset.mul_sum]

theorem product_three_pairs_z4m8 {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ)
    (A1 B1 A2 B2 A3 B3 : Finset ℕ) {F1 F2 F3 : ℝ}
    (hF1 : 0 < F1) (hF2 : 0 < F2) (hF3 : 0 < F3)
    (hA1 : ∀ a ∈ A1, 0 < a) (hB1 : ∀ b ∈ B1, 0 < b)
    (hA2 : ∀ a ∈ A2, 0 < a) (hB2 : ∀ b ∈ B2, 0 < b)
    (hA3 : ∀ a ∈ A3, 0 < a) (hB3 : ∀ b ∈ B3, 0 < b)
    (hwin1 : ∀ a ∈ A1, ∀ b ∈ B1,
      (1 / 2 : ℝ) * F1 < ((a * b : ℕ) : ℝ) ∧ ((a * b : ℕ) : ℝ) < 3 * F1)
    (hwin2 : ∀ a ∈ A2, ∀ b ∈ B2,
      (1 / 2 : ℝ) * F2 < ((a * b : ℕ) : ℝ) ∧ ((a * b : ℕ) : ℝ) < 3 * F2)
    (hwin3 : ∀ a ∈ A3, ∀ b ∈ B3,
      (1 / 2 : ℝ) * F3 < ((a * b : ℕ) : ℝ) ∧ ((a * b : ℕ) : ℝ) < 3 * F3) :
    Thm4.dirPoly (fun n => ∑ a ∈ A1, ∑ b ∈ B1, if a * b = n then (1 : ℂ) else 0)
        (1 / 2) 3 F1 χ s *
      Thm4.dirPoly (fun n => ∑ a ∈ A2, ∑ b ∈ B2, if a * b = n then (1 : ℂ) else 0)
        (1 / 2) 3 F2 χ s *
      Thm4.dirPoly (fun n => ∑ a ∈ A3, ∑ b ∈ B3, if a * b = n then (1 : ℂ) else 0)
        (1 / 2) 3 F3 χ s =
      ∑ a1 ∈ A1, ∑ b1 ∈ B1, ∑ a2 ∈ A2, ∑ b2 ∈ B2, ∑ a3 ∈ A3, ∑ b3 ∈ B3,
        χ ((((a1 * b1) * (a2 * b2) * (a3 * b3) : ℕ)) : ZMod q) /
          (((((a1 * b1) * (a2 * b2) * (a3 * b3) : ℕ))) : ℂ) ^ s := by
  classical
  rw [dirPoly_product_pair_z4m8 χ s A1 B1 hF1 hA1 hB1 hwin1,
    dirPoly_product_pair_z4m8 χ s A2 B2 hF2 hA2 hB2 hwin2,
    dirPoly_product_pair_z4m8 χ s A3 B3 hF3 hA3 hB3 hwin3]
  rw [sum2_mul_sum2_z4m8]
  rw [sum4_mul_sum2_z4m8]
  refine Finset.sum_congr rfl fun a1 ha1 => ?_
  refine Finset.sum_congr rfl fun b1 hb1 => ?_
  refine Finset.sum_congr rfl fun a2 ha2 => ?_
  refine Finset.sum_congr rfl fun b2 hb2 => ?_
  refine Finset.sum_congr rfl fun a3 ha3 => ?_
  refine Finset.sum_congr rfl fun b3 hb3 => ?_
  have hp1 : 0 < a1 * b1 := Nat.mul_pos (hA1 a1 ha1) (hB1 b1 hb1)
  have hp2 : 0 < a2 * b2 := Nat.mul_pos (hA2 a2 ha2) (hB2 b2 hb2)
  have hp3 : 0 < a3 * b3 := Nat.mul_pos (hA3 a3 ha3) (hB3 b3 hb3)
  simpa [mul_assoc] using charTerm_prod3_z4m8 χ s hp1 hp2 hp3

theorem product_g67_z4m8 {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ)
    (P1 P2 P3 Q : Finset ℕ) {F1 F2 F3 F12 F13 F23 FL : ℝ}
    (hF1 : 0 < F1) (hF2 : 0 < F2) (hF3 : 0 < F3) (hF12 : 0 < F12)
    (hF13 : 0 < F13) (hF23 : 0 < F23) (hFL : 0 < FL)
    (hP1pos : ∀ p ∈ P1, 0 < p) (hP2pos : ∀ p ∈ P2, 0 < p)
    (hP3pos : ∀ p ∈ P3, 0 < p) (hQpos : ∀ n ∈ Q, 0 < n)
    (hwin1 : ∀ p ∈ P1, (1 / 2 : ℝ) * F1 < (p : ℝ) ∧ (p : ℝ) < 3 * F1)
    (hwin2 : ∀ p ∈ P2, (1 / 2 : ℝ) * F2 < (p : ℝ) ∧ (p : ℝ) < 3 * F2)
    (hwin3 : ∀ p ∈ P3, (1 / 2 : ℝ) * F3 < (p : ℝ) ∧ (p : ℝ) < 3 * F3)
    (hwin12 : ∀ p ∈ P1, ∀ q ∈ P2,
      (1 / 2 : ℝ) * F12 < ((p * q : ℕ) : ℝ) ∧ ((p * q : ℕ) : ℝ) < 3 * F12)
    (hwin13 : ∀ p ∈ P1, ∀ q ∈ P3,
      (1 / 2 : ℝ) * F13 < ((p * q : ℕ) : ℝ) ∧ ((p * q : ℕ) : ℝ) < 3 * F13)
    (hwin23 : ∀ p ∈ P2, ∀ q ∈ P3,
      (1 / 2 : ℝ) * F23 < ((p * q : ℕ) : ℝ) ∧ ((p * q : ℕ) : ℝ) < 3 * F23)
    (hQwin : ∀ n ∈ Q, (1 / 2 : ℝ) * FL < (n : ℝ) ∧ (n : ℝ) < 3 * FL) :
    Thm4.dirPoly (fun n => ∑ a ∈ P1, ∑ b ∈ P2, if a * b = n then (1 : ℂ) else 0) (1 / 2) 3 F12 χ s *
      Thm4.dirPoly (fun n => ∑ a ∈ P3, ∑ b ∈ {1}, if a * b = n then (1 : ℂ) else 0) (1 / 2) 3 F3 χ s *
      Thm4.dirPoly (fun n => ∑ a ∈ Q, ∑ b ∈ {1}, if a * b = n then (1 : ℂ) else 0) (1 / 2) 3 FL χ s =
      ∑ p1 ∈ P1, ∑ p2 ∈ P2, ∑ p3 ∈ P3, ∑ n4 ∈ Q,
        χ ((((p1 * p2 * p3 * n4 : ℕ))) : ZMod q) /
          ((((p1 * p2 * p3 * n4 : ℕ))) : ℂ) ^ s := by
  have hgen := product_three_pairs_z4m8 χ s P1 P2 P3 {1} Q {1}
    hF12 hF3 hFL hP1pos hP2pos hP3pos (by intro b hb; simp only [Finset.mem_singleton] at hb; subst b; norm_num) hQpos (by intro b hb; simp only [Finset.mem_singleton] at hb; subst b; norm_num)
    hwin12 (by intro a ha b hb; simp only [Finset.mem_singleton] at hb; subst b; simpa using hwin3 a ha) (by intro a ha b hb; simp only [Finset.mem_singleton] at hb; subst b; simpa using hQwin a ha)
  rw [hgen]
  simp only [Finset.sum_singleton, mul_one]

theorem product_g23_z4m8 {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ)
    (P1 P2 P3 Q : Finset ℕ) {F1 F2 F3 F12 F13 F23 FL : ℝ}
    (hF1 : 0 < F1) (hF2 : 0 < F2) (hF3 : 0 < F3) (hF12 : 0 < F12)
    (hF13 : 0 < F13) (hF23 : 0 < F23) (hFL : 0 < FL)
    (hP1pos : ∀ p ∈ P1, 0 < p) (hP2pos : ∀ p ∈ P2, 0 < p)
    (hP3pos : ∀ p ∈ P3, 0 < p) (hQpos : ∀ n ∈ Q, 0 < n)
    (hwin1 : ∀ p ∈ P1, (1 / 2 : ℝ) * F1 < (p : ℝ) ∧ (p : ℝ) < 3 * F1)
    (hwin2 : ∀ p ∈ P2, (1 / 2 : ℝ) * F2 < (p : ℝ) ∧ (p : ℝ) < 3 * F2)
    (hwin3 : ∀ p ∈ P3, (1 / 2 : ℝ) * F3 < (p : ℝ) ∧ (p : ℝ) < 3 * F3)
    (hwin12 : ∀ p ∈ P1, ∀ q ∈ P2,
      (1 / 2 : ℝ) * F12 < ((p * q : ℕ) : ℝ) ∧ ((p * q : ℕ) : ℝ) < 3 * F12)
    (hwin13 : ∀ p ∈ P1, ∀ q ∈ P3,
      (1 / 2 : ℝ) * F13 < ((p * q : ℕ) : ℝ) ∧ ((p * q : ℕ) : ℝ) < 3 * F13)
    (hwin23 : ∀ p ∈ P2, ∀ q ∈ P3,
      (1 / 2 : ℝ) * F23 < ((p * q : ℕ) : ℝ) ∧ ((p * q : ℕ) : ℝ) < 3 * F23)
    (hP2Qwin : ∀ p ∈ P2, ∀ n ∈ Q,
      (1 / 2 : ℝ) * FL < ((p * n : ℕ) : ℝ) ∧ ((p * n : ℕ) : ℝ) < 3 * FL) :
    Thm4.dirPoly (fun n => ∑ a ∈ P1, ∑ b ∈ {1}, if a * b = n then (1 : ℂ) else 0) (1 / 2) 3 F1 χ s *
      Thm4.dirPoly (fun n => ∑ a ∈ P3, ∑ b ∈ {1}, if a * b = n then (1 : ℂ) else 0) (1 / 2) 3 F3 χ s *
      Thm4.dirPoly (fun n => ∑ a ∈ P2, ∑ b ∈ Q, if a * b = n then (1 : ℂ) else 0) (1 / 2) 3 FL χ s =
      ∑ p1 ∈ P1, ∑ p2 ∈ P2, ∑ p3 ∈ P3, ∑ n4 ∈ Q,
        χ ((((p1 * p2 * p3 * n4 : ℕ))) : ZMod q) /
          ((((p1 * p2 * p3 * n4 : ℕ))) : ℂ) ^ s := by
  have hgen := product_three_pairs_z4m8 χ s P1 {1} P3 {1} P2 Q
    hF1 hF3 hFL hP1pos (by intro b hb; simp only [Finset.mem_singleton] at hb; subst b; norm_num) hP3pos (by intro b hb; simp only [Finset.mem_singleton] at hb; subst b; norm_num) hP2pos hQpos
    (by intro a ha b hb; simp only [Finset.mem_singleton] at hb; subst b; simpa using hwin1 a ha) (by intro a ha b hb; simp only [Finset.mem_singleton] at hb; subst b; simpa using hwin3 a ha) hP2Qwin
  rw [hgen]
  simp only [Finset.sum_singleton, mul_one]
  calc (∑ p1 ∈ P1, ∑ p3 ∈ P3, ∑ p2 ∈ P2, ∑ n4 ∈ Q,
        χ ((((p1 * p3 * (p2 * n4) : ℕ))) : ZMod q) / ((((p1 * p3 * (p2 * n4) : ℕ))) : ℂ) ^ s)
      = ∑ p1 ∈ P1, ∑ p2 ∈ P2, ∑ p3 ∈ P3, ∑ n4 ∈ Q,
        χ ((((p1 * p3 * (p2 * n4) : ℕ))) : ZMod q) / ((((p1 * p3 * (p2 * n4) : ℕ))) : ℂ) ^ s := by
        refine Finset.sum_congr rfl fun p1 _ => ?_
        exact Finset.sum_comm
    _ = ∑ p1 ∈ P1, ∑ p2 ∈ P2, ∑ p3 ∈ P3, ∑ n4 ∈ Q,
        χ ((((p1 * p2 * p3 * n4 : ℕ))) : ZMod q) / ((((p1 * p2 * p3 * n4 : ℕ))) : ℂ) ^ s := by
        refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ =>
          Finset.sum_congr rfl fun p3 _ => Finset.sum_congr rfl fun n4 _ => ?_
        have h : p1 * p3 * (p2 * n4) = p1 * p2 * p3 * n4 := by ring
        rw [h]

theorem product_g45_z4m8 {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ)
    (P1 P2 P3 Q : Finset ℕ) {F1 F2 F3 F12 F13 F23 FL : ℝ}
    (hF1 : 0 < F1) (hF2 : 0 < F2) (hF3 : 0 < F3) (hF12 : 0 < F12)
    (hF13 : 0 < F13) (hF23 : 0 < F23) (hFL : 0 < FL)
    (hP1pos : ∀ p ∈ P1, 0 < p) (hP2pos : ∀ p ∈ P2, 0 < p)
    (hP3pos : ∀ p ∈ P3, 0 < p) (hQpos : ∀ n ∈ Q, 0 < n)
    (hwin1 : ∀ p ∈ P1, (1 / 2 : ℝ) * F1 < (p : ℝ) ∧ (p : ℝ) < 3 * F1)
    (hwin2 : ∀ p ∈ P2, (1 / 2 : ℝ) * F2 < (p : ℝ) ∧ (p : ℝ) < 3 * F2)
    (hwin3 : ∀ p ∈ P3, (1 / 2 : ℝ) * F3 < (p : ℝ) ∧ (p : ℝ) < 3 * F3)
    (hwin12 : ∀ p ∈ P1, ∀ q ∈ P2,
      (1 / 2 : ℝ) * F12 < ((p * q : ℕ) : ℝ) ∧ ((p * q : ℕ) : ℝ) < 3 * F12)
    (hwin13 : ∀ p ∈ P1, ∀ q ∈ P3,
      (1 / 2 : ℝ) * F13 < ((p * q : ℕ) : ℝ) ∧ ((p * q : ℕ) : ℝ) < 3 * F13)
    (hwin23 : ∀ p ∈ P2, ∀ q ∈ P3,
      (1 / 2 : ℝ) * F23 < ((p * q : ℕ) : ℝ) ∧ ((p * q : ℕ) : ℝ) < 3 * F23)
    (hP1Qwin : ∀ p ∈ P1, ∀ n ∈ Q,
      (1 / 2 : ℝ) * FL < ((p * n : ℕ) : ℝ) ∧ ((p * n : ℕ) : ℝ) < 3 * FL) :
    Thm4.dirPoly (fun n => ∑ a ∈ P2, ∑ b ∈ {1}, if a * b = n then (1 : ℂ) else 0) (1 / 2) 3 F2 χ s *
      Thm4.dirPoly (fun n => ∑ a ∈ P3, ∑ b ∈ {1}, if a * b = n then (1 : ℂ) else 0) (1 / 2) 3 F3 χ s *
      Thm4.dirPoly (fun n => ∑ a ∈ P1, ∑ b ∈ Q, if a * b = n then (1 : ℂ) else 0) (1 / 2) 3 FL χ s =
      ∑ p1 ∈ P1, ∑ p2 ∈ P2, ∑ p3 ∈ P3, ∑ n4 ∈ Q,
        χ ((((p1 * p2 * p3 * n4 : ℕ))) : ZMod q) /
          ((((p1 * p2 * p3 * n4 : ℕ))) : ℂ) ^ s := by
  have hgen := product_three_pairs_z4m8 χ s P2 {1} P3 {1} P1 Q
    hF2 hF3 hFL hP2pos (by intro b hb; simp only [Finset.mem_singleton] at hb; subst b; norm_num) hP3pos (by intro b hb; simp only [Finset.mem_singleton] at hb; subst b; norm_num) hP1pos hQpos
    (by intro a ha b hb; simp only [Finset.mem_singleton] at hb; subst b; simpa using hwin2 a ha) (by intro a ha b hb; simp only [Finset.mem_singleton] at hb; subst b; simpa using hwin3 a ha) hP1Qwin
  rw [hgen]
  simp only [Finset.sum_singleton, mul_one]
  calc (∑ p2 ∈ P2, ∑ p3 ∈ P3, ∑ p1 ∈ P1, ∑ n4 ∈ Q,
        χ ((((p2 * p3 * (p1 * n4) : ℕ))) : ZMod q) / ((((p2 * p3 * (p1 * n4) : ℕ))) : ℂ) ^ s)
      = ∑ p2 ∈ P2, ∑ p1 ∈ P1, ∑ p3 ∈ P3, ∑ n4 ∈ Q,
        χ ((((p2 * p3 * (p1 * n4) : ℕ))) : ZMod q) / ((((p2 * p3 * (p1 * n4) : ℕ))) : ℂ) ^ s := by
        refine Finset.sum_congr rfl fun p2 _ => ?_
        exact Finset.sum_comm
    _ = ∑ p1 ∈ P1, ∑ p2 ∈ P2, ∑ p3 ∈ P3, ∑ n4 ∈ Q,
        χ ((((p2 * p3 * (p1 * n4) : ℕ))) : ZMod q) / ((((p2 * p3 * (p1 * n4) : ℕ))) : ℂ) ^ s := by
        exact Finset.sum_comm
    _ = ∑ p1 ∈ P1, ∑ p2 ∈ P2, ∑ p3 ∈ P3, ∑ n4 ∈ Q,
        χ ((((p1 * p2 * p3 * n4 : ℕ))) : ZMod q) / ((((p1 * p2 * p3 * n4 : ℕ))) : ℂ) ^ s := by
        refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ =>
          Finset.sum_congr rfl fun p3 _ => Finset.sum_congr rfl fun n4 _ => ?_
        have h : p2 * p3 * (p1 * n4) = p1 * p2 * p3 * n4 := by ring
        rw [h]

theorem product_g89_z4m8 {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ)
    (P1 P2 P3 Q : Finset ℕ) {F1 F2 F3 F12 F13 F23 FL : ℝ}
    (hF1 : 0 < F1) (hF2 : 0 < F2) (hF3 : 0 < F3) (hF12 : 0 < F12)
    (hF13 : 0 < F13) (hF23 : 0 < F23) (hFL : 0 < FL)
    (hP1pos : ∀ p ∈ P1, 0 < p) (hP2pos : ∀ p ∈ P2, 0 < p)
    (hP3pos : ∀ p ∈ P3, 0 < p) (hQpos : ∀ n ∈ Q, 0 < n)
    (hwin1 : ∀ p ∈ P1, (1 / 2 : ℝ) * F1 < (p : ℝ) ∧ (p : ℝ) < 3 * F1)
    (hwin2 : ∀ p ∈ P2, (1 / 2 : ℝ) * F2 < (p : ℝ) ∧ (p : ℝ) < 3 * F2)
    (hwin3 : ∀ p ∈ P3, (1 / 2 : ℝ) * F3 < (p : ℝ) ∧ (p : ℝ) < 3 * F3)
    (hwin12 : ∀ p ∈ P1, ∀ q ∈ P2,
      (1 / 2 : ℝ) * F12 < ((p * q : ℕ) : ℝ) ∧ ((p * q : ℕ) : ℝ) < 3 * F12)
    (hwin13 : ∀ p ∈ P1, ∀ q ∈ P3,
      (1 / 2 : ℝ) * F13 < ((p * q : ℕ) : ℝ) ∧ ((p * q : ℕ) : ℝ) < 3 * F13)
    (hwin23 : ∀ p ∈ P2, ∀ q ∈ P3,
      (1 / 2 : ℝ) * F23 < ((p * q : ℕ) : ℝ) ∧ ((p * q : ℕ) : ℝ) < 3 * F23)
    (hQwin : ∀ n ∈ Q, (1 / 2 : ℝ) * FL < (n : ℝ) ∧ (n : ℝ) < 3 * FL) :
    Thm4.dirPoly (fun n => ∑ a ∈ P1, ∑ b ∈ P3, if a * b = n then (1 : ℂ) else 0) (1 / 2) 3 F13 χ s *
      Thm4.dirPoly (fun n => ∑ a ∈ P2, ∑ b ∈ {1}, if a * b = n then (1 : ℂ) else 0) (1 / 2) 3 F2 χ s *
      Thm4.dirPoly (fun n => ∑ a ∈ Q, ∑ b ∈ {1}, if a * b = n then (1 : ℂ) else 0) (1 / 2) 3 FL χ s =
      ∑ p1 ∈ P1, ∑ p2 ∈ P2, ∑ p3 ∈ P3, ∑ n4 ∈ Q,
        χ ((((p1 * p2 * p3 * n4 : ℕ))) : ZMod q) /
          ((((p1 * p2 * p3 * n4 : ℕ))) : ℂ) ^ s := by
  have hgen := product_three_pairs_z4m8 χ s P1 P3 P2 {1} Q {1}
    hF13 hF2 hFL hP1pos hP3pos hP2pos (by intro b hb; simp only [Finset.mem_singleton] at hb; subst b; norm_num) hQpos (by intro b hb; simp only [Finset.mem_singleton] at hb; subst b; norm_num)
    hwin13 (by intro a ha b hb; simp only [Finset.mem_singleton] at hb; subst b; simpa using hwin2 a ha) (by intro a ha b hb; simp only [Finset.mem_singleton] at hb; subst b; simpa using hQwin a ha)
  rw [hgen]
  simp only [Finset.sum_singleton, mul_one]
  calc (∑ p1 ∈ P1, ∑ p3 ∈ P3, ∑ p2 ∈ P2, ∑ n4 ∈ Q,
        χ ((((p1 * p3 * p2 * n4 : ℕ))) : ZMod q) / ((((p1 * p3 * p2 * n4 : ℕ))) : ℂ) ^ s)
      = ∑ p1 ∈ P1, ∑ p2 ∈ P2, ∑ p3 ∈ P3, ∑ n4 ∈ Q,
        χ ((((p1 * p3 * p2 * n4 : ℕ))) : ZMod q) / ((((p1 * p3 * p2 * n4 : ℕ))) : ℂ) ^ s := by
        refine Finset.sum_congr rfl fun p1 _ => ?_
        exact Finset.sum_comm
    _ = ∑ p1 ∈ P1, ∑ p2 ∈ P2, ∑ p3 ∈ P3, ∑ n4 ∈ Q,
        χ ((((p1 * p2 * p3 * n4 : ℕ))) : ZMod q) / ((((p1 * p2 * p3 * n4 : ℕ))) : ℂ) ^ s := by
        refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ =>
          Finset.sum_congr rfl fun p3 _ => Finset.sum_congr rfl fun n4 _ => ?_
        have h : p1 * p3 * p2 * n4 = p1 * p2 * p3 * n4 := by ring
        rw [h]

theorem product_g1011_z4m8 {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ)
    (P1 P2 P3 Q : Finset ℕ) {F1 F2 F3 F12 F13 F23 FL : ℝ}
    (hF1 : 0 < F1) (hF2 : 0 < F2) (hF3 : 0 < F3) (hF12 : 0 < F12)
    (hF13 : 0 < F13) (hF23 : 0 < F23) (hFL : 0 < FL)
    (hP1pos : ∀ p ∈ P1, 0 < p) (hP2pos : ∀ p ∈ P2, 0 < p)
    (hP3pos : ∀ p ∈ P3, 0 < p) (hQpos : ∀ n ∈ Q, 0 < n)
    (hwin1 : ∀ p ∈ P1, (1 / 2 : ℝ) * F1 < (p : ℝ) ∧ (p : ℝ) < 3 * F1)
    (hwin2 : ∀ p ∈ P2, (1 / 2 : ℝ) * F2 < (p : ℝ) ∧ (p : ℝ) < 3 * F2)
    (hwin3 : ∀ p ∈ P3, (1 / 2 : ℝ) * F3 < (p : ℝ) ∧ (p : ℝ) < 3 * F3)
    (hwin12 : ∀ p ∈ P1, ∀ q ∈ P2,
      (1 / 2 : ℝ) * F12 < ((p * q : ℕ) : ℝ) ∧ ((p * q : ℕ) : ℝ) < 3 * F12)
    (hwin13 : ∀ p ∈ P1, ∀ q ∈ P3,
      (1 / 2 : ℝ) * F13 < ((p * q : ℕ) : ℝ) ∧ ((p * q : ℕ) : ℝ) < 3 * F13)
    (hwin23 : ∀ p ∈ P2, ∀ q ∈ P3,
      (1 / 2 : ℝ) * F23 < ((p * q : ℕ) : ℝ) ∧ ((p * q : ℕ) : ℝ) < 3 * F23)
    (hQwin : ∀ n ∈ Q, (1 / 2 : ℝ) * FL < (n : ℝ) ∧ (n : ℝ) < 3 * FL) :
    Thm4.dirPoly (fun n => ∑ a ∈ P2, ∑ b ∈ P3, if a * b = n then (1 : ℂ) else 0) (1 / 2) 3 F23 χ s *
      Thm4.dirPoly (fun n => ∑ a ∈ P1, ∑ b ∈ {1}, if a * b = n then (1 : ℂ) else 0) (1 / 2) 3 F1 χ s *
      Thm4.dirPoly (fun n => ∑ a ∈ Q, ∑ b ∈ {1}, if a * b = n then (1 : ℂ) else 0) (1 / 2) 3 FL χ s =
      ∑ p1 ∈ P1, ∑ p2 ∈ P2, ∑ p3 ∈ P3, ∑ n4 ∈ Q,
        χ ((((p1 * p2 * p3 * n4 : ℕ))) : ZMod q) /
          ((((p1 * p2 * p3 * n4 : ℕ))) : ℂ) ^ s := by
  have hgen := product_three_pairs_z4m8 χ s P2 P3 P1 {1} Q {1}
    hF23 hF1 hFL hP2pos hP3pos hP1pos (by intro b hb; simp only [Finset.mem_singleton] at hb; subst b; norm_num) hQpos (by intro b hb; simp only [Finset.mem_singleton] at hb; subst b; norm_num)
    hwin23 (by intro a ha b hb; simp only [Finset.mem_singleton] at hb; subst b; simpa using hwin1 a ha) (by intro a ha b hb; simp only [Finset.mem_singleton] at hb; subst b; simpa using hQwin a ha)
  rw [hgen]
  simp only [Finset.sum_singleton, mul_one]
  calc (∑ p2 ∈ P2, ∑ p3 ∈ P3, ∑ p1 ∈ P1, ∑ n4 ∈ Q,
        χ ((((p2 * p3 * p1 * n4 : ℕ))) : ZMod q) / ((((p2 * p3 * p1 * n4 : ℕ))) : ℂ) ^ s)
      = ∑ p2 ∈ P2, ∑ p1 ∈ P1, ∑ p3 ∈ P3, ∑ n4 ∈ Q,
        χ ((((p2 * p3 * p1 * n4 : ℕ))) : ZMod q) / ((((p2 * p3 * p1 * n4 : ℕ))) : ℂ) ^ s := by
        refine Finset.sum_congr rfl fun p2 _ => ?_
        exact Finset.sum_comm
    _ = ∑ p1 ∈ P1, ∑ p2 ∈ P2, ∑ p3 ∈ P3, ∑ n4 ∈ Q,
        χ ((((p2 * p3 * p1 * n4 : ℕ))) : ZMod q) / ((((p2 * p3 * p1 * n4 : ℕ))) : ℂ) ^ s := by
        exact Finset.sum_comm
    _ = ∑ p1 ∈ P1, ∑ p2 ∈ P2, ∑ p3 ∈ P3, ∑ n4 ∈ Q,
        χ ((((p1 * p2 * p3 * n4 : ℕ))) : ZMod q) / ((((p1 * p2 * p3 * n4 : ℕ))) : ℂ) ^ s := by
        refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ =>
          Finset.sum_congr rfl fun p3 _ => Finset.sum_congr rfl fun n4 _ => ?_
        have h : p2 * p3 * p1 * n4 = p1 * p2 * p3 * n4 := by ring
        rw [h]

theorem delta_props_z4m8 {L A δ : ℝ} (hL : 1000 ≤ L) (hA : 0 < A)
    (hδdef : δ = L ^ (-(A + 20))) :
    0 < δ ∧ δ ≤ 1 / 10 ∧ δ / 2 ≤ Real.log (1 + δ) ∧
      Real.log (1 + δ) ≤ δ ∧ 1 / δ = L ^ (A + 20) := by
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hδpos : 0 < δ := by rw [hδdef]; exact Real.rpow_pos_of_pos hLpos _
  have hexp : -(A + 20) ≤ (-1 : ℝ) := by linarith
  have hle1 : δ ≤ L ^ (-1 : ℝ) := by
    rw [hδdef]
    exact Real.rpow_le_rpow_of_exponent_le hL1 hexp
  have hle10 : δ ≤ 1 / 10 := by
    rw [Real.rpow_neg_one] at hle1
    have hinv : L⁻¹ ≤ 1 / 10 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith : (10 : ℝ) ≤ L)
    linarith
  have hlog := log_one_add_bounds_z4m8 hδpos.le hle10
  have hprod : δ * L ^ (A + 20) = 1 := by
    rw [hδdef, ← Real.rpow_add hLpos]
    have hone : (-(A + 20) + (A + 20)) = 0 := by ring
    rw [hone, Real.rpow_zero]
  have hinv : 1 / δ = L ^ (A + 20) := by
    rw [one_div]
    exact inv_eq_of_mul_eq_one_right hprod
  exact ⟨hδpos, hle10, hlog.1, hlog.2, hinv⟩

theorem inv_delta_le_Y_pow_c1_half_z4m8 {ε x A L δ Y : ℝ}
    (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hx : 1 < x)
    (hL : L = Real.log x) (hYdef : Y = x ^ ((11 : ℝ) / 20 + ε))
    (hA : 0 < A) (hδdef : δ = L ^ (-(A + 20)))
    (hL1000 : 1000 ≤ L) (hLbig : (400 * (A + 20)) ^ 2 ≤ L) :
    1 / δ ≤ Y ^ (upperC1 ε / 2) := by
  have hLpos : 0 < L := by linarith
  have hA'' : (1 : ℝ) ≤ A + 20 := by linarith
  have hpbl := power_beats_log_z4m8 (x := x) hx
    (η := (1 : ℝ) / 100) (A'' := A + 20) (by norm_num) hA''
    (by
      rw [← hL]
      have h1 : (4 * (A + 20) / ((1 : ℝ) / 100)) ^ 2 ≤ L := by
        rw [show (4 * (A + 20) / ((1 : ℝ) / 100)) = 400 * (A + 20) by ring]
        exact hLbig
      exact max_le h1 (by
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_two_lt_d9
          linarith
        nlinarith [hL1000]))
  -- hpbl : 2 * L^(A+20) ≤ x^(1/100)
  have hinv : 1 / δ = L ^ (A + 20) := by
    have hprod : δ * L ^ (A + 20) = 1 := by
      rw [hδdef, ← Real.rpow_add hLpos]
      have hone : (-(A + 20) + (A + 20)) = 0 := by ring
      rw [hone, Real.rpow_zero]
    rw [one_div]
    exact inv_eq_of_mul_eq_one_right hprod
  have hpblL : 2 * L ^ (A + 20) ≤ x ^ ((1 : ℝ) / 100) := by
    simpa [hL] using hpbl
  have hYbase : x ^ ((1 : ℝ) / 100) ≤ Y ^ (upperC1 ε / 2) := by
    rw [hYdef, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ x)]
    refine Real.rpow_le_rpow_of_exponent_le hx.le ?_
    have hc1 := upperC1_ge_tenth_z4m8 hε hε8
    have h1 : (1 : ℝ) / 100 ≤ (11 / 20 + ε) * (upperC1 ε / 2) := by
      nlinarith [hε, hc1]
    linarith
  have hx0 : 0 < x := by linarith
  have hposY : 0 ≤ Y ^ (upperC1 ε / 2) :=
    Real.rpow_nonneg (by rw [hYdef]; exact (Real.rpow_pos_of_pos hx0 _).le) _
  rw [hinv]
  linarith [hpblL, hYbase]

theorem grid_N_props_z4m8 {Y δ : ℝ} {N : ℕ}
    (hY : 1 < Y) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10)
    (hNdef : N = ⌊Real.log Y / Real.log (1 + δ)⌋₊)
    (hRge2 : 2 ≤ Real.log Y / Real.log (1 + δ)) :
    0 < N ∧ Real.log Y / Real.log (1 + δ) ≤ 2 * (N : ℝ) ∧
      Y ^ ((1 : ℝ) / (N : ℝ)) ≤ 2 ∧ Y ^ ((1 : ℝ) / (N : ℝ)) ≤ 1 + 3 * δ := by
  have hY0 : 0 < Y := by linarith
  have h1δ : 1 < 1 + δ := by linarith
  have hlog1δ : 0 < Real.log (1 + δ) := Real.log_pos h1δ
  set R : ℝ := Real.log Y / Real.log (1 + δ) with hRdef
  have hR0 : 0 ≤ R := by rw [hRdef]; positivity
  have hNleR : (N : ℝ) ≤ R := by
    rw [hNdef]
    exact Nat.floor_le hR0
  have hNgt : R < (N : ℝ) + 1 := by
    rw [hNdef]
    exact Nat.lt_floor_add_one R
  have hNge1 : 1 ≤ N := by
    rw [hNdef]
    have h1R : ((1 : ℕ) : ℝ) ≤ R := by norm_num; linarith
    exact Nat.le_floor h1R
  have hNpos : 0 < N := by omega
  have hRle2N : R ≤ 2 * (N : ℝ) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNge1
    linarith
  have hrho_le : Y ^ ((1 : ℝ) / (N : ℝ)) ≤ (1 + δ) ^ 2 :=
    grid_rho_le_z4m8 hY hδ0 hNpos hRle2N
  have htwo : (1 + δ) ^ 2 ≤ 2 := by nlinarith [hδ0, hδ1]
  have h13 : (1 + δ) ^ 2 ≤ 1 + 3 * δ := by nlinarith [hδ0, hδ1]
  exact ⟨hNpos, hRle2N, le_trans hrho_le htwo, le_trans hrho_le h13⟩

theorem grid_N_upper_z4m8 {Y L δ : ℝ} {N : ℕ}
    (hY : 1 < Y) (hLpos : 0 < L) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10)
    (hNdef : N = ⌊Real.log Y / Real.log (1 + δ)⌋₊)
    (hlogYle : Real.log Y ≤ L) :
    (N : ℝ) ≤ 2 * L / δ := by
  have h1δ : 1 < 1 + δ := by linarith
  have hlog1δ : 0 < Real.log (1 + δ) := Real.log_pos h1δ
  have hlog := log_one_add_bounds_z4m8 hδ0.le hδ1
  have hNleR : (N : ℝ) ≤ Real.log Y / Real.log (1 + δ) := by
    rw [hNdef]
    exact Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) hlog1δ.le)
  have hlogYle' : Real.log Y ≤ (2 * L / δ) * Real.log (1 + δ) := by
    have h1 : (2 * L / δ) * (δ / 2) ≤ (2 * L / δ) * Real.log (1 + δ) :=
      mul_le_mul_of_nonneg_left hlog.1 (by positivity)
    have h2 : (2 * L / δ) * (δ / 2) = L := by field_simp [hδ0.ne']; try ring
    linarith
  have hRle : Real.log Y / Real.log (1 + δ) ≤ 2 * L / δ :=
    (div_le_iff₀ hlog1δ).mpr hlogYle'
  exact le_trans hNleR hRle


end LeanLab.BHP1997.DecompC165d

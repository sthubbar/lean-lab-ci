/-
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.ShiftedFareyBounds
import LeanLab.Teravainen2016.LevelSetDuality1122b
import LeanLab.Teravainen2016.SelbergIntervalMean
import LeanLab.Teravainen2016.SelbergFourierCertificate
import LeanLab.Teravainen2016.NormalizationSplit

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

open GT42SmallSet1122d LevelSet1122b

/-- The interval kernel with the transported endpoint satisfies the small set bound. Green and Tao, pages 156 and 157, display 4.4. -/
theorem transported_kernel_bound : type_of% @GT42SmallSet1122d.kernel_pair_sum := by
  have counts : type_of% @GT42SmallSet1122d.pair_count := by
    intro ε hε hε1
    obtain ⟨c, hc, K, hK, H⟩ := interval_pair_main ε hε hε1
    refine ⟨min c (1 / 10), lt_min hc (by norm_num), K + 2, by linarith, ?_⟩
    intro M hM B hB hcard
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hc1 : (B.card : ℝ) < (M : ℝ) ^ c :=
      lt_of_lt_of_le hcard (Real.rpow_le_rpow_of_exponent_le hM1 (min_le_left _ _))
    have hc2 : (B.card : ℝ) < (M : ℝ) ^ ((1 : ℝ) / 10) :=
      lt_of_lt_of_le hcard (Real.rpow_le_rpow_of_exponent_le hM1 (min_le_right _ _))
    have h1 := H M hM B hB hc1
    have h2 := pair_error ε hε hε1 M hM B hc2
    simp only [mul_add, sum_add_distrib]
    linarith
  intro ε hε hε1
  obtain ⟨c, hc, K, hK, H⟩ := counts ε hε hε1
  refine ⟨c, hc, K, hK, ?_⟩
  intro M hM B hB hcard
  refine le_trans ?_ (H M hM B hB hcard)
  apply sum_le_sum; intro x _
  apply sum_le_sum; intro y _
  apply sum_le_sum; intro q hq
  apply sum_le_sum; intro a _
  apply mul_le_mul_of_nonneg_left
    (kernel_pointwise M q a hM (mem_Icc.mp hq).1 _)
  exact Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- The small frequency set restriction inequality, using the capped weight on the left and the raw Selberg expansion on the right. Green and Tao, display 4.2 on page 155. -/
theorem small_set_selberg_energy : type_of% @LevelSet1122b.gt42_small_set := by
  intro A D hAD ε hε
  have he : 0 < min ε 1 := lt_min hε one_pos
  obtain ⟨c, hc, K, hK, HL⟩ := transported_kernel_bound (min ε 1) he (min_le_right _ _)
  have hε2 : 0 < min ε 1 / 2 := by positivity
  have hpow : ∀ B : Finset ℕ, (B.card : ℝ) ^ (1 + min ε 1) ≤ (B.card : ℝ) ^ (1 + ε) := by
    intro B
    rcases Nat.eq_zero_or_pos B.card with h0 | h0
    · rw [h0, Nat.cast_zero, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity)]
    · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h0) (by linarith [min_le_left ε 1])
  have hD := (hAD (min ε 1 / 2) hε2).2
  refine ⟨c, hc, D (min ε 1 / 2) * K, mul_pos hD hK, ?_⟩
  intro J w hJ hw b hb hbW ham M hM hEB B hB hcard f hf
  obtain ⟨v, -, -, hvb, hexp⟩ := hEB.2
  have hstep1 : (M : ℝ)⁻¹ * ∑ n ∈ range M, restrictionBeta w (WW J w) b M n *
      ‖∑ x ∈ B, f x * eC (-((x : ℝ) * n / M))‖ ^ 2 ≤
      (M : ℝ)⁻¹ * ∑ n ∈ range M, envelopingBeta w (WW J w) b M n *
      ‖∑ x ∈ B, f x * eC (-((x : ℝ) * n / M))‖ ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum
    intro n _
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  refine hstep1.trans ((expand_square _ M B f hf).trans ?_)
  calc ∑ x ∈ B, ∑ y ∈ B, ‖(M : ℂ)⁻¹ * ∑ n ∈ range M,
        (envelopingBeta w (WW J w) b M n : ℂ) * eC (((y : ℝ) - x) * n / M)‖
      ≤ ∑ x ∈ B, ∑ y ∈ B, ∑ q ∈ Icc 1 ⌊(M : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
          ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
            D (min ε 1 / 2) * ((q : ℝ) ^ (min ε 1 / 2 - 1) *
              ‖(M : ℂ)⁻¹ * ∑ n ∈ range M,
                eC (-((a : ℝ) * (if n = 0 then M else n) / q)) *
                  eC (((y : ℝ) - x) * n / M)‖) := by
        apply sum_le_sum
        intro x _
        apply sum_le_sum
        intro y _
        exact insert_expansion w (WW J w) b M D v (min ε 1 / 2) hε2 hvb hexp _
    _ = D (min ε 1 / 2) * ∑ x ∈ B, ∑ y ∈ B, ∑ q ∈ Icc 1 ⌊(M : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
          ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
            (q : ℝ) ^ (min ε 1 / 2 - 1) *
              ‖(M : ℂ)⁻¹ * ∑ n ∈ range M,
                eC (-((a : ℝ) * (if n = 0 then M else n) / q)) *
                  eC (((y : ℝ) - x) * n / M)‖ := by
        simp only [mul_sum]
    _ ≤ D (min ε 1 / 2) * (K * (B.card : ℝ) ^ (1 + min ε 1)) :=
        mul_le_mul_of_nonneg_left (HL M hM B hB hcard) hD.le
    _ ≤ D (min ε 1 / 2) * (K * (B.card : ℝ) ^ (1 + ε)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpow B) hK.le) hD.le
    _ = D (min ε 1 / 2) * K * (B.card : ℝ) ^ (1 + ε) := by ring

/-- All positive levels satisfy the cardinality estimate of Green and Tao, pages 155 to 159. The growth bound controls large frequency sets. -/
theorem selberg_level_set_bound : type_of% @paper_enveloping_level_set_input := by
  have allSets : type_of% @LevelSet1122b.gt42_all := by
    intro A D hAD ε hε
    obtain ⟨c, hc, K1, hK1, H⟩ := small_set_selberg_energy A D hAD ε hε
    have hA := (hAD (ε * c) (mul_pos hε hc)).1
    refine ⟨K1 + A (ε * c), by linarith, ?_⟩
    intro J w hJ hw b hb hbW ham M hM hEB B hB f hf
    have hp : 0 ≤ (B.card : ℝ) ^ (1 + ε) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    rcases lt_or_ge (B.card : ℝ) ((M : ℝ) ^ c) with hs | hl
    · refine (H J w hJ hw b hb hbW ham M hM hEB B hB hs f hf).trans ?_
      nlinarith
    · refine (gt42_large_set A D hAD ε hε c hc J w hJ hw b hb hbW ham M hM hEB B hB hl f hf).trans ?_
      nlinarith
  intro A D hAD ε hε
  have he : 0 < ε / (2 + ε) := by positivity
  obtain ⟨K, hK, H⟩ := allSets A D hAD (ε / (2 + ε)) he
  refine ⟨K ^ ((2 + ε) / 2), Real.rpow_pos_of_pos hK _, ?_⟩
  intro J w hJ hw b hb hbW ham M hM hEB a δ hδ
  set Ξ := (range M).filter (fun ξ =>
              δ * ((M : ℝ)⁻¹ * ∑ n ∈ range M,
                ‖a n‖ ^ 2 * restrictionBeta w (WW J w) b M n) ^ ((1 : ℝ) / 2) <
              ‖complexFhat M (fun n => a n * (restrictionBeta w (WW J w) b M n : ℂ)) ξ‖) with hΞ
  obtain ⟨f, hf, hdual⟩ := level_set_duality M hM (restrictionBeta w (WW J w) b M)
    (restrictionBeta_nonneg w (WW J w) b M) a δ hδ Ξ (fun ξ hξ => (mem_filter.mp hξ).2)
  have hg := H J w hJ hw b hb hbW ham M hM hEB Ξ (filter_subset _ _) f hf
  exact level_set_arith (Nat.cast_nonneg _) hδ hK hε (hdual.trans hg)

/-- The capped Selberg majorant satisfies the restriction moment bound for every exponent above two. Teräväinen, Proposition 4.2 on page 14. -/
theorem capped_selberg_restriction : type_of% @paper_enveloping_restriction_input := by
  intro A D hAD r hr
  have hε : 0 < (r - 2) / 2 := by linarith
  obtain ⟨K, hK, H⟩ := selberg_level_set_bound A D hAD ((r - 2) / 2) hε
  have hq : 0 < 2 + (r - 2) / 2 := by linarith
  have hqr : 2 + (r - 2) / 2 < r := by linarith
  have hr0 : 0 < r := by linarith
  set q : ℝ := 2 + (r - 2) / 2 with hqdef
  set Cst : ℝ := K * ((2 * K) ^ (1 / q)) ^ r * ((2 * K) ^ (1 / q)) ^ (-q) *
      (1 / 2 : ℝ) ^ (-q) * (1 - (1 / 2 : ℝ) ^ r * (1 / 2 : ℝ) ^ (-q))⁻¹ with hCst
  have hx1 : (1 / 2 : ℝ) ^ r * (1 / 2 : ℝ) ^ (-q) < 1 := by
    rw [← Real.rpow_add (by norm_num)]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hCpos : 0 < Cst := by
    have : 0 < (1 - (1 / 2 : ℝ) ^ r * (1 / 2 : ℝ) ^ (-q))⁻¹ := inv_pos.mpr (by linarith)
    positivity
  refine ⟨Cst ^ (1 / r), Real.rpow_pos_of_pos hCpos _, ?_⟩
  intro J w hJ hw b hb hbW hamen M hM hB a
  set E : ℝ := ((M : ℝ)⁻¹ * ∑ n ∈ range M,
      ‖a n‖ ^ 2 * restrictionBeta w (WW J w) b M n) ^ ((1 : ℝ) / 2) with hEdef
  have hE : 0 ≤ E := by
    apply Real.rpow_nonneg
    apply mul_nonneg (by positivity)
    exact sum_nonneg (fun n _ => mul_nonneg (by positivity)
      (restrictionBeta_nonneg w (WW J w) b M n))
  have hmom := dyadic_level_moment (range M)
    (fun ξ => ‖complexFhat M (fun n => a n * (restrictionBeta w (WW J w) b M n : ℂ)) ξ‖)
    (fun _ => norm_nonneg _) hE hK hq hqr (H J w hJ hw b hb hbW hamen M hM hB a)
  have hsum : 0 ≤ ∑ ξ ∈ range M,
      ‖complexFhat M (fun n => a n * (restrictionBeta w (WW J w) b M n : ℂ)) ξ‖ ^ r :=
    sum_nonneg (fun ξ _ => Real.rpow_nonneg (norm_nonneg _) r)
  have hroot := Real.rpow_le_rpow hsum hmom (by positivity : (0 : ℝ) ≤ 1 / r)
  rw [Real.mul_rpow hCpos.le (Real.rpow_nonneg hE r), ← Real.rpow_mul hE,
    mul_one_div_cancel hr0.ne', Real.rpow_one] at hroot
  exact hroot

/-- The prime weight on a shorter scale is dominated pointwise by a constant times the capped majorant on a comparable scale. Teräväinen, page 14, after Proposition 4.2. -/
theorem cross_scale_prime_domination : type_of% @paper_enveloping_domination_input := by
  obtain ⟨c, hc, H⟩ := paper_enveloping_normalization_input_of_leaves
  refine ⟨max c 1, lt_of_lt_of_le hc (le_max_left c 1), ?_⟩
  intro J w hJ hw b hb hbW hamen L M hL hLM hML n hn
  have hraw : fW (WW J w) b L n ≤ c * envelopingBeta w (WW J w) b M n := by
    by_cases hf : fW (WW J w) b L n = 0
    · rw [hf]
      exact mul_nonneg hc.le (envelopingBeta_nonneg w (WW J w) b M n)
    · obtain hgood := fW_ne_zero hf
      have hn0 : n ≠ 0 := by
        intro hz
        simp only [hz, Nat.cast_zero] at hgood
        have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
        linarith [hgood.1]
      have hW0 : 0 < WW J w := lt_of_lt_of_le (by norm_num : (0 : ℤ) < 1) hamen.1
      have hW216 : (216 : ℤ) ≤ WW J w := Int.le_of_dvd hW0 (by simpa using hamen.2.1)
      have hwBig : (3 : ℝ) ≤ wBig := by
        calc (3 : ℝ) ≤ 10 := by norm_num
          _ = (10 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ ≤ wBig := Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (Real.one_le_rpow (by norm_num) (by positivity))
      have hw3 : 3 ≤ w := by exact_mod_cast (hwBig.trans hw)
      have hsize := cross_scale_sieving_level_lt (by omega : (6 : ℤ) ≤ WW J w) hb hL hLM hML hgood.1
      rw [good_enveloping_plateau (hL.trans hLM) hw3 hn0 hgood.2.2 hsize]
      simpa only [fW, ite_eq_left hgood] using H J w hJ hw L M hL hLM hML
  have hW : 0 < WW J w := lt_of_lt_of_le (by norm_num : (0 : ℤ) < 1) hamen.1
  have hleft : fW (WW J w) b L n ≤ max c 1 * envelopingBeta w (WW J w) b M n :=
    hraw.trans (mul_le_mul_of_nonneg_right (le_max_left c 1) (envelopingBeta_nonneg w (WW J w) b M n))
  have hright : fW (WW J w) b L n ≤ max c 1 * envelopingCap M := by
    apply (fW_le_envelopingCap hW hL hLM n).trans
    have h := mul_le_mul_of_nonneg_right (le_max_right c 1) (envelopingCap_nonneg M)
    simpa only [one_mul] using h
  change fW (WW J w) b L n ≤ max c 1 * min _ _
  rw [mul_min_of_nonneg _ _ (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_right c 1))]
  exact le_min hleft hright

/-- The bounded shift restriction estimate on comparable scales used on page 12.
The Fourier expansion, mean, domination and restriction estimates all hold for
the same capped Selberg majorant. -/
theorem cross_scale_prime_restriction : Prop33Cross := by
  obtain ⟨c, hc, hdom⟩ := cross_scale_prime_domination
  apply cross_scale_of_enveloping c 2 hc (by norm_num) hdom
  · intro J w hJ hw b hb hbW hamen M hM
    exact capped_selberg_mean_bound hJ hw hb hbW hamen hM
  obtain ⟨D, hD, hfrac⟩ := selberg_fourier_certificate
  let A := envelopingGrowthConstant
  have hAD : ∀ ε : ℝ, 0 < ε → 0 < A ε ∧ 0 < D ε :=
    fun ε hε => ⟨envelopingGrowthConstant_pos hε, hD ε hε⟩
  intro r hr
  obtain ⟨C, hC, hrestrict⟩ := capped_selberg_restriction A D hAD r hr
  refine ⟨C, hC, ?_⟩
  intro J w hJ hw b hb hbW hamen M hM
  apply hrestrict J w hJ hw b hb hbW hamen M hM
  refine ⟨?_, hfrac J w hJ hw b hb hbW hamen M hM⟩
  intro ε hε n _
  exact (min_le_right _ _).trans (envelopingCap_le_rpow hε hM)

end LeanLab.Teravainen2016

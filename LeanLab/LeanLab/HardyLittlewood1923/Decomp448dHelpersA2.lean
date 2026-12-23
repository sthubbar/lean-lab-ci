import LeanLab.HardyLittlewood1923.Decomp448dHelpersA
namespace LeanLab.HardyLittlewood1923.Decomp448d
open Complex Real Set Filter MeasureTheory
open LeanLab.HardyLittlewood1923.U1438
open LeanLab.HardyLittlewood1923.Decomp276a
open LeanLab.HardyLittlewood1923.Decomp415c
set_option maxRecDepth 100000

theorem exists_good_height_k7q2 {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {A : ℝ} (hA : 0 ≤ A)
    (hcount : ∀ t : ℝ, 0 ≤ t → ∀ s : Finset ℂ,
      (∀ ρ ∈ s, U1479.IsNTZero χ ρ ∧ t ≤ |ρ.im| ∧ |ρ.im| ≤ t + 1) →
        ∑ ρ ∈ s, U1479.mult χ ρ ≤ A * Real.log ((q : ℝ) * (t + 2)))
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ T : ℝ, (k : ℝ) ≤ T ∧ T ≤ (k : ℝ) + 1 ∧
      ∀ ρ : ℂ, U1479.IsNTZero χ ρ →
        1 / (8 * A * Real.log ((q : ℝ) * ((k : ℝ) + 5)) + 2) ≤
          |T - (|ρ.im|)| := by
  classical
  set δ : ℝ := 1 / (8 * A * Real.log ((q : ℝ) * ((k : ℝ) + 5)) + 2) with hδdef
  have hq1 : (1 : ℝ) ≤ q := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q) : 1 ≤ q)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlogpos : 0 < Real.log ((q : ℝ) * ((k : ℝ) + 5)) := by
    apply Real.log_pos
    nlinarith
  have hdenpos : 0 < 8 * A * Real.log ((q : ℝ) * ((k : ℝ) + 5)) + 2 := by positivity
  have hδpos : 0 < δ := by rw [hδdef]; positivity
  have hδlehalf : δ ≤ 1 / 2 := by
    rw [hδdef, div_le_iff₀ hdenpos]
    have hnon : 0 ≤ 8 * A * Real.log ((q : ℝ) * ((k : ℝ) + 5)) := by positivity
    nlinarith
  obtain ⟨S, hS⟩ := U1479.exists_zero_finset U1482.zeroCountUnit hχ
    (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2)
  set Slow : Finset ℂ := S.filter (fun ρ => (k : ℝ) - 1 ≤ |ρ.im| ∧ |ρ.im| ≤ (k : ℝ) + 2)
    with hSlow
  have hk_sub_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk]
    norm_num
  have hsumSlow : ∑ ρ ∈ Slow, U1479.mult χ ρ ≤
      4 * A * Real.log ((q : ℝ) * ((k : ℝ) + 5)) := by
    have hmap : ∀ ρ ∈ Slow, ⌊|ρ.im|⌋₊ ∈ Finset.Ico (k - 1) (k + 3) := by
      intro ρ hρ
      rw [hSlow, Finset.mem_filter] at hρ
      obtain ⟨hρS, hlow, hhigh⟩ := hρ
      rw [Finset.mem_Ico]
      constructor
      · rw [Nat.le_floor_iff (abs_nonneg ρ.im), hk_sub_cast]
        exact hlow
      · have hup : |ρ.im| ≤ ((k + 2 : ℕ) : ℝ) := by
          push_cast
          exact hhigh
        have hfl : ⌊|ρ.im|⌋₊ ≤ k + 2 := by
          have hleR : ((⌊|ρ.im|⌋₊ : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) :=
            (Nat.floor_le (abs_nonneg _)).trans hup
          exact_mod_cast hleR
        omega
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    have hfib : ∀ n ∈ Finset.Ico (k - 1) (k + 3),
        ∑ ρ ∈ Slow.filter (fun ρ => ⌊|ρ.im|⌋₊ = n), U1479.mult χ ρ ≤
          A * Real.log ((q : ℝ) * ((k : ℝ) + 5)) := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hmem : ∀ ρ ∈ Slow.filter (fun ρ => ⌊|ρ.im|⌋₊ = n),
          U1479.IsNTZero χ ρ ∧ (n : ℝ) ≤ |ρ.im| ∧ |ρ.im| ≤ (n : ℝ) + 1 := by
        intro ρ hρ
        rw [Finset.mem_filter] at hρ
        obtain ⟨hρSlow, hfl⟩ := hρ
        rw [hSlow, Finset.mem_filter] at hρSlow
        obtain ⟨hρS, _, _⟩ := hρSlow
        refine ⟨(hS ρ).1 hρS |>.1, ?_, ?_⟩
        · rw [← hfl]
          exact Nat.floor_le (abs_nonneg _)
        · have hlt := Nat.lt_floor_add_one (|ρ.im|)
          rw [hfl] at hlt
          linarith
      have hbound := hcount (n : ℝ) hn_nonneg _ hmem
      refine hbound.trans ?_
      have hlogmono : Real.log ((q : ℝ) * ((n : ℝ) + 2)) ≤
          Real.log ((q : ℝ) * ((k : ℝ) + 5)) := by
        apply Real.log_le_log (by positivity)
        have hnle : n ≤ k + 2 := Nat.lt_succ_iff.mp hn.2
        have hnleR : (n : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast hnle
        have hq0 : (0 : ℝ) ≤ q := by positivity
        nlinarith
      exact mul_le_mul_of_nonneg_left hlogmono hA
    calc
      ∑ n ∈ Finset.Ico (k - 1) (k + 3),
          ∑ ρ ∈ Slow.filter (fun ρ => ⌊|ρ.im|⌋₊ = n), U1479.mult χ ρ
          ≤ ∑ n ∈ Finset.Ico (k - 1) (k + 3),
              A * Real.log ((q : ℝ) * ((k : ℝ) + 5)) :=
            Finset.sum_le_sum hfib
      _ = ((Finset.Ico (k - 1) (k + 3)).card : ℝ) *
            (A * Real.log ((q : ℝ) * ((k : ℝ) + 5))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = 4 * (A * Real.log ((q : ℝ) * ((k : ℝ) + 5))) := by
            congr 1
            rw [Nat.card_Ico]
            have h : k + 3 - (k - 1) = 4 := by omega
            rw [h]
            norm_num
      _ = 4 * A * Real.log ((q : ℝ) * ((k : ℝ) + 5)) := by ring
  have hcardSlow : (Slow.card : ℝ) ≤
      4 * A * Real.log ((q : ℝ) * ((k : ℝ) + 5)) := by
    calc
      (Slow.card : ℝ) = ∑ ρ ∈ Slow, (1 : ℝ) := by simp
      _ ≤ ∑ ρ ∈ Slow, U1479.mult χ ρ := by
            apply Finset.sum_le_sum
            intro ρ hρ
            have hρS : ρ ∈ S := by
              rw [hSlow, Finset.mem_filter] at hρ
              exact hρ.1
            exact mult_ge_one_k7q2 hχ ((hS ρ).1 hρS).1
      _ ≤ _ := hsumSlow
  have hcorr : (Slow.card : ℝ) * (2 * δ) < 1 := by
    have hnonneg : 0 ≤ 2 * δ := by positivity
    have h1 := mul_le_mul_of_nonneg_right hcardSlow hnonneg
    have hlt : (4 * A * Real.log ((q : ℝ) * ((k : ℝ) + 5))) * (2 * δ) < 1 := by
      have hcalc : (4 * A * Real.log ((q : ℝ) * ((k : ℝ) + 5))) * (2 * δ) =
          8 * A * Real.log ((q : ℝ) * ((k : ℝ) + 5)) * δ := by ring
      rw [hcalc, hδdef, mul_one_div, div_lt_one hdenpos]
      linarith
    linarith
  set Uset : Set ℝ := ⋃ ρ ∈ Slow,
    Set.Ioo (|ρ.im| - δ) (|ρ.im| + δ) with hUset
  have hmeasure_contra : ¬ Set.Icc (k : ℝ) ((k : ℝ) + 1) ⊆ Uset := by
    intro hcov
    have hvol_le : (1 : ENNReal) ≤
        (Slow.card : ENNReal) * ENNReal.ofReal (2 * δ) := by
      calc
        (1 : ENNReal) = MeasureTheory.volume (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
          rw [Real.volume_Icc]
          norm_num
        _ ≤ MeasureTheory.volume Uset := MeasureTheory.measure_mono hcov
        _ ≤ ∑ ρ ∈ Slow,
              MeasureTheory.volume (Set.Ioo (|ρ.im| - δ) (|ρ.im| + δ)) :=
            MeasureTheory.measure_biUnion_finset_le Slow _
        _ = ∑ ρ ∈ Slow, ENNReal.ofReal (2 * δ) := by
            apply Finset.sum_congr rfl
            intro ρ _
            rw [Real.volume_Ioo]
            congr 1
            ring
        _ = (Slow.card : ENNReal) * ENNReal.ofReal (2 * δ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_nonneg : 0 ≤ (Slow.card : ℝ) * (2 * δ) := by positivity
    have hreal : (1 : ℝ) ≤ (Slow.card : ℝ) * (2 * δ) := by
      have hmul_enn : (Slow.card : ENNReal) * ENNReal.ofReal (2 * δ) =
          ENNReal.ofReal ((Slow.card : ℝ) * (2 * δ)) := by
        rw [show (Slow.card : ENNReal) = ENNReal.ofReal (Slow.card : ℝ) by
          rw [ENNReal.ofReal_natCast]]
        rw [← ENNReal.ofReal_mul (by positivity)]
      rw [hmul_enn, ← ENNReal.ofReal_one] at hvol_le
      exact (ENNReal.ofReal_le_ofReal_iff hcard_nonneg).mp hvol_le
    linarith
  obtain ⟨T, hTmem, hTnot⟩ := Set.not_subset.mp hmeasure_contra
  refine ⟨T, hTmem.1, hTmem.2, fun ρ hρIs => ?_⟩
  by_cases hlarge : (k : ℝ) + 2 < |ρ.im|
  · have hdiff : 1 < |ρ.im| - T := by linarith [hTmem.2]
    have hle : |ρ.im| - T ≤ |T - (|ρ.im|)| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    have : 1 ≤ |T - (|ρ.im|)| := by linarith
    linarith [hδlehalf]
  · have hγ_le : |ρ.im| ≤ (k : ℝ) + 2 := le_of_not_gt hlarge
    by_cases hlow : |ρ.im| < (k : ℝ) - 1
    · have hdiff : 1 < T - |ρ.im| := by linarith [hTmem.1]
      have hle : T - |ρ.im| ≤ |T - (|ρ.im|)| := le_abs_self _
      have : 1 ≤ |T - (|ρ.im|)| := by linarith
      linarith [hδlehalf]
    · push_neg at hlow
      have hρS : ρ ∈ S := (hS ρ).mpr ⟨hρIs, hγ_le⟩
      have hρSlow : ρ ∈ Slow := by
        rw [hSlow, Finset.mem_filter]
        exact ⟨hρS, hlow, hγ_le⟩
      have hnotmem : T ∉ Set.Ioo (|ρ.im| - δ) (|ρ.im| + δ) := by
        intro hmem
        exact hTnot (by
          rw [hUset]
          exact Set.mem_iUnion.mpr ⟨ρ, Set.mem_iUnion.mpr ⟨hρSlow, hmem⟩⟩)
      by_contra hlt
      push_neg at hlt
      exact hnotmem (by
        have h := abs_lt.mp hlt
        constructor <;> linarith)
theorem zero_sum_le_k7q2 {Θ : ℝ} (hΘ0 : 1 / 2 ≤ Θ) (hΘ1 : Θ < 47 / 64)
    {A : ℝ} (hA : 0 ≤ A)
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hcount : ∀ t : ℝ, 0 ≤ t → ∀ s : Finset ℂ,
      (∀ ρ ∈ s, U1479.IsNTZero χ ρ ∧ t ≤ |ρ.im| ∧ |ρ.im| ≤ t + 1) →
        ∑ ρ ∈ s, U1479.mult χ ρ ≤ A * Real.log ((q : ℝ) * (t + 2)))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2)
    (s : Finset ℂ) (hs : ∀ ρ ∈ s, U1479.IsNTZero χ ρ) :
    ∑ ρ ∈ s, U1479.mult χ ρ * (1 + |ρ.im|) ^ (Θ - 1 / 2) *
        Real.exp (-(δ * |ρ.im|)) ≤
      (10000 * max A 1) * δ ^ (-(Θ + 1 / 2)) *
        (Real.log ((q : ℝ) + 1) + Real.log (1 / δ + 2)) := by
  have ha0 : 0 ≤ Θ - 1 / 2 := by linarith
  have ha1 : Θ - 1 / 2 ≤ 1 / 2 := by linarith
  set a : ℝ := Θ - 1 / 2 with hadef
  have hqa : 0 < (q : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  set N : ℕ := s.sum (fun ρ => ⌊|ρ.im|⌋₊) with hN
  have hmap : ∀ ρ ∈ s, ⌊|ρ.im|⌋₊ ∈ Finset.range (N + 1) := by
    intro ρ hρ
    rw [Finset.mem_range]
    have hle : ⌊|ρ.im|⌋₊ ≤ N := by
      have := Finset.single_le_sum (s := s) (f := fun ρ : ℂ => ⌊|ρ.im|⌋₊)
        (fun x _ => Nat.zero_le _) hρ
      simpa [hN] using this
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  have hfiber : ∀ n ∈ Finset.range (N + 1),
      ∑ ρ ∈ s.filter (fun ρ => ⌊|ρ.im|⌋₊ = n),
          U1479.mult χ ρ * (1 + |ρ.im|) ^ a * Real.exp (-(δ * |ρ.im|)) ≤
        (A * Real.log ((q : ℝ) * ((n : ℝ) + 2))) *
          (((n : ℝ) + 2) ^ a * Real.exp (-(δ * (n : ℝ)))) := by
    intro n _
    have hmem : ∀ ρ ∈ s.filter (fun ρ => ⌊|ρ.im|⌋₊ = n),
        U1479.IsNTZero χ ρ ∧ (n : ℝ) ≤ |ρ.im| ∧ |ρ.im| ≤ (n : ℝ) + 1 := by
      intro ρ hρ
      rw [Finset.mem_filter] at hρ
      obtain ⟨hρs, hfl⟩ := hρ
      refine ⟨hs ρ hρs, ?_, ?_⟩
      · rw [← hfl]
        exact Nat.floor_le (abs_nonneg _)
      · have := Nat.lt_floor_add_one (|ρ.im|)
        rw [hfl] at this
        linarith
    have h1 : ∑ ρ ∈ s.filter (fun ρ => ⌊|ρ.im|⌋₊ = n),
          U1479.mult χ ρ * (1 + |ρ.im|) ^ a * Real.exp (-(δ * |ρ.im|)) ≤
        ∑ ρ ∈ s.filter (fun ρ => ⌊|ρ.im|⌋₊ = n),
          (((n : ℝ) + 2) ^ a * Real.exp (-(δ * (n : ℝ)))) * U1479.mult χ ρ := by
      apply Finset.sum_le_sum
      intro ρ hρ
      obtain ⟨hIs, hlow, hhigh⟩ := hmem ρ hρ
      have habs0 : (0 : ℝ) ≤ |ρ.im| := abs_nonneg _
      have hbase : (1 : ℝ) ≤ 1 + |ρ.im| := by linarith
      have hbase_le : 1 + |ρ.im| ≤ (n : ℝ) + 2 := by linarith
      have hpow : (1 + |ρ.im|) ^ a ≤ ((n : ℝ) + 2) ^ a :=
        Real.rpow_le_rpow (by linarith) hbase_le ha0
      have hexp : Real.exp (-(δ * |ρ.im|)) ≤
          Real.exp (-(δ * (n : ℝ))) := by
        apply Real.exp_le_exp.mpr
        nlinarith [hδ0]
      have hm := U1479.mult_nonneg χ ρ
      have hmul1 : U1479.mult χ ρ * (1 + |ρ.im|) ^ a ≤
          U1479.mult χ ρ * ((n : ℝ) + 2) ^ a :=
        mul_le_mul_of_nonneg_left hpow hm
      have hmul2 : (U1479.mult χ ρ * (1 + |ρ.im|) ^ a) *
            Real.exp (-(δ * |ρ.im|)) ≤
          (U1479.mult χ ρ * ((n : ℝ) + 2) ^ a) *
            Real.exp (-(δ * (n : ℝ))) :=
        mul_le_mul hmul1 hexp (Real.exp_pos _).le (by positivity)
      calc
        U1479.mult χ ρ * (1 + |ρ.im|) ^ a * Real.exp (-(δ * |ρ.im|))
            = (U1479.mult χ ρ * (1 + |ρ.im|) ^ a) *
                Real.exp (-(δ * |ρ.im|)) := by ring
        _ ≤ (U1479.mult χ ρ * ((n : ℝ) + 2) ^ a) *
              Real.exp (-(δ * (n : ℝ))) := hmul2
        _ = (((n : ℝ) + 2) ^ a * Real.exp (-(δ * (n : ℝ)))) *
              U1479.mult χ ρ := by ring
    have hcnt := hcount (n : ℝ) (Nat.cast_nonneg n) _ hmem
    calc
      ∑ ρ ∈ s.filter (fun ρ => ⌊|ρ.im|⌋₊ = n),
          U1479.mult χ ρ * (1 + |ρ.im|) ^ a * Real.exp (-(δ * |ρ.im|))
          ≤ ∑ ρ ∈ s.filter (fun ρ => ⌊|ρ.im|⌋₊ = n),
              (((n : ℝ) + 2) ^ a * Real.exp (-(δ * (n : ℝ)))) *
                U1479.mult χ ρ := h1
      _ = (((n : ℝ) + 2) ^ a * Real.exp (-(δ * (n : ℝ)))) *
            ∑ ρ ∈ s.filter (fun ρ => ⌊|ρ.im|⌋₊ = n), U1479.mult χ ρ := by
          rw [Finset.mul_sum]
      _ ≤ (((n : ℝ) + 2) ^ a * Real.exp (-(δ * (n : ℝ)))) *
            (A * Real.log ((q : ℝ) * ((n : ℝ) + 2))) := by
          apply mul_le_mul_of_nonneg_left hcnt
          positivity
      _ = (A * Real.log ((q : ℝ) * ((n : ℝ) + 2))) *
            (((n : ℝ) + 2) ^ a * Real.exp (-(δ * (n : ℝ)))) := by ring
  have houter : ∑ n ∈ Finset.range (N + 1),
        ∑ ρ ∈ s.filter (fun ρ => ⌊|ρ.im|⌋₊ = n),
          U1479.mult χ ρ * (1 + |ρ.im|) ^ a * Real.exp (-(δ * |ρ.im|)) ≤
      A * (Real.log ((q : ℝ) + 1) *
          (∑ n ∈ Finset.range (N + 1),
            ((n : ℝ) + 2) ^ a * Real.exp (-(δ * (n : ℝ)))) +
        ∑ n ∈ Finset.range (N + 1),
          Real.log ((n : ℝ) + 2) * ((n : ℝ) + 2) ^ a *
            Real.exp (-(δ * (n : ℝ)))) := by
    calc
      ∑ n ∈ Finset.range (N + 1),
          ∑ ρ ∈ s.filter (fun ρ => ⌊|ρ.im|⌋₊ = n),
            U1479.mult χ ρ * (1 + |ρ.im|) ^ a * Real.exp (-(δ * |ρ.im|))
          ≤ ∑ n ∈ Finset.range (N + 1),
              (A * Real.log ((q : ℝ) * ((n : ℝ) + 2))) *
                (((n : ℝ) + 2) ^ a * Real.exp (-(δ * (n : ℝ)))) :=
            Finset.sum_le_sum hfiber
      _ ≤ ∑ n ∈ Finset.range (N + 1),
              A * ((Real.log ((q : ℝ) + 1) +
                  Real.log ((n : ℝ) + 2)) *
                (((n : ℝ) + 2) ^ a * Real.exp (-(δ * (n : ℝ))))) := by
          apply Finset.sum_le_sum
          intro n _
          have hlogq : Real.log (q : ℝ) ≤ Real.log ((q : ℝ) + 1) :=
            Real.log_le_log hqa (by linarith)
          have hlogn2 : 0 < ((n : ℝ) + 2) := by positivity
          have hlogmul : Real.log ((q : ℝ) * ((n : ℝ) + 2)) =
              Real.log (q : ℝ) + Real.log ((n : ℝ) + 2) :=
            Real.log_mul hqa.ne' hlogn2.ne'
          rw [hlogmul]
          have hfac0 : 0 ≤ ((n : ℝ) + 2) ^ a * Real.exp (-(δ * (n : ℝ))) := by
            positivity
          have hsumlog : Real.log (q : ℝ) + Real.log ((n : ℝ) + 2) ≤
              Real.log ((q : ℝ) + 1) + Real.log ((n : ℝ) + 2) := by linarith
          have := mul_le_mul_of_nonneg_right hsumlog hfac0
          nlinarith
      _ = A * (Real.log ((q : ℝ) + 1) *
            (∑ n ∈ Finset.range (N + 1),
              ((n : ℝ) + 2) ^ a * Real.exp (-(δ * (n : ℝ)))) +
          ∑ n ∈ Finset.range (N + 1),
            Real.log ((n : ℝ) + 2) * ((n : ℝ) + 2) ^ a *
              Real.exp (-(δ * (n : ℝ)))) := by
          have hsplit : ∀ n : ℕ,
              A * ((Real.log ((q : ℝ) + 1) + Real.log ((n : ℝ) + 2)) *
                (((n : ℝ) + 2) ^ a * Real.exp (-(δ * (n : ℝ)))))
              = A * (Real.log ((q : ℝ) + 1) *
                    (((n : ℝ) + 2) ^ a * Real.exp (-(δ * (n : ℝ))))) +
                A * (Real.log ((n : ℝ) + 2) * ((n : ℝ) + 2) ^ a *
                    Real.exp (-(δ * (n : ℝ)))) := by
            intro n
            ring
          rw [Finset.sum_congr rfl (fun n _ => hsplit n)]
          rw [Finset.sum_add_distrib]
          have hS1 : (∑ n ∈ Finset.range (N + 1),
              A * (Real.log ((q : ℝ) + 1) *
                (((n : ℝ) + 2) ^ a * Real.exp (-(δ * (n : ℝ))))))
              = A * (Real.log ((q : ℝ) + 1) *
                  (∑ n ∈ Finset.range (N + 1),
                    ((n : ℝ) + 2) ^ a * Real.exp (-(δ * (n : ℝ))))) := by
            rw [← Finset.mul_sum]
            congr 1
            rw [← Finset.mul_sum]
          have hS2 : (∑ n ∈ Finset.range (N + 1),
              A * (Real.log ((n : ℝ) + 2) * ((n : ℝ) + 2) ^ a *
                Real.exp (-(δ * (n : ℝ)))))
              = A * (∑ n ∈ Finset.range (N + 1),
                  Real.log ((n : ℝ) + 2) * ((n : ℝ) + 2) ^ a *
                    Real.exp (-(δ * (n : ℝ)))) := by
            rw [← Finset.mul_sum]
          rw [hS1, hS2, mul_add]
  have hsum_p := sum_pow_exp_le_k7q2 ha0 (by linarith) hδ0 hδ2 N
  have hsum_l := log_pow_exp_sum_le_k7q2 ha0 (by linarith) hδ0 hδ2 N
  have hMpos : (0 : ℝ) ≤ max A 1 := by positivity
  have hMgeA : A ≤ max A 1 := le_max_left _ _
  have hMge1 : (1 : ℝ) ≤ max A 1 := le_max_right _ _
  have hfinal : A * (Real.log ((q : ℝ) + 1) * (100 * δ ^ (-(a + 1))) +
        10000 * δ ^ (-(a + 1)) * Real.log (1 / δ + 2)) ≤
      (10000 * max A 1) * δ ^ (-(a + 1)) *
        (Real.log ((q : ℝ) + 1) + Real.log (1 / δ + 2)) := by
    have hδpow : 0 ≤ δ ^ (-(a + 1)) := Real.rpow_nonneg hδ0.le _
    have hlogq0 : 0 ≤ Real.log ((q : ℝ) + 1) :=
      Real.log_nonneg (by linarith)
    have hL0 : 0 ≤ Real.log (1 / δ + 2) := by
      apply Real.log_nonneg
      have : 0 < 1 / δ := one_div_pos.mpr hδ0
      linarith
    have hA0 : 0 ≤ A := hA
    have hboundA : A * Real.log ((q : ℝ) + 1) * (100 * δ ^ (-(a + 1))) ≤
        10000 * max A 1 * (δ ^ (-(a + 1)) * Real.log ((q : ℝ) + 1)) := by
      have hprod0 : 0 ≤ Real.log ((q : ℝ) + 1) * δ ^ (-(a + 1)) := by positivity
      have hcoef : A * 100 ≤ 10000 * max A 1 := by nlinarith
      calc
        A * Real.log ((q : ℝ) + 1) * (100 * δ ^ (-(a + 1)))
            = (A * 100) * (Real.log ((q : ℝ) + 1) * δ ^ (-(a + 1))) := by ring
        _ ≤ (10000 * max A 1) *
              (Real.log ((q : ℝ) + 1) * δ ^ (-(a + 1))) :=
            mul_le_mul_of_nonneg_right hcoef hprod0
        _ = 10000 * max A 1 *
              (δ ^ (-(a + 1)) * Real.log ((q : ℝ) + 1)) := by ring
    have hboundL : A * (10000 * δ ^ (-(a + 1)) * Real.log (1 / δ + 2)) ≤
        10000 * max A 1 * (δ ^ (-(a + 1)) * Real.log (1 / δ + 2)) := by
      have hprod0 : 0 ≤ δ ^ (-(a + 1)) * Real.log (1 / δ + 2) := by positivity
      have hcoef : A * 10000 ≤ 10000 * max A 1 := by nlinarith [hMgeA]
      calc
        A * (10000 * δ ^ (-(a + 1)) * Real.log (1 / δ + 2))
            = (A * 10000) * (δ ^ (-(a + 1)) * Real.log (1 / δ + 2)) := by ring
        _ ≤ (10000 * max A 1) *
              (δ ^ (-(a + 1)) * Real.log (1 / δ + 2)) :=
            mul_le_mul_of_nonneg_right hcoef hprod0
    have hdist : A * (Real.log ((q : ℝ) + 1) * (100 * δ ^ (-(a + 1))) +
          10000 * δ ^ (-(a + 1)) * Real.log (1 / δ + 2)) =
        A * (Real.log ((q : ℝ) + 1) * (100 * δ ^ (-(a + 1)))) +
          A * (10000 * δ ^ (-(a + 1)) * Real.log (1 / δ + 2)) := by ring
    rw [hdist]
    calc
      A * (Real.log ((q : ℝ) + 1) * (100 * δ ^ (-(a + 1)))) +
          A * (10000 * δ ^ (-(a + 1)) * Real.log (1 / δ + 2))
          ≤ 10000 * max A 1 * (δ ^ (-(a + 1)) * Real.log ((q : ℝ) + 1)) +
              10000 * max A 1 * (δ ^ (-(a + 1)) * Real.log (1 / δ + 2)) :=
            add_le_add (by simpa [mul_assoc] using hboundA) hboundL
      _ = (10000 * max A 1) * δ ^ (-(a + 1)) *
            (Real.log ((q : ℝ) + 1) + Real.log (1 / δ + 2)) := by ring
  calc
    ∑ n ∈ Finset.range (N + 1),
        ∑ ρ ∈ s.filter (fun ρ => ⌊|ρ.im|⌋₊ = n),
          U1479.mult χ ρ * (1 + |ρ.im|) ^ a * Real.exp (-(δ * |ρ.im|))
      ≤ A * (Real.log ((q : ℝ) + 1) *
          (∑ n ∈ Finset.range (N + 1),
            ((n : ℝ) + 2) ^ a * Real.exp (-(δ * (n : ℝ)))) +
        ∑ n ∈ Finset.range (N + 1),
          Real.log ((n : ℝ) + 2) * ((n : ℝ) + 2) ^ a *
            Real.exp (-(δ * (n : ℝ)))) := houter
    _ ≤ A * (Real.log ((q : ℝ) + 1) * (100 * δ ^ (-(a + 1))) +
          10000 * δ ^ (-(a + 1)) * Real.log (1 / δ + 2)) := by
          apply mul_le_mul_of_nonneg_left ?_ hA
          have hlogq0 : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
          have h1 := mul_le_mul_of_nonneg_left hsum_p hlogq0
          have h2 := mul_le_mul_of_nonneg_left hsum_l (by norm_num : (0 : ℝ) ≤ 1)
          simp only [one_mul] at h2
          exact add_le_add h1 h2
    _ ≤ (10000 * max A 1) * δ ^ (-(Θ + 1 / 2)) *
          (Real.log ((q : ℝ) + 1) + Real.log (1 / δ + 2)) := by
          have haeq : a + 1 = Θ + 1 / 2 := by rw [hadef]; ring
          simpa [haeq] using hfinal

theorem rpow_neg_le_const_rpow_neg_k7q2 {z : ℂ} (hz : 0 < z.re)
    (hzle : ‖z‖ ≤ 7) {β Θ : ℝ} (hβ0 : 0 ≤ β) (hβΘ : β ≤ Θ) (hΘ1 : Θ < 1) :
    ‖z‖ ^ (-β) ≤ 7 * ‖z‖ ^ (-Θ) := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hpow : ‖z‖ ^ (Θ - β) ≤ 7 := by
    rcases le_total ‖z‖ 1 with hle | hge
    · have hexp : 0 ≤ Θ - β := by linarith
      calc
        ‖z‖ ^ (Θ - β) ≤ (1 : ℝ) ^ (Θ - β) :=
          Real.rpow_le_rpow hn.le hle hexp
        _ = 1 := Real.one_rpow _
        _ ≤ 7 := by norm_num
    · have hexp : 0 ≤ Θ - β := by linarith
      have hexp1 : Θ - β ≤ 1 := by linarith
      calc
        ‖z‖ ^ (Θ - β) ≤ (7 : ℝ) ^ (Θ - β) :=
          Real.rpow_le_rpow hn.le hzle hexp
        _ ≤ (7 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp1
        _ = 7 := Real.rpow_one _
  have hmul : ‖z‖ ^ (-β) * ‖z‖ ^ Θ = ‖z‖ ^ (Θ - β) := by
    rw [← Real.rpow_add hn]
    congr 1
    ring
  have hΘpos : 0 < ‖z‖ ^ Θ := Real.rpow_pos_of_pos hn Θ
  have hneg : ‖z‖ ^ (-Θ) = (‖z‖ ^ Θ)⁻¹ := by
    rw [Real.rpow_neg hn.le]
  rw [hneg]
  have hmul2 : ‖z‖ ^ (-β) * ‖z‖ ^ Θ ≤ 7 * 1 := by
    rw [hmul]; simpa using hpow
  have := mul_le_mul_of_nonneg_right hmul2 (inv_nonneg.mpr hΘpos.le)
  have hone : ‖z‖ ^ Θ * (‖z‖ ^ Θ)⁻¹ = 1 := mul_inv_cancel₀ hΘpos.ne'
  nlinarith [this, hone]
end LeanLab.HardyLittlewood1923.Decomp448d

import LeanLab.ExceptionalSet.SparseWindow779

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b

open Real Filter Finset
open BrudernPerelli1998 (F Eγ Solvable)
open U1539 (nu)
open LeanLab.ExceptionalSet.DecompJ200

/-- P0082 page 366. Two ordered positive indices whose floors have the
same binary logarithm lie in the floor window at the larger index.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem floor_bin_mem_window {γ : ℝ} (hγ : 0 < γ) {n M : ℕ} (hn : 1 ≤ n) (hm : n ≤ M)
    (hbin : Nat.log 2 ⌊F γ n⌋₊ = Nat.log 2 ⌊F γ M⌋₊) :
    n ∈ window γ M := by
  have hl : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hF : 1 ≤ F γ n := Real.one_le_exp (Real.rpow_nonneg hl _)
  have hnpos : 0 < ⌊F γ n⌋₊ := Nat.floor_pos.mpr hF
  have hlow := Nat.pow_log_le_self 2 hnpos.ne'
  rw [hbin] at hlow
  have hupp := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊F γ M⌋₊
  rw [pow_succ] at hupp
  have hnat : ⌊F γ M⌋₊ + 1 ≤ ⌊F γ n⌋₊ * 2 := by omega
  have hreal : (⌊F γ M⌋₊ : ℝ) + 1 ≤ (⌊F γ n⌋₊ : ℝ) * 2 := by exact_mod_cast hnat
  have hlo := (Nat.lt_floor_add_one (F γ M)).trans_le hreal
  have hf : (nu γ n : ℝ) = (⌊F γ n⌋₊ : ℝ) := by
    unfold nu
    rw [← Int.natCast_floor_eq_floor (zero_le_one.trans hF), Int.cast_natCast]
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (by omega), ?_, ?_⟩
  · rw [hf]
    linarith
  · rw [hf]
    exact (Nat.floor_le (zero_le_one.trans hF)).trans (BrudernPerelli1998.F_mono hγ hn hm)

/-- P0082 page 354, consequence of Theorem 1, and page 366.
For every fixed positive t the global exceptional count is bounded by
a constant times N divided by log N to the t. -/
theorem sparse_goldbach_log_exception_count (γ t : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (Eγ γ N : ℝ) ≤ C * N * Real.log N ^ (-t) := by
  classical
  let u := t + γ
  have hγ : 0 < γ := by linarith
  have hu : 0 < u := add_pos ht hγ
  obtain ⟨K, hK, hk⟩ := unsolvable_window_log_count γ u h1 h2 hu
  obtain ⟨N₀, hk⟩ := eventually_atTop.mp hk
  let H := max 1 (K * (1 / 2 : ℝ) ^ (-u))
  have hH : 1 ≤ H := le_max_left _ _
  let D := 1 / Real.log 2 + 1
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 < D := by dsimp [D]; positivity
  have hsqrt : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow := (isLittleO_log_rpow_rpow_atTop u (by norm_num : 0 < (1/2:ℝ))).bound one_pos
  refine ⟨D * H, mul_pos hD (zero_lt_one.trans_le hH), ?_⟩
  filter_upwards [hsqrt.eventually_ge_atTop (N₀ : ℝ), hlog.eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually hpow, eventually_ge_atTop 2] with N hN₀ hlogN hpow hN
  let L := Real.log (N : ℝ)
  have hL : 0 < L := zero_lt_one.trans_le hlogN
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hF : 1 ≤ F γ N := Real.one_le_exp (Real.rpow_nonneg hL.le _)
  have hpow' : L ^ u ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    change ‖L ^ u‖ ≤ 1 * ‖(N : ℝ) ^ (1/2:ℝ)‖ at hpow
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hL.le _), abs_of_nonneg (Real.rpow_nonneg hN0 _)] at hpow
    exact hpow
  have hsmall : Real.sqrt N ≤ N * L ^ (-u) := by
    rw [Real.rpow_neg hL.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hL _)]
    exact (mul_le_mul_of_nonneg_left hpow' (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hN0)
  let f (n : ℕ) := Nat.log 2 ⌊F γ n⌋₊
  let s := (Icc 1 N).filter (fun n => ¬ Solvable γ n)
  let bins := range (f N + 1)
  have hmaps : (s : Set ℕ).MapsTo f bins := by
    intro n hn
    obtain ⟨hn, _⟩ := mem_filter.mp hn
    obtain ⟨hl, hu⟩ := mem_Icc.mp hn
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right
      (Nat.floor_mono (BrudernPerelli1998.F_mono hγ hl hu))))
  have hfiber (b : ℕ) : (((s.filter (fun n => f n = b)).card : ℕ) : ℝ) ≤ H * N * L ^ (-u) := by
    let a := s.filter (fun n => f n = b)
    change (a.card : ℝ) ≤ _
    by_cases he : a.Nonempty
    · let M := a.max' he
      have hmem : M ∈ a := max'_mem _ _
      obtain ⟨hMs, hMb⟩ := mem_filter.mp hmem
      obtain ⟨hMi, _⟩ := mem_filter.mp hMs
      obtain ⟨hM1, hMN⟩ := mem_Icc.mp hMi
      have hle (n : ℕ) (hn : n ∈ a) : n ≤ M := le_max' a n hn
      by_cases hhalf : (M : ℝ) ≤ Real.sqrt N
      · have hsub : a ⊆ Icc 1 M := by
          intro n hn
          exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1).1, hle n hn⟩
        have hcard : a.card ≤ M := (card_le_card hsub).trans (by simp)
        calc
          (a.card : ℝ) ≤ M := by exact_mod_cast hcard
          _ ≤ N * L ^ (-u) := hhalf.trans hsmall
          _ ≤ H * N * L ^ (-u) := by
            have hh := mul_le_mul_of_nonneg_right hH hN0
            gcongr
            simpa using hh
      · have hhalf' := le_of_lt (lt_of_not_ge hhalf)
        have hM₀ : N₀ ≤ M := by exact_mod_cast hN₀.trans hhalf'
        have hsub : a ⊆ (window γ M).filter (fun n => ¬ Solvable γ n) := by
          intro n hn
          obtain ⟨hns, hnb⟩ := mem_filter.mp hn
          obtain ⟨hni, hbad⟩ := mem_filter.mp hns
          exact mem_filter.mpr ⟨floor_bin_mem_window hγ (mem_Icc.mp hni).1 (hle n hn)
            (hnb.trans hMb.symm), hbad⟩
        have hcount : (a.card : ℝ) ≤ blockCount γ (fun n => ¬ Solvable γ n) M := by
          unfold blockCount
          apply Nat.cast_le.mpr
          apply card_le_card
          intro n hn
          obtain ⟨hw, hbad⟩ := mem_filter.mp (hsub hn)
          simp only [mem_filter]
          exact ⟨hw, hbad⟩
        have hlogs : L * (1/2:ℝ) ≤ Real.log M := by
          simpa [Real.log_sqrt hN0, div_eq_mul_inv, L] using
            (Real.log_le_log (Real.sqrt_pos.mpr (by positivity : (0:ℝ) < N)) hhalf')
        have hscale := Real.rpow_le_rpow_of_nonpos (mul_pos hL (by norm_num : 0 < (1/2:ℝ)))
          hlogs (neg_nonpos.mpr hu.le)
        rw [Real.mul_rpow hL.le (by norm_num)] at hscale
        calc
          (a.card : ℝ) ≤ K * M * Real.log M ^ (-u) := hcount.trans (hk M hM₀)
          _ ≤ K * N * (L ^ (-u) * (1/2:ℝ) ^ (-u)) := by
            gcongr
          _ = (K * (1/2:ℝ) ^ (-u)) * N * L ^ (-u) := by ring
          _ ≤ H * N * L ^ (-u) := by gcongr; exact le_max_right _ _
    · rw [Finset.not_nonempty_iff_eq_empty.mp he]
      simp only [card_empty, CharP.cast_eq_zero]
      exact mul_nonneg (mul_nonneg (zero_le_one.trans hH) hN0) (Real.rpow_nonneg hL.le _)
  have hfloor : 0 < (⌊F γ N⌋₊ : ℝ) := by exact_mod_cast Nat.floor_pos.mpr hF
  have hbin : (bins.card : ℝ) ≤ D * L ^ γ := by
    have hlogf := Real.log_le_log hfloor (Nat.floor_le (zero_le_one.trans hF))
    have hj := Real.natLog_le_logb ⌊F γ N⌋₊ 2
    have hj' : (f N : ℝ) ≤ L ^ γ / Real.log 2 := by
      apply hj.trans
      dsimp only [Real.logb]
      apply div_le_div_of_nonneg_right _ htwo.le
      simpa only [F, Real.log_exp] using hlogf
    have hone : 1 ≤ L ^ γ := Real.one_le_rpow hlogN hγ.le
    simp only [bins, card_range, Nat.cast_add, Nat.cast_one]
    dsimp only [D]
    linarith only [hj', hone, show L ^ γ / Real.log 2 = (1 / Real.log 2) * L ^ γ by ring]
  have hcard : (Eγ γ N : ℝ) = ∑ b ∈ bins, ((s.filter (fun n => f n = b)).card : ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise hmaps
  calc
    _ ≤ ∑ _b ∈ bins, H * N * L ^ (-u) := hcard.trans_le (sum_le_sum (fun b _ => hfiber b))
    _ = bins.card * (H * N * L ^ (-u)) := by simp
    _ ≤ (D * L ^ γ) * (H * N * L ^ (-u)) :=
      mul_le_mul_of_nonneg_right hbin (by positivity)
    _ = D * H * N * L ^ (-t) := by
      have he : L ^ γ * L ^ (-u) = L ^ (-t) := by
        rw [← Real.rpow_add hL]
        congr 1
        dsimp [u]
        ring
      linear_combination D * H * N * he

open scoped Topology in
/-- P0082 page 354. The proportion of positive indices whose sparse
value has no sum of two odd primes within distance one tends to zero. -/
theorem sparse_goldbach_density_zero (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    Tendsto (fun N : ℕ => (Eγ γ N : ℝ) / N) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := sparse_goldbach_log_exception_count γ 1 h1 h2 one_pos
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hup : Tendsto (fun N : ℕ => C * Real.log N ^ (-(1 : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop one_pos).comp hlog).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · exact Eventually.of_forall fun N => by positivity
  · filter_upwards [hC, eventually_ge_atTop 1] with N hN hN1
    have hpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    rw [div_le_iff₀ hpos]
    simpa only [mul_right_comm] using hN

end LeanLab.ExceptionalSet.UpJ200.Decomp559b

/-
Proofs of the two density leaves of `SPLIT_semiprime_density_parts.lean`, P0088 page 15, and so
of `S7Semiprime.leaf_semiprime_density_integral`. The weighted prime number theorem step uses the
lab strong PNT and weighted Abel estimate from P0069 page 51 display 5.17. The Riemann sum
step compares the decreasing integrand 1 / (t log t log(m / t)) on z0 to sqrt m with its sum.
burst-20261210 S7, proved by workflow subagents and checked by the session.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_block_square_relative_model
import LeanLab.KumchevLiu2007.SemiprimeMellinPNT913

namespace LeanLab.KumchevLiu2007.BlockSplit628.S7Density

open LeanLab.KumchevLiu2007.BlockSplit628
open Task556a

/-- P0088 page 15. The discrete density of the products p r near m is the prime weighted sum
of F(n) = 1 / (n log(m / n)) over the integers n from the ceiling of z to the integer square
root of m. -/
theorem density_eq_interval_sum (z : ℝ) (m : ℕ) :
    (∑ p ∈ (Finset.range (m + 1)).filter
        (fun p : ℕ => p.Prime ∧ z ≤ (p : ℝ) ∧ p * p ≤ m),
        1 / ((p : ℝ) * Real.log ((m : ℝ) / p))) =
      ∑ n ∈ Finset.Ioc (⌈z⌉₊ - 1) (Nat.sqrt m),
        LeanLab.BHP1997.Decomp132.primeWeight n * (1 / ((n : ℝ) * Real.log ((m : ℝ) / n))) := by
  have hrw : ∀ n ∈ Finset.Ioc (⌈z⌉₊ - 1) (Nat.sqrt m),
      LeanLab.BHP1997.Decomp132.primeWeight n * (1 / ((n : ℝ) * Real.log ((m : ℝ) / n))) =
        if n.Prime then 1 / ((n : ℝ) * Real.log ((m : ℝ) / n)) else 0 := by
    intro n _
    unfold LeanLab.BHP1997.Decomp132.primeWeight
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hrw, ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  constructor
  · rintro ⟨_, hp, hz, hsq⟩
    have hc : ⌈z⌉₊ ≤ n := Nat.ceil_le.mpr hz
    have h2 := hp.two_le
    exact ⟨⟨by omega, Nat.le_sqrt.mpr hsq⟩, hp⟩
  · rintro ⟨⟨hL, hU⟩, hp⟩
    have h2 := hp.two_le
    have hsq : n * n ≤ m := Nat.le_sqrt.mp hU
    have hc : ⌈z⌉₊ ≤ n := by omega
    refine ⟨?_, hp, Nat.ceil_le.mp hc, hsq⟩
    have := Nat.le_mul_self n
    omega

end LeanLab.KumchevLiu2007.BlockSplit628.S7Density

namespace LeanLab.KumchevLiu2007.BlockSplit628.S7DensityProof

open LeanLab.KumchevLiu2007.BlockSplit628
open Task556a

/-- P0088 page 15, the integrand of the second term of f2, as a local notation. -/
local notation "Gw" => fun (m t : ℝ) => 1 / (t * Real.log t * Real.log (m / t))

lemma one_le_log_of_three_le {z : ℝ} (hz : 3 ≤ z) : 1 ≤ Real.log z := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  norm_num at this
  linarith

lemma hprod_pos {m z t : ℝ} (hz : 3 ≤ z) (ht : t ∈ Set.Icc z (Real.sqrt m)) :
    0 < t * Real.log t * Real.log (m / t) := by
  obtain ⟨h1, h2⟩ := ht
  have hm : 0 < m := by
    by_contra h; rw [not_lt] at h
    rw [Real.sqrt_eq_zero'.mpr h] at h2; linarith
  have htpos : 0 < t := by linarith
  have hlt : 1 ≤ Real.log t := one_le_log_of_three_le (by linarith)
  have hsq : t * t ≤ m := by
    have := mul_self_le_mul_self htpos.le h2
    rwa [Real.mul_self_sqrt hm.le] at this
  have hmt : t ≤ m / t := by rw [le_div_iff₀ htpos]; linarith
  have : 1 ≤ Real.log (m / t) := one_le_log_of_three_le (by linarith)
  positivity

lemma hprod_mono {m z s t : ℝ} (hz : 3 ≤ z) (hs : s ∈ Set.Icc z (Real.sqrt m))
    (ht : t ∈ Set.Icc z (Real.sqrt m)) (hst : s ≤ t) :
    s * Real.log s * Real.log (m / s) ≤ t * Real.log t * Real.log (m / t) := by
  obtain ⟨hs1, hs2⟩ := hs
  obtain ⟨ht1, ht2⟩ := ht
  have hm : 0 < m := by
    by_contra h; rw [not_lt] at h
    rw [Real.sqrt_eq_zero'.mpr h] at ht2; linarith
  have hspos : 0 < s := by linarith
  have htpos : 0 < t := by linarith
  rw [Real.log_div hm.ne' hspos.ne', Real.log_div hm.ne' htpos.ne']
  have hls : 1 ≤ Real.log s := one_le_log_of_three_le (by linarith)
  have hlst : Real.log s ≤ Real.log t := Real.log_le_log hspos hst
  have hlt2 : 2 * Real.log t ≤ Real.log m := by
    have := Real.log_le_log htpos ht2
    rw [Real.log_sqrt hm.le] at this; linarith
  have key : Real.log s * (Real.log m - Real.log s) ≤ Real.log t * (Real.log m - Real.log t) := by
    nlinarith
  have hnn : 0 ≤ Real.log s * (Real.log m - Real.log s) := by nlinarith
  calc s * Real.log s * (Real.log m - Real.log s)
      = s * (Real.log s * (Real.log m - Real.log s)) := by ring
    _ ≤ t * (Real.log t * (Real.log m - Real.log t)) := mul_le_mul hst key hnn htpos.le
    _ = _ := by ring

lemma Gw_antitone {m z : ℝ} (hz : 3 ≤ z) : AntitoneOn (Gw m) (Set.Icc z (Real.sqrt m)) := by
  intro s hs t ht hst
  dsimp only
  exact one_div_le_one_div_of_le (hprod_pos hz hs) (hprod_mono hz hs ht hst)

lemma Gw_pos {m z t : ℝ} (hz : 3 ≤ z) (ht : t ∈ Set.Icc z (Real.sqrt m)) : 0 < Gw m t := by
  dsimp only; exact one_div_pos.mpr (hprod_pos hz ht)

lemma Gw_le {m z : ℝ} (hz : 3 ≤ z) (hzm : z ≤ Real.sqrt m) : Gw m z ≤ 1 / z := by
  have hm : 0 < m := by
    by_contra h; rw [not_lt] at h
    rw [Real.sqrt_eq_zero'.mpr h] at hzm; linarith
  have hzpos : 0 < z := by linarith
  have hlz : 1 ≤ Real.log z := one_le_log_of_three_le hz
  have hsq : z * z ≤ m := by
    have := mul_self_le_mul_self hzpos.le hzm
    rwa [Real.mul_self_sqrt hm.le] at this
  have hmt : z ≤ m / z := by rw [le_div_iff₀ hzpos]; linarith
  have h2 : 1 ≤ Real.log (m / z) := one_le_log_of_three_le (by linarith)
  dsimp only
  apply one_div_le_one_div_of_le hzpos
  have : 1 ≤ Real.log z * Real.log (m / z) := by nlinarith
  nlinarith

lemma core_riemann (z : ℝ) (m : ℕ) (hz : 3 ≤ z) (hzm : z + 1 ≤ Real.sqrt (m : ℝ)) :
    |(∑ n ∈ Finset.Ioc (⌈z⌉₊ - 1) (Nat.sqrt m),
        1 / Real.log (n : ℝ) * (1 / ((n : ℝ) * Real.log ((m : ℝ) / n)))) -
      ∫ t in z..Real.sqrt (m : ℝ), Gw (m : ℝ) t| ≤ 2 / z := by
  set A := ⌈z⌉₊ with hA
  set b := Nat.sqrt m with hb
  have hzA : z ≤ (A : ℝ) := Nat.le_ceil z
  have hAz : (A : ℝ) < z + 1 := Nat.ceil_lt_add_one (by linarith)
  have hbs : (b : ℝ) ≤ Real.sqrt m := Real.nat_sqrt_le_real_sqrt
  have hsb : Real.sqrt m < b + 1 := Real.real_sqrt_lt_nat_sqrt_succ
  have hAb : A ≤ b := by
    have : (A : ℝ) < b + 1 := by linarith
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
  have hA1 : 1 ≤ A := by
    have : (1 : ℝ) ≤ A := by linarith
    exact_mod_cast this
  set N := b - A with hN
  have hbN : (b : ℝ) = A + N := by
    rw [hN]; push_cast [hAb]; ring
  -- rewrite the sum
  have hsum : (∑ n ∈ Finset.Ioc (A - 1) b,
        1 / Real.log (n : ℝ) * (1 / ((n : ℝ) * Real.log ((m : ℝ) / n)))) =
      ∑ k ∈ Finset.range (N + 1), Gw (m : ℝ) ((A : ℝ) + k) := by
    have hI : Finset.Ioc (A - 1) b = Finset.Ico A (b + 1) := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
    rw [hI, Finset.sum_Ico_eq_sum_range]
    have : b + 1 - A = N + 1 := by omega
    rw [this]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    dsimp only; push_cast; rw [div_mul_div_comm, one_mul]; congr 1; ring
  rw [hsum]
  have hanti : AntitoneOn (Gw (m : ℝ)) (Set.Icc z (Real.sqrt m)) := Gw_antitone hz
  have hantiAb : AntitoneOn (Gw (m : ℝ)) (Set.Icc (A : ℝ) ((A : ℝ) + N)) :=
    hanti.mono (Set.Icc_subset_Icc hzA (by rw [← hbN]; exact hbs))
  have hint : ∀ a c : ℝ, z ≤ a → a ≤ c → c ≤ Real.sqrt m →
      IntervalIntegrable (Gw (m : ℝ)) MeasureTheory.volume a c := by
    intro a c ha hac hc
    apply AntitoneOn.intervalIntegrable
    rw [Set.uIcc_of_le hac]
    exact hanti.mono (Set.Icc_subset_Icc ha hc)
  have hsqm : z ≤ Real.sqrt m := by linarith
  have hGpos : ∀ t ∈ Set.Icc z (Real.sqrt m), 0 ≤ Gw (m : ℝ) t := fun t ht => (Gw_pos hz ht).le
  have hGle : ∀ t ∈ Set.Icc z (Real.sqrt m), Gw (m : ℝ) t ≤ Gw (m : ℝ) z :=
    fun t ht => hanti ⟨le_refl z, hsqm⟩ ht ht.1
  have hGz : Gw (m : ℝ) z ≤ 1 / z := Gw_le hz hsqm
  -- split the integral
  have hsplit : (∫ t in z..Real.sqrt (m : ℝ), Gw (m : ℝ) t) =
      (∫ t in z..(A : ℝ), Gw (m : ℝ) t) + (∫ t in (A : ℝ)..(A : ℝ) + N, Gw (m : ℝ) t) +
        ∫ t in (A : ℝ) + N..Real.sqrt (m : ℝ), Gw (m : ℝ) t := by
    have hb' : (A : ℝ) + N ≤ Real.sqrt m := by rw [← hbN]; exact hbs
    have hAN : (A : ℝ) ≤ (A : ℝ) + N := by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
    have e1 := intervalIntegral.integral_add_adjacent_intervals
      (hint z A le_rfl hzA (hAN.trans hb')) (hint A ((A : ℝ) + N) hzA hAN hb')
    have e2 := intervalIntegral.integral_add_adjacent_intervals
      (hint z ((A : ℝ) + N) le_rfl (hzA.trans hAN) hb') (hint ((A : ℝ) + N) (Real.sqrt m) (hzA.trans hAN) hb' le_rfl)
    rw [e1, e2]
  -- bounds on the two edge integrals
  have hconst : ∀ a c : ℝ, z ≤ a → a ≤ c → c ≤ Real.sqrt m → c - a ≤ 1 →
      0 ≤ (∫ t in a..c, Gw (m : ℝ) t) ∧ (∫ t in a..c, Gw (m : ℝ) t) ≤ Gw (m : ℝ) z := by
    intro a c ha hac hc h1
    constructor
    · exact intervalIntegral.integral_nonneg hac
        (fun t ht => hGpos t ⟨ha.trans ht.1, ht.2.trans hc⟩)
    · have := intervalIntegral.integral_mono_on hac (hint a c ha hac hc)
        (intervalIntegrable_const (c := Gw (m : ℝ) z))
        (fun t ht => hGle t ⟨ha.trans ht.1, ht.2.trans hc⟩)
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      have h0 : 0 ≤ Gw (m : ℝ) z := hGpos z ⟨le_rfl, hsqm⟩
      nlinarith
  obtain ⟨hL0, hL1⟩ := hconst z A le_rfl hzA (by rw [← hbN] at *; linarith) (by linarith)
  obtain ⟨hR0, hR1⟩ := hconst ((A : ℝ) + N) (Real.sqrt m) (by rw [← hbN]; linarith)
    (by rw [← hbN]; exact hbs) le_rfl (by rw [← hbN]; linarith)
  -- sum comparisons
  have hlow : (∫ t in (A : ℝ)..(A : ℝ) + N, Gw (m : ℝ) t) ≤
      ∑ k ∈ Finset.range (N + 1), Gw (m : ℝ) ((A : ℝ) + k) := by
    rw [Finset.sum_range_succ]
    have h1 := hantiAb.integral_le_sum
    have h2 : 0 ≤ Gw (m : ℝ) ((A : ℝ) + N) :=
      hGpos _ ⟨by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)], by rw [← hbN]; exact hbs⟩
    linarith
  have hup : ∑ k ∈ Finset.range (N + 1), Gw (m : ℝ) ((A : ℝ) + k) ≤
      Gw (m : ℝ) z + ∫ t in (A : ℝ)..(A : ℝ) + N, Gw (m : ℝ) t := by
    rw [Finset.sum_range_succ']
    have h1 := hantiAb.sum_le_integral
    have h2 : Gw (m : ℝ) ((A : ℝ) + ((0 : ℕ) : ℝ)) ≤ Gw (m : ℝ) z := by
      simp only [Nat.cast_zero, add_zero]
      exact hGle _ ⟨hzA, by linarith⟩
    linarith
  rw [hsplit, abs_le]
  have h2z : 2 / z = 2 * (1 / z) := by ring
  constructor <;> nlinarith

lemma eventually_big (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → 1 < X ∧ 3 ≤ Real.log X ^ B ∧
      (Real.log X ^ B) ^ 4 ≤ windowY X ε ^ (1 / 4 : ℝ) := by
  have he : 0 < (7 / 12 + ε / 2) * (1 / 4 : ℝ) := by positivity
  have h1 := (isLittleO_log_rpow_rpow_atTop (B * 4) he).bound (c := 1) one_pos
  have h2 : Filter.Tendsto (fun x : ℝ => Real.log x ^ B) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop
  have h3 := (h1.and ((h2.eventually_ge_atTop 3).and (Filter.eventually_gt_atTop (1 : ℝ))))
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp h3
  refine ⟨X0, fun X hX => ?_⟩
  obtain ⟨hA, hL, hX1⟩ := hX0 X hX
  refine ⟨hX1, hL, ?_⟩
  have hlog0 : 0 ≤ Real.log X := Real.log_nonneg hX1.le
  have hX0' : 0 ≤ X := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg hlog0 _),
    abs_of_nonneg (Real.rpow_nonneg hX0' _)] at hA
  unfold windowY
  rw [← Real.rpow_mul hX0', ← Real.rpow_mul_natCast hlog0]
  exact_mod_cast hA

/-- P0088 page 15. The mesh error in the density integral saves any fixed power of log X. -/
theorem density_riemann_sum_log_saving (A B ε : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ m ∈ squareWindow (windowY X ε),
        |(∑ n ∈ Finset.Ioc (⌈Task506b.z0 X B ε⌉₊ - 1) (Nat.sqrt m),
            1 / Real.log (n : ℝ) * (1 / ((n : ℝ) * Real.log ((m : ℝ) / n)))) -
          (f2Weight (Task506b.z0 X B ε) (m : ℝ) - 1 / Real.log (m : ℝ))| ≤
          C * Real.log X ^ (-A) := by
  obtain ⟨X0, hX0⟩ := eventually_big B ε hB hε
  have hθ : (0 : ℝ) < (7 / 12 + ε / 2) * (1 / 4) := by positivity
  have hGrow := (isLittleO_log_rpow_rpow_atTop (A + 2 * B) hθ).bound one_pos
  obtain ⟨X1, hX1'⟩ := Filter.eventually_atTop.mp hGrow
  refine ⟨2, max X0 X1, two_pos, fun X hX m hm => ?_⟩
  obtain ⟨hX1, hL3, hL4⟩ := hX0 X ((le_max_left _ _).trans hX)
  have hGrowX := hX1' X ((le_max_right _ _).trans hX)
  set L := Real.log X ^ B with hLdef
  set Y := windowY X ε with hYdef
  set P := Y ^ (1 / 4 : ℝ) with hPdef
  have hY0 : 0 ≤ Y := by rw [hYdef]; unfold windowY; exact Real.rpow_nonneg (by linarith) _
  have hz0 : Task506b.z0 X B ε = P * (L ^ 2)⁻¹ := by
    unfold Task506b.z0 Task506b.Y
    rw [zpow_neg, zpow_ofNat]
    rfl
  have hfw : f2Weight (Task506b.z0 X B ε) (m : ℝ) - 1 / Real.log (m : ℝ) =
      ∫ t in Task506b.z0 X B ε..Real.sqrt (m : ℝ), Gw (m : ℝ) t := by
    unfold f2Weight; dsimp only; ring
  rw [hfw]
  have hL2 : 9 ≤ L ^ 2 := by nlinarith
  have hP : L ^ 2 * L ^ 2 ≤ P := by nlinarith
  have hLpos : 0 < L ^ 2 := by positivity
  have hPpos : 0 < P := by nlinarith
  have hsqY : Real.sqrt Y = P ^ 2 := by
    rw [Real.sqrt_eq_rpow, hPdef, ← Real.rpow_natCast, ← Real.rpow_mul hY0]; norm_num
  simp only [squareWindow, Finset.mem_filter] at hm
  obtain ⟨_, hm1, _⟩ := hm
  rw [hsqY] at hm1
  have hzP : P * (L ^ 2)⁻¹ ≤ P / 9 := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hL2) hPpos.le
  have hz3 : 3 ≤ P * (L ^ 2)⁻¹ := by
    rw [le_mul_inv_iff₀ hLpos]; nlinarith
  have hsqm : P / 2 ≤ Real.sqrt (m : ℝ) := by
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_); nlinarith
  have hcore := core_riemann (P * (L ^ 2)⁻¹) m hz3 (by nlinarith)
  rw [← hz0] at hcore
  refine hcore.trans ?_
  have hX0 : 0 < X := by linarith
  have hlogX := Real.log_pos hX1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlogX.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _), one_mul] at hGrowX
  have hGP : Real.log X ^ (A + 2 * B) ≤ P := by
    dsimp [P, Y, windowY]
    rw [← Real.rpow_mul hX0.le]
    exact hGrowX
  have hpowL : L ^ 2 * Real.log X ^ A = Real.log X ^ (A + 2 * B) := by
    rw [hLdef, ← Real.rpow_mul_natCast hlogX.le, ← Real.rpow_add hlogX]
    congr 1
    push_cast
    ring
  have hLA : 0 < Real.log X ^ A := Real.rpow_pos_of_pos hlogX _
  rw [hz0, Real.rpow_neg hlogX.le, ← div_eq_mul_inv (2 : ℝ) (Real.log X ^ A)]
  have hle : Real.log X ^ A ≤ P * (L ^ 2)⁻¹ := by
    rw [le_mul_inv_iff₀ hLpos, mul_comm, hpowL]
    exact hGP
  exact div_le_div_of_nonneg_left (by norm_num) hLA hle

theorem density_riemann_sum_proved (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ m ∈ squareWindow (windowY X ε),
        |(∑ n ∈ Finset.Ioc (⌈Task506b.z0 X B ε⌉₊ - 1) (Nat.sqrt m),
            1 / Real.log (n : ℝ) * (1 / ((n : ℝ) * Real.log ((m : ℝ) / n)))) -
          (f2Weight (Task506b.z0 X B ε) (m : ℝ) - 1 / Real.log (m : ℝ))| ≤
          C * (Real.log X ^ B) ^ (-2 : ℤ) := by
  obtain ⟨C, X0, hC, h⟩ := density_riemann_sum_log_saving (2 * B) B ε (by positivity) hB hε
  refine ⟨C, max 2 X0, hC, fun X hX m hm => ?_⟩
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by linarith [(le_max_left 2 X0).trans hX])
  rw [← Real.rpow_intCast, ← Real.rpow_mul hlog]
  rw [show B * ((-2 : ℤ) : ℝ) = -(2 * B) by push_cast; ring]
  exact h X ((le_max_right _ _).trans hX) m hm


theorem pntw_mono {a b m : ℝ} (ha : 0 < a) (hab : a ≤ b) (hm' : 0 < m)
    (hm : 1 ≤ Real.log (m / b)) :
    a * Real.log (m / a) ≤ b * Real.log (m / b) := by
  have hb : 0 < b := ha.trans_le hab
  have hm0 : 0 < m / b := div_pos hm' hb
  have hsplit : Real.log (m / a) = Real.log (m / b) + Real.log (b / a) := by
    rw [← Real.log_mul hm0.ne' (div_pos hb ha).ne']
    congr 1
    field_simp
  have hl : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
  have hl' : a * Real.log (b / a) ≤ b - a := by
    have := mul_le_mul_of_nonneg_left hl ha.le
    rw [mul_sub, mul_div_cancel₀ _ ha.ne'] at this
    linarith
  rw [hsplit]
  nlinarith

theorem pntw_tele (F : ℕ → ℝ) (a : ℕ) :
    ∀ b : ℕ, a ≤ b → (∀ i ∈ Finset.Ico a b, F (i + 1) ≤ F i) →
      ∑ i ∈ Finset.Ico a b, |F (i + 1) - F i| = F a - F b := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => intro _; simp
  | succ n hn ih =>
    intro h
    rw [Finset.sum_Ico_succ_top hn, ih (fun i hi => h i (by
      simp only [Finset.mem_Ico] at hi ⊢; omega))]
    have := h n (by simp only [Finset.mem_Ico]; omega)
    rw [abs_of_nonpos (by linarith)]
    ring


theorem pntw_log_ge_one {n m : ℝ} (hn : 0 < n) (hnm : n * n ≤ m) (hm : 9 ≤ m) :
    1 ≤ Real.log (m / n) := by
  have h3 : 3 ≤ m / n := by
    rw [le_div_iff₀ hn]
    by_cases h : n ≤ 3
    · nlinarith
    · nlinarith
  have he : Real.exp 1 ≤ m / n := (Real.exp_one_lt_d9.trans (by norm_num)).le.trans h3
  rw [← Real.exp_le_exp, Real.exp_log (by linarith)]
  exact he

/-- The weight F(n) = 1/(n log(m/n)) is at most 1/n and nonnegative. -/
theorem pntw_F_le {n m : ℝ} (hn : 0 < n) (hnm : n * n ≤ m) (hm : 9 ≤ m) :
    0 ≤ 1 / (n * Real.log (m / n)) ∧ 1 / (n * Real.log (m / n)) ≤ 1 / n := by
  have hl := pntw_log_ge_one hn hnm hm
  constructor
  · have : 0 < n * Real.log (m / n) := mul_pos hn (by linarith)
    positivity
  · apply one_div_le_one_div_of_le hn
    nlinarith

theorem pntw_F_anti {n m : ℝ} (hn : 0 < n) (hnm : (n + 1) * (n + 1) ≤ m) (hm : 9 ≤ m) :
    1 / ((n + 1) * Real.log (m / (n + 1))) ≤ 1 / (n * Real.log (m / n)) := by
  have hl := pntw_log_ge_one (by linarith) hnm hm
  have hl0 := pntw_log_ge_one hn (by nlinarith) hm
  apply one_div_le_one_div_of_le (mul_pos hn (by linarith))
  exact pntw_mono hn (by linarith) (by linarith) hl


/-- P0088 page 15. Weighted prime counting for the outer factor saves any fixed power of log X. -/
theorem density_pnt_weighted_log_saving (A B ε : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ m ∈ squareWindow (windowY X ε),
        |∑ n ∈ Finset.Ioc (⌈Task506b.z0 X B ε⌉₊ - 1) (Nat.sqrt m),
            (LeanLab.BHP1997.Decomp132.primeWeight n - 1 / Real.log (n : ℝ)) *
              (1 / ((n : ℝ) * Real.log ((m : ℝ) / n)))| ≤
          C * Real.log X ^ (-A) := by
  obtain ⟨Cp, hCp⟩ := LeanLab.KumchevLiu2007.Task913.primeDensity_weighted_log_saving (A + 2 * B) (by positivity)
  set K : ℝ := max Cp 5 with hKdef
  have hK5 : 5 ≤ K := le_max_right _ _
  have hKC : Cp ≤ K := le_max_left _ _
  set D : ℝ := max Cp 1 with hDdef
  have hD1 : 1 ≤ D := le_max_right _ _
  have hDC : Cp ≤ D := le_max_left _ _
  refine ⟨2 * D * (7 / 48 : ℝ) ^ (-(A + 2 * B)), max 2 (K ^ ((48 : ℝ) / 7)), by positivity, ?_⟩
  intro X hX m hm
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hLx : 0 < Real.log X := Real.log_pos (by linarith)
  set e : ℝ := 7 / 12 + ε / 2 with he
  have he0 : 7 / 12 ≤ e := by rw [he]; linarith
  set Y : ℝ := windowY X ε with hYdef
  have hYe : Y = X ^ e := rfl
  have hY0 : 0 < Y := by rw [hYe]; positivity
  set W : ℝ := Y ^ (1 / 4 : ℝ) with hWdef
  have hW0 : 0 < W := by positivity
  -- W ≥ X ^ (7/48) ≥ K
  have hWX : X ^ ((7 : ℝ) / 48) ≤ W := by
    rw [hWdef, hYe, ← Real.rpow_mul hX0.le]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    linarith
  have hKX : K ≤ X ^ ((7 : ℝ) / 48) := by
    have h1 : K ^ ((48 : ℝ) / 7) ≤ X := (le_max_right _ _).trans hX
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 7 / 48)
    rwa [← Real.rpow_mul (by linarith), show (48 : ℝ) / 7 * (7 / 48) = 1 by norm_num,
      Real.rpow_one] at h2
  have hKW : K ≤ W := hKX.trans hWX
  have hW5 : 5 ≤ W := hK5.trans hKW
  have hCW : Cp ≤ W := hKC.trans hKW
  -- sqrt Y = W ^ 2
  have hsq : Real.sqrt Y = W ^ 2 := by
    rw [Real.sqrt_eq_rpow, hWdef, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
    norm_num
  -- log W
  have hlogW : (7 / 48 : ℝ) * Real.log X ≤ Real.log W := by
    rw [hWdef, hYe, ← Real.rpow_mul hX0.le, Real.log_rpow hX0]
    nlinarith
  -- m data
  simp only [squareWindow, Finset.mem_filter, Finset.mem_range] at hm
  obtain ⟨-, hm1, hm2⟩ := hm
  rw [hsq] at hm1 hm2
  have hm9 : (9 : ℝ) ≤ m := by nlinarith
  set U : ℕ := Nat.sqrt m with hUdef
  have hUm : (U : ℝ) * U ≤ m := by exact_mod_cast Nat.sqrt_le' m |>.trans_eq' (by ring)
  have hUW : (U : ℝ) ≤ W := by nlinarith
  -- z0
  set P : ℝ := Real.log X ^ B with hPdef
  have hP0 : 0 < P := by positivity
  set z0 : ℝ := Task506b.z0 X B ε with hz0def
  have hz0 : z0 = W * P ^ (-2 : ℤ) := rfl
  have hz0pos : 0 < z0 := by rw [hz0]; positivity
  set L : ℕ := ⌈z0⌉₊ - 1 with hLdef
  have hceil : 1 ≤ ⌈z0⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hz0pos).ne'
  set F : ℕ → ℝ := fun n => 1 / ((n : ℝ) * Real.log ((m : ℝ) / n)) with hFdef
  -- facts on the interval
  have hmem : ∀ n ∈ Finset.Ioc L U, z0 ≤ (n : ℝ) ∧ (n : ℝ) * n ≤ m := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    refine ⟨Nat.ceil_le.mp (by omega), ?_⟩
    have : n * n ≤ m := Nat.le_sqrt.mp hn.2
    exact_mod_cast this
  have hRHS0 : 0 ≤ 2 * D * (7 / 48 : ℝ) ^ (-(A + 2 * B)) * Real.log X ^ (-A) := by positivity
  by_cases hLU : L ≤ U
  swap
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, abs_zero]
    exact hRHS0
  have hFb : ∀ n ∈ Finset.Ioc L U, |F n| ≤ 1 / z0 := by
    intro n hn
    obtain ⟨h1, h2⟩ := hmem n hn
    have hn0 : (0 : ℝ) < n := hz0pos.trans_le h1
    obtain ⟨h3, h4⟩ := pntw_F_le hn0 h2 hm9
    rw [abs_of_nonneg h3]
    exact h4.trans (one_div_le_one_div_of_le hz0pos h1)
  have hV : ∑ i ∈ Finset.Ico (L + 1) U, |F (i + 1) - F i| ≤ 1 / z0 := by
    by_cases h1 : L + 1 ≤ U
    · rw [pntw_tele F (L + 1) U h1]
      · have hU := hmem U (Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩)
        have hUp : (0 : ℝ) < U := hz0pos.trans_le hU.1
        have hFU := (pntw_F_le hUp hU.2 hm9).1
        have hL1 := hFb (L + 1) (Finset.mem_Ioc.mpr ⟨by omega, h1⟩)
        have := le_abs_self (F (L + 1))
        simp only [hFdef] at hFU ⊢
        simp only [hFdef] at this hL1
        linarith
      · intro i hi
        rw [Finset.mem_Ico] at hi
        have ha := hmem i (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
        have hb := hmem (i + 1) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
        have hi0 : (0 : ℝ) < i := hz0pos.trans_le ha.1
        have := pntw_F_anti hi0 (by exact_mod_cast hb.2) hm9
        simp only [hFdef]
        push_cast
        exact this
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
      positivity
  have hmain := hCp W hCW L U hLU hUW F (1 / z0) (1 / z0) (by positivity) hFb hV
  refine hmain.trans ?_
  -- arithmetic
  have hlw0 : 0 < (7 / 48 : ℝ) * Real.log X := by positivity
  have hpow : Real.log W ^ (-(A + 2 * B)) ≤ ((7 / 48 : ℝ) * Real.log X) ^ (-(A + 2 * B)) :=
    Real.rpow_le_rpow_of_nonpos hlw0 hlogW (by linarith)
  rw [Real.mul_rpow (by norm_num) hLx.le] at hpow
  have hWz : (1 / z0 + 1 / z0) * W = 2 * P ^ 2 := by
    rw [hz0, zpow_neg, zpow_two]
    field_simp
    ring
  have hlogW0 : 0 ≤ Real.log W ^ (-(A + 2 * B)) := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  calc Cp * (1 / z0 + 1 / z0) * W * Real.log W ^ (-(A + 2 * B))
      ≤ D * (1 / z0 + 1 / z0) * W * Real.log W ^ (-(A + 2 * B)) := by
        gcongr
    _ = D * (2 * P ^ 2) * Real.log W ^ (-(A + 2 * B)) := by rw [mul_assoc D, hWz]
    _ ≤ D * (2 * P ^ 2) * ((7 / 48 : ℝ) ^ (-(A + 2 * B)) * Real.log X ^ (-(A + 2 * B))) := by
        gcongr
    _ = 2 * D * (7 / 48 : ℝ) ^ (-(A + 2 * B)) * Real.log X ^ (-A) := by
        rw [hPdef, ← Real.rpow_mul_natCast hLx.le]
        calc
          _ = 2 * D * (7 / 48 : ℝ) ^ (-(A + 2 * B)) *
              (Real.log X ^ (B * (2 : ℕ)) * Real.log X ^ (-(A + 2 * B))) := by ring
          _ = _ := by
            rw [← Real.rpow_add hLx]
            congr 1
            push_cast
            ring

theorem density_pnt_weighted_proved (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ m ∈ squareWindow (windowY X ε),
        |∑ n ∈ Finset.Ioc (⌈Task506b.z0 X B ε⌉₊ - 1) (Nat.sqrt m),
            (LeanLab.BHP1997.Decomp132.primeWeight n - 1 / Real.log (n : ℝ)) *
              (1 / ((n : ℝ) * Real.log ((m : ℝ) / n)))| ≤
          C * (Real.log X ^ B) ^ (-2 : ℤ) := by
  obtain ⟨C, X0, hC, h⟩ := density_pnt_weighted_log_saving (2 * B) B ε (by positivity) hB hε
  refine ⟨C, max 2 X0, hC, fun X hX m hm => ?_⟩
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by linarith [(le_max_left 2 X0).trans hX])
  rw [← Real.rpow_intCast, ← Real.rpow_mul hlog]
  rw [show B * ((-2 : ℤ) : ℝ) = -(2 * B) by push_cast; ring]
  exact h X ((le_max_right _ _).trans hX) m hm


/-- P0088 page 15. The discrete density approximates the integral term
with any prescribed fixed power of log X in the error denominator. -/
theorem semiprime_density_integral_log_saving (A B ε : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ m ∈ squareWindow (windowY X ε),
        |(∑ p ∈ (Finset.range (m + 1)).filter
            (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ m),
            1 / ((p : ℝ) * Real.log ((m : ℝ) / p))) -
          (f2Weight (Task506b.z0 X B ε) (m : ℝ) - 1 / Real.log (m : ℝ))| ≤
          C * Real.log X ^ (-A) := by
  obtain ⟨C1, X1, hC1, h1⟩ := density_pnt_weighted_log_saving A B ε hA hB hε
  obtain ⟨C2, X2, hC2, h2⟩ := density_riemann_sum_log_saving A B ε hA hB hε
  refine ⟨C1 + C2, max X1 X2, by positivity, ?_⟩
  intro X hX m hm
  have ha := h1 X ((le_max_left _ _).trans hX) m hm
  have hb := h2 X ((le_max_right _ _).trans hX) m hm
  rw [S7Density.density_eq_interval_sum]
  set S := Finset.Ioc (⌈Task506b.z0 X B ε⌉₊ - 1) (Nat.sqrt m)
  set F : ℕ → ℝ := fun n => 1 / ((n : ℝ) * Real.log ((m : ℝ) / n))
  have hsplit : (∑ n ∈ S, LeanLab.BHP1997.Decomp132.primeWeight n * F n) =
      (∑ n ∈ S, (LeanLab.BHP1997.Decomp132.primeWeight n - 1 / Real.log (n : ℝ)) * F n) +
        ∑ n ∈ S, 1 / Real.log (n : ℝ) * F n := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun n _ => by ring)
  rw [hsplit, add_sub_assoc]
  refine (abs_add_le _ _).trans ?_
  have : (C1 + C2) * Real.log X ^ (-A) =
      C1 * Real.log X ^ (-A) + C2 * Real.log X ^ (-A) := by ring
  rw [this]
  exact add_le_add ha hb

/-- P0088 page 15. The original density estimate with saving two powers of P. -/
theorem semiprime_density_integral_proved (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ m ∈ squareWindow (windowY X ε),
        |(∑ p ∈ (Finset.range (m + 1)).filter
            (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ m),
            1 / ((p : ℝ) * Real.log ((m : ℝ) / p))) -
          (f2Weight (Task506b.z0 X B ε) (m : ℝ) - 1 / Real.log (m : ℝ))| ≤
          C * (Real.log X ^ B) ^ (-2 : ℤ) := by
  obtain ⟨C, X0, hC, h⟩ := semiprime_density_integral_log_saving (2 * B) B ε (by positivity) hB hε
  refine ⟨C, max 2 X0, hC, fun X hX m hm => ?_⟩
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by linarith [(le_max_left 2 X0).trans hX])
  rw [← Real.rpow_intCast, ← Real.rpow_mul hlog]
  rw [show B * ((-2 : ℤ) : ℝ) = -(2 * B) by push_cast; ring]
  exact h X ((le_max_right _ _).trans hX) m hm


end LeanLab.KumchevLiu2007.BlockSplit628.S7DensityProof

#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S7DensityProof.density_pnt_weighted_proved
#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S7DensityProof.density_riemann_sum_proved
#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S7DensityProof.semiprime_density_integral_proved

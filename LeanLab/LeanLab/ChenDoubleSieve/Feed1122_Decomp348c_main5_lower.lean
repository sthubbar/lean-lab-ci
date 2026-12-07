import LeanLab.ChenDoubleSieve.Decomp348a
import LeanLab.ChenDoubleSieve.Feed1122_S148_PiCompare
import LeanLab.AlmostPrimeSums.Decomp1527b

/-!
Feed split of `main5_lower` in Decomp348c, Wu 2004 page 39 equation 10.5.
Source: https://arxiv.org/pdf/0705.1652, page 39 and Lemmas 2.2 and 2.3.
The parent's main term uses N over log N. The paper applies the linear sieve,
Lemma 2.2, with the Bombieri Vinogradov input, Lemma 2.3, to the sequence of
N minus p with total size pi of N, for each pair of primes, and only then
replaces pi of N. This file splits the parent into the sieve step at size
pi of N and the prime number theorem replacement.
This file cannot import Decomp348c, so `main5` and `lowerSum5` are written out verbatim.
AI wrote the Lean code. Binary Goldbach is open.
-/
noncomputable section
open Real Finset Filter Set
open scoped Classical Topology
namespace LeanLab.ChenDoubleSieve.Feed1122.Decomp348c
open LeanLab.ChenDoubleSieve.Task275 LeanLab.ChenDoubleSieve.Task348
open Wu04Functional (IsLinearSieve IsBuchstab)

/-- Generic assembly: a lower bound with a comparison main term and a
uniform comparison of the two main terms give the lower bound for the first. -/
theorem lower_of_compare (u : ℕ → ℝ) (main mainPi : ℝ → ℕ → ℝ)
    (hsieve : ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 < B ∧ ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N → mainPi B N - η * Θ N ≤ u N)
    (hcmp : ∀ η : ℝ, 0 < η → ∀ B : ℝ, 0 < B → ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N → |main B N - mainPi B N| ≤ η * Θ N) :
    ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 < B ∧ ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N → main B N - η * Θ N ≤ u N := by
  intro η hη
  obtain ⟨B, hB, N0, hN0⟩ := hsieve (η / 2) (by positivity)
  obtain ⟨N1, hN1⟩ := hcmp (η / 2) (by positivity) B hB
  refine ⟨B, hB, max N0 N1, fun N hE hN => ?_⟩
  have h1 := hN0 N hE (le_trans (le_max_left _ _) hN)
  have h2 := (abs_le.1 (hN1 N hE (le_trans (le_max_right _ _) hN))).2
  linarith


/-- The constant of Mertens' second theorem error bound is nonnegative. -/
private theorem mertensConst_nn_f :
    0 ≤ Real.log 4 + 6 + LeanLab.BS2022GRH.PortedMertens.Mertens.E₁ := by
  have h1 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h2 : (0 : ℝ) ≤ LeanLab.BS2022GRH.PortedMertens.Mertens.E₁ :=
    tsum_nonneg LeanLab.BS2022GRH.PortedMertens.Mertens.E₁.summand_nonneg
  linarith

/-- Fixing d subtracts its logarithmic size from the residual level. -/
private theorem lowerLevel_divisor_feed_f (B : ℝ) {N d : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) :
    lowerLevel B N d = lowerLevel B N 1 - 12 * log d / log N := by
  have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  unfold lowerLevel
  simp only [Nat.cast_one, div_one]
  rw [log_div (div_pos (rpow_pos_of_pos hpos _) (rpow_pos_of_pos hlog _)).ne' hdpos.ne',
    log_rpow hpos]
  norm_num [kappa1]
  field_simp
  <;> ring

/-- All residual levels with d at most N to one third lie in one to six eventually. -/
private theorem lowerLevel_window_feed_f (B : ℝ) (hB : 0 < B) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ d : ℕ, 1 ≤ d →
      (d : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) → lowerLevel B N d ∈ Icc (1 : ℝ) 6 := by
  have hb : ∀ᶠ N : ℕ in atTop, 5 < lowerLevel B N 1 :=
    (lowerLevel_one_tendsto B).eventually (eventually_gt_nhds (by norm_num))
  have hl : ∀ᶠ N : ℕ in atTop, 1 ≤ log (N : ℝ) :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hb.and hl)
  refine ⟨max 2 K, ?_⟩
  intro N hN d hd hbound
  have hN2 : 2 ≤ N := by omega
  obtain ⟨hbase, hlogone⟩ := hK N (by omega)
  have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < log (N : ℝ) := by linarith
  have hll : 0 ≤ log (log (N : ℝ)) := log_nonneg hlogone
  have hdl : 0 ≤ log (d : ℝ) := log_nonneg (by exact_mod_cast hd)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hdup : log (d : ℝ) ≤ (1 / 3 : ℝ) * log N := by
    have he := log_le_log hdpos hbound
    rwa [log_rpow hpos] at he
  have hcorr : 0 ≤ 12 * log (d : ℝ) / log N := by positivity
  have hcorrup : 12 * log (d : ℝ) / log N ≤ 4 :=
    (div_le_iff₀ hlog).2 (by linarith)
  have hbaseup : lowerLevel B N 1 ≤ 6 := by
    rw [lowerLevel_one B hN2]
    have he : 0 ≤ 12 * B * (log (log (N : ℝ)) / log N) := by positivity
    linarith
  rw [lowerLevel_divisor_feed_f B hN2 hd]
  exact ⟨by linarith, by linarith⟩

/-- The actual finite lower sieve values are uniformly bounded on these divisor ranges.
CONDITIONAL ON IsLinearSieve only. -/
private theorem lower_values_bounded_feed_f (F f : ℝ → ℝ) (h : IsLinearSieve F f)
    (B : ℝ) (hB : 0 < B) : ∃ M : ℝ, 0 ≤ M ∧ ∃ N0 : ℕ,
      ∀ N : ℕ, N0 ≤ N → ∀ d : ℕ, 1 ≤ d →
        (d : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) → |f (lowerLevel B N d)| ≤ M := by
  have hc : ContinuousOn f (Icc (1 : ℝ) 6) := h.2.1.mono (by
    intro u hu
    change 0 < u
    linarith [hu.1])
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨N0, hN0⟩ := lowerLevel_window_feed_f B hB
  refine ⟨max M 0, le_max_right _ _, N0, ?_⟩
  intro N hN d hd hb
  have he := hM _ (hN0 N hN d hd hb)
  rw [Real.norm_eq_abs] at he
  exact he.trans (le_max_left _ _)

/-- The totient of a product of two distinct primes. -/
private theorem totient_prime_mul_f {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Nat.totient (p * q) = (p - 1) * (q - 1) := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hne), Nat.totient_prime hp,
    Nat.totient_prime hq]

/-- Mertens' second theorem on a block of exponents, in explicit form. -/
private theorem primeBlock_le_f {X Y : ℕ} (hX : 2 ≤ X) (hXY : X ≤ Y) :
    (∑ p ∈ (Finset.Ioc X Y).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
      ≤ Real.log (Real.log (Y : ℝ) / Real.log (X : ℝ)) +
        (Real.log 4 + 6 + LeanLab.BS2022GRH.PortedMertens.Mertens.E₁) / Real.log (X : ℝ) +
        (Real.log 4 + 6 + LeanLab.BS2022GRH.PortedMertens.Mertens.E₁) / Real.log (X : ℝ) := by
  set C : ℝ := Real.log 4 + 6 + LeanLab.BS2022GRH.PortedMertens.Mertens.E₁ with hC
  have hCre : 0 ≤ C := by rw [hC]; exact mertensConst_nn_f
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hlogY : 0 < Real.log (Y : ℝ) :=
    Real.log_pos (by linarith [show (2 : ℝ) ≤ (Y : ℝ) by exact_mod_cast (le_trans hX hXY)])
  have hE : ∀ z : ℕ, 2 ≤ z →
      |LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (z : ℝ)| ≤ C / Real.log (z : ℝ) := by
    intro z hz
    rw [hC]
    exact LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p.abs_le (by exact_mod_cast hz)
  have hSY : (∑ p ∈ (Finset.Ioc 0 Y).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
      = Real.log (Real.log (Y : ℝ)) + LeanLab.BS2022GRH.PortedMertens.Mertens.M +
        LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (Y : ℝ) := by
    unfold LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p
    rw [Nat.floor_natCast]
    ring
  have hSX : (∑ p ∈ (Finset.Ioc 0 X).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
      = Real.log (Real.log (X : ℝ)) + LeanLab.BS2022GRH.PortedMertens.Mertens.M +
        LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (X : ℝ) := by
    unfold LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p
    rw [Nat.floor_natCast]
    ring
  have hun : (Finset.Ioc 0 Y).filter Nat.Prime
      = (Finset.Ioc 0 X).filter Nat.Prime ∪ (Finset.Ioc X Y).filter Nat.Prime := by
    rw [← Finset.filter_union, Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le X) hXY]
  have hdisj : Disjoint ((Finset.Ioc 0 X).filter Nat.Prime)
      ((Finset.Ioc X Y).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_filter, Finset.mem_Ioc] at ha hb
    omega
  have hsplit : (∑ p ∈ (Finset.Ioc X Y).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
      = Real.log (Real.log (Y : ℝ)) - Real.log (Real.log (X : ℝ)) +
        (LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (Y : ℝ) -
          LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (X : ℝ)) := by
    rw [hun, Finset.sum_union hdisj] at hSY
    linarith [hSY, hSX]
  have hlogdiv : Real.log (Real.log (Y : ℝ)) - Real.log (Real.log (X : ℝ))
      = Real.log (Real.log (Y : ℝ) / Real.log (X : ℝ)) := by
    rw [Real.log_div hlogY.ne' hlogX.ne']
  have hEY : LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (Y : ℝ) ≤ C / Real.log (Y : ℝ) :=
    (abs_le.mp (hE Y (le_trans hX hXY))).2
  have hEX : -(C / Real.log (X : ℝ)) ≤ LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (X : ℝ) :=
    (abs_le.mp (hE X hX)).1
  have hCY : C / Real.log (Y : ℝ) ≤ C / Real.log (X : ℝ) :=
    div_le_div_of_nonneg_left hCre hlogX
      (Real.log_le_log (by linarith) (by exact_mod_cast hXY))
  have hstep1 : LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (Y : ℝ) -
      LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (X : ℝ)
      ≤ C / Real.log (Y : ℝ) + C / Real.log (X : ℝ) := by linarith [hEY, hEX]
  have hstep2 : C / Real.log (Y : ℝ) + C / Real.log (X : ℝ)
      ≤ C / Real.log (X : ℝ) + C / Real.log (X : ℝ) := by linarith [hCY]
  rw [hsplit, hlogdiv, hC]
  linarith [hstep1, hstep2]

/-- The reciprocal prime mass of a block of exponents is uniformly bounded. -/
private theorem primeBlock_eventually_le_f {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ N : ℕ in atTop,
      (∑ p ∈ (Finset.Ioc (⌊(N : ℝ) ^ a⌋₊ - 1) (⌊(N : ℝ) ^ b⌋₊)).filter Nat.Prime,
          (1 : ℝ) / (p : ℝ)) ≤ Real.log (2 * b / a) + 1 := by
  set C : ℝ := Real.log 4 + 6 + LeanLab.BS2022GRH.PortedMertens.Mertens.E₁ with hC
  have hCre : 0 ≤ C := by rw [hC]; exact mertensConst_nn_f
  have hbpos : 0 < b := ha.trans hab
  have hlogt : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have hhalf : 0 < a / 2 := by positivity
  filter_upwards [hpow.eventually_ge_atTop 4, hlogt.eventually_ge_atTop 1,
    (hlogt.const_mul_atTop hhalf).eventually_ge_atTop (Real.log 2),
    (hlogt.const_mul_atTop hhalf).eventually_ge_atTop (2 * C),
    eventually_ge_atTop (2 : ℕ)] with N hpow4 hlog1 hlog2le hC2le hN2
  have hNle : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNgt : (1 : ℝ) < (N : ℝ) := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hNgt
  set X : ℕ := ⌊(N : ℝ) ^ a⌋₊ - 1 with hXdef
  set Y : ℕ := ⌊(N : ℝ) ^ b⌋₊ with hYdef
  have hfloor4 : 4 ≤ ⌊(N : ℝ) ^ a⌋₊ := Nat.le_floor hpow4
  have hfloorle : ⌊(N : ℝ) ^ b⌋₊ ≤ (N : ℝ) ^ b := Nat.floor_le (by positivity)
  have hXeq : ((⌊(N : ℝ) ^ a⌋₊ - 1 : ℕ) : ℝ) = ((⌊(N : ℝ) ^ a⌋₊ : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ ⌊(N : ℝ) ^ a⌋₊ by omega), Nat.cast_one]
  have hfloorge : (N : ℝ) ^ a - 1 ≤ ((⌊(N : ℝ) ^ a⌋₊ : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one ((N : ℝ) ^ a)
    push_cast
    linarith
  have hX2 : 2 ≤ X := by
    rw [hXdef]; omega
  have hXY : X ≤ Y := by
    rw [hXdef, hYdef]
    have hle : (N : ℝ) ^ a ≤ (N : ℝ) ^ b :=
      (Real.rpow_lt_rpow_of_exponent_lt hNgt hab).le
    have := Nat.floor_mono hle
    omega
  have hXge : (N : ℝ) ^ a / 2 ≤ (X : ℝ) := by
    rw [hXdef, hXeq]
    push_cast [hXeq] at *
    linarith
  have hYle : (Y : ℝ) ≤ (N : ℝ) ^ b := by
    rw [hYdef]; exact Nat.floor_le (by positivity)
  have hXgt : (1 : ℝ) < (X : ℝ) := by
    have : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
    linarith
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos hXgt
  have hYgt : (1 : ℝ) < (Y : ℝ) := lt_of_lt_of_le hXgt (by exact_mod_cast hXY)
  have hlogY : 0 < Real.log (Y : ℝ) := Real.log_pos hYgt
  have hlogYle : Real.log (Y : ℝ) ≤ b * Real.log (N : ℝ) := by
    calc Real.log (Y : ℝ) ≤ Real.log ((N : ℝ) ^ b) := Real.log_le_log (by positivity) hYle
      _ = b * Real.log (N : ℝ) := Real.log_rpow hNpos b
  have hlogXge : (a / 2) * Real.log (N : ℝ) ≤ Real.log (X : ℝ) := by
    have h1 : Real.log ((N : ℝ) ^ a / 2) = a * Real.log (N : ℝ) - Real.log 2 := by
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hNpos]
    have h2 : Real.log ((N : ℝ) ^ a / 2) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by positivity) hXge
    linarith
  have hratio : Real.log (Y : ℝ) / Real.log (X : ℝ) ≤ 2 * b / a := by
    rw [div_le_iff₀ hlogX]
    have hcoef : 0 ≤ 2 * b / a := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlogXge hcoef
    have hkey : (2 * b / a) * ((a / 2) * Real.log (N : ℝ)) = b * Real.log (N : ℝ) := by
      field_simp
    rw [hkey] at hmul
    linarith
  have hCbound : C / Real.log (X : ℝ) + C / Real.log (X : ℝ) ≤ 1 := by
    have h1 : C / Real.log (X : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hlogX]
      linarith
    linarith
  have hmain := primeBlock_le_f (X := X) (Y := Y) hX2 hXY
  have hlogratio : Real.log (Real.log (Y : ℝ) / Real.log (X : ℝ)) ≤ Real.log (2 * b / a) :=
    Real.log_le_log (by positivity) hratio
  linarith

/-- The reciprocal totient mass of the Upsilon 5 pair domain is bounded. -/
private theorem lowerMass5_bounded_f :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      (∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
          (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
        (1 : ℝ) / (((q.1 : ℝ) - 1) * ((q.2 : ℝ) - 1))) ≤ K := by
  have hk1 : 0 < kappa1 := by norm_num [kappa1]
  have hk12 : kappa1 < kappa2 := by norm_num [kappa1, kappa2]
  have hk2 : 0 < kappa2 := hk1.trans hk12
  have h2k : kappa2 < 1 / 4 := by norm_num [kappa2]
  have hApos : 0 < Real.log (2 * kappa2 / kappa1) + 1 := by
    have hgt : 1 < 2 * kappa2 / kappa1 := by
      rw [lt_div_iff₀ hk1]; nlinarith
    have := Real.log_pos hgt
    linarith
  have hBpos : 0 < Real.log (2 * (1 / 4 : ℝ) / kappa2) + 1 := by
    have hgt : 1 < 2 * (1 / 4 : ℝ) / kappa2 := by
      rw [lt_div_iff₀ hk2]; norm_num [kappa2]
    have := Real.log_pos hgt
    linarith
  refine ⟨4 * (Real.log (2 * kappa2 / kappa1) + 1) * (Real.log (2 * (1 / 4 : ℝ) / kappa2) + 1),
    by nlinarith, ?_⟩
  have hpN := primeBlock_eventually_le_f hk1 hk12
  have hqN := primeBlock_eventually_le_f hk2 h2k
  filter_upwards [hpN, hqN, eventually_ge_atTop (2 : ℕ)] with N hpN hqN hN2
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  set Pp : Finset ℕ :=
    (Finset.Ioc (⌊(N : ℝ) ^ kappa1⌋₊ - 1) (⌊(N : ℝ) ^ kappa2⌋₊)).filter Nat.Prime with hPp
  set Qq : Finset ℕ :=
    (Finset.Ioc (⌊(N : ℝ) ^ kappa2⌋₊ - 1) (⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊)).filter Nat.Prime with hQq
  have hsub : Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
      (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p) ⊆ Pp ×ˢ Qq := by
    intro x hx
    have hxP : (x.1 < N ∧ x.2 < N) ∧ x.1.Prime ∧ x.2.Prime ∧ x.1.Coprime N ∧ x.2.Coprime N ∧
        (N : ℝ) ^ kappa1 ≤ (x.1 : ℝ) ∧ (x.1 : ℝ) < (N : ℝ) ^ kappa2 ∧
        (N : ℝ) ^ kappa2 ≤ (x.2 : ℝ) ∧
        (x.2 : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / (x.1 : ℝ) := by
      simpa only [Wu08Sum.P2, Finset.mem_filter, Finset.mem_product, Finset.mem_range] using hx
    obtain ⟨⟨-, -⟩, hP1, hP2, -, -, hp1, hp2, hq1, hq2⟩ := hxP
    have hfloor1 : ⌊(N : ℝ) ^ kappa1⌋₊ ≠ 0 := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) ^ kappa1 :=
        Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) hk1.le
      have h2 : 1 ≤ ⌊(N : ℝ) ^ kappa1⌋₊ := Nat.le_floor (by exact_mod_cast h1)
      omega
    have hpfloor : ((⌊(N : ℝ) ^ kappa1⌋₊ : ℕ) : ℝ) ≤ (x.1 : ℝ) := by
      have := Nat.floor_le (show (0 : ℝ) ≤ (N : ℝ) ^ kappa1 by positivity)
      linarith
    have hp_lo : ⌊(N : ℝ) ^ kappa1⌋₊ - 1 < x.1 := by
      have hle : ⌊(N : ℝ) ^ kappa1⌋₊ ≤ x.1 := by exact_mod_cast hpfloor
      exact lt_of_lt_of_le (Nat.sub_one_lt hfloor1) hle
    have hp_hi : x.1 ≤ ⌊(N : ℝ) ^ kappa2⌋₊ := Nat.le_floor (le_of_lt hp2)
    have hqfloor : ((⌊(N : ℝ) ^ kappa2⌋₊ : ℕ) : ℝ) ≤ (x.2 : ℝ) := by
      have := Nat.floor_le (show (0 : ℝ) ≤ (N : ℝ) ^ kappa2 by positivity)
      linarith
    have hfloor2 : ⌊(N : ℝ) ^ kappa2⌋₊ ≠ 0 := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) ^ kappa2 :=
        Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) hk2.le
      have h2 : 1 ≤ ⌊(N : ℝ) ^ kappa2⌋₊ := Nat.le_floor (by exact_mod_cast h1)
      omega
    have hq_lo : ⌊(N : ℝ) ^ kappa2⌋₊ - 1 < x.2 := by
      have hle : ⌊(N : ℝ) ^ kappa2⌋₊ ≤ x.2 := by exact_mod_cast hqfloor
      exact lt_of_lt_of_le (Nat.sub_one_lt hfloor2) hle
    have hq_hi : x.2 ≤ ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊ := by
      apply Nat.le_floor
      have hx1pos : (0 : ℝ) < (x.1 : ℝ) := by exact_mod_cast hP1.pos
      have hden2 : (0 : ℝ) < (N : ℝ) ^ kappa1 := by positivity
      have hnum : (0 : ℝ) ≤ (N : ℝ) ^ (1 / 2 - 2 * kappa1) := by positivity
      have hstep1 : (N : ℝ) ^ (1 / 2 - 2 * kappa1) / (x.1 : ℝ)
          ≤ (N : ℝ) ^ (1 / 2 - 2 * kappa1) / (N : ℝ) ^ kappa1 :=
        div_le_div_of_nonneg_left hnum hden2 hp1
      have hexp : (1 / 2 - 2 * kappa1) - kappa1 = 1 / 4 := by norm_num [kappa1]
      have hstep2 : (N : ℝ) ^ (1 / 2 - 2 * kappa1) / (N : ℝ) ^ kappa1 = (N : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_sub (by positivity : (0 : ℝ) < (N : ℝ)), hexp]
      linarith [hq2]
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_lo, hp_hi⟩, hP1⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq_lo, hq_hi⟩, hP2⟩⟩
  have hPp2 : ∀ p ∈ Pp, (2 : ℝ) ≤ (p : ℝ) := by
    intro p hp
    rw [hPp] at hp
    exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
  have hQq2 : ∀ q ∈ Qq, (2 : ℝ) ≤ (q : ℝ) := by
    intro q hq
    rw [hQq] at hq
    exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
  have hnn : ∀ x ∈ Pp ×ˢ Qq, (0 : ℝ) ≤ 1 / (((x.1 : ℝ) - 1) * ((x.2 : ℝ) - 1)) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
    have h1 := hPp2 x.1 hx1
    have h2 := hQq2 x.2 hx2
    have hpos : (0 : ℝ) < ((x.1 : ℝ) - 1) * ((x.2 : ℝ) - 1) := by nlinarith
    exact div_nonneg zero_le_one hpos.le
  have hstep : (∑ x ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧
        (p : ℝ) < (N : ℝ) ^ kappa2 ∧ (N : ℝ) ^ kappa2 ≤ q ∧
        (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
        (1 : ℝ) / (((x.1 : ℝ) - 1) * ((x.2 : ℝ) - 1)))
      ≤ ∑ x ∈ Pp ×ˢ Qq, (1 : ℝ) / (((x.1 : ℝ) - 1) * ((x.2 : ℝ) - 1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => hnn x hx)
  have hprod : (∑ x ∈ Pp ×ˢ Qq, (1 : ℝ) / (((x.1 : ℝ) - 1) * ((x.2 : ℝ) - 1)))
      = (∑ p ∈ Pp, (1 : ℝ) / ((p : ℝ) - 1)) * (∑ q ∈ Qq, (1 : ℝ) / ((q : ℝ) - 1)) := by
    rw [Finset.sum_product]
    have hinner : ∀ a ∈ Pp, (∑ b ∈ Qq, (1 : ℝ) / (((a : ℝ) - 1) * ((b : ℝ) - 1)))
        = (1 / ((a : ℝ) - 1)) * (∑ b ∈ Qq, (1 : ℝ) / ((b : ℝ) - 1)) := by
      intro a _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      simp only [one_div, mul_inv]
    rw [Finset.sum_congr rfl hinner, Finset.sum_mul]
  have hPle : (∑ p ∈ Pp, (1 : ℝ) / ((p : ℝ) - 1))
      ≤ 2 * (Real.log (2 * kappa2 / kappa1) + 1) := by
    rw [hPp]
    have hpt : ∀ p ∈ (Finset.Ioc (⌊(N : ℝ) ^ kappa1⌋₊ - 1) (⌊(N : ℝ) ^ kappa2⌋₊)).filter Nat.Prime,
        (1 : ℝ) / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        have := (Finset.mem_filter.mp hp).2
        exact_mod_cast this.two_le
      have hpos : (0 : ℝ) < (p : ℝ) := by linarith
      rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) - 1) hpos]
      nlinarith
    calc (∑ p ∈ (Finset.Ioc (⌊(N : ℝ) ^ kappa1⌋₊ - 1) (⌊(N : ℝ) ^ kappa2⌋₊)).filter Nat.Prime,
          (1 : ℝ) / ((p : ℝ) - 1))
        ≤ ∑ p ∈ (Finset.Ioc (⌊(N : ℝ) ^ kappa1⌋₊ - 1) (⌊(N : ℝ) ^ kappa2⌋₊)).filter Nat.Prime,
            2 / (p : ℝ) := Finset.sum_le_sum hpt
      _ = 2 * (∑ p ∈ (Finset.Ioc (⌊(N : ℝ) ^ kappa1⌋₊ - 1) (⌊(N : ℝ) ^ kappa2⌋₊)).filter Nat.Prime,
            (1 : ℝ) / (p : ℝ)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun p _ => by ring)
      _ ≤ 2 * (Real.log (2 * kappa2 / kappa1) + 1) := by linarith [hpN]
  have hQle : (∑ q ∈ Qq, (1 : ℝ) / ((q : ℝ) - 1))
      ≤ 2 * (Real.log (2 * (1 / 4 : ℝ) / kappa2) + 1) := by
    rw [hQq]
    have hqt : ∀ p ∈ (Finset.Ioc (⌊(N : ℝ) ^ kappa2⌋₊ - 1) (⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊)).filter Nat.Prime,
        (1 : ℝ) / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        have := (Finset.mem_filter.mp hp).2
        exact_mod_cast this.two_le
      have hpos : (0 : ℝ) < (p : ℝ) := by linarith
      rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) - 1) hpos]
      nlinarith
    calc (∑ p ∈ (Finset.Ioc (⌊(N : ℝ) ^ kappa2⌋₊ - 1) (⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊)).filter Nat.Prime,
          (1 : ℝ) / ((p : ℝ) - 1))
        ≤ ∑ p ∈ (Finset.Ioc (⌊(N : ℝ) ^ kappa2⌋₊ - 1) (⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊)).filter Nat.Prime,
            2 / (p : ℝ) := Finset.sum_le_sum hqt
      _ = 2 * (∑ p ∈ (Finset.Ioc (⌊(N : ℝ) ^ kappa2⌋₊ - 1) (⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊)).filter Nat.Prime,
            (1 : ℝ) / (p : ℝ)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun p _ => by ring)
      _ ≤ 2 * (Real.log (2 * (1 / 4 : ℝ) / kappa2) + 1) := by linarith [hqN]
  calc (∑ x ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
        (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
        (1 : ℝ) / (((x.1 : ℝ) - 1) * ((x.2 : ℝ) - 1)))
      ≤ (∑ p ∈ Pp, (1 : ℝ) / ((p : ℝ) - 1)) * (∑ q ∈ Qq, (1 : ℝ) / ((q : ℝ) - 1)) := by
        rw [← hprod]; exact hstep
    _ ≤ (2 * (Real.log (2 * kappa2 / kappa1) + 1)) *
          (2 * (Real.log (2 * (1 / 4 : ℝ) / kappa2) + 1)) := by
        apply mul_le_mul hPle hQle
        · apply Finset.sum_nonneg
          intro q hq
          have hq2 := hQq2 q hq
          exact div_nonneg zero_le_one (by linarith)
        · nlinarith [hApos]
    _ = 4 * (Real.log (2 * kappa2 / kappa1) + 1) *
          (Real.log (2 * (1 / 4 : ℝ) / kappa2) + 1) := by ring


/-! ## What the file can supply towards `main5Pi_lower`

`main5Pi_lower` is the linear sieve lower bound of Wu 2004 Lemma 2.2 at level
`pi of N`, and its statement is exactly that estimate: by `scaledDensity_tendsto`
the coefficient `pi N * lowerDensity N / Theta N` tends to `24 / e^gamma`, and the
prime pair sum is positive on `F5`, so the main term is a positive multiple of
`Theta N` and no bound on `sieveTerms N 5` alone can replace the sieve step.
The lemmas below supply the two parts of the supply that do not need Lemma 2.2. -/

/-- The paper's constant `C_N` is positive: its Euler product factor is at least one
and the twin prime constant is positive. -/
private theorem CN_pos_feed_f (N : ℕ) : 0 < CN N := by
  have h1 : (1 : ℝ) ≤ oddFactor N := LeanLab.ChenExplicit.one_le_oddFactor N
  have h2 : 0 < LeanLab.ChenExplicit.twinC := LeanLab.ChenExplicit.twinC_pos
  calc (0 : ℝ) < 1 * LeanLab.ChenExplicit.twinC := by linarith
    _ ≤ oddFactor N * LeanLab.ChenExplicit.twinC := mul_le_mul_of_nonneg_right h1 h2.le
    _ = CN N := rfl

/-- The lower density is nonnegative for even `N`; the factor at two is the zero one
and every other factor is positive. -/
private theorem lowerDensity_nonneg_feed_f {N : ℕ} : 0 ≤ lowerDensity N := by
  refine Finset.prod_nonneg (fun p hp => ?_)
  have hp2 : 2 ≤ p := (Wu41.mem_PS.mp hp).1.two_le
  have hp1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by
    have h : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hle : 1 / ((p : ℝ) - 1) ≤ 1 := by
    rw [div_le_iff₀ hpos]
    linarith
  linarith

/-- `pi of N` times the lower density is eventually at most a constant times `Theta N`:
the prime number theorem bounds `pi of N` by `2 N / log N`, and the normalised Euler
product has the finite limit `24 / e^gamma`. -/
private theorem primeCounting_mul_lowerDensity_le_f :
    ∃ K : ℝ, 0 < K ∧ ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (Nat.primeCounting N : ℝ) * lowerDensity N ≤ K * Θ N := by
  set L : ℝ := 2 / (kappa1 * Real.exp Real.eulerMascheroniConstant) with hLdef
  have hS : Tendsto scaledDensity evenAtTop (𝓝 L) := scaledDensity_tendsto
  have hSb : ∀ᶠ N : ℕ in evenAtTop, scaledDensity N ≤ |L| + 1 :=
    hS.eventually (eventually_le_nhds (by linarith [le_abs_self L]))
  have hpi : Tendsto (fun N : ℕ => (Nat.primeCounting N : ℝ) * log N / (N : ℝ))
      atTop (𝓝 1) := LeanLab.ChenDoubleSieve.Feed1122.S148.primeCounting_pnt_proved
  have hpib : ∀ᶠ N : ℕ in atTop, (Nat.primeCounting N : ℝ) * log N / (N : ℝ) ≤ 2 :=
    hpi.eventually (eventually_le_nhds (by norm_num))
  have hs1 : ∀ᶠ N : ℕ in atTop, Even N → scaledDensity N ≤ |L| + 1 := by
    rw [evenAtTop] at hSb
    exact Filter.eventually_inf_principal.mp hSb
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 (hs1.and (hpib.and (eventually_ge_atTop 2)))
  refine ⟨2 * (|L| + 1), by positivity, N1, fun N hEven hN => ?_⟩
  obtain ⟨hs, hpN, hN2⟩ := hN1 N hN
  have hs' := hs hEven
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  have hlog : 0 < log (N : ℝ) := by
    apply log_pos
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  have hCN : 0 < CN N := CN_pos_feed_f N
  have hVle : lowerDensity N ≤ (|L| + 1) * CN N / log (N : ℝ) := by
    have h1 : log (N : ℝ) * lowerDensity N ≤ (|L| + 1) * CN N :=
      (div_le_iff₀ hCN).mp hs'
    rw [le_div_iff₀ hlog]
    linarith
  have hpile : (Nat.primeCounting N : ℝ) ≤ 2 * (N : ℝ) / log (N : ℝ) := by
    have h1 : (Nat.primeCounting N : ℝ) * log (N : ℝ) ≤ 2 * (N : ℝ) := by
      have h2 := (div_le_iff₀ hNpos).mp hpN
      linarith
    rw [le_div_iff₀ hlog]
    linarith
  have hVnn : 0 ≤ lowerDensity N := lowerDensity_nonneg_feed_f
  have h2N : (0 : ℝ) ≤ 2 * (N : ℝ) / log (N : ℝ) := by positivity
  have hprod : (Nat.primeCounting N : ℝ) * lowerDensity N ≤
      (2 * (N : ℝ) / log (N : ℝ)) * ((|L| + 1) * CN N / log (N : ℝ)) := by
    apply mul_le_mul hpile hVle hVnn h2N
  have heq : (2 * (N : ℝ) / log (N : ℝ)) * ((|L| + 1) * CN N / log (N : ℝ)) =
      (2 * (|L| + 1)) * Θ N := by
    unfold Θ
    field_simp
  rw [← heq]
  exact hprod

/-- The finite step of the lower bound sieve for one sifted set `A_d`, with the
density `X` of `A_d` left arbitrary: sum the weight inequality over the sequence,
exchange the sums, use that every modulus is coprime to `d` and that
`d * q` divides `a` exactly when `d` and `q` do, and bound each weighted progression
discrepancy below by minus its absolute value. This is `Task367.pair_sifted_ge_of_weights5`
with `li N` abstracted to `X`, so that it applies with `Nat.primeCounting N` in place
of `li N`, and with the modulus set passed in. -/
private theorem sieve_step_of_weights_feed_f (N d : ℕ) (M : Finset ℕ) (w : ℕ → ℝ) (X : ℝ)
    (hcop : ∀ q ∈ M, Nat.Coprime d q)
    (hw : ∀ q, |w q| ≤ 1)
    (hs : ∀ n : ℕ, ∑ q ∈ M.filter (fun q => q ∣ n), w q ≤
      if Wu41.Sifted N ((N : ℝ) ^ kappa1) n then 1 else 0) :
    X / (Nat.totient d : ℝ) * (∑ q ∈ M, w q / (Nat.totient q : ℝ)) -
      ∑ q ∈ M, |(#((primeSequence N).filter (fun a => d * q ∣ a)) : ℝ) -
        X / (Nat.totient (d * q) : ℝ)| ≤
      (Wu41.S (primeSequence N) d N ((N : ℝ) ^ kappa1) : ℝ) := by
  set A := primeSequence N with hA
  set z : ℝ := (N : ℝ) ^ kappa1 with hz
  have hdvd : ∀ q ∈ M, ∀ a : ℕ, (d * q ∣ a ↔ d ∣ a ∧ q ∣ a) := by
    intro q hq a
    exact ⟨fun h => ⟨dvd_trans (dvd_mul_right d q) h, dvd_trans (dvd_mul_left q d) h⟩,
      fun h => (hcop q hq).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  have hS : (Wu41.S A d N z : ℝ) =
      ∑ a ∈ A.filter (fun a => d ∣ a), (if Wu41.Sifted N z a then (1 : ℝ) else 0) := by
    rw [Finset.sum_boole, Finset.filter_filter]
    rfl
  have h2 : ∑ a ∈ A.filter (fun a => d ∣ a), ∑ q ∈ M.filter (fun q => q ∣ a), w q ≤
      (Wu41.S A d N z : ℝ) := by
    rw [hS]
    exact Finset.sum_le_sum (fun a _ => hs a)
  have h3 : ∑ a ∈ A.filter (fun a => d ∣ a), ∑ q ∈ M.filter (fun q => q ∣ a), w q =
      ∑ q ∈ M, w q * (#(A.filter (fun a => d * q ∣ a)) : ℝ) := by
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_filter (fun q => q ∣ a) w)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q hq
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, Finset.filter_filter]
    congr 3
    apply Finset.filter_congr
    intro a _
    exact (hdvd q hq a).symm
  have h4 : ∀ q ∈ M, X / (Nat.totient d : ℝ) * (w q / (Nat.totient q : ℝ)) -
      |(#(A.filter (fun a => d * q ∣ a)) : ℝ) - X / (Nat.totient (d * q) : ℝ)| ≤
      w q * (#(A.filter (fun a => d * q ∣ a)) : ℝ) := by
    intro q hq
    set Y : ℝ := (#(A.filter (fun a => d * q ∣ a)) : ℝ) with hY
    have htot : (Nat.totient (d * q) : ℝ) = (Nat.totient d : ℝ) * (Nat.totient q : ℝ) := by
      rw [Nat.totient_mul (hcop q hq)]
      push_cast
      ring
    have h1 := neg_abs_le (w q * (Y - X / (Nat.totient (d * q) : ℝ)))
    rw [abs_mul] at h1
    have h5 := mul_le_mul_of_nonneg_right (hw q)
      (abs_nonneg (Y - X / (Nat.totient (d * q) : ℝ)))
    have heq : w q * Y = X / (Nat.totient d : ℝ) * (w q / (Nat.totient q : ℝ)) +
        w q * (Y - X / (Nat.totient (d * q) : ℝ)) := by
      rw [htot]
      ring
    rw [heq]
    linarith
  calc _ = ∑ q ∈ M, (X / (Nat.totient d : ℝ) * (w q / (Nat.totient q : ℝ)) -
      |(#(A.filter (fun a => d * q ∣ a)) : ℝ) - X / (Nat.totient (d * q) : ℝ)|) := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ ∑ q ∈ M, w q * (#(A.filter (fun a => d * q ∣ a)) : ℝ) := Finset.sum_le_sum h4
    _ = _ := h3.symm
    _ ≤ _ := h2

/-- **What `main5Pi_lower` still needs, and only this.** If for every pair of the
`F5` domain there are lower bound sieve weights on some family of modulus sets `M`
that dominate `lowerDensity N * f (lowerLevel B N (p q))` up to a relative `delta`
(thin part: the weights `w` bounded by one, the lower bound sieve inequality for every
`n`, the density sum at least `lowerDensity N * (f (lowerLevel B N (p q)) - delta)`),
and if the summed progression discrepancy of `M` is at most `epsilon * Theta N`,
then the leaf `main5Pi_lower` holds. Both conditions are statements about `M` alone;
the first is Wu 2004 Lemma 2.2 (Iwaniec's Rosser weights), the second is Lemma 2.3
(Bombieri Vinogradov at the level `N ^ (1/2) / log N ^ B`). -/
private theorem main5Pi_lower_of_pair_inputs_f (F f : ℝ → ℝ) (h : IsLinearSieve F f)
    (M : ℕ → ℕ → ℕ → Finset ℕ)
    (hcop : ∀ (N p q : ℕ), ∀ r ∈ M N p q, Nat.Coprime (p * q) r)
    (hweights : ∀ δ : ℝ, 0 < δ → ∀ B : ℝ, 0 < B → ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N → ∀ p q : ℕ, p.Prime → q.Prime →
        (N : ℝ) ^ kappa1 ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
          (N : ℝ) ^ kappa2 ≤ (q : ℝ) ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / (p : ℝ) →
        ∃ w : ℕ → ℝ, (∀ r, |w r| ≤ 1) ∧
          (∀ n : ℕ, ∑ r ∈ (M N p q).filter (fun r => r ∣ n), w r ≤
            if Wu41.Sifted N ((N : ℝ) ^ kappa1) n then 1 else 0) ∧
          lowerDensity N * (f (lowerLevel B N (p * q)) - δ) ≤
            ∑ r ∈ M N p q, w r / (Nat.totient r : ℝ))
    (hremainder : ∀ ε : ℝ, 0 < ε → ∀ B : ℝ, 0 < B → ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N →
        (∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
            (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
          ∑ r ∈ M N q.1 q.2,
            |(#((primeSequence N).filter (fun a => q.1 * q.2 * r ∣ a)) : ℝ) -
              (Nat.primeCounting N : ℝ) / (Nat.totient (q.1 * q.2 * r) : ℝ)|) ≤ ε * Θ N) :
    ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 < B ∧ ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N →
        (Nat.primeCounting N : ℝ) * lowerDensity N *
            (∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
                (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
              f (lowerLevel B N (q.1 * q.2)) / (Nat.totient (q.1 * q.2) : ℝ))
          - η * Θ N ≤ sieveTerms N 5 := by
  intro η hη
  obtain ⟨K, hKpos, NK, hK⟩ := primeCounting_mul_lowerDensity_le_f
  obtain ⟨KM, hKMpos, hKM⟩ := lowerMass5_bounded_f
  obtain ⟨NM, hNM⟩ := eventually_atTop.1 hKM
  set δ : ℝ := η / (2 * (K * KM + 1)) with hδdef
  have hδpos : 0 < δ := by rw [hδdef]; positivity
  have hδsmall : δ * (K * KM) ≤ η / 2 := by
    rw [hδdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [hKpos, hKMpos, hη]
  obtain ⟨NW, hNW⟩ := hweights δ hδpos 1 one_pos
  obtain ⟨NR, hNR⟩ := hremainder (η / 2) (by linarith) 1 one_pos
  refine ⟨1, one_pos, max (max NW NR) (max NK NM), fun N hE hN => ?_⟩
  have hNW' : NW ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNR' : NR ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNK' : NK ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNM' : NM ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hpair : ∀ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
      (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
      (Nat.primeCounting N : ℝ) * lowerDensity N *
          (f (lowerLevel 1 N (q.1 * q.2)) / (Nat.totient (q.1 * q.2) : ℝ)) -
        δ * ((Nat.primeCounting N : ℝ) * lowerDensity N) *
          (1 / (Nat.totient (q.1 * q.2) : ℝ)) -
        ∑ r ∈ M N q.1 q.2,
          |(#((primeSequence N).filter (fun a => q.1 * q.2 * r ∣ a)) : ℝ) -
            (Nat.primeCounting N : ℝ) / (Nat.totient (q.1 * q.2 * r) : ℝ)| ≤
        (Wu41.S (primeSequence N) (q.1 * q.2) N ((N : ℝ) ^ kappa1) : ℝ) := by
    intro q hq
    simp only [Wu08Sum.P2, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
    obtain ⟨-, hp1, hp2, -, -, hcond⟩ := hq
    obtain ⟨hz1, hk1, hz2, hk2⟩ := hcond
    obtain ⟨w, hw, hs, hdens⟩ := hNW N hE hNW' q.1 q.2 hp1 hp2 ⟨hz1, hk1, hz2, hk2⟩
    have hstep := sieve_step_of_weights_feed_f N (q.1 * q.2) (M N q.1 q.2) w
      (Nat.primeCounting N : ℝ) (fun r hr => hcop N q.1 q.2 r hr) hw hs
    have hpi0 : 0 ≤ (Nat.primeCounting N : ℝ) := by positivity
    have hc : 0 ≤ (Nat.primeCounting N : ℝ) / (Nat.totient (q.1 * q.2) : ℝ) :=
      div_nonneg hpi0 (Nat.cast_nonneg _)
    have hm := mul_le_mul_of_nonneg_left hdens hc
    have heq : (Nat.primeCounting N : ℝ) / (Nat.totient (q.1 * q.2) : ℝ) *
        (lowerDensity N * (f (lowerLevel 1 N (q.1 * q.2)) - δ)) =
        (Nat.primeCounting N : ℝ) * lowerDensity N *
            (f (lowerLevel 1 N (q.1 * q.2)) / (Nat.totient (q.1 * q.2) : ℝ)) -
          δ * ((Nat.primeCounting N : ℝ) * lowerDensity N) *
            (1 / (Nat.totient (q.1 * q.2) : ℝ)) := by ring
    rw [heq] at hm
    linarith
  have hsum := Finset.sum_le_sum hpair
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  have hS5 : sieveTerms N 5 =
      ∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
          (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
        (Wu41.S (primeSequence N) (q.1 * q.2) N ((N : ℝ) ^ kappa1) : ℝ) := by
    rw [← Nat.cast_sum]
    rfl
  rw [hS5] at *
  have hmassle : (∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
      (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
      (1 : ℝ) / (Nat.totient (q.1 * q.2) : ℝ)) ≤ KM := by
    have heq : (∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧
        (p : ℝ) < (N : ℝ) ^ kappa2 ∧ (N : ℝ) ^ kappa2 ≤ q ∧
        (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
        (1 : ℝ) / (Nat.totient (q.1 * q.2) : ℝ))
        = ∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧
          (p : ℝ) < (N : ℝ) ^ kappa2 ∧ (N : ℝ) ^ kappa2 ≤ q ∧
          (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
          (1 : ℝ) / (((q.1 : ℝ) - 1) * ((q.2 : ℝ) - 1)) := by
      apply Finset.sum_congr rfl
      intro q hq
      simp only [Wu08Sum.P2, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
      obtain ⟨-, hp1, hp2, -, -, hcond⟩ := hq
      obtain ⟨-, hk1, hz2, -⟩ := hcond
      have hne : q.1 ≠ q.2 := by
        intro hh
        rw [hh] at hk1
        linarith
      have htot := totient_prime_mul_f hp1 hp2 hne
      have h1 : 1 ≤ q.1 := by have := hp1.two_le; omega
      have h2 : 1 ≤ q.2 := by have := hp2.two_le; omega
      have hcast : (((q.1 - 1) * (q.2 - 1) : ℕ) : ℝ) =
          ((q.1 : ℝ) - 1) * ((q.2 : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_one]
      rw [htot, hcast]
    rw [heq]
    exact hNM N hNM'
  have hKle := hK N hE hNK'
  have hRem := hNR N hE hNR'
  have hV0 : 0 ≤ lowerDensity N := lowerDensity_nonneg_feed_f (N := N)
  have hpi0 : (0 : ℝ) ≤ (Nat.primeCounting N : ℝ) := by positivity
  have hdt : 0 ≤ δ * ((Nat.primeCounting N : ℝ) * lowerDensity N) := by positivity
  have hδbound : δ * ((Nat.primeCounting N : ℝ) * lowerDensity N) *
      (∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
        (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
        (1 : ℝ) / (Nat.totient (q.1 * q.2) : ℝ)) ≤ (η / 2) * Θ N := by
    have h1 : δ * ((Nat.primeCounting N : ℝ) * lowerDensity N) ≤ δ * (K * Θ N) := by
      have h2 : δ * ((Nat.primeCounting N : ℝ) * lowerDensity N) ≤ δ * (K * Θ N) := by
        apply mul_le_mul_of_nonneg_left hKle (le_of_lt hδpos)
      exact h2
    have h3 : δ * ((Nat.primeCounting N : ℝ) * lowerDensity N) *
        (∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
          (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
          (1 : ℝ) / (Nat.totient (q.1 * q.2) : ℝ)) ≤
        (δ * (K * Θ N)) * KM := by
      apply mul_le_mul h1 hmassle
      · apply Finset.sum_nonneg
        intro q hq
        have hq' := hq
        simp only [Wu08Sum.P2, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq'
        obtain ⟨-, hp1, hp2, -, -, -⟩ := hq'
        have hne : q.1 * q.2 ≠ 0 := mul_ne_zero hp1.ne_zero hp2.ne_zero
        have hpos : (0 : ℝ) < (Nat.totient (q.1 * q.2) : ℝ) := by
          have h0 : 0 < Nat.totient (q.1 * q.2) := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hne)
          exact_mod_cast h0
        exact div_nonneg zero_le_one hpos.le
      · have hΘ : 0 ≤ Θ N := by
          unfold Θ
          have h0 : (0 : ℝ) ≤ CN N := (CN_pos_feed_f N).le
          positivity
        positivity
    calc δ * ((Nat.primeCounting N : ℝ) * lowerDensity N) *
        (∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
          (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
          (1 : ℝ) / (Nat.totient (q.1 * q.2) : ℝ))
        ≤ (δ * (K * Θ N)) * KM := h3
      _ = (δ * (K * KM)) * Θ N := by ring
      _ ≤ (η / 2) * Θ N := by
          apply mul_le_mul_of_nonneg_right hδsmall
          unfold Θ
          have h0 : (0 : ℝ) ≤ CN N := (CN_pos_feed_f N).le
          positivity
  linarith

/-- **The residual level on `F5` stays in the elementary range.** On the `F5` pair
domain the pair product is at least `N ^ (kappa1 + kappa2)`, so the residual level
`lowerLevel B N (p q)` is at most `(1 / 2 - kappa1 - kappa2) / kappa1 = 18 / 5`, and
the logarithmic loss of the level only lowers it. Hence `main5Pi_lower` needs the
linear sieve only on `2 ≤ s ≤ 18 / 5 ≤ 4`, where the sharp lower sieve function is
the closed form `2 * exp gamma * log (s - 1) / s`; it does not need the second
Buchstab range. -/
private theorem lowerLevel_pair_le_four_f (B : ℝ) (hB : 0 ≤ B) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∀ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
        (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
      lowerLevel B N (q.1 * q.2) ≤ 4 := by
  have hk1 : 0 < kappa1 := by norm_num [kappa1]
  have hkey : (1 / 2 - kappa1 - kappa2) / kappa1 ≤ 4 := by norm_num [kappa1, kappa2]
  refine ⟨3, fun N hN q hq => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNgt : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog : 0 < log (N : ℝ) := log_pos hNgt
  have hlog3 : (1 : ℝ) < log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
  have hlog1 : (1 : ℝ) ≤ log (N : ℝ) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by exact_mod_cast hN : (3 : ℝ) ≤ (N : ℝ))
    linarith
  simp only [Wu08Sum.P2, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
  obtain ⟨-, hp1, hp2, -, -, hcond⟩ := hq
  obtain ⟨hz1, -, hz2, -⟩ := hcond
  have hprod : (N : ℝ) ^ (kappa1 + kappa2) ≤ ((q.1 * q.2 : ℕ) : ℝ) := by
    rw [Real.rpow_add hNpos]
    push_cast
    exact mul_le_mul hz1 hz2 (by positivity) (by positivity)
  have hlogprod : (kappa1 + kappa2) * log (N : ℝ) ≤ log ((q.1 * q.2 : ℕ) : ℝ) := by
    have h1 : log ((N : ℝ) ^ (kappa1 + kappa2)) ≤ log ((q.1 * q.2 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) hprod
    rwa [Real.log_rpow hNpos] at h1
  have hquant : (0 : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B :=
    div_pos (Real.rpow_pos_of_pos hNpos _) (Real.rpow_pos_of_pos hlog B)
  have hnat : (0 : ℝ) < ((q.1 * q.2 : ℕ) : ℝ) := by
    have h1 : 0 < q.1 * q.2 := Nat.mul_pos hp1.pos hp2.pos
    exact_mod_cast h1
  have hsplit : log (((N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B) / ((q.1 * q.2 : ℕ) : ℝ)) =
      ((1 / 2) * log (N : ℝ) - B * log (log (N : ℝ))) - log ((q.1 * q.2 : ℕ) : ℝ) := by
    rw [Real.log_div hquant.ne' hnat.ne',
      Real.log_div (Real.rpow_pos_of_pos hNpos _).ne' (Real.rpow_pos_of_pos hlog B).ne',
      Real.log_rpow hNpos, Real.log_rpow hlog]
  have hden : log ((N : ℝ) ^ kappa1) = kappa1 * log (N : ℝ) := Real.log_rpow hNpos kappa1
  have hdenpos : (0 : ℝ) < log ((N : ℝ) ^ kappa1) := by
    rw [hden]; positivity
  have hloglog : 0 ≤ log (log (N : ℝ)) := log_nonneg hlog1
  have hBnn : 0 ≤ B * log (log (N : ℝ)) := mul_nonneg hB hloglog
  have hkey2 : (1 / 2 - kappa1 - kappa2) ≤ 4 * kappa1 := by
    have h := mul_le_mul_of_nonneg_left hkey hk1.le
    field_simp at h
    linarith
  rw [lowerLevel, hsplit, hden]
  rw [div_le_iff₀ (mul_pos (by norm_num [kappa1]) hlog)]
  nlinarith [hlogprod, hkey2, hlog, hBnn]




/-! ## The lower sieve function is explicit where `main5Pi_lower` needs it

From the two defining differential equations and `f = 0` on `(0, 2]` alone
(`IsLinearSieve`), `F` is `2 e ^ γ / w` on `(0, 3]` and `f` is
`2 e ^ γ log (u - 1) / u` on `(2, 4]`.  With `lowerLevel_pair_le_four_f` this fixes
every value of `f` that appears in `main5Pi_lower`: on the Upsilon 5 pair domain the
argument lies in `[1, 4]`, where `f` is `0` below two and the explicit two step
Buchstab value above it.  No part of the `4 < s ≤ 6` range of the linear sieve enters. -/

/-- `F` is `2 e ^ γ / w` on `(0, 3]`. -/
private theorem F_eq_three_f (F f : ℝ → ℝ) (h : IsLinearSieve F f) {w : ℝ}
    (hw : 0 < w) (hw3 : w ≤ 3) : F w = 2 * exp eulerMascheroniConstant / w := by
  obtain ⟨hFc, hfc, hsmall, hder⟩ := h
  by_cases h2 : w ≤ 2
  · exact (hsmall w hw h2).1
  · push_neg at h2
    have hcont : ContinuousOn (fun y : ℝ => y * F y) (Set.Icc 2 w) :=
      continuousOn_id.mul (hFc.mono (fun y hy => by
        have h1 := (Set.mem_Icc.1 hy).1
        show (0 : ℝ) < y
        linarith))
    have hder0 : ∀ y ∈ Set.Ioo (2 : ℝ) w, HasDerivAt (fun y : ℝ => y * F y) 0 y := by
      intro y hy
      have h1 := (hder y hy.1).1
      have hz : f (y - 1) = 0 :=
        (hsmall (y - 1) (by linarith [hy.1]) (by linarith [hy.2])).2
      rw [hz] at h1
      exact h1
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (le_of_lt h2) hcont hder0
      intervalIntegrable_const
    simp only [intervalIntegral.integral_const, smul_zero] at hI
    have hF2v : 2 * F 2 = 2 * exp eulerMascheroniConstant := by
      rw [(hsmall 2 (by norm_num) le_rfl).1]; ring
    rw [hF2v] at hI
    rw [eq_div_iff (ne_of_gt hw)]
    linarith

/-- `f` is `2 e ^ γ log (u - 1) / u` on `(2, 4]`. -/
private theorem f_eq_two_four_f (F f : ℝ → ℝ) (h : IsLinearSieve F f) :
    ∀ u : ℝ, 2 < u → u ≤ 4 → f u = 2 * exp eulerMascheroniConstant * log (u - 1) / u := by
  intro u hu2 hu4
  obtain ⟨hFc, hfc, hsmall, hder⟩ := h
  have hle : (2 : ℝ) ≤ u := le_of_lt hu2
  have hcont : ContinuousOn (fun y : ℝ => y * f y) (Set.Icc 2 u) :=
    continuousOn_id.mul (hfc.mono (fun y hy => by
      have h1 := (Set.mem_Icc.1 hy).1
      show (0 : ℝ) < y
      linarith))
  have hderB : ∀ y ∈ Set.Ioo (2 : ℝ) u, HasDerivAt (fun y : ℝ => y * f y) (F (y - 1)) y :=
    fun y hy => (hder y hy.1).2
  have hFB : ContinuousOn (fun y : ℝ => F (y - 1)) (Set.uIcc 2 u) := by
    have hsub : ContinuousOn (fun y : ℝ => y - 1) (Set.uIcc 2 u) :=
      continuousOn_id.sub continuousOn_const
    have hmain := hFc.comp hsub (fun y hy => by
      rw [Set.uIcc_of_le hle] at hy
      have h1 := (Set.mem_Icc.1 hy).1
      show (0 : ℝ) < y - 1
      linarith)
    simpa only [Function.comp_def] using hmain
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hcont hderB
    hFB.intervalIntegrable
  have hcongr : ∫ y in (2 : ℝ)..u, F (y - 1) =
      ∫ y in (2 : ℝ)..u, 2 * exp eulerMascheroniConstant / (y - 1) := by
    refine intervalIntegral.integral_congr (fun y hy => ?_)
    rw [Set.uIcc_of_le hle] at hy
    have hy1 := (Set.mem_Icc.1 hy).1
    have hy2 := (Set.mem_Icc.1 hy).2
    exact F_eq_three_f F f ⟨hFc, hfc, hsmall, hder⟩ (by linarith) (by linarith)
  have hval : ∫ y in (2 : ℝ)..u, 2 * exp eulerMascheroniConstant / (y - 1) =
      2 * exp eulerMascheroniConstant * log (u - 1) := by
    have h1 : (∫ y in (2 : ℝ)..u, 2 * exp eulerMascheroniConstant / (y - 1)) =
        (2 * exp eulerMascheroniConstant) * ∫ y in (2 : ℝ)..u, 1 / (y - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr (fun y _ => by ring)
    rw [h1]
    have h2 : (∫ y in (2 : ℝ)..u, 1 / (y - 1)) = log ((u - 1) / (2 - 1)) := by
      rw [intervalIntegral.integral_comp_sub_right]
      exact integral_one_div_of_pos (by norm_num) (by linarith)
    rw [h2]
    norm_num
  have hf2v : 2 * f 2 = 0 := by rw [(hsmall 2 (by norm_num) le_rfl).2]; ring
  have key : u * f u = 2 * exp eulerMascheroniConstant * log (u - 1) := by
    linarith [hI, hcongr, hval, hf2v]
  rw [eq_div_iff (by linarith : u ≠ 0)]
  linarith


/-! ## Chunk 2a: the explicit Mertens product block bound behind `LinearDensity` -/

/-- The local identity `(1 - 1/(p-1))⁻¹ = (1 - 1/p)⁻¹ * (1 + 1/(p(p-2)))` for `p ≥ 3`. -/
private theorem local_factor_split_f {p : ℝ} (hp : 3 ≤ p) :
    (1 - 1 / (p - 1))⁻¹ = (1 - 1 / p)⁻¹ * (1 + 1 / (p * (p - 2))) := by
  have h1 : p - 1 ≠ 0 := by intro h; linarith
  have h2 : p - 2 ≠ 0 := by intro h; linarith
  have h0 : p ≠ 0 := by intro h; linarith
  have h3 : 1 - 1 / (p - 1) = (p - 2) / (p - 1) := by field_simp; ring
  have h4 : 1 - 1 / p = (p - 1) / p := by field_simp
  rw [h3, h4, inv_div, inv_div]
  field_simp
  ring

/-- The convergent tail `∏_{p ∈ S} (1 + 1/(p(p-2))) ≤ 1 + 6/log w` for odd primes `≥ w`. -/
private theorem extra_factor_tail_f :
    ∀ (S : Finset ℕ) (w : ℝ), 2 ≤ w →
      (∀ p ∈ S, p.Prime ∧ 2 < p ∧ w ≤ (p : ℝ)) →
      ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤ 1 + 6 / log w := by
  intro S w hw hS
  set a : ℕ := max 3 ⌈w⌉₊ with ha
  have ha3 : 3 ≤ a := le_max_left _ _
  have hwa : w ≤ (a : ℝ) := le_trans (Nat.le_ceil w) (by exact_mod_cast le_max_right _ _)
  set b : ℕ := S.sup id + 1 with hb
  have hsub : S ⊆ Finset.image (fun i => a + i) (range b) := by
    intro p hp
    obtain ⟨hpp, h2p, hwp⟩ := hS p hp
    have hap : a ≤ p := by
      apply max_le (by omega)
      exact Nat.ceil_le.mpr hwp
    have hpb : p ≤ S.sup id := Finset.le_sup (f := id) hp
    simp only [Finset.mem_image, Finset.mem_range]
    exact ⟨p - a, by omega, by omega⟩
  set g : ℕ → ℝ := fun n => 1 / ((n : ℝ) - 2) with hg
  have hterm : ∀ n : ℕ, 3 ≤ n → 1 / ((n : ℝ) * ((n : ℝ) - 2)) ≤ g n - g (n + 1) := by
    intro n hn
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [hg]; push_cast
    have h1 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    have h2 : (0 : ℝ) < (n : ℝ) + 1 - 2 := by linarith
    rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hnn : ∀ p ∈ S, 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 2)) := by
    intro p hp
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
    have : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    positivity
  set T := ∑ p ∈ S, 1 / ((p : ℝ) * ((p : ℝ) - 2)) with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg hnn
  have hTle : T ≤ g a := by
    have e1 : T ≤ ∑ n ∈ Finset.image (fun i => a + i) (range b), 1 / ((n : ℝ) * ((n : ℝ) - 2)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro n hn _
      simp only [Finset.mem_image, Finset.mem_range] at hn
      obtain ⟨i, _, rfl⟩ := hn
      have h3 : (3 : ℝ) ≤ ((a + i : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ a + i)
      have : (0 : ℝ) < ((a + i : ℕ) : ℝ) - 2 := by linarith
      positivity
    rw [Finset.sum_image (fun x _ y _ h => by simpa using h)] at e1
    have e2 : ∑ i ∈ range b, 1 / (((a + i : ℕ) : ℝ) * (((a + i : ℕ) : ℝ) - 2)) ≤
        ∑ i ∈ range b, (g (a + i) - g (a + (i + 1))) :=
      Finset.sum_le_sum fun i _ => by
        have := hterm (a + i) (by omega); simpa [add_assoc] using this
    rw [Finset.sum_range_sub' (fun i => g (a + i))] at e2
    have hgpos : 0 ≤ g (a + b) := by
      simp only [hg]
      have : (3 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ a + b)
      apply div_nonneg zero_le_one; linarith
    simp only [add_zero] at e2
    linarith
  have ha' : (3 : ℝ) ≤ a := by exact_mod_cast ha3
  have hga1 : g a ≤ 1 := by
    simp only [hg]; rw [div_le_one (by linarith)]; linarith
  have hga3 : g a ≤ 3 / w := by
    simp only [hg]
    have hw0 : 0 < w := by linarith
    rw [div_le_div_iff₀ (by linarith) hw0]; nlinarith
  have hlog : 0 < log w := log_pos (by linarith)
  have hlogw : log w ≤ w := le_trans (log_le_sub_one_of_pos (by linarith)) (by linarith)
  have h3w : 3 / w ≤ 3 / log w := div_le_div_of_nonneg_left (by norm_num) hlog hlogw
  have hprod : ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤ exp T := by
    rw [hT, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun p hp => by linarith [hnn p hp])
      (fun p _ => by rw [add_comm]; exact Real.add_one_le_exp _)
  have hexp : exp T ≤ 1 + 2 * T := by
    have h := Real.abs_exp_sub_one_le (x := T) (by rw [abs_of_nonneg hT0]; linarith)
    rw [abs_of_nonneg hT0] at h
    linarith [le_abs_self (exp T - 1)]
  have h2T : 2 * T ≤ 6 / log w := by
    have hT3 : T ≤ 3 / log w := by linarith
    calc 2 * T ≤ 2 * (3 / log w) := by linarith
      _ = 6 / log w := by ring
  linarith


/-- `exp x ≤ 1 + 2x` on `[0, 1]`. -/
private theorem exp_le_one_add_two_mul_f {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    exp x ≤ 1 + 2 * x := by
  have h := Real.abs_exp_sub_one_le (abs_le.mpr ⟨by linarith, h1⟩)
  rw [abs_of_nonneg h0] at h
  linarith [le_abs_self (exp x - 1)]

/-- `-log(1 - x) ≤ x + 2x²` for `0 ≤ x ≤ 1/2`. -/
private theorem neg_log_one_sub_le_f {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    -log (1 - x) ≤ x + 2 * x ^ 2 := by
  have hpos : (0 : ℝ) < 1 - x := by linarith
  have h1' : -log (1 - x) = log (1 / (1 - x)) := by
    rw [log_div (one_ne_zero : (1:ℝ) ≠ 0) hpos.ne', log_one, zero_sub]
  have h2 : log (1 / (1 - x)) ≤ x / (1 - x) := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 / (1 - x) by positivity)
    have h3 : 1 / (1 - x) - 1 = x / (1 - x) := by field_simp; ring
    linarith
  have h4 : x / (1 - x) ≤ x + 2 * x ^ 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith
  linarith [h1', h2]

set_option maxHeartbeats 800000 in
/- The log-ratio estimate behind the Mertens block bound. -/
private theorem log_ratio_le_f {X Y L L' : ℝ} (hX2 : 2 ≤ X) (hY3 : 3 ≤ Y)
    (hlogX1 : Real.log 2 ≤ Real.log X) (hlogX2 : L - 2 / L ≤ Real.log X)
    (hlogY : Real.log Y ≤ L' + Real.log 2) (hL : Real.log 2 ≤ L) (hLL' : L < L') :
    Real.log (Real.log Y / Real.log X) ≤ Real.log (L' / L) + 8 / L := by
  have hL0 : 0 < L := lt_of_lt_of_le (log_pos (by norm_num)) hL
  have hL'0 : 0 < L' := by linarith
  have hlogX : 0 < Real.log X := lt_of_lt_of_le (log_pos (by norm_num)) hlogX1
  have hlogY : 0 < Real.log Y :=
    lt_of_lt_of_le (log_pos (by norm_num : (1:ℝ) < 3)) (Real.log_le_log (by norm_num) hY3)
  have hlog2lt : Real.log 2 < 6931471808 / 10000000000 := by
    have h := Real.log_two_lt_d9
    rw [show (6931471808 / 10000000000 : ℝ) = 0.6931471808 by norm_num]; exact h
  have hlog2gt : 6931471803 / 10000000000 < Real.log 2 := by
    have h := Real.log_two_gt_d9
    rw [show (6931471803 / 10000000000 : ℝ) = 0.6931471803 by norm_num]; exact h
  have hmain : Real.log Y / Real.log X ≤ (L' / L) * (1 + 8 / L) := by
    rw [div_le_iff₀ hlogX]
    have hcoeff : 0 ≤ (L' / L) * (1 + 8 / L) := by positivity
    rcases le_total L 2 with hcase | hcase
    · -- L ≤ 2: log X ≥ log 2
      have hR : (L' / L) * (1 + 8 / L) * Real.log 2 ≤ (L' / L) * (1 + 8 / L) * Real.log X :=
        mul_le_mul_of_nonneg_left hlogX1 hcoeff
      have hgoal : Real.log Y ≤ (L' / L) * (1 + 8 / L) * Real.log 2 := by
        have hcalc : (L' / L) * (1 + 8 / L) * Real.log 2 =
            L' * (L + 8) * Real.log 2 / L ^ 2 := by field_simp
        rw [hcalc, le_div_iff₀ (by positivity : (0:ℝ) < L ^ 2)]
        have h2 : (L' + Real.log 2) * L ^ 2 ≤ L' * (L + 8) * Real.log 2 := by
          have e1 : L ^ 2 * L' ≤ 2 * L * L' := by
            have hsq : L ^ 2 ≤ 2 * L := by nlinarith
            exact mul_le_mul_of_nonneg_right hsq (by linarith)
          have e2 : L ^ 2 * Real.log 2 ≤ L * L' * Real.log 2 := by
            have h1 : L ^ 2 ≤ L * L' := by nlinarith
            exact mul_le_mul_of_nonneg_right h1 (by linarith [hlog2gt])
          have e3 : 2 * L * L' + L * L' * Real.log 2 ≤ L' * (L + 8) * Real.log 2 := by
            have hLle : L ≤ 4 * Real.log 2 := by linarith [hlog2gt]
            nlinarith
          nlinarith
        nlinarith
      exact le_trans hgoal hR
    · -- 2 ≤ L: log X ≥ L - 2/L
      have hpos : 0 < L - 2 / L := by
        rw [sub_pos, div_lt_iff₀ hL0]; nlinarith
      have hR : (L' / L) * (1 + 8 / L) * (L - 2 / L) ≤ (L' / L) * (1 + 8 / L) * Real.log X :=
        mul_le_mul_of_nonneg_left hlogX2 hcoeff
      have hgoal : Real.log Y ≤ (L' / L) * (1 + 8 / L) * (L - 2 / L) := by
        have hcalc : (L' / L) * (1 + 8 / L) * (L - 2 / L) =
            L' * (1 + 8 / L - 2 / L ^ 2 - 16 / L ^ 3) := by field_simp; ring
        rw [hcalc]
        have e1 : 2 / L ≤ 1 := (div_le_one hL0).mpr hcase
        have e2 : 16 / L ^ 2 ≤ 4 := by
          rw [div_le_iff₀ (by positivity : (0:ℝ) < L ^ 2)]; nlinarith
        have h3 : Real.log 2 ≤ 8 - 2 / L - 16 / L ^ 2 := by linarith [hlog2lt, e1, e2]
        have hEq : L * (8 / L - 2 / L ^ 2 - 16 / L ^ 3) = 8 - 2 / L - 16 / L ^ 2 := by
          field_simp
        have hfactor : 0 ≤ 8 / L - 2 / L ^ 2 - 16 / L ^ 3 := by
          have : L * (8 / L - 2 / L ^ 2 - 16 / L ^ 3) ≥ Real.log 2 := by rw [hEq]; exact h3
          nlinarith [hL0, hlog2gt]
        have h2 : L' + Real.log 2 ≤ L' * (1 + 8 / L - 2 / L ^ 2 - 16 / L ^ 3) := by
          have h4 : Real.log 2 ≤ L' * (8 / L - 2 / L ^ 2 - 16 / L ^ 3) := by
            have : L' * (8 / L - 2 / L ^ 2 - 16 / L ^ 3) ≥ L * (8 / L - 2 / L ^ 2 - 16 / L ^ 3) :=
              mul_le_mul_of_nonneg_right (le_of_lt hLL') hfactor
            linarith [h3, hEq]
          nlinarith
        nlinarith
      exact le_trans hgoal hR
  have h1 : Real.log (Real.log Y / Real.log X) ≤ Real.log ((L' / L) * (1 + 8 / L)) :=
    Real.log_le_log (by positivity) hmain
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div hL'0.ne' hL0.ne'] at h1
  rw [Real.log_div hL'0.ne' hL0.ne']
  have h2 : Real.log (1 + 8 / L) ≤ 8 / L := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + 8 / L by positivity)
    linarith
  linarith

/-- `1 ≤ ∏ f` for `1 ≤ f` pointwise. -/
private theorem one_le_prod_f {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => by linarith [hf i (Finset.mem_insert_of_mem hi)])
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have ha' : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    nlinarith

/-- Bernoulli: `1 + Σ g ≤ ∏ (1 + g)` for nonnegative `g`. -/
private theorem one_add_sum_le_prod_f {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) : 1 + ∑ i ∈ s, g i ≤ ∏ i ∈ s, (1 + g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h1 : 0 ≤ ∏ i ∈ s, (1 + g i) :=
      Finset.prod_nonneg (fun i hi => by linarith [hg i (Finset.mem_insert_of_mem hi)])
    have h2 : 1 ≤ ∏ i ∈ s, (1 + g i) := one_le_prod_f s (fun i => 1 + g i)
      (fun i hi => by linarith [hg i (Finset.mem_insert_of_mem hi)])
    have h3 : 0 ≤ g a := hg a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    nlinarith


set_option maxHeartbeats 1000000 in
/- Mertens block bound: product over primes in a block, explicit `K`. -/
private theorem mertens_block_inv_f :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Finset ℕ) (w w' : ℝ), 2 ≤ w → w < w' →
      (∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < w') →
      ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ≤ log w' / log w * (1 + K / log w) := by
  set C : ℝ := Real.log 4 + 6 + LeanLab.BS2022GRH.PortedMertens.Mertens.E₁ with hC
  have hCnn : 0 ≤ C := mertensConst_nn_f
  have hC10 : C ≤ 10 := by
    rw [hC]
    have hE : LeanLab.BS2022GRH.PortedMertens.Mertens.E₁ ≤ (5 * Real.log 2 + 3) / 4 :=
      LeanLab.BS2022GRH.PortedMertens.Mertens.E₁.le
    have hl2 : Real.log 2 < 6931471808 / 10000000000 := by
      have h := Real.log_two_lt_d9
      rw [show (6931471808 / 10000000000 : ℝ) = 0.6931471808 by norm_num]; exact h
    have hl1 : Real.log 2 < 1 := by linarith
    have hl4 : Real.log 4 < 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      linarith
    linarith
  set K4 : ℝ := 32 + 4 * C with hK4
  have hK4nn : 0 ≤ K4 := by rw [hK4]; linarith
  set C6 : ℝ := Real.exp (K4 / Real.log 2) with hC6
  have hC6pos : 0 < C6 := by rw [hC6]; exact Real.exp_pos _
  refine ⟨(C6 + 2) * K4, mul_nonneg (by linarith [hC6pos]) hK4nn, fun S w w' hw hww' hS => ?_⟩
  have hw0 : 0 < w := by linarith
  have hL : 0 < log w := log_pos (by linarith)
  have hL' : 0 < log w' := log_pos (by linarith)
  have hceilw : ⌈w⌉₊ ≤ ⌈w'⌉₊ := Nat.ceil_le_ceil (le_of_lt hww')
  have hY3 : 3 ≤ ⌈w'⌉₊ := by
    have h1 : (2 : ℝ) < (⌈w'⌉₊ : ℝ) := lt_of_lt_of_le (by linarith : (2:ℝ) < w') (Nat.le_ceil w')
    have h1n : 2 < ⌈w'⌉₊ := by exact_mod_cast h1
    omega
  have hX2 : 2 ≤ max 2 (⌈w⌉₊ - 1) := le_max_left _ _
  have hXY : max 2 (⌈w⌉₊ - 1) ≤ ⌈w'⌉₊ := by
    rcases le_total ⌈w⌉₊ 3 with h | h
    · rw [max_eq_left (by omega : ⌈w⌉₊ - 1 ≤ 2)]
      exact le_trans (by norm_num : (2:ℕ) ≤ 3) hY3
    · have hsub1 : ⌈w⌉₊ - 1 ≤ ⌈w'⌉₊ := (by omega : ⌈w⌉₊ - 1 ≤ ⌈w⌉₊).trans hceilw
      calc max 2 (⌈w⌉₊ - 1) = ⌈w⌉₊ - 1 := max_eq_right (by omega : 2 ≤ ⌈w⌉₊ - 1)
        _ ≤ ⌈w'⌉₊ := hsub1
  have hsub : S ⊆ (Finset.Ioc (max 2 (⌈w⌉₊ - 1)) ⌈w'⌉₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpp, hp3, hwp, hpw'⟩ := hS p hp
    have hqp : ⌈w⌉₊ ≤ p := Nat.ceil_le.mpr hwp
    have hpY : p ≤ ⌈w'⌉₊ := by
      have h1 : (p : ℝ) < (⌈w'⌉₊ : ℝ) := lt_of_lt_of_le hpw' (Nat.le_ceil w')
      exact_mod_cast h1.le
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, hpY⟩, hpp⟩
    rcases le_total ⌈w⌉₊ 3 with h | h
    · rw [max_eq_left (by omega : ⌈w⌉₊ - 1 ≤ 2)]; omega
    · rw [max_eq_right (by omega : 2 ≤ ⌈w⌉₊ - 1)]; omega

  have hsum1 : (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ≤
      ∑ p ∈ (Finset.Ioc (max 2 (⌈w⌉₊ - 1)) ⌈w'⌉₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
  have hblock := primeBlock_le_f hX2 hXY
  rw [← hC] at hblock
  have hblock := primeBlock_le_f hX2 hXY
  rw [← hC] at hblock
  have hsum : (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ≤
      Real.log (Real.log (⌈w'⌉₊ : ℝ) / Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ)) +
        C / Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) +
        C / Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) :=
    hsum1.trans hblock
  have hXw : (w - 1 : ℝ) ≤ ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) := by
    have h1 : (w : ℝ) ≤ (⌈w⌉₊ : ℝ) := Nat.le_ceil w
    rcases le_total ⌈w⌉₊ 3 with h | h
    · have hw3 : w ≤ (3 : ℝ) := Nat.ceil_le.mp h
      have hcast : ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) = 2 := by
        rw [max_eq_left (by omega : ⌈w⌉₊ - 1 ≤ 2)]; norm_num
      rw [hcast]; linarith
    · have hcast : ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) = (⌈w⌉₊ : ℝ) - 1 := by
        rw [max_eq_right (by omega : 2 ≤ ⌈w⌉₊ - 1), Nat.cast_sub (by omega : 1 ≤ ⌈w⌉₊), Nat.cast_one]
      rw [hcast]; linarith
  have hYle : (⌈w'⌉₊ : ℝ) ≤ w' + 1 := by
    have h0 : (0 : ℝ) ≤ w' := by linarith
    exact (Nat.ceil_lt_add_one h0).le
  have hlogX_lo1 : Real.log 2 ≤ Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hX2)
  set X' : ℝ := Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) with hX'def
  have hlogX_lo2 : log w - 2 / log w ≤ X' := by
    rw [hX'def]
    have h1 : Real.log (w - 1) ≤ Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) hXw
    have h4 : Real.log (w - 1) = log w + Real.log (1 - 1 / w) := by
      have heq : (w - 1 : ℝ) = w * (1 - 1 / w) := by field_simp [hw0.ne']
      have hne2 : (1 : ℝ) - 1 / w ≠ 0 := by
        rw [show (1 : ℝ) - 1 / w = (w - 1) / w by field_simp [hw0.ne']]
        exact div_ne_zero (by linarith) hw0.ne'
      rw [heq, Real.log_mul hw0.ne' hne2]
    have h2 : -2 / w ≤ Real.log (1 - 1 / w) := by
      have hx : 1 / w ≤ 1 / 2 := by rw [div_le_iff₀ hw0]; linarith
      have h := neg_log_one_sub_le_f (x := 1 / w) (by positivity) hx
      rw [show (1 : ℝ) - 1 / w = (w - 1) / w by field_simp] at h
      rw [Real.log_div (show (w - 1 : ℝ) ≠ 0 by linarith) hw0.ne'] at h
      rw [show 2 * (1 / w) ^ 2 = 2 / w ^ 2 by ring] at h
      have h3 : 2 / w ^ 2 ≤ 1 / w :=
        (div_le_div_iff₀ (by positivity : (0:ℝ) < w ^ 2) hw0).mpr (by nlinarith)
      have h7 : 1 / w + 2 / w ^ 2 ≤ 2 / w := by
        have h8 : 1 / w + 2 / w ^ 2 ≤ 1 / w + 1 / w := add_le_add_right h3 (1 / w)
        have h9 : 1 / w + 1 / w = 2 / w := by ring
        rw [h9] at h8; exact h8
      have h6 : -(Real.log (w - 1) - Real.log w) ≤ 2 / w := le_trans h h7
      simp only [div_eq_mul_inv] at h6 h4 ⊢
      linarith [h6, h4]
    have h5 : 2 / w ≤ 2 / log w := by
      rw [div_le_div_iff₀ hw0 hL]
      have h6 : log w ≤ w := le_trans (log_le_sub_one_of_pos hw0) (by linarith)
      linarith
    simp only [div_eq_mul_inv] at h1 h2 h4 h5 ⊢
    linarith [h1, h2, h4, h5]
  have hlogY : Real.log (⌈w'⌉₊ : ℝ) ≤ log w' + Real.log 2 := by
    calc Real.log (⌈w'⌉₊ : ℝ) ≤ Real.log (w' + 1) := Real.log_le_log (by positivity) hYle
      _ ≤ Real.log (2 * w') := Real.log_le_log (by linarith) (by linarith)
      _ = log w' + Real.log 2 := by rw [Real.log_mul (by norm_num) (by linarith), add_comm]
  have hratio := log_ratio_le_f (X := ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ)) (Y := (⌈w'⌉₊ : ℝ))
    (L := log w) (L' := log w')
    (by exact_mod_cast hX2) (by exact_mod_cast hY3) hlogX_lo1 hlogX_lo2 hlogY
    (log_le_log (by norm_num) hw) (log_lt_log (by linarith) hww')
  have hlogX_half : log w / 2 ≤ X' := by
    rw [hX'def]
    have hA : Real.log (w - 1) ≤ Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) hXw
    have hB : log w - Real.log 2 ≤ Real.log (w - 1) := by
      have h0 : Real.log (w / 2) ≤ Real.log (w - 1) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_div hw0.ne' (by norm_num)] at h0
      linarith
    rcases le_total (log w) (2 * Real.log 2) with h | h
    · have hC : Real.log 2 ≤ Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hX2)
      linarith
    · linarith
  have hC1 : C / X' ≤ 2 * C / log w := by
    have h := div_le_div_of_nonneg_left hCnn (by positivity : (0:ℝ) < log w / 2) hlogX_half
    have h2 : C / (log w / 2) = 2 * C / log w := by ring
    rw [h2] at h; exact h
  have hsum2 : (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ≤ Real.log (log w' / log w) + (8 + 4 * C) / log w := by
    have h8 : Real.log (Real.log (⌈w'⌉₊ : ℝ) / X') ≤ Real.log (log w' / log w) + 8 / log w := hratio
    have h9 : 2 * C / log w + 2 * C / log w = 4 * C / log w := by ring
    have hstep : Real.log (Real.log (⌈w'⌉₊ : ℝ) / X') + C / X' + C / X' ≤
        Real.log (log w' / log w) + (8 + 4 * C) / log w := by
      rw [add_div]
      simp only [div_eq_mul_inv] at h8 hC1 h9 ⊢
      linarith [h8, hC1, h9]
    exact hsum.trans hstep
  have hT : (∑ p ∈ S, 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤ 6 / log w := by
    have hprod := extra_factor_tail_f S w hw
      (fun p hp => ⟨(hS p hp).1, by have h3 := (hS p hp).2.1; omega, (hS p hp).2.2.1⟩)
    have hbern := one_add_sum_le_prod_f S (fun p => 1 / ((p : ℝ) * ((p : ℝ) - 2)))
      (fun p hp => by
        have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
        apply div_nonneg zero_le_one
        nlinarith)
    have hlogw : log w ≤ w := le_trans (log_le_sub_one_of_pos hw0) (by linarith)
    linarith
  have hsumsq : (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 12 / log w := by
    have hle : ∀ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 / ((p : ℝ) * ((p : ℝ) - 2)) := by
      intro p hp
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
      rw [div_le_div_iff₀ (by nlinarith [h3]) (by nlinarith [h3])]
      nlinarith
    calc (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ≤ ∑ p ∈ S, 2 / ((p : ℝ) * ((p : ℝ) - 2)) :=
          Finset.sum_le_sum hle
      _ = 2 * (∑ p ∈ S, 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun p _ => by ring)
      _ ≤ 12 / log w := by
          simp only [div_eq_mul_inv] at hT ⊢
          linarith
  have hfin : (8 + 4 * C) / log w + 2 * (12 / log w) ≤ K4 / log w := by
    have h24 : 2 * (12 / log w) = 24 / log w := by ring
    rw [h24, ← add_div, hK4]
    have hEq : (8 + 4 * C) + 24 = 32 + 4 * C := by ring
    rw [hEq]
  have hlogprod : Real.log (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) ≤
      Real.log (log w' / log w) + K4 / log w := by
    have hne : ∀ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ≠ 0 := by
      intro p hp
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
      exact inv_ne_zero (by
        intro h
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        field_simp [hp0] at h
        linarith)
    rw [Real.log_prod hne]
    have hterm : ∀ p ∈ S, Real.log ((1 - 1 / (p : ℝ))⁻¹) ≤ 1 / (p : ℝ) + 2 / (p : ℝ) ^ 2 := by
      intro p hp
      rw [Real.log_inv]
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
      have hx : 1 / (p : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by linarith [h3])]
        linarith
      have h := neg_log_one_sub_le_f (x := 1 / (p : ℝ))
        (div_nonneg zero_le_one (by linarith [h3])) hx
      have h3' : 2 * (1 / (p : ℝ)) ^ 2 = 2 / (p : ℝ) ^ 2 := by ring
      rw [h3'] at h
      exact h
    have h1 := mul_le_mul_of_nonneg_left hsumsq (by norm_num : (0:ℝ) ≤ 2)
    calc (∑ p ∈ S, Real.log ((1 - 1 / (p : ℝ))⁻¹))
        ≤ ∑ p ∈ S, (1 / (p : ℝ) + 2 / (p : ℝ) ^ 2) := Finset.sum_le_sum hterm
      _ = (∑ p ∈ S, 1 / (p : ℝ)) + 2 * (∑ p ∈ S, 1 / (p : ℝ) ^ 2) := by
          rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun p _ => by ring)
      _ ≤ (Real.log (log w' / log w) + (8 + 4 * C) / log w) + 2 * (12 / log w) := by
          simp only [div_eq_mul_inv] at hsum2 h1 ⊢
          linarith [hsum2, h1]
      _ ≤ Real.log (log w' / log w) + K4 / log w := by
          simp only [div_eq_mul_inv] at hfin ⊢
          linarith [hfin]
  have hpos' : ∀ p ∈ S, (0 : ℝ) < (1 - 1 / (p : ℝ))⁻¹ := by
    intro p hp
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
    have hp0 : (0 : ℝ) < p := by linarith
    rw [inv_pos, sub_pos, div_lt_one hp0]
    linarith
  have hprodpos : 0 < ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ := Finset.prod_pos hpos'
  have hld : Real.log (log w' / log w) = Real.log (log w') - Real.log (log w) :=
    Real.log_div hL'.ne' hL.ne'
  have hprod_le : ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ≤ (log w' / log w) * Real.exp (K4 / log w) := by
    have h1 : ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ =
        Real.exp (Real.log (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹)) := (Real.exp_log hprodpos).symm
    rw [h1, ← Real.exp_log (div_pos hL' hL), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    exact hlogprod
  rcases le_total K4 (log w) with hcase | hcase
  · have hexp : Real.exp (K4 / log w) ≤ 1 + 2 * (K4 / log w) :=
      exp_le_one_add_two_mul_f (div_nonneg hK4nn hL.le) ((div_le_one hL).mpr hcase)
    have hgoal : (log w' / log w) * Real.exp (K4 / log w) ≤
        (log w' / log w) * (1 + ((C6 + 2) * K4) / log w) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hK : 2 * (K4 / log w) ≤ ((C6 + 2) * K4) / log w := by
        rw [show 2 * (K4 / log w) = (2 * K4) / log w by ring, div_le_div_iff₀ hL hL]
        have h0 : 0 ≤ K4 * log w := mul_nonneg hK4nn hL.le
        nlinarith [hC6pos, h0]
      linarith [hexp, hK]
    exact hprod_le.trans hgoal
  · have hlog2gt : 6931471803 / 10000000000 < Real.log 2 := by
      have h := Real.log_two_gt_d9
      rw [show (6931471803 / 10000000000 : ℝ) = 0.6931471803 by norm_num]; exact h
    have hC6' : Real.exp (K4 / log w) ≤ C6 := by
      rw [hC6]
      apply Real.exp_le_exp.mpr
      rw [div_le_div_iff₀ hL (log_pos (by norm_num))]
      have hlog2w : Real.log 2 ≤ log w := log_le_log (by norm_num) hw
      nlinarith [hK4nn, hlog2w]
    have hgoal : (log w' / log w) * Real.exp (K4 / log w) ≤
        (log w' / log w) * (1 + ((C6 + 2) * K4) / log w) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hK : C6 ≤ 1 + ((C6 + 2) * K4) / log w := by
        have h1 : C6 * log w ≤ (C6 + 2) * K4 := by
          have h0 : 0 ≤ C6 * (K4 - log w) := mul_nonneg hC6pos.le (by linarith)
          nlinarith
        have h2 : C6 ≤ ((C6 + 2) * K4) / log w := (le_div_iff₀ hL).mpr h1
        linarith
      linarith [hC6', hK]
    exact hprod_le.trans hgoal

set_option maxHeartbeats 800000 in
/- The totient-weighted LinearDensity product bound, combining the block bound and the
convergent tail. -/
private theorem linearDensity_prod_f :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Finset ℕ) (w w' : ℝ), 2 ≤ w → w < w' →
      (∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < w') →
      ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤ log w' / log w * (1 + K / log w) := by
  obtain ⟨K1, hK1, hM⟩ := mertens_block_inv_f
  refine ⟨K1 + 6 + K1 * 6 / log 2, by positivity, fun S w w' hw hww' hS => ?_⟩
  have hL : 0 < log w := log_pos (by linarith)
  have hL' : 0 < log w' := log_pos (by linarith)
  have hsplit : ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ =
      (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) * ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp =>
      local_factor_split_f (by exact_mod_cast (hS p hp).2.1))
  have hA := hM S w w' hw hww'
    (fun p hp => ⟨(hS p hp).1, (hS p hp).2.1, (hS p hp).2.2.1, (hS p hp).2.2.2⟩)
  have hB := extra_factor_tail_f S w hw
    (fun p hp => ⟨(hS p hp).1, by have h3 := (hS p hp).2.1; omega, (hS p hp).2.2.1⟩)
  have hBnn : 0 ≤ ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
    refine Finset.prod_nonneg (fun p hp => ?_)
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
    have : 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 2)) := by
      apply div_nonneg zero_le_one; nlinarith
    linarith
  have hR1 : 0 ≤ log w' / log w * (1 + K1 / log w) := by positivity
  rw [hsplit]
  calc (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) * ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))
      ≤ (log w' / log w * (1 + K1 / log w)) * (1 + 6 / log w) :=
        mul_le_mul hA hB hBnn hR1
    _ ≤ log w' / log w * (1 + (K1 + 6 + K1 * 6 / log 2) / log w) := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hq : K1 * 6 / log w / log w ≤ K1 * 6 / log 2 / log w := by
          apply div_le_div_of_nonneg_right _ hL.le
          exact div_le_div_of_nonneg_left (by positivity) (log_pos (by norm_num))
            (log_le_log (by norm_num) hw)
        have e1 : (1 + K1 / log w) * (1 + 6 / log w) =
            1 + (K1 + 6) / log w + K1 * 6 / log w / log w := by
          field_simp; ring
        have e2 : 1 + (K1 + 6 + K1 * 6 / log 2) / log w =
            1 + (K1 + 6) / log w + K1 * 6 / log 2 / log w := by
          field_simp; ring
        rw [e1, e2]; linarith

/-! ## Chunk 2e: the primorial, the sieve instance and its linear density -/

/-- The sifting primorial is squarefree. -/
private theorem PS_squarefree_f (N : ℕ) (z : ℝ) :
    Squarefree (∏ p ∈ Wu41.PS N 0 z, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (Wu41.mem_PS.mp hp).1 (Wu41.mem_PS.mp hq).1).mpr hpq)
  · intro p hp
    exact (Wu41.mem_PS.mp hp).1.squarefree

/-- The prime factors of the sifting primorial are exactly the sifting primes. -/
private theorem PS_primeFactors_f (N : ℕ) (z : ℝ) :
    (∏ p ∈ Wu41.PS N 0 z, p).primeFactors = Wu41.PS N 0 z :=
  Nat.primeFactors_prod (fun p hp => (Wu41.mem_PS.mp hp).1)

/-- Every prime factor of the primorial is at least three (it is coprime to even `N`). -/
private theorem PS_primeFactors_ge_three_f (N : ℕ) (z : ℝ) (hN : Even N) {p : ℕ}
    (hp : p ∈ (∏ p ∈ Wu41.PS N 0 z, p).primeFactors) : 3 ≤ p := by
  rw [PS_primeFactors_f] at hp
  have hcop := (Wu41.mem_PS.mp hp).2.2.2
  have hpP := (Wu41.mem_PS.mp hp).1
  by_contra hlt
  have hp2 : 2 ≤ p := hpP.two_le
  have h2 : p = 2 := by omega
  subst h2
  exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop (even_iff_two_dvd.mp hN)

/-- The sifting sieve instance for `primeSequence N` with density `1 / φ`. -/
private theorem sieve_instance_f (N : ℕ) (z : ℝ) (hN : Even N) :
    ∃ s : BoundingSieve,
      s.prodPrimes = ∏ p ∈ Wu41.PS N 0 z, p ∧
      s.totalMass = (Nat.primeCounting N : ℝ) ∧
      (∀ p ∈ s.prodPrimes.primeFactors, s.nu p = 1 / ((p : ℝ) - 1)) ∧
      (∀ d ∈ s.prodPrimes.divisors, s.nu d = 1 / (d.totient : ℝ)) ∧
      (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) =
        ∏ p ∈ Wu41.PS N 0 z, (1 - 1 / ((p : ℝ) - 1)) := by
  classical
  set P : ℕ := ∏ p ∈ Wu41.PS N 0 z, p with hP
  have hsq : Squarefree P := by rw [hP]; exact PS_squarefree_f N z
  have hpf : P.primeFactors = Wu41.PS N 0 z := by rw [hP]; exact PS_primeFactors_f N z
  let nu : ArithmeticFunction ℝ := ⟨fun d => 1 / (d.totient : ℝ), by simp⟩
  have hnu : ∀ d, nu d = 1 / (d.totient : ℝ) := fun d => rfl
  have hnu_mult : nu.IsMultiplicative := by
    refine ⟨by simp [nu], fun {m n} hmn => ?_⟩
    rw [hnu, hnu, hnu, Nat.totient_mul hmn]
    push_cast
    rw [one_div_mul_one_div]
  have hmemP : ∀ p : ℕ, p.Prime → p ∣ P → p ∈ Wu41.PS N 0 z := by
    intro p hp hd
    rw [← hpf]
    exact Nat.mem_primeFactors.mpr ⟨hp, hd, hsq.ne_zero⟩
  refine ⟨BoundingSieve.mk (primeSequence N) P hsq (fun _ => 1) (fun _ => zero_le_one)
    (Nat.primeCounting N : ℝ) nu hnu_mult ?_ ?_, rfl, rfl, ?_, ?_, ?_⟩
  · intro p hp hpd
    have hp3 : 3 ≤ p := PS_primeFactors_ge_three_f N z hN
      (Nat.mem_primeFactors.mpr ⟨hp, hpd, hsq.ne_zero⟩)
    rw [hnu, Nat.totient_prime hp]
    have h1 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
    positivity
  · intro p hp hpd
    have hp3 : 3 ≤ p := PS_primeFactors_ge_three_f N z hN
      (Nat.mem_primeFactors.mpr ⟨hp, hpd, hsq.ne_zero⟩)
    rw [hnu, Nat.totient_prime hp]
    have h2 : (2 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ p - 1)
    rw [div_lt_one (by linarith)]
    linarith
  · intro p hp
    have hpp : p.Prime := by
      have : p ∈ P.primeFactors := hp
      rw [hpf] at this
      exact (Wu41.mem_PS.mp this).1
    show nu p = 1 / ((p : ℝ) - 1)
    rw [hnu, Nat.totient_prime hpp, Nat.cast_sub hpp.one_lt.le, Nat.cast_one]
  · intro d _
    show nu d = 1 / (d.totient : ℝ)
    rw [hnu]
  · show (∏ p ∈ P.primeFactors, (1 - nu p)) = ∏ p ∈ Wu41.PS N 0 z, (1 - 1 / ((p : ℝ) - 1))
    rw [hpf]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hpp := (Wu41.mem_PS.mp hp).1
    rw [hnu, Nat.totient_prime hpp, Nat.cast_sub hpp.one_lt.le, Nat.cast_one]

/-! ## Chunk 2f: level facts for F5 pairs and the Rosser weights provider -/

/-- On the F5 pair bounds the product is below `N ^ (1/3)`. -/
private theorem pair_prod_lt_f {N p q : ℕ} (hp1 : (N : ℝ) ^ kappa1 ≤ (p : ℝ))
    (hq4 : (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / (p : ℝ)) (hp0 : 0 < (p : ℝ)) :
    ((p * q : ℕ) : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) := by
  have hmul : (q : ℝ) * (p : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) := (lt_div_iff₀ hp0).mp hq4
  have hexp : (1 / 2 - 2 * kappa1) = 1 / 3 := by norm_num [kappa1]
  rw [hexp] at hmul
  calc (((p * q : ℕ)) : ℝ) = (p : ℝ) * (q : ℝ) := by push_cast; ring
    _ = (q : ℝ) * (p : ℝ) := by ring
    _ < (N : ℝ) ^ (1 / 3 : ℝ) := hmul

/-- The residual level at an F5 pair is at most four. -/
private theorem lowerLevel_pair_le_four_f2 (B : ℝ) (hB : 0 ≤ B) {N p q : ℕ} (hN : 3 ≤ N)
    (hp1 : (N : ℝ) ^ kappa1 ≤ (p : ℝ)) (hq1 : (N : ℝ) ^ kappa2 ≤ (q : ℝ)) :
    lowerLevel B N (p * q) ≤ 4 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNgt : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog : 0 < log (N : ℝ) := log_pos hNgt
  have hlog3 : (1 : ℝ) < log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
  have hlog1 : (1 : ℝ) ≤ log (N : ℝ) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by exact_mod_cast hN : (3 : ℝ) ≤ (N : ℝ))
    linarith
  have hppos : (0 : ℝ) < (p : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) ^ kappa1 := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [kappa1])
    linarith
  have hqpos : (0 : ℝ) < (q : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) ^ kappa2 := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [kappa2])
    linarith
  have hpn : 0 < p := by exact_mod_cast hppos
  have hqn : 0 < q := by exact_mod_cast hqpos
  have hprod : (N : ℝ) ^ (kappa1 + kappa2) ≤ ((p * q : ℕ) : ℝ) := by
    rw [Real.rpow_add hNpos]
    push_cast
    exact mul_le_mul hp1 hq1 (by positivity) (by positivity)
  have hlogprod : (kappa1 + kappa2) * log (N : ℝ) ≤ log ((p * q : ℕ) : ℝ) := by
    have h1 : log ((N : ℝ) ^ (kappa1 + kappa2)) ≤ log ((p * q : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) hprod
    rwa [Real.log_rpow hNpos] at h1
  have hquant : (0 : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B :=
    div_pos (Real.rpow_pos_of_pos hNpos _) (Real.rpow_pos_of_pos hlog B)
  have hnat : (0 : ℝ) < ((p * q : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos hpn hqn)
  have hsplit : log (((N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B) / ((p * q : ℕ) : ℝ)) =
      ((1 / 2) * log (N : ℝ) - B * log (log (N : ℝ))) - log ((p * q : ℕ) : ℝ) := by
    rw [Real.log_div hquant.ne' hnat.ne',
      Real.log_div (Real.rpow_pos_of_pos hNpos _).ne' (Real.rpow_pos_of_pos hlog B).ne',
      Real.log_rpow hNpos, Real.log_rpow hlog]
  have hden : log ((N : ℝ) ^ kappa1) = kappa1 * log (N : ℝ) := Real.log_rpow hNpos kappa1
  have hloglog : 0 ≤ log (log (N : ℝ)) := log_nonneg hlog1
  have hBnn : 0 ≤ B * log (log (N : ℝ)) := mul_nonneg hB hloglog
  have hkey : (1 / 2 - kappa1 - kappa2) ≤ 4 * kappa1 := by norm_num [kappa1, kappa2]
  rw [lowerLevel, hsplit, hden]
  rw [div_le_iff₀ (mul_pos (by norm_num [kappa1]) hlog)]
  nlinarith [hlogprod, hkey, hlog, hBnn]

/-- The sifting level `z` is at least two eventually. -/
private theorem z_ge_two_f : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ (N : ℝ) ^ kappa1 := by
  filter_upwards [eventually_ge_atTop 4096] with N hN
  have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  have h1 : (4096 : ℝ) ^ kappa1 = 2 := by
    rw [show kappa1 = (1 : ℝ) / 12 by norm_num [kappa1], show (4096 : ℝ) = 2 ^ (12 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [← h1]
  exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hN) (by norm_num [kappa1])

/-- `Sifted` at level `z` implies coprimality with the sifting primorial. -/
private theorem sifted_coprime_primorial_f {N : ℕ} {n : ℕ} {z : ℝ}
    (hz : 0 < z) (h : Wu41.Sifted N z n) :
    Nat.gcd n (∏ p ∈ Wu41.PS N 0 z, p) = 1 := by
  by_contra hne
  obtain ⟨q, hqprime, hqdvd⟩ := Nat.exists_prime_and_dvd hne
  have hqP : q ∣ ∏ p ∈ Wu41.PS N 0 z, p := Nat.dvd_trans hqdvd (Nat.gcd_dvd_right _ _)
  obtain ⟨r, hrPS, hqr⟩ := (Prime.dvd_finsetProd_iff hqprime.prime (fun p => p)).mp hqP
  have hqeq : q = r := (Nat.prime_dvd_prime_iff_eq hqprime (Wu41.mem_PS.mp hrPS).1).mp hqr
  have hqPS : q ∈ Wu41.PS N 0 z := by rw [hqeq]; exact hrPS
  have hr := Wu41.mem_PS.mp hqPS
  have hqn : ¬ q ∣ n := h q hqprime hr.2.2.1 ((Nat.Prime.coprime_iff_not_dvd hqprime).mp hr.2.2.2)
  exact hqn (Nat.dvd_trans hqdvd (Nat.gcd_dvd_left _ _))


/-- Rosser lower weights vanish beyond the level (given all prime factors of `P` are `< z ≤ D`). -/
private theorem rosserWeight_eq_zero_of_big_f {P : ℕ} {D z : ℝ} (hD : 1 < D) (hzD : z ≤ D)
    (hP : ∀ p ∈ P.primeFactors, (p : ℝ) < z) (hP0 : P ≠ 0) {r : ℕ} (hrP : r ∣ P) (hr : D < (r : ℝ)) :
    LeanLab.AlmostPrimeSums.Decomp1527b.rosserWeight D false r = 0 := by
  by_contra hw
  rcases LeanLab.AlmostPrimeSums.Decomp1527b.rosserWeight_support D hD false r hw with hlt | hprime
  · linarith
  · have hrp : r ∈ P.primeFactors := Nat.mem_primeFactors.mpr ⟨hprime, hrP, hP0⟩
    have := hP r hrp
    linarith

/-- The `M`-filtered Rosser weight sum equals the full gcd divisor sum. -/
private theorem rosser_sum_filter_eq_f {P Q : ℕ} {D z : ℝ} (hD : 1 < D) (hzD : z ≤ D)
    (hQD : D < (Q : ℝ) + 1) (hP : ∀ p ∈ P.primeFactors, (p : ℝ) < z) (hP0 : P ≠ 0) (n : ℕ) :
    ∑ r ∈ ((Finset.Icc 1 Q).filter (fun r => r ∣ P)).filter (fun r => r ∣ n),
        LeanLab.AlmostPrimeSums.Decomp1527b.rosserWeight D false r
    = ∑ d ∈ (Nat.gcd n P).divisors,
        LeanLab.AlmostPrimeSums.Decomp1527b.rosserWeight D false d := by
  set w := LeanLab.AlmostPrimeSums.Decomp1527b.rosserWeight D false with hw
  have hset : ((Finset.Icc 1 Q).filter (fun r => r ∣ P)).filter (fun r => r ∣ n)
      = (Nat.gcd n P).divisors.filter (fun r => r ≤ Q) := by
    ext r
    have hgcd0 : Nat.gcd n P ≠ 0 := by
      intro h
      rw [Nat.gcd_eq_zero_iff] at h
      exact hP0 h.2
    constructor
    · intro hr
      rcases Finset.mem_filter.mp hr with ⟨hr1, hrn⟩
      rcases Finset.mem_filter.mp hr1 with ⟨hIcc, hrP⟩
      rcases Finset.mem_Icc.mp hIcc with ⟨h1, hQ⟩
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hrn hrP, hgcd0⟩, hQ⟩
    · intro hr
      rcases Finset.mem_filter.mp hr with ⟨hd, hQ⟩
      rcases Nat.mem_divisors.mp hd with ⟨hdvd, -⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, hQ⟩,
        hdvd.trans (Nat.gcd_dvd_right _ _)⟩, hdvd.trans (Nat.gcd_dvd_left _ _)⟩
      have hr0 : 1 ≤ r := by
        by_contra hle
        have : r = 0 := by omega
        rw [this] at hdvd
        exact hgcd0 (by simpa using hdvd)
      exact hr0
  rw [hset]
  have hzero : ∀ r ∈ (Nat.gcd n P).divisors.filter (fun r => ¬ r ≤ Q),
      w r = 0 := by
    intro r hr
    have hrQ : Q < r := by
      have := (Finset.mem_filter.mp hr).2
      omega
    have hrdvd : r ∣ P := by
      have := (Finset.mem_filter.mp hr).1
      exact (Nat.dvd_of_mem_divisors this).trans (Nat.gcd_dvd_right _ _)
    have hrD : D < (r : ℝ) := by
      have h1 : (Q : ℝ) < r := by exact_mod_cast hrQ
      have h2 : (Q : ℝ) + 1 ≤ r := by exact_mod_cast (by omega : Q + 1 ≤ r)
      linarith
    exact rosserWeight_eq_zero_of_big_f hD hzD hP hP0 hrdvd hrD
  rw [← Finset.sum_filter_add_sum_filter_not (Nat.gcd n P).divisors (fun r => r ≤ Q) w]
  have h2 : ∑ r ∈ (Nat.gcd n P).divisors.filter (fun r => ¬ r ≤ Q), w r = 0 :=
    Finset.sum_eq_zero hzero
  rw [h2, add_zero]



/-- `b^(-1/3) ≤ a^(-1/3)` for `0 < a ≤ b`. -/
private theorem rpow_neg_third_anti_f {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    b ^ (-(1 / 3 : ℝ)) ≤ a ^ (-(1 / 3 : ℝ)) := by
  rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_neg_eq_inv_rpow]
  apply Real.rpow_le_rpow (inv_nonneg.mpr (le_trans ha.le hab))
    (by rwa [inv_le_inv₀ (lt_of_lt_of_le ha hab) ha])
    (by norm_num)

/-- `C * t^(-1/3) ≤ δ` whenever `(C/δ)^3 ≤ t`, for positive quantities. -/
private theorem rpow_neg_third_le_f {t C δ : ℝ} (ht : 0 < t) (hC : 0 < C) (hδ : 0 < δ)
    (h : (C / δ) ^ 3 ≤ t) : C * t ^ (-(1 / 3 : ℝ)) ≤ δ := by
  have hcd : 0 < C / δ := div_pos hC hδ
  rw [Real.rpow_neg_eq_inv_rpow]
  have h1 : t⁻¹ ^ (1 / 3 : ℝ) ≤ ((C / δ) ^ 3)⁻¹ ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (inv_nonneg.mpr ht.le) (by rwa [inv_le_inv₀ ht (pow_pos hcd 3)]) (by norm_num)
  have h2 : ((C / δ) ^ 3)⁻¹ ^ (1 / 3 : ℝ) = δ / C := by
    rw [Real.inv_rpow (pow_nonneg hcd.le 3), ← Real.rpow_natCast, ← Real.rpow_mul hcd.le]
    norm_num
  have h3 : C * (t⁻¹ ^ (1 / 3 : ℝ)) ≤ C * (δ / C) := mul_le_mul_of_nonneg_left (by rw [h2] at h1; exact h1) hC.le
  have h4 : C * (δ / C) = δ := by rw [mul_comm, div_mul_cancel₀ δ hC.ne']
  linarith

/-- `2 * kappa1 * log N → ∞`. -/
private theorem tendsto_two_kappa_log_f :
    Tendsto (fun N : ℕ => 2 * kappa1 * log (N : ℝ)) atTop atTop := by
  have hk : 0 < 2 * kappa1 := by norm_num [kappa1]
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop.mpr fun M => ?_
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (tendsto_atTop.mp hlog (M / (2 * kappa1) + 1))
  refine eventually_atTop.mpr ⟨N0, fun N hN => ?_⟩
  have h2 := hN0 N hN
  have h3 : M / (2 * kappa1) ≤ log (N : ℝ) - 1 := by linarith
  rw [div_le_iff₀ hk] at h3
  linarith

/-- Coprimality with the sifting primorial is exactly siftedness. -/
private theorem gcd_eq_one_iff_sifted_f {N n : ℕ} {z : ℝ} (hz : 0 < z) :
    Nat.gcd n (∏ p ∈ Wu41.PS N 0 z, p) = 1 ↔ Wu41.Sifted N z n := by
  constructor
  · intro hgcd q hqprime hqz hqN
    by_contra hqdvd
    have hqP : q ∣ ∏ p ∈ Wu41.PS N 0 z, p := by
      apply (Prime.dvd_finsetProd_iff hqprime.prime (fun p => p)).mpr
      refine ⟨q, ?_, dvd_refl q⟩
      rw [Wu41.mem_PS]
      exact ⟨hqprime, Nat.cast_nonneg q, hqz, (Nat.Prime.coprime_iff_not_dvd hqprime).mpr hqN⟩
    have hqgcd : q ∣ Nat.gcd n (∏ p ∈ Wu41.PS N 0 z, p) := Nat.dvd_gcd hqdvd hqP
    rw [hgcd] at hqgcd
    exact Nat.Prime.ne_one hqprime (Nat.eq_one_of_dvd_one hqgcd)
  · intro hS
    exact sifted_coprime_primorial_f hz hS

set_option maxHeartbeats 1600000 in
/- The Rosser lower-bound weights for one F5 pair. -/
private theorem pair_weights_feed (F f : ℝ → ℝ) (h : IsLinearSieve F f) :
    ∀ δ : ℝ, 0 < δ → ∀ B : ℝ, 0 < B → ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N → ∀ p q : ℕ, p.Prime → q.Prime →
        (N : ℝ) ^ kappa1 ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
          (N : ℝ) ^ kappa2 ≤ (q : ℝ) ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / (p : ℝ) →
        ∃ w : ℕ → ℝ, (∀ r, |w r| ≤ 1) ∧
          (∀ n : ℕ, ∑ r ∈ ((Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B / ((p * q : ℕ) : ℝ)⌋₊).filter
                (fun r => r ∣ ∏ r ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), r)).filter (fun r => r ∣ n),
              w r ≤ if Wu41.Sifted N ((N : ℝ) ^ kappa1) n then (1 : ℝ) else 0) ∧
          lowerDensity N * (f (lowerLevel B N (p * q)) - δ) ≤
            ∑ r ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B / ((p * q : ℕ) : ℝ)⌋₊).filter
                (fun r => r ∣ ∏ r ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), r),
              w r / (Nat.totient r : ℝ) := by
  intro δ hδ B hB
  obtain ⟨K, hK, hLD⟩ := linearDensity_prod_f
  obtain ⟨C, hC, hjr⟩ :=
    LeanLab.AlmostPrimeSums.Decomp1527b.jr_mainSum_lower_of_comparison759 K hK
  obtain ⟨N1, hN1⟩ := lowerLevel_window_feed_f B hB
  obtain ⟨N2b, hN2b⟩ := eventually_atTop.mp (tendsto_atTop.mp tendsto_two_kappa_log_f ((C / δ) ^ 3))
  have habs : ∀ N : ℕ, N2b ≤ N → 2 ≤ N → C * ((2 * kappa1 * log (N : ℝ)) ^ (-(1 / 3 : ℝ))) ≤ δ := by
    intro N hN hN2
    have ht : 0 < 2 * kappa1 * log (N : ℝ) := by
      have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
      have hk : 0 < kappa1 := by norm_num [kappa1]
      exact mul_pos (mul_pos (by norm_num) hk) hlog
    exact rpow_neg_third_le_f ht hC hδ (hN2b N hN)
  refine ⟨max (max N1 4096) N2b, ?_⟩
  intro N hE hN p q hp hq ⟨hp1, hp2, hq1, hq4⟩
  have hN3 : 3 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNgt : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog : 0 < log (N : ℝ) := log_pos hNgt
  have hlog1 : (1 : ℝ) ≤ log (N : ℝ) :=
    le_trans (by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) Real.exp_one_lt_three.le)
      (Real.log_le_log (by norm_num) (by exact_mod_cast hN3 : (3 : ℝ) ≤ (N : ℝ)))
  set z : ℝ := (N : ℝ) ^ kappa1 with hz
  have hz2 : 2 ≤ z := by
    have h1 : (4096 : ℝ) ^ kappa1 = 2 := by
      rw [show kappa1 = (1 : ℝ) / 12 by norm_num [kappa1], show (4096 : ℝ) = 2 ^ (12 : ℕ) by norm_num,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    rw [← h1]
    exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast (show 4096 ≤ N by omega))
      (by norm_num [kappa1])
  set P : ℕ := ∏ r ∈ Wu41.PS N 0 z, r with hP
  have hP0 : P ≠ 0 := by
    rw [hP]
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact (Wu41.mem_PS.mp hp).1.ne_zero
  have hPpf : ∀ r ∈ P.primeFactors, (r : ℝ) < z := by
    intro r hr
    rw [hP, PS_primeFactors_f] at hr
    exact (Wu41.mem_PS.mp hr).2.2.1
  set D : ℝ := (N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B / ((p * q : ℕ) : ℝ) with hD
  set u : ℝ := lowerLevel B N (p * q) with hu
  have hu_eq : u = log D / log z := by rw [hu, hD, hz, lowerLevel]
  have hppos : (0 : ℝ) < (p : ℝ) := by
    have : (1 : ℝ) ≤ z := by linarith
    linarith
  have hpq_lt : ((p * q : ℕ) : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) := pair_prod_lt_f hp1 hq4 hppos
  have hpq1 : 1 ≤ p * q := by
    have : 0 < p * q := Nat.mul_pos (by exact_mod_cast hppos) (by
      have : (0:ℝ) < (q:ℝ) := by
        have h1 : (1:ℝ) ≤ (N:ℝ)^kappa2 := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [kappa2])
        linarith
      exact_mod_cast this)
    omega
  have hu1 : 1 ≤ u :=
    (hN1 N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN) (p * q) hpq1 hpq_lt.le).1
  have hu4 : u ≤ 4 := lowerLevel_pair_le_four_f2 B hB.le hN3 hp1 hq1
  have hlogz : 0 < log z := log_pos (by linarith : (1 : ℝ) < z)
  have hpq0 : (0 : ℝ) < ((p * q : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_pos hp.pos hq.pos)
  have hDpos : 0 < D := by
    rw [hD]
    exact div_pos (div_pos (Real.rpow_pos_of_pos hNpos _) (Real.rpow_pos_of_pos hlog B)) hpq0
  have hzD : z ≤ D := by
    rw [hu_eq] at hu1
    rw [le_div_iff₀ hlogz] at hu1
    have h1 : log z ≤ log D := by linarith
    rw [← Real.exp_log (by linarith : (0 : ℝ) < z), ← Real.exp_log hDpos]
    exact Real.exp_le_exp.mpr h1
  have hQD : D < (⌊D⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one D
  by_cases hu2 : u ≤ 2
  · -- zero weights
    refine ⟨fun _ => 0, fun r => by simp, ?_, ?_⟩
    · intro n
      simp only [Finset.sum_const_zero]
      split_ifs <;> norm_num
    · have hfu : f u = 0 := (h.2.2.1 u (by linarith) hu2).2
      have hV : 0 ≤ lowerDensity N := lowerDensity_nonneg_feed_f
      simp only
      have hsum0 : (∑ r ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun r => r ∣ P), (0 : ℝ) / (Nat.totient r : ℝ)) = 0 := by
        simp
      rw [hsum0]
      nlinarith
  · -- 2 < u ≤ 4: the Rosser lower weights at level D
    have hu2' : 2 < u := by linarith
    have hzpos' : 0 < z := by linarith
    have hDz2 : z ^ 2 ≤ D := by
      rw [hu_eq] at hu2'
      rw [lt_div_iff₀ hlogz] at hu2'
      have h1 : 2 * log z < log D := by linarith
      rw [← Real.exp_log hzpos', ← Real.exp_log hDpos, sq, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hDz4 : D ≤ z ^ 4 := by
      rw [hu_eq] at hu4
      rw [div_le_iff₀ hlogz] at hu4
      have h1 : log D ≤ 4 * log z := by linarith
      have hz4 : z ^ 4 = Real.exp (4 * log z) := by
        calc z ^ 4 = z ^ (4 : ℝ) := (Real.rpow_natCast z 4).symm
          _ = Real.exp (log z * 4) := Real.rpow_def_of_pos hzpos' _
          _ = Real.exp (4 * log z) := by rw [mul_comm]
      rw [hz4, ← Real.exp_log hDpos]
      exact Real.exp_le_exp.mpr h1
    have hD1 : 1 < D := by linarith
    obtain ⟨s, hsP, hsX, hsnu_p, hsnu_d, hsV⟩ := sieve_instance_f N z hE
    have hLDs : LeanLab.AlmostPrimeSums.Decomp1527b.LinearDensity s K := by
      intro w w' hw hww'
      rw [hsP, PS_primeFactors_f]
      have hnu_eq : (∏ p ∈ (Wu41.PS N 0 z).filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < w'),
          (1 - s.nu p)⁻¹) =
          ∏ p ∈ (Wu41.PS N 0 z).filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < w'),
            (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
        apply Finset.prod_congr rfl
        intro p hp
        have hpP : p ∈ s.prodPrimes.primeFactors := by
          rw [hsP, PS_primeFactors_f]
          exact (Finset.mem_filter.mp hp).1
        rw [hsnu_p p hpP]
      rw [hnu_eq]
      apply hLD _ _ _ hw hww'
      intro p hp
      have hpPS : p ∈ Wu41.PS N 0 z := (Finset.mem_filter.mp hp).1
      have hm := Wu41.mem_PS.mp hpPS
      have hpP : p ∈ (∏ r ∈ Wu41.PS N 0 z, r).primeFactors := by
        rw [PS_primeFactors_f]; exact hpPS
      refine ⟨hm.1, PS_primeFactors_ge_three_f N z hE hpP, (Finset.mem_filter.mp hp).2.1,
        (Finset.mem_filter.mp hp).2.2⟩
    have hPsmall : ∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z := by
      intro p hp
      rw [hsP, PS_primeFactors_f] at hp
      exact (Wu41.mem_PS.mp hp).2.2.1
    have hmain := hjr s z D hz2 hDz2 hDz4 hPsmall hLDs
    have hsV' : (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) = lowerDensity N := by
      rw [hsV, hz, lowerDensity]
    rw [hsV'] at hmain
    set w : ℕ → ℝ := LeanLab.AlmostPrimeSums.Decomp1527b.rosserWeight D false with hwdef
    have hw1 : ∀ r, |w r| ≤ 1 := fun r => by
      rw [hwdef]; exact LeanLab.AlmostPrimeSums.Decomp1527b.abs_rosserWeight_le_one D false r
    refine ⟨w, hw1, ?_, ?_⟩
    · intro n
      rw [hwdef, rosser_sum_filter_eq_f hD1 hzD hQD hPpf hP0 n]
      have hle := LeanLab.AlmostPrimeSums.Decomp1527b.rosser_lower_le D (Nat.gcd n P)
      have hiff := gcd_eq_one_iff_sifted_f (N := N) (n := n) (by linarith : (0 : ℝ) < z)
      by_cases hS : Wu41.Sifted N z n
      · rw [if_pos hS]
        rw [if_pos (hiff.mpr hS)] at hle
        exact hle
      · rw [if_neg hS]
        rw [if_neg (fun h => hS (hiff.mp h))] at hle
        exact hle
    · -- density: lowerDensity N * (f u - δ) ≤ Σ_M w r / φ r
      have hsumM : (∑ r ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun r => r ∣ P),
          w r / (Nat.totient r : ℝ)) = s.mainSum w := by
        rw [hwdef]
        unfold BoundingSieve.mainSum
        rw [hsP]
        have hMsub : ((Finset.Icc 1 ⌊D⌋₊).filter (fun r => r ∣ P)) ⊆ P.divisors := by
          intro r hr
          rcases Finset.mem_filter.mp hr with ⟨-, hrP⟩
          exact Nat.mem_divisors.mpr ⟨hrP, hP0⟩
        have hzero : ∀ r ∈ P.divisors, r ∉ (Finset.Icc 1 ⌊D⌋₊).filter (fun r => r ∣ P) →
            (LeanLab.AlmostPrimeSums.Decomp1527b.rosserWeight D false r) / (Nat.totient r : ℝ) = 0 := by
          intro r hr hrn
          have hrP : r ∣ P := Nat.dvd_of_mem_divisors hr
          have hr0 : r ≠ 0 := by
            intro h0; rw [h0] at hrP; exact hP0 (Nat.eq_zero_of_zero_dvd hrP)
          have hrQ : ⌊D⌋₊ < r := by
            by_contra hle
            apply hrn
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hr0, by omega⟩, hrP⟩
          have hrD : D < (r : ℝ) := by
            have h3 : (⌊D⌋₊ : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hrQ)
            have h2 := Nat.lt_floor_add_one D
            linarith
          rw [rosserWeight_eq_zero_of_big_f hD1 hzD hPpf hP0 hrP hrD, zero_div]
        rw [Finset.sum_subset hMsub hzero]
        apply Finset.sum_congr rfl
        intro d hd
        rw [hsnu_d d (by rwa [hsP])]
        ring
      rw [hsumM]
      -- absorption
      have hlogD : log D = u * log z := by rw [hu_eq]; field_simp
      have hlogz_eq : log z = kappa1 * log (N : ℝ) := by rw [hz]; exact Real.log_rpow hNpos kappa1
      have hLN : 0 < 2 * kappa1 * log (N : ℝ) := by
        have hk : 0 < kappa1 := by norm_num [kappa1]
        exact mul_pos (mul_pos (by norm_num) hk) hlog
      have hLNle : 2 * kappa1 * log (N : ℝ) ≤ log D := by
        rw [hlogD, hlogz_eq]; nlinarith
      have habsN : C * ((2 * kappa1 * log (N : ℝ)) ^ (-(1 / 3 : ℝ))) ≤ δ :=
        habs N (le_trans (le_max_right _ _) hN) (by omega)
      have hClogD : C * (log D ^ (-(1 / 3 : ℝ))) ≤ δ := by
        have hanti := rpow_neg_third_anti_f hLN hLNle
        have : log D ^ (-(1 / 3 : ℝ)) ≤ (2 * kappa1 * log (N : ℝ)) ^ (-(1 / 3 : ℝ)) := hanti
        linarith [mul_le_mul_of_nonneg_left this hC.le]
      have hfs : LeanLab.AlmostPrimeSums.Decomp1527a.fsieve u =
          2 * exp eulerMascheroniConstant * log (u - 1) / u := by
        unfold LeanLab.AlmostPrimeSums.Decomp1527a.fsieve
        rw [if_neg (by linarith)]
      have hfu : f u = 2 * exp eulerMascheroniConstant * log (u - 1) / u :=
        f_eq_two_four_f F f h u hu2' hu4
      rw [← hu_eq] at hmain
      -- hmain : lowerDensity N * (fsieve u - C * log D ^ (-(1/3))) ≤ s.mainSum w
      rw [hfs] at hmain
      have hV : 0 ≤ lowerDensity N := lowerDensity_nonneg_feed_f
      have hgoal : lowerDensity N * (f u - δ) ≤ lowerDensity N * (2 * exp eulerMascheroniConstant * log (u - 1) / u - C * log D ^ (-(1 / 3 : ℝ))) := by
        rw [hfu]
        nlinarith
      linarith

/-! ## Chunk 3: the Bombieri–Vinogradov pair remainder (transplanted from
`Feed1122_S120_main0Pi_split` and `Decomp367a`, all proved there) -/

/-- The sieve remainder of `primeSequence N` at modulus `d` is `π(N; d, N)`. -/
private theorem card_dvd_primeSequence3 (N d : ℕ) (hd : 1 ≤ d) :
    (((primeSequence N).filter (fun m => d ∣ m)).card : ℝ) =
      LeanLab.PNTPort.BVMax.piN N d N := by
  unfold primeSequence LeanLab.PNTPort.BVMax.piN
  rw [filter_image, card_image_of_injOn]
  · congr 2
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Function.comp]
    constructor
    · rintro ⟨⟨hp, hpr⟩, hdvd⟩
      exact ⟨⟨hpr.one_lt.le, by omega⟩, ((Nat.modEq_iff_dvd' (by omega)).mpr hdvd), hpr⟩
    · rintro ⟨⟨h1, h2⟩, hmod, hpr⟩
      exact ⟨⟨by omega, hpr⟩, (Nat.modEq_iff_dvd' (by omega)).mp hmod⟩
  · intro a ha b hb he
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
    simp only at he
    omega

/-- The Bombieri–Vinogradov mean value bound for `{N - p}` at level `√N / log^B N`. -/
private theorem bvSequence_piN3 (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 2 ≤ N →
      ∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊).filter (fun d => Nat.Coprime N d),
        |((((primeSequence N).filter (fun m => d ∣ m)).card : ℕ) : ℝ) -
          LeanLab.PNTPort.BVMax.liD (N : ℝ) / (d.totient : ℝ)| ≤ K * N / Real.log N ^ A := by
  obtain ⟨B, hB, K, hK⟩ := LeanLab.PNTPort.BVMax.bvPi A hA
  refine ⟨B, hB, |K|, abs_nonneg K, fun N hN => ?_⟩
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set a : ℕ → ℕ := fun d => if Nat.Coprime N d then N else 1 with ha
  have hacop : ∀ d, Nat.Coprime (a d) d := by
    intro d; simp only [ha]; split_ifs with h
    · exact h
    · exact Nat.coprime_one_left d
  have hbv := hK N hN2 a hacop (fun _ => (N : ℝ)) (fun _ => ⟨by positivity, le_rfl⟩)
  refine le_trans ?_ (le_trans hbv ?_)
  · have hEq : ∀ d ∈ (Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊).filter
        (fun d => Nat.Coprime N d),
      |((((primeSequence N).filter (fun m => d ∣ m)).card : ℕ) : ℝ) -
          LeanLab.PNTPort.BVMax.liD (N : ℝ) / (d.totient : ℝ)|
        = |LeanLab.PNTPort.BVMax.piAP (N : ℝ) d (a d) -
            LeanLab.PNTPort.BVMax.liD (N : ℝ) / (d.totient : ℝ)| := by
      intro d hd
      rw [Finset.mem_filter] at hd
      have had : a d = N := by simp only [ha]; rw [if_pos hd.2]
      rw [had, card_dvd_primeSequence3 N d (by rw [Finset.mem_Icc] at hd; omega)]
      simp only [LeanLab.PNTPort.BVMax.piAP, Nat.floor_natCast]
    calc ∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊).filter
            (fun d => Nat.Coprime N d),
          |((((primeSequence N).filter (fun m => d ∣ m)).card : ℕ) : ℝ) -
              LeanLab.PNTPort.BVMax.liD (N : ℝ) / (d.totient : ℝ)|
        = ∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊).filter
            (fun d => Nat.Coprime N d),
          |LeanLab.PNTPort.BVMax.piAP (N : ℝ) d (a d) -
            LeanLab.PNTPort.BVMax.liD (N : ℝ) / (d.totient : ℝ)| :=
          Finset.sum_congr rfl hEq
      _ ≤ ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊,
          |LeanLab.PNTPort.BVMax.piAP (N : ℝ) d (a d) -
            LeanLab.PNTPort.BVMax.liD (N : ℝ) / (d.totient : ℝ)| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => abs_nonneg _)
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)) (by positivity)

/-- PNT with a fifth log-power saving in `liD` form. -/
private theorem primeCounting_sub_liD3 :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 2 ≤ N →
      1 ≤ Real.sqrt (N : ℝ) / Real.log (N : ℝ) ^ B →
      |(Nat.primeCounting N : ℝ) - LeanLab.PNTPort.BVMax.liD (N : ℝ)| ≤
        K * N / Real.log N ^ (5 : ℝ) := by
  obtain ⟨B, hB, K, hK⟩ := LeanLab.PNTPort.BVMax.pi_sub_liD 5 (by norm_num)
  refine ⟨B, hB, |K|, abs_nonneg K, fun N hN hQ => ?_⟩
  have h := hK (N : ℝ) (by exact_mod_cast hN) hQ (N : ℝ) (by positivity) le_rfl
  have hpi : (Nat.primeCounting N : ℝ) =
      LeanLab.PNTPort.BVMax.piAP (N : ℝ) 1 1 := by
    unfold LeanLab.PNTPort.BVMax.piAP LeanLab.PNTPort.BVMax.piN
    rw [Nat.floor_natCast]
    congr 1
    rw [Nat.primeCounting, ← Nat.primesBelow_card_eq_primeCounting']
    congr 1
    ext n
    simp only [Nat.primesBelow, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc,
      Nat.mod_one, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h2.one_lt.le, by omega⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, h3⟩
  rw [hpi]
  refine h.trans ?_
  have hnum : K * (N : ℝ) ≤ |K| * (N : ℝ) :=
    mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
  have hden : (0 : ℝ) < Real.log (N : ℝ) ^ (5 : ℝ) :=
    Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < N))) 5
  exact div_le_div_of_nonneg_right hnum hden.le


private theorem totient_mul_card_divisors_ge3 (q : ℕ) (hq : q ≠ 0) :
    q ≤ q.divisors.card * q.totient := by
  have hBpos : 0 < ∏ p ∈ q.primeFactors, (p - 1) :=
    Finset.prod_pos (fun p hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt)
  have h1 : q.totient * ∏ p ∈ q.primeFactors, p = q * ∏ p ∈ q.primeFactors, (p - 1) :=
    Nat.totient_mul_prod_primeFactors q
  have hcard : q.divisors.card = ∏ p ∈ q.primeFactors, (q.factorization p + 1) :=
    Nat.card_divisors hq
  have hterm : ∀ p ∈ q.primeFactors, p ≤ (q.factorization p + 1) * (p - 1) := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have hmem : p ∈ q.factorization.support := by
      rw [Nat.support_factorization]; exact hp
    have hk : 1 ≤ q.factorization p := by
      have h0 : q.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hmem
      omega
    have hsub : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
    have hsub1 : 1 ≤ p - 1 := by omega
    nlinarith [hk, hsub1, hsub]
  have hprod : ∏ p ∈ q.primeFactors, p
      ≤ ∏ p ∈ q.primeFactors, ((q.factorization p + 1) * (p - 1)) :=
    Finset.prod_le_prod hterm
  rw [Finset.prod_mul_distrib] at hprod
  have h2 : q * ∏ p ∈ q.primeFactors, (p - 1)
      ≤ (q.totient * ∏ p ∈ q.primeFactors, (q.factorization p + 1)) *
        ∏ p ∈ q.primeFactors, (p - 1) := by
    calc q * ∏ p ∈ q.primeFactors, (p - 1)
        = q.totient * ∏ p ∈ q.primeFactors, p := h1.symm
      _ ≤ q.totient * ((∏ p ∈ q.primeFactors, (q.factorization p + 1)) *
            ∏ p ∈ q.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ hprod
      _ = (q.totient * ∏ p ∈ q.primeFactors, (q.factorization p + 1)) *
            ∏ p ∈ q.primeFactors, (p - 1) := by ring
  have h3 : q ≤ q.totient * ∏ p ∈ q.primeFactors, (q.factorization p + 1) :=
    Nat.le_of_mul_le_mul_right h2 hBpos
  rw [hcard]
  calc q ≤ q.totient * ∏ p ∈ q.primeFactors, (q.factorization p + 1) := h3
    _ = (∏ p ∈ q.primeFactors, (q.factorization p + 1)) * q.totient := by ring

private theorem inv_totient_le3 (q : ℕ) (hq : 0 < q) :
    (1 : ℝ) / (q.totient : ℝ) ≤ (q.divisors.card : ℝ) / (q : ℝ) := by
  have hq0 : q ≠ 0 := by omega
  have hphi : (0 : ℝ) < (q.totient : ℝ) := by
    have : 0 < q.totient := Nat.totient_pos.mpr hq
    exact_mod_cast this
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hge : (q : ℝ) ≤ (q.divisors.card : ℝ) * (q.totient : ℝ) := by
    exact_mod_cast totient_mul_card_divisors_ge3 q hq0
  refine (div_le_div_iff₀ hphi hqR).mpr ?_
  simpa using hge

private theorem harmonic_sum_le3 (n : ℕ) :
    (∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
  have h := harmonic_le_one_add_log n
  have heq : (∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ)) = ((harmonic n : ℚ) : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [one_div]
  rw [heq]
  exact h

private theorem sum_inv_totient3 (Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q.totient : ℝ)) ≤ (1 + Real.log (Q : ℝ)) ^ 2 := by
  rcases Nat.eq_zero_or_pos Q with hQ | hQ
  · rw [hQ]; simp
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hlogQ : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQ1
  have hA : ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q.totient : ℝ)
      ≤ ∑ q ∈ Finset.Icc 1 Q, (q.divisors.card : ℝ) / (q : ℝ) := by
    apply Finset.sum_le_sum
    intro q hq
    exact inv_totient_le3 q (Finset.mem_Icc.mp hq).1
  refine hA.trans ?_
  have hB : ∑ q ∈ Finset.Icc 1 Q, (q.divisors.card : ℝ) / (q : ℝ)
      = ∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ Finset.Icc 1 Q,
          (if d ∣ q then (1 : ℝ) / (q : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro q hq
    obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
    have hdiv : q.divisors = (Finset.Icc 1 Q).filter (fun d => d ∣ q) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hdvd, -⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega),
          le_trans (Nat.le_of_dvd (by omega) hdvd) hqQ⟩, hdvd⟩
      · rintro ⟨⟨hd1, -⟩, hdvd⟩
        exact ⟨hdvd, by omega⟩
    rw [hdiv, Finset.card_filter]
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases h : d ∣ q <;> simp [h]
  rw [hB, Finset.sum_comm]
  have hD : ∀ d ∈ Finset.Icc 1 Q,
      (∑ q ∈ Finset.Icc 1 Q, (if d ∣ q then (1 : ℝ) / (q : ℝ) else 0))
        ≤ (1 : ℝ) / (d : ℝ) * (1 + Real.log (Q : ℝ)) := by
    intro d hd
    obtain ⟨hd1, hdQ⟩ := Finset.mem_Icc.mp hd
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    let f : ℕ → ℕ := fun m => d * m
    have hinj : Set.InjOn f (Finset.Icc 1 (Q / d) : Set ℕ) := by
      intro a _ b _ hab
      exact Nat.mul_left_cancel (by omega) hab
    have hsub : (Finset.Icc 1 Q).filter (fun q => d ∣ q) ⊆
        (Finset.Icc 1 (Q / d)).image f := by
      intro q hq
      obtain ⟨hqI, hdvd⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hqI
      have hdle : d ≤ q := Nat.le_of_dvd (by omega) hdvd
      have hq1' : 1 ≤ q / d := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < d)]
        simpa using hdle
      refine Finset.mem_image.mpr ⟨q / d, Finset.mem_Icc.mpr ⟨hq1', Nat.div_le_div_right hqQ⟩, ?_⟩
      exact Nat.mul_div_cancel' hdvd
    have hstep1 : ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => d ∣ q), (1 : ℝ) / (q : ℝ)
        ≤ ∑ m ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / (d * m : ℕ) := by
      have h1 : ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => d ∣ q), (1 : ℝ) / (q : ℝ)
          ≤ ∑ q ∈ (Finset.Icc 1 (Q / d)).image f, (1 : ℝ) / (q : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
      rwa [Finset.sum_image hinj] at h1
    have hstep2 : ∑ m ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / (d * m : ℕ)
        ≤ (1 / (d : ℝ)) * (∑ m ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / (m : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have heq : (1 : ℝ) / (d * m : ℕ) = (1 / (d : ℝ)) * (1 / (m : ℝ)) := by
        push_cast
        field_simp
      rw [heq]
    have hstep3 : (1 / (d : ℝ)) * (∑ m ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / (m : ℝ))
        ≤ (1 / (d : ℝ)) * (1 + Real.log ((Q / d : ℕ) : ℝ)) := by
      apply mul_le_mul_of_nonneg_left (harmonic_sum_le3 (Q / d))
      positivity
    have hstep4 : (1 / (d : ℝ)) * (1 + Real.log ((Q / d : ℕ) : ℝ))
        ≤ (1 / (d : ℝ)) * (1 + Real.log (Q : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases Nat.eq_zero_or_pos (Q / d) with h0 | h0
      · rw [h0]
        simp only [Nat.cast_zero, Real.log_zero]
        linarith
      · have hpos : (0 : ℝ) < ((Q / d : ℕ) : ℝ) := by exact_mod_cast h0
        have hle : ((Q / d : ℕ) : ℝ) ≤ (Q : ℝ) := by
          exact_mod_cast Nat.div_le_self Q d
        linarith [Real.log_le_log hpos hle]
    calc ∑ q ∈ Finset.Icc 1 Q, (if d ∣ q then (1 : ℝ) / (q : ℝ) else 0)
        = ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => d ∣ q), (1 : ℝ) / (q : ℝ) :=
          (Finset.sum_filter ..).symm
      _ ≤ _ := hstep1
      _ ≤ _ := hstep2
      _ ≤ _ := hstep3
      _ ≤ _ := hstep4
  refine (Finset.sum_le_sum hD).trans ?_
  have hE : ∑ d ∈ Finset.Icc 1 Q, (1 / (d : ℝ)) * (1 + Real.log (Q : ℝ))
      = (∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ)) * (1 + Real.log (Q : ℝ)) :=
    (Finset.sum_mul ..).symm
  rw [hE]
  have hH : (∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ)) ≤ 1 + Real.log (Q : ℝ) :=
    harmonic_sum_le3 Q
  have hc : (0 : ℝ) ≤ 1 + Real.log (Q : ℝ) := by linarith
  nlinarith [hH, hc]

/-- A power of `c` is at most a product of `card` many terms each at least `c`. -/
private theorem pow_card_le_prod3 {c : ℝ} (hc : 0 ≤ c) (s : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ p ∈ s, c ≤ f p) (h0 : ∀ p ∈ s, 0 ≤ f p) :
    c ^ s.card ≤ ∏ p ∈ s, f p := by
  classical
  revert hf h0
  induction s using Finset.induction_on with
  | empty => intro _ _; simp
  | insert a s ha ih =>
    intro hf h0
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, pow_succ]
    have ih' := ih (fun p hp => hf p (Finset.mem_insert_of_mem hp))
      (fun p hp => h0 p (Finset.mem_insert_of_mem hp))
    have hfa : c ≤ f a := hf a (Finset.mem_insert_self a s)
    have hprod0 : (0 : ℝ) ≤ ∏ p ∈ s, f p :=
      Finset.prod_nonneg (fun p hp => h0 p (Finset.mem_insert_of_mem hp))
    calc c ^ s.card * c ≤ (∏ p ∈ s, f p) * c := mul_le_mul_of_nonneg_right ih' hc
      _ ≤ (∏ p ∈ s, f p) * f a := mul_le_mul_of_nonneg_left hfa hprod0
      _ = f a * ∏ p ∈ s, f p := by ring

/-- At most six primes of the F5 band divide a modulus below `√N`. -/
private theorem card_band_primes_le3 {N m : ℕ} (hN : 1 < N) (hm0 : 0 < m)
    (hm : (m : ℝ) ≤ Real.sqrt N) :
    #((m.primeFactors).filter (fun p : ℕ => (N : ℝ) ^ kappa1 ≤ (p : ℝ))) ≤ 6 := by
  classical
  set P : Finset ℕ := (m.primeFactors).filter (fun p : ℕ => (N : ℝ) ^ kappa1 ≤ (p : ℝ)) with hP
  have hNR : (1 : ℝ) < N := by exact_mod_cast hN
  have hc0 : (0 : ℝ) ≤ (N : ℝ) ^ kappa1 :=
    (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) kappa1).le
  have hsub : P ⊆ m.primeFactors := by rw [hP]; exact Finset.filter_subset _ _
  have hdvd : ∏ p ∈ P, p ∣ m := by
    have h1 : ∏ p ∈ P, p ∣ ∏ p ∈ m.primeFactors, p :=
      Finset.prod_dvd_prod_of_subset P m.primeFactors (fun p => p) hsub
    exact h1.trans (Nat.prod_primeFactors_dvd m)
  have hprod_le : ((∏ p ∈ P, p : ℕ) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hm0 hdvd
  have hlow : ((N : ℝ) ^ kappa1) ^ P.card ≤ (∏ p ∈ P, (p : ℝ)) := by
    refine pow_card_le_prod3 hc0 P (fun p => (p : ℝ)) ?_ ?_
    · intro p hp
      rw [hP, Finset.mem_filter] at hp
      exact hp.2
    · intro p hp; positivity
  rw [Real.sqrt_eq_rpow] at hm
  have hmain : (N : ℝ) ^ (kappa1 * (P.card : ℝ)) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    have he : (N : ℝ) ^ (kappa1 * (P.card : ℝ)) = ((N : ℝ) ^ kappa1) ^ P.card := by
      rw [Real.rpow_mul (le_of_lt (by exact_mod_cast (by omega : 0 < N))), Real.rpow_natCast]
    rw [he]
    calc ((N : ℝ) ^ kappa1) ^ P.card ≤ (∏ p ∈ P, (p : ℝ)) := hlow
      _ = ((∏ p ∈ P, p : ℕ) : ℝ) := (Nat.cast_prod _ _).symm
      _ ≤ (m : ℝ) := hprod_le
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) := hm
  have hexp : kappa1 * (P.card : ℝ) ≤ 1 / 2 := (Real.rpow_le_rpow_left_iff hNR).1 hmain
  rw [show kappa1 = (1 : ℝ) / 12 from by norm_num [kappa1]] at hexp
  have hk : (P.card : ℝ) ≤ 6 := by nlinarith
  exact_mod_cast hk




set_option maxHeartbeats 1600000 in
/- The Bombieri–Vinogradov pair remainder for the F5 domain is `o(Θ N)`. -/
private theorem pair_remainder_feed (B K Kp : ℝ) (hB : 0 < B) (hK : 0 ≤ K) (hKp : 0 ≤ Kp)
    (hbv : ∀ N : ℕ, 3 ≤ N →
      ∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊).filter (fun d => Nat.Coprime N d),
        |(((primeSequence N).filter (fun m => d ∣ m)).card : ℝ) -
          LeanLab.PNTPort.BVMax.liD (N : ℝ) / (d.totient : ℝ)| ≤ K * N / Real.log N ^ 4)
    (hpi : ∀ N : ℕ, 3 ≤ N → 1 ≤ Real.sqrt (N : ℝ) / Real.log N ^ B →
      |(Nat.primeCounting N : ℝ) - LeanLab.PNTPort.BVMax.liD (N : ℝ)| ≤ Kp * N / Real.log N ^ 5) :
    ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N →
        (∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
              (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
          ∑ r ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B / ((q.1 * q.2 : ℕ) : ℝ)⌋₊).filter
              (fun r => r ∣ ∏ r ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), r),
            |(#((primeSequence N).filter (fun a => q.1 * q.2 * r ∣ a)) : ℝ) -
              (Nat.primeCounting N : ℝ) / (Nat.totient (q.1 * q.2 * r) : ℝ)|) ≤ ε * Θ N := by
  intro ε hε
  have htwin : 0 < LeanLab.ChenExplicit.twinC := LeanLab.ChenExplicit.twinC_pos
  have hlogt : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (hlogt.eventually_ge_atTop
    (max 1 (36 * (K + 4 * Kp) / (ε * LeanLab.ChenExplicit.twinC))))
  have hsqrt : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ Real.sqrt (N : ℝ) / Real.log N ^ B := by
    have h1 : (fun x : ℝ => Real.log x ^ B) =o[atTop] fun x => x ^ (1 / 4 : ℝ) :=
      isLittleO_log_rpow_rpow_atTop B (by norm_num)
    have h2 := h1.def (by norm_num : (0 : ℝ) < 1)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h2, eventually_ge_atTop 16] with N hN hN16
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hlogN : 0 < Real.log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hlogN _),
      abs_of_pos (Real.rpow_pos_of_pos hNpos _)] at hN
    rw [Real.sqrt_eq_rpow, le_div_iff₀ (Real.rpow_pos_of_pos hlogN _)]
    have hN4 : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have hN16' : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      have h16 : (1 : ℝ) ≤ (16 : ℝ) ^ (1 / 4 : ℝ) := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact le_trans h16 (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hN16) (by norm_num))
    nlinarith
  obtain ⟨N2s, hN2sb⟩ := eventually_atTop.mp hsqrt
  refine ⟨max (max N1 16) (max N2s 2), ?_⟩
  intro N hE hN
  have hN2 : 2 ≤ N := by omega
  have hN16 : 16 ≤ N := by omega
  have hN2sN : N2s ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlogN : 0 < Real.log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hN1N : N1 ≤ N := by omega
  have hlog1 : 1 ≤ Real.log (N : ℝ) := by
    have h := hN1 N hN1N
    have h0 := Real.log_pos (by exact_mod_cast (show 1 < N by omega) : (1:ℝ) < N)
    have h1' : (1 : ℝ) ≤ max 1 (36 * (K + 4 * Kp) / (ε * LeanLab.ChenExplicit.twinC)) := le_max_left _ _
    linarith
  have hsqrtN : (1 : ℝ) ≤ Real.sqrt (N : ℝ) / Real.log N ^ B := hN2sb N hN2sN
  -- the domain and the fiber bound
  set P : ℕ := ∏ r ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), r with hP
  have hPcop : Nat.Coprime P N := by
    rw [hP]
    have h0 : ∀ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), Nat.Coprime p N :=
      fun p hp => (Wu41.mem_PS.mp hp).2.2.2
    exact Finset.prod_induction (fun p : ℕ => p) (fun x => x.Coprime N)
      (fun x y hx hy => Nat.Coprime.mul_left hx hy) (by simp) h0
  -- the double sum as a sigma sum
  have hsum_eq : (∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
        (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
      ∑ r ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B / ((q.1 * q.2 : ℕ) : ℝ)⌋₊).filter
        (fun r => r ∣ P), ((fun m => |(#((primeSequence N).filter (fun a => m ∣ a)) : ℝ) -
      (Nat.primeCounting N : ℝ) / (Nat.totient m : ℝ)|)) (q.1 * q.2 * r))
      = ∑ x ∈ ((Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
      (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p)).sigma
    (fun q => (Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B / ((q.1 * q.2 : ℕ) : ℝ)⌋₊).filter
      (fun r => r ∣ P))), ((fun m => |(#((primeSequence N).filter (fun a => m ∣ a)) : ℝ) -
      (Nat.primeCounting N : ℝ) / (Nat.totient m : ℝ)|)) (x.1.1 * x.1.2 * x.2) := by
    rw [Finset.sum_sigma]
  -- fiber bound
  have hfiber : ∀ m : ℕ, #(((Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
      (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p)).sigma
    (fun q => (Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B / ((q.1 * q.2 : ℕ) : ℝ)⌋₊).filter
      (fun r => r ∣ P))).filter (fun x => x.1.1 * x.1.2 * x.2 = m)) ≤ 36 := by
    intro m
    rcases Finset.eq_empty_or_nonempty (((Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
      (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p)).sigma
    (fun q => (Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B / ((q.1 * q.2 : ℕ) : ℝ)⌋₊).filter
      (fun r => r ∣ P))).filter (fun x => x.1.1 * x.1.2 * x.2 = m)) with hemp | ⟨x0, hx0⟩
    · rw [hemp]; simp
    have hx0m : x0.1.1 * x0.1.2 * x0.2 = m := (Finset.mem_filter.mp hx0).2
    have hx0dom : x0 ∈ ((Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
      (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p)).sigma
    (fun q => (Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B / ((q.1 * q.2 : ℕ) : ℝ)⌋₊).filter
      (fun r => r ∣ P))) := (Finset.mem_filter.mp hx0).1
    obtain ⟨hq, hr⟩ := Finset.mem_sigma.mp hx0dom
    have hmem : ((x0.1.1 < N ∧ x0.1.2 < N) ∧ x0.1.1.Prime ∧ x0.1.2.Prime ∧ x0.1.1.Coprime N ∧ x0.1.2.Coprime N ∧
        ((N : ℝ) ^ kappa1 ≤ x0.1.1 ∧ (x0.1.1 : ℝ) < (N : ℝ) ^ kappa2 ∧
          (N : ℝ) ^ kappa2 ≤ x0.1.2 ∧ (x0.1.2 : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / x0.1.1)) := by
      simpa only [Wu08Sum.P2, Finset.mem_filter, Finset.mem_product, Finset.mem_range] using hq
    obtain ⟨⟨-, -⟩, hp1, hp2, hcop1, hcop2, hcond⟩ := hmem
    obtain ⟨hz1, -, hz2, -⟩ := hcond
    have hp1pos : (0 : ℝ) < (x0.1.1 : ℝ) := by exact_mod_cast hp1.pos
    have hp2pos : (0 : ℝ) < (x0.1.2 : ℝ) := by exact_mod_cast hp2.pos
    have hr1 : 1 ≤ x0.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    have hrpos : (0 : ℝ) < (x0.2 : ℝ) := by exact_mod_cast (by omega : 0 < x0.2)
    have hm0 : 0 < m := by
      rw [← hx0m]
      exact Nat.mul_pos (Nat.mul_pos hp1.pos hp2.pos) (by omega)
    have hrle : x0.2 ≤ ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B / ((x0.1.1 * x0.1.2 : ℕ) : ℝ)⌋₊ :=
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2
    have hfl : ((x0.2 : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B / ((x0.1.1 * x0.1.2 : ℕ) : ℝ) := by
      have h0 : (0 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B / ((x0.1.1 * x0.1.2 : ℕ) : ℝ) :=
        div_nonneg (div_nonneg (Real.rpow_nonneg hNpos.le _) (Real.rpow_nonneg hlogN.le _))
          (by positivity)
      exact le_trans (by exact_mod_cast hrle) (Nat.floor_le h0)
    have hmle : (m : ℝ) ≤ Real.sqrt N := by
      rw [← hx0m]
      have hcast : ((x0.1.1 * x0.1.2 * x0.2 : ℕ) : ℝ) = (x0.1.1 : ℝ) * x0.1.2 * x0.2 := by push_cast; ring
      rw [hcast]
      have hden : (0 : ℝ) < ((x0.1.1 * x0.1.2 : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos hp1.pos hp2.pos)
      calc (x0.1.1 : ℝ) * x0.1.2 * x0.2
          ≤ (x0.1.1 : ℝ) * x0.1.2 * ((N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B / ((x0.1.1 * x0.1.2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hfl (mul_nonneg hp1pos.le hp2pos.le)
        _ = (N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B := by
            have hcm : ((x0.1.1 * x0.1.2 : ℕ) : ℝ) = (x0.1.1 : ℝ) * x0.1.2 := by push_cast; ring
            have hne : (x0.1.1 : ℝ) * x0.1.2 ≠ 0 := mul_ne_zero hp1pos.ne' hp2pos.ne'
            rw [hcm, ← mul_div_assoc]
            exact mul_div_cancel_left₀ _ hne
        _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
            apply div_le_self (Real.rpow_nonneg hNpos.le _)
            calc (1 : ℝ) = (1 : ℝ) ^ B := by simp
              _ ≤ (log (N : ℝ)) ^ B := Real.rpow_le_rpow (by norm_num) hlog1 hB.le
        _ = Real.sqrt N := (Real.sqrt_eq_rpow _).symm
    set Q : Finset ℕ := (m.primeFactors).filter (fun p : ℕ => (N : ℝ) ^ kappa1 ≤ (p : ℝ)) with hQ
    have hQcard : #Q ≤ 6 := card_band_primes_le3 (by omega) hm0 hmle
    have hmaps : ∀ x ∈ ((Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
      (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p)).sigma
    (fun q => (Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B / ((q.1 * q.2 : ℕ) : ℝ)⌋₊).filter
      (fun r => r ∣ P))).filter (fun x => x.1.1 * x.1.2 * x.2 = m), (x.1.1, x.1.2) ∈ Q ×ˢ Q := by
      intro x hx
      obtain ⟨hxdom, hxm⟩ := Finset.mem_filter.mp hx
      obtain ⟨hq', hr'⟩ := Finset.mem_sigma.mp hxdom
      have hmem' : ((x.1.1 < N ∧ x.1.2 < N) ∧ x.1.1.Prime ∧ x.1.2.Prime ∧ x.1.1.Coprime N ∧ x.1.2.Coprime N ∧
          ((N : ℝ) ^ kappa1 ≤ x.1.1 ∧ (x.1.1 : ℝ) < (N : ℝ) ^ kappa2 ∧
            (N : ℝ) ^ kappa2 ≤ x.1.2 ∧ (x.1.2 : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / x.1.1)) := by
        simpa only [Wu08Sum.P2, Finset.mem_filter, Finset.mem_product, Finset.mem_range] using hq'
      obtain ⟨⟨-, -⟩, hp1', hp2', -, -, hcond'⟩ := hmem'
      obtain ⟨hz1', -, hz2', -⟩ := hcond'
      have hpQ : x.1.1 ∈ Q := by
        rw [hQ, Finset.mem_filter]
        refine ⟨Nat.mem_primeFactors.mpr ⟨hp1', ?_, hm0.ne'⟩, hz1'⟩
        exact ⟨x.1.2 * x.2, by rw [← hxm]; ring⟩
      have hqQ : x.1.2 ∈ Q := by
        rw [hQ, Finset.mem_filter]
        refine ⟨Nat.mem_primeFactors.mpr ⟨hp2', ?_, hm0.ne'⟩, ?_⟩
        · exact ⟨x.1.1 * x.2, by rw [← hxm]; ring⟩
        · have hkk : (N : ℝ) ^ kappa1 ≤ (N : ℝ) ^ kappa2 :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N))
              (by norm_num [kappa1, kappa2])
          linarith
      exact Finset.mem_product.mpr ⟨hpQ, hqQ⟩
    have hinj : ∀ x ∈ ((Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
      (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p)).sigma
    (fun q => (Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B / ((q.1 * q.2 : ℕ) : ℝ)⌋₊).filter
      (fun r => r ∣ P))).filter (fun x => x.1.1 * x.1.2 * x.2 = m),
        ∀ y ∈ ((Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
      (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p)).sigma
    (fun q => (Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B / ((q.1 * q.2 : ℕ) : ℝ)⌋₊).filter
      (fun r => r ∣ P))).filter (fun x => x.1.1 * x.1.2 * x.2 = m),
        (x.1.1, x.1.2) = (y.1.1, y.1.2) → x = y := by
      intro x hx y hy heq
      have hxm : x.1.1 * x.1.2 * x.2 = m := (Finset.mem_filter.mp hx).2
      have hym : y.1.1 * y.1.2 * y.2 = m := (Finset.mem_filter.mp hy).2
      have h1 : x.1.1 = y.1.1 := congrArg Prod.fst heq
      have h2 : x.1.2 = y.1.2 := congrArg Prod.snd heq
      have hxdom : x ∈ ((Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
      (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p)).sigma
    (fun q => (Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B / ((q.1 * q.2 : ℕ) : ℝ)⌋₊).filter
      (fun r => r ∣ P))) := (Finset.mem_filter.mp hx).1
      obtain ⟨hqx, -⟩ := Finset.mem_sigma.mp hxdom
      have hmemx : ((x.1.1 < N ∧ x.1.2 < N) ∧ x.1.1.Prime ∧ x.1.2.Prime ∧ x.1.1.Coprime N ∧ x.1.2.Coprime N ∧ ((N : ℝ) ^ kappa1 ≤ (x.1.1 : ℝ) ∧ (x.1.1 : ℝ) < (N : ℝ) ^ kappa2 ∧ (N : ℝ) ^ kappa2 ≤ (x.1.2 : ℝ) ∧ (x.1.2 : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / (x.1.1 : ℝ))) := by
        simpa only [Wu08Sum.P2, Finset.mem_filter, Finset.mem_product, Finset.mem_range] using hqx
      obtain ⟨⟨-, -⟩, hpx, hqx', -, -, -⟩ := hmemx
      have hpos : 0 < x.1.1 * x.1.2 := Nat.mul_pos hpx.pos hqx'.pos
      have hmul : x.1.1 * x.1.2 * x.2 = x.1.1 * x.1.2 * y.2 := by rw [hxm, h1, h2]; exact hym.symm
      have hq2 : x.2 = y.2 := Nat.mul_left_cancel hpos hmul
      exact Sigma.ext (Prod.ext h1 h2) (heq_of_eq hq2)
    have hcard : #(((Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
      (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p)).sigma
    (fun q => (Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B / ((q.1 * q.2 : ℕ) : ℝ)⌋₊).filter
      (fun r => r ∣ P))).filter (fun x => x.1.1 * x.1.2 * x.2 = m)) ≤ #(Q ×ˢ Q) :=
      Finset.card_le_card_of_injOn (fun x => (x.1.1, x.1.2)) hmaps hinj
    rw [Finset.card_product] at hcard
    nlinarith
  -- rewrite the sum fiberwise
  have hgfiber : ∑ x ∈ ((Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
      (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p)).sigma
    (fun q => (Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B / ((q.1 * q.2 : ℕ) : ℝ)⌋₊).filter
      (fun r => r ∣ P))), ((fun m => |(#((primeSequence N).filter (fun a => m ∣ a)) : ℝ) -
      (Nat.primeCounting N : ℝ) / (Nat.totient m : ℝ)|)) (x.1.1 * x.1.2 * x.2)
      ≤ 36 * ∑ m ∈ ((Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
      (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p)).sigma
    (fun q => (Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B / ((q.1 * q.2 : ℕ) : ℝ)⌋₊).filter
      (fun r => r ∣ P))).image (fun x => x.1.1 * x.1.2 * x.2), ((fun m => |(#((primeSequence N).filter (fun a => m ∣ a)) : ℝ) -
      (Nat.primeCounting N : ℝ) / (Nat.totient m : ℝ)|)) m := by
    have hfib := Finset.sum_fiberwise_of_maps_to'
      (s := ((Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
      (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p)).sigma
    (fun q => (Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B / ((q.1 * q.2 : ℕ) : ℝ)⌋₊).filter
      (fun r => r ∣ P)))) (t := ((Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
      (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p)).sigma
    (fun q => (Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B / ((q.1 * q.2 : ℕ) : ℝ)⌋₊).filter
      (fun r => r ∣ P))).image (fun x => x.1.1 * x.1.2 * x.2))
      (g := fun x => x.1.1 * x.1.2 * x.2) (fun _ hx => Finset.mem_image_of_mem _ hx) (f := ((fun m => |(#((primeSequence N).filter (fun a => m ∣ a)) : ℝ) -
      (Nat.primeCounting N : ℝ) / (Nat.totient m : ℝ)|)))
    rw [← hfib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : ((#(((Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
      (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p)).sigma
    (fun q => (Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B / ((q.1 * q.2 : ℕ) : ℝ)⌋₊).filter
      (fun r => r ∣ P))).filter (fun x => x.1.1 * x.1.2 * x.2 = m)) : ℕ) : ℝ) ≤ 36 := by
      exact_mod_cast hfiber m
    have hgn : 0 ≤ ((fun m => |(#((primeSequence N).filter (fun a => m ∣ a)) : ℝ) -
      (Nat.primeCounting N : ℝ) / (Nat.totient m : ℝ)|)) m := by exact abs_nonneg _
    nlinarith
  -- image is inside the BV range and coprime to N
  have himg : ((Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
      (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p)).sigma
    (fun q => (Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B / ((q.1 * q.2 : ℕ) : ℝ)⌋₊).filter
      (fun r => r ∣ P))).image (fun x => x.1.1 * x.1.2 * x.2) ⊆
      (Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊).filter (fun d => Nat.Coprime N d) := by
    intro m hm
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hq, hr⟩ := Finset.mem_sigma.mp hx
    have hmem : ((x.1.1 < N ∧ x.1.2 < N) ∧ x.1.1.Prime ∧ x.1.2.Prime ∧ x.1.1.Coprime N ∧ x.1.2.Coprime N ∧ ((N : ℝ) ^ kappa1 ≤ (x.1.1 : ℝ) ∧ (x.1.1 : ℝ) < (N : ℝ) ^ kappa2 ∧ (N : ℝ) ^ kappa2 ≤ (x.1.2 : ℝ) ∧ (x.1.2 : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / (x.1.1 : ℝ))) := by
      simpa only [Wu08Sum.P2, Finset.mem_filter, Finset.mem_product, Finset.mem_range] using hq
    obtain ⟨⟨-, -⟩, hp1, hp2, hcop1, hcop2, -⟩ := hmem
    have hrle : x.2 ≤ ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B / ((x.1.1 * x.1.2 : ℕ) : ℝ)⌋₊ :=
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2
    have hfl : ((x.2 : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B / ((x.1.1 * x.1.2 : ℕ) : ℝ) := by
      have h0 : (0 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B / ((x.1.1 * x.1.2 : ℕ) : ℝ) :=
        div_nonneg (div_nonneg (Real.rpow_nonneg hNpos.le _) (Real.rpow_nonneg hlogN.le _))
          (by positivity)
      exact le_trans (by exact_mod_cast hrle) (Nat.floor_le h0)
    have hden : (0 : ℝ) < ((x.1.1 * x.1.2 : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos hp1.pos hp2.pos)
    have hp1pos : (0 : ℝ) < (x.1.1 : ℝ) := by exact_mod_cast hp1.pos
    have hp2pos : (0 : ℝ) < (x.1.2 : ℝ) := by exact_mod_cast hp2.pos
    have hcast : ((x.1.1 * x.1.2 * x.2 : ℕ) : ℝ) = (x.1.1 : ℝ) * x.1.2 * x.2 := by push_cast; ring
    have hmle : ((x.1.1 * x.1.2 * x.2 : ℕ) : ℝ) ≤ Real.sqrt N / Real.log N ^ B := by
      rw [hcast]
      calc (x.1.1 : ℝ) * x.1.2 * x.2
          ≤ (x.1.1 : ℝ) * x.1.2 * ((N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B / ((x.1.1 * x.1.2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hfl (mul_nonneg hp1pos.le hp2pos.le)
        _ = (N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B := by
            have hcm : ((x.1.1 * x.1.2 : ℕ) : ℝ) = (x.1.1 : ℝ) * x.1.2 := by push_cast; ring
            have hne : (x.1.1 : ℝ) * x.1.2 ≠ 0 := mul_ne_zero hp1pos.ne' hp2pos.ne'
            rw [hcm, ← mul_div_assoc]
            exact mul_div_cancel_left₀ _ hne
        _ = Real.sqrt N / Real.log N ^ B := by rw [Real.sqrt_eq_rpow]
    have h1m : 1 ≤ x.1.1 * x.1.2 * x.2 := by
      have hr1 : 1 ≤ x.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
      have : 0 < x.1.1 * x.1.2 * x.2 := Nat.mul_pos (Nat.mul_pos hp1.pos hp2.pos) (by omega)
      omega
    have hcopm : Nat.Coprime (x.1.1 * x.1.2 * x.2) N := by
      have hrP : x.2 ∣ P := (Finset.mem_filter.mp hr).2
      have hrcop : Nat.Coprime x.2 N := hPcop.coprime_dvd_left hrP
      exact Nat.Coprime.mul_left (Nat.Coprime.mul_left hcop1 hcop2) hrcop
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1m, Nat.le_floor hmle⟩, hcopm.symm⟩
  -- per-modulus split
  have hsplit : ∀ m : ℕ, ((fun m => |(#((primeSequence N).filter (fun a => m ∣ a)) : ℝ) -
      (Nat.primeCounting N : ℝ) / (Nat.totient m : ℝ)|)) m ≤
      |(((primeSequence N).filter (fun a => m ∣ a)).card : ℝ) -
        LeanLab.PNTPort.BVMax.liD (N : ℝ) / (Nat.totient m : ℝ)|
      + |LeanLab.PNTPort.BVMax.liD (N : ℝ) - (Nat.primeCounting N : ℝ)| / (Nat.totient m : ℝ) := by
    intro m
    by_cases hm0 : m = 0
    · subst hm0
      have h0 : (Nat.totient 0 : ℝ) = 0 := by simp
      simp only [h0, div_zero, sub_zero]
      exact le_add_of_nonneg_right le_rfl
    have htot : (0 : ℝ) < (Nat.totient m : ℝ) :=
      by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm0)
    set A : ℝ := ((#((primeSequence N).filter (fun a => m ∣ a)) : ℝ)) with hA
    set L : ℝ := LeanLab.PNTPort.BVMax.liD (N : ℝ) with hL
    set Pp : ℝ := (Nat.primeCounting N : ℝ) with hPp
    have htri : |A - Pp / (Nat.totient m : ℝ)|
        ≤ |A - L / (Nat.totient m : ℝ)| + |L / (Nat.totient m : ℝ) - Pp / (Nat.totient m : ℝ)| := by
      have heq : A - Pp / (Nat.totient m : ℝ)
          = (A - L / (Nat.totient m : ℝ)) + (L / (Nat.totient m : ℝ) - Pp / (Nat.totient m : ℝ)) := by ring
      rw [heq]
      exact abs_add_le _ _
    have h2 : |L / (Nat.totient m : ℝ) - Pp / (Nat.totient m : ℝ)|
        = |L - Pp| / (Nat.totient m : ℝ) := by
      rw [← sub_div, abs_div, abs_of_pos htot]
    rw [h2] at htri
    linarith [htri]
  -- bound the image sum
  have hbvN := hbv N (by omega : 3 ≤ N)
  have hpiN := hpi N (by omega : 3 ≤ N) hsqrtN
  set Qb : ℕ := ⌊Real.sqrt N / Real.log N ^ B⌋₊ with hQb
  have himgsum : ∑ m ∈ ((Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
      (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p)).sigma
    (fun q => (Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B / ((q.1 * q.2 : ℕ) : ℝ)⌋₊).filter
      (fun r => r ∣ P))).image (fun x => x.1.1 * x.1.2 * x.2), ((fun m => |(#((primeSequence N).filter (fun a => m ∣ a)) : ℝ) -
      (Nat.primeCounting N : ℝ) / (Nat.totient m : ℝ)|)) m
      ≤ ∑ d ∈ (Finset.Icc 1 Qb).filter (fun d => Nat.Coprime N d),
          |(((primeSequence N).filter (fun m => d ∣ m)).card : ℝ) -
            LeanLab.PNTPort.BVMax.liD (N : ℝ) / (d.totient : ℝ)|
        + |LeanLab.PNTPort.BVMax.liD (N : ℝ) - (Nat.primeCounting N : ℝ)| *
          (∑ d ∈ (Finset.Icc 1 Qb).filter (fun d => Nat.Coprime N d), (1 : ℝ) / (d.totient : ℝ)) := by
    calc ∑ m ∈ ((Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
      (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p)).sigma
    (fun q => (Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B / ((q.1 * q.2 : ℕ) : ℝ)⌋₊).filter
      (fun r => r ∣ P))).image (fun x => x.1.1 * x.1.2 * x.2), ((fun m => |(#((primeSequence N).filter (fun a => m ∣ a)) : ℝ) -
      (Nat.primeCounting N : ℝ) / (Nat.totient m : ℝ)|)) m
        ≤ ∑ m ∈ ((Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
      (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p)).sigma
    (fun q => (Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B / ((q.1 * q.2 : ℕ) : ℝ)⌋₊).filter
      (fun r => r ∣ P))).image (fun x => x.1.1 * x.1.2 * x.2),
            (|(((primeSequence N).filter (fun a => m ∣ a)).card : ℝ) -
              LeanLab.PNTPort.BVMax.liD (N : ℝ) / (Nat.totient m : ℝ)|
            + |LeanLab.PNTPort.BVMax.liD (N : ℝ) - (Nat.primeCounting N : ℝ)| / (Nat.totient m : ℝ)) :=
          Finset.sum_le_sum (fun m _ => hsplit m)
      _ ≤ ∑ d ∈ (Finset.Icc 1 Qb).filter (fun d => Nat.Coprime N d),
            (|(((primeSequence N).filter (fun a => d ∣ a)).card : ℝ) -
              LeanLab.PNTPort.BVMax.liD (N : ℝ) / (Nat.totient d : ℝ)|
            + |LeanLab.PNTPort.BVMax.liD (N : ℝ) - (Nat.primeCounting N : ℝ)| / (Nat.totient d : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg
            (fun d _ _ => add_nonneg (abs_nonneg _) (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)))
      _ = _ := by simp only [Finset.sum_add_distrib, div_eq_mul_inv, one_mul, Finset.mul_sum]
  -- final estimate
  have hQle : (1 + Real.log (Qb : ℝ)) ^ 2 ≤ 4 * Real.log N ^ 2 := by
    have hQb1 : (1 : ℝ) ≤ (Qb : ℝ) := by
      have hfloor : (1 : ℕ) ≤ Qb := by
        rw [hQb]
        exact Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ Real.sqrt N / Real.log N ^ B by exact_mod_cast hsqrtN)
      exact_mod_cast hfloor
    have hQbN : (Qb : ℝ) ≤ N := by
      have hfloor : (Qb : ℝ) ≤ Real.sqrt N / Real.log N ^ B :=
        Nat.floor_le (by
          apply div_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hlogN.le _))
      have hsqrtN' : Real.sqrt N ≤ N := by
        have h1 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
        rw [Real.sqrt_eq_rpow]
        exact h1.trans (Real.rpow_one _).le
      have h1 : Real.sqrt N / Real.log N ^ B ≤ Real.sqrt N := by
        apply div_le_self (Real.sqrt_nonneg _)
        calc (1 : ℝ) = (1 : ℝ) ^ B := by simp
          _ ≤ (Real.log N) ^ B := Real.rpow_le_rpow (by norm_num) hlog1 hB.le
      linarith
    have hlogQ : Real.log (Qb : ℝ) ≤ Real.log N :=
      Real.log_le_log (by linarith) hQbN
    have h1 : 0 ≤ 1 + Real.log (Qb : ℝ) := by linarith [hlogQ, hlogN, Real.log_nonneg hQb1]
    have h2 : 1 + Real.log (Qb : ℝ) ≤ 2 * Real.log N := by linarith [hlogQ, hlog1]
    nlinarith
  have hsumtot : (∑ d ∈ (Finset.Icc 1 Qb).filter (fun d => Nat.Coprime N d), (1 : ℝ) / (d.totient : ℝ))
      ≤ 4 * Real.log N ^ 2 := by
    have h1 := sum_inv_totient3 Qb
    have hsub : (Finset.Icc 1 Qb).filter (fun d => Nat.Coprime N d) ⊆ Finset.Icc 1 Qb :=
      Finset.filter_subset _ _
    have h2 : (∑ d ∈ (Finset.Icc 1 Qb).filter (fun d => Nat.Coprime N d), (1 : ℝ) / (d.totient : ℝ))
        ≤ ∑ d ∈ Finset.Icc 1 Qb, (1 : ℝ) / (d.totient : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)
    linarith
  have hCN : LeanLab.ChenExplicit.twinC ≤ CN N := by
    have h1 : 1 ≤ oddFactor N := oddFactor_one_le N
    unfold CN
    nlinarith [LeanLab.ChenExplicit.twinC_pos]
  have hfinal : 36 * (K * N / Real.log N ^ 4
      + |LeanLab.PNTPort.BVMax.liD (N : ℝ) - (Nat.primeCounting N : ℝ)| * (4 * Real.log N ^ 2))
      ≤ ε * Θ N := by
    have hsplit2 : K * (N : ℝ) / Real.log N ^ 4
        + |LeanLab.PNTPort.BVMax.liD (N : ℝ) - (Nat.primeCounting N : ℝ)| * (4 * Real.log N ^ 2)
      ≤ (K + 4 * Kp) * (N : ℝ) / Real.log N ^ 3 := by
      have hpi2 := hpiN
      rw [abs_sub_comm] at hpi2
      have h1 : K * (N : ℝ) / Real.log N ^ 4 ≤ K * (N : ℝ) / Real.log N ^ 3 := by
        apply div_le_div_of_nonneg_left ?_ (by positivity) ?_
        · exact mul_nonneg hK (by positivity)
        · calc Real.log N ^ 3 = Real.log N ^ 3 * 1 := by ring
            _ ≤ Real.log N ^ 3 * Real.log N := mul_le_mul_of_nonneg_left hlog1 (by positivity)
            _ = Real.log N ^ 4 := by ring
      have h2 : |LeanLab.PNTPort.BVMax.liD (N : ℝ) - (Nat.primeCounting N : ℝ)| * (4 * Real.log N ^ 2)
          ≤ (Kp * N / Real.log N ^ 5) * (4 * Real.log N ^ 2) :=
        mul_le_mul_of_nonneg_right hpi2 (by positivity)
      have h3 : (Kp * N / Real.log N ^ 5) * (4 * Real.log N ^ 2) = 4 * Kp * N / Real.log N ^ 3 := by
        field_simp [hlogN.ne']
        try ring
      rw [h3] at h2
      have h4 : K * (N : ℝ) / Real.log N ^ 3 + 4 * Kp * N / Real.log N ^ 3
          = (K + 4 * Kp) * N / Real.log N ^ 3 := by ring
      rw [← h4]
      linarith
    have hmain : 36 * ((K + 4 * Kp) * (N : ℝ) / Real.log N ^ 3) ≤ ε * Θ N := by
      have hkey : 36 * (K + 4 * Kp) ≤ ε * LeanLab.ChenExplicit.twinC * Real.log N := by
        have h2 : 36 * (K + 4 * Kp) / (ε * LeanLab.ChenExplicit.twinC) ≤ Real.log N :=
          le_trans (le_max_right _ _) (hN1 N hN1N)
        rw [div_le_iff₀ (mul_pos hε htwin)] at h2
        linarith
      have hNle : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.zero_le N
      have hlog3 : (0 : ℝ) < Real.log N ^ 3 := by positivity
      have hstep : 36 * (K + 4 * Kp) * (N : ℝ) ≤ ε * CN N * (N : ℝ) * Real.log N := by
        have h2 : ε * LeanLab.ChenExplicit.twinC * Real.log N ≤ ε * CN N * Real.log N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCN hε.le) hlogN.le
        have h3 := mul_le_mul_of_nonneg_right hkey hNle
        have h4 := mul_le_mul_of_nonneg_right h2 hNle
        linarith [h3, h4]
      unfold Θ
      rw [show (36 : ℝ) * ((K + 4 * Kp) * (N : ℝ) / Real.log N ^ 3)
          = (36 * (K + 4 * Kp) * (N : ℝ)) / Real.log N ^ 3 by ring,
        div_le_iff₀ hlog3,
        show ε * (CN N * (N : ℝ) / Real.log N ^ 2) * Real.log N ^ 3
          = ε * CN N * (N : ℝ) * Real.log N by field_simp [hlogN.ne']; try ring]
      exact hstep
    have h36 : (0 : ℝ) ≤ 36 := by norm_num
    have h1 : 36 * (K * N / Real.log N ^ 4
        + |LeanLab.PNTPort.BVMax.liD (N : ℝ) - (Nat.primeCounting N : ℝ)| * (4 * Real.log N ^ 2))
        ≤ 36 * ((K + 4 * Kp) * (N : ℝ) / Real.log N ^ 3) :=
      mul_le_mul_of_nonneg_left hsplit2 h36
    linarith
  calc (∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
          (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
        ∑ r ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B / ((q.1 * q.2 : ℕ) : ℝ)⌋₊).filter
          (fun r => r ∣ P),
          |(#((primeSequence N).filter (fun a => q.1 * q.2 * r ∣ a)) : ℝ) -
            (Nat.primeCounting N : ℝ) / (Nat.totient (q.1 * q.2 * r) : ℝ)|)
      = ∑ x ∈ ((Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
      (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p)).sigma
    (fun q => (Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B / ((q.1 * q.2 : ℕ) : ℝ)⌋₊).filter
      (fun r => r ∣ P))), ((fun m => |(#((primeSequence N).filter (fun a => m ∣ a)) : ℝ) -
      (Nat.primeCounting N : ℝ) / (Nat.totient m : ℝ)|)) (x.1.1 * x.1.2 * x.2) := hsum_eq
    _ ≤ 36 * ∑ m ∈ ((Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
      (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p)).sigma
    (fun q => (Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B / ((q.1 * q.2 : ℕ) : ℝ)⌋₊).filter
      (fun r => r ∣ P))).image (fun x => x.1.1 * x.1.2 * x.2), ((fun m => |(#((primeSequence N).filter (fun a => m ∣ a)) : ℝ) -
      (Nat.primeCounting N : ℝ) / (Nat.totient m : ℝ)|)) m := hgfiber
    _ ≤ 36 * (K * N / Real.log N ^ 4
        + |LeanLab.PNTPort.BVMax.liD (N : ℝ) - (Nat.primeCounting N : ℝ)| * (4 * Real.log N ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (le_trans himgsum ?_) (by norm_num)
        exact add_le_add hbvN (mul_le_mul_of_nonneg_left hsumtot (abs_nonneg _))
    _ ≤ ε * Θ N := hfinal

/-- Every prime factor of the `B`-level modulus family is below `N ^ kappa1`, hence
distinct from the pair primes `p, q`, so the modulus is coprime to `p * q`. -/
private theorem pair_coprime_f {N p q r : ℕ} (hN : (1 : ℝ) ≤ (N : ℝ)) (hp : p.Prime) (hq : q.Prime)
    (hzp : (N : ℝ) ^ kappa1 ≤ (p : ℝ)) (hzq : (N : ℝ) ^ kappa2 ≤ (q : ℝ))
    (hrP : r ∣ ∏ ℓ ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), ℓ) :
    Nat.Coprime (p * q) r := by
  have hk12 : kappa1 ≤ kappa2 := by norm_num [kappa1, kappa2]
  have hzq' : (N : ℝ) ^ kappa1 ≤ (q : ℝ) :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hN hk12) hzq
  have hcop : ∀ s : ℕ, s.Prime → (N : ℝ) ^ kappa1 ≤ (s : ℝ) → ¬ s ∣ r := by
    intro s hs hsz hdvd
    have hsP : s ∣ ∏ ℓ ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), ℓ := Nat.dvd_trans hdvd hrP
    obtain ⟨ℓ, hℓPS, hsℓ⟩ := (Prime.dvd_finsetProd_iff hs.prime (fun p => p)).mp hsP
    have hℓeq : s = ℓ := (Nat.prime_dvd_prime_iff_eq hs (Wu41.mem_PS.mp hℓPS).1).mp hsℓ
    have hℓlt : (ℓ : ℝ) < (N : ℝ) ^ kappa1 := (Wu41.mem_PS.mp hℓPS).2.2.1
    subst hℓeq
    linarith
  exact Nat.Coprime.mul_left (hp.coprime_iff_not_dvd.mpr (hcop p hp hzp))
    (hq.coprime_iff_not_dvd.mpr (hcop q hq hzq'))

/-- The leaf assembly at a fixed level `B`: weights plus pair remainder give Wu 2004
(10.5). -/
private theorem main5_asm_f (F f : ℝ → ℝ) (h : IsLinearSieve F f) (B : ℝ) (hB : 0 < B)
    (M : ℕ → ℕ → ℕ → Finset ℕ)
    (hcop : ∀ (N p q : ℕ), (2 : ℝ) ≤ (N : ℝ) → p.Prime → q.Prime →
      (N : ℝ) ^ kappa1 ≤ (p : ℝ) → (N : ℝ) ^ kappa2 ≤ (q : ℝ) →
      ∀ r ∈ M N p q, Nat.Coprime (p * q) r)
    (hweights : ∀ δ : ℝ, 0 < δ → ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N → ∀ p q : ℕ, p.Prime → q.Prime →
        (N : ℝ) ^ kappa1 ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
          (N : ℝ) ^ kappa2 ≤ (q : ℝ) ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / (p : ℝ) →
        ∃ w : ℕ → ℝ, (∀ r, |w r| ≤ 1) ∧
          (∀ n : ℕ, ∑ r ∈ (M N p q).filter (fun r => r ∣ n), w r ≤
            if Wu41.Sifted N ((N : ℝ) ^ kappa1) n then 1 else 0) ∧
          lowerDensity N * (f (lowerLevel B N (p * q)) - δ) ≤
            ∑ r ∈ M N p q, w r / (Nat.totient r : ℝ))
    (hremainder : ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N →
        (∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
                (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
          ∑ r ∈ M N q.1 q.2,
            |(#((primeSequence N).filter (fun a => q.1 * q.2 * r ∣ a)) : ℝ) -
              (Nat.primeCounting N : ℝ) / (Nat.totient (q.1 * q.2 * r) : ℝ)|) ≤ ε * Θ N) :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N →
        (Nat.primeCounting N : ℝ) * lowerDensity N *
            (∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
                (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
              f (lowerLevel B N (q.1 * q.2)) / (Nat.totient (q.1 * q.2) : ℝ))
          - η * Θ N ≤ sieveTerms N 5 := by
  intro η hη
  obtain ⟨K, hKpos, NK, hK⟩ := primeCounting_mul_lowerDensity_le_f
  obtain ⟨KM, hKMpos, hKM⟩ := lowerMass5_bounded_f
  obtain ⟨NM, hNM⟩ := eventually_atTop.1 hKM
  set δ : ℝ := η / (2 * (K * KM + 1)) with hδdef
  have hδpos : 0 < δ := by rw [hδdef]; positivity
  have hδsmall : δ * (K * KM) ≤ η / 2 := by
    rw [hδdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [hKpos, hKMpos, hη]
  obtain ⟨NW, hNW⟩ := hweights δ hδpos
  obtain ⟨NR, hNR⟩ := hremainder (η / 2) (by linarith)
  refine ⟨max 2 (max (max NW NR) (max NK NM)), fun N hE hN => ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hNW' : NW ≤ N := by omega
  have hNR' : NR ≤ N := by omega
  have hNK' : NK ≤ N := by omega
  have hNM' : NM ≤ N := by omega
  have hpair : ∀ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
      (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
      (Nat.primeCounting N : ℝ) * lowerDensity N *
          (f (lowerLevel B N (q.1 * q.2)) / (Nat.totient (q.1 * q.2) : ℝ)) -
        δ * ((Nat.primeCounting N : ℝ) * lowerDensity N) *
          (1 / (Nat.totient (q.1 * q.2) : ℝ)) -
        ∑ r ∈ M N q.1 q.2,
          |(#((primeSequence N).filter (fun a => q.1 * q.2 * r ∣ a)) : ℝ) -
            (Nat.primeCounting N : ℝ) / (Nat.totient (q.1 * q.2 * r) : ℝ)| ≤
        (Wu41.S (primeSequence N) (q.1 * q.2) N ((N : ℝ) ^ kappa1) : ℝ) := by
    intro q hq
    simp only [Wu08Sum.P2, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
    obtain ⟨-, hp1, hp2, -, -, hcond⟩ := hq
    obtain ⟨hz1, hk1, hz2, hk2⟩ := hcond
    obtain ⟨w, hw, hs, hdens⟩ := hNW N hE hNW' q.1 q.2 hp1 hp2 ⟨hz1, hk1, hz2, hk2⟩
    have hstep := sieve_step_of_weights_feed_f N (q.1 * q.2) (M N q.1 q.2) w
      (Nat.primeCounting N : ℝ) (fun r hr => hcop N q.1 q.2 (by exact_mod_cast hN2) hp1 hp2 hz1 hz2 r hr) hw hs
    have hpi0 : 0 ≤ (Nat.primeCounting N : ℝ) := by positivity
    have hc : 0 ≤ (Nat.primeCounting N : ℝ) / (Nat.totient (q.1 * q.2) : ℝ) :=
      div_nonneg hpi0 (Nat.cast_nonneg _)
    have hm := mul_le_mul_of_nonneg_left hdens hc
    have heq : (Nat.primeCounting N : ℝ) / (Nat.totient (q.1 * q.2) : ℝ) *
        (lowerDensity N * (f (lowerLevel B N (q.1 * q.2)) - δ)) =
        (Nat.primeCounting N : ℝ) * lowerDensity N *
            (f (lowerLevel B N (q.1 * q.2)) / (Nat.totient (q.1 * q.2) : ℝ)) -
          δ * ((Nat.primeCounting N : ℝ) * lowerDensity N) *
            (1 / (Nat.totient (q.1 * q.2) : ℝ)) := by ring
    rw [heq] at hm
    linarith
  have hsum := Finset.sum_le_sum hpair
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  have hS5 : sieveTerms N 5 =
      ∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
          (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
        (Wu41.S (primeSequence N) (q.1 * q.2) N ((N : ℝ) ^ kappa1) : ℝ) := by
    rw [← Nat.cast_sum]
    rfl
  rw [hS5] at *
  have hmassle : (∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
      (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
      (1 : ℝ) / (Nat.totient (q.1 * q.2) : ℝ)) ≤ KM := by
    have heq : (∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧
        (p : ℝ) < (N : ℝ) ^ kappa2 ∧ (N : ℝ) ^ kappa2 ≤ q ∧
        (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
        (1 : ℝ) / (Nat.totient (q.1 * q.2) : ℝ))
        = ∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧
          (p : ℝ) < (N : ℝ) ^ kappa2 ∧ (N : ℝ) ^ kappa2 ≤ q ∧
          (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
          (1 : ℝ) / (((q.1 : ℝ) - 1) * ((q.2 : ℝ) - 1)) := by
      apply Finset.sum_congr rfl
      intro q hq
      simp only [Wu08Sum.P2, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
      obtain ⟨-, hp1, hp2, -, -, hcond⟩ := hq
      obtain ⟨-, hk1, hz2, -⟩ := hcond
      have hne : q.1 ≠ q.2 := by
        intro hh
        rw [hh] at hk1
        linarith
      have htot := totient_prime_mul_f hp1 hp2 hne
      have h1 : 1 ≤ q.1 := by have := hp1.two_le; omega
      have h2 : 1 ≤ q.2 := by have := hp2.two_le; omega
      have hcast : (((q.1 - 1) * (q.2 - 1) : ℕ) : ℝ) =
          ((q.1 : ℝ) - 1) * ((q.2 : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_one]
      rw [htot, hcast]
    rw [heq]
    exact hNM N hNM'
  have hKle := hK N hE hNK'
  have hRem := hNR N hE hNR'
  have hV0 : 0 ≤ lowerDensity N := lowerDensity_nonneg_feed_f (N := N)
  have hpi0 : (0 : ℝ) ≤ (Nat.primeCounting N : ℝ) := by positivity
  have hdt : 0 ≤ δ * ((Nat.primeCounting N : ℝ) * lowerDensity N) := by positivity
  have hδbound : δ * ((Nat.primeCounting N : ℝ) * lowerDensity N) *
      (∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
        (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
        (1 : ℝ) / (Nat.totient (q.1 * q.2) : ℝ)) ≤ (η / 2) * Θ N := by
    have h1 : δ * ((Nat.primeCounting N : ℝ) * lowerDensity N) ≤ δ * (K * Θ N) := by
      have h2 : δ * ((Nat.primeCounting N : ℝ) * lowerDensity N) ≤ δ * (K * Θ N) := by
        apply mul_le_mul_of_nonneg_left hKle (le_of_lt hδpos)
      exact h2
    have h3 : δ * ((Nat.primeCounting N : ℝ) * lowerDensity N) *
        (∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
          (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
          (1 : ℝ) / (Nat.totient (q.1 * q.2) : ℝ)) ≤
        (δ * (K * Θ N)) * KM := by
      apply mul_le_mul h1 hmassle
      · apply Finset.sum_nonneg
        intro q hq
        have hq' := hq
        simp only [Wu08Sum.P2, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq'
        obtain ⟨-, hp1, hp2, -, -, -⟩ := hq'
        have hne : q.1 * q.2 ≠ 0 := mul_ne_zero hp1.ne_zero hp2.ne_zero
        have hpos : (0 : ℝ) < (Nat.totient (q.1 * q.2) : ℝ) := by
          have h0 : 0 < Nat.totient (q.1 * q.2) := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hne)
          exact_mod_cast h0
        exact div_nonneg zero_le_one hpos.le
      · have hΘ : 0 ≤ Θ N := by
          unfold Θ
          have h0 : (0 : ℝ) ≤ CN N := (CN_pos_feed_f N).le
          positivity
        positivity
    calc δ * ((Nat.primeCounting N : ℝ) * lowerDensity N) *
        (∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
          (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
          (1 : ℝ) / (Nat.totient (q.1 * q.2) : ℝ))
        ≤ (δ * (K * Θ N)) * KM := h3
      _ = (δ * (K * KM)) * Θ N := by ring
      _ ≤ (η / 2) * Θ N := by
          apply mul_le_mul_of_nonneg_right hδsmall
          unfold Θ
          have h0 : (0 : ℝ) ≤ CN N := (CN_pos_feed_f N).le
          positivity
  linarith

/-- Glue: choose the level from the Bombieri–Vinogradov data and apply the assembly. -/
private theorem main5Pi_lower_proof_f (F f : ℝ → ℝ) (h : IsLinearSieve F f) :
    ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 < B ∧ ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N →
        (Nat.primeCounting N : ℝ) * lowerDensity N *
            (∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
                (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
              f (lowerLevel B N (q.1 * q.2)) / (Nat.totient (q.1 * q.2) : ℝ))
          - η * Θ N ≤ sieveTerms N 5 := by
  obtain ⟨B1, hB1, K, hK, hbv1⟩ := bvSequence_piN3 4 (by norm_num)
  obtain ⟨B2, hB2, Kp, hKp, hpi2⟩ := primeCounting_sub_liD3
  set B : ℝ := max B1 B2 with hBdef
  have hB : 0 < B := lt_of_lt_of_le hB1 (le_max_left _ _)
  have hlog3 : ∀ N : ℕ, 3 ≤ N → (1 : ℝ) ≤ Real.log (N : ℝ) := by
    intro N hN
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have he : (1 : ℝ) ≤ Real.log 3 := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) Real.exp_one_lt_three.le
    exact le_trans he (Real.log_le_log (by norm_num) hN3)
  have hbvB : ∀ N : ℕ, 3 ≤ N →
      ∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊).filter (fun d => Nat.Coprime N d),
        |(((primeSequence N).filter (fun m => d ∣ m)).card : ℝ) -
          LeanLab.PNTPort.BVMax.liD (N : ℝ) / (d.totient : ℝ)| ≤ K * N / Real.log N ^ 4 := by
    intro N hN
    have hlog1 := hlog3 N hN
    have hlogpos : (0 : ℝ) < Real.log N := by linarith
    have hpow : Real.log N ^ B1 ≤ Real.log N ^ B :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left _ _)
    have hdiv : Real.sqrt N / Real.log N ^ B ≤ Real.sqrt N / Real.log N ^ B1 :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos hlogpos _) hpow
    have hfloor : ⌊Real.sqrt N / Real.log N ^ B⌋₊ ≤ ⌊Real.sqrt N / Real.log N ^ B1⌋₊ :=
      Nat.le_floor (le_trans (Nat.floor_le (div_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by linarith) _))) hdiv)
    have hsub : (Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊).filter (fun d => Nat.Coprime N d) ⊆
        (Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B1⌋₊).filter (fun d => Nat.Coprime N d) :=
      Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hfloor)
    have hb1 := hbv1 N (by omega : 2 ≤ N)
    rw [show Real.log (N : ℝ) ^ (4 : ℝ) = Real.log N ^ 4 from Real.rpow_natCast _ _] at hb1
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => abs_nonneg _)) hb1
  have hpiB : ∀ N : ℕ, 3 ≤ N → 1 ≤ Real.sqrt (N : ℝ) / Real.log N ^ B →
      |(Nat.primeCounting N : ℝ) - LeanLab.PNTPort.BVMax.liD (N : ℝ)| ≤ Kp * N / Real.log N ^ 5 := by
    intro N hN hsqrtB
    have hlog1 := hlog3 N hN
    have hlogpos : (0 : ℝ) < Real.log N := by linarith
    have hpow : Real.log N ^ B2 ≤ Real.log N ^ B :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right _ _)
    have hdiv : Real.sqrt N / Real.log N ^ B ≤ Real.sqrt N / Real.log N ^ B2 :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos hlogpos _) hpow
    have hp2 := hpi2 N (by omega : 2 ≤ N) (le_trans hsqrtB hdiv)
    rw [show Real.log (N : ℝ) ^ (5 : ℝ) = Real.log N ^ 5 from Real.rpow_natCast _ _] at hp2
    exact hp2
  have hcop : ∀ (N p q : ℕ), (2 : ℝ) ≤ (N : ℝ) → p.Prime → q.Prime →
      (N : ℝ) ^ kappa1 ≤ (p : ℝ) → (N : ℝ) ^ kappa2 ≤ (q : ℝ) →
      ∀ r ∈ (fun (N : ℕ) (p q : ℕ) => (Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B / ((p * q : ℕ) : ℝ)⌋₊).filter
        (fun r => r ∣ ∏ r ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), r)) N p q, Nat.Coprime (p * q) r := by
    intro N p q hN2 hp hq hzp hzq r hr
    exact pair_coprime_f (le_trans (by norm_num) hN2) hp hq hzp hzq (Finset.mem_filter.mp hr).2
  intro η hη
  obtain ⟨N0, hN0⟩ := main5_asm_f F f h B hB
    (fun (N : ℕ) (p q : ℕ) => (Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 : ℝ) / (log (N : ℝ)) ^ B / ((p * q : ℕ) : ℝ)⌋₊).filter
      (fun r => r ∣ ∏ r ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), r))
    hcop
    (fun δ hδ => pair_weights_feed F f h δ hδ B hB)
    (fun ε hε => pair_remainder_feed B K Kp hB hK hKp hbvB hpiB ε hε) η hη
  exact ⟨B, hB, N0, hN0⟩

/-- LEAF: Wu 2004 page 39 equation 10.5, application of Lemma 2.2, the linear sieve
lower bound at level N to the half over log N to the B over p q, to each sifted set
in Upsilon 5, with Lemma 2.3, the Bombieri Vinogradov bound for the remainder sum
over moduli p q d, for the sequence of N minus p of size pi of N.
Main term written with `Nat.primeCounting N`. HARD. -/
theorem main5Pi_lower (F f : ℝ → ℝ) (h : IsLinearSieve F f) :
    ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 < B ∧ ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N →
        (Nat.primeCounting N : ℝ) * lowerDensity N *
            (∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
                (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
              f (lowerLevel B N (q.1 * q.2)) / (Nat.totient (q.1 * q.2) : ℝ))
          - η * Θ N ≤ sieveTerms N 5 := by
  exact main5Pi_lower_proof_f F f h


/-! ## The Upsilon 5 prime pair sum is eventually bounded

`main5_compare` needs the prime pair sum only to stay bounded on large even `N`.
The sieve values are uniformly bounded by `lower_values_bounded`, because the
pair condition forces `p * q < N ^ (1 / 3)`; the reciprocal totient mass of the
pair domain is bounded by Mertens' second theorem, in the explicit form
`PortedMertens.Mertens.E₂p.abs_le`. -/

/-- The constant of Mertens' second theorem error bound is nonnegative. -/
private theorem mertensConst_nonneg :
    0 ≤ Real.log 4 + 6 + LeanLab.BS2022GRH.PortedMertens.Mertens.E₁ := by
  have h1 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h2 : (0 : ℝ) ≤ LeanLab.BS2022GRH.PortedMertens.Mertens.E₁ :=
    tsum_nonneg LeanLab.BS2022GRH.PortedMertens.Mertens.E₁.summand_nonneg
  linarith

/-- Fixing d subtracts its logarithmic size from the residual level. -/
private theorem lowerLevel_divisor_feed (B : ℝ) {N d : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) :
    lowerLevel B N d = lowerLevel B N 1 - 12 * log d / log N := by
  have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  unfold lowerLevel
  simp only [Nat.cast_one, div_one]
  rw [log_div (div_pos (rpow_pos_of_pos hpos _) (rpow_pos_of_pos hlog _)).ne' hdpos.ne',
    log_rpow hpos]
  norm_num [kappa1]
  field_simp
  <;> ring

/-- All residual levels with d at most N to one third lie in one to six eventually. -/
private theorem lowerLevel_window_feed (B : ℝ) (hB : 0 < B) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ d : ℕ, 1 ≤ d →
      (d : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) → lowerLevel B N d ∈ Icc (1 : ℝ) 6 := by
  have hb : ∀ᶠ N : ℕ in atTop, 5 < lowerLevel B N 1 :=
    (lowerLevel_one_tendsto B).eventually (eventually_gt_nhds (by norm_num))
  have hl : ∀ᶠ N : ℕ in atTop, 1 ≤ log (N : ℝ) :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hb.and hl)
  refine ⟨max 2 K, ?_⟩
  intro N hN d hd hbound
  have hN2 : 2 ≤ N := by omega
  obtain ⟨hbase, hlogone⟩ := hK N (by omega)
  have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < log (N : ℝ) := by linarith
  have hll : 0 ≤ log (log (N : ℝ)) := log_nonneg hlogone
  have hdl : 0 ≤ log (d : ℝ) := log_nonneg (by exact_mod_cast hd)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hdup : log (d : ℝ) ≤ (1 / 3 : ℝ) * log N := by
    have he := log_le_log hdpos hbound
    rwa [log_rpow hpos] at he
  have hcorr : 0 ≤ 12 * log (d : ℝ) / log N := by positivity
  have hcorrup : 12 * log (d : ℝ) / log N ≤ 4 :=
    (div_le_iff₀ hlog).2 (by linarith)
  have hbaseup : lowerLevel B N 1 ≤ 6 := by
    rw [lowerLevel_one B hN2]
    have he : 0 ≤ 12 * B * (log (log (N : ℝ)) / log N) := by positivity
    linarith
  rw [lowerLevel_divisor_feed B hN2 hd]
  exact ⟨by linarith, by linarith⟩

/-- The actual finite lower sieve values are uniformly bounded on these divisor ranges.
CONDITIONAL ON IsLinearSieve only. -/
private theorem lower_values_bounded_feed (F f : ℝ → ℝ) (h : IsLinearSieve F f)
    (B : ℝ) (hB : 0 < B) : ∃ M : ℝ, 0 ≤ M ∧ ∃ N0 : ℕ,
      ∀ N : ℕ, N0 ≤ N → ∀ d : ℕ, 1 ≤ d →
        (d : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) → |f (lowerLevel B N d)| ≤ M := by
  have hc : ContinuousOn f (Icc (1 : ℝ) 6) := h.2.1.mono (by
    intro u hu
    change 0 < u
    linarith [hu.1])
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨N0, hN0⟩ := lowerLevel_window_feed B hB
  refine ⟨max M 0, le_max_right _ _, N0, ?_⟩
  intro N hN d hd hb
  have he := hM _ (hN0 N hN d hd hb)
  rw [Real.norm_eq_abs] at he
  exact he.trans (le_max_left _ _)

/-- The totient of a product of two distinct primes. -/
private theorem totient_prime_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Nat.totient (p * q) = (p - 1) * (q - 1) := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hne), Nat.totient_prime hp,
    Nat.totient_prime hq]

/-- Mertens' second theorem on a block of exponents, in explicit form. -/
private theorem primeBlock_le {X Y : ℕ} (hX : 2 ≤ X) (hXY : X ≤ Y) :
    (∑ p ∈ (Finset.Ioc X Y).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
      ≤ Real.log (Real.log (Y : ℝ) / Real.log (X : ℝ)) +
        (Real.log 4 + 6 + LeanLab.BS2022GRH.PortedMertens.Mertens.E₁) / Real.log (X : ℝ) +
        (Real.log 4 + 6 + LeanLab.BS2022GRH.PortedMertens.Mertens.E₁) / Real.log (X : ℝ) := by
  set C : ℝ := Real.log 4 + 6 + LeanLab.BS2022GRH.PortedMertens.Mertens.E₁ with hC
  have hCre : 0 ≤ C := by rw [hC]; exact mertensConst_nonneg
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hlogY : 0 < Real.log (Y : ℝ) :=
    Real.log_pos (by linarith [show (2 : ℝ) ≤ (Y : ℝ) by exact_mod_cast (le_trans hX hXY)])
  have hE : ∀ z : ℕ, 2 ≤ z →
      |LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (z : ℝ)| ≤ C / Real.log (z : ℝ) := by
    intro z hz
    rw [hC]
    exact LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p.abs_le (by exact_mod_cast hz)
  have hSY : (∑ p ∈ (Finset.Ioc 0 Y).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
      = Real.log (Real.log (Y : ℝ)) + LeanLab.BS2022GRH.PortedMertens.Mertens.M +
        LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (Y : ℝ) := by
    unfold LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p
    rw [Nat.floor_natCast]
    ring
  have hSX : (∑ p ∈ (Finset.Ioc 0 X).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
      = Real.log (Real.log (X : ℝ)) + LeanLab.BS2022GRH.PortedMertens.Mertens.M +
        LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (X : ℝ) := by
    unfold LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p
    rw [Nat.floor_natCast]
    ring
  have hun : (Finset.Ioc 0 Y).filter Nat.Prime
      = (Finset.Ioc 0 X).filter Nat.Prime ∪ (Finset.Ioc X Y).filter Nat.Prime := by
    rw [← Finset.filter_union, Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le X) hXY]
  have hdisj : Disjoint ((Finset.Ioc 0 X).filter Nat.Prime)
      ((Finset.Ioc X Y).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_filter, Finset.mem_Ioc] at ha hb
    omega
  have hsplit : (∑ p ∈ (Finset.Ioc X Y).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
      = Real.log (Real.log (Y : ℝ)) - Real.log (Real.log (X : ℝ)) +
        (LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (Y : ℝ) -
          LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (X : ℝ)) := by
    rw [hun, Finset.sum_union hdisj] at hSY
    linarith [hSY, hSX]
  have hlogdiv : Real.log (Real.log (Y : ℝ)) - Real.log (Real.log (X : ℝ))
      = Real.log (Real.log (Y : ℝ) / Real.log (X : ℝ)) := by
    rw [Real.log_div hlogY.ne' hlogX.ne']
  have hEY : LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (Y : ℝ) ≤ C / Real.log (Y : ℝ) :=
    (abs_le.mp (hE Y (le_trans hX hXY))).2
  have hEX : -(C / Real.log (X : ℝ)) ≤ LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (X : ℝ) :=
    (abs_le.mp (hE X hX)).1
  have hCY : C / Real.log (Y : ℝ) ≤ C / Real.log (X : ℝ) :=
    div_le_div_of_nonneg_left hCre hlogX
      (Real.log_le_log (by linarith) (by exact_mod_cast hXY))
  have hstep1 : LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (Y : ℝ) -
      LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (X : ℝ)
      ≤ C / Real.log (Y : ℝ) + C / Real.log (X : ℝ) := by linarith [hEY, hEX]
  have hstep2 : C / Real.log (Y : ℝ) + C / Real.log (X : ℝ)
      ≤ C / Real.log (X : ℝ) + C / Real.log (X : ℝ) := by linarith [hCY]
  rw [hsplit, hlogdiv, hC]
  linarith [hstep1, hstep2]

/-- The reciprocal prime mass of a block of exponents is uniformly bounded. -/
private theorem primeBlock_eventually_le {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ N : ℕ in atTop,
      (∑ p ∈ (Finset.Ioc (⌊(N : ℝ) ^ a⌋₊ - 1) (⌊(N : ℝ) ^ b⌋₊)).filter Nat.Prime,
          (1 : ℝ) / (p : ℝ)) ≤ Real.log (2 * b / a) + 1 := by
  set C : ℝ := Real.log 4 + 6 + LeanLab.BS2022GRH.PortedMertens.Mertens.E₁ with hC
  have hCre : 0 ≤ C := by rw [hC]; exact mertensConst_nonneg
  have hbpos : 0 < b := ha.trans hab
  have hlogt : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have hhalf : 0 < a / 2 := by positivity
  filter_upwards [hpow.eventually_ge_atTop 4, hlogt.eventually_ge_atTop 1,
    (hlogt.const_mul_atTop hhalf).eventually_ge_atTop (Real.log 2),
    (hlogt.const_mul_atTop hhalf).eventually_ge_atTop (2 * C),
    eventually_ge_atTop (2 : ℕ)] with N hpow4 hlog1 hlog2le hC2le hN2
  have hNle : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNgt : (1 : ℝ) < (N : ℝ) := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hNgt
  set X : ℕ := ⌊(N : ℝ) ^ a⌋₊ - 1 with hXdef
  set Y : ℕ := ⌊(N : ℝ) ^ b⌋₊ with hYdef
  have hfloor4 : 4 ≤ ⌊(N : ℝ) ^ a⌋₊ := Nat.le_floor hpow4
  have hfloorle : ⌊(N : ℝ) ^ b⌋₊ ≤ (N : ℝ) ^ b := Nat.floor_le (by positivity)
  have hXeq : ((⌊(N : ℝ) ^ a⌋₊ - 1 : ℕ) : ℝ) = ((⌊(N : ℝ) ^ a⌋₊ : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ ⌊(N : ℝ) ^ a⌋₊ by omega), Nat.cast_one]
  have hfloorge : (N : ℝ) ^ a - 1 ≤ ((⌊(N : ℝ) ^ a⌋₊ : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one ((N : ℝ) ^ a)
    push_cast
    linarith
  have hX2 : 2 ≤ X := by
    rw [hXdef]; omega
  have hXY : X ≤ Y := by
    rw [hXdef, hYdef]
    have hle : (N : ℝ) ^ a ≤ (N : ℝ) ^ b :=
      (Real.rpow_lt_rpow_of_exponent_lt hNgt hab).le
    have := Nat.floor_mono hle
    omega
  have hXge : (N : ℝ) ^ a / 2 ≤ (X : ℝ) := by
    rw [hXdef, hXeq]
    push_cast [hXeq] at *
    linarith
  have hYle : (Y : ℝ) ≤ (N : ℝ) ^ b := by
    rw [hYdef]; exact Nat.floor_le (by positivity)
  have hXgt : (1 : ℝ) < (X : ℝ) := by
    have : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
    linarith
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos hXgt
  have hYgt : (1 : ℝ) < (Y : ℝ) := lt_of_lt_of_le hXgt (by exact_mod_cast hXY)
  have hlogY : 0 < Real.log (Y : ℝ) := Real.log_pos hYgt
  have hlogYle : Real.log (Y : ℝ) ≤ b * Real.log (N : ℝ) := by
    calc Real.log (Y : ℝ) ≤ Real.log ((N : ℝ) ^ b) := Real.log_le_log (by positivity) hYle
      _ = b * Real.log (N : ℝ) := Real.log_rpow hNpos b
  have hlogXge : (a / 2) * Real.log (N : ℝ) ≤ Real.log (X : ℝ) := by
    have h1 : Real.log ((N : ℝ) ^ a / 2) = a * Real.log (N : ℝ) - Real.log 2 := by
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hNpos]
    have h2 : Real.log ((N : ℝ) ^ a / 2) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by positivity) hXge
    linarith
  have hratio : Real.log (Y : ℝ) / Real.log (X : ℝ) ≤ 2 * b / a := by
    rw [div_le_iff₀ hlogX]
    have hcoef : 0 ≤ 2 * b / a := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlogXge hcoef
    have hkey : (2 * b / a) * ((a / 2) * Real.log (N : ℝ)) = b * Real.log (N : ℝ) := by
      field_simp
    rw [hkey] at hmul
    linarith
  have hCbound : C / Real.log (X : ℝ) + C / Real.log (X : ℝ) ≤ 1 := by
    have h1 : C / Real.log (X : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hlogX]
      linarith
    linarith
  have hmain := primeBlock_le (X := X) (Y := Y) hX2 hXY
  have hlogratio : Real.log (Real.log (Y : ℝ) / Real.log (X : ℝ)) ≤ Real.log (2 * b / a) :=
    Real.log_le_log (by positivity) hratio
  linarith

/-- The reciprocal totient mass of the Upsilon 5 pair domain is bounded. -/
private theorem lowerMass5_bounded :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      (∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
          (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
        (1 : ℝ) / (((q.1 : ℝ) - 1) * ((q.2 : ℝ) - 1))) ≤ K := by
  have hk1 : 0 < kappa1 := by norm_num [kappa1]
  have hk12 : kappa1 < kappa2 := by norm_num [kappa1, kappa2]
  have hk2 : 0 < kappa2 := hk1.trans hk12
  have h2k : kappa2 < 1 / 4 := by norm_num [kappa2]
  have hApos : 0 < Real.log (2 * kappa2 / kappa1) + 1 := by
    have hgt : 1 < 2 * kappa2 / kappa1 := by
      rw [lt_div_iff₀ hk1]; nlinarith
    have := Real.log_pos hgt
    linarith
  have hBpos : 0 < Real.log (2 * (1 / 4 : ℝ) / kappa2) + 1 := by
    have hgt : 1 < 2 * (1 / 4 : ℝ) / kappa2 := by
      rw [lt_div_iff₀ hk2]; norm_num [kappa2]
    have := Real.log_pos hgt
    linarith
  refine ⟨4 * (Real.log (2 * kappa2 / kappa1) + 1) * (Real.log (2 * (1 / 4 : ℝ) / kappa2) + 1),
    by nlinarith, ?_⟩
  have hpN := primeBlock_eventually_le hk1 hk12
  have hqN := primeBlock_eventually_le hk2 h2k
  filter_upwards [hpN, hqN, eventually_ge_atTop (2 : ℕ)] with N hpN hqN hN2
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  set Pp : Finset ℕ :=
    (Finset.Ioc (⌊(N : ℝ) ^ kappa1⌋₊ - 1) (⌊(N : ℝ) ^ kappa2⌋₊)).filter Nat.Prime with hPp
  set Qq : Finset ℕ :=
    (Finset.Ioc (⌊(N : ℝ) ^ kappa2⌋₊ - 1) (⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊)).filter Nat.Prime with hQq
  have hsub : Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
      (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p) ⊆ Pp ×ˢ Qq := by
    intro x hx
    have hxP : (x.1 < N ∧ x.2 < N) ∧ x.1.Prime ∧ x.2.Prime ∧ x.1.Coprime N ∧ x.2.Coprime N ∧
        (N : ℝ) ^ kappa1 ≤ (x.1 : ℝ) ∧ (x.1 : ℝ) < (N : ℝ) ^ kappa2 ∧
        (N : ℝ) ^ kappa2 ≤ (x.2 : ℝ) ∧
        (x.2 : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / (x.1 : ℝ) := by
      simpa only [Wu08Sum.P2, Finset.mem_filter, Finset.mem_product, Finset.mem_range] using hx
    obtain ⟨⟨-, -⟩, hP1, hP2, -, -, hp1, hp2, hq1, hq2⟩ := hxP
    have hfloor1 : ⌊(N : ℝ) ^ kappa1⌋₊ ≠ 0 := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) ^ kappa1 :=
        Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) hk1.le
      have h2 : 1 ≤ ⌊(N : ℝ) ^ kappa1⌋₊ := Nat.le_floor (by exact_mod_cast h1)
      omega
    have hpfloor : ((⌊(N : ℝ) ^ kappa1⌋₊ : ℕ) : ℝ) ≤ (x.1 : ℝ) := by
      have := Nat.floor_le (show (0 : ℝ) ≤ (N : ℝ) ^ kappa1 by positivity)
      linarith
    have hp_lo : ⌊(N : ℝ) ^ kappa1⌋₊ - 1 < x.1 := by
      have hle : ⌊(N : ℝ) ^ kappa1⌋₊ ≤ x.1 := by exact_mod_cast hpfloor
      exact lt_of_lt_of_le (Nat.sub_one_lt hfloor1) hle
    have hp_hi : x.1 ≤ ⌊(N : ℝ) ^ kappa2⌋₊ := Nat.le_floor (le_of_lt hp2)
    have hqfloor : ((⌊(N : ℝ) ^ kappa2⌋₊ : ℕ) : ℝ) ≤ (x.2 : ℝ) := by
      have := Nat.floor_le (show (0 : ℝ) ≤ (N : ℝ) ^ kappa2 by positivity)
      linarith
    have hfloor2 : ⌊(N : ℝ) ^ kappa2⌋₊ ≠ 0 := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) ^ kappa2 :=
        Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) hk2.le
      have h2 : 1 ≤ ⌊(N : ℝ) ^ kappa2⌋₊ := Nat.le_floor (by exact_mod_cast h1)
      omega
    have hq_lo : ⌊(N : ℝ) ^ kappa2⌋₊ - 1 < x.2 := by
      have hle : ⌊(N : ℝ) ^ kappa2⌋₊ ≤ x.2 := by exact_mod_cast hqfloor
      exact lt_of_lt_of_le (Nat.sub_one_lt hfloor2) hle
    have hq_hi : x.2 ≤ ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊ := by
      apply Nat.le_floor
      have hx1pos : (0 : ℝ) < (x.1 : ℝ) := by exact_mod_cast hP1.pos
      have hden2 : (0 : ℝ) < (N : ℝ) ^ kappa1 := by positivity
      have hnum : (0 : ℝ) ≤ (N : ℝ) ^ (1 / 2 - 2 * kappa1) := by positivity
      have hstep1 : (N : ℝ) ^ (1 / 2 - 2 * kappa1) / (x.1 : ℝ)
          ≤ (N : ℝ) ^ (1 / 2 - 2 * kappa1) / (N : ℝ) ^ kappa1 :=
        div_le_div_of_nonneg_left hnum hden2 hp1
      have hexp : (1 / 2 - 2 * kappa1) - kappa1 = 1 / 4 := by norm_num [kappa1]
      have hstep2 : (N : ℝ) ^ (1 / 2 - 2 * kappa1) / (N : ℝ) ^ kappa1 = (N : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_sub (by positivity : (0 : ℝ) < (N : ℝ)), hexp]
      linarith [hq2]
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_lo, hp_hi⟩, hP1⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq_lo, hq_hi⟩, hP2⟩⟩
  have hPp2 : ∀ p ∈ Pp, (2 : ℝ) ≤ (p : ℝ) := by
    intro p hp
    rw [hPp] at hp
    exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
  have hQq2 : ∀ q ∈ Qq, (2 : ℝ) ≤ (q : ℝ) := by
    intro q hq
    rw [hQq] at hq
    exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
  have hnn : ∀ x ∈ Pp ×ˢ Qq, (0 : ℝ) ≤ 1 / (((x.1 : ℝ) - 1) * ((x.2 : ℝ) - 1)) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
    have h1 := hPp2 x.1 hx1
    have h2 := hQq2 x.2 hx2
    have hpos : (0 : ℝ) < ((x.1 : ℝ) - 1) * ((x.2 : ℝ) - 1) := by nlinarith
    exact div_nonneg zero_le_one hpos.le
  have hstep : (∑ x ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧
        (p : ℝ) < (N : ℝ) ^ kappa2 ∧ (N : ℝ) ^ kappa2 ≤ q ∧
        (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
        (1 : ℝ) / (((x.1 : ℝ) - 1) * ((x.2 : ℝ) - 1)))
      ≤ ∑ x ∈ Pp ×ˢ Qq, (1 : ℝ) / (((x.1 : ℝ) - 1) * ((x.2 : ℝ) - 1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => hnn x hx)
  have hprod : (∑ x ∈ Pp ×ˢ Qq, (1 : ℝ) / (((x.1 : ℝ) - 1) * ((x.2 : ℝ) - 1)))
      = (∑ p ∈ Pp, (1 : ℝ) / ((p : ℝ) - 1)) * (∑ q ∈ Qq, (1 : ℝ) / ((q : ℝ) - 1)) := by
    rw [Finset.sum_product]
    have hinner : ∀ a ∈ Pp, (∑ b ∈ Qq, (1 : ℝ) / (((a : ℝ) - 1) * ((b : ℝ) - 1)))
        = (1 / ((a : ℝ) - 1)) * (∑ b ∈ Qq, (1 : ℝ) / ((b : ℝ) - 1)) := by
      intro a _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      simp only [one_div, mul_inv]
    rw [Finset.sum_congr rfl hinner, Finset.sum_mul]
  have hPle : (∑ p ∈ Pp, (1 : ℝ) / ((p : ℝ) - 1))
      ≤ 2 * (Real.log (2 * kappa2 / kappa1) + 1) := by
    rw [hPp]
    have hpt : ∀ p ∈ (Finset.Ioc (⌊(N : ℝ) ^ kappa1⌋₊ - 1) (⌊(N : ℝ) ^ kappa2⌋₊)).filter Nat.Prime,
        (1 : ℝ) / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        have := (Finset.mem_filter.mp hp).2
        exact_mod_cast this.two_le
      have hpos : (0 : ℝ) < (p : ℝ) := by linarith
      rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) - 1) hpos]
      nlinarith
    calc (∑ p ∈ (Finset.Ioc (⌊(N : ℝ) ^ kappa1⌋₊ - 1) (⌊(N : ℝ) ^ kappa2⌋₊)).filter Nat.Prime,
          (1 : ℝ) / ((p : ℝ) - 1))
        ≤ ∑ p ∈ (Finset.Ioc (⌊(N : ℝ) ^ kappa1⌋₊ - 1) (⌊(N : ℝ) ^ kappa2⌋₊)).filter Nat.Prime,
            2 / (p : ℝ) := Finset.sum_le_sum hpt
      _ = 2 * (∑ p ∈ (Finset.Ioc (⌊(N : ℝ) ^ kappa1⌋₊ - 1) (⌊(N : ℝ) ^ kappa2⌋₊)).filter Nat.Prime,
            (1 : ℝ) / (p : ℝ)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun p _ => by ring)
      _ ≤ 2 * (Real.log (2 * kappa2 / kappa1) + 1) := by linarith [hpN]
  have hQle : (∑ q ∈ Qq, (1 : ℝ) / ((q : ℝ) - 1))
      ≤ 2 * (Real.log (2 * (1 / 4 : ℝ) / kappa2) + 1) := by
    rw [hQq]
    have hqt : ∀ p ∈ (Finset.Ioc (⌊(N : ℝ) ^ kappa2⌋₊ - 1) (⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊)).filter Nat.Prime,
        (1 : ℝ) / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        have := (Finset.mem_filter.mp hp).2
        exact_mod_cast this.two_le
      have hpos : (0 : ℝ) < (p : ℝ) := by linarith
      rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) - 1) hpos]
      nlinarith
    calc (∑ p ∈ (Finset.Ioc (⌊(N : ℝ) ^ kappa2⌋₊ - 1) (⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊)).filter Nat.Prime,
          (1 : ℝ) / ((p : ℝ) - 1))
        ≤ ∑ p ∈ (Finset.Ioc (⌊(N : ℝ) ^ kappa2⌋₊ - 1) (⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊)).filter Nat.Prime,
            2 / (p : ℝ) := Finset.sum_le_sum hqt
      _ = 2 * (∑ p ∈ (Finset.Ioc (⌊(N : ℝ) ^ kappa2⌋₊ - 1) (⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊)).filter Nat.Prime,
            (1 : ℝ) / (p : ℝ)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun p _ => by ring)
      _ ≤ 2 * (Real.log (2 * (1 / 4 : ℝ) / kappa2) + 1) := by linarith [hqN]
  calc (∑ x ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
        (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
        (1 : ℝ) / (((x.1 : ℝ) - 1) * ((x.2 : ℝ) - 1)))
      ≤ (∑ p ∈ Pp, (1 : ℝ) / ((p : ℝ) - 1)) * (∑ q ∈ Qq, (1 : ℝ) / ((q : ℝ) - 1)) := by
        rw [← hprod]; exact hstep
    _ ≤ (2 * (Real.log (2 * kappa2 / kappa1) + 1)) *
          (2 * (Real.log (2 * (1 / 4 : ℝ) / kappa2) + 1)) := by
        apply mul_le_mul hPle hQle
        · apply Finset.sum_nonneg
          intro q hq
          have hq2 := hQq2 q hq
          exact div_nonneg zero_le_one (by linarith)
        · nlinarith [hApos]
    _ = 4 * (Real.log (2 * kappa2 / kappa1) + 1) *
          (Real.log (2 * (1 / 4 : ℝ) / kappa2) + 1) := by ring

/-- The Upsilon 5 prime pair sum is eventually bounded. -/
private theorem lowerSum5_bounded (F f : ℝ → ℝ) (h : IsLinearSieve F f) (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      |∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
          (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
        f (lowerLevel B N (q.1 * q.2)) / (Nat.totient (q.1 * q.2) : ℝ)| ≤ C := by
  obtain ⟨M, hMnn, NM, hM⟩ := lower_values_bounded_feed F f h B hB
  obtain ⟨K, hKpos, hK⟩ := lowerMass5_bounded
  refine ⟨M * K + 1, ?_⟩
  filter_upwards [hK, eventually_ge_atTop (max 2 NM)] with N hKN hN
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hNM : NM ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  calc |∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
        (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
        f (lowerLevel B N (q.1 * q.2)) / (Nat.totient (q.1 * q.2) : ℝ)|
      ≤ ∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
          (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
          |f (lowerLevel B N (q.1 * q.2)) / (Nat.totient (q.1 * q.2) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
          (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
          M / (((q.1 : ℝ) - 1) * ((q.2 : ℝ) - 1)) := by
        apply Finset.sum_le_sum
        intro x hx
        have hxP : (x.1 < N ∧ x.2 < N) ∧ x.1.Prime ∧ x.2.Prime ∧ x.1.Coprime N ∧ x.2.Coprime N ∧
            (N : ℝ) ^ kappa1 ≤ (x.1 : ℝ) ∧ (x.1 : ℝ) < (N : ℝ) ^ kappa2 ∧
            (N : ℝ) ^ kappa2 ≤ (x.2 : ℝ) ∧
            (x.2 : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / (x.1 : ℝ) := by
          simpa only [Wu08Sum.P2, Finset.mem_filter, Finset.mem_product, Finset.mem_range] using hx
        obtain ⟨⟨-, -⟩, hP1, hP2, -, -, hp1, hp2, hq1, hq2⟩ := hxP
        have hpq : (((x.1 * x.2 : ℕ)) : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) := by
          have hx1pos : (0 : ℝ) < (x.1 : ℝ) := by exact_mod_cast hP1.pos
          have hmul : (x.2 : ℝ) * (x.1 : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) :=
            (lt_div_iff₀ hx1pos).mp hq2
          have hexp : (1 / 2 - 2 * kappa1) = 1 / 3 := by norm_num [kappa1]
          rw [hexp] at hmul
          calc (((x.1 * x.2 : ℕ)) : ℝ) = (x.1 : ℝ) * (x.2 : ℝ) := by push_cast; ring
            _ = (x.2 : ℝ) * (x.1 : ℝ) := by ring
            _ < (N : ℝ) ^ (1 / 3 : ℝ) := hmul
        have hd1 : 1 ≤ x.1 * x.2 := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hP1.ne_zero hP2.ne_zero)
        have hfb := hM N hNM (x.1 * x.2) hd1 hpq.le
        have hp_ne : x.1 ≠ x.2 := by
          have hlt : (x.1 : ℝ) < (x.2 : ℝ) := lt_of_lt_of_le hp2 hq1
          intro hh
          rw [hh] at hlt
          linarith
        have htot : Nat.totient (x.1 * x.2) = (x.1 - 1) * (x.2 - 1) :=
          totient_prime_mul hP1 hP2 hp_ne
        have h1r : (2 : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast hP1.two_le
        have h2r : (2 : ℝ) ≤ (x.2 : ℝ) := by exact_mod_cast hP2.two_le
        have hcast : (((x.1 - 1) * (x.2 - 1) : ℕ) : ℝ) = ((x.1 : ℝ) - 1) * ((x.2 : ℝ) - 1) := by
          have h1 : 1 ≤ x.1 := by have := hP1.two_le; omega
          have h2 : 1 ≤ x.2 := by have := hP2.two_le; omega
          rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h2]
          ring
        have hpos2 : (0 : ℝ) < ((x.1 : ℝ) - 1) * ((x.2 : ℝ) - 1) := by nlinarith
        rw [abs_div, htot, hcast, abs_of_nonneg hpos2.le]
        exact div_le_div_of_nonneg_right hfb hpos2.le
    _ ≤ M * K + 1 := by
        have hmass : (∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧
            (p : ℝ) < (N : ℝ) ^ kappa2 ∧ (N : ℝ) ^ kappa2 ≤ q ∧
            (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
            M / (((q.1 : ℝ) - 1) * ((q.2 : ℝ) - 1)))
            = M * (∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧
              (p : ℝ) < (N : ℝ) ^ kappa2 ∧ (N : ℝ) ^ kappa2 ≤ q ∧
              (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
              (1 : ℝ) / (((q.1 : ℝ) - 1) * ((q.2 : ℝ) - 1))) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun x _ => by ring)
        rw [hmass]
        have := mul_le_mul_of_nonneg_left hKN hMnn
        linarith

/-- LEAF: Wu 2004 page 39, the replacement of pi of N by N over log N in the
Upsilon 5 main term, by the prime number theorem, with the Mertens bound on the
Euler product and boundedness of f and of the prime pair sum, so the difference
is little o of Theta N. MEDIUM. -/
theorem main5_compare (F f : ℝ → ℝ) (h : IsLinearSieve F f) :
    ∀ η : ℝ, 0 < η → ∀ B : ℝ, 0 < B → ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N →
        |(N : ℝ) / log N * lowerDensity N *
            (∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
                (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
              f (lowerLevel B N (q.1 * q.2)) / (Nat.totient (q.1 * q.2) : ℝ))
          - (Nat.primeCounting N : ℝ) * lowerDensity N *
            (∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
                (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
              f (lowerLevel B N (q.1 * q.2)) / (Nat.totient (q.1 * q.2) : ℝ))| ≤ η * Θ N := by
  intro η hη B hB
  obtain ⟨C, hC⟩ := lowerSum5_bounded F f h B hB
  exact LeanLab.ChenDoubleSieve.Feed1122.S148.compare_of_bounded _ C
    ((inf_le_left : evenAtTop ≤ atTop) hC) η hη

/-- The parent statement of `main5_lower`, with `main5` unfolded, from the leaves. -/
theorem main5_lower_of_leaves (F f : ℝ → ℝ) (h : IsLinearSieve F f) :
    ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 < B ∧ ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N →
        (N : ℝ) / log N * lowerDensity N *
            (∑ q ∈ Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧ (p : ℝ) < (N : ℝ) ^ kappa2 ∧
                (N : ℝ) ^ kappa2 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / p),
              f (lowerLevel B N (q.1 * q.2)) / (Nat.totient (q.1 * q.2) : ℝ))
          - η * Θ N ≤ sieveTerms N 5 :=
  lower_of_compare (fun N => sieveTerms N 5) _ _ (main5Pi_lower F f h)
    (main5_compare F f h)

end LeanLab.ChenDoubleSieve.Feed1122.Decomp348c

#print axioms LeanLab.ChenDoubleSieve.Feed1122.Decomp348c.main5Pi_lower

import LeanLab.ChenDoubleSieve.Decomp348a
import LeanLab.ChenDoubleSieve.Feed1122_S148_PiCompare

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
  sorry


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

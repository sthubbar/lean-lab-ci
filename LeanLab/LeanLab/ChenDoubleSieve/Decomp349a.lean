import LeanLab.ChenDoubleSieve.Decomp363f
import LeanLab.ChenDoubleSieve.Decomp348m
import LeanLab.ChenDoubleSieve.Decomp363a
import LeanLab.ChenPrimeExceptional.Task101MertensLimit
import LeanLab.AlmostPrimeSums.Decomp1527c

/-!
Supply split for the ordinary upper bounds in Wu 2004.
Source: https://arxiv.org/pdf/0705.1652, page 39 equations 10.3 and 10.4.
The finite main terms retain the logarithmic sieve level loss.
AI wrote the Lean code. Binary Goldbach is open.
-/
noncomputable section
open Real Finset Filter Set
open scoped Classical Topology
namespace LeanLab.ChenDoubleSieve.Task349
open Task275 Task348
open Wu04Functional (IsLinearSieve IsBuchstab)

/-- The upper endpoint for the prime band of each ordinary coordinate. -/
def basicEndpoint (i : Fin 12) : ℝ :=
  if i = 1 then kappa2 else if i = 2 then sigma1 else sigma2

/-- The sifting level is p in coordinate one and N to kappa one otherwise. -/
def basicSifting (N p : ℕ) (i : Fin 12) : ℝ :=
  if i = 1 then p else (N : ℝ) ^ kappa1

/-- The finite main term before replacing the prime sum by an integral.
The residual Q divided by p retains Q equal square root N over log N to B. -/
def basicMain (F : ℝ → ℝ) (B : ℝ) (N : ℕ) (i : Fin 12) : ℝ :=
  (N : ℝ) / log N * ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1)
      ((N : ℝ) ^ basicEndpoint i),
    Task363.localDensity N (basicSifting N p i) / ((p : ℝ) - 1) *
      F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / p) /
        log (basicSifting N p i))

/-! ### Floored power-cutoff logarithms

Copies of `Task101.log_floor_rpow_limit` / `log_floor_rpow_ratio`; the module
`Task101PowerCutoffs` is *not* in this file's closure, so the proofs are repeated
here (they use only `Task101MertensLimit`, which is). -/

theorem b349_floor_rpow_log_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => log (⌊(n : ℝ) ^ a⌋₊ : ℝ) / log n) atTop (𝓝 a) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have hr := tendsto_nat_floor_div_atTop.comp ht
  have hl := hr.log (by norm_num : (1 : ℝ) ≠ 0)
  have h0 := hl.div_atTop (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hs : Tendsto (fun n : ℕ => a +
      log ((⌊(n : ℝ) ^ a⌋₊ : ℝ) / ((n : ℝ) ^ a)) / log n) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.add h0
  apply hs.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ), ht.eventually_ge_atTop 2] with n hn hx
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hfloor : 0 < (⌊(n : ℝ) ^ a⌋₊ : ℝ) := by
    exact_mod_cast (Nat.floor_pos.mpr (show (1 : ℝ) ≤ (n : ℝ) ^ a by linarith))
  rw [log_div hfloor.ne' (rpow_pos_of_pos (by linarith : (0 : ℝ) < n) a).ne',
    log_rpow (by linarith : (0 : ℝ) < n)]
  field_simp [(log_pos hn').ne']
  ring

theorem b349_floor_rpow_log_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n : ℕ => log (⌊(n : ℝ) ^ a⌋₊ : ℝ) /
      log (⌊(n : ℝ) ^ b⌋₊ : ℝ)) atTop (𝓝 (a / b)) := by
  have h := (b349_floor_rpow_log_limit ha).div (b349_floor_rpow_log_limit hb) hb.ne'
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  exact div_div_div_cancel_right₀ (log_pos hn').ne' _ _

/-- The prime reciprocal mass of the floored band tends to the logarithmic ratio. -/
theorem b349_floor_band_mass_tendsto {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun N : ℕ => ∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ)) atTop (𝓝 (log (b / a))) := by
  have hb : 0 < b := ha.trans_le hab
  have hy : Tendsto (fun N : ℕ => ⌊(N : ℝ) ^ a⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop)
  have hlogy : Tendsto (fun N : ℕ => log (⌊(N : ℝ) ^ a⌋₊ : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hy)
  have herrbound : Tendsto (fun N : ℕ => 22 / log (⌊(N : ℝ) ^ a⌋₊ : ℝ)) atTop (𝓝 0) :=
    hlogy.const_div_atTop 22
  have hlogratio : Tendsto (fun N : ℕ =>
      log (log (⌊(N : ℝ) ^ b⌋₊ : ℝ) / log (⌊(N : ℝ) ^ a⌋₊ : ℝ)))
      atTop (𝓝 (log (b / a))) :=
    (b349_floor_rpow_log_ratio hb ha).log (div_pos hb ha).ne'
  have herr : Tendsto (fun N : ℕ =>
      (∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        log (log (⌊(N : ℝ) ^ b⌋₊ : ℝ) / log (⌊(N : ℝ) ^ a⌋₊ : ℝ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ herrbound
    filter_upwards [hy.eventually_ge_atTop 2, eventually_ge_atTop (1 : ℕ)] with N hyN hN
    have horder : ⌊(N : ℝ) ^ a⌋₊ ≤ ⌊(N : ℝ) ^ b⌋₊ :=
      Nat.floor_mono (rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hab)
    have he := LeanLab.ChenPrimeExceptional.Task101.reciprocal_block_error hyN horder
    have hya : 0 < log (⌊(N : ℝ) ^ a⌋₊ : ℝ) :=
      log_pos (by exact_mod_cast (show 1 < ⌊(N : ℝ) ^ a⌋₊ by omega))
    have hwb : 0 < log (⌊(N : ℝ) ^ b⌋₊ : ℝ) :=
      log_pos (by exact_mod_cast (show 1 < ⌊(N : ℝ) ^ b⌋₊ by omega))
    rw [log_div hwb.ne' hya.ne', LeanLab.ChenPrimeExceptional.Task101.reciprocal_block_eq horder]
    exact he
  have ht := herr.add hlogratio
  simpa using ht

/-- The inverse of a floored power cutoff vanishes. -/
theorem b349_floor_inv_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => ((⌊(N : ℝ) ^ a⌋₊ : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
  have hy : Tendsto (fun N : ℕ => ⌊(N : ℝ) ^ a⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop)
  exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hy)

/-! ### Behaviour of `Wu41.PS` against the floored band -/

/-- `PS N (N^a) (N^b)` is contained in the floored band together with the single
left endpoint `⌊N^a⌋`. -/
theorem b349_PS_subset_insert (a b : ℝ) (N : ℕ) :
    Wu41.PS N ((N : ℝ) ^ a) ((N : ℝ) ^ b) ⊆
      insert ⌊(N : ℝ) ^ a⌋₊ ((Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter Nat.Prime) := by
  intro p hp
  obtain ⟨hpp, hpa, hpb, hc⟩ := Wu41.mem_PS.mp hp
  have hpb' : p ≤ ⌊(N : ℝ) ^ b⌋₊ := by
    have h1 : (p : ℝ) < ((⌊(N : ℝ) ^ b⌋₊ : ℕ) : ℝ) + 1 :=
      lt_of_lt_of_le hpb (Nat.lt_floor_add_one ((N : ℝ) ^ b)).le
    have h2 : (p : ℝ) < (((⌊(N : ℝ) ^ b⌋₊ + 1 : ℕ)) : ℝ) := by push_cast; linarith
    have h3 : p < ⌊(N : ℝ) ^ b⌋₊ + 1 := by exact_mod_cast h2
    omega
  by_cases hq : ⌊(N : ℝ) ^ a⌋₊ < p
  · exact Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq, hpb'⟩, hpp⟩)
  · push_neg at hq
    have hEq : p = ⌊(N : ℝ) ^ a⌋₊ := by
      have h1 : ((⌊(N : ℝ) ^ a⌋₊ : ℕ) : ℝ) ≤ (p : ℝ) :=
        le_trans (Nat.floor_le (by positivity)) hpa
      have h3 : (p : ℝ) ≤ ((⌊(N : ℝ) ^ a⌋₊ : ℕ) : ℝ) := by exact_mod_cast hq
      exact_mod_cast le_antisymm h3 h1
    exact Finset.mem_insert.mpr (Or.inl hEq)

/-- Every prime of the floored band is either in `PS`, or is the right endpoint
`⌊N^b⌋`, or divides `N`. -/
theorem b349_block_subset_insert (a b : ℝ) {N : ℕ} :
    (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter Nat.Prime ⊆
      insert ⌊(N : ℝ) ^ b⌋₊ (Wu41.PS N ((N : ℝ) ^ a) ((N : ℝ) ^ b) ∪
        (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter
          (fun p => Nat.Prime p ∧ p ∣ N)) := by
  intro p hp
  obtain ⟨hIoc, hpp⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq, hpbw⟩ := Finset.mem_Ioc.mp hIoc
  have hpa : (N : ℝ) ^ a ≤ (p : ℝ) := by
    have h1 : ((⌊(N : ℝ) ^ a⌋₊ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (show ⌊(N : ℝ) ^ a⌋₊ + 1 ≤ p by omega)
    have h2 := Nat.lt_floor_add_one ((N : ℝ) ^ a)
    push_cast at h1
    linarith
  have hpw : (p : ℝ) ≤ ((⌊(N : ℝ) ^ b⌋₊ : ℕ) : ℝ) := by exact_mod_cast hpbw
  by_cases hsplit : (p : ℝ) < (N : ℝ) ^ b
  · by_cases hcop : p.Coprime N
    · exact Finset.mem_insert_of_mem
        (Finset.mem_union.mpr (Or.inl (Wu41.mem_PS.mpr ⟨hpp, hpa, hsplit, hcop⟩)))
    · have hpdvd : p ∣ N := by
        by_contra h
        exact hcop ((Nat.Prime.coprime_iff_not_dvd hpp).mpr h)
      exact Finset.mem_insert_of_mem
        (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hIoc, hpp, hpdvd⟩)))
  · push_neg at hsplit
    have hwN : ((⌊(N : ℝ) ^ b⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) ^ b := Nat.floor_le (by positivity)
    have hEq : p = ⌊(N : ℝ) ^ b⌋₊ := by
      have hre : (p : ℝ) = ((⌊(N : ℝ) ^ b⌋₊ : ℕ) : ℝ) :=
        le_antisymm hpw (le_trans hwN hsplit)
      exact_mod_cast hre
    exact Finset.mem_insert.mpr (Or.inl hEq)

/-- `PS` and the non-coprime part of the floored band are disjoint. -/
theorem b349_PS_disjoint (a b : ℝ) (N : ℕ) :
    Disjoint (Wu41.PS N ((N : ℝ) ^ a) ((N : ℝ) ^ b))
      ((Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter
        (fun p => Nat.Prime p ∧ p ∣ N)) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  obtain ⟨hpp, -, -, hc⟩ := Wu41.mem_PS.mp hp
  have hdvd : p ∣ N := (Finset.mem_filter.mp hq).2.2
  exact hpp.one_lt.ne' (hc.eq_one_of_dvd hdvd)

/-- A product of distinct primes each dividing `N` divides `N`. -/
theorem b349_prod_dvd {N : ℕ} {S : Finset ℕ} (h : ∀ p ∈ S, p.Prime ∧ p ∣ N) :
    (S.prod id) ∣ N := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
      rw [Finset.prod_insert hp]
      have hps : p.Prime ∧ p ∣ N := h p (Finset.mem_insert_self p s)
      have hs : ∀ q ∈ s, q.Prime ∧ q ∣ N := fun q hq => h q (Finset.mem_insert_of_mem hq)
      have hcop : Nat.Coprime p (s.prod id) := by
        rw [Nat.coprime_prod_right_iff]
        intro q hq
        exact (Nat.coprime_primes hps.1 (hs q hq).1).mpr (fun hpq => hp (hpq ▸ hq))
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hps.2 (ih hs)

/-- The non-coprime part of a prime band above `N^a` has mass at most `1/(a N^a)`:
there are at most `1/a` such primes. -/
theorem b349_violator_mass_le {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 2 ≤ N)
    {y : ℕ} (hy : (N : ℝ) ^ a ≤ (y : ℝ) + 1) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ N ∧ y < p) :
    ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ (1 / a) * (N : ℝ) ^ (-a) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNgt : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hNapos : (0 : ℝ) < (N : ℝ) ^ a := Real.rpow_pos_of_pos hNpos a
  have hterm : ∀ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ (N : ℝ) ^ (-a) := by
    intro p hp
    have hpge : (N : ℝ) ^ a ≤ (p : ℝ) := by
      have h1 : ((y + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (show y + 1 ≤ p by have := (hS p hp).2.2; omega)
      push_cast at h1
      linarith
    have hppos : (0 : ℝ) < (p : ℝ) := by
      have := (hS p hp).1.two_le
      exact_mod_cast (show 0 < p by omega)
    calc (1 : ℝ) / (p : ℝ) = ((p : ℝ))⁻¹ := one_div _
      _ ≤ ((N : ℝ) ^ a)⁻¹ := (inv_le_inv₀ hppos hNapos).mpr hpge
      _ = (N : ℝ) ^ (-a) := by rw [Real.rpow_neg hNpos.le]
  have hcard : ((S.card : ℕ) : ℝ) ≤ 1 / a := by
    rw [le_div_iff₀ ha]
    have hpdvd : (S.prod id) ∣ N :=
      b349_prod_dvd (fun p hp => ⟨(hS p hp).1, (hS p hp).2.1⟩)
    have hprodle : S.prod id ≤ N := Nat.le_of_dvd (by omega) hpdvd
    have hprodge1 : (N : ℝ) ^ a ≤ ((y + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hprodge : (y + 1) ^ S.card ≤ S.prod id := by
      have hstep : (∏ _p ∈ S, (y + 1)) ≤ ∏ p ∈ S, id p :=
        Finset.prod_le_prod (fun p hp => by have := (hS p hp).2.2; show y + 1 ≤ p; omega)
      rw [Finset.prod_const] at hstep
      simpa using hstep
    have hle : ((y + 1 : ℕ) : ℝ) ^ S.card ≤ (N : ℝ) := by
      have h1 : (y + 1) ^ S.card ≤ N := le_trans hprodge hprodle
      exact_mod_cast h1
    have hlogpos : 0 < log (N : ℝ) := log_pos hNgt
    have hlog1 : (S.card : ℝ) * log ((y + 1 : ℕ) : ℝ) ≤ log (N : ℝ) := by
      have hpos : (0 : ℝ) < ((y + 1 : ℕ) : ℝ) ^ S.card := by positivity
      have h := Real.log_le_log hpos hle
      rwa [Real.log_pow] at h
    have hlog2 : a * log (N : ℝ) ≤ log ((y + 1 : ℕ) : ℝ) := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hNpos a) hprodge1
      rwa [Real.log_rpow hNpos] at h
    have hcardnn : (0 : ℝ) ≤ ((S.card : ℕ) : ℝ) := by positivity
    have hstep2 : ((S.card : ℕ) : ℝ) * (a * log (N : ℝ)) ≤
        ((S.card : ℕ) : ℝ) * log ((y + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hlog2 hcardnn
    nlinarith [hstep2, hlog1, hlogpos]
  calc ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ ∑ _p ∈ S, (N : ℝ) ^ (-a) := Finset.sum_le_sum hterm
    _ = ((S.card : ℕ) : ℝ) * (N : ℝ) ^ (-a) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 / a) * (N : ℝ) ^ (-a) :=
      mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hNpos.le _)

/-! ### The band mass for `Wu41.PS` -/

/-- Upper comparison of `PS` with the floored band. -/
theorem b349_PS_le_block (a b : ℝ) (N : ℕ) :
    (∑ p ∈ Wu41.PS N ((N : ℝ) ^ a) ((N : ℝ) ^ b), (1 : ℝ) / (p : ℝ)) ≤
      (∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
        + ((⌊(N : ℝ) ^ a⌋₊ : ℕ) : ℝ)⁻¹ := by
  have hnn : ∀ p : ℕ, 0 ≤ (1 : ℝ) / (p : ℝ) :=
    fun p => div_nonneg zero_le_one (by positivity)
  have hsub := b349_PS_subset_insert a b N
  have h1 : (∑ p ∈ Wu41.PS N ((N : ℝ) ^ a) ((N : ℝ) ^ b), (1 : ℝ) / (p : ℝ)) ≤
      ∑ p ∈ insert ⌊(N : ℝ) ^ a⌋₊
        ((Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter Nat.Prime), (1 : ℝ) / (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hnn p)
  have h2 : (∑ p ∈ insert ⌊(N : ℝ) ^ a⌋₊
        ((Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter Nat.Prime), (1 : ℝ) / (p : ℝ)) ≤
      (∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
        + ((⌊(N : ℝ) ^ a⌋₊ : ℕ) : ℝ)⁻¹ := by
    by_cases hq : ⌊(N : ℝ) ^ a⌋₊ ∈ (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter Nat.Prime
    · rw [Finset.insert_eq_of_mem hq]
      have hpos : (0 : ℝ) ≤ ((⌊(N : ℝ) ^ a⌋₊ : ℕ) : ℝ)⁻¹ := by positivity
      linarith
    · rw [Finset.sum_insert hq]
      simp only [one_div]
      linarith
  linarith

/-- Lower comparison of the floored band with `PS`. -/
theorem b349_block_le_PS (a b : ℝ) (N : ℕ) :
    (∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      (∑ p ∈ Wu41.PS N ((N : ℝ) ^ a) ((N : ℝ) ^ b), (1 : ℝ) / (p : ℝ))
        + ((⌊(N : ℝ) ^ b⌋₊ : ℕ) : ℝ)⁻¹
        + ∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter
            (fun p => Nat.Prime p ∧ p ∣ N), (1 : ℝ) / (p : ℝ) := by
  have hnn : ∀ p : ℕ, 0 ≤ (1 : ℝ) / (p : ℝ) :=
    fun p => div_nonneg zero_le_one (by positivity)
  have hsub := b349_block_subset_insert a b (N := N)
  have h1 : (∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ)) ≤
      ∑ p ∈ insert ⌊(N : ℝ) ^ b⌋₊ (Wu41.PS N ((N : ℝ) ^ a) ((N : ℝ) ^ b) ∪
        (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter (fun p => Nat.Prime p ∧ p ∣ N)),
        (1 : ℝ) / (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hnn p)
  have h2 : (∑ p ∈ insert ⌊(N : ℝ) ^ b⌋₊ (Wu41.PS N ((N : ℝ) ^ a) ((N : ℝ) ^ b) ∪
        (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter (fun p => Nat.Prime p ∧ p ∣ N)),
        (1 : ℝ) / (p : ℝ)) ≤
      (∑ p ∈ Wu41.PS N ((N : ℝ) ^ a) ((N : ℝ) ^ b) ∪
        (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter (fun p => Nat.Prime p ∧ p ∣ N),
        (1 : ℝ) / (p : ℝ)) + ((⌊(N : ℝ) ^ b⌋₊ : ℕ) : ℝ)⁻¹ := by
    by_cases hq : ⌊(N : ℝ) ^ b⌋₊ ∈ Wu41.PS N ((N : ℝ) ^ a) ((N : ℝ) ^ b) ∪
        (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter (fun p => Nat.Prime p ∧ p ∣ N)
    · rw [Finset.insert_eq_of_mem hq]
      have hpos : (0 : ℝ) ≤ ((⌊(N : ℝ) ^ b⌋₊ : ℕ) : ℝ)⁻¹ := by positivity
      linarith
    · rw [Finset.sum_insert hq]
      simp only [one_div]
      linarith
  have h3 : (∑ p ∈ Wu41.PS N ((N : ℝ) ^ a) ((N : ℝ) ^ b) ∪
        (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter (fun p => Nat.Prime p ∧ p ∣ N),
        (1 : ℝ) / (p : ℝ)) =
      (∑ p ∈ Wu41.PS N ((N : ℝ) ^ a) ((N : ℝ) ^ b), (1 : ℝ) / (p : ℝ))
        + ∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter
            (fun p => Nat.Prime p ∧ p ∣ N), (1 : ℝ) / (p : ℝ) :=
    Finset.sum_union (b349_PS_disjoint a b N)
  linarith


/-! ### Vanishing negative powers and the non-coprime band -/

theorem b349_nat_rpow_neg {s : ℝ} (hs : 0 < s) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (-s)) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => (x ^ s)⁻¹) atTop (𝓝 0) :=
    (tendsto_rpow_atTop hs).inv_tendsto_atTop
  refine (h.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards with N
  exact (Real.rpow_neg (Nat.cast_nonneg N) s).symm

/-- Primes of the floored band that divide `N` carry vanishing mass. -/
theorem b349_violators_tendsto {a b : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => ∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter
        (fun p => Nat.Prime p ∧ p ∣ N), (1 : ℝ) / (p : ℝ)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hbound : Tendsto (fun N : ℕ => ((N : ℝ) ^ (-a)) * (1 / a)) atTop (𝓝 0) := by
    simpa using (b349_nat_rpow_neg ha).mul_const (1 / a)
  apply squeeze_zero' (Eventually.of_forall fun N => abs_nonneg _) _ hbound
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hle := b349_violator_mass_le (a := a) ha hN
    (y := ⌊(N : ℝ) ^ a⌋₊)
    (S := (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter (fun p => Nat.Prime p ∧ p ∣ N))
    (Nat.lt_floor_add_one ((N : ℝ) ^ a)).le
    (fun p hp => by
      obtain ⟨hIoc, hpp, hpdvd⟩ := Finset.mem_filter.mp hp
      exact ⟨hpp, hpdvd, (Finset.mem_Ioc.mp hIoc).1⟩)
  have hnn : 0 ≤ ∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter
      (fun p => Nat.Prime p ∧ p ∣ N), (1 : ℝ) / (p : ℝ) :=
    Finset.sum_nonneg (fun p _ => div_nonneg zero_le_one (by positivity))
  rw [abs_of_nonneg hnn]
  calc _ ≤ (1 / a) * (N : ℝ) ^ (-a) := hle
    _ = (N : ℝ) ^ (-a) * (1 / a) := by ring

/-! ### The band mass for `Wu41.PS` -/

/-- The reciprocal prime mass of `Wu41.PS N (N^a) (N^b)` tends to `log (b / a)`. -/
theorem b349_ps_mass_tendsto {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hab : a ≤ b) :
    Tendsto (fun N : ℕ => ∑ p ∈ Wu41.PS N ((N : ℝ) ^ a) ((N : ℝ) ^ b),
        (1 : ℝ) / (p : ℝ)) atTop (𝓝 (log (b / a))) := by
  have hb : 0 < b := ha.trans_le hab
  have hblk := b349_floor_band_mass_tendsto ha hab
  have hqa := b349_floor_inv_tendsto (a := a) ha
  have hqb := b349_floor_inv_tendsto (a := b) hb
  have hv := b349_violators_tendsto (a := a) (b := b) ha
  have hd : Tendsto (fun N : ℕ =>
      (∑ p ∈ Wu41.PS N ((N : ℝ) ^ a) ((N : ℝ) ^ b), (1 : ℝ) / (p : ℝ)) -
        (∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter Nat.Prime,
          (1 : ℝ) / (p : ℝ))) atTop (𝓝 0) := by
    have hbound : Tendsto (fun N : ℕ =>
        ((⌊(N : ℝ) ^ a⌋₊ : ℕ) : ℝ)⁻¹ + ((⌊(N : ℝ) ^ b⌋₊ : ℕ) : ℝ)⁻¹ +
          ∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter
            (fun p => Nat.Prime p ∧ p ∣ N), (1 : ℝ) / (p : ℝ)) atTop (𝓝 0) := by
      have h := (hqa.add hqb).add hv
      simpa using h
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun N => abs_nonneg _) ?_ hbound
    filter_upwards with N
    simp only [Function.comp_apply]
    have hA := b349_PS_le_block a b N
    have hB := b349_block_le_PS a b N
    rw [abs_sub_le_iff]
    have hb1 : 0 ≤ ((⌊(N : ℝ) ^ b⌋₊ : ℕ) : ℝ)⁻¹ := by positivity
    have hb2 : 0 ≤ ((⌊(N : ℝ) ^ a⌋₊ : ℕ) : ℝ)⁻¹ := by positivity
    have hv0 : 0 ≤ ∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter
        (fun p => Nat.Prime p ∧ p ∣ N), (1 : ℝ) / (p : ℝ) :=
      Finset.sum_nonneg (fun p _ => div_nonneg zero_le_one (by positivity))
    constructor <;> linarith
  have h := hd.add hblk
  simpa only [sub_add_cancel, zero_add] using h

/-! ### The weighted band sum -/

/-- The band splits along any monotone partition of the exponent interval. -/
theorem b349_band_split {σ : ℝ} (N : ℕ) (hN : 1 ≤ N) {a : ℕ → ℝ} {m : ℕ} (hm1 : 1 ≤ m)
    (h0 : a 0 = kappa1) (hmm : a m = σ) (hmono : Monotone a) :
    Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ) =
      (Finset.range m).biUnion
        (fun j => Wu41.PS N ((N : ℝ) ^ a j) ((N : ℝ) ^ a (j + 1))) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  ext p
  rw [Finset.mem_biUnion]
  constructor
  · intro hp
    obtain ⟨hpp, hpa, hpb, hc⟩ := Wu41.mem_PS.mp hp
    have hwit : (p : ℝ) < (N : ℝ) ^ a (m - 1 + 1) := by
      rw [show m - 1 + 1 = m from by omega, hmm]
      exact hpb
    have hex : ∃ j, (p : ℝ) < (N : ℝ) ^ a (j + 1) := ⟨m - 1, hwit⟩
    have hle : Nat.find hex ≤ m - 1 := Nat.find_min' hex hwit
    refine ⟨Nat.find hex, ?_, ?_⟩
    · rw [Finset.mem_range]
      omega
    · have hspec := Nat.find_spec hex
      have hge : (N : ℝ) ^ a (Nat.find hex) ≤ (p : ℝ) := by
        rcases Nat.eq_zero_or_pos (Nat.find hex) with hz | hpos
        · rw [hz, h0]; exact hpa
        · obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := ⟨Nat.find hex - 1, by omega⟩
          have hmin : ¬ ((p : ℝ) < (N : ℝ) ^ a (i + 1)) := Nat.find_min hex (by omega)
          rw [hi]
          exact not_lt.mp hmin
      exact Wu41.mem_PS.mpr ⟨hpp, hge, hspec, hc⟩
  · rintro ⟨j, hj, hpj⟩
    have hjm : j < m := Finset.mem_range.mp hj
    obtain ⟨hpp, hpa, hpb, hc⟩ := Wu41.mem_PS.mp hpj
    refine Wu41.mem_PS.mpr ⟨hpp, ?_, ?_, hc⟩
    · calc (N : ℝ) ^ kappa1 = (N : ℝ) ^ a 0 := by rw [h0]
        _ ≤ (N : ℝ) ^ a j := rpow_le_rpow_of_exponent_le hN1 (hmono (Nat.zero_le j))
        _ ≤ (p : ℝ) := hpa
    · calc (p : ℝ) < (N : ℝ) ^ a (j + 1) := hpb
        _ ≤ (N : ℝ) ^ a m := rpow_le_rpow_of_exponent_le hN1 (hmono (by omega))
        _ = (N : ℝ) ^ σ := by rw [hmm]

/-- Continuous weights on the ordinary band have the expected logarithmic integral. -/
theorem b349_band_sum_tendsto {σ : ℝ} (hκσ : kappa1 < σ) (hσ1 : σ ≤ 1)
    (Ψ : ℝ → ℝ) (hΨ : ContinuousOn Ψ (Set.Icc kappa1 σ)) :
    Tendsto (fun N : ℕ => ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
        Ψ (log (p : ℝ) / log N) / (p : ℝ)) atTop
      (𝓝 (∫ t in kappa1..σ, Ψ t / t)) := by
  have hκ1 : 0 < kappa1 := by norm_num [kappa1]
  have hκ1lt : kappa1 < 1 := by norm_num [kappa1]
  have hκ1σ : kappa1 ≤ σ := hκσ.le
  have hLpos : 0 < log (σ / kappa1) := by
    apply Real.log_pos
    rw [lt_div_iff₀ hκ1]
    linarith
  have hmasslim := b349_ps_mass_tendsto (a := kappa1) (b := σ) hκ1 hκ1lt hκ1σ
  have hmassb : ∀ᶠ N : ℕ in atTop,
      (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ), (1 : ℝ) / (p : ℝ)) ≤
        log (σ / kappa1) + 1 :=
    hmasslim.eventually (eventually_le_nhds (by linarith))
  rw [Metric.tendsto_nhds]
  intro ε hε
  classical
  set e : ℝ := ε / (4 * (log (σ / kappa1) + 2)) with he
  have hepos : 0 < e := by
    rw [he]
    exact div_pos hε (by linarith)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hΨ) e hepos
  obtain ⟨m, hmδ⟩ := exists_nat_gt ((σ - kappa1) / δ)
  have hσδ : 0 < (σ - kappa1) / δ := div_pos (by linarith) hδpos
  have hmpos : (0 : ℝ) < (m : ℝ) := lt_trans hσδ hmδ
  have hm1 : 1 ≤ m := by exact_mod_cast (show 0 < m by exact_mod_cast hmpos)
  have hmesh : (σ - kappa1) / m ≤ δ := by
    rw [div_le_iff₀ hmpos]
    rw [div_lt_iff₀ hδpos] at hmδ
    linarith
  set hh : ℝ := (σ - kappa1) / m with hhh
  have hhpos : 0 < hh := by rw [hhh]; exact div_pos (by linarith) hmpos
  set a : ℕ → ℝ := fun j => kappa1 + (j : ℝ) * hh with haa
  have ha0 : a 0 = kappa1 := by simp only [a]; norm_num
  have ham : a m = σ := by
    simp only [a, hhh]
    field_simp
    ring
  have hmono : Monotone a := by
    intro i j hij
    simp only [a]
    have h1 : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    nlinarith [hhpos]
  have hdelta : ∀ j, a (j + 1) - a j = hh := by
    intro j; simp only [a]; push_cast; ring
  have hale : ∀ j, a j ≤ a (j + 1) := fun j => hmono (Nat.le_succ j)
  have hmem : ∀ j ≤ m, a j ∈ Set.Icc kappa1 σ := by
    intro j hj
    exact ⟨by rw [← ha0]; exact hmono (Nat.zero_le j),
      by rw [← ham]; exact hmono hj⟩
  have hcont : ContinuousOn (fun t : ℝ => Ψ t / t) (Set.Icc kappa1 σ) := by
    refine hΨ.div continuousOn_id ?_
    intro t ht
    exact ne_of_gt (lt_of_lt_of_le hκ1 ht.1)
  have hint : ∀ j < m, IntervalIntegrable (fun t : ℝ => Ψ t / t) MeasureTheory.volume (a j) (a (j + 1)) := by
    intro j hj
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (hale j)]
    refine hcont.mono ?_
    intro t ht
    exact ⟨le_trans (hmem j (by omega)).1 ht.1,
      le_trans ht.2 (hmem (j + 1) (by omega)).2⟩
  have hconstint : ∀ j < m, (∫ t in (a j)..(a (j + 1)), Ψ (a j) / t)
      = Ψ (a j) * (log (a (j + 1)) - log (a j)) := by
    intro j hj
    have hjpos : 0 < a j := lt_of_lt_of_le hκ1 (hmem j (by omega)).1
    have hj1pos : 0 < a (j + 1) := lt_of_lt_of_le hκ1 (hmem (j + 1) (by omega)).1
    have h1 : (∫ t in (a j)..(a (j + 1)), Ψ (a j) / t)
        = Ψ (a j) * ∫ t in (a j)..(a (j + 1)), 1 / t := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      show Ψ (a j) / t = Ψ (a j) * (1 / t)
      rw [mul_one_div]
    rw [h1, _root_.integral_one_div_of_pos hjpos hj1pos,
      Real.log_div (ne_of_gt hj1pos) (ne_of_gt hjpos)]
  have hit : ∀ j < m, IntervalIntegrable (fun t : ℝ => Ψ (a j) / t) MeasureTheory.volume (a j) (a (j + 1)) := by
    intro j hj
    have hjpos : 0 < a j := lt_of_lt_of_le hκ1 (hmem j (by omega)).1
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (hale j)]
    refine continuousOn_const.div continuousOn_id ?_
    intro t ht
    exact ne_of_gt (lt_of_lt_of_le hjpos ht.1)
  have hpiece : ∀ j < m, |(∫ t in (a j)..(a (j + 1)), Ψ t / t) -
      Ψ (a j) * log (a (j + 1) / a j)| ≤ e * log (a (j + 1) / a j) := by
    intro j hj
    have hjpos : 0 < a j := lt_of_lt_of_le hκ1 (hmem j (by omega)).1
    have hj1pos : 0 < a (j + 1) := lt_of_lt_of_le hκ1 (hmem (j + 1) (by omega)).1
    have hAle : a j ≤ a (j + 1) := hale j
    have hdiff : (∫ t in (a j)..(a (j + 1)), Ψ t / t) - Ψ (a j) * log (a (j + 1) / a j)
        = ∫ t in (a j)..(a (j + 1)), (Ψ t - Ψ (a j)) / t := by
      rw [Real.log_div (ne_of_gt hj1pos) (ne_of_gt hjpos), ← hconstint j hj,
        ← intervalIntegral.integral_sub (hint j hj) (hit j hj)]
      apply intervalIntegral.integral_congr
      intro t ht
      show Ψ t / t - Ψ (a j) / t = (Ψ t - Ψ (a j)) / t
      rw [sub_div]
    have hcont1 : IntervalIntegrable (fun t : ℝ => |(Ψ t - Ψ (a j)) / t|) MeasureTheory.volume
        (a j) (a (j + 1)) := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hAle]
      have hc : ContinuousOn (fun t : ℝ => (Ψ t - Ψ (a j)) / t) (Set.Icc kappa1 σ) := by
        refine (hΨ.sub continuousOn_const).div continuousOn_id ?_
        intro t ht
        exact ne_of_gt (lt_of_lt_of_le hκ1 ht.1)
      refine hc.abs.mono ?_
      intro t ht
      exact ⟨le_trans (hmem j (by omega)).1 ht.1,
        le_trans ht.2 (hmem (j + 1) (by omega)).2⟩
    have hcont2 : IntervalIntegrable (fun t : ℝ => e / t) MeasureTheory.volume (a j) (a (j + 1)) := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hAle]
      refine continuousOn_const.div continuousOn_id ?_
      intro t ht
      exact ne_of_gt (lt_of_lt_of_le hjpos ht.1)
    have heconst : (∫ t in (a j)..(a (j + 1)), e / t) = e * log (a (j + 1) / a j) := by
      have h1 : (∫ t in (a j)..(a (j + 1)), e / t)
          = e * ∫ t in (a j)..(a (j + 1)), 1 / t := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro t ht
        show e / t = e * (1 / t)
        rw [mul_one_div]
      rw [h1, _root_.integral_one_div_of_pos hjpos hj1pos,
        Real.log_div (ne_of_gt hj1pos) (ne_of_gt hjpos)]
    rw [hdiff]
    calc |∫ t in (a j)..(a (j + 1)), (Ψ t - Ψ (a j)) / t|
        ≤ ∫ t in (a j)..(a (j + 1)), |(Ψ t - Ψ (a j)) / t| :=
          intervalIntegral.abs_integral_le_integral_abs hAle
      _ ≤ ∫ t in (a j)..(a (j + 1)), e / t := by
          apply intervalIntegral.integral_mono_on hAle hcont1 hcont2
          intro t ht
          have htpos : 0 < t := lt_of_lt_of_le hjpos ht.1
          have hd : |Ψ t - Ψ (a j)| ≤ e := by
            have hdt : dist t (a j) ≤ δ := by
              rw [Real.dist_eq]
              have h1 : |t - a j| = t - a j := abs_of_nonneg (by linarith [ht.1])
              rw [h1]
              have h2 : t - a j ≤ a (j + 1) - a j := by linarith [ht.2]
              rw [hdelta j] at h2
              exact le_trans h2 hmesh
            have hmemt : t ∈ Set.Icc kappa1 σ :=
              ⟨le_trans (hmem j (by omega)).1 ht.1,
                le_trans ht.2 (hmem (j + 1) (by omega)).2⟩
            have hres := hδ t hmemt (a j) (hmem j (by omega)) hdt
            rwa [Real.dist_eq] at hres
          rw [abs_div, abs_of_pos htpos]
          exact div_le_div_of_nonneg_right hd (le_of_lt htpos)
      _ = e * log (a (j + 1) / a j) := heconst
  have hsum : |(∫ t in kappa1..σ, Ψ t / t) -
      ∑ j ∈ Finset.range m, Ψ (a j) * log (a (j + 1) / a j)| ≤ e * log (σ / kappa1) := by
    have hpart : (∫ t in kappa1..σ, Ψ t / t) =
        ∑ j ∈ Finset.range m, ∫ t in (a j)..(a (j + 1)), Ψ t / t := by
      rw [← ha0, ← ham]
      exact (intervalIntegral.sum_integral_adjacent_intervals
        (fun j hj => hint j hj)).symm
    rw [hpart, ← Finset.sum_sub_distrib]
    refine le_trans (le_trans (Finset.abs_sum_le_sum_abs _ _)
      (Finset.sum_le_sum (fun j hj => hpiece j (Finset.mem_range.mp hj)))) ?_
    have h2 : (∑ j ∈ Finset.range m, e * log (a (j + 1) / a j)) = e * log (σ / kappa1) := by
      rw [← Finset.mul_sum]
      congr 1
      have hlog : ∀ j, log (a (j + 1) / a j) = log (a (j + 1)) - log (a j) := by
        intro j
        have hjpos : 0 < a j := by
          simp only [a]
          have h0 : (0 : ℝ) ≤ (j : ℝ) * hh := by positivity
          linarith
        have hj1pos : 0 < a (j + 1) := by
          simp only [a]
          push_cast
          have h0 : (0 : ℝ) ≤ ((j : ℝ) + 1) * hh := by positivity
          linarith
        exact Real.log_div (ne_of_gt hj1pos) (ne_of_gt hjpos)
      calc ∑ j ∈ Finset.range m, log (a (j + 1) / a j)
          = ∑ j ∈ Finset.range m, (log (a (j + 1)) - log (a j)) :=
            Finset.sum_congr rfl (fun j _ => hlog j)
        _ = log (a m) - log (a 0) := Finset.sum_range_sub (fun j => log (a j)) m
        _ = log (σ / kappa1) := by
            rw [ham, ha0]
            exact (Real.log_div (ne_of_gt (lt_trans hκ1 hκσ)) (ne_of_gt hκ1)).symm
    rw [h2]
  have hstep : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range m,
      Ψ (a j) * ∑ p ∈ Wu41.PS N ((N : ℝ) ^ a j) ((N : ℝ) ^ a (j + 1)), (1 : ℝ) / (p : ℝ))
      atTop (𝓝 (∑ j ∈ Finset.range m, Ψ (a j) * log (a (j + 1) / a j))) := by
    have key : ∀ j ∈ Finset.range m, Tendsto (fun N : ℕ => Ψ (a j) *
        ∑ p ∈ Wu41.PS N ((N : ℝ) ^ a j) ((N : ℝ) ^ a (j + 1)), (1 : ℝ) / (p : ℝ))
        atTop (𝓝 (Ψ (a j) * log (a (j + 1) / a j))) := by
      intro j hj
      have hj' : j < m := Finset.mem_range.mp hj
      have hajj : 0 < a j := lt_of_lt_of_le hκ1 (hmem j (by omega)).1
      have hajlt : a j < 1 := by
        have h2 : a j < a m := by
          simp only [a]
          have h3 : (j : ℝ) < (m : ℝ) := by exact_mod_cast hj'
          nlinarith [hhpos]
        rw [ham] at h2
        linarith
      exact (b349_ps_mass_tendsto hajj hajlt (hale j)).const_mul (Ψ (a j))
    exact tendsto_finsetSum _ key
  have hband : ∀ᶠ N : ℕ in atTop,
      |(∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
          Ψ (log (p : ℝ) / log N) / (p : ℝ)) -
        (∑ j ∈ Finset.range m, Ψ (a j) *
          ∑ p ∈ Wu41.PS N ((N : ℝ) ^ a j) ((N : ℝ) ^ a (j + 1)), (1 : ℝ) / (p : ℝ))|
      ≤ e * (log (σ / kappa1) + 1) := by
    filter_upwards [hmassb, eventually_ge_atTop (2 : ℕ)] with N hNm hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlogN : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
    have hsplit := b349_band_split (σ := σ) N (by omega) hm1 ha0 ham hmono
    have hdisj : ∀ x ∈ Finset.range m, ∀ y ∈ Finset.range m, x ≠ y →
        Disjoint (Wu41.PS N ((N : ℝ) ^ a x) ((N : ℝ) ^ a (x + 1)))
          (Wu41.PS N ((N : ℝ) ^ a y) ((N : ℝ) ^ a (y + 1))) := by
      intro x hx y hy hne
      rw [Finset.disjoint_left]
      intro p hp hp'
      have hp1 : (p : ℝ) < (N : ℝ) ^ a (x + 1) := (Wu41.mem_PS.mp hp).2.2.1
      have hp1' : (p : ℝ) < (N : ℝ) ^ a (y + 1) := (Wu41.mem_PS.mp hp').2.2.1
      have hp2 : (N : ℝ) ^ a y ≤ (p : ℝ) := (Wu41.mem_PS.mp hp').2.1
      have hp2' : (N : ℝ) ^ a x ≤ (p : ℝ) := (Wu41.mem_PS.mp hp).2.1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (N : ℝ) ^ a (x + 1) ≤ (N : ℝ) ^ a y :=
          rpow_le_rpow_of_exponent_le hN1 (hmono (by omega))
        linarith
      · have hle : (N : ℝ) ^ a (y + 1) ≤ (N : ℝ) ^ a x :=
          rpow_le_rpow_of_exponent_le hN1 (hmono (by omega))
        linarith
    have hsum_split : (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
        Ψ (log (p : ℝ) / log N) / (p : ℝ))
        = ∑ j ∈ Finset.range m, ∑ p ∈ Wu41.PS N ((N : ℝ) ^ a j) ((N : ℝ) ^ a (j + 1)),
            Ψ (log (p : ℝ) / log N) / (p : ℝ) := by
      rw [hsplit, Finset.sum_biUnion hdisj]
    rw [hsum_split, ← Finset.sum_sub_distrib]
    have h1 : (∑ j ∈ Finset.range m,
        |(∑ p ∈ Wu41.PS N ((N : ℝ) ^ a j) ((N : ℝ) ^ a (j + 1)),
            Ψ (log (p : ℝ) / log N) / (p : ℝ)) -
          Ψ (a j) * ∑ p ∈ Wu41.PS N ((N : ℝ) ^ a j) ((N : ℝ) ^ a (j + 1)),
            (1 : ℝ) / (p : ℝ)|) ≤
        ∑ j ∈ Finset.range m, e * ∑ p ∈ Wu41.PS N ((N : ℝ) ^ a j) ((N : ℝ) ^ a (j + 1)),
            (1 : ℝ) / (p : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j < m := Finset.mem_range.mp hj
      have hajj : 0 < a j := lt_of_lt_of_le hκ1 (hmem j (by omega)).1
      have hEq : (∑ p ∈ Wu41.PS N ((N : ℝ) ^ a j) ((N : ℝ) ^ a (j + 1)),
            Ψ (log (p : ℝ) / log N) / (p : ℝ)) -
          Ψ (a j) * ∑ p ∈ Wu41.PS N ((N : ℝ) ^ a j) ((N : ℝ) ^ a (j + 1)),
            (1 : ℝ) / (p : ℝ)
          = ∑ p ∈ Wu41.PS N ((N : ℝ) ^ a j) ((N : ℝ) ^ a (j + 1)),
              (Ψ (log (p : ℝ) / log N) - Ψ (a j)) / (p : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro p hp
        rw [mul_one_div, sub_div]
      rw [hEq]
      calc |∑ p ∈ Wu41.PS N ((N : ℝ) ^ a j) ((N : ℝ) ^ a (j + 1)),
            (Ψ (log (p : ℝ) / log N) - Ψ (a j)) / (p : ℝ)|
          ≤ ∑ p ∈ Wu41.PS N ((N : ℝ) ^ a j) ((N : ℝ) ^ a (j + 1)),
              |(Ψ (log (p : ℝ) / log N) - Ψ (a j)) / (p : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ Wu41.PS N ((N : ℝ) ^ a j) ((N : ℝ) ^ a (j + 1)), e / (p : ℝ) := by
            apply Finset.sum_le_sum
            intro p hp
            obtain ⟨hpp, hpge, hplt, -⟩ := Wu41.mem_PS.mp hp
            have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
            have hexp : (N : ℝ) ^ a j = Real.exp ((a j) * log (N : ℝ)) := by
              rw [Real.rpow_def_of_pos hNpos]; ring_nf
            have hexp1 : (N : ℝ) ^ a (j + 1) = Real.exp ((a (j + 1)) * log (N : ℝ)) := by
              rw [Real.rpow_def_of_pos hNpos]; ring_nf
            have hlow : (a j) * log (N : ℝ) ≤ log (p : ℝ) := by
              rw [hexp] at hpge
              have h := Real.log_le_log (Real.exp_pos _) hpge
              rwa [Real.log_exp] at h
            have hhigh : log (p : ℝ) < (a (j + 1)) * log (N : ℝ) := by
              rw [hexp1] at hplt
              have h := Real.log_lt_log hppos hplt
              rwa [Real.log_exp] at h
            have htpl : a j ≤ log (p : ℝ) / log (N : ℝ) := by
              rw [le_div_iff₀ hlogN]; linarith
            have htpr : log (p : ℝ) / log (N : ℝ) ≤ a (j + 1) := by
              rw [div_le_iff₀ hlogN]; linarith
            have hmemt : log (p : ℝ) / log (N : ℝ) ∈ Set.Icc kappa1 σ :=
              ⟨le_trans (hmem j (by omega)).1 htpl,
                le_trans htpr (hmem (j + 1) (by omega)).2⟩
            have hdt : dist (log (p : ℝ) / log (N : ℝ)) (a j) ≤ δ := by
              rw [Real.dist_eq]
              have h1 : |log (p : ℝ) / log (N : ℝ) - a j| =
                  log (p : ℝ) / log (N : ℝ) - a j := abs_of_nonneg (by linarith)
              rw [h1]
              have h2 : log (p : ℝ) / log (N : ℝ) - a j ≤ a (j + 1) - a j := by linarith
              rw [hdelta j] at h2
              exact le_trans h2 hmesh
            have hres : |Ψ (log (p : ℝ) / log (N : ℝ)) - Ψ (a j)| ≤ e := by
              have h := hδ _ hmemt (a j) (hmem j (by omega)) hdt
              rwa [Real.dist_eq] at h
            rw [abs_div, abs_of_pos hppos]
            exact div_le_div_of_nonneg_right hres (le_of_lt hppos)
        _ = e * ∑ p ∈ Wu41.PS N ((N : ℝ) ^ a j) ((N : ℝ) ^ a (j + 1)),
            (1 : ℝ) / (p : ℝ) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro p hp
            rw [mul_one_div]
    refine le_trans (le_trans (Finset.abs_sum_le_sum_abs _ _) h1) ?_
    calc (∑ j ∈ Finset.range m, e *
          ∑ p ∈ Wu41.PS N ((N : ℝ) ^ a j) ((N : ℝ) ^ a (j + 1)), (1 : ℝ) / (p : ℝ))
        = e * ∑ j ∈ Finset.range m,
            ∑ p ∈ Wu41.PS N ((N : ℝ) ^ a j) ((N : ℝ) ^ a (j + 1)), (1 : ℝ) / (p : ℝ) := by
          rw [Finset.mul_sum]
      _ = e * ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ), (1 : ℝ) / (p : ℝ) := by
          rw [hsplit, Finset.sum_biUnion hdisj]
      _ ≤ e * (log (σ / kappa1) + 1) :=
          mul_le_mul_of_nonneg_left hNm (le_of_lt hepos)
  have hstepclose : ∀ᶠ N : ℕ in atTop,
      |(∑ j ∈ Finset.range m, Ψ (a j) *
          ∑ p ∈ Wu41.PS N ((N : ℝ) ^ a j) ((N : ℝ) ^ a (j + 1)), (1 : ℝ) / (p : ℝ)) -
        ∑ j ∈ Finset.range m, Ψ (a j) * log (a (j + 1) / a j)| ≤ e := by
    have h := Metric.tendsto_nhds.mp hstep e hepos
    filter_upwards [h] with N hN
    rw [Real.dist_eq] at hN
    exact le_of_lt hN
  filter_upwards [hband, hstepclose] with N hb hs
  set X : ℝ := ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
    Ψ (log (p : ℝ) / log N) / (p : ℝ) with hX
  set Y : ℝ := ∑ j ∈ Finset.range m, Ψ (a j) *
    ∑ p ∈ Wu41.PS N ((N : ℝ) ^ a j) ((N : ℝ) ^ a (j + 1)), (1 : ℝ) / (p : ℝ) with hY
  set W : ℝ := ∑ j ∈ Finset.range m, Ψ (a j) * log (a (j + 1) / a j) with hW
  set Z : ℝ := ∫ t in kappa1..σ, Ψ t / t with hZ
  have hb' : |X - Y| ≤ e * (log (σ / kappa1) + 1) := by rw [hX, hY]; exact hb
  have hs' : |Y - W| ≤ e := by rw [hY, hW]; exact hs
  have hsum' : |W - Z| ≤ e * log (σ / kappa1) := by
    rw [hW, hZ, abs_sub_comm]
    exact hsum
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (b := e * (log (σ / kappa1) + 1) + e + e * log (σ / kappa1)) ?_ ?_
  · have htri : |X - Z| ≤ |X - Y| + |Y - W| + |W - Z| := by
      have h1 : X - Z = (X - Y) + (Y - W) + (W - Z) := by ring
      rw [h1]
      linarith [abs_add_le ((X - Y) + (Y - W)) (W - Z), abs_add_le (X - Y) (Y - W)]
    linarith
  · have hXe : e * (log (σ / kappa1) + 1) + e + e * log (σ / kappa1)
        = e * (2 * log (σ / kappa1) + 2) := by ring
    rw [hXe, he]
    have h4 : 0 < 4 * (log (σ / kappa1) + 2) := by linarith
    have hId : ε / (4 * (log (σ / kappa1) + 2)) * (2 * log (σ / kappa1) + 2)
        = ε * (2 * log (σ / kappa1) + 2) / (4 * (log (σ / kappa1) + 2)) := by ring
    rw [hId]
    rw [div_lt_iff₀ h4]
    nlinarith

end LeanLab.ChenDoubleSieve.Task349

#print axioms LeanLab.ChenDoubleSieve.Task349.b349_floor_band_mass_tendsto
#print axioms LeanLab.ChenDoubleSieve.Task349.b349_ps_mass_tendsto
#print axioms LeanLab.ChenDoubleSieve.Task349.b349_band_split
#print axioms LeanLab.ChenDoubleSieve.Task349.b349_band_sum_tendsto

namespace LeanLab.ChenDoubleSieve.Task349
open Task275 Task348
open Wu04Functional (IsLinearSieve IsBuchstab)

/-! ## Pass 2026-11-15T2150Z — the fixed sifting level

The two OPEN leaves are `basic_finite_upper` (needs a linear sieve upper bound, absent from
Mathlib and from this file's closure) and `basic_main_tendsto` (a single statement over
`i ∈ {1,2,3}`).  This pass works on `basic_main_tendsto`, coordinate by coordinate.
`basicMain` at `i ≠ 1` has the sifting level `N ^ kappa1` independent of `p`, so the local
density factors out of the prime sum and `Task348.scaledDensity_tendsto` (proved,
sorry-free, in this file's closure) supplies its limit.
-/

/-- Every coordinate but the first sifts to the fixed lower level. -/
theorem b349_basicSifting_ne_one (N p : ℕ) (i : Fin 12) (hi : i ≠ 1) :
    basicSifting N p i = (N : ℝ) ^ kappa1 := by
  simp only [basicSifting, if_neg hi]

/-- At the fixed level the local density is the module's `lowerDensity`. -/
theorem b349_localDensity_fixed (N : ℕ) :
    Task363.localDensity N ((N : ℝ) ^ kappa1) = Task348.lowerDensity N := rfl

/-- The normalized main term at a fixed sifting level is the scaled density times the
weighted prime sum. -/
theorem b349_basicMain_fixed_ratio (F : ℝ → ℝ) (B : ℝ) {N : ℕ} (hN : 2 ≤ N)
    {i : Fin 12} (hi : i ≠ 1) :
    basicMain F B N i / Θ N = Task348.scaledDensity N *
      ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i),
        F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) /
          log ((N : ℝ) ^ kappa1)) / ((p : ℝ) - 1) := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlog : 0 < log (N : ℝ) := Real.log_pos hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hCN : 0 < CN N := CN_pos N
  simp only [basicMain, basicSifting, if_neg hi, b349_localDensity_fixed]
  have hsum : (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i),
      Task348.lowerDensity N / ((p : ℝ) - 1) *
        F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) /
          log ((N : ℝ) ^ kappa1)))
      = Task348.lowerDensity N *
        ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i),
          F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) /
            log ((N : ℝ) ^ kappa1)) / ((p : ℝ) - 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [hsum, Θ, Task348.scaledDensity]
  field_simp

/-- The logarithmic sieve-level loss tends to zero. -/
theorem b349_loss_tendsto (B : ℝ) :
    Tendsto (fun N : ℕ => B * (log (log (N : ℝ)) / log (N : ℝ))) atTop (𝓝 0) := by
  have hsmall : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := (hsmall.comp hlog).const_mul B
  simpa using h

/-- The exact form of the `F` argument at a fixed sifting level. -/
theorem b349_arg_eq (B : ℝ) {N p : ℕ} (hN : 2 ≤ N) (hp : 0 < p) :
    log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) / log ((N : ℝ) ^ kappa1)
      = (1 / 2 - log (p : ℝ) / log (N : ℝ)) / kappa1 -
        B * (log (log (N : ℝ)) / log (N : ℝ)) / kappa1 := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlog : 0 < log (N : ℝ) := Real.log_pos hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hzp : (0 : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B :=
    div_pos (Real.rpow_pos_of_pos hNpos _) (Real.rpow_pos_of_pos hlog B)
  rw [log_div hzp.ne' hppos.ne', log_div (Real.rpow_pos_of_pos hNpos _).ne'
    (Real.rpow_pos_of_pos hlog B).ne', log_rpow hlog, log_rpow hNpos, log_rpow hNpos]
  field_simp
  ring

/-- The band restricts the logarithmic ratio to the sieve interval. -/
theorem b349_arg_ratio_bounds {N p : ℕ} {σ : ℝ} (hN : 2 ≤ N)
    (hp : p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ)) :
    kappa1 ≤ log (p : ℝ) / log (N : ℝ) ∧ log (p : ℝ) / log (N : ℝ) ≤ σ := by
  obtain ⟨hpp, hge, hlt, -⟩ := Wu41.mem_PS.mp hp
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlog : 0 < log (N : ℝ) := Real.log_pos hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
  have hlo : log ((N : ℝ) ^ kappa1) ≤ log (p : ℝ) :=
    Real.log_le_log (Real.rpow_pos_of_pos hNpos _) hge
  rw [log_rpow hNpos] at hlo
  have hhi : log (p : ℝ) ≤ log ((N : ℝ) ^ σ) := (Real.log_lt_log hppos hlt).le
  rw [log_rpow hNpos] at hhi
  constructor
  · rw [le_div_iff₀ hlog]; linarith
  · rw [div_le_iff₀ hlog]; linarith

/-- A function continuous on the positive axis is bounded on a compact positive interval. -/
theorem b349_bound_of_continuous {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (ha : 0 < a)
    (hF : ContinuousOn F (Set.Ioi 0)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Icc a b, |F x| ≤ M := by
  have hK : Set.Icc a b ⊆ Set.Ioi 0 := fun x hx => lt_of_lt_of_le ha hx.1
  have hc : ContinuousOn F (Set.Icc a b) := hF.mono hK
  obtain ⟨x, -, hx⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hc
  obtain ⟨y, -, hy⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab) hc
  refine ⟨max |F x| |F y|, by positivity, fun t ht => ?_⟩
  have h1 : F t ≤ F x := hx ht
  have h2 : F y ≤ F t := hy ht
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (F y), le_max_right |F x| |F y|]
  · linarith [le_abs_self (F x), le_max_left |F x| |F y|]

/-- Uniformly convergent weights converge in the band prime sum. -/
theorem b349_band_sum_uniform {σ : ℝ} (hκσ : kappa1 < σ) (hσ1 : σ ≤ 1)
    {Ψ : ℝ → ℝ} (hΨ : ContinuousOn Ψ (Set.Icc kappa1 σ))
    {Ψn : ℕ → ℝ → ℝ}
    (hconv : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ t ∈ Set.Icc kappa1 σ, |Ψn N t - Ψ t| ≤ ε) :
    Tendsto (fun N : ℕ => ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
        Ψn N (log (p : ℝ) / log N) / (p : ℝ)) atTop
      (𝓝 (∫ t in kappa1..σ, Ψ t / t)) := by
  classical
  have hκ1 : 0 < kappa1 := by norm_num [kappa1]
  have hL : 0 < log (σ / kappa1) := by
    apply Real.log_pos
    rw [lt_div_iff₀ hκ1]
    linarith
  have hCpos : 0 < log (σ / kappa1) + 2 := by linarith
  have hbase := b349_band_sum_tendsto hκσ hσ1 Ψ hΨ
  have hmass := b349_ps_mass_tendsto (a := kappa1) (b := σ) hκ1
    (by norm_num [kappa1]) hκσ.le
  have hmassb : ∀ᶠ N : ℕ in atTop,
      (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ), (1 : ℝ) / (p : ℝ)) ≤
        log (σ / kappa1) + 2 :=
    hmass.eventually (eventually_le_nhds (by linarith))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hepos : 0 < ε / (2 * (log (σ / kappa1) + 2)) := by positivity
  have hstep : ∀ᶠ N : ℕ in atTop,
      |(∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
            Ψn N (log (p : ℝ) / log N) / (p : ℝ)) -
          (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
            Ψ (log (p : ℝ) / log N) / (p : ℝ))| ≤ ε / 2 := by
    filter_upwards [hconv (ε / (2 * (log (σ / kappa1) + 2))) hepos, hmassb,
      eventually_ge_atTop 2] with N hun hm hN
    have hsub : (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
          Ψn N (log (p : ℝ) / log N) / (p : ℝ)) -
        (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
          Ψ (log (p : ℝ) / log N) / (p : ℝ))
        = ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
            (Ψn N (log (p : ℝ) / log N) - Ψ (log (p : ℝ) / log N)) / (p : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [hsub]
    have hb : ∀ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
        |(Ψn N (log (p : ℝ) / log N) - Ψ (log (p : ℝ) / log N)) / (p : ℝ)| ≤
          (ε / (2 * (log (σ / kappa1) + 2))) * (1 / (p : ℝ)) := by
      intro p hp
      have hpp := (Wu41.mem_PS.mp hp).1
      have hp2 : (0 : ℝ) < (p : ℝ) := by
        have := hpp.two_le
        exact_mod_cast (show 0 < p by omega)
      have ht := b349_arg_ratio_bounds (σ := σ) hN hp
      have hT := hun (log (p : ℝ) / log N) ⟨ht.1, ht.2⟩
      rw [abs_div, abs_of_pos hp2, div_le_iff₀ hp2]
      have hEq : ε / (2 * (log (σ / kappa1) + 2)) * (1 / (p : ℝ)) * (p : ℝ) =
          ε / (2 * (log (σ / kappa1) + 2)) := by
        field_simp
      rw [hEq]
      exact hT
    calc |∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
            (Ψn N (log (p : ℝ) / log N) - Ψ (log (p : ℝ) / log N)) / (p : ℝ)|
        ≤ ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
            |(Ψn N (log (p : ℝ) / log N) - Ψ (log (p : ℝ) / log N)) / (p : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
            (ε / (2 * (log (σ / kappa1) + 2))) * (1 / (p : ℝ)) := Finset.sum_le_sum hb
      _ = (ε / (2 * (log (σ / kappa1) + 2))) *
            ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ), (1 / (p : ℝ)) := by
          rw [Finset.mul_sum]
      _ ≤ (ε / (2 * (log (σ / kappa1) + 2))) * (log (σ / kappa1) + 2) := by
          apply mul_le_mul_of_nonneg_left hm
          positivity
      _ = ε / 2 := by
          field_simp
  have hb' : ∀ᶠ N : ℕ in atTop,
      dist (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
        Ψ (log (p : ℝ) / log N) / (p : ℝ)) (∫ t in kappa1..σ, Ψ t / t) < ε / 2 :=
    Metric.tendsto_nhds.mp hbase (ε / 2) (by linarith)
  filter_upwards [hstep, hb'] with N hs hb
  rw [Real.dist_eq] at hb ⊢
  have htri : |(∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
        Ψn N (log (p : ℝ) / log N) / (p : ℝ)) - (∫ t in kappa1..σ, Ψ t / t)| ≤
      |(∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
          Ψn N (log (p : ℝ) / log N) / (p : ℝ)) -
        (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
          Ψ (log (p : ℝ) / log N) / (p : ℝ))| +
      |(∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
          Ψ (log (p : ℝ) / log N) / (p : ℝ)) - (∫ t in kappa1..σ, Ψ t / t)| := by
    have hEq : (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
          Ψn N (log (p : ℝ) / log N) / (p : ℝ)) - (∫ t in kappa1..σ, Ψ t / t) =
        ((∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
            Ψn N (log (p : ℝ) / log N) / (p : ℝ)) -
          (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
            Ψ (log (p : ℝ) / log N) / (p : ℝ))) +
        ((∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
            Ψ (log (p : ℝ) / log N) / (p : ℝ)) - (∫ t in kappa1..σ, Ψ t / t)) := by ring
    rw [hEq]
    exact abs_add_le _ _
  linarith


/-- The unshifted `F` argument of `t` lies in the compact positive interval `K`. -/
theorem b349_unshift_mem {σ t : ℝ} (hκ : kappa1 < σ) (ht : t ∈ Set.Icc kappa1 σ) :
    (1 / 2 - t) / kappa1 ∈ Set.Icc ((1 / 2 - σ) / kappa1) ((1 / 2 - kappa1) / kappa1) := by
  have hκ1 : 0 < kappa1 := by norm_num [kappa1]
  constructor
  · have h1 : (1 / 2 - σ) / kappa1 ≤ (1 / 2 - t) / kappa1 :=
      div_le_div_of_nonneg_right (by linarith [ht.2]) hκ1.le
    linarith
  · have h2 : (1 / 2 - t) / kappa1 ≤ (1 / 2 - kappa1) / kappa1 :=
      div_le_div_of_nonneg_right (by linarith [ht.1]) hκ1.le
    linarith

/-- The level-shifted `F` argument of `t` lies in the compact positive interval `K`. -/
theorem b349_shift_mem {σ t c : ℝ} (hκ : kappa1 < σ) (ht : t ∈ Set.Icc kappa1 σ)
    (hc : |c| ≤ kappa1 / 2) :
    (1 / 2 - t) / kappa1 - c / kappa1 ∈
      Set.Icc ((1 / 2 - σ) / kappa1 - 1 / 2) ((1 / 2 - kappa1) / kappa1 + 1 / 2) := by
  obtain ⟨h1, h2⟩ := b349_unshift_mem hκ ht
  have hκ1 : 0 < kappa1 := by norm_num [kappa1]
  have h4 : -(1 / 2 : ℝ) ≤ c / kappa1 := by
    rw [le_div_iff₀ hκ1]
    linarith [neg_abs_le c]
  have h5 : c / kappa1 ≤ 1 / 2 := by
    rw [div_le_iff₀ hκ1]
    linarith [le_abs_self c]
  constructor <;> linarith

/-- The fixed-level weighted prime sum converges to its integral. -/
theorem b349_fixed_sum_tendsto {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Ioi 0)) (B : ℝ)
    (hB : 0 < B) {σ : ℝ} (hκσ : kappa1 < σ) (hσ : σ < 1 / 2 - 2 * kappa1) :
    Tendsto (fun N : ℕ => ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
        F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) /
          log ((N : ℝ) ^ kappa1)) / ((p : ℝ) - 1)) atTop
      (𝓝 (∫ t in kappa1..σ, F ((1 / 2 - t) / kappa1) / t)) := by
  classical
  have hκ1 : 0 < kappa1 := by norm_num [kappa1]
  have hσ1 : σ ≤ 1 := by
    have : (1 / 2 - 2 * kappa1 : ℝ) < 1 := by norm_num [kappa1]
    linarith
  have hKpos : 0 < (1 / 2 - σ) / kappa1 - 1 / 2 := by
    have h1 : (1 / 2 : ℝ) < (1 / 2 - σ) / kappa1 := by
      rw [lt_div_iff₀ hκ1]; linarith
    linarith
  have hKle : (1 / 2 - σ) / kappa1 - 1 / 2 ≤ (1 / 2 - kappa1) / kappa1 + 1 / 2 := by
    have h1 : (1 / 2 - σ) / kappa1 ≤ (1 / 2 - kappa1) / kappa1 :=
      div_le_div_of_nonneg_right (by linarith) hκ1.le
    linarith
  have hKsub : Set.Icc ((1 / 2 - σ) / kappa1 - 1 / 2) ((1 / 2 - kappa1) / kappa1 + 1 / 2) ⊆ Set.Ioi 0 :=
    fun x hx => lt_of_lt_of_le hKpos hx.1
  set Ψ : ℝ → ℝ := fun t => F ((1 / 2 - t) / kappa1) with hΨdef
  set Ψn : ℕ → ℝ → ℝ := fun N t =>
    F ((1 / 2 - t) / kappa1 - B * (log (log (N : ℝ)) / log (N : ℝ)) / kappa1) with hΨndef
  have hmaps : Set.MapsTo (fun t : ℝ => (1 / 2 - t) / kappa1) (Set.Icc kappa1 σ) (Set.Ioi 0) := by
    intro t ht
    show 0 < (1 / 2 - t) / kappa1
    have h := (b349_unshift_mem hκσ ht).1
    linarith
  have hΨcont : ContinuousOn Ψ (Set.Icc kappa1 σ) := by
    have hg : ContinuousOn (fun t : ℝ => (1 / 2 - t) / kappa1) (Set.Icc kappa1 σ) := by fun_prop
    exact hF.comp hg hmaps
  have hsmall : ∀ᶠ N : ℕ in atTop,
      |B * (log (log (N : ℝ)) / log (N : ℝ))| / kappa1 ≤ 1 / 2 := by
    have hlim : Tendsto (fun N : ℕ => |B * (log (log (N : ℝ)) / log (N : ℝ))| / kappa1)
        atTop (𝓝 0) := by
      have h := (b349_loss_tendsto B).abs.div_const kappa1
      simpa using h
    exact hlim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hconv : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ t ∈ Set.Icc kappa1 σ, |Ψn N t - Ψ t| ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff_le.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (hF.mono hKsub)) ε hε
    have hlim : Tendsto (fun N : ℕ => |B * (log (log (N : ℝ)) / log (N : ℝ))| / kappa1)
        atTop (𝓝 0) := by
      have h := (b349_loss_tendsto B).abs.div_const kappa1
      simpa using h
    have hc : ∀ᶠ N : ℕ in atTop,
        |B * (log (log (N : ℝ)) / log (N : ℝ))| / kappa1 ≤ min (δ / 2) (1 / 2) :=
      hlim.eventually (eventually_le_nhds (by positivity))
    filter_upwards [hc] with N hN
    intro t ht
    have hc1 : |B * (log (log (N : ℝ)) / log (N : ℝ))| ≤ kappa1 / 2 := by
      have h2 : |B * (log (log (N : ℝ)) / log (N : ℝ))| / kappa1 ≤ 1 / 2 :=
        le_trans hN (min_le_right _ _)
      rw [div_le_iff₀ hκ1] at h2
      linarith
    have hle : |B * (log (log (N : ℝ)) / log (N : ℝ))| / kappa1 ≤ δ := by
      have h2 : |B * (log (log (N : ℝ)) / log (N : ℝ))| / kappa1 ≤ δ / 2 :=
        le_trans hN (min_le_left _ _)
      linarith
    have hdist : dist ((1 / 2 - t) / kappa1 - B * (log (log (N : ℝ)) / log (N : ℝ)) / kappa1)
        ((1 / 2 - t) / kappa1) ≤ δ := by
      rw [Real.dist_eq]
      have h3 : ((1 / 2 - t) / kappa1 - B * (log (log (N : ℝ)) / log (N : ℝ)) / kappa1) -
          ((1 / 2 - t) / kappa1) = -(B * (log (log (N : ℝ)) / log (N : ℝ)) / kappa1) := by ring
      rw [h3, abs_neg, abs_div, abs_of_pos hκ1]
      exact hle
    have hmem : (1 / 2 - t) / kappa1 ∈
        Set.Icc ((1 / 2 - σ) / kappa1 - 1 / 2) ((1 / 2 - kappa1) / kappa1 + 1 / 2) := by
      obtain ⟨h1, h2⟩ := b349_unshift_mem hκσ ht
      exact ⟨by linarith, by linarith⟩
    have hmain := hδ _ (b349_shift_mem hκσ ht hc1) _ hmem hdist
    simpa only [Real.dist_eq, Ψ, Ψn] using hmain
  have hmain := b349_band_sum_uniform hκσ hσ1 hΨcont hconv
  obtain ⟨M, hM0, hM⟩ := b349_bound_of_continuous hKle hKpos hF
  have hmass := b349_ps_mass_tendsto (a := kappa1) (b := σ) hκ1
    (by norm_num [kappa1]) hκσ.le
  have hmassb : ∀ᶠ N : ℕ in atTop,
      (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ), (1 : ℝ) / (p : ℝ)) ≤
        log (σ / kappa1) + 2 :=
    hmass.eventually (eventually_le_nhds (by
      have hL : 0 < log (σ / kappa1) := by
        apply Real.log_pos; rw [lt_div_iff₀ hκ1]; linarith
      linarith))
  have hcorr : Tendsto (fun N : ℕ =>
      (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
          Ψn N (log (p : ℝ) / log N) / ((p : ℝ) - 1)) -
        (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
          Ψn N (log (p : ℝ) / log N) / (p : ℝ))) atTop (𝓝 0) := by
    have hbnd : ∀ᶠ N : ℕ in atTop,
        |(∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
            Ψn N (log (p : ℝ) / log N) / ((p : ℝ) - 1)) -
          (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
            Ψn N (log (p : ℝ) / log N) / (p : ℝ))|
          ≤ (M * (1 / ((N : ℝ) ^ kappa1 - 1))) * (log (σ / kappa1) + 2) := by
      filter_upwards [hmassb, hsmall, eventually_ge_atTop 2] with N hm hcs hN
      have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
      have hNrpow : 1 < (N : ℝ) ^ kappa1 := by
        calc (1 : ℝ) = (1 : ℝ) ^ kappa1 := (Real.one_rpow _).symm
          _ < (N : ℝ) ^ kappa1 := Real.rpow_lt_rpow (by norm_num) hN1 hκ1
      have hden : 0 < (N : ℝ) ^ kappa1 - 1 := by linarith
      have hcle : |B * (log (log (N : ℝ)) / log (N : ℝ))| ≤ kappa1 / 2 := by
        rw [div_le_iff₀ hκ1] at hcs
        linarith
      have hsub : (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
            Ψn N (log (p : ℝ) / log N) / ((p : ℝ) - 1)) -
          (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
            Ψn N (log (p : ℝ) / log N) / (p : ℝ))
          = ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
              Ψn N (log (p : ℝ) / log N) * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro p _
        field_simp
      rw [hsub]
      have hterm : ∀ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
          |Ψn N (log (p : ℝ) / log N) * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ))|
            ≤ (M * (1 / ((N : ℝ) ^ kappa1 - 1))) * (1 / (p : ℝ)) := by
        intro p hp
        obtain ⟨hpp, hge, hlt, -⟩ := Wu41.mem_PS.mp hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
        have hpne : (p : ℝ) ≠ 0 := by linarith
        have hpne' : (p : ℝ) - 1 ≠ 0 := by linarith
        have ht : log (p : ℝ) / log N ∈ Set.Icc kappa1 σ :=
          b349_arg_ratio_bounds (σ := σ) hN hp
        have hMb : |Ψn N (log (p : ℝ) / log N)| ≤ M := hM _ (b349_shift_mem hκσ ht hcle)
        have he : 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) = (1 / ((p : ℝ) - 1)) * (1 / (p : ℝ)) := by
          field_simp
          ring
        have hdiff : 0 ≤ 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) := by
          rw [he]
          exact mul_nonneg (div_nonneg zero_le_one (by linarith))
            (div_nonneg zero_le_one (by linarith))
        have hkey : 1 / ((p : ℝ) - 1) - 1 / (p : ℝ)
            ≤ (1 / ((N : ℝ) ^ kappa1 - 1)) * (1 / (p : ℝ)) := by
          rw [he]
          apply mul_le_mul_of_nonneg_right _ (div_nonneg zero_le_one (by linarith))
          exact one_div_le_one_div_of_le hden (by linarith)
        rw [abs_mul, abs_of_nonneg hdiff]
        calc |Ψn N (log (p : ℝ) / log N)| * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ))
            ≤ M * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) :=
              mul_le_mul_of_nonneg_right hMb hdiff
          _ ≤ M * ((1 / ((N : ℝ) ^ kappa1 - 1)) * (1 / (p : ℝ))) :=
              mul_le_mul_of_nonneg_left hkey hM0
          _ = (M * (1 / ((N : ℝ) ^ kappa1 - 1))) * (1 / (p : ℝ)) := by ring
      calc |∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
              Ψn N (log (p : ℝ) / log N) * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ))|
          ≤ ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
              |Ψn N (log (p : ℝ) / log N) * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
              (M * (1 / ((N : ℝ) ^ kappa1 - 1))) * (1 / (p : ℝ)) := Finset.sum_le_sum hterm
        _ = (M * (1 / ((N : ℝ) ^ kappa1 - 1))) *
              ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ), (1 / (p : ℝ)) := by
            rw [Finset.mul_sum]
        _ ≤ (M * (1 / ((N : ℝ) ^ kappa1 - 1))) * (log (σ / kappa1) + 2) := by
            apply mul_le_mul_of_nonneg_left hm
            have hpos : 0 < 1 / ((N : ℝ) ^ kappa1 - 1) := by positivity
            exact mul_nonneg hM0 hpos.le
    have hzero : Tendsto (fun N : ℕ =>
        (M * (1 / ((N : ℝ) ^ kappa1 - 1))) * (log (σ / kappa1) + 2)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ kappa1) atTop atTop :=
        (tendsto_rpow_atTop hκ1).comp tendsto_natCast_atTop_atTop
      have hsub : Tendsto (fun N : ℕ => (N : ℝ) ^ kappa1 - 1) atTop atTop :=
        tendsto_atTop_add_const_right _ (-1) hpow
      have hinv : Tendsto (fun N : ℕ => 1 / ((N : ℝ) ^ kappa1 - 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hsub
      have h2 : Tendsto (fun N : ℕ => (1 / ((N : ℝ) ^ kappa1 - 1)) * (log (σ / kappa1) + 2))
          atTop (𝓝 0) := by
        simpa using hinv.mul_const (log (σ / kappa1) + 2)
      have h3 := h2.const_mul M
      simpa [mul_comm, mul_left_comm, mul_assoc] using h3
    have hlow : ∀ᶠ N : ℕ in atTop,
        -((M * (1 / ((N : ℝ) ^ kappa1 - 1))) * (log (σ / kappa1) + 2)) ≤
          (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
              Ψn N (log (p : ℝ) / log N) / ((p : ℝ) - 1)) -
            (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
              Ψn N (log (p : ℝ) / log N) / (p : ℝ)) := by
      filter_upwards [hbnd] with N hN
      exact (abs_le.mp hN).1
    have hupp : ∀ᶠ N : ℕ in atTop,
        (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
            Ψn N (log (p : ℝ) / log N) / ((p : ℝ) - 1)) -
          (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
            Ψn N (log (p : ℝ) / log N) / (p : ℝ))
          ≤ (M * (1 / ((N : ℝ) ^ kappa1 - 1))) * (log (σ / kappa1) + 2) := by
      filter_upwards [hbnd] with N hN
      exact (abs_le.mp hN).2
    have hneg : Tendsto (fun N : ℕ =>
        -((M * (1 / ((N : ℝ) ^ kappa1 - 1))) * (log (σ / kappa1) + 2))) atTop (𝓝 0) := by
      simpa using hzero.neg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hzero hlow hupp
  have hsum : Tendsto (fun N : ℕ => ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
      Ψn N (log (p : ℝ) / log N) / ((p : ℝ) - 1)) atTop
      (𝓝 (∫ t in kappa1..σ, Ψ t / t)) := by
    have h := hmain.add hcorr
    simpa using h
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  apply Finset.sum_congr rfl
  intro p hp
  have hpp := (Wu41.mem_PS.mp hp).1
  simp only [hΨndef, b349_arg_eq B hN hpp.pos]

/-- The `t`-integral of the fixed level equals the paper's `u`-integral. -/
theorem b349_fixed_integral_subst (F : ℝ → ℝ) {σ : ℝ} :
    (∫ t in kappa1..σ, F ((1 / 2 - t) / kappa1) / t)
      = 2 * kappa1 * ∫ u in ((1 / 2 - σ) / kappa1)..((1 / 2 - kappa1) / kappa1),
          F u / (1 - 2 * kappa1 * u) := by
  have hκ1 : kappa1 ≠ 0 := by norm_num [kappa1]
  have hu0 : (-kappa1) * ((1 / 2 - σ) / kappa1) + 1 / 2 = σ := by
    field_simp
    ring
  have hu1 : (-kappa1) * ((1 / 2 - kappa1) / kappa1) + 1 / 2 = kappa1 := by
    field_simp
    ring
  have hsub := intervalIntegral.integral_comp_mul_add
    (f := fun t : ℝ => F ((1 / 2 - t) / kappa1) / t)
    (a := (1 / 2 - σ) / kappa1) (b := (1 / 2 - kappa1) / kappa1)
    (show (-kappa1) ≠ 0 by simpa using hκ1) (1 / 2)
  rw [hu0, hu1] at hsub
  have hcongr : (∫ x in (1 / 2 - σ) / kappa1..(1 / 2 - kappa1) / kappa1,
      (fun t : ℝ => F ((1 / 2 - t) / kappa1) / t) ((-kappa1) * x + 1 / 2))
      = ∫ x in (1 / 2 - σ) / kappa1..(1 / 2 - kappa1) / kappa1,
          2 * (F x / (1 - 2 * kappa1 * x)) := by
    apply intervalIntegral.integral_congr
    intro x _
    show F ((1 / 2 - ((-kappa1) * x + 1 / 2)) / kappa1) / ((-kappa1) * x + 1 / 2)
        = 2 * (F x / (1 - 2 * kappa1 * x))
    have h1 : (1 / 2 : ℝ) - ((-kappa1) * x + 1 / 2) = kappa1 * x := by ring
    have h2 : (-kappa1) * x + 1 / 2 = 1 / 2 - kappa1 * x := by ring
    rw [h1, h2, mul_div_cancel_left₀ x hκ1]
    field_simp
  rw [hcongr, intervalIntegral.integral_const_mul] at hsub
  have hsym : (∫ x in σ..kappa1, F ((1 / 2 - x) / kappa1) / x)
      = -(∫ x in kappa1..σ, F ((1 / 2 - x) / kappa1) / x) := by
    have h := intervalIntegral.integral_symm
      (μ := MeasureTheory.volume) (f := fun x : ℝ => F ((1 / 2 - x) / kappa1) / x) (a := kappa1) (b := σ)
    linarith [h]
  rw [hsym] at hsub
  have hsmul : (-kappa1)⁻¹ • (-(∫ x in kappa1..σ, F ((1 / 2 - x) / kappa1) / x))
      = (∫ x in kappa1..σ, F ((1 / 2 - x) / kappa1) / x) / kappa1 := by
    rw [smul_eq_mul]
    field_simp
  rw [hsmul] at hsub
  rw [eq_div_iff hκ1] at hsub
  rw [← hsub]
  ring

/-- The scaled density times the fixed-level prime sum has the paper's limit. -/
theorem b349_fixed_main_tendsto (F f ω : ℝ → ℝ) (h : IsLinearSieve F f) (B : ℝ)
    (hB : 0 < B) {σ : ℝ} (hκσ : kappa1 < σ) (hσ : σ < 1 / 2 - 2 * kappa1) :
    Tendsto (fun N : ℕ => Task348.scaledDensity N *
        ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
          F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) /
            log ((N : ℝ) ^ kappa1)) / ((p : ℝ) - 1)) Task348.evenAtTop
      (𝓝 ((4 / exp eulerMascheroniConstant) *
        ∫ u in ((1 / 2 - σ) / kappa1)..((1 / 2 - kappa1) / kappa1),
          F u / (1 - 2 * kappa1 * u))) := by
  have hsum := (b349_fixed_sum_tendsto h.1 B hB hκσ hσ).mono_left
    (show atTop ⊓ principal {N : ℕ | Even N} ≤ atTop from inf_le_left)
  have hmul := Task348.scaledDensity_tendsto.mul hsum
  have hval : (2 / (kappa1 * exp eulerMascheroniConstant)) *
      (∫ t in kappa1..σ, F ((1 / 2 - t) / kappa1) / t) =
      (4 / exp eulerMascheroniConstant) *
        ∫ u in ((1 / 2 - σ) / kappa1)..((1 / 2 - kappa1) / kappa1),
          F u / (1 - 2 * kappa1 * u) := by
    rw [b349_fixed_integral_subst F]
    have hκ1 : kappa1 ≠ 0 := by norm_num [kappa1]
    have he : exp eulerMascheroniConstant ≠ 0 := (exp_pos _).ne'
    field_simp
    ring
  rw [hval] at hmul
  exact hmul

/-- Coordinate two of `basic_main_tendsto`. -/
theorem b349_basicMain_two_tendsto (F f ω : ℝ → ℝ) (h : IsLinearSieve F f) (B : ℝ)
    (hB : 0 < B) :
    Tendsto (fun N : ℕ => basicMain F B N 2 / Θ N) Task348.evenAtTop
      (𝓝 (integralTerms F f ω 2)) := by
  have hgen := b349_fixed_main_tendsto F f ω h B hB
    (σ := sigma1) (by norm_num [kappa1, sigma1]) (by norm_num [kappa1, sigma1])
  have hbend : basicEndpoint (2 : Fin 12) = sigma1 := by
    unfold basicEndpoint
    rw [if_neg (by decide), if_pos rfl]
  have hratio : (fun N : ℕ => basicMain F B N 2 / Θ N) =ᶠ[Task348.evenAtTop]
      (fun N => Task348.scaledDensity N *
        ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ sigma1),
          F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) /
            log ((N : ℝ) ^ kappa1)) / ((p : ℝ) - 1)) := by
    filter_upwards [(eventually_ge_atTop 2).filter_mono inf_le_left] with N hN
    have hb := b349_basicMain_fixed_ratio F B hN (i := (2 : Fin 12)) (by decide)
    rw [hbend] at hb
    exact hb
  have hgoal := Tendsto.congr' hratio.symm hgen
  have hlim : (4 / exp eulerMascheroniConstant) *
      (∫ u in ((1 / 2 - sigma1) / kappa1)..((1 / 2 - kappa1) / kappa1),
        F u / (1 - 2 * kappa1 * u)) = integralTerms F f ω 2 := by
    simp only [integralTerms]
    norm_num
  rw [hlim] at hgoal
  exact hgoal

/-- Coordinate three of `basic_main_tendsto`. -/
theorem b349_basicMain_three_tendsto (F f ω : ℝ → ℝ) (h : IsLinearSieve F f) (B : ℝ)
    (hB : 0 < B) :
    Tendsto (fun N : ℕ => basicMain F B N 3 / Θ N) Task348.evenAtTop
      (𝓝 (integralTerms F f ω 3)) := by
  have hgen := b349_fixed_main_tendsto F f ω h B hB
    (σ := sigma2) (by norm_num [kappa1, sigma2]) (by norm_num [kappa1, sigma2])
  have hbend : basicEndpoint (3 : Fin 12) = sigma2 := by
    unfold basicEndpoint
    rw [if_neg (by decide), if_neg (by decide)]
  have hratio : (fun N : ℕ => basicMain F B N 3 / Θ N) =ᶠ[Task348.evenAtTop]
      (fun N => Task348.scaledDensity N *
        ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ sigma2),
          F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) /
            log ((N : ℝ) ^ kappa1)) / ((p : ℝ) - 1)) := by
    filter_upwards [(eventually_ge_atTop 2).filter_mono inf_le_left] with N hN
    have hb := b349_basicMain_fixed_ratio F B hN (i := (3 : Fin 12)) (by decide)
    rw [hbend] at hb
    exact hb
  have hgoal := Tendsto.congr' hratio.symm hgen
  have hlim : (4 / exp eulerMascheroniConstant) *
      (∫ u in ((1 / 2 - sigma2) / kappa1)..((1 / 2 - kappa1) / kappa1),
        F u / (1 - 2 * kappa1 * u)) = integralTerms F f ω 3 := by
    simp only [integralTerms]
    norm_num
  rw [hlim] at hgoal
  exact hgoal

end LeanLab.ChenDoubleSieve.Task349

namespace LeanLab.ChenDoubleSieve.Task349
open Task275 Task348
open Wu04Functional (IsLinearSieve IsBuchstab)

/-! ## Pass 2026-11-19T00:45Z — the variable (first) sifting level

`basicMain` at `i = 1` sifts with level `p` itself and carries the weight
`log p * localDensity N p / CN N`.  The prime sum therefore has the reciprocal
totient weight `1 / (p - 1)` rather than `1 / p`, and a *variable* coefficient.
This block supplies both: the `1 / (p - 1)` band sum, then the coefficient.
-/

/-- Logarithmic coordinates of a `PS` band element. -/
theorem b349_band_log_mem {a b : ℝ} {N p : ℕ} (hN : 2 ≤ N)
    (hp : p ∈ Wu41.PS N ((N : ℝ) ^ a) ((N : ℝ) ^ b)) :
    log (p : ℝ) / log (N : ℝ) ∈ Icc a b := by
  obtain ⟨hpp, hpa, hpb, -⟩ := Wu41.mem_PS.mp hp
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlN : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hpa' : a * log (N : ℝ) ≤ log (p : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hNpos a) hpa
    rwa [Real.log_rpow hNpos] at h
  have hpb' : log (p : ℝ) ≤ b * log (N : ℝ) := by
    have h := Real.log_le_log hp0 hpb.le
    rwa [Real.log_rpow hNpos] at h
  exact ⟨(le_div_iff₀ hlN).2 hpa', (div_le_iff₀ hlN).2 hpb'⟩

/-- The reciprocal square prime mass over a band above `N ^ a` vanishes. -/
theorem b349_band_recip_sq_tendsto {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hab : a ≤ b) :
    Tendsto (fun N : ℕ => ∑ p ∈ Wu41.PS N ((N : ℝ) ^ a) ((N : ℝ) ^ b),
      (1 : ℝ) / (p : ℝ) ^ 2) atTop (𝓝 0) := by
  have hmass := b349_ps_mass_tendsto ha ha1 hab
  have hbound : ∀ᶠ N : ℕ in atTop,
      (∑ p ∈ Wu41.PS N ((N : ℝ) ^ a) ((N : ℝ) ^ b), (1 : ℝ) / (p : ℝ)) ≤
        log (b / a) + 1 :=
    hmass.eventually (eventually_le_nhds (by linarith))
  have hz : Tendsto (fun N : ℕ => (N : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have hzinv : Tendsto (fun N : ℕ => ((N : ℝ) ^ a)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hz
  have hzero : Tendsto (fun N : ℕ => ((N : ℝ) ^ a)⁻¹ * (log (b / a) + 1)) atTop (𝓝 0) := by
    simpa using hzinv.mul_const (log (b / a) + 1)
  have hnn : ∀ N : ℕ, 0 ≤ ∑ p ∈ Wu41.PS N ((N : ℝ) ^ a) ((N : ℝ) ^ b),
      (1 : ℝ) / (p : ℝ) ^ 2 := by
    intro N
    exact Finset.sum_nonneg (fun p hp => by positivity)
  apply squeeze_zero' (Eventually.of_forall hnn) _ hzero
  filter_upwards [hbound, eventually_ge_atTop (2 : ℕ)] with N hb hN
  calc (∑ p ∈ Wu41.PS N ((N : ℝ) ^ a) ((N : ℝ) ^ b), (1 : ℝ) / (p : ℝ) ^ 2)
      ≤ ∑ p ∈ Wu41.PS N ((N : ℝ) ^ a) ((N : ℝ) ^ b),
          ((N : ℝ) ^ a)⁻¹ * (1 / (p : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpp := (Wu41.mem_PS.mp hp).1
        have hpa := (Wu41.mem_PS.mp hp).2.1
        have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
        have hNapos : (0 : ℝ) < (N : ℝ) ^ a := Real.rpow_pos_of_pos hNpos a
        have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
        have hinv : (1 : ℝ) / (p : ℝ) ≤ ((N : ℝ) ^ a)⁻¹ := by
          rw [one_div]
          exact (inv_le_inv₀ hp0 hNapos).2 hpa
        calc (1 : ℝ) / (p : ℝ) ^ 2 = (1 / (p : ℝ)) * (1 / (p : ℝ)) := by ring
          _ ≤ ((N : ℝ) ^ a)⁻¹ * (1 / (p : ℝ)) :=
            mul_le_mul_of_nonneg_right hinv (by positivity)
    _ = ((N : ℝ) ^ a)⁻¹ * ∑ p ∈ Wu41.PS N ((N : ℝ) ^ a) ((N : ℝ) ^ b),
          (1 / (p : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ ((N : ℝ) ^ a)⁻¹ * (log (b / a) + 1) :=
        mul_le_mul_of_nonneg_left hb (by positivity)

/-- The band reciprocal-totient mass tends to the same logarithmic ratio. -/
theorem b349_ps_mass_recip_tendsto {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hab : a ≤ b) :
    Tendsto (fun N : ℕ => ∑ p ∈ Wu41.PS N ((N : ℝ) ^ a) ((N : ℝ) ^ b),
      (1 : ℝ) / ((p : ℝ) - 1)) atTop (𝓝 (log (b / a))) := by
  have hmass := b349_ps_mass_tendsto ha ha1 hab
  have hsq := b349_band_recip_sq_tendsto ha ha1 hab
  have hnn : ∀ N : ℕ, 0 ≤ ∑ p ∈ Wu41.PS N ((N : ℝ) ^ a) ((N : ℝ) ^ b),
      ((1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
    intro N
    apply Finset.sum_nonneg
    intro p hp
    have hpp := (Wu41.mem_PS.mp hp).1
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < (p : ℝ) := by linarith
    have hkey : (1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ) =
        1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      field_simp
      ring
    rw [hkey]
    positivity
  have hterm : ∀ N : ℕ, (∑ p ∈ Wu41.PS N ((N : ℝ) ^ a) ((N : ℝ) ^ b),
      ((1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ))) ≤
      (2 : ℝ) * ∑ p ∈ Wu41.PS N ((N : ℝ) ^ a) ((N : ℝ) ^ b), (1 / (p : ℝ) ^ 2) := by
    intro N
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Wu41.mem_PS.mp hp).1
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hkey : (1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ) =
        1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      field_simp
      ring
    rw [hkey]
    have hstep : (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 / ((p : ℝ) ^ 2 / 2) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    calc (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 / ((p : ℝ) ^ 2 / 2) := hstep
      _ = 2 * (1 / (p : ℝ) ^ 2) := by field_simp; try ring
  have herr : Tendsto (fun N : ℕ => ∑ p ∈ Wu41.PS N ((N : ℝ) ^ a) ((N : ℝ) ^ b),
      ((1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ))) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall hnn) (Eventually.of_forall hterm)
      (by simpa using hsq.const_mul 2)
  have heq : ∀ N : ℕ, (∑ p ∈ Wu41.PS N ((N : ℝ) ^ a) ((N : ℝ) ^ b),
      (1 : ℝ) / ((p : ℝ) - 1)) =
      (∑ p ∈ Wu41.PS N ((N : ℝ) ^ a) ((N : ℝ) ^ b), (1 : ℝ) / (p : ℝ)) +
      (∑ p ∈ Wu41.PS N ((N : ℝ) ^ a) ((N : ℝ) ^ b),
        ((1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ))) := by
    intro N
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    ring
  have h := hmass.add herr
  rw [add_zero] at h
  exact h.congr' (Eventually.of_forall fun N => (heq N).symm)

/-- A continuous weight is uniformly bounded on the exact band. -/
theorem b349_weight_bound {Ψ : ℝ → ℝ} {σ : ℝ} (hΨ : ContinuousOn Ψ (Set.Icc kappa1 σ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Icc kappa1 σ, |Ψ t| ≤ K := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hΨ
  exact ⟨max C 0, le_max_right _ _, fun t ht => by
    have h := hC t ht
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)⟩

/-- Reciprocal totient prime averaging over the full first band. -/
theorem b349_band_sum_recip_tendsto {σ : ℝ} (hκσ : kappa1 < σ) (hσ1 : σ ≤ 1)
    (Ψ : ℝ → ℝ) (hΨ : ContinuousOn Ψ (Set.Icc kappa1 σ)) :
    Tendsto (fun N : ℕ => ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
        Ψ (log (p : ℝ) / log N) / ((p : ℝ) - 1)) atTop
      (𝓝 (∫ t in kappa1..σ, Ψ t / t)) := by
  have hfix := b349_band_sum_tendsto hκσ hσ1 Ψ hΨ
  obtain ⟨K, hK, hKb⟩ := b349_weight_bound hΨ
  have hsq := b349_band_recip_sq_tendsto (a := kappa1) (b := σ)
    (by norm_num [kappa1]) (by norm_num [kappa1]) hκσ.le
  have hterm : ∀ᶠ N : ℕ in atTop,
      (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
        |Ψ (log (p : ℝ) / log N) * ((1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ))|) ≤
      (2 * K) * ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ), (1 / (p : ℝ) ^ 2) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Wu41.mem_PS.mp hp).1
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have ht := b349_band_log_mem (a := kappa1) (b := σ) hN hp
    have hΨb : |Ψ (log (p : ℝ) / log N)| ≤ K := hKb _ ht
    have hdiff : |(1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ)| ≤ 2 / (p : ℝ) ^ 2 := by
      have hkey : (1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ) =
          1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        field_simp
        ring
      rw [hkey, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((p : ℝ) * ((p : ℝ) - 1)))]
      have hstep : (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 / ((p : ℝ) ^ 2 / 2) := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      calc (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 / ((p : ℝ) ^ 2 / 2) := hstep
        _ = 2 / (p : ℝ) ^ 2 := by field_simp; try ring
    rw [abs_mul]
    calc |Ψ (log (p : ℝ) / log N)| * |(1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ)|
        ≤ K * (2 / (p : ℝ) ^ 2) :=
          mul_le_mul hΨb hdiff (abs_nonneg _) hK
      _ = (2 * K) * (1 / (p : ℝ) ^ 2) := by ring
  have herr : Tendsto (fun N : ℕ => ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
      Ψ (log (p : ℝ) / log N) * ((1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun N => abs_nonneg _)) _
      (by simpa using hsq.const_mul (2 * K))
    exact hterm.mono (fun N hN => by
      simpa only [one_div] using le_trans (abs_sum_le_sum_abs _ _) hN)
  have heq : ∀ N : ℕ, (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
      Ψ (log (p : ℝ) / log N) / ((p : ℝ) - 1)) =
      (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
        Ψ (log (p : ℝ) / log N) / (p : ℝ)) +
      (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
        Ψ (log (p : ℝ) / log N) * ((1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ))) := by
    intro N
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    ring
  have h := hfix.add herr
  rw [add_zero] at h
  exact h.congr' (Eventually.of_forall fun N => (heq N).symm)

end LeanLab.ChenDoubleSieve.Task349

namespace LeanLab.ChenDoubleSieve.Task349
open Task275 Task348

/-! ## Pass 2026-11-19T01:00Z — uniform density normalization above the lower band

Port of the downstream `Decomp349i` / `Decomp349j` argument, rebuilt inside this
file's own import closure.  The two Euler products (`variableSmall` / `variableTail` of the
downstream file) are written out inline because a new `def` is forbidden here.
-/

/-- The singular correction from odd prime divisors at or above a real cutoff is at least one. -/
theorem b349v_tail_one_le (N : ℕ) (z : ℝ) :
    1 ≤ ∏ p ∈ N.primeFactors.filter (fun p : ℕ => 2 < p ∧ z ≤ (p : ℝ)),
      (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  apply Finset.one_le_prod₀
  intro p hp
  have hp2 : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.1
  apply (le_div_iff₀ (by linarith)).2
  linarith

/-- All cutoffs above the lower band endpoint are dominated by the existing tail bound. -/
theorem b349v_tail_le {N : ℕ} {z : ℝ} (hz : (N : ℝ) ^ kappa1 ≤ z) :
    (∏ p ∈ N.primeFactors.filter (fun p : ℕ => 2 < p ∧ z ≤ (p : ℝ)),
      (((p : ℝ) - 1) / ((p : ℝ) - 2))) ≤ tailCorrection N := by
  apply Finset.prod_le_prod_of_subset_of_one_le₀
  · intro p hp
    obtain ⟨hpN, hp2, hpz⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpN, hp2, hz.trans hpz⟩
  · intro p hp
    have hp2 : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.1
    exact div_nonneg (by linarith) (by linarith)
  · intro p hp _
    have hp2 : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.1
    apply (le_div_iff₀ (by linarith)).2
    linarith

/-- The singular factor partitions at every real cutoff. -/
theorem b349v_partition (N : ℕ) (z : ℝ) :
    oddFactor N =
      (∏ p ∈ N.primeFactors.filter (fun p : ℕ => 2 < p ∧ (p : ℝ) < z),
        (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
      (∏ p ∈ N.primeFactors.filter (fun p : ℕ => 2 < p ∧ z ≤ (p : ℝ)),
        (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
  have he := Finset.prod_filter_mul_prod_filter_not
    (s := N.primeFactors.filter (fun p : ℕ => 2 < p))
    (p := fun p : ℕ => (p : ℝ) < z)
    (f := fun p : ℕ => ((p : ℝ) - 1) / ((p : ℝ) - 2))
  simpa only [Finset.filter_filter, not_lt, oddFactor] using he.symm

/-- The good odd primes at a variable cutoff are exactly the sieve primes. -/
theorem b349v_good_set {N : ℕ} (hEven : Even N) (z : ℝ) :
    Wu41.PS N 0 z = (Wu41.PS 1 3 z).filter (fun p => p.Coprime N) := by
  ext p
  simp only [Finset.mem_filter, Wu41.mem_PS]
  constructor
  · rintro ⟨hp, _, hpz, hcop⟩
    have hp2 : p ≠ 2 := by
      intro heq
      subst p
      exact (Nat.prime_two.coprime_iff_not_dvd.mp hcop) hEven.two_dvd
    exact ⟨⟨hp, by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega), hpz,
      by simp⟩, hcop⟩
  · rintro ⟨⟨hp, hp3, hpz, _⟩, hcop⟩
    exact ⟨hp, by positivity, hpz, hcop⟩

/-- The omitted odd primes are exactly the prime divisors below the cutoff. -/
theorem b349v_bad_set {N : ℕ} (hN : 2 ≤ N) (z : ℝ) :
    (Wu41.PS 1 3 z).filter (fun p => ¬ p.Coprime N) =
      N.primeFactors.filter (fun p : ℕ => 2 < p ∧ (p : ℝ) < z) := by
  ext p
  simp only [Finset.mem_filter, Wu41.mem_PS, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hp, hp3, hpz, _⟩, hbad⟩
    have hdvd : p ∣ N := by simpa only [hp.coprime_iff_not_dvd, not_not] using hbad
    exact ⟨⟨hp, hdvd, by omega⟩, by exact_mod_cast hp3, hpz⟩
  · rintro ⟨⟨hp, hdvd, _⟩, hp2, hpz⟩
    refine ⟨⟨hp, ?_, hpz, by simp⟩, ?_⟩
    · exact_mod_cast (show 3 ≤ p by omega)
    · exact fun hc => (hp.coprime_iff_not_dvd.mp hc) hdvd

/-- At modulus two the density is exactly the ordinary odd prime product. -/
theorem b349v_ordinaryDensity_product (z : ℝ) :
    Task363.localDensity 2 z =
      ∏ p ∈ (range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p),
        (1 - 1 / ((p : ℝ) - 1)) := by
  have hs : Wu41.PS 1 3 z =
      (range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p) := by
    ext p
    simp only [Wu41.mem_PS, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]
    constructor
    · rintro ⟨hp, hp3, hpz, _⟩
      exact ⟨hpz, hp, by exact_mod_cast hp3⟩
    · rintro ⟨hpz, hp, hp2⟩
      exact ⟨hp, by exact_mod_cast (show 3 ≤ p by omega), hpz, by simp⟩
  have hf : (Wu41.PS 1 3 z).filter (fun p => p.Coprime 2) = Wu41.PS 1 3 z := by
    apply Finset.filter_eq_self.mpr
    intro p hp
    have hm := Wu41.mem_PS.mp hp
    have hp3 : 3 ≤ p := by exact_mod_cast hm.2.1
    exact hm.1.coprime_iff_not_dvd.mpr (fun h => by
      have := Nat.le_of_dvd (by norm_num : 0 < 2) h
      omega)
  unfold Task363.localDensity
  rw [b349v_good_set (by norm_num : Even (2 : ℕ)), hf, hs]

/-- The ordinary real cutoff density has the exact Mertens normalization. -/
theorem b349v_ordinaryDensity_tendsto :
    Tendsto (fun z : ℝ => log z * Task363.localDensity 2 z / LeanLab.ChenExplicit.twinC)
      atTop (𝓝 (2 / exp eulerMascheroniConstant)) := by
  have hm := LeanLab.AlmostPrimeSums.Decomp1527c.chen_odd_product_limit_of_mertens
    LeanLab.AlmostPrimeSums.Decomp1527c.mertens_euler_product
  have ht := hm.const_mul (2 / exp eulerMascheroniConstant)
  simp only [mul_one] at ht
  apply ht.congr
  intro z
  rw [b349v_ordinaryDensity_product, exp_neg]
  field_simp [Real.exp_ne_zero, LeanLab.ChenExplicit.twinC_pos.ne']
  <;> ring

/-- The variable local product is the ordinary odd product times its small correction. -/
theorem b349v_density_factor {N : ℕ} (hN : 2 ≤ N) (hEven : Even N) (z : ℝ) :
    Task363.localDensity N z = Task363.localDensity 2 z *
      (∏ p ∈ N.primeFactors.filter (fun p : ℕ => 2 < p ∧ (p : ℝ) < z),
        (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
  let S := N.primeFactors.filter (fun p : ℕ => 2 < p ∧ (p : ℝ) < z)
  let VB := ∏ p ∈ S, (((p : ℝ) - 1) / ((p : ℝ) - 2))
  let g := fun p : ℕ => 1 - 1 / ((p : ℝ) - 1)
  have hb := Finset.prod_filter_mul_prod_filter_not
    (s := Wu41.PS 1 3 z) (p := fun p => p.Coprime N) (f := g)
  rw [← b349v_good_set hEven, b349v_bad_set hN] at hb
  have hbase : (∏ p ∈ Wu41.PS 1 3 z, g p) = Task363.localDensity 2 z := by
    rw [b349v_ordinaryDensity_product]
    apply Finset.prod_congr
    · ext p
      simp only [Wu41.mem_PS, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]
      constructor
      · rintro ⟨hp, hp3, hpz, _⟩
        exact ⟨hpz, hp, by exact_mod_cast hp3⟩
      · rintro ⟨hpz, hp, hp2⟩
        exact ⟨hp, by exact_mod_cast (show 3 ≤ p by omega), hpz, by simp⟩
    · intro p hp
      rfl
  change Task363.localDensity N z * (∏ p ∈ S, g p) = _ at hb
  rw [hbase] at hb
  have hc : (∏ p ∈ S, g p) * VB = 1 := by
    change (∏ p ∈ S, g p) * (∏ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2)) = 1
    rw [← Finset.prod_mul_distrib]
    have he : (∏ p ∈ S, g p * (((p : ℝ) - 1) / ((p : ℝ) - 2))) = ∏ _p ∈ S, (1 : ℝ) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hp2 : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.1
      dsimp [g]
      field_simp [show (p : ℝ) - 1 ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith]
      <;> ring
    rw [he]
    simp
  calc
    Task363.localDensity N z = Task363.localDensity N z * 1 := by ring
    _ = Task363.localDensity N z * ((∏ p ∈ S, g p) * VB) := by rw [hc]
    _ = Task363.localDensity 2 z * VB := by rw [← mul_assoc, hb]

/-- The full singular factor cancels after retaining the variable prime tail. -/
theorem b349v_density_tail_factor {N : ℕ} (hN : 2 ≤ N) (hEven : Even N) (z : ℝ) :
    Task363.localDensity N z *
      (∏ p ∈ N.primeFactors.filter (fun p : ℕ => 2 < p ∧ z ≤ (p : ℝ)),
        (((p : ℝ) - 1) / ((p : ℝ) - 2))) = Task363.localDensity 2 z * oddFactor N := by
  rw [b349v_density_factor hN hEven, b349v_partition N z]
  ring

/-- The variable density normalization has an exact ordinary product quotient. -/
theorem b349v_density_normalization {N : ℕ} (hN : 2 ≤ N) (hEven : Even N) (z : ℝ) :
    (log z * Task363.localDensity N z / CN N) *
      (∏ p ∈ N.primeFactors.filter (fun p : ℕ => 2 < p ∧ z ≤ (p : ℝ)),
        (((p : ℝ) - 1) / ((p : ℝ) - 2))) =
      log z * Task363.localDensity 2 z / LeanLab.ChenExplicit.twinC := by
  have ho : oddFactor N ≠ 0 := by have := oddFactor_one_le N; linarith
  calc
    _ = log z * (Task363.localDensity N z *
        (∏ p ∈ N.primeFactors.filter (fun p : ℕ => 2 < p ∧ z ≤ (p : ℝ)),
          (((p : ℝ) - 1) / ((p : ℝ) - 2)))) /
        (oddFactor N * LeanLab.ChenExplicit.twinC) := by unfold CN; ring
    _ = log z * (Task363.localDensity 2 z * oddFactor N) /
        (oddFactor N * LeanLab.ChenExplicit.twinC) := by rw [b349v_density_tail_factor hN hEven]
    _ = _ := by field_simp

/-- Uniform Mertens normalization for all sifting cutoffs above the lower band. -/
theorem b349v_density_uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N → ∀ z : ℝ,
      (N : ℝ) ^ kappa1 ≤ z →
      |log z * Task363.localDensity N z / CN N -
        2 / exp eulerMascheroniConstant| ≤ ε := by
  let c : ℝ := 2 / exp eulerMascheroniConstant
  let TAIL : ℕ → ℝ → ℝ := fun N z =>
    ∏ p ∈ N.primeFactors.filter (fun p : ℕ => 2 < p ∧ z ≤ (p : ℝ)),
      (((p : ℝ) - 1) / ((p : ℝ) - 2))
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨Z, hZ⟩ := Metric.tendsto_atTop.1 b349v_ordinaryDensity_tendsto (ε / 2) (by positivity)
  have htail : ∀ᶠ N : ℕ in atTop, |tailCorrection N - 1| < ε / (2 * c) := by
    have ht := tailCorrection_tendsto.eventually
      (Metric.ball_mem_nhds (1 : ℝ) (by positivity : 0 < ε / (2 * c)))
    simpa only [Metric.mem_ball, Real.dist_eq] using ht
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ kappa1) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num [kappa1])).comp tendsto_natCast_atTop_atTop
  have hevent : ∀ᶠ N : ℕ in atTop, ∀ hEven : Even N, ∀ z : ℝ,
      (N : ℝ) ^ kappa1 ≤ z →
      |log z * Task363.localDensity N z / CN N - c| ≤ ε := by
    filter_upwards [eventually_ge_atTop (2 : ℕ), hpow.eventually_ge_atTop Z, htail]
      with N hN hNZ hNt
    intro hEven z hz
    have ha : |log z * Task363.localDensity 2 z / LeanLab.ChenExplicit.twinC - c| < ε / 2 := by
      simpa only [Real.dist_eq] using hZ z (hNZ.trans hz)
    let x := log z * Task363.localDensity N z / CN N
    let t := TAIL N z
    have ht1 : 1 ≤ t := b349v_tail_one_le N z
    have htbound : t ≤ tailCorrection N := b349v_tail_le hz
    have htdiff : 0 ≤ t - 1 := by linarith
    have htdiff' : t - 1 < ε / (2 * c) := by
      have habs : tailCorrection N - 1 ≤ |tailCorrection N - 1| := le_abs_self _
      linarith
    have hprod : x * t = log z * Task363.localDensity 2 z / LeanLab.ChenExplicit.twinC :=
      b349v_density_normalization hN hEven z
    have habs : |x - c| ≤ |x * t - c| + c * (t - 1) := by
      calc
        |x - c| ≤ |x - c| * t := le_mul_of_one_le_right (abs_nonneg _) ht1
        _ = |(x - c) * t| := by rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ t)]
        _ = |(x * t - c) - c * (t - 1)| := by congr 1; ring
        _ ≤ |x * t - c| + |c * (t - 1)| := abs_sub _ _
        _ = |x * t - c| + c * (t - 1) := by rw [abs_of_nonneg (mul_nonneg hc.le htdiff)]
    rw [hprod] at habs
    have hsmall : c * (t - 1) < ε / 2 := by
      have hh := mul_lt_mul_of_pos_left htdiff' hc
      have hid : c * (ε / (2 * c)) = ε / 2 := by field_simp
      rw [hid] at hh
      exact hh
    change |x - c| ≤ ε
    linarith
  obtain ⟨M, hM⟩ := eventually_atTop.1 hevent
  exact ⟨M, fun N hEven hN z hz => hM N hN hEven z hz⟩

/-- Every even modulus cutoff sequence above the lower endpoint has the same normalization. -/
theorem b349v_density_sequence (z : ℕ → ℝ)
    (hz : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ kappa1 ≤ z N) :
    Tendsto (fun N : ℕ => log (z N) * Task363.localDensity N (z N) / CN N)
      evenAtTop (𝓝 (2 / exp eulerMascheroniConstant)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨M, hM⟩ := b349v_density_uniform (ε / 2) (by positivity)
  change ∀ᶠ N in atTop ⊓ principal {N : ℕ | Even N}, _
  rw [eventually_inf_principal]
  filter_upwards [eventually_ge_atTop M, hz] with N hN hzN hEven
  rw [Real.dist_eq]
  exact (hM N hEven hN (z N) hzN).trans_lt (by linarith)

end LeanLab.ChenDoubleSieve.Task349

namespace LeanLab.ChenDoubleSieve.Task349
open Task275 Task348
open Wu04Functional (IsLinearSieve IsBuchstab)

/-! ## Pass 2026-11-19T01:40Z — coordinate one of `basic_main_tendsto`

`basicMain F B N 1` is `(N / log N) * Σ_p V_N(p)/(p-1) * F(level B N p)` where the
sifting level is `p` itself.  After division by `Θ N` the prime sum carries the
weight `log N * V_N(p) / C_N`, which the uniform density normalization drives to
`c / t_p` with `t_p = log p / log N`, and the loss free level is `1/(2 t_p) - 1`.
-/

/-- The loss free variable level is the reciprocal prime coordinate. -/
theorem b349v_level_zero {N : ℕ} (hN : 2 ≤ N) {p : ℕ} (hp : p.Prime) :
    log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (0 : ℝ)) / (p : ℝ)) / log (p : ℝ) =
      1 / (2 * (log (p : ℝ) / log (N : ℝ))) - 1 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlogN : log (N : ℝ) ≠ 0 := (log_pos (by exact_mod_cast (show 1 < N by omega))).ne'
  have hlogp : log (p : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hp.one_lt)).ne'
  rw [Real.rpow_zero, div_one, log_div (Real.rpow_pos_of_pos hNpos _).ne' hp0.ne',
    Real.log_rpow hNpos]
  field_simp

/-- The loss free variable level stays between three and five on the full band. -/
theorem b349v_level_zero_range {N : ℕ} (hN : 2 ≤ N) {p : ℕ}
    (hp : p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ kappa2)) :
    log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (0 : ℝ)) / (p : ℝ)) / log (p : ℝ) ∈
      Icc (3 : ℝ) 5 := by
  rw [b349v_level_zero hN (Wu41.mem_PS.mp hp).1]
  have ht := b349_band_log_mem hN hp
  have htpos : 0 < log (p : ℝ) / log (N : ℝ) := by
    have hk : 0 < kappa1 := by norm_num [kappa1]
    linarith [ht.1]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    norm_num [kappa2] at ht
    linarith [ht.2]
  · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    norm_num [kappa1] at ht
    linarith [ht.1]

/-- The B dependent level differs from the loss free one by a vanishing logarithmic term. -/
theorem b349v_level_shift_le {B : ℝ} (hB : 0 < B) {N : ℕ} (hN : 2 ≤ N) {p : ℕ}
    (hp : p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ kappa2)) :
    |log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) / log (p : ℝ) -
      log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (0 : ℝ)) / (p : ℝ)) / log (p : ℝ)|
      ≤ B * |log (log (N : ℝ))| / (kappa1 * log (N : ℝ)) := by
  obtain ⟨hpp, hpa, hpb, -⟩ := Wu41.mem_PS.mp hp
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlN : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
  have hlp : 0 < log (p : ℝ) := log_pos (by exact_mod_cast hpp.one_lt)
  have hpos : (0 : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) / (p : ℝ) := by positivity
  have h1 : ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ) =
      ((N : ℝ) ^ (1 / 2 : ℝ) / (p : ℝ)) / (log N) ^ B := by ring
  have h2 : ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (0 : ℝ)) / (p : ℝ) =
      (N : ℝ) ^ (1 / 2 : ℝ) / (p : ℝ) := by rw [Real.rpow_zero, div_one]
  rw [h1, h2, Real.log_div hpos.ne' (Real.rpow_pos_of_pos hlN B).ne', Real.log_rpow hlN]
  have h3 : (log ((N : ℝ) ^ (1 / 2 : ℝ) / (p : ℝ)) - B * log (log (N : ℝ))) / log (p : ℝ) -
      log ((N : ℝ) ^ (1 / 2 : ℝ) / (p : ℝ)) / log (p : ℝ) =
      (-B * log (log (N : ℝ))) / log (p : ℝ) := by
    rw [div_sub_div_same]
    ring
  rw [h3, abs_div, abs_mul, abs_neg, abs_of_pos hB, abs_of_pos hlp]
  rw [div_le_div_iff₀ hlp (mul_pos (by norm_num [kappa1]) hlN)]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hlN).1 (b349_band_log_mem hN hp).1)
    (by positivity)

/-- The level shift vanishes uniformly. -/
theorem b349v_level_shift_zero (B : ℝ) (hB : 0 < B) :
    Tendsto (fun N : ℕ => B * |log (log (N : ℝ))| / (kappa1 * log (N : ℝ)))
      atTop (𝓝 0) := by
  have hbase : Tendsto (fun u : ℝ => log u / u) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hcomp : Tendsto (fun N : ℕ => log (log (N : ℝ)) / log (N : ℝ)) atTop (𝓝 0) :=
    hbase.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have habs : Tendsto (fun N : ℕ => |log (log (N : ℝ)) / log (N : ℝ)|) atTop (𝓝 0) := by
    simpa using hcomp.abs
  have h1 : Tendsto (fun N : ℕ => (B / kappa1) * |log (log (N : ℝ)) / log (N : ℝ)|)
      atTop (𝓝 0) := by
    simpa using habs.const_mul (B / kappa1)
  apply h1.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hl : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  rw [abs_div, abs_of_pos hl]
  field_simp

/-- The actual band logarithmic coordinates lie in the printed interval. -/
theorem b349v_arg_mem {t : ℝ} (ht : t ∈ Icc kappa1 kappa2) :
    1 / (2 * t) - 1 ∈ Icc (3 : ℝ) 5 := by
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num [kappa1]) ht.1
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    norm_num [kappa2] at ht
    linarith [ht.2]
  · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    norm_num [kappa1] at ht
    linarith [ht.1]

/-- The variable sieve values lose their logarithmic perturbation uniformly. -/
theorem b349v_values_shift_small (F f : ℝ → ℝ) (h : IsLinearSieve F f)
    (B : ℝ) (hB : 0 < B) (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∀ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ kappa2),
        |F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) / log (p : ℝ)) -
          F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (0 : ℝ)) / (p : ℝ)) /
            log (p : ℝ))| ≤ ε := by
  have hc : ContinuousOn F (Icc (2 : ℝ) 6) := h.1.mono (by
    intro u hu
    change 0 < u
    linarith [hu.1])
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) ε hε
  have hnear : ∀ᶠ N : ℕ in atTop,
      B * |log (log (N : ℝ))| / (kappa1 * log (N : ℝ)) < min 1 δ :=
    (b349v_level_shift_zero B hB).eventually (eventually_lt_nhds (lt_min (by norm_num) hδ))
  obtain ⟨M, hM⟩ := eventually_atTop.1 hnear
  refine ⟨max 2 M, ?_⟩
  intro N hN p hp
  have hN2 : 2 ≤ N := by omega
  have hr := b349v_level_zero_range hN2 hp
  have hd0 := b349v_level_shift_le (B := B) hB hN2 hp
  have hdl : |log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) / log (p : ℝ) -
      log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (0 : ℝ)) / (p : ℝ)) / log (p : ℝ)| <
      min 1 δ := lt_of_le_of_lt hd0 (hM N (by omega))
  have hlt1 := hdl.trans_le (min_le_left (1 : ℝ) δ)
  have hltδ := hdl.trans_le (min_le_right (1 : ℝ) δ)
  have hdiff := abs_lt.1 hlt1
  have hzero : log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (0 : ℝ)) / (p : ℝ)) / log (p : ℝ) ∈
      Icc (2 : ℝ) 6 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hBm : log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) / log (p : ℝ) ∈
      Icc (2 : ℝ) 6 :=
    ⟨by linarith [hr.1, hdiff.1], by linarith [hr.2, hdiff.2]⟩
  exact (hcont _ hBm _ hzero (by simpa only [Real.dist_eq] using hltδ)).le

/-- The variable band sieve values are uniformly bounded. -/
theorem b349v_values_bounded (F f : ℝ → ℝ) (h : IsLinearSieve F f)
    (B : ℝ) (hB : 0 < B) :
    ∃ M : ℝ, 0 < M ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∀ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ kappa2),
        |F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) / log (p : ℝ))| ≤ M := by
  have hc : ContinuousOn F (Icc (2 : ℝ) 6) := h.1.mono (by
    intro u hu
    change 0 < u
    linarith [hu.1])
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨J, hJ⟩ := b349v_values_shift_small F f h B hB 1 (by norm_num)
  refine ⟨max C 0 + 1, by positivity, max 2 J, ?_⟩
  intro N hN p hp
  have hN2 : 2 ≤ N := by omega
  have hr := b349v_level_zero_range hN2 hp
  have hb := hC _ (show log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (0 : ℝ)) / (p : ℝ)) /
      log (p : ℝ) ∈ Icc (2 : ℝ) 6 from ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  rw [Real.norm_eq_abs] at hb
  calc |F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) / log (p : ℝ))| ≤
      |F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) / log (p : ℝ)) -
        F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (0 : ℝ)) / (p : ℝ)) / log (p : ℝ))| +
      |F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (0 : ℝ)) / (p : ℝ)) / log (p : ℝ))| := by
        have hh := abs_add_le
          (F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) / log (p : ℝ)) -
            F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (0 : ℝ)) / (p : ℝ)) / log (p : ℝ)))
          (F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (0 : ℝ)) / (p : ℝ)) / log (p : ℝ)))
        simpa only [sub_add_cancel] using hh
    _ ≤ 1 + C := add_le_add (hJ N (by omega) p hp) hb
    _ ≤ max C 0 + 1 := by linarith [le_max_left C 0]

/-- Exact factorization of the first ordinary main term. -/
theorem b349v_ratio (F : ℝ → ℝ) (B : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    basicMain F B N 1 / Θ N =
      ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ kappa2),
        (log (N : ℝ) * Task363.localDensity N p / CN N) *
          F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) / log (p : ℝ)) /
            ((p : ℝ) - 1) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hscal : (N : ℝ) / log N / (CN N * N / (log N) ^ 2) = log (N : ℝ) / CN N := by
    field_simp
  set S : ℝ := ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ kappa2),
      Task363.localDensity N p / ((p : ℝ) - 1) *
        F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) / log (p : ℝ)) with hS
  have hform : basicMain F B N 1 / Θ N =
      ((N : ℝ) / log N / (CN N * N / (log N) ^ 2)) * S := by
    simp only [basicMain, basicEndpoint, basicSifting, Θ, ↓reduceIte, hS]
    ring
  rw [hform, hscal, hS, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  ring

/-- The reciprocal totient mass of the first band is uniformly bounded. -/
theorem b349v_mass_bounded : ∃ K : ℝ, 0 < K ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ kappa2),
      (1 : ℝ) / ((p : ℝ) - 1)) ≤ K := by
  have hlim := b349_ps_mass_recip_tendsto (a := kappa1) (b := kappa2)
    (by norm_num [kappa1]) (by norm_num [kappa1]) (by norm_num [kappa1, kappa2])
  have hev : ∀ᶠ N : ℕ in atTop,
      (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ kappa2),
        (1 : ℝ) / ((p : ℝ) - 1)) ≤ log (kappa2 / kappa1) + 1 :=
    hlim.eventually (eventually_le_nhds (by linarith))
  obtain ⟨M, hM⟩ := eventually_atTop.1 hev
  exact ⟨max (log (kappa2 / kappa1) + 1) 1, lt_of_lt_of_le (by norm_num) (le_max_right _ _),
    max 2 M, fun N hN => (hM N (by omega)).trans (le_max_left _ _)⟩

/-- The first ordinary main term is uniformly close to its loss free prime average. -/
theorem b349v_approx (F f : ℝ → ℝ) (h : IsLinearSieve F f) (B : ℝ) (hB : 0 < B)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      |basicMain F B N 1 / Θ N -
        ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ kappa2),
          (2 / exp eulerMascheroniConstant) / (log (p : ℝ) / log N) *
            F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (0 : ℝ)) / (p : ℝ)) /
              log (p : ℝ)) / ((p : ℝ) - 1)| ≤ ε := by
  obtain ⟨K, hK, MK, hMK⟩ := b349v_mass_bounded
  obtain ⟨M, hM, MM, hMM⟩ := b349v_values_bounded F f h B hB
  let c : ℝ := 2 / exp eulerMascheroniConstant
  have hc : 0 < c := by dsimp [c]; positivity
  let η : ℝ := ε * kappa1 / (K * (M + c))
  have hk : 0 < kappa1 := by norm_num [kappa1]
  have hMKp : 0 < M + c := by linarith
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨D, hD⟩ := b349v_density_uniform η hη
  obtain ⟨S, hS⟩ := b349v_values_shift_small F f h B hB η hη
  refine ⟨max 2 (max MK (max MM (max D S))), ?_⟩
  intro N hEven hN
  have hN2 : 2 ≤ N := by omega
  have hlN : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  rw [b349v_ratio F B hN2, ← Finset.sum_sub_distrib]
  calc |∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ kappa2),
        ((log (N : ℝ) * Task363.localDensity N p / CN N) *
          F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) / log (p : ℝ)) /
            ((p : ℝ) - 1) -
        c / (log (p : ℝ) / log N) *
          F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (0 : ℝ)) / (p : ℝ)) / log (p : ℝ)) /
            ((p : ℝ) - 1))|
      ≤ ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ kappa2),
          |((log (N : ℝ) * Task363.localDensity N p / CN N) *
            F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) / log (p : ℝ)) /
              ((p : ℝ) - 1) -
            c / (log (p : ℝ) / log N) *
              F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (0 : ℝ)) / (p : ℝ)) /
                log (p : ℝ)) / ((p : ℝ) - 1))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ kappa2),
          (η * (M + c) / kappa1) * (1 / ((p : ℝ) - 1)) := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hpp, hpa, hpb, -⟩ := Wu41.mem_PS.mp hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
        have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
        have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        have hlp : 0 < log (p : ℝ) := log_pos (by exact_mod_cast hpp.one_lt)
        have htκ : kappa1 ≤ log (p : ℝ) / log (N : ℝ) := (b349_band_log_mem hN2 hp).1
        have htpos : 0 < log (p : ℝ) / log (N : ℝ) := lt_of_lt_of_le hk htκ
        have hAb : |log (p : ℝ) * Task363.localDensity N p / CN N - c| ≤ η := by
          have := hD N hEven (by omega) (p : ℝ) hpa
          convert this using 2
        have hFB : |F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) /
            log (p : ℝ))| ≤ M := hMM N (by omega) p hp
        have hsh : |F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) /
            log (p : ℝ)) -
            F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (0 : ℝ)) / (p : ℝ)) /
              log (p : ℝ))| ≤ η :=
          hS N (by omega) p hp
        have hnum : |log (p : ℝ) * Task363.localDensity N p / CN N *
              F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) / log (p : ℝ)) -
            c * F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (0 : ℝ)) / (p : ℝ)) /
              log (p : ℝ))| ≤ η * (M + c) := by
          have hsplit : log (p : ℝ) * Task363.localDensity N p / CN N *
                F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) / log (p : ℝ)) -
              c * F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (0 : ℝ)) / (p : ℝ)) /
                log (p : ℝ)) =
              (log (p : ℝ) * Task363.localDensity N p / CN N - c) *
                F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) / log (p : ℝ)) +
              c * (F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) / log (p : ℝ)) -
                F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (0 : ℝ)) / (p : ℝ)) /
                  log (p : ℝ))) := by ring
          rw [hsplit]
          calc |(log (p : ℝ) * Task363.localDensity N p / CN N - c) *
                  F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) / log (p : ℝ)) +
                c * (F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) / log (p : ℝ)) -
                  F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (0 : ℝ)) / (p : ℝ)) /
                    log (p : ℝ)))|
              ≤ |(log (p : ℝ) * Task363.localDensity N p / CN N - c) *
                  F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) / log (p : ℝ))| +
                |c * (F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) / log (p : ℝ)) -
                  F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (0 : ℝ)) / (p : ℝ)) /
                    log (p : ℝ)))| := abs_add_le _ _
            _ = |log (p : ℝ) * Task363.localDensity N p / CN N - c| *
                  |F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) / log (p : ℝ))| +
                c * |F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) / log (p : ℝ)) -
                  F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (0 : ℝ)) / (p : ℝ)) /
                    log (p : ℝ))| := by rw [abs_mul, abs_mul, abs_of_pos hc]
            _ ≤ η * M + c * η :=
              add_le_add (mul_le_mul hAb hFB (abs_nonneg _) hη.le)
                (mul_le_mul_of_nonneg_left hsh hc.le)
            _ = η * (M + c) := by ring
        have heq : (log (N : ℝ) * Task363.localDensity N p / CN N) *
              F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) / log (p : ℝ)) /
                ((p : ℝ) - 1) -
              c / (log (p : ℝ) / log N) *
                F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (0 : ℝ)) / (p : ℝ)) /
                  log (p : ℝ)) / ((p : ℝ) - 1) =
              (log (p : ℝ) * Task363.localDensity N p / CN N *
                  F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) / log (p : ℝ)) -
                c * F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (0 : ℝ)) / (p : ℝ)) /
                  log (p : ℝ))) / (log (p : ℝ) / log N) / ((p : ℝ) - 1) := by
          have hlogN : log (N : ℝ) = log (p : ℝ) / (log (p : ℝ) / log (N : ℝ)) := by
            field_simp
          rw [hlogN]
          field_simp
        rw [heq, abs_div, abs_div, abs_of_pos htpos, abs_of_pos hp1]
        calc (|log (p : ℝ) * Task363.localDensity N p / CN N *
              F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) / log (p : ℝ)) -
            c * F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (0 : ℝ)) / (p : ℝ)) /
              log (p : ℝ))| / (log (p : ℝ) / log N)) / ((p : ℝ) - 1)
            ≤ (η * (M + c) / (log (p : ℝ) / log N)) / ((p : ℝ) - 1) :=
              div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hnum htpos.le) hp1.le
          _ ≤ (η * (M + c) / kappa1) / ((p : ℝ) - 1) :=
              div_le_div_of_nonneg_right
                (div_le_div_of_nonneg_left (by positivity) hk htκ) hp1.le
          _ = (η * (M + c) / kappa1) * (1 / ((p : ℝ) - 1)) := by ring
    _ = (η * (M + c) / kappa1) *
        ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ kappa2),
          (1 / ((p : ℝ) - 1)) := by rw [Finset.mul_sum]
    _ ≤ (η * (M + c) / kappa1) * K :=
        mul_le_mul_of_nonneg_left (hMK N (by omega)) (by positivity)
    _ = ε := by
        have hη : η = ε * kappa1 / (K * (M + c)) := rfl
        rw [hη]
        have hKp : K ≠ 0 := by linarith
        have hMp : M + c ≠ 0 := by linarith
        have hkg : kappa1 ≠ 0 := by norm_num [kappa1]
        field_simp
        try ring

end LeanLab.ChenDoubleSieve.Task349

namespace LeanLab.ChenDoubleSieve.Task349
open Task275 Task348
open Wu04Functional (IsLinearSieve IsBuchstab)

/-! ## Pass 2026-11-19T02:10Z — the limit of coordinate one -/

/-- The variable weight `c F(1/(2t)-1)/t` is continuous on the exact band. -/
theorem b349v_weight_continuous (F : ℝ → ℝ) (hF : ContinuousOn F (Ioi (0 : ℝ))) :
    ContinuousOn (fun t : ℝ => (2 / exp eulerMascheroniConstant) * F (1 / (2 * t) - 1) / t)
      (Set.Icc kappa1 kappa2) := by
  have hk1 : 0 < kappa1 := by norm_num [kappa1]
  have htpos : ∀ t ∈ Set.Icc kappa1 kappa2, 0 < t := fun t ht => lt_of_lt_of_le hk1 ht.1
  have harg : ContinuousOn (fun t : ℝ => 1 / (2 * t) - 1) (Set.Icc kappa1 kappa2) := by
    fun_prop (disch := intro t ht; have := htpos t ht; positivity)
  have hFc : ContinuousOn (fun t : ℝ => F (1 / (2 * t) - 1)) (Set.Icc kappa1 kappa2) :=
    hF.comp harg (fun t ht => by
      have h := b349v_arg_mem ht
      exact lt_of_lt_of_le (by norm_num) h.1)
  exact (continuousOn_const.mul hFc).div continuousOn_id (fun t ht => (htpos t ht).ne')

/-- The loss free prime average of coordinate one has its exact integral limit. -/
theorem b349v_T_tendsto (F : ℝ → ℝ) (hF : ContinuousOn F (Ioi (0 : ℝ))) :
    Tendsto (fun N : ℕ => ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ kappa2),
        (2 / exp eulerMascheroniConstant) / (log (p : ℝ) / log N) *
          F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (0 : ℝ)) / (p : ℝ)) /
            log (p : ℝ)) / ((p : ℝ) - 1)) atTop
      (𝓝 ((2 / exp eulerMascheroniConstant) *
        ∫ t in kappa1..kappa2, F (1 / (2 * t) - 1) / t ^ 2)) := by
  have hκ : kappa1 < kappa2 := by norm_num [kappa1, kappa2]
  have hΨc : ContinuousOn
      (fun t : ℝ => (2 / exp eulerMascheroniConstant) * F (1 / (2 * t) - 1) / t)
      (Set.Icc kappa1 kappa2) := b349v_weight_continuous F hF
  have hband := b349_band_sum_recip_tendsto (σ := kappa2) hκ (by norm_num [kappa2])
    (fun t : ℝ => (2 / exp eulerMascheroniConstant) * F (1 / (2 * t) - 1) / t) hΨc
  have hsum : (fun N : ℕ => ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ kappa2),
        (2 / exp eulerMascheroniConstant) / (log (p : ℝ) / log N) *
          F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (0 : ℝ)) / (p : ℝ)) /
            log (p : ℝ)) / ((p : ℝ) - 1)) =ᶠ[atTop]
      (fun N : ℕ => ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ kappa2),
        ((2 / exp eulerMascheroniConstant) * F (1 / (2 * (log (p : ℝ) / log N)) - 1) /
          (log (p : ℝ) / log N)) / ((p : ℝ) - 1)) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    apply Finset.sum_congr rfl
    intro p hp
    have hpp := (Wu41.mem_PS.mp hp).1
    rw [b349v_level_zero hN hpp]
    ring
  have hint : (∫ t in kappa1..kappa2,
      ((2 / exp eulerMascheroniConstant) * F (1 / (2 * t) - 1) / t) / t) =
      (2 / exp eulerMascheroniConstant) *
        ∫ t in kappa1..kappa2, F (1 / (2 * t) - 1) / t ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    ring
  rw [hint] at hband
  exact hband.congr' hsum.symm

/-- The reciprocal coordinate substitution for the first upper integral. -/
theorem b349v_kernel_integral (F : ℝ → ℝ) (hF : ContinuousOn F (Ioi (0 : ℝ))) :
    (∫ t in kappa1..kappa2, F (1 / (2 * t) - 1) / t ^ 2) =
      2 * ∫ u in (1 / (2 * kappa2) - 1)..(1 / (2 * kappa1) - 1), F u := by
  let g : ℝ → ℝ := fun t => 1 / (2 * t) - 1
  let g' : ℝ → ℝ := fun t => -1 / (2 * t ^ 2)
  have hkle : kappa1 ≤ kappa2 := by norm_num [kappa1, kappa2]
  have htpos : ∀ t ∈ Set.uIcc kappa1 kappa2, 0 < t := by
    intro t ht
    rw [Set.uIcc_of_le hkle] at ht
    exact lt_of_lt_of_le (by norm_num [kappa1]) ht.1
  have hd : ∀ t ∈ Set.uIcc kappa1 kappa2, HasDerivAt g (g' t) t := by
    intro t ht
    have ht0 := (htpos t ht).ne'
    have h2t : 2 * t ≠ 0 := mul_ne_zero (by norm_num) ht0
    have hraw := ((hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_id t).const_mul 2) h2t).sub_const 1
    convert hraw using 1 <;> dsimp [g, g'] <;> field_simp <;> ring
  have hdc : ContinuousOn g' (Set.uIcc kappa1 kappa2) := by
    dsimp [g']
    fun_prop (disch := intro t ht; have := htpos t ht; positivity)
  have hFi : ContinuousOn F (g '' Set.uIcc kappa1 kappa2) := hF.mono (by
    rintro u ⟨t, ht, rfl⟩
    rw [Set.uIcc_of_le hkle] at ht
    have hr := b349v_arg_mem ht
    exact lt_of_lt_of_le (by norm_num) hr.1)
  have he := intervalIntegral.integral_comp_mul_deriv' hd hdc hFi
  calc (∫ t in kappa1..kappa2, F (1 / (2 * t) - 1) / t ^ 2)
      = (-2) * ∫ t in kappa1..kappa2, (F ∘ g) t * g' t := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro t ht
        have ht0 : t ≠ 0 := (htpos t ht).ne'
        dsimp [g, g']
        field_simp
        try ring
    _ = (-2) * ∫ u in g kappa1..g kappa2, F u := by rw [he]
    _ = 2 * ∫ u in g kappa2..g kappa1, F u := by
        rw [intervalIntegral.integral_symm (a := g kappa1) (b := g kappa2)]
        ring
    _ = _ := rfl

/-- Coordinate one of `basic_main_tendsto`. -/
theorem b349v_one_tendsto (F f ω : ℝ → ℝ) (h : IsLinearSieve F f) (B : ℝ) (hB : 0 < B) :
    Tendsto (fun N : ℕ => basicMain F B N 1 / Θ N) evenAtTop
      (𝓝 (integralTerms F f ω 1)) := by
  have hdiff : Tendsto (fun N : ℕ => basicMain F B N 1 / Θ N -
      ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ kappa2),
        (2 / exp eulerMascheroniConstant) / (log (p : ℝ) / log N) *
          F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (0 : ℝ)) / (p : ℝ)) /
            log (p : ℝ)) / ((p : ℝ) - 1)) evenAtTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨M, hM⟩ := b349v_approx F f h B hB (ε / 2) (by positivity)
    change ∀ᶠ N in atTop ⊓ principal {N : ℕ | Even N}, _
    rw [eventually_inf_principal]
    filter_upwards [eventually_ge_atTop M] with N hN hEven
    simpa only [Real.dist_eq, sub_zero] using (hM N hEven hN).trans_lt (by linarith)
  have hT := tendsto_inf_left (x₂ := principal {N : ℕ | Even N}) (b349v_T_tendsto F h.1)
  have hsum := hdiff.add hT
  have hlim : (0 : ℝ) + (2 / exp eulerMascheroniConstant) *
      (∫ t in kappa1..kappa2, F (1 / (2 * t) - 1) / t ^ 2) = integralTerms F f ω 1 := by
    rw [zero_add, b349v_kernel_integral F h.1]
    simp only [integralTerms]
    norm_num
    try ring
  rw [hlim] at hsum
  simpa only [Pi.sub_apply, Pi.add_apply, sub_add_cancel] using hsum

/-! ### Private helpers towards the leaf `basic_finite_upper` -/


private theorem b349a_step_deriv (A B a b : ℝ → ℝ) (hcA : ContinuousOn A (Set.Ioi 0))
    (hcB : ContinuousOn B (Set.Ioi 0))
    (m : ℝ) (hm : 2 ≤ m)
    (hd : ∀ x : ℝ, m < x → x < m + 1 → HasDerivAt (fun t => t * A t) (a (x - 1)) x)
    (hd' : ∀ x : ℝ, m < x → x < m + 1 → HasDerivAt (fun t => t * B t) (b (x - 1)) x)
    (hab : ∀ s : ℝ, 0 < s → s ≤ m → A s = B s ∧ a s = b s)
    (s : ℝ) (hs1 : m < s) (hs2 : s ≤ m + 1) : A s = B s := by
  set G : ℝ → ℝ := fun t => t * A t - t * B t with hG
  have hcont : ContinuousOn G (Set.Icc m s) := by
    have hsub : Set.Icc m s ⊆ Set.Ioi 0 := fun x hx => by
      simp only [Set.mem_Ioi]; linarith [hx.1]
    exact ((continuousOn_id.mul (hcA.mono hsub)).sub (continuousOn_id.mul (hcB.mono hsub)))
  have hder : ∀ x ∈ Set.Ioo m s, HasDerivAt G (a (x - 1) - b (x - 1)) x := by
    intro x hx
    exact (hd x hx.1 (lt_of_lt_of_le hx.2 hs2)).sub
      (hd' x hx.1 (lt_of_lt_of_le hx.2 hs2))
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope G (fun x => a (x - 1) - b (x - 1)) hs1 hcont hder
  have h0 : a (c - 1) - b (c - 1) = 0 := by
    rw [(hab (c - 1) (by linarith [hc.1]) (by linarith [hc.2])).2]; ring
  rw [h0] at hcs
  have hne : s - m ≠ 0 := by linarith
  have hGs : G s = G m := by
    have := hcs.symm
    rw [div_eq_zero_iff] at this
    rcases this with h | h
    · linarith
    · exact absurd h hne
  have hGm : G m = 0 := by
    simp only [hG]; rw [(hab m (by linarith) le_rfl).1]; ring
  have : s * (A s - B s) = 0 := by
    have := hGs.trans hGm; simp only [hG] at this; linarith
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · linarith

private theorem b349a_Fsieve_deriv {x : ℝ} (h2 : 2 < x) (h3 : x ≠ 3) (h5 : x < 5) :
    HasDerivAt (fun v : ℝ => v * LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve v)
      (LeanLab.AlmostPrimeSums.Decomp1527a.fsieve (x - 1)) x := by
  rcases lt_or_gt_of_ne h3 with hxlt | hxgt
  · have hfun : (fun v : ℝ => v * LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve v)
        =ᶠ[nhds x] fun _ => 2 * exp eulerMascheroniConstant := by
      filter_upwards [Ioo_mem_nhds h2 hxlt] with v hv
      rw [Set.mem_Ioo] at hv
      rw [LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve, if_pos (le_of_lt hv.2)]
      field_simp [show v ≠ 0 by linarith [hv.1]]
    have hd : HasDerivAt (fun _ : ℝ => 2 * exp eulerMascheroniConstant) 0 x :=
      hasDerivAt_const x _
    have hd' := hd.congr_of_eventuallyEq hfun
    have hzero : LeanLab.AlmostPrimeSums.Decomp1527a.fsieve (x - 1) = 0 := by
      rw [LeanLab.AlmostPrimeSums.Decomp1527a.fsieve, if_pos (by linarith : x - 1 ≤ 2)]
    rwa [hzero]
  · exact LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve_hasDerivAt x hxgt h5

private theorem b349a_fsieve_deriv {x : ℝ} (h2 : 2 < x) (h4 : x < 4) :
    HasDerivAt (fun v : ℝ => v * LeanLab.AlmostPrimeSums.Decomp1527a.fsieve v)
      (LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve (x - 1)) x :=
  LeanLab.AlmostPrimeSums.Decomp1527a.fsieve_hasDerivAt x h2 h4

private theorem b349a_pair_eq_Fsieve (F f : ℝ → ℝ) (h : IsLinearSieve F f) :
    ∀ s : ℝ, 0 < s → s ≤ 4 →
      F s = LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve s ∧
      f s = LeanLab.AlmostPrimeSums.Decomp1527a.fsieve s := by
  obtain ⟨hcF, hcf, hinit, hder⟩ := h
  have key : ∀ n : ℕ, n ≤ 2 → ∀ s : ℝ, 0 < s → s ≤ (n : ℝ) + 2 →
      F s = LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve s ∧
      f s = LeanLab.AlmostPrimeSums.Decomp1527a.fsieve s := by
    intro n
    induction n with
    | zero =>
      intro _ s hs0 hs2
      simp only [Nat.cast_zero, zero_add] at hs2
      obtain ⟨a1, a2⟩ := hinit s hs0 hs2
      refine ⟨?_, ?_⟩
      · rw [a1, LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve,
          if_pos (by linarith : s ≤ 3)]
      · rw [a2, LeanLab.AlmostPrimeSums.Decomp1527a.fsieve, if_pos hs2]
    | succ n ih =>
      intro hn s hs0 hs2
      by_cases hle : s ≤ (n : ℝ) + 2
      · exact ih (by omega) s hs0 hle
      · push_neg at hle
        have hm : (2 : ℝ) ≤ (n : ℝ) + 2 := by
          have := Nat.cast_nonneg (α := ℝ) n; linarith
        have hs3 : s ≤ ((n : ℝ) + 2) + 1 := by
          push_cast at hs2; linarith
        have hFder : ∀ x : ℝ, (n : ℝ) + 2 < x → x < (n : ℝ) + 2 + 1 →
            HasDerivAt (fun t : ℝ => t * LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve t)
              (LeanLab.AlmostPrimeSums.Decomp1527a.fsieve (x - 1)) x := by
          intro x hx1 hx2
          refine b349a_Fsieve_deriv (by linarith [hx1]) ?_ ?_
          · rcases n with _ | n
            · have : x < 3 := by push_cast at hx2; linarith
              linarith
            · have hxgt : 3 < x := by
                push_cast at hx1
                have := Nat.cast_nonneg (α := ℝ) n
                linarith
              linarith
          · have hnR : (n : ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
            push_cast at hx2; linarith
        have hfder : ∀ x : ℝ, (n : ℝ) + 2 < x → x < (n : ℝ) + 2 + 1 →
            HasDerivAt (fun t : ℝ => t * LeanLab.AlmostPrimeSums.Decomp1527a.fsieve t)
              (LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve (x - 1)) x := by
          intro x hx1 hx2
          have hnR : (n : ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
          have hx4 : x < 4 := by push_cast at hx2; linarith
          exact b349a_fsieve_deriv (by linarith [hx1]) hx4
        have hstepF := b349a_step_deriv F LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve f
            LeanLab.AlmostPrimeSums.Decomp1527a.fsieve hcF
            LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve_continuousOn
            ((n : ℝ) + 2) hm
            (fun x hx1 hx2 => (hder x (by linarith [hx1])).1)
            hFder
            (fun t ht0 htm => ih (by omega) t ht0 htm)
            s hle hs3
        refine ⟨hstepF, ?_⟩
        exact b349a_step_deriv f LeanLab.AlmostPrimeSums.Decomp1527a.fsieve F
            LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve hcf
            LeanLab.AlmostPrimeSums.Decomp1527a.fsieve_continuousOn
            ((n : ℝ) + 2) hm
            (fun x hx1 hx2 => (hder x (by linarith [hx1])).2)
            hfder
            (fun t ht0 htm => by
              obtain ⟨h1, h2⟩ := ih (by omega) t ht0 htm
              exact ⟨h2, h1⟩)
            s hle hs3
  exact fun s hs0 hs4 => key 2 le_rfl s hs0 (by norm_num at hs4 ⊢; linarith)

private theorem b349a_F_eq_Fsieve (F f : ℝ → ℝ) (h : IsLinearSieve F f)
    {s : ℝ} (hs0 : 0 < s) (hs5 : s ≤ 5) :
    F s = LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve s := by
  rcases le_or_gt s 4 with h4 | h4
  · exact (b349a_pair_eq_Fsieve F f h s hs0 h4).1
  · exact b349a_step_deriv F LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve f
      LeanLab.AlmostPrimeSums.Decomp1527a.fsieve h.1
      LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve_continuousOn
      4 (by norm_num)
      (fun x hx1 hx2 => (h.2.2.2 x (by linarith [hx1])).1)
      (fun x hx1 hx2 => b349a_Fsieve_deriv (by linarith [hx1]) (by linarith) (by linarith))
      (fun t ht0 ht4 => b349a_pair_eq_Fsieve F f h t ht0 ht4)
      s h4 (by linarith [hs5])

private lemma b349a_theta_finset (N : ℕ) :
    (Finset.Icc 1 N).filter (fun n : ℕ => n % 1 = 1 % 1 ∧ n.Prime)
      = (Finset.Ioc 0 N).filter Nat.Prime := by
  have h1 : (Finset.Icc 1 N : Finset ℕ) = Finset.Ioc 0 N := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [h1]
  refine Finset.filter_congr ?_
  intro n _
  simp [Nat.mod_one]

/-- `thetaAP` at modulus one is Chebyshev's theta. -/
private lemma b349a_thetaAP_one_one (N : ℕ) :
    LeanLab.PNTPort.BVMax.thetaAP (N : ℝ) 1 1 = Chebyshev.theta (N : ℝ) := by
  unfold LeanLab.PNTPort.BVMax.thetaAP LeanLab.PNTPort.BVMax.thetaN Chebyshev.theta
  rw [Nat.floor_natCast]
  rw [b349a_theta_finset N]

/-- `piAP` at modulus one is the prime counting function. -/
private lemma b349a_piAP_one_one (N : ℕ) :
    LeanLab.PNTPort.BVMax.piAP (N : ℝ) 1 1 = (Nat.primeCounting N : ℝ) := by
  unfold LeanLab.PNTPort.BVMax.piAP LeanLab.PNTPort.BVMax.piN
  rw [Nat.floor_natCast]
  have h1 : (Finset.Icc 1 N).filter (fun n : ℕ => n % 1 = 1 % 1 ∧ n.Prime)
      = (Finset.Icc 1 N).filter Nat.Prime := by
    refine Finset.filter_congr ?_
    intro n _
    simp [Nat.mod_one]
  rw [h1, ← Nat.primesLE_eq_filter_Icc_one, Nat.primesLE_card_eq_primeCounting]

/-- The level of distribution of the imported Bombieri Vinogradov bound is reached. -/
private lemma b349a_eventually_sqrt_div_log_rpow_ge_one (B : ℝ) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ Real.sqrt x / Real.log x ^ B := by
  have hlit : (fun x : ℝ => Real.log x ^ B) =o[atTop] (fun x : ℝ => x ^ (1 / 2 : ℝ)) :=
    isLittleO_log_rpow_rpow_atTop B (by norm_num)
  have hdiv : Tendsto (fun x : ℝ => Real.log x ^ B / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    hlit.tendsto_div_nhds_zero
  have hlt : ∀ᶠ x : ℝ in atTop, Real.log x ^ B / x ^ (1 / 2 : ℝ) < 1 / 2 :=
    hdiv.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hlt, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hlog : 0 < Real.log x := Real.log_pos hx1
  have hlogB : 0 < Real.log x ^ B := Real.rpow_pos_of_pos hlog B
  have hxpos : 0 < x := by linarith
  have hspos : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hxpos _
  have hsq : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
  rw [hsq, le_div_iff₀ hlogB]
  have := (div_lt_iff₀ hspos).mp hx
  linarith

/-- The prime number theorem with a `theta` error, from the imported Bombieri
Vinogradov bound at modulus one. -/
private lemma b349a_theta_sub_x (A : ℝ) (hA : 0 < A) : ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ,
    ∀ x : ℝ, 2 ≤ x → 1 ≤ Real.sqrt x / Real.log x ^ B → ∀ y : ℝ, 0 ≤ y → y ≤ x →
      |LeanLab.PNTPort.BVMax.thetaAP y 1 1 - y| ≤ K * x / Real.log x ^ A := by
  obtain ⟨B, hB, K, hK⟩ := LeanLab.PNTPort.BVMax.bvTheta A hA
  refine ⟨B, hB, K, fun x hx hQ y hy hyx => ?_⟩
  have h := hK x hx (fun _ => 1) (fun q => Nat.coprime_one_left q) (fun _ => y)
    (fun _ => ⟨hy, hyx⟩)
  have h1 : 1 ∈ Finset.Icc 1 ⌊Real.sqrt x / Real.log x ^ B⌋₊ := by
    rw [Finset.mem_Icc]
    exact ⟨le_rfl, Nat.le_floor (by simpa using hQ)⟩
  have := Finset.single_le_sum
    (f := fun q => |LeanLab.PNTPort.BVMax.thetaAP y q 1 - y / q.totient|)
    (fun _ _ => abs_nonneg _) h1
  simp only [Nat.totient_one, Nat.cast_one, div_one] at this
  exact this.trans h

/-- The prime number theorem error for `Nat.primeCounting` at scale `log N`. -/
private lemma b349a_pi_error_bound :
    ∃ M : ℝ, ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      |1 - (Nat.primeCounting N : ℝ) * Real.log N / N| ≤ M / Real.log N := by
  obtain ⟨B, hB, K, hK⟩ := b349a_theta_sub_x 2 (by norm_num)
  obtain ⟨c, hc⟩ := Asymptotics.IsBigO.bound Chebyshev.primeCounting_sub_theta_div_log_isBigO
  have hall : ∀ᶠ x : ℝ in atTop,
      ‖(Nat.primeCounting ⌊x⌋₊ : ℝ) - Chebyshev.theta x / Real.log x‖ ≤
          c * ‖x / Real.log x ^ 2‖ ∧
        1 ≤ Real.sqrt x / Real.log x ^ B ∧ 2 ≤ x :=
    hc.and ((b349a_eventually_sqrt_div_log_rpow_ge_one B).and (eventually_ge_atTop 2))
  obtain ⟨X, hX⟩ := eventually_atTop.1 hall
  refine ⟨|c| + |K| + 1, ⌈X⌉₊ + 3, fun N hN => ?_⟩
  have hN3 : 3 ≤ N := by omega
  have hXN : X ≤ (N : ℝ) := by
    have h1 : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
    have h2 : (⌈X⌉₊ : ℝ) ≤ (N : ℝ) := by
      have h3 : ⌈X⌉₊ ≤ N := by omega
      exact_mod_cast h3
    linarith
  obtain ⟨h1, h2, h3⟩ := hX (N : ℝ) hXN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlog1 : 1 ≤ Real.log (N : ℝ) := by
    have h4 : Real.log 3 ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hN3)
    have h5 : (1 : ℝ) < Real.log 3 := lt_trans (by norm_num) Real.log_three_gt_d9
    linarith
  have hSnn : 0 ≤ (N : ℝ) / Real.log (N : ℝ) ^ 2 := by positivity
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hlogne : Real.log (N : ℝ) ≠ 0 := hlogpos.ne'
  have hb1 : |(Nat.primeCounting N : ℝ) - Chebyshev.theta (N : ℝ) / Real.log (N : ℝ)| ≤
      |c| * ((N : ℝ) / Real.log (N : ℝ) ^ 2) := by
    rw [Nat.floor_natCast, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hSnn] at h1
    have hc2 : c ≤ |c| := le_abs_self c
    nlinarith
  have hb2 : |Chebyshev.theta (N : ℝ) - (N : ℝ)| ≤
      K * (N : ℝ) / Real.log (N : ℝ) ^ 2 := by
    have h := hK (N : ℝ) (by exact_mod_cast (show 2 ≤ N by omega)) h2 (N : ℝ)
      hNpos.le (le_refl _)
    rw [b349a_thetaAP_one_one N] at h
    have h2 : K * (N : ℝ) / Real.log (N : ℝ) ^ (2 : ℝ) = K * (N : ℝ) / Real.log (N : ℝ) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rwa [h2] at h
  have hb2N : |Chebyshev.theta (N : ℝ) - (N : ℝ)| / (N : ℝ) ≤ |K| / Real.log (N : ℝ) := by
    have hstep : |Chebyshev.theta (N : ℝ) - (N : ℝ)| / (N : ℝ) ≤
        K * (N : ℝ) / Real.log (N : ℝ) ^ 2 / (N : ℝ) :=
      div_le_div_of_nonneg_right hb2 hNpos.le
    have e1 : K * (N : ℝ) / Real.log (N : ℝ) ^ 2 / (N : ℝ) =
        K / Real.log (N : ℝ) ^ 2 := by
      field_simp
      try ring
    have e2 : K / Real.log (N : ℝ) ^ 2 ≤ |K| / Real.log (N : ℝ) := by
      have h2' : K / Real.log (N : ℝ) ^ 2 ≤ |K| / Real.log (N : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (le_abs_self K) (by positivity)
      have h3 : |K| / Real.log (N : ℝ) ^ 2 ≤ |K| / Real.log (N : ℝ) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < Real.log (N : ℝ) ^ 2)]
        have e3 : |K| / Real.log (N : ℝ) * Real.log (N : ℝ) ^ 2 =
            |K| * Real.log (N : ℝ) := by
          field_simp
          try ring
        rw [e3]
        nlinarith [abs_nonneg K]
      linarith
    rw [e1] at hstep
    linarith
  have hp1 : |(Nat.primeCounting N : ℝ) - Chebyshev.theta (N : ℝ) / Real.log (N : ℝ)| *
      (Real.log (N : ℝ) / (N : ℝ)) ≤ |c| / Real.log (N : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hb1 (by positivity : (0 : ℝ) ≤ Real.log (N : ℝ) / (N : ℝ))
    have e : |c| * ((N : ℝ) / Real.log (N : ℝ) ^ 2) * (Real.log (N : ℝ) / (N : ℝ)) =
        |c| / Real.log (N : ℝ) := by
      field_simp
      try ring
    rw [e] at h
    exact h
  have hp2 : |(Chebyshev.theta (N : ℝ) - (N : ℝ)) / Real.log (N : ℝ)| *
      (Real.log (N : ℝ) / (N : ℝ)) ≤ |K| / Real.log (N : ℝ) := by
    have e : |(Chebyshev.theta (N : ℝ) - (N : ℝ)) / Real.log (N : ℝ)| *
        (Real.log (N : ℝ) / (N : ℝ)) = |Chebyshev.theta (N : ℝ) - (N : ℝ)| / (N : ℝ) := by
      rw [abs_div, abs_of_pos hlogpos]
      field_simp
    rw [e]
    exact hb2N
  have hid : 1 - (Nat.primeCounting N : ℝ) * Real.log N / N =
      -(((Nat.primeCounting N : ℝ) - Chebyshev.theta (N : ℝ) / Real.log (N : ℝ)) +
        (Chebyshev.theta (N : ℝ) - (N : ℝ)) / Real.log (N : ℝ)) *
        (Real.log (N : ℝ) / (N : ℝ)) := by
    field_simp
    try ring
  have hfinal : |c| / Real.log (N : ℝ) + |K| / Real.log (N : ℝ) ≤
      (|c| + |K| + 1) / Real.log (N : ℝ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hlogpos.le
  rw [hid, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < Real.log (N : ℝ) / (N : ℝ))]
  have hstep : |(Nat.primeCounting N : ℝ) - Chebyshev.theta (N : ℝ) / Real.log (N : ℝ) +
      (Chebyshev.theta (N : ℝ) - (N : ℝ)) / Real.log (N : ℝ)| *
      (Real.log (N : ℝ) / (N : ℝ)) ≤
      (|(Nat.primeCounting N : ℝ) - Chebyshev.theta (N : ℝ) / Real.log (N : ℝ)| +
        |(Chebyshev.theta (N : ℝ) - (N : ℝ)) / Real.log (N : ℝ)|) *
        (Real.log (N : ℝ) / (N : ℝ)) :=
    mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)
  nlinarith [hstep, hp1, hp2, hfinal]

/-- Helper, AI wrote it in S146: a local Mertens factor at a prime is at least one. -/
private lemma b349a_card_eq_primeCounting (N : ℕ) :
    (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) = (Nat.primeCounting N : ℝ) := by
  rw [← Nat.primesLE_eq_filter_range N, Nat.primesLE_card_eq_primeCounting N]

private theorem b349a_pi_upper_eventually (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) ≤
        (1 + ε) * (N : ℝ) / Real.log N := by
  obtain ⟨M, N0, hM⟩ := b349a_pi_error_bound
  have hlogtop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbig : ∀ᶠ N : ℕ in atTop,
      max 1 (max M 0 / ε) ≤ Real.log (N : ℝ) :=
    hlogtop.eventually_ge_atTop _
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 (hbig.and (eventually_ge_atTop 2))
  refine ⟨max N0 (max N1 2), fun N hN => ?_⟩
  have hN0 : N0 ≤ N := le_trans (le_max_left _ _) hN
  have hN1' : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN2 : 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  obtain ⟨hlogbig, _⟩ := hN1 N hN1'
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ) := le_trans (le_max_left _ _) hlogbig
  have hlogpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hlog1
  have hquot : max M 0 / Real.log (N : ℝ) ≤ ε := by
    have hle : max M 0 / ε ≤ Real.log (N : ℝ) := le_trans (le_max_right _ _) hlogbig
    rw [div_le_iff₀ hlogpos]
    calc max M 0 = ε * (max M 0 / ε) := by field_simp
      _ ≤ ε * Real.log (N : ℝ) := mul_le_mul_of_nonneg_left hle hε.le
  have hMle : M / Real.log (N : ℝ) ≤ max M 0 / Real.log (N : ℝ) :=
    div_le_div_of_nonneg_right (le_max_left M 0) hlogpos.le
  have hle : (Nat.primeCounting N : ℝ) * Real.log N / (N : ℝ) ≤ 1 + ε := by
    have habs := (abs_le.mp (hM N hN0)).1
    linarith
  have hmul : (Nat.primeCounting N : ℝ) * Real.log (N : ℝ) ≤ (1 + ε) * (N : ℝ) :=
    (div_le_iff₀ hNpos).mp hle
  have hgoal : (Nat.primeCounting N : ℝ) ≤ (1 + ε) * (N : ℝ) / Real.log N :=
    (le_div_iff₀ hlogpos).mpr hmul
  rw [b349a_card_eq_primeCounting N]
  exact hgoal

private lemma b349a_fac_ge_one {p : ℝ} (hp : 2 ≤ p) : 1 ≤ (1 - 1 / p)⁻¹ := by
  have h1 : 0 < 1 - 1 / p := by
    have : 1 / p ≤ 1 / 2 := by gcongr
    linarith
  have h2 : 1 - 1 / p ≤ 1 := by
    have : 0 ≤ 1 / p := by positivity
    linarith
  exact one_le_inv₀ h1 |>.mpr h2

/-- Helper, AI wrote it in S146: `(1 - 1/q)⁻¹ ≤ exp(2/log w)` for `2 ≤ w ≤ q`. -/
private lemma b349a_fac_le_exp {q w : ℝ} (hw : 2 ≤ w) (hq : w ≤ q) : (1 - 1 / q)⁻¹ ≤ exp (2 / log w) := by
  have hq2 : 2 ≤ q := le_trans hw hq
  have hqp : 0 < q - 1 := by linarith
  have heq : (1 - 1 / q)⁻¹ = 1 + 1 / (q - 1) := by
    field_simp
    ring
  rw [heq]
  have hx := add_one_le_exp (1 / (q - 1))
  refine le_trans (by rw [add_comm]; exact hx) (exp_le_exp.mpr ?_)
  have hlw : 0 < log w := log_pos (by linarith)
  have hlw2 : log w ≤ w - 1 := by
    have := log_le_sub_one_of_pos (show 0 < w by linarith); linarith
  rw [div_le_div_iff₀ hqp hlw]
  nlinarith

/-- Helper, AI wrote it in S146: `exp t ≤ 1 + exp c * t` for `0 ≤ t ≤ c`. -/
private lemma b349a_exp_le_one_add {t c : ℝ} (ht : 0 ≤ t) (htc : t ≤ c) : exp t ≤ 1 + exp c * t := by
  have h1 := add_one_le_exp (-t)
  have h2 : exp (-t) * exp t = 1 := by rw [← exp_add]; simp
  have h3 : exp t ≤ exp c := exp_le_exp.mpr htc
  have h4 : 0 < exp t := exp_pos t
  nlinarith

/-- LEAF: Mertens' third theorem in block form, Iwaniec Kowalski equation 6.34 with
`g(p) = 1/p`, Mertens 1874, restricted to any finite set of primes in `[w, w')`; the local
factors are at least `1`, so it follows from the full block, compare the PROVED
`LeanLab.AlmostPrimes.Decomp1528b.mertens3_block` up to endpoint conventions and the bound
`exp(c/log w) ≤ 1 + K/log w`. Class MEDIUM. -/
private theorem b349a_mertens_block_subset :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Finset ℕ) (w w' : ℝ), 2 ≤ w → w < w' →
      (∀ p ∈ S, p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < w') →
      ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ≤ log w' / log w * (1 + K / log w) := by
  have hL2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨exp (7 / log 2) * 7, by positivity, fun S w w' hw hww' hS => ?_⟩
  have hw0 : 0 < w := by linarith
  have hlw : 0 < log w := log_pos (by linarith)
  have hlw' : 0 < log w' := log_pos (by linarith)
  set T := (Finset.Ioc ⌊w⌋₊ ⌊w'⌋₊).filter Nat.Prime with hT
  set q : ℕ := ⌈w⌉₊ with hq
  have hwq : w ≤ (q : ℝ) := Nat.le_ceil w
  have hq2 : (2 : ℝ) ≤ q := le_trans hw hwq
  -- S ⊆ insert q T
  have hsub : S ⊆ insert q T := by
    intro p hp
    obtain ⟨hpp, hwp, hpw'⟩ := hS p hp
    rcases eq_or_ne p q with h | h
    · rw [h]; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hpp⟩
      · have hqp : q ≤ p := Nat.ceil_le.mpr hwp
        have hqp' : q < p := lt_of_le_of_ne hqp (Ne.symm h)
        have : ⌊w⌋₊ ≤ q := Nat.floor_le_ceil w
        omega
      · exact Nat.le_floor hpw'.le
  have hge : ∀ p ∈ insert q T, 1 ≤ (1 - 1 / (p : ℝ))⁻¹ := by
    intro p hp
    rcases Finset.mem_insert.mp hp with h | h
    · rw [h]; exact b349a_fac_ge_one hq2
    · exact b349a_fac_ge_one (by exact_mod_cast (Finset.mem_filter.mp h).2.two_le)
  have h1 : ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ≤ ∏ p ∈ insert q T, (1 - 1 / (p : ℝ))⁻¹ :=
    prod_le_prod_of_subset_of_one_le₀ hsub
      (fun p hp => le_trans zero_le_one (hge p (hsub hp))) (fun p hp _ => hge p hp)
  have hTnn : 0 ≤ ∏ p ∈ T, (1 - 1 / (p : ℝ))⁻¹ :=
    prod_nonneg fun p hp => le_trans zero_le_one (hge p (Finset.mem_insert_of_mem hp))
  have h2 : ∏ p ∈ insert q T, (1 - 1 / (p : ℝ))⁻¹ ≤
      (1 - 1 / (q : ℝ))⁻¹ * ∏ p ∈ T, (1 - 1 / (p : ℝ))⁻¹ := by
    by_cases hqT : q ∈ T
    · rw [Finset.insert_eq_of_mem hqT]
      exact le_mul_of_one_le_left hTnn (b349a_fac_ge_one hq2)
    · rw [Finset.prod_insert hqT]
  -- Mertens block
  have hM := LeanLab.AlmostPrimes.Decomp1528b.mertens3_block hw hww'.le
  set A := ∏ p ∈ T, (1 - (1 : ℝ) / p) with hA
  have hApos : 0 < A := prod_pos fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := by gcongr
    linarith
  have hfl : (w / 2) ≤ (⌊w⌋₊ : ℝ) := by
    have h := Nat.lt_floor_add_one w
    have : (1 : ℝ) ≤ ⌊w⌋₊ := by exact_mod_cast Nat.le_floor (by norm_num; linarith)
    linarith
  have hE : 4 / log w + 1 / (2 * (⌊w⌋₊ : ℝ)) ≤ 5 / log w := by
    have hlw2 : log w ≤ w - 1 := by
      have := log_le_sub_one_of_pos hw0; linarith
    have : 1 / (2 * (⌊w⌋₊ : ℝ)) ≤ 1 / log w := by
      apply one_div_le_one_div_of_le hlw; linarith
    have e : 5 / log w = 4 / log w + 1 / log w := by ring
    linarith
  have hlogA : -(log (log w') - log (log w)) - 5 / log w ≤ log A := by
    have := (abs_le.mp hM).1; linarith
  have hTinv : ∏ p ∈ T, (1 - 1 / (p : ℝ))⁻¹ = A⁻¹ := by
    rw [hA, prod_inv_distrib]
  have h3 : A⁻¹ ≤ log w' / log w * exp (5 / log w) := by
    rw [← exp_log hApos, ← exp_neg]
    calc exp (-log A) ≤ exp (log (log w') - log (log w) + 5 / log w) := exp_le_exp.mpr (by linarith)
      _ = log w' / log w * exp (5 / log w) := by
        rw [exp_add, exp_sub, exp_log hlw', exp_log hlw]
  have hq3 := b349a_fac_le_exp hw hwq
  have ht0 : 0 ≤ 7 / log w := by positivity
  have htc : 7 / log w ≤ 7 / log 2 := by
    gcongr
  have h4 := b349a_exp_le_one_add ht0 htc
  have hratio : 0 ≤ log w' / log w := by positivity
  calc ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ≤ (1 - 1 / (q : ℝ))⁻¹ * ∏ p ∈ T, (1 - 1 / (p : ℝ))⁻¹ :=
        h1.trans h2
    _ ≤ exp (2 / log w) * (log w' / log w * exp (5 / log w)) := by
        rw [hTinv]
        exact mul_le_mul hq3 h3 (inv_nonneg.mpr hApos.le) (exp_pos _).le
    _ = log w' / log w * exp (7 / log w) := by
        rw [mul_left_comm, ← exp_add]; congr 2; ring
    _ ≤ log w' / log w * (1 + exp (7 / log 2) * 7 / log w) := by
        apply mul_le_mul_of_nonneg_left _ hratio
        calc exp (7 / log w) ≤ 1 + exp (7 / log 2) * (7 / log w) := h4
          _ = 1 + exp (7 / log 2) * 7 / log w := by ring

/-- LEAF: the tail of the convergent product `∏_{p ≥ w, p > 2} (1 + 1/(p(p-2)))` is
`1 + O(1/w)`, hence `1 + O(1/log w)`, Halberstam Richert p. 142 remark on `Ω₂(1)`, for any
finite set of odd primes at least `w`. Class EASY. -/
private theorem b349a_extra_factor_tail :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Finset ℕ) (w : ℝ), 2 ≤ w →
      (∀ p ∈ S, p.Prime ∧ 2 < p ∧ w ≤ (p : ℝ)) →
      ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤ 1 + K / log w := by
  refine ⟨6, by norm_num, fun S w hw hS => ?_⟩
  set a : ℕ := max 3 ⌈w⌉₊ with ha
  have ha3 : 3 ≤ a := le_max_left _ _
  have hwa : w ≤ (a : ℝ) := le_trans (Nat.le_ceil w) (by exact_mod_cast le_max_right _ _)
  set b : ℕ := S.sup id + 1 with hb
  -- each element lies in Ico a (a + b)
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
  have : 2 * T ≤ 6 / log w := by
    have : T ≤ 3 / log w := by linarith
    calc 2 * T ≤ 2 * (3 / log w) := by linarith
      _ = 6 / log w := by ring
  linarith

/-- The local identity `(1 - 1/(p-1))⁻¹ = (1 - 1/p)⁻¹ (1 + 1/(p(p-2)))` for `p ≥ 3`. -/
private theorem b349a_local_factor_split {p : ℝ} (hp : 3 ≤ p) :
    (1 - 1 / (p - 1))⁻¹ = (1 - 1 / p)⁻¹ * (1 + 1 / (p * (p - 2))) := by
  have h1 : p - 1 ≠ 0 := by intro h; linarith
  have h2 : p - 2 ≠ 0 := by intro h; linarith
  have h0 : p ≠ 0 := by intro h; linarith
  have h3 : 1 - 1 / (p - 1) = (p - 2) / (p - 1) := by field_simp; ring
  have h4 : 1 - 1 / p = (p - 1) / p := by field_simp
  rw [h3, h4, inv_div, inv_div]
  field_simp
  ring

private theorem b349a_mertens_K :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Finset ℕ) (w w' : ℝ), 2 ≤ w → w < w' →
      (∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < w') →
      ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤ log w' / log w * (1 + K / log w) := by
  obtain ⟨K1, hK1, hM⟩ := b349a_mertens_block_subset
  obtain ⟨K2, hK2, hE⟩ := b349a_extra_factor_tail
  refine ⟨K1 + K2 + K1 * K2 / log 2, by positivity, fun S w w' hw hww' hS => ?_⟩
  have hsplit : ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ =
      (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) * ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
    exact b349a_local_factor_split h3
  have hA := hM S w w' hw hww' (fun p hp => ⟨(hS p hp).1, (hS p hp).2.2⟩)
  have hB := hE S w hw (fun p hp => ⟨(hS p hp).1, (hS p hp).2.1, (hS p hp).2.2.1⟩)
  have hBnn : 0 ≤ ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
    refine Finset.prod_nonneg fun p hp => ?_
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
    have : 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 2)) := by
      apply div_nonneg zero_le_one; nlinarith
    linarith
  have hL2 : 0 < log 2 := log_pos (by norm_num)
  have hLw : log 2 ≤ log w := log_le_log (by norm_num) hw
  have hL : 0 < log w := lt_of_lt_of_le hL2 hLw
  have hL' : 0 < log w' := log_pos (by linarith)
  have hR1 : 0 ≤ log w' / log w * (1 + K1 / log w) := by positivity
  rw [hsplit]
  calc (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) * ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))
      ≤ (log w' / log w * (1 + K1 / log w)) * (1 + K2 / log w) :=
        mul_le_mul hA hB hBnn hR1
    _ ≤ log w' / log w * (1 + (K1 + K2 + K1 * K2 / log 2) / log w) := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hq : K1 * K2 / log w / log w ≤ K1 * K2 / log 2 / log w := by
          apply div_le_div_of_nonneg_right _ hL.le
          exact div_le_div_of_nonneg_left (by positivity) hL2 hLw
        have : (1 + K1 / log w) * (1 + K2 / log w) =
            1 + (K1 + K2) / log w + K1 * K2 / log w / log w := by
          field_simp; ring
        rw [this]
        have : 1 + (K1 + K2 + K1 * K2 / log 2) / log w =
            1 + (K1 + K2) / log w + K1 * K2 / log 2 / log w := by
          field_simp; ring
        rw [this]; linarith

private theorem b349a_PS_squarefree (N : ℕ) (w z : ℝ) :
    Squarefree (∏ q ∈ Wu41.PS N w z, q) := by
  classical
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (Wu41.mem_PS.mp hp).1 (Wu41.mem_PS.mp hq).1).mpr hpq)
  · intro p hp
    exact (Wu41.mem_PS.mp hp).1.squarefree

private theorem b349a_PS_primeFactors (N : ℕ) (w z : ℝ) :
    (∏ q ∈ Wu41.PS N w z, q).primeFactors = Wu41.PS N w z := by
  classical
  exact Nat.primeFactors_prod (fun p hp => (Wu41.mem_PS.mp hp).1)

private theorem b349a_coprime_prod_PS_iff (N a : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    Nat.Coprime (∏ q ∈ Wu41.PS N 0 z, q) a ↔ Wu41.Sifted N z a := by
  rw [Nat.coprime_prod_left_iff]
  constructor
  · intro h q hq hqz hqN
    have hqcopN : q.Coprime N := (Nat.Prime.coprime_iff_not_dvd hq).mpr hqN
    have hqmem : q ∈ Wu41.PS N 0 z :=
      Wu41.mem_PS.mpr ⟨hq, by positivity, hqz, hqcopN⟩
    exact (Nat.Prime.coprime_iff_not_dvd hq).mp (h q hqmem)
  · intro h q hqmem
    obtain ⟨hq, -, hqz, hcopN⟩ := Wu41.mem_PS.mp hqmem
    have hqN : ¬ q ∣ N := (Nat.Prime.coprime_iff_not_dvd hq).mp hcopN
    exact (Nat.Prime.coprime_iff_not_dvd hq).mpr (h q hq hqz hqN)

private theorem b349a_PS_three_le {N p : ℕ} {w z : ℝ} (hEven : Even N)
    (hp : p ∈ Wu41.PS N w z) : 3 ≤ p := by
  obtain ⟨hpp, -, -, hcop⟩ := Wu41.mem_PS.mp hp
  have hne2 : p ≠ 2 := by
    intro h; subst p
    exact (Nat.prime_two.coprime_iff_not_dvd.mp hcop) hEven.two_dvd
  have h2 := hpp.two_le
  omega

private theorem b349a_LinearDensity_of_PS (K : ℝ)
    (hK : ∀ (S : Finset ℕ) (w w' : ℝ), 2 ≤ w → w < w' →
      (∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < w') →
      ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤ log w' / log w * (1 + K / log w)) :
    ∀ (s : BoundingSieve) (N : ℕ) (z : ℝ), Even N →
      s.prodPrimes = ∏ q ∈ Wu41.PS N 0 z, q →
      (∀ q ∈ s.prodPrimes.primeFactors, s.nu q = 1 / ((q : ℝ) - 1)) →
      LeanLab.AlmostPrimeSums.Decomp1527b.LinearDensity s K := by
  intro s N z hEven hP hnu w w' hw hww'
  set S := s.prodPrimes.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < w')
  have hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < w' := by
    intro p hp
    obtain ⟨hp1, hp2, hp3⟩ := Finset.mem_filter.mp hp
    have hpP : p ∈ (∏ q ∈ Wu41.PS N 0 z, q).primeFactors := by
      rw [← hP]; exact hp1
    have hpPS : p ∈ Wu41.PS N 0 z := by
      rw [b349a_PS_primeFactors N 0 z] at hpP; exact hpP
    exact ⟨Nat.prime_of_mem_primeFactors hp1, b349a_PS_three_le hEven hpPS, hp2, hp3⟩
  have hprod : ∏ p ∈ S, (1 - s.nu p)⁻¹ = ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [hnu p (Finset.mem_filter.mp hp).1]
  show ∏ p ∈ S, (1 - s.nu p)⁻¹ ≤ log w' / log w * (1 + K / log w)
  rw [hprod]
  exact hK S w w' hw hww' hS


private theorem b349a_Fsieve_pos {s : ℝ} (hs1 : 1 ≤ s) (hs5 : s ≤ 5) :
    0 < LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve s := by
  rw [LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve]
  split_ifs with h3
  · have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs1
    positivity
  · push_neg at h3
    have hs0 : 0 < s := by linarith
    have hfac : 0 < 2 * exp eulerMascheroniConstant / s := by positivity
    have hint : 0 ≤ ∫ t in (2 : ℝ)..(s - 1), log (t - 1) / t := by
      apply intervalIntegral.integral_nonneg (by linarith : (2 : ℝ) ≤ s - 1)
      intro t ht
      have ht1 : (1 : ℝ) ≤ t - 1 := by linarith [ht.1]
      have htpos : 0 < t := by linarith [ht.1]
      exact div_nonneg (Real.log_nonneg ht1) htpos.le
    nlinarith

private theorem b349a_Fsieve_bounds :
    ∃ M : ℝ, 0 < M ∧ ∀ s : ℝ, 1 ≤ s → s ≤ 5 →
      |LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve s| ≤ M := by
  have hc : ContinuousOn LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve (Set.Icc (1 : ℝ) 5) :=
    LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve_continuousOn.mono (by
      intro x hx
      exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hx.1)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max C 0 + 1, by positivity, fun s hs1 hs5 => ?_⟩
  have h := hC s ⟨hs1, hs5⟩
  rw [Real.norm_eq_abs] at h
  linarith [le_max_left C 0]

private theorem b349a_absorb_main (Xπ XN Fv δ η M ε V : ℝ)
    (hXπ : 0 ≤ Xπ) (hXN : 0 ≤ XN) (hV : 0 ≤ V)
    (hFle : Fv ≤ M) (hδ : 0 ≤ δ) (hδη : δ ≤ η / 2)
    (hη : 0 < η) (hXle : Xπ ≤ (1 + ε) * XN)
    (hε : 0 ≤ ε) (hεmul : ε * (M + η / 2) ≤ η / 2)
    (hFη : 0 ≤ Fv + η / 2) :
    Xπ * (V * (Fv + δ)) ≤ XN * (V * (Fv + η)) := by
  have hstep1 : Xπ * (V * (Fv + δ)) ≤ Xπ * (V * (Fv + η / 2)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith) hV) hXπ
  have hstep2 : Xπ * (V * (Fv + η / 2)) ≤ ((1 + ε) * XN) * (V * (Fv + η / 2)) :=
    mul_le_mul_of_nonneg_right hXle (mul_nonneg hV hFη)
  have hεF : ε * (Fv + η / 2) ≤ ε * (M + η / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hε
  have h4 : (1 + ε) * (Fv + η / 2) ≤ Fv + η := by
    nlinarith [hεF, hεmul, hε]
  have h5 : V * ((1 + ε) * (Fv + η / 2)) ≤ V * (Fv + η) :=
    mul_le_mul_of_nonneg_left h4 hV
  have h6 : XN * (V * ((1 + ε) * (Fv + η / 2))) ≤ XN * (V * (Fv + η)) :=
    mul_le_mul_of_nonneg_left h5 hXN
  have hheq : ((1 + ε) * XN) * (V * (Fv + η / 2)) =
      XN * (V * ((1 + ε) * (Fv + η / 2))) := by ring
  linarith

private theorem b349a_log_rpow_le_rpow (B c : ℝ) (hc : 0 < c) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (log (N : ℝ)) ^ B ≤ (N : ℝ) ^ c := by
  have hlittle : (fun x : ℝ => log x ^ B) =o[atTop] (fun x : ℝ => x ^ c) :=
    isLittleO_log_rpow_rpow_atTop B hc
  have hb := hlittle.bound (show (0 : ℝ) < 1 by norm_num)
  have h2 : ∀ᶠ x : ℝ in atTop, log x ^ B ≤ x ^ c := by
    filter_upwards [hb, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hl : 0 ≤ log x := Real.log_nonneg hx1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hl B),
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) c), one_mul] at hx
    exact hx
  obtain ⟨X, hX⟩ := eventually_atTop.1 h2
  refine ⟨max 1 ⌈X⌉₊, fun N hN => ?_⟩
  have hXNat : ⌈X⌉₊ ≤ N := le_trans (le_max_right _ _) hN
  have hXle : (⌈X⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hXNat
  exact hX (N : ℝ) (le_trans (Nat.le_ceil X) hXle)

private theorem b349a_parameter_bounds (B : ℝ) (hB : 0 < B) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ i : Fin 12, i ∈ ({1, 2, 3} : Finset (Fin 12)) →
        ∀ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i),
          2 ≤ basicSifting N p i ∧
          0 < ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ) ∧
          basicSifting N p i ≤ ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ) ∧
          ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ) ≤
            (basicSifting N p i) ^ 5 ∧
          0 < log (basicSifting N p i) ∧
          (43 / 500 : ℝ) * log (N : ℝ) ≤
            log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) := by
  obtain ⟨Mlog, hMlog⟩ := b349a_log_rpow_le_rpow B (43 / 500) (by norm_num)
  have hlogtop : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨M1, hM1⟩ := eventually_atTop.1
    (hlogtop.eventually_ge_atTop (max 1 (12 * log 2)))
  refine ⟨max Mlog (max M1 2), fun N hN hEven i hi p hp => ?_⟩
  have hNlog : Mlog ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : M1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN2 : 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hlogBig : max 1 (12 * log 2) ≤ log (N : ℝ) := hM1 N hN1
  have hlog1 : (1 : ℝ) ≤ log (N : ℝ) := le_trans (le_max_left _ _) hlogBig
  have hlog12 : 12 * log 2 ≤ log (N : ℝ) := le_trans (le_max_right _ _) hlogBig
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogpos : 0 < log (N : ℝ) := lt_of_lt_of_le zero_lt_one hlog1
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by
    have h2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  have hlogrpow : (log (N : ℝ)) ^ B ≤ (N : ℝ) ^ (43 / 500 : ℝ) := hMlog N hNlog
  have hloglog_nonneg : 0 ≤ log (log (N : ℝ)) := Real.log_nonneg hlog1
  obtain ⟨hpp, hpw, hpz, hpN⟩ := Wu41.mem_PS.mp hp
  have hp3 : 3 ≤ p := b349a_PS_three_le hEven hp
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
  have hpend : basicEndpoint i ≤ sigma1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> norm_num [basicEndpoint, kappa2, sigma2, sigma1]
  have hpN_sigma1 : (p : ℝ) ≤ (N : ℝ) ^ sigma1 := by
    calc (p : ℝ) ≤ (N : ℝ) ^ basicEndpoint i := le_of_lt hpz
      _ ≤ (N : ℝ) ^ sigma1 := Real.rpow_le_rpow_of_exponent_le hNge1 hpend
  have hzpN : (N : ℝ) ^ kappa1 ≤ basicSifting N p i := by
    unfold basicSifting
    split_ifs with hi1
    · exact hpw
    · exact le_rfl
  have hzleN : basicSifting N p i ≤ (N : ℝ) ^ sigma1 := by
    unfold basicSifting
    split_ifs with hi1
    · exact hpN_sigma1
    · exact Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num [kappa1, sigma1])
  have hzpos : 0 < basicSifting N p i := by
    have hpowpos : (0 : ℝ) < (N : ℝ) ^ kappa1 := Real.rpow_pos_of_pos hNpos _
    linarith
  have hz2 : (2 : ℝ) ≤ basicSifting N p i := by
    unfold basicSifting
    split_ifs with hi1
    · exact_mod_cast hpp.two_le
    · have hrpow : (N : ℝ) ^ kappa1 = Real.exp (kappa1 * log (N : ℝ)) := by
        rw [Real.rpow_def_of_pos hNpos]
        congr 1
        ring
      rw [hrpow]
      have h2eq : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      rw [h2eq]
      apply Real.exp_le_exp.mpr
      have hk : kappa1 = (1 / 12 : ℝ) := by norm_num [kappa1]
      rw [hk]
      nlinarith [hlog12]
  set D : ℝ := ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ) with hDdef
  have hDpos : 0 < D := by
    have hnum : 0 < (N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B :=
      div_pos (Real.rpow_pos_of_pos hNpos _) (Real.rpow_pos_of_pos hlogpos B)
    exact div_pos hnum hpR
  have hDrewrite : D = (N : ℝ) ^ (1 / 2 : ℝ) / ((log N) ^ B * (p : ℝ)) := by
    rw [hDdef]; field_simp
  have hlogD_eq : log D = (1 / 2 : ℝ) * log (N : ℝ) -
      B * log (log (N : ℝ)) - log (p : ℝ) := by
    rw [hDrewrite, Real.log_div (by positivity) (by positivity),
      Real.log_mul (Real.rpow_pos_of_pos hlogpos B).ne' hpR.ne',
      Real.log_rpow hNpos, Real.log_rpow hlogpos]
    ring
  have hloglog_le : B * log (log (N : ℝ)) ≤ (43 / 500 : ℝ) * log (N : ℝ) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hlogpos B) hlogrpow
    rwa [Real.log_rpow hlogpos, Real.log_rpow hNpos] at h1
  have hlogp_le_sigma : log (p : ℝ) ≤ sigma1 * log (N : ℝ) := by
    have h1 := Real.log_le_log hpR hpN_sigma1
    rwa [Real.log_rpow hNpos] at h1
  have hlogD_lower : (43 / 500 : ℝ) * log (N : ℝ) ≤ log D := by
    rw [hlogD_eq]
    have hsum : B * log (log (N : ℝ)) + log (p : ℝ) ≤
        (43 / 500 + sigma1) * log (N : ℝ) := by linarith
    have hcoef : (1 / 2 : ℝ) - (43 / 500 + sigma1) = 43 / 500 := by
      norm_num [sigma1]
    have hcoe : (43 / 500 : ℝ) * log (N : ℝ) =
        ((1 / 2 : ℝ) - (43 / 500 + sigma1)) * log (N : ℝ) := by rw [hcoef]
    rw [hcoe]
    nlinarith [hsum]
  have hlogz_ge_k : kappa1 * log (N : ℝ) ≤ log (basicSifting N p i) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hNpos kappa1) hzpN
    rwa [Real.log_rpow hNpos] at h1
  have hlogzpos : 0 < log (basicSifting N p i) :=
    lt_of_lt_of_le (mul_pos (by norm_num [kappa1]) hlogpos) hlogz_ge_k
  have hzD : basicSifting N p i ≤ D := by
    apply (Real.log_le_log_iff hzpos hDpos).mp
    by_cases hi1 : i = 1
    · subst i
      have hbend1 : basicEndpoint (1 : Fin 12) = kappa2 := by simp [basicEndpoint]
      have hzk1 : basicSifting N p (1 : Fin 12) = (p : ℝ) := by simp [basicSifting]
      have hpzκ : (p : ℝ) < (N : ℝ) ^ kappa2 := by
        have hh := hpz; rwa [hbend1] at hh
      have hlogpκ : log (p : ℝ) ≤ kappa2 * log (N : ℝ) := by
        have h1 := Real.log_le_log hpR hpzκ.le
        rwa [Real.log_rpow hNpos] at h1
      rw [hzk1, hlogD_eq]
      have hposcoef : 0 ≤ (1 / 2 - 2 * kappa2 - 43 / 500 : ℝ) := by
        norm_num [kappa2]
      have hmul := mul_nonneg hposcoef hlogpos.le
      nlinarith [hloglog_le, hlogpκ, hmul]
    · have hzk : basicSifting N p i = (N : ℝ) ^ kappa1 := by
        unfold basicSifting; simp [hi1]
      rw [hzk, Real.log_rpow hNpos]
      have hle : kappa1 * log (N : ℝ) ≤ (43 / 500 : ℝ) * log (N : ℝ) := by
        have : kappa1 ≤ (43 / 500 : ℝ) := by norm_num [kappa1]
        exact mul_le_mul_of_nonneg_right this hlogpos.le
      linarith [hlogD_lower]
  have hDz5 : D ≤ (basicSifting N p i) ^ 5 := by
    apply (Real.log_le_log_iff hDpos (pow_pos hzpos 5)).mp
    rw [Real.log_pow]
    have hlogp_ge_k : kappa1 * log (N : ℝ) ≤ log (p : ℝ) := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hNpos kappa1) hpw
      rwa [Real.log_rpow hNpos] at h1
    have hlogD_le : log D ≤ (1 / 2 : ℝ) * log (N : ℝ) - kappa1 * log (N : ℝ) := by
      rw [hlogD_eq]
      have hBnonneg : 0 ≤ B * log (log (N : ℝ)) := mul_nonneg hB.le hloglog_nonneg
      linarith
    have hnorm : (1 / 2 : ℝ) * log (N : ℝ) - kappa1 * log (N : ℝ) =
        5 * (kappa1 * log (N : ℝ)) := by
      rw [show kappa1 = (1 / 12 : ℝ) by norm_num [kappa1]]
      ring
    calc log D ≤ (1 / 2) * log N - kappa1 * log N := hlogD_le
      _ = 5 * (kappa1 * log N) := hnorm
      _ ≤ 5 * log (basicSifting N p i) := by nlinarith [hlogz_ge_k]
  exact ⟨by simpa [hDdef] using hz2, by simpa [hDdef] using hDpos,
    by simpa [hDdef] using hzD, by simpa [hDdef] using hDz5, hlogzpos,
    by simpa [hDdef] using hlogD_lower⟩

private theorem b349a_sieve_instance (N p : ℕ) (i : Fin 12) (hN : 2 ≤ N) (hEven : Even N)
    (hp : p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i)) :
    ∃ s : BoundingSieve,
      s.prodPrimes = ∏ q ∈ Wu41.PS N 0 (basicSifting N p i), q ∧
      s.totalMass = (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) /
        ((p : ℝ) - 1) ∧
      (∀ q ∈ s.prodPrimes.primeFactors, s.nu q = 1 / ((q : ℝ) - 1)) ∧
      (∀ d ∈ s.prodPrimes.divisors, s.nu d = 1 / (d.totient : ℝ)) ∧
      s.siftedSum = (Wu41.S (primeSequence N) p N (basicSifting N p i) : ℝ) ∧
      (∏ q ∈ s.prodPrimes.primeFactors, (1 - s.nu q)) =
        Task363.localDensity N (basicSifting N p i) ∧
      (∀ d ∈ s.prodPrimes.divisors, s.rem d =
        (((primeSequence N).filter (fun a => p * d ∣ a)).card : ℝ) -
          (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) /
            (Nat.totient (p * d) : ℝ)) := by
  classical
  obtain ⟨hpp, hpw, hpz, hpN⟩ := Wu41.mem_PS.mp hp
  have hp3 : 3 ≤ p := b349a_PS_three_le hEven hp
  have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
  have hp1R : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  set z : ℝ := basicSifting N p i with hzdef
  have hzpos : 0 < z := by
    rw [hzdef]
    unfold basicSifting
    split_ifs with hi
    · exact hpR
    · exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  set P : ℕ := ∏ q ∈ Wu41.PS N 0 z, q with hPdef
  have hsq : Squarefree P := b349a_PS_squarefree N 0 z
  have hpf : P.primeFactors = Wu41.PS N 0 z := b349a_PS_primeFactors N 0 z
  have hPpos : 0 < P := Nat.pos_of_ne_zero hsq.ne_zero
  let nu : ArithmeticFunction ℝ := ⟨fun d => 1 / (d.totient : ℝ), by simp⟩
  have hnu : ∀ d, nu d = 1 / (d.totient : ℝ) := fun d => rfl
  have hnu_mult : nu.IsMultiplicative := by
    refine ⟨by rw [hnu]; simp, fun {m n} hmn => ?_⟩
    rw [hnu, hnu, hnu, Nat.totient_mul hmn]; push_cast; rw [one_div_mul_one_div]
  have hnu_pos : ∀ q : ℕ, q.Prime → q ∣ P → 0 < nu q := by
    intro q hq hqP
    have hqPS : q ∈ Wu41.PS N 0 z := by
      have hmem : q ∈ P.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq, hqP, hsq.ne_zero⟩
      rwa [hpf] at hmem
    have hq3 := b349a_PS_three_le hEven hqPS
    have hq3R : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    rw [hnu, Nat.totient_prime hq, Nat.cast_sub hq.one_lt.le, Nat.cast_one]
    exact div_pos zero_lt_one (by linarith)
  have hnu_lt : ∀ q : ℕ, q.Prime → q ∣ P → nu q < 1 := by
    intro q hq hqP
    have hqPS : q ∈ Wu41.PS N 0 z := by
      have hmem : q ∈ P.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq, hqP, hsq.ne_zero⟩
      rwa [hpf] at hmem
    have hq3 := b349a_PS_three_le hEven hqPS
    have hq3R : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    rw [hnu, Nat.totient_prime hq, Nat.cast_sub hq.one_lt.le, Nat.cast_one]
    rw [div_lt_one (by linarith : (0 : ℝ) < (q : ℝ) - 1)]
    linarith
  let s : BoundingSieve := BoundingSieve.mk ((primeSequence N).filter (fun a => p ∣ a))
      P hsq (fun _ => 1) (fun _ => zero_le_one)
      ((((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) / ((p : ℝ) - 1))
      nu hnu_mult hnu_pos hnu_lt
  refine ⟨s, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    change q ∈ P.primeFactors at hq
    rw [hpf] at hq
    have hqp := (Wu41.mem_PS.mp hq).1
    show nu q = 1 / ((q : ℝ) - 1)
    rw [hnu, Nat.totient_prime hqp, Nat.cast_sub hqp.one_lt.le, Nat.cast_one]
  · intro d _
    exact hnu d
  · unfold BoundingSieve.siftedSum
    change (∑ a ∈ (primeSequence N).filter (fun a => p ∣ a),
        if Nat.Coprime P a then ((1 : ℝ)) else 0) =
      (Wu41.S (primeSequence N) p N z : ℝ)
    rw [Finset.sum_boole]
    have hfilt : ((primeSequence N).filter (fun a => p ∣ a)).filter (fun a => Nat.Coprime P a) =
        (primeSequence N).filter (fun a => p ∣ a ∧ Wu41.Sifted N z a) := by
      ext a
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨ha, hpa⟩, hcop⟩
        exact ⟨ha, hpa, (b349a_coprime_prod_PS_iff N a z hzpos.le).mp hcop⟩
      · rintro ⟨ha, hpa, hs⟩
        exact ⟨⟨ha, hpa⟩, (b349a_coprime_prod_PS_iff N a z hzpos.le).mpr hs⟩
    rw [hfilt]
    rfl
  · change (∏ q ∈ P.primeFactors, (1 - nu q)) = Task363.localDensity N z
    rw [hpf]
    unfold Task363.localDensity
    refine Finset.prod_congr rfl fun q hq => ?_
    have hqp := (Wu41.mem_PS.mp hq).1
    show (1 - nu q) = 1 - 1 / ((q : ℝ) - 1)
    rw [hnu, Nat.totient_prime hqp, Nat.cast_sub hqp.one_lt.le, Nat.cast_one]
  · intro d hd
    obtain ⟨hdP, _⟩ := Nat.mem_divisors.mp hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdP hPpos
    have hpP : ¬ p ∣ P := by
      intro hdiv
      have hmem : p ∈ P.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpp, hdiv, hsq.ne_zero⟩
      rw [hpf] at hmem
      have hpz' := (Wu41.mem_PS.mp hmem).2.2.1
      have hzlep : z ≤ (p : ℝ) := by
        rw [hzdef]
        unfold basicSifting
        split_ifs with hi
        · exact le_rfl
        · exact hpw
      linarith
    have hpnd : ¬ p ∣ d := fun h => hpP (dvd_trans h hdP)
    have hcop_pd : p.Coprime d := (Nat.Prime.coprime_iff_not_dvd hpp).mpr hpnd
    have hmult : s.multSum d = (((primeSequence N).filter (fun a => p * d ∣ a)).card : ℝ) := by
      unfold BoundingSieve.multSum
      change (∑ a ∈ (primeSequence N).filter (fun a => p ∣ a),
          if d ∣ a then ((1 : ℝ)) else 0) = _
      rw [Finset.sum_boole]
      have hfilt : (((primeSequence N).filter (fun a => p ∣ a)).filter (fun a => d ∣ a)) =
          ((primeSequence N).filter (fun a => p * d ∣ a)) := by
        ext a
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨ha, hpa⟩, hda⟩
          exact ⟨ha, hcop_pd.mul_dvd_of_dvd_of_dvd hpa hda⟩
        · rintro ⟨ha, hpdvd⟩
          exact ⟨⟨ha, dvd_trans (dvd_mul_right p d) hpdvd⟩,
            dvd_trans (dvd_mul_left d p) hpdvd⟩
      rw [hfilt]
    unfold BoundingSieve.rem
    rw [hmult]
    change _ - nu d * ((((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) /
      ((p : ℝ) - 1)) = _
    rw [hnu]
    have htot : (Nat.totient (p * d) : ℝ) = ((p : ℝ) - 1) * (d.totient : ℝ) := by
      rw [Nat.totient_mul hcop_pd, Nat.totient_prime hpp]
      rw [Nat.cast_mul, Nat.cast_sub hpp.one_lt.le, Nat.cast_one]
    have hphi_d : ((d.totient : ℝ)) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr hd0).ne'
    rw [htot]
    field_simp [hp1R.ne', hphi_d]

private theorem b349a_sieveRemainder_eq (s : BoundingSieve) (N p : ℕ) (i : Fin 12)
    (hEven : Even N)
    (hp : p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i))
    (hP : s.prodPrimes = ∏ q ∈ Wu41.PS N 0 (basicSifting N p i), q)
    (hrem : ∀ d ∈ s.prodPrimes.divisors, s.rem d =
      (((primeSequence N).filter (fun a => p * d ∣ a)).card : ℝ) -
        (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) /
          (Nat.totient (p * d) : ℝ))
    (D : ℝ) (hD : 0 < D) :
    (∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < D), |s.rem d|) =
      ∑ d ∈ (Finset.range ⌈D⌉₊).filter (fun d : ℕ => Squarefree d ∧
          ∀ q ∈ d.primeFactors, (q : ℝ) < basicSifting N p i ∧ Nat.Coprime q N),
        |(((primeSequence N).filter (fun a => p * d ∣ a)).card : ℝ) -
          (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) /
            (Nat.totient (p * d) : ℝ)| := by
  classical
  have hPpos : 0 < s.prodPrimes := by
    rw [hP]
    exact Finset.prod_pos (fun q hq => (Wu41.mem_PS.mp hq).1.pos)
  have hsquare : Squarefree s.prodPrimes := by
    rw [hP]
    exact b349a_PS_squarefree N 0 (basicSifting N p i)
  have hpf : s.prodPrimes.primeFactors = Wu41.PS N 0 (basicSifting N p i) := by
    rw [hP] at *
    exact b349a_PS_primeFactors N 0 (basicSifting N p i)
  have hsets : s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < D) =
      (Finset.range ⌈D⌉₊).filter (fun d : ℕ => Squarefree d ∧
        ∀ q ∈ d.primeFactors, (q : ℝ) < basicSifting N p i ∧ Nat.Coprime q N) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_range]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hdD⟩
      refine ⟨Nat.lt_ceil.mpr hdD, hsquare.squarefree_of_dvd hdvd, ?_⟩
      intro q hq
      have hqp : q ∈ s.prodPrimes.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
          dvd_trans (Nat.dvd_of_mem_primeFactors hq) hdvd, hsquare.ne_zero⟩
      rw [hpf] at hqp
      obtain ⟨-, -, hqz, hqcop⟩ := Wu41.mem_PS.mp hqp
      exact ⟨hqz, hqcop⟩
    · rintro ⟨hdceil, hsqd, hfac⟩
      have hdlt : (d : ℝ) < D := Nat.lt_ceil.mp hdceil
      have hsub : d.primeFactors ⊆ s.prodPrimes.primeFactors := by
        intro q hq
        have hfacq := hfac q hq
        rw [hpf]
        exact Wu41.mem_PS.mpr ⟨Nat.prime_of_mem_primeFactors hq,
          by positivity, hfacq.1, hfacq.2⟩
      have hproddvd : (∏ q ∈ d.primeFactors, q) ∣
          ∏ q ∈ s.prodPrimes.primeFactors, q :=
        Finset.prod_dvd_prod_of_subset d.primeFactors s.prodPrimes.primeFactors id hsub
      rw [Nat.prod_primeFactors_of_squarefree hsqd,
          Nat.prod_primeFactors_of_squarefree hsquare] at hproddvd
      exact ⟨⟨hproddvd, hPpos.ne'⟩, hdlt⟩
  rw [hsets]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdmem := Finset.mem_filter.mp hd
  have hdceil : d ∈ Finset.range ⌈D⌉₊ := hdmem.1
  have hsqd := hdmem.2.1
  have hfac := hdmem.2.2
  have hdlt : (d : ℝ) < D := Nat.lt_ceil.mp (Finset.mem_range.mp hdceil)
  have hsub : d.primeFactors ⊆ s.prodPrimes.primeFactors := by
    intro q hq
    have hfacq := hfac q hq
    rw [hpf]
    exact Wu41.mem_PS.mpr ⟨Nat.prime_of_mem_primeFactors hq,
      by positivity, hfacq.1, hfacq.2⟩
  have hproddvd : (∏ q ∈ d.primeFactors, q) ∣
      ∏ q ∈ s.prodPrimes.primeFactors, q :=
    Finset.prod_dvd_prod_of_subset d.primeFactors s.prodPrimes.primeFactors id hsub
  rw [Nat.prod_primeFactors_of_squarefree hsqd,
      Nat.prod_primeFactors_of_squarefree hsquare] at hproddvd
  have hddivs : d ∈ s.prodPrimes.divisors := by
    rw [Nat.mem_divisors]
    exact ⟨hproddvd, hPpos.ne'⟩
  rw [hrem d hddivs]

private theorem b349a_linear_sieve_pointwise (F f : ℝ → ℝ) (h : IsLinearSieve F f) :
    ∀ η : ℝ, 0 < η → ∀ B : ℝ, 0 < B → ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N →
        ∀ i : Fin 12, i ∈ ({1, 2, 3} : Finset (Fin 12)) →
          ∀ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i),
            ((Wu41.S (primeSequence N) p N (basicSifting N p i) : ℕ) : ℝ) ≤
              (N : ℝ) / log N *
                (Task363.localDensity N (basicSifting N p i) / ((p : ℝ) - 1) *
                  (F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) /
                    log (basicSifting N p i)) + η)) +
              ∑ d ∈ (Finset.range ⌈(((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ))⌉₊).filter
                (fun d : ℕ => Squarefree d ∧
                  ∀ q ∈ d.primeFactors, (q : ℝ) < basicSifting N p i ∧ Nat.Coprime q N),
                |(((primeSequence N).filter (fun a : ℕ => p * d ∣ a)).card : ℝ) -
                  (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) /
                    (Nat.totient (p * d) : ℝ)| := by
  intro η hη B hB
  obtain ⟨K, hK, hKden⟩ := b349a_mertens_K
  obtain ⟨C, hC, hjr⟩ := LeanLab.AlmostPrimeSums.Decomp1527b.jr_upper K hK
  obtain ⟨Nparam, hParam⟩ := b349a_parameter_bounds B hB
  obtain ⟨M, hMpos, hMbound⟩ := b349a_Fsieve_bounds
  let ε0 : ℝ := η / (2 * M + η)
  have hε0nonneg : 0 ≤ ε0 := by dsimp [ε0]; positivity
  have hε0pos : 0 < ε0 := by dsimp [ε0]; positivity
  have hε0mul : ε0 * (M + η / 2) ≤ η / 2 := by
    dsimp [ε0]
    have hden : 0 < 2 * M + η := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    nlinarith
  obtain ⟨Npi, hNpi⟩ := b349a_pi_upper_eventually ε0 hε0pos
  have hlogtop : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N : ℕ => ((43 / 500 : ℝ) * log (N : ℝ)) ^ (-(1 / 3 : ℝ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (43 / 500 : ℝ) * log (N : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 43 / 500) hlogtop
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp h1
  have hlimC : Tendsto (fun N : ℕ => C * ((43 / 500 : ℝ) * log (N : ℝ)) ^ (-(1 / 3 : ℝ)))
      atTop (𝓝 0) := by
    simpa using hlim.const_mul C
  obtain ⟨Ndelta, hNdelta⟩ := eventually_atTop.1
    (hlimC.eventually (eventually_lt_nhds (show (0 : ℝ) < η / 2 by positivity)))
  refine ⟨max Nparam (max Ndelta (max Npi 2)), fun N hEven hN i hi p hp => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨hNparam, hNdelta', hNpi', hN2⟩ := hN
  have hlogNpos : 0 < log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hpar := hParam N hNparam hEven i hi p hp
  obtain ⟨hz2_0, hDpos_0, hzD_0, hDz5_0, hlogzpos_0, hlogDlow_0⟩ := hpar
  set z : ℝ := basicSifting N p i with hzdef
  set D : ℝ := ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ) with hDdef
  have hz2 : 2 ≤ z := by simpa [hzdef] using hz2_0
  have hDpos : 0 < D := by simpa [hDdef] using hDpos_0
  have hzD : z ≤ D := by simpa [hzdef, hDdef] using hzD_0
  have hDz5 : D ≤ z ^ 5 := by simpa [hzdef, hDdef] using hDz5_0
  have hlogzpos : 0 < log z := by simpa [hzdef] using hlogzpos_0
  have hlogDlow : (43 / 500 : ℝ) * log (N : ℝ) ≤ log D := by
    simpa [hzdef, hDdef] using hlogDlow_0
  have hzpos : 0 < z := lt_of_lt_of_le (by norm_num) hz2
  obtain ⟨hpp, hpw, hpz, hpN⟩ := Wu41.mem_PS.mp hp
  have hp3 : 3 ≤ p := b349a_PS_three_le hEven hp
  have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hp1R : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  set σ : ℝ := log D / log z with hσdef
  have hσ1 : 1 ≤ σ := by
    have hle := Real.log_le_log hzpos hzD
    rw [hσdef]
    exact (le_div_iff₀ hlogzpos).mpr (by simpa using hle)
  have hσ5 : σ ≤ 5 := by
    have hle := Real.log_le_log hDpos hDz5
    have hz5 : log (z ^ 5) = (5 : ℝ) * log z := by
      rw [Real.log_pow]
      norm_num
    rw [hz5] at hle
    rw [hσdef]
    exact (div_le_iff₀ hlogzpos).mpr (by linarith)
  have hσpos : 0 < σ := lt_of_lt_of_le zero_lt_one hσ1
  have hFs : F σ = LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve σ :=
    b349a_F_eq_Fsieve F f h hσpos (by linarith)
  have hFle : F σ ≤ M := by
    rw [hFs]
    exact le_trans (le_abs_self _) (hMbound σ hσ1 (by linarith))
  have hFpos : 0 < F σ := by
    rw [hFs]
    exact b349a_Fsieve_pos hσ1 (by linarith)
  have hFη : 0 ≤ F σ + η / 2 := by linarith
  have hlogDpos : 0 < log D :=
    lt_of_lt_of_le (mul_pos (by norm_num : (0 : ℝ) < 43 / 500) hlogNpos) hlogDlow
  have hδnonneg : 0 ≤ C * log D ^ (-(1 / 3 : ℝ)) :=
    mul_nonneg hC.le (Real.rpow_nonneg hlogDpos.le _)
  have hdelta_le : C * log D ^ (-(1 / 3 : ℝ)) ≤ η / 2 := by
    have hbase_pos : 0 < (43 / 500 : ℝ) * log (N : ℝ) :=
      mul_pos (by norm_num) hlogNpos
    have hpowle : log D ^ (-(1 / 3 : ℝ)) ≤
        ((43 / 500 : ℝ) * log (N : ℝ)) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hbase_pos hlogDlow (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hpowle hC.le
    have hlt := hNdelta N hNdelta'
    linarith
  obtain ⟨bs, hbsP, hbsMass, hbsnu, hbsnud, hbsSift, hbsV, hbsRem⟩ :=
    b349a_sieve_instance N p i (by omega : 2 ≤ N) hEven hp
  have hbsPz : bs.prodPrimes = ∏ q ∈ Wu41.PS N 0 z, q := by
    rw [hzdef]; exact hbsP
  have hPsmall : ∀ q ∈ bs.prodPrimes.primeFactors, (q : ℝ) < z := by
    intro q hq
    rw [hbsPz, b349a_PS_primeFactors N 0 z] at hq
    exact (Wu41.mem_PS.mp hq).2.2.1
  have hden : LeanLab.AlmostPrimeSums.Decomp1527b.LinearDensity bs K :=
    b349a_LinearDensity_of_PS K hKden bs N z hEven hbsPz hbsnu
  have htotal_nonneg : 0 ≤ bs.totalMass := by
    rw [hbsMass]; positivity
  have hmainbound := hjr bs z D hz2 hzD hDz5 hPsmall hden htotal_nonneg
  have hbsSiftz : bs.siftedSum = ((Wu41.S (primeSequence N) p N z : ℕ) : ℝ) := by
    simpa [hzdef] using hbsSift
  have hbsVz : (∏ q ∈ bs.prodPrimes.primeFactors, (1 - bs.nu q)) =
      Task363.localDensity N z := by
    simpa [hzdef] using hbsV
  have hremEq := b349a_sieveRemainder_eq bs N p i hEven hp hbsP hbsRem D hDpos
  have hmain1 := hmainbound
  rw [hbsSiftz, hbsMass, hbsVz, hremEq] at hmain1
  have hFs' : LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve (log D / log z) = F σ := by
    rw [← hσdef]
    exact hFs.symm
  rw [hFs'] at hmain1
  have hXle : (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) / ((p : ℝ) - 1) ≤
      (1 + ε0) * (((N : ℝ) / log N) / ((p : ℝ) - 1)) := by
    have hpi := hNpi N hNpi'
    calc (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) / ((p : ℝ) - 1)
        ≤ ((1 + ε0) * (N : ℝ) / log N) / ((p : ℝ) - 1) :=
          div_le_div_of_nonneg_right hpi hp1R.le
      _ = (1 + ε0) * (((N : ℝ) / log N) / ((p : ℝ) - 1)) := by
          field_simp [hp1R.ne', hlogNpos.ne']
  have habs := b349a_absorb_main
    ((((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) / ((p : ℝ) - 1))
    (((N : ℝ) / log N) / ((p : ℝ) - 1))
    (F σ) (C * log D ^ (-(1 / 3 : ℝ))) η M ε0 (Task363.localDensity N z)
    (div_nonneg (Nat.cast_nonneg _) hp1R.le)
    (div_nonneg (div_nonneg (Nat.cast_nonneg _) hlogNpos.le) hp1R.le)
    (Task363.localDensity_pos hEven z).le
    hFle hδnonneg hdelta_le hη hXle hε0nonneg hε0mul hFη
  have hmain2 : ((Wu41.S (primeSequence N) p N z : ℕ) : ℝ) ≤
      (((N : ℝ) / log N) / ((p : ℝ) - 1)) *
        (Task363.localDensity N z * (F σ + η)) +
      ∑ d ∈ (Finset.range ⌈D⌉₊).filter (fun d : ℕ => Squarefree d ∧
        ∀ q ∈ d.primeFactors, (q : ℝ) < basicSifting N p i ∧ Nat.Coprime q N),
        |(((primeSequence N).filter (fun a : ℕ => p * d ∣ a)).card : ℝ) -
          (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) /
            (Nat.totient (p * d) : ℝ)| := by
    linarith [hmain1, habs]
  have hgoal_main : (((N : ℝ) / log N) / ((p : ℝ) - 1)) *
        (Task363.localDensity N z * (F σ + η)) =
      (N : ℝ) / log N *
        (Task363.localDensity N (basicSifting N p i) / ((p : ℝ) - 1) *
          (F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) /
            log (basicSifting N p i)) + η)) := by
    rw [hσdef, hzdef, hDdef]
    field_simp [hp1R.ne', hlogNpos.ne']
  rw [hgoal_main] at hmain2
  simpa [hzdef, hσdef, hDdef] using hmain2

section RemainderBVProved

open LeanLab.PNTPort.BV (sqfTot inv_totient_eq sum_divisors_le_mul sqfTot_nonneg sqfTot_le)
open LeanLab.HeathBrown1985 (Hn Hn_le Hn_nonneg sum_sq_divisors_div_le card_divisors_mul_le)
open LeanLab.PNTPort.BVMax (liD piN piAP bvPi)

private theorem b349a_tau_sq_div_totient_moment (Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ)) ≤
      (1 + Real.log Q) ^ 8 := by
  have hstep : ∀ m ∈ Finset.Icc 1 Q,
      ((m.divisors.card : ℝ) ^ 2 / (m.totient : ℝ)) ≤
        ∑ d ∈ m.divisors,
          ((d.divisors.card : ℝ) ^ 2 * (sqfTot d : ℝ) / (d : ℝ)) *
            (((m / d).divisors.card : ℝ) ^ 2 / ((m / d : ℕ) : ℝ)) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm0 : m ≠ 0 := by omega
    have hinv := inv_totient_eq hm0
    have hEq : ((m.divisors.card : ℝ) ^ 2 / (m.totient : ℝ)) =
        ∑ d ∈ m.divisors, ((m.divisors.card : ℝ) ^ 2 / (m : ℝ)) * (sqfTot d : ℝ) := by
      have hinv' : ((m.totient : ℝ))⁻¹ = (m : ℝ)⁻¹ * ∑ d ∈ m.divisors, (sqfTot d : ℝ) := by
        rw [inv_eq_one_div, hinv, one_div]
      rw [div_eq_mul_inv, hinv', ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [div_eq_mul_inv]
    rw [hEq]
    refine Finset.sum_le_sum fun d hd => ?_
    have hdvd : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hd0 : d ≠ 0 := fun h => hm0 (Nat.eq_zero_of_zero_dvd (h ▸ hdvd))
    have hjeq : m = d * (m / d) := (Nat.mul_div_cancel' hdvd).symm
    have hcard : (m.divisors.card : ℝ) ≤
        (d.divisors.card : ℝ) * (((m / d)).divisors.card : ℝ) := by
      have h := card_divisors_mul_le d (m / d)
      rw [← hjeq] at h
      exact_mod_cast h
    have hsq : (m.divisors.card : ℝ) ^ 2 ≤
        ((d.divisors.card : ℝ) * (((m / d)).divisors.card : ℝ)) ^ 2 := by
      have hd0' : (0 : ℝ) ≤ (d.divisors.card : ℝ) := Nat.cast_nonneg _
      have hj0' : (0 : ℝ) ≤ (((m / d)).divisors.card : ℝ) := Nat.cast_nonneg _
      have := mul_nonneg hd0' hj0'
      nlinarith [hcard, this, Nat.cast_nonneg (α := ℝ) m.divisors.card]
    have hmcast : (m : ℝ) = (d : ℝ) * ((m / d : ℕ) : ℝ) := by
      conv_lhs => rw [hjeq]
      push_cast
      ring
    have hL : ((m.divisors.card : ℝ) ^ 2 / (m : ℝ)) * (sqfTot d : ℝ) =
        (m.divisors.card : ℝ) ^ 2 *
          ((sqfTot d : ℝ) * ((d : ℝ)⁻¹ * ((m / d : ℕ) : ℝ)⁻¹)) := by
      rw [hmcast, div_eq_mul_inv, mul_inv]
      ring
    have hR : ((d.divisors.card : ℝ) ^ 2 * (sqfTot d : ℝ) / (d : ℝ)) *
        (((m / d).divisors.card : ℝ) ^ 2 / ((m / d : ℕ) : ℝ)) =
        ((d.divisors.card : ℝ) * (((m / d)).divisors.card : ℝ)) ^ 2 *
          ((sqfTot d : ℝ) * ((d : ℝ)⁻¹ * ((m / d : ℕ) : ℝ)⁻¹)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_right hsq
      (mul_nonneg (sqfTot_nonneg d) (by positivity))
  have ha : ∀ n : ℕ, 0 ≤ (n.divisors.card : ℝ) ^ 2 * (sqfTot n : ℝ) / (n : ℝ) := by
    intro n
    have h := sqfTot_nonneg n
    positivity
  have hb : ∀ n : ℕ, 0 ≤ (n.divisors.card : ℝ) ^ 2 / (n : ℝ) := by
    intro n; positivity
  have hmom : ∀ d ∈ Finset.Icc 1 Q,
      (d.divisors.card : ℝ) ^ 2 * (sqfTot d : ℝ) / (d : ℝ) ≤
        (d.divisors.card : ℝ) ^ 2 / (d : ℝ) := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    have h1 : (sqfTot d : ℝ) ≤ 1 := by
      refine (sqfTot_le d).trans ?_
      have h2 : (1 : ℝ) ≤ (d.totient : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by simp; omega)
      exact div_le_one_of_le₀ h2 (by positivity)
    have h4 : (0 : ℝ) ≤ (d.divisors.card : ℝ) ^ 2 / (d : ℝ) := by positivity
    calc (d.divisors.card : ℝ) ^ 2 * (sqfTot d : ℝ) / (d : ℝ)
        = (d.divisors.card : ℝ) ^ 2 / (d : ℝ) * (sqfTot d : ℝ) := by ring
      _ ≤ (d.divisors.card : ℝ) ^ 2 / (d : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left h1 h4
      _ = _ := mul_one _
  calc ∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ))
      ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ q.divisors,
          ((d.divisors.card : ℝ) ^ 2 * (sqfTot d : ℝ) / (d : ℝ)) *
            (((q / d).divisors.card : ℝ) ^ 2 / ((q / d : ℕ) : ℝ)) :=
        Finset.sum_le_sum hstep
    _ ≤ (∑ d ∈ Finset.Icc 1 Q,
            ((d.divisors.card : ℝ) ^ 2 * (sqfTot d : ℝ) / (d : ℝ))) *
          ∑ j ∈ Finset.Icc 1 Q, ((j.divisors.card : ℝ) ^ 2 / (j : ℝ)) :=
        sum_divisors_le_mul Q _ _ ha hb
    _ ≤ (∑ d ∈ Finset.Icc 1 Q, ((d.divisors.card : ℝ) ^ 2 / (d : ℝ))) *
          ∑ j ∈ Finset.Icc 1 Q, ((j.divisors.card : ℝ) ^ 2 / (j : ℝ)) := by
        refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum hmom) ?_
        exact Finset.sum_nonneg fun _ _ => hb _
    _ ≤ Hn Q ^ 4 * Hn Q ^ 4 := by
        have h1 := sum_sq_divisors_div_le Q
        exact mul_le_mul h1 h1 (Finset.sum_nonneg fun _ _ => hb _) (by positivity)
    _ = Hn Q ^ 8 := by ring
    _ ≤ (1 + Real.log Q) ^ 8 :=
        pow_le_pow_left₀ (Hn_nonneg Q) (Hn_le Q) 8


/-- Number of elements of `primeSequence N` divisible by `q` is at most `N / q + 1`. -/
private theorem b349a_card_filter_dvd_le (N q : ℕ) (hq : 1 ≤ q) :
    (((primeSequence N).filter (fun a => q ∣ a)).card : ℝ) ≤ (N : ℝ) / q + 1 := by
  have hsub : (primeSequence N).filter (fun a => q ∣ a) ⊆
      insert 0 ((Finset.Ioc 0 N).filter (fun a => q ∣ a)) := by
    intro a ha
    simp only [primeSequence, Finset.mem_filter, Finset.mem_image, Finset.mem_range] at ha
    obtain ⟨⟨p, ⟨hp, _⟩, rfl⟩, hd⟩ := ha
    rcases Nat.eq_zero_or_pos (N - p) with h0 | h0
    · rw [h0]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (by simp only [Finset.mem_filter, Finset.mem_Ioc]; exact ⟨⟨h0, by omega⟩, hd⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_insert_le 0 ((Finset.Ioc 0 N).filter (fun a => q ∣ a))
  rw [Nat.Ioc_filter_dvd_card_eq_div] at h2
  have h3 : (((N / q : ℕ)) : ℝ) ≤ (N : ℝ) / q := Nat.cast_div_le
  have h4 : (((primeSequence N).filter (fun a => q ∣ a)).card : ℝ) ≤ ((N / q : ℕ) : ℝ) + 1 := by
    exact_mod_cast h1.trans h2
  linarith

/-- The count of `primeSequence N` is the prime count. -/
private theorem b349a_card_primeSequence (N : ℕ) :
    (primeSequence N).card = ((Finset.range (N + 1)).filter Nat.Prime).card := by
  unfold primeSequence
  apply Finset.card_image_of_injOn
  intro a ha b hb h
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at ha hb
  simp only at h
  omega

/-- Final arithmetic: from Cauchy Schwarz. -/
private theorem b349a_final_arith (X a b α β n L : ℝ) (hX : 0 ≤ X) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hn : 0 ≤ n) (hL : 1 ≤ L)
    (hXab : X ^ 2 ≤ a * b) (haα : a ≤ α * n / L ^ 14) (hbβ : b ≤ β * n * L ^ 8) :
    X ≤ (Real.sqrt (α * β) + 1) * n / L ^ 3 := by
  have hL0 : 0 < L := by linarith
  have hL3 : 0 < L ^ 3 := by positivity
  have hab : a * b ≤ (α * n / L ^ 14) * (β * n * L ^ 8) :=
    mul_le_mul haα hbβ hb (by positivity)
  have heq : (α * n / L ^ 14) * (β * n * L ^ 8) = (Real.sqrt (α * β) * n / L ^ 3) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hα hβ)]
    field_simp
  have hsq : X ^ 2 ≤ (Real.sqrt (α * β) * n / L ^ 3) ^ 2 := by linarith
  have hX' : X ≤ Real.sqrt (α * β) * n / L ^ 3 :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have : Real.sqrt (α * β) * n / L ^ 3 ≤ (Real.sqrt (α * β) + 1) * n / L ^ 3 := by
    apply div_le_div_of_nonneg_right _ hL3.le
    nlinarith
  linarith

/-- Assembly: Cauchy Schwarz from an unweighted Bombieri Vinogradov bound with main term `Lf N`.
Wu 2004 page 38, display before 10.3. -/
private theorem b349a_weighted_of_bv (Lf : ℕ → ℝ)
    (hbv : ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, ∀ N : ℕ, 2 ≤ N →
      ∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊).filter
          (fun d => Nat.Coprime N d),
        |((((primeSequence N).filter (fun m => d ∣ m)).card : ℕ) : ℝ) -
          Lf N / (d.totient : ℝ)| ≤ K * N / Real.log N ^ A) :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, 0 < K ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
        ∑ q ∈ (Finset.range ⌈(N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B⌉₊).filter
            (fun q => q.Coprime N),
          (q.divisors.card : ℝ) *
            |(((primeSequence N).filter (fun a => q ∣ a)).card : ℝ) -
              (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) / (q.totient : ℝ)| ≤
          K * N / (log N) ^ 3 := by
  obtain ⟨B, hB, K, hK⟩ := hbv 22 (by norm_num)
  obtain ⟨Km, hKm0, hKm⟩ : ∃ Km : ℝ, 0 ≤ Km ∧ ∀ Q : ℕ,
      ∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ)) ≤
        Km * (1 + Real.log Q) ^ 8 :=
    ⟨1, zero_le_one, fun Q => by simpa using b349a_tau_sq_div_totient_moment Q⟩
  set K' := max K 0 with hK'
  have hK'0 : 0 ≤ K' := le_max_right _ _
  set G := 256 * Km with hG
  set α := K' * (1 + G) with hα
  set β := 4 * G with hβ
  refine ⟨B, hB, Real.sqrt (α * β) + 1, by positivity, 3, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  set L := Real.log N with hLdef
  set P : ℝ := (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) with hP
  set M := ⌊Real.sqrt N / L ^ B⌋₊ with hM
  set S := (Finset.Icc 1 M).filter (fun d => Nat.Coprime N d) with hS
  set c : ℕ → ℝ := fun q => (((primeSequence N).filter (fun a => q ∣ a)).card : ℝ) with hc
  -- step 1: the target range is inside S
  have hsub : (Finset.range ⌈(N : ℝ) ^ (1 / 2 : ℝ) / L ^ B⌉₊).filter
      (fun q => q.Coprime N) ⊆ S := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨hq1, hq2⟩ := hq
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [Nat.coprime_zero_left] at hq2
      omega
    have hlt : (q : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) / L ^ B := Nat.lt_ceil.mp hq1
    rw [← Real.sqrt_eq_rpow] at hlt
    simp only [hS, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.one_le_iff_ne_zero.mpr hq0, Nat.le_floor hlt.le⟩, hq2.symm⟩
  have hstep1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun q => (q.divisors.card : ℝ) * |c q - P / (q.totient : ℝ)|)
    (fun q _ _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
  refine le_trans hstep1 ?_
  have hL3 : 0 < L ^ 3 := by positivity
  rcases Nat.eq_zero_or_pos M with hM0 | hM0
  · have : S = ∅ := by
      rw [hS, hM0]; rfl
    rw [this, Finset.sum_empty]
    positivity
  have hLB : 1 ≤ L ^ B := Real.one_le_rpow hL hB.le
  have hMN : (M : ℝ) ≤ N := by
    have h1 : (M : ℝ) ≤ Real.sqrt N / L ^ B := Nat.floor_le (by positivity)
    have h2 : Real.sqrt N / L ^ B ≤ Real.sqrt N := div_le_self (Real.sqrt_nonneg _) hLB
    have h3 : Real.sqrt N ≤ N := by
      rw [Real.sqrt_le_iff]; constructor <;> nlinarith
    linarith
  have hqS : ∀ q ∈ S, 1 ≤ q ∧ (q : ℝ) ≤ N := by
    intro q hq
    simp only [hS, Finset.mem_filter, Finset.mem_Icc] at hq
    refine ⟨hq.1.1, ?_⟩
    have : (q : ℝ) ≤ M := by exact_mod_cast hq.1.2
    linarith
  have hphi : ∀ q ∈ S, 0 < (q.totient : ℝ) := by
    intro q hq
    exact_mod_cast Nat.totient_pos.mpr (hqS q hq).1
  have hbvN := hK N hN2
  have h14 : L ^ (22 : ℝ) = L ^ (22 : ℕ) := by
    rw [← Real.rpow_natCast]; norm_num
  set T := K' * N / L ^ (22 : ℕ) with hT
  have hT0 : 0 ≤ T := by positivity
  have hD : ∑ q ∈ S, |c q - Lf N / (q.totient : ℝ)| ≤ T := by
    have : K * N / L ^ (22 : ℝ) ≤ T := by
      rw [h14, hT]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
    exact le_trans hbvN this
  have h1S : 1 ∈ S := by
    simp only [hS, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hM0⟩, Nat.coprime_one_right _⟩
  have herr : |P - Lf N| ≤ T := by
    have h1 := Finset.single_le_sum (f := fun q => |c q - Lf N / (q.totient : ℝ)|)
      (fun q _ => abs_nonneg _) h1S
    have hc1 : c 1 = P := by
      simp only [hc, Nat.one_dvd, Finset.filter_true]
      rw [b349a_card_primeSequence]
    simp only [hc1, Nat.totient_one, Nat.cast_one, div_one] at h1
    linarith
  have hmomS : ∑ q ∈ S, (q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ) ≤ G * L ^ 8 := by
    have h1 : ∑ q ∈ S, (q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ) ≤
        ∑ q ∈ Finset.Icc 1 M, (q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun q _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    have h2 := hKm M
    have hlogM : Real.log M ≤ L := Real.log_le_log (by exact_mod_cast hM0) hMN
    have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM0)
    have h3 : (1 + Real.log M) ^ 8 ≤ (2 * L) ^ 8 := by
      apply pow_le_pow_left₀ (by linarith); linarith
    have h4 : Km * (1 + Real.log M) ^ 8 ≤ G * L ^ 8 := by
      rw [hG]
      have hh : Km * (1 + Real.log M) ^ 8 ≤ Km * (2 * L) ^ 8 :=
        mul_le_mul_of_nonneg_left h3 hKm0
      calc Km * (1 + Real.log M) ^ 8 ≤ Km * (2 * L) ^ 8 := hh
        _ = 256 * Km * L ^ 8 := by ring
    linarith
  have hinv : ∑ q ∈ S, 1 / (q.totient : ℝ) ≤ G * L ^ 8 := by
    refine le_trans (Finset.sum_le_sum fun q hq => ?_) hmomS
    apply div_le_div_of_nonneg_right _ (hphi q hq).le
    have : (1 : ℝ) ≤ q.divisors.card := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by have := (hqS q hq).1; omega)⟩
    nlinarith
  have hE1 : ∀ q ∈ S, |c q - P / (q.totient : ℝ)| ≤
      |c q - Lf N / (q.totient : ℝ)| + |P - Lf N| * (1 / (q.totient : ℝ)) := by
    intro q hq
    have hp := hphi q hq
    have : c q - P / (q.totient : ℝ) = (c q - Lf N / (q.totient : ℝ)) - (P - Lf N) / (q.totient : ℝ) := by
      field_simp; ring
    rw [this]
    refine (abs_sub _ _).trans (le_of_eq ?_)
    rw [abs_div, abs_of_pos hp]; ring
  have hE2 : ∀ q ∈ S, |c q - P / (q.totient : ℝ)| ≤ 4 * N * (1 / (q.totient : ℝ)) := by
    intro q hq
    have hp := hphi q hq
    obtain ⟨hq1, hqN⟩ := hqS q hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    have htq : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
    have hc1 : c q ≤ N / q + 1 := b349a_card_filter_dvd_le N q hq1
    have hc0 : 0 ≤ c q := Nat.cast_nonneg _
    have hPle : P ≤ N + 1 := by
      have : ((Finset.range (N + 1)).filter Nat.Prime).card ≤ N + 1 :=
        (Finset.card_filter_le _ _).trans (by simp)
      simp only [hP]; exact_mod_cast this
    have hP0 : 0 ≤ P := Nat.cast_nonneg _
    have hNq : (N : ℝ) / q ≤ N / q.totient := div_le_div_of_nonneg_left (by positivity) hp htq
    have h1q : (1 : ℝ) ≤ N / q.totient := by rw [le_div_iff₀ hp]; linarith
    have hPq : P / q.totient ≤ 2 * (N / q.totient) := by
      rw [← mul_div_assoc]; apply div_le_div_of_nonneg_right _ hp.le; linarith
    have hPq0 : 0 ≤ P / q.totient := div_nonneg hP0 hp.le
    rw [abs_le]
    constructor
    · have : 4 * (N : ℝ) * (1 / q.totient) = 4 * (N / q.totient) := by ring
      rw [this]; linarith
    · have : 4 * (N : ℝ) * (1 / q.totient) = 4 * (N / q.totient) := by ring
      rw [this]; linarith
  -- sums
  have hsumE : ∑ q ∈ S, |c q - P / (q.totient : ℝ)| ≤ α * N / L ^ 14 := by
    have h1 : ∑ q ∈ S, |c q - P / (q.totient : ℝ)| ≤
        ∑ q ∈ S, |c q - Lf N / (q.totient : ℝ)| + |P - Lf N| * ∑ q ∈ S, 1 / (q.totient : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hE1
    have h2 : |P - Lf N| * ∑ q ∈ S, 1 / (q.totient : ℝ) ≤ T * (G * L ^ 8) :=
      mul_le_mul herr hinv (Finset.sum_nonneg fun q hq => (one_div_pos.mpr (hphi q hq)).le) hT0
    have h3 : T + T * (G * L ^ 8) ≤ α * N / L ^ 14 := by
      have hL8 : 1 ≤ L ^ 8 := one_le_pow₀ hL
      have e1 : T = K' * N / L ^ 14 * (1 / L ^ 8) := by
        rw [hT]; field_simp
      rw [e1, hα]
      have hprod : K' * N / L ^ 14 * (1 / L ^ 8) * (G * L ^ 8) = K' * N / L ^ 14 * G := by
        field_simp
      rw [hprod]
      have e2 : K' * (1 + G) * N / L ^ 14 = K' * N / L ^ 14 + K' * N / L ^ 14 * G := by
        ring
      rw [e2]
      have hX : 0 ≤ K' * N / L ^ 14 := by positivity
      have hinvL : 1 / L ^ 8 ≤ 1 := by rw [div_le_one (by positivity)]; exact hL8
      nlinarith [mul_le_mul_of_nonneg_left hinvL hX]
    linarith
  have hsumE2 : ∑ q ∈ S, (q.divisors.card : ℝ) ^ 2 * |c q - P / (q.totient : ℝ)| ≤ β * N * L ^ 8 := by
    have h1 : ∑ q ∈ S, (q.divisors.card : ℝ) ^ 2 * |c q - P / (q.totient : ℝ)| ≤
        ∑ q ∈ S, 4 * N * ((q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ)) := by
      refine Finset.sum_le_sum fun q hq => ?_
      have := mul_le_mul_of_nonneg_left (hE2 q hq) (sq_nonneg (q.divisors.card : ℝ))
      calc _ ≤ _ := this
        _ = _ := by ring
    rw [← Finset.mul_sum] at h1
    have h2 := mul_le_mul_of_nonneg_left hmomS (by positivity : (0 : ℝ) ≤ 4 * N)
    rw [hβ]; nlinarith
  have hCS : (∑ q ∈ S, (q.divisors.card : ℝ) * |c q - P / (q.totient : ℝ)|) ^ 2 ≤
      (∑ q ∈ S, |c q - P / (q.totient : ℝ)|) *
        ∑ q ∈ S, (q.divisors.card : ℝ) ^ 2 * |c q - P / (q.totient : ℝ)| := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro q _; exact abs_nonneg _
    · intro q _; exact mul_nonneg (sq_nonneg _) (abs_nonneg _)
    · intro q _; exact le_of_eq (by ring)
  exact b349a_final_arith _ _ _ α β N L
    (Finset.sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
    (Finset.sum_nonneg fun q _ => abs_nonneg _)
    (Finset.sum_nonneg fun q _ => mul_nonneg (sq_nonneg _) (abs_nonneg _))
    (by positivity) (by positivity) (Nat.cast_nonneg _) hL hCS hsumE hsumE2

section BVCopy
open LeanLab.PNTPort.BVMax

/-- Copied from `LeanLab/ChenDoubleSieve/Decomp363b.lean`, where it is private:
the sieve remainder of `primeSequence N` at modulus `d` is `pi(N; d, N)`. -/
private theorem b349a_card_dvd_primeSequence (N d : ℕ) (hd : 1 ≤ d) :
    (((primeSequence N).filter (fun m => d ∣ m)).card : ℝ) = piN N d N := by
  unfold primeSequence piN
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

/-- Copied from `LeanLab/ChenDoubleSieve/Decomp363b.lean`, where it is private:
Bombieri Vinogradov for the difference sequence `{N - p : p <= N prime}`,
unconditional through `bvPi`. -/
private theorem b349a_bvPrimeSequence (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, ∀ N : ℕ, 2 ≤ N →
      ∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊).filter
          (fun d => Nat.Coprime N d),
        |((((primeSequence N).filter (fun m => d ∣ m)).card : ℕ) : ℝ) -
          liD (N : ℝ) / (d.totient : ℝ)| ≤ K * N / Real.log N ^ A := by
  obtain ⟨B, hB, K, hK⟩ := bvPi A hA
  refine ⟨B, hB, K, fun N hN => ?_⟩
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set a : ℕ → ℕ := fun d => if Nat.Coprime N d then N else 1 with ha
  have hacop : ∀ d, Nat.Coprime (a d) d := by
    intro d; simp only [ha]; split_ifs with h
    · exact h
    · exact Nat.coprime_one_left d
  have hbv := hK N hN2 a hacop (fun _ => (N : ℝ)) (fun _ => ⟨by positivity, le_rfl⟩)
  refine le_trans ?_ hbv
  have hEq : ∀ d ∈ (Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊).filter
        (fun d => Nat.Coprime N d),
      |((((primeSequence N).filter (fun m => d ∣ m)).card : ℕ) : ℝ) -
          liD (N : ℝ) / (d.totient : ℝ)|
        = |piAP (N : ℝ) d (a d) - liD (N : ℝ) / (d.totient : ℝ)| := by
    intro d hd
    rw [mem_filter] at hd
    have had : a d = N := by simp only [ha]; rw [if_pos hd.2]
    rw [had, b349a_card_dvd_primeSequence N d (by rw [Finset.mem_Icc] at hd; omega)]
    simp only [piAP, Nat.floor_natCast]
  calc ∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊).filter
          (fun d => Nat.Coprime N d),
        |((((primeSequence N).filter (fun m => d ∣ m)).card : ℕ) : ℝ) -
            liD (N : ℝ) / (d.totient : ℝ)|
      = ∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊).filter
          (fun d => Nat.Coprime N d),
        |piAP (N : ℝ) d (a d) - liD (N : ℝ) / (d.totient : ℝ)| :=
        sum_congr rfl hEq
    _ ≤ ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊,
        |piAP (N : ℝ) d (a d) - liD (N : ℝ) / (d.totient : ℝ)| :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)

end BVCopy

/-- Wu 2004 page 38, display before 10.3, from Lemma 2.3: the tau weighted
Bombieri Vinogradov remainder with main term pi(N) / phi(q). -/
private theorem b349a_leaf_bv_weighted_pi :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, 0 < K ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∑ q ∈ (Finset.range ⌈(N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B⌉₊).filter
          (fun q => q.Coprime N),
        (q.divisors.card : ℝ) *
          |(((primeSequence N).filter (fun a => q ∣ a)).card : ℝ) -
            (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) / (q.totient : ℝ)| ≤
        K * N / (log N) ^ 3 :=
  b349a_weighted_of_bv (fun N => LeanLab.PNTPort.BVMax.liD (N : ℝ)) b349a_bvPrimeSequence



/-- The weighted remainder is at most eta times Theta N for large N, from
`b349a_leaf_bv_weighted_pi` and C_N at least the twin prime constant, Wu 2004 page 39. -/
private theorem b349a_leaf_bv_divisor_weighted :
    ∃ B : ℝ, 0 < B ∧ ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ q ∈ (Finset.range ⌈(N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B⌉₊).filter
          (fun q => q.Coprime N),
        (q.divisors.card : ℝ) *
          |(((primeSequence N).filter (fun a => q ∣ a)).card : ℝ) -
            (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) / (q.totient : ℝ)| ≤
        η * Θ N := by
  obtain ⟨B, hB, K, hK, N0, h⟩ := b349a_leaf_bv_weighted_pi
  refine ⟨B, hB, fun η hη => ?_⟩
  have hc : 0 < LeanLab.ChenExplicit.twinC := LeanLab.ChenExplicit.twinC_pos
  set M : ℝ := K / (η * LeanLab.ChenExplicit.twinC)
  refine ⟨max N0 (max 3 ⌈Real.exp M⌉₊), fun N _ hN => le_trans (h N (le_of_max_le_left hN)) ?_⟩
  have hN3 : (3 : ℝ) ≤ N := by
    have : 3 ≤ N := le_trans (le_max_left _ _) (le_of_max_le_right hN)
    exact_mod_cast this
  have hNe : Real.exp M ≤ N := by
    have : ⌈Real.exp M⌉₊ ≤ N := le_trans (le_max_right _ _) (le_of_max_le_right hN)
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
  have hNpos : (0 : ℝ) < N := by linarith
  have hlogM : M ≤ log N := by
    rw [← Real.log_exp M]
    exact Real.log_le_log (Real.exp_pos M) hNe
  have hlog1 : 1 < log N := by
    rw [← Real.log_exp 1]
    apply Real.log_lt_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9
    linarith
  have hlogpos : 0 < log N := by linarith
  have hCN : LeanLab.ChenExplicit.twinC ≤ CN N := by
    unfold CN
    have := oddFactor_one_le N
    nlinarith
  have hKle : K ≤ η * LeanLab.ChenExplicit.twinC * log N := by
    have hpos : 0 < η * LeanLab.ChenExplicit.twinC := by positivity
    have : K = η * LeanLab.ChenExplicit.twinC * M := by
      simp only [M]; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hlogM hpos.le
  unfold Θ
  rw [div_le_iff₀ (by positivity)]
  have e2 : η * (CN N * N / log N ^ 2) * log N ^ 3 = η * CN N * log N * N := by
    field_simp
  rw [e2]
  have : η * LeanLab.ChenExplicit.twinC * log N ≤ η * CN N * log N := by
    have := mul_le_mul_of_nonneg_left hCN hη.le
    exact mul_le_mul_of_nonneg_right this hlogpos.le
  nlinarith

/-- Grouping of Wu 2004 page 39: the double sum over primes p and squarefree d below
D over p with prime factors coprime to N is at most the sum over moduli q below D
coprime to N of tau q times the summand at q. -/
private theorem b349a_remainder_group_le (N : ℕ) (D : ℝ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, 0 < p ∧ p.Coprime N) (z : ℕ → ℝ) (g : ℕ → ℝ) (hg : ∀ q, 0 ≤ g q) :
    ∑ p ∈ P, ∑ d ∈ (Finset.range ⌈D / p⌉₊).filter
        (fun d : ℕ => Squarefree d ∧ ∀ q ∈ d.primeFactors, ((q : ℕ) : ℝ) < z p ∧ Nat.Coprime q N),
      g (p * d) ≤
    ∑ q ∈ (Finset.range ⌈D⌉₊).filter (fun q => q.Coprime N), (q.divisors.card : ℝ) * g q := by
  set Q := (Finset.range ⌈D⌉₊).filter (fun q => q.Coprime N)
  set S : ℕ → Finset ℕ := fun p => (Finset.range ⌈D / p⌉₊).filter
        (fun d : ℕ => Squarefree d ∧ ∀ q ∈ d.primeFactors, ((q : ℕ) : ℝ) < z p ∧ Nat.Coprime q N)
  -- maps to
  have hmaps : ∀ p ∈ P, ∀ d ∈ S p, p * d ∈ Q := by
    intro p hp d hd
    obtain ⟨hp0, hpN⟩ := hP p hp
    simp only [S, Finset.mem_filter, Finset.mem_range] at hd
    obtain ⟨hdD, hsq, hfac⟩ := hd
    have hd0 : d ≠ 0 := hsq.ne_zero
    have hdlt : (d : ℝ) < D / p := Nat.lt_ceil.mp hdD
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
    have hpd : ((p * d : ℕ) : ℝ) < D := by
      push_cast
      have := (lt_div_iff₀ hpR).mp hdlt
      linarith
    simp only [Q, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.lt_ceil.mpr hpd, Nat.coprime_mul_iff_left.mpr ⟨hpN, ?_⟩⟩
    apply Nat.coprime_of_dvd
    intro k hk hkd hkN
    have hkmem : k ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hk, hkd, hd0⟩
    have hc := (hfac k hkmem).2
    have : k ∣ Nat.gcd k N := Nat.dvd_gcd (dvd_refl k) hkN
    rw [hc] at this
    exact hk.one_lt.ne' (Nat.dvd_one.mp this)
  have hinner : ∀ p ∈ P, ∑ d ∈ S p, g (p * d) =
      ∑ q ∈ Q, ((((S p).filter (fun d => p * d = q)).card : ℕ) : ℝ) * g q := by
    intro p hp
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d => p * d) (hmaps p hp)]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Finset.sum_congr rfl (g := fun _ => g q)]
    · rw [Finset.sum_const, nsmul_eq_mul]
    · intro d hd
      rw [(Finset.mem_filter.mp hd).2]
  have hcard : ∀ p ∈ P, ∀ q : ℕ,
      ((((S p).filter (fun d => p * d = q)).card : ℕ) : ℝ) ≤ if p ∈ q.divisors then 1 else 0 := by
    intro p hp q
    obtain ⟨hp0, -⟩ := hP p hp
    have hsub : (S p).filter (fun d => p * d = q) ⊆ {q / p} := by
      intro d hd
      rw [Finset.mem_singleton]
      have h := (Finset.mem_filter.mp hd).2
      rw [← h, Nat.mul_div_cancel_left d hp0]
    split_ifs with hdiv
    · have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this
      exact_mod_cast this
    · have hempty : (S p).filter (fun d => p * d = q) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro d hd
        apply hdiv
        obtain ⟨hd1, h⟩ := Finset.mem_filter.mp hd
        simp only [S, Finset.mem_filter] at hd1
        have hd0 : d ≠ 0 := hd1.2.1.ne_zero
        rw [Nat.mem_divisors]
        refine ⟨⟨d, h.symm⟩, ?_⟩
        rw [← h]
        exact Nat.mul_ne_zero hp0.ne' hd0
      rw [hempty]
      simp
  calc ∑ p ∈ P, ∑ d ∈ S p, g (p * d)
      = ∑ p ∈ P, ∑ q ∈ Q, ((((S p).filter (fun d => p * d = q)).card : ℕ) : ℝ) * g q :=
        Finset.sum_congr rfl hinner
    _ = ∑ q ∈ Q, ∑ p ∈ P, ((((S p).filter (fun d => p * d = q)).card : ℕ) : ℝ) * g q :=
        Finset.sum_comm
    _ ≤ ∑ q ∈ Q, (q.divisors.card : ℝ) * g q := by
      refine Finset.sum_le_sum (fun q _ => ?_)
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hg q)
      calc ∑ p ∈ P, ((((S p).filter (fun d => p * d = q)).card : ℕ) : ℝ)
          ≤ ∑ p ∈ P, (if p ∈ q.divisors then (1 : ℝ) else 0) :=
            Finset.sum_le_sum (fun p hp => hcard p hp q)
        _ = ((P.filter (fun p => p ∈ q.divisors)).card : ℝ) := by
            rw [Finset.sum_boole]
        _ ≤ (q.divisors.card : ℝ) := by
            exact_mod_cast Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)

end RemainderBVProved

private theorem b349a_remainder_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∀ i : Fin 12, i ∈ ({1, 2, 3} : Finset (Fin 12)) →
        ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i),
          (∑ d ∈ (Finset.range ⌈(((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ))⌉₊).filter
              (fun d : ℕ => Squarefree d ∧
                ∀ q ∈ d.primeFactors,
                  (q : ℝ) < basicSifting N p i ∧ Nat.Coprime q N),
            |(((primeSequence N).filter (fun a => p * d ∣ a)).card : ℝ) -
              (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) /
                ((p * d).totient : ℝ)|)
        ≤ η * Θ N := by
  obtain ⟨B, hB, h⟩ := b349a_leaf_bv_divisor_weighted
  refine ⟨B, hB, fun η hη => ?_⟩
  obtain ⟨N0, hN0⟩ := h η hη
  refine ⟨N0, fun N hE hN i _ => le_trans ?_ (hN0 N hE hN)⟩
  refine b349a_remainder_group_le N ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) _ ?_
    (fun p => basicSifting N p i)
    (fun q => |(((primeSequence N).filter (fun a => q ∣ a)).card : ℝ) -
      (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) / (q.totient : ℝ)|)
    (fun q => abs_nonneg _)
  intro p hp
  simp only [Wu41.PS, Finset.mem_filter] at hp
  exact ⟨hp.2.1.pos, hp.2.2.2.2⟩

private theorem b349a_sieveTerms_basic_eq (N : ℕ) (i : Fin 12)
    (hi : i ∈ ({1, 2, 3} : Finset (Fin 12))) :
    sieveTerms N i = ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i),
      ((Wu41.S (primeSequence N) p N (basicSifting N p i) : ℕ) : ℝ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;>
    simp [sieveTerms, basicEndpoint, basicSifting]

/-- Wu 2004 page 39, size of the main terms of 10.4 for a fixed band: the mass at the
fixed sifting level N to kappa one is O of Theta N, by the Euler product asymptotic
`scaledDensity_tendsto` and the reciprocal prime band limit `b349_fixed_sum_tendsto`
with constant weight. -/
private theorem b349a_mass_fixed_band {σ : ℝ} (hκσ : kappa1 < σ) (hσ : σ < 1 / 2 - 2 * kappa1) :
    ∃ K : ℝ, 0 < K ∧ ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (N : ℝ) / log N * ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
        Task363.localDensity N ((N : ℝ) ^ kappa1) / ((p : ℝ) - 1) ≤ K * Θ N := by
  have hsum := b349_fixed_sum_tendsto (F := fun _ => (1 : ℝ)) continuousOn_const 1
    one_pos hκσ hσ
  have hprod := scaledDensity_tendsto.mul (hsum.mono_left inf_le_left)
  set L := 2 / (kappa1 * exp eulerMascheroniConstant) * ∫ t in kappa1..σ, (fun _ => (1 : ℝ))
    ((1 / 2 - t) / kappa1) / t
  have hev := hprod.eventually (gt_mem_nhds (show L < |L| + 1 by
    linarith [le_abs_self L]))
  rw [evenAtTop, Filter.eventually_inf_principal, Filter.eventually_atTop] at hev
  obtain ⟨N1, hN1⟩ := hev
  refine ⟨|L| + 1, by positivity, max N1 2, fun N hEven hN => ?_⟩
  have hb := hN1 N (le_of_max_le_left hN) hEven
  have hN2 : 2 ≤ N := le_of_max_le_right hN
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hL : 0 < log (N : ℝ) := log_pos (by linarith)
  have hCN := CN_pos N
  have heq : (N : ℝ) / log N * ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
        Task363.localDensity N ((N : ℝ) ^ kappa1) / ((p : ℝ) - 1) =
      Θ N * (scaledDensity N * ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ σ),
        (fun _ => (1 : ℝ)) (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (1 : ℝ)) / (p : ℝ)) /
          log ((N : ℝ) ^ kappa1)) / ((p : ℝ) - 1)) := by
    simp only [Θ, scaledDensity, lowerDensity, Task363.localDensity, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    field_simp
  rw [heq, mul_comm _ (Θ N)]
  refine mul_le_mul_of_nonneg_left ?_ (Θ_pos hN2).le
  simpa using hb.le

/-- `leaf_mass_two_three`, exactly as stated in Decomp349aSplitBasic, Wu 2004 page 39:
the main term masses of 10.4 are O of Theta N. Proved from `b349a_mass_fixed_band`. -/
private theorem b349a_leaf_mass_two_three :
    ∃ K : ℝ, 0 < K ∧ ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∀ i : Fin 12, i ∈ ({2, 3} : Finset (Fin 12)) →
      (N : ℝ) / log N * ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i),
        Task363.localDensity N (basicSifting N p i) / ((p : ℝ) - 1) ≤ K * Θ N := by
  obtain ⟨K2, hK2, M2, hM2⟩ := b349a_mass_fixed_band (σ := sigma1)
    (by norm_num [kappa1, sigma1]) (by norm_num [kappa1, sigma1])
  obtain ⟨K3, hK3, M3, hM3⟩ := b349a_mass_fixed_band (σ := sigma2)
    (by norm_num [kappa1, sigma2]) (by norm_num [kappa1, sigma2])
  refine ⟨max K2 K3, lt_max_of_lt_left hK2, max 2 (max M2 M3), fun N hEven hN i hi => ?_⟩
  have hΘ : 0 ≤ Θ N := (Θ_pos (show 2 ≤ N by omega)).le
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have h := hM2 N hEven (by omega)
    simp only [basicEndpoint, basicSifting, show (2 : Fin 12) ≠ 1 by decide, ↓reduceIte]
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hΘ)
  · have h := hM3 N hEven (by omega)
    simp only [basicEndpoint, basicSifting, show (3 : Fin 12) ≠ 1 by decide,
      show (3 : Fin 12) ≠ 2 by decide, ↓reduceIte]
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hΘ)

/-- Wu 2004 page 5, the local density V z is nonincreasing in z: each new factor
1 minus 1 over p minus 1 lies in the unit interval for an odd prime p. -/
private theorem b349a_localDensity_anti {N : ℕ} (hEven : Even N) {w z : ℝ} (hw : 0 ≤ w) (hwz : w ≤ z) :
    Task363.localDensity N z ≤ Task363.localDensity N w := by
  rw [Task363.localDensity_split N hw hwz]
  apply mul_le_of_le_one_right (Task363.localDensity_pos hEven w).le
  apply Finset.prod_le_one₀
  · intro p hp
    obtain ⟨hpr, _, _, hcop⟩ := Wu41.mem_PS.mp hp
    have h2 : p ≠ 2 := by
      rintro rfl
      exact Nat.not_coprime_of_dvd_of_dvd (by norm_num) (dvd_refl 2)
        (even_iff_two_dvd.mp hEven) hcop
    have h3 : (3 : ℝ) ≤ p := by
      have := hpr.two_le
      exact_mod_cast (by omega : 3 ≤ p)
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  · intro p hp
    have h2 := (Wu41.mem_PS.mp hp).1.two_le
    have h2r : (2 : ℝ) ≤ p := by exact_mod_cast h2
    have : 0 ≤ 1 / ((p : ℝ) - 1) := by
      apply div_nonneg zero_le_one; linarith
    linarith

/-- `leaf_mass_one`, exactly as stated in Decomp349aSplitBasic, Wu 2004 page 39:
the main term mass of 10.3 is O of Theta N. V p is at most V of N to kappa one on
the band, which reduces it to `b349a_mass_fixed_band` with upper endpoint kappa two. -/
private theorem b349a_leaf_mass_one :
    ∃ K : ℝ, 0 < K ∧ ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (N : ℝ) / log N * ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint 1),
        Task363.localDensity N (basicSifting N p 1) / ((p : ℝ) - 1) ≤ K * Θ N := by
  obtain ⟨K, hK, M, hM⟩ := b349a_mass_fixed_band (σ := kappa2)
    (by norm_num [kappa1, kappa2]) (by norm_num [kappa1, kappa2])
  refine ⟨K, hK, max 2 M, fun N hEven hN => ?_⟩
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast (le_of_max_le_left hN)
  have hL : 0 < log (N : ℝ) := log_pos (by linarith)
  have he1 : basicEndpoint 1 = kappa2 := by simp [basicEndpoint]
  rw [he1]
  refine le_trans ?_ (hM N hEven (le_of_max_le_right hN))
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => ?_) (by positivity)
  obtain ⟨hpr, hpw, _, _⟩ := Wu41.mem_PS.mp hp
  have h2r : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
  simp only [basicSifting, ↓reduceIte]
  exact div_le_div_of_nonneg_right
    (b349a_localDensity_anti hEven (by positivity) hpw) (by linarith)


private theorem b349a_leaf_mass_all :
    ∃ K : ℝ, 0 < K ∧ ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∀ i : Fin 12, i ∈ ({1, 2, 3} : Finset (Fin 12)) →
        (N : ℝ) / log N * ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i),
          Task363.localDensity N (basicSifting N p i) / ((p : ℝ) - 1) ≤ K * Θ N := by
  obtain ⟨K1, hK1, M1, hM1⟩ := b349a_leaf_mass_one
  obtain ⟨K2, hK2, M2, hM2⟩ := b349a_leaf_mass_two_three
  refine ⟨max K1 K2, lt_max_of_lt_left hK1, max 2 (max M1 M2), fun N hEven hN i hi => ?_⟩
  have hΘ : 0 ≤ Θ N := (Θ_pos (show 2 ≤ N by omega)).le
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | hi
  · exact (hM1 N hEven (by omega)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hΘ)
  · exact (hM2 N hEven (by omega) i (by simpa using hi)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hΘ)

/-- LEAF. Wu 2004 page 39, display before 10.3 and the same sieve step for 10.4.
Only the count to finite prime sum comparison is asserted.
The passage from li N to N over log N is included in the error. -/
theorem basic_finite_upper (F f : ℝ → ℝ) (h : IsLinearSieve F f) :
    ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 < B ∧ ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N →
        ∀ i : Fin 12, i ∈ ({1, 2, 3} : Finset (Fin 12)) →
          sieveTerms N i ≤ basicMain F B N i + η * Θ N := by
  intro η hη
  obtain ⟨B, hB, hR⟩ := b349a_remainder_bound
  obtain ⟨K, hK, M, hM⟩ := b349a_leaf_mass_all
  obtain ⟨N1, hS⟩ := b349a_linear_sieve_pointwise F f h (η / (2 * K)) (by positivity) B hB
  obtain ⟨N2, hR2⟩ := hR (η / 2) (by positivity)
  refine ⟨B, hB, max M (max N1 N2), fun N hEven hN i hi => ?_⟩
  have hM' := hM N hEven (le_of_max_le_left hN) i hi
  have hR' := hR2 N hEven (le_of_max_le_right (le_of_max_le_right hN)) i hi
  have hS' := hS N hEven (le_of_max_le_left (le_of_max_le_right hN)) i hi
  rw [b349a_sieveTerms_basic_eq N i hi]
  set P := Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i)
  set X := (N : ℝ) / log N
  set D := (N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B
  set a : ℕ → ℝ := fun p => Task363.localDensity N (basicSifting N p i) / ((p : ℝ) - 1)
  set G : ℕ → ℝ := fun p => F (log (D / p) / log (basicSifting N p i))
  set r : ℕ → ℝ := fun p =>
    ∑ d ∈ (Finset.range ⌈(((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ))⌉₊).filter
      (fun d : ℕ => Squarefree d ∧
        ∀ q ∈ d.primeFactors, (q : ℝ) < basicSifting N p i ∧ Nat.Coprime q N),
      |(((primeSequence N).filter (fun a : ℕ => p * d ∣ a)).card : ℝ) -
        (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) /
          (Nat.totient (p * d) : ℝ)|
  have hsum : ∑ p ∈ P, ((Wu41.S (primeSequence N) p N (basicSifting N p i) : ℕ) : ℝ) ≤
      ∑ p ∈ P, (X * (a p * (G p + η / (2 * K))) + r p) := by
    apply Finset.sum_le_sum
    intro p hp
    have hs := hS' p hp
    simpa [X, a, G, r, D] using hs
  have hsplit : ∑ p ∈ P, (X * (a p * (G p + η / (2 * K))) + r p) =
      X * (∑ p ∈ P, a p * G p) + η / (2 * K) * (X * (∑ p ∈ P, a p)) +
        (∑ p ∈ P, r p) := by
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hmain : basicMain F B N i = X * (∑ p ∈ P, a p * G p) := by
    simp only [basicMain, X, P, a, G, D]
  have hmass : η / (2 * K) * (X * (∑ p ∈ P, a p)) ≤ η / (2 * K) * (K * Θ N) :=
    mul_le_mul_of_nonneg_left hM' (by positivity)
  have hcalc : η / (2 * K) * (K * Θ N) = η / 2 * Θ N := by
    field_simp
  have hRsum : ∑ p ∈ P, r p ≤ η / 2 * Θ N := by
    simpa [P, r] using hR'
  rw [hmain]
  calc ∑ p ∈ P, ((Wu41.S (primeSequence N) p N (basicSifting N p i) : ℕ) : ℝ)
      ≤ ∑ p ∈ P, (X * (a p * (G p + η / (2 * K))) + r p) := hsum
    _ = X * (∑ p ∈ P, a p * G p) + η / (2 * K) * (X * (∑ p ∈ P, a p)) +
        (∑ p ∈ P, r p) := hsplit
    _ ≤ X * (∑ p ∈ P, a p * G p) + η / (2 * K) * (K * Θ N) + η / 2 * Θ N := by
        have h1 := add_le_add_left hmass (X * (∑ p ∈ P, a p * G p))
        have h2 := add_le_add h1 hRsum
        linarith
    _ = X * (∑ p ∈ P, a p * G p) + η * Θ N := by
        rw [hcalc]
        ring

/-- LEAF. Wu 2004 page 39, replacement of the prime sums in 10.3 and 10.4.
This has no actual sieve count. It includes product normalization,
prime partial summation and removal of the finite logarithmic level loss. -/
theorem basic_main_tendsto (F f ω : ℝ → ℝ) (h : IsLinearSieve F f)
    (B : ℝ) (hB : 0 < B) :
    ∀ i : Fin 12, i ∈ ({1, 2, 3} : Finset (Fin 12)) →
      Tendsto (fun N => basicMain F B N i / Θ N) evenAtTop
        (𝓝 (integralTerms F f ω i)) := by
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · exact b349v_one_tendsto F f ω h B hB
  · exact b349_basicMain_two_tendsto F f ω h B hB
  · exact b349_basicMain_three_tendsto F f ω h B hB

/-- An upper count estimate follows from a finite main term and its limit.
This is the elementary final normalization used on pages 39 to 41. -/
theorem upper_of_main (c : ℝ) (u : ℕ → ℝ) (main : ℝ → ℕ → ℝ)
    (hsieve : ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 < B ∧ ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N → u N ≤ main B N + η * Θ N)
    (hlimit : ∀ B : ℝ, 0 < B →
      Tendsto (fun N => main B N / Θ N) evenAtTop (𝓝 c)) :
    ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      u N ≤ (c + ε) * Θ N := by
  intro ε hε
  obtain ⟨B, hB, M, hM⟩ := hsieve (ε / 2) (by positivity)
  have he : ∀ᶠ N in evenAtTop, main B N / Θ N < c + ε / 2 :=
    (hlimit B hB).eventually (eventually_lt_nhds (by linarith : c < c + ε / 2))
  obtain ⟨K, hK⟩ := eventually_atTop.1 (eventually_inf_principal.1 he)
  refine ⟨max 2 (max M K), ?_⟩
  intro N hEven hN
  have ht := Θ_pos (show 2 ≤ N by omega)
  have hc := (div_lt_iff₀ ht).1 (hK N (by omega) hEven)
  have hs := hM N hEven (by omega)
  nlinarith

/-- Finitely many separate thresholds give one threshold for the whole group. -/
theorem finite_upper_threshold (I : Finset (Fin 12)) (u : ℕ → Fin 12 → ℝ)
    (c : Fin 12 → ℝ)
    (h : ∀ i ∈ I, ∀ ε : ℝ, 0 < ε → ∃ M : ℕ,
      ∀ N : ℕ, Even N → M ≤ N → u N i ≤ (c i + ε) * Θ N) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, Even N → M ≤ N →
      ∀ i ∈ I, u N i ≤ (c i + ε) * Θ N := by
  intro ε hε
  have he : ∀ i ∈ I, ∀ᶠ N in evenAtTop, u N i ≤ (c i + ε) * Θ N := by
    intro i hi
    obtain ⟨M, hM⟩ := h i hi ε hε
    exact eventually_inf_principal.2 (eventually_atTop.2
      ⟨M, fun N hN hEven => hM N hEven hN⟩)
  have hall := I.eventually_all.2 he
  obtain ⟨M, hM⟩ := eventually_atTop.1 (eventually_inf_principal.1 hall)
  exact ⟨M, fun N hEven hN => hM N hN hEven⟩

/-- The exact sealed basic_upper conclusion from two strictly smaller leaves.
OPEN through basic_finite_upper and basic_main_tendsto. -/
theorem basic_upper_supplied (F f ω : ℝ → ℝ) (h : IsLinearSieve F f)
    (hω : IsBuchstab ω) : ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ,
    ∀ N : ℕ, Even N → N0 ≤ N →
      ∀ i : Fin 12, i ∈ ({1, 2, 3} : Finset (Fin 12)) →
        sieveTerms N i ≤ (integralTerms F f ω i + ε) * Θ N := by
  apply finite_upper_threshold
  intro i hi
  apply upper_of_main _ _ (fun B N => basicMain F B N i)
  · intro η hη
    obtain ⟨B, hB, M, hM⟩ := basic_finite_upper F f h η hη
    exact ⟨B, hB, M, fun N hEven hN => hM N hEven hN i hi⟩
  · exact fun B hB => basic_main_tendsto F f ω h B hB i hi

end LeanLab.ChenDoubleSieve.Task349

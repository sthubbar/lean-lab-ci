/-
A Selberg upper sieve for the switched counts of Cai 2002.
Source https://doi.org/10.1007/s101140200168
Pages 602 to 604, displays 4.8 to 4.15.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Decomp337c
import LeanLab.Cai2002.SelbergDenominator777

open Finset Filter Real Asymptotics
open scoped Topology ArithmeticFunction.omega
open LeanLab.Routes.U1431
open LeanLab.PNTSieve.SelbergSieve

namespace LeanLab.Cai2002

/-- At a fixed switched value below N, the indexed multiplicity is bounded
by the number of distinct prime divisors of its complementary product.
This is a derived bound for Cai page 603 display 4.10. -/
theorem switched_weight_le_prime_factors777 (N : ℕ) (E : Finset ℕ)
    (l : ℕ) (hl : l < N) :
    switchedWeight306 N E l ≤ (N - l).primeFactors.card := by
  classical
  unfold switchedWeight306
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro b hb
    have h := Finset.mem_filter.mp hb
    have hdata := (Finset.mem_filter.mp h.1).2
    have heq : b.1 * b.2 = N - l := by omega
    apply Nat.mem_primeFactors.mpr
    refine ⟨hdata.1, ?_, by omega⟩
    rw [← heq]
    exact dvd_mul_left _ _
  · intro b hb c hc heq
    have h := Finset.mem_filter.mp hb
    have h' := Finset.mem_filter.mp hc
    have hbdata := (Finset.mem_filter.mp h.1).2
    have hcdata := (Finset.mem_filter.mp h'.1).2
    change b.2 = c.2 at heq
    have hprod : b.1 * b.2 = c.1 * c.2 := by omega
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right hbdata.1.pos (heq.symm ▸ hprod)) heq

/-- The count in any divisor class is at most the interval length over the
modulus times a logarithmic multiplicity bound. The interval endpoints and
multiplicities are those of Cai page 603 display 4.10. -/
theorem switched_divisor_count_le777 (N : ℕ) (hN : 2 ≤ N) (E : Finset ℕ) (d : ℕ) :
    (((switchedIndex306 N E).filter (fun b => d ∣ N - b.1 * b.2)).card : ℝ) ≤
      ((N : ℝ) ^ (0.95 : ℝ) / (d : ℝ)) * (log N / log 2) := by
  classical
  let Y : ℝ := (N : ℝ) ^ (0.95 : ℝ)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hYlt : Y < N := by
    dsimp [Y]
    simpa using rpow_lt_rpow_of_exponent_lt
      (by exact_mod_cast (show 1 < N by omega) : (1 : ℝ) < N)
      (by norm_num : (0.95 : ℝ) < 1)
  let A := (switchedSupport306 N E).filter (fun l => d ∣ l)
  let B := (Ioc 0 ⌊Y⌋₊).filter (fun l => d ∣ l)
  have hinterval (l : ℕ) (hl : l ∈ switchedSupport306 N E) : 0 < l ∧ (l : ℝ) ≤ Y ∧ l < N := by
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hl
    have h := (Finset.mem_filter.mp hb).2
    have hLower : (N : ℝ) - Y < ((b.1 * b.2 : ℕ) : ℝ) := h.2.2.1
    have hprod : 0 < b.1 * b.2 := by
      by_contra hnot
      have hz : b.1 * b.2 = 0 := by omega
      rw [hz, Nat.cast_zero] at hLower
      linarith
    have hsub : ((N - b.1 * b.2 : ℕ) : ℝ) = (N : ℝ) - ↑(b.1 * b.2) :=
      Nat.cast_sub h.2.2.2.le
    exact ⟨by omega, by rw [hsub]; linarith, by omega⟩
  have hsub : A ⊆ B := by
    intro l hl
    obtain ⟨hl, hd⟩ := mem_filter.mp hl
    obtain ⟨hpos, hYl, _⟩ := hinterval l hl
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpos, Nat.le_floor hYl⟩, hd⟩
  have hω (l : ℕ) (hl : l ∈ A) : (switchedWeight306 N E l : ℝ) ≤ log N / log 2 := by
    have hlt := (hinterval l (mem_filter.mp hl).1).2.2
    have hoff := switched_weight_le_prime_factors777 N E l hlt
    have hlog2 := log_pos (by norm_num : (1 : ℝ) < 2)
    have hsmall := LeanLab.HeathBrown1985.card_primeFactors_mul_log_two_le (N - l) (by omega)
    have hcomp : (0 : ℝ) < ((N - l : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < N - l by omega)
    have hle : ((N - l : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N l
    have hmono := log_le_log hcomp hle
    apply (le_div_iff₀ hlog2).mpr
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hoff) hlog2.le).trans (hsmall.trans hmono)
  have hcount : (A.card : ℝ) ≤ Y / (d : ℝ) := by
    calc
      _ ≤ (B.card : ℝ) := by exact_mod_cast card_le_card hsub
      _ = ((⌊Y⌋₊ / d : ℕ) : ℝ) := by
        change (((Ioc 0 ⌊Y⌋₊).filter (fun l => d ∣ l)).card : ℝ) = _
        rw [Nat.Ioc_filter_dvd_card_eq_div]
      _ ≤ (⌊Y⌋₊ : ℝ) / (d : ℝ) := Nat.cast_div_le
      _ ≤ _ := div_le_div_of_nonneg_right (Nat.floor_le hY) (Nat.cast_nonneg d)
  have hlog0 : 0 ≤ log N / log 2 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    positivity
  rw [← switchedWeight_selection306 N E (fun l => d ∣ l), Nat.cast_sum]
  calc
    _ ≤ ∑ _l ∈ A, log N / log 2 := sum_le_sum hω
    _ = (A.card : ℝ) * (log N / log 2) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount hlog0

/-- The Selberg upper sieve bounds the indexed switched count using the same
Li center as Cai page 603 display 4.10. The divisor error is weighted by
three to the number of distinct prime factors of the modulus. -/
theorem switched_selberg_finite777 (N : ℕ) (E : Finset ℕ) (z : ℕ) (y : ℝ) (hy : 1 ≤ y) :
    let X := ∑ e ∈ E, switchedLiTerm337 N e
    let T := switchedIndex306 N E
    let P := Pprod N z
    ((T.filter (fun b => (N - b.1 * b.2).Coprime P)).card : ℝ) ≤
      X / selbergBoundingSum (gbSieve N z y hy) +
      ∑ d ∈ P.divisors.filter (fun d : ℕ => (d : ℝ) ≤ y),
        (3 : ℝ) ^ ω d * |((T.filter (fun b => d ∣ N - b.1 * b.2)).card : ℝ) - X / d.totient| := by
  classical
  dsimp only
  let X := ∑ e ∈ E, switchedLiTerm337 N e
  let T := switchedIndex306 N E
  let g := gbSieve N z y hy
  let s : SelbergSieve :=
    { g with
      support := switchedSupport306 N E
      weights := fun l => (switchedWeight306 N E l : ℝ)
      weights_nonneg := fun _ => Nat.cast_nonneg _
      totalMass := X }
  have hsift :
      BoundingSieve.siftedSum (s := s.toBoundingSieve) =
        ((T.filter (fun b => (N - b.1 * b.2).Coprime (Pprod N z))).card : ℝ) := by
    change (∑ l ∈ switchedSupport306 N E,
      if (Pprod N z).Coprime l then (switchedWeight306 N E l : ℝ) else 0) = _
    simp_rw [Nat.coprime_comm (m := Pprod N z)]
    rw [← Finset.sum_filter, ← Nat.cast_sum, switchedWeight_selection306]
  have hrem (d : ℕ) (hd : d ∣ Pprod N z) :
      BoundingSieve.rem (s := s.toBoundingSieve) d =
        ((T.filter (fun b => d ∣ N - b.1 * b.2)).card : ℝ) - X / d.totient := by
    have hc := (Pprod_coprime N z).coprime_dvd_left hd
    change (∑ l ∈ switchedSupport306 N E, if d ∣ l then (switchedWeight306 N E l : ℝ)
      else 0) - nuG N d * X = _
    rw [← Finset.sum_filter, ← Nat.cast_sum, switchedWeight_selection306,
      nuG_apply, ite_eq_left hc, mul_comm ((d.totient : ℝ)⁻¹) X, ← div_eq_mul_inv]
  have hG : selbergBoundingSum s = selbergBoundingSum g := rfl
  have h := selberg_bound_simple s
  rw [hsift, hG] at h
  change ((T.filter (fun b => (N - b.1 * b.2).Coprime (Pprod N z))).card : ℝ) ≤
    X / selbergBoundingSum g + ∑ d ∈ (Pprod N z).divisors,
      if (d : ℝ) ≤ y then (3 : ℝ) ^ ω d * |BoundingSieve.rem (s := s.toBoundingSieve) d| else 0 at h
  rw [← Finset.sum_filter] at h
  refine h.trans_eq (congrArg _ ?_)
  apply Finset.sum_congr rfl
  intro d hd
  rw [hrem d (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)]

/-- The noncoprime Li error has any fixed logarithmic saving on rough switched
supports. This is the power saving in Cai page 603 display 4.11. -/
theorem switched_non_coprime_log_saving777 (A : ℝ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ E : Finset ℕ,
      (∀ e ∈ E, 0 < e ∧ (e : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) ∧
        ∀ p ∈ e.primeFactors, z1 N ≤ (p : ℝ)) →
      ∀ D : ℕ, D ≤ N →
      (∑ d ∈ Icc 1 D, |∑ e ∈ E.filter (fun e => ¬ e.Coprime d),
        switchedLiTerm337 N e / (d.totient : ℝ)|) ≤
        (N : ℝ) ^ (0.95 : ℝ) / log N ^ A := by
  obtain ⟨K, hK, htail⟩ := switched_li_mass_tail337
  obtain ⟨nlo, hlo⟩ := switched_endpoint_large337
  have hsmall := ((isLittleO_log_rpow_rpow_atTop (A + 3) (by norm_num : (0 : ℝ) < 1 / 11)).bound
      (show 0 < 1 / (16 * K) by positivity))
  have hsmallN := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hsmall
  have hroot := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 11)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  have hlog := (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  apply eventually_atTop.mp
  filter_upwards [hsmallN, hroot, hlog, eventually_ge_atTop nlo, eventually_ge_atTop (2 : ℕ)]
    with N hsm hz hL hNlo hN2
  intro E hE D hD
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < N := by linarith
  change 1 ≤ log (N : ℝ) at hL
  have hLp : 0 < log N := by linarith
  change 2 ≤ z1 N at hz
  let M := ⌊z1 N⌋₊
  have hM : 1 ≤ M := Nat.le_floor (by norm_num; linarith)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hhalf : z1 N ≤ 2 * (M : ℝ) := by
    have h := Nat.lt_floor_add_one (z1 N)
    change z1 N < (M : ℝ) + 1 at h
    linarith
  have hsub : E ⊆ Icc 1 N := by
    intro e he
    have hpow : (N : ℝ) ^ (2 / 3 : ℝ) ≤ N := by
      simpa using rpow_le_rpow_of_exponent_le hN1 (by norm_num : (2 / 3 : ℝ) ≤ 1)
    exact mem_Icc.mpr ⟨(hE e he).1, by exact_mod_cast (hE e he).2.1.trans hpow⟩
  have hrough (d : ℕ) (_hd : d ∈ Icc 1 D) (e : ℕ) (he : e ∈ E) (hbad : ¬ e.Coprime d) :
      M ≤ e.gcd d := by
    have h := rough_gcd_lower337 e d (Nat.ne_of_gt (hE e he).1) (z1 N) (hE e he).2.2 hbad
    exact_mod_cast (Nat.floor_le (by linarith : 0 ≤ z1 N)).trans h
  have hsum := htail N M D N hM E hsub hrough
    (fun e he => hlo N hNlo e (hE e he).1 (hE e he).2.1)
  have hDlog : log (D : ℝ) ≤ log (N : ℝ) := by
    by_cases hD0 : D = 0
    · simp [hD0, hLp.le]
    · exact log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hD0) (by exact_mod_cast hD)
  have hDlog0 : 0 ≤ 1 + log (D : ℝ) := by positivity
  have hbound : 16 * K * (log (N : ℝ)) ^ (A + 3) ≤ z1 N := by
    change ‖(log (N : ℝ)) ^ (A + 3)‖ ≤ 1 / (16 * K) * ‖z1 N‖ at hsm
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hLp.le _),
      abs_of_nonneg (by linarith : 0 ≤ z1 N)] at hsm
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at hsm
    simpa only [mul_comm] using hsm
  let L := log (N : ℝ)
  let Y := (N : ℝ) ^ (0.95 : ℝ)
  have hL1 : 1 ≤ L := hL
  have hLp' : 0 < L := hLp
  have hY0 : 0 ≤ Y := rpow_nonneg hNpos.le _
  have hg : 8 * K * L ^ 3 * L ^ A ≤ (M : ℝ) := by
    have hpow : L ^ 3 * L ^ A = L ^ (A + 3) := by
      rw [mul_comm, ← rpow_natCast, ← rpow_add hLp']
      norm_num
    have h' : 16 * K * (L ^ 3 * L ^ A) ≤ 2 * (M : ℝ) := by
      rw [hpow]
      exact hbound.trans hhalf
    linarith
  refine hsum.trans ?_
  change K * Y * (1 + L) * (1 + log (D : ℝ)) ^ 2 / M ≤ Y / L ^ A
  calc
    _ ≤ K * Y * (2 * L) * (2 * L) ^ 2 / M := by
      refine div_le_div_of_nonneg_right ?_ hMpos.le
      gcongr
      · linarith
      · linarith
    _ = Y * (8 * K * L ^ 3 / M) := by ring
    _ ≤ Y * (1 / L ^ A) := by
      apply mul_le_mul_of_nonneg_left _ hY0
      rw [div_le_div_iff₀ hMpos (rpow_pos_of_pos hLp' _), one_mul]
      exact hg
    _ = _ := by ring

/-- The Li centered switched error has a uniform pointwise bound in terms
of the interval length and the totient of the modulus. Cai page 603,
display 4.10. -/
theorem switched_abs_remainder_le777 (N : ℕ) (hN : 2 ≤ N) (hL : 1 ≤ log N)
    (E : Finset ℕ) (hE : E ⊆ Icc 1 N)
    (hlo : ∀ e ∈ E, exp 1 ≤ ((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)
    (d : ℕ) (hd : 0 < d) :
    |(((switchedIndex306 N E).filter (fun b => d ∣ N - b.1 * b.2)).card : ℝ) -
        (∑ e ∈ E, switchedLiTerm337 N e) / d.totient| ≤
      ((2 + 1 / log 2) * (N : ℝ) ^ (0.95 : ℝ) * log N) / d.totient := by
  let Y : ℝ := (N : ℝ) ^ (0.95 : ℝ)
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hlog2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hL0 : 0 ≤ log (N : ℝ) := by linarith
  have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hφd : (d.totient : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
  have hm (e : ℕ) (he : e ∈ E) : 0 ≤ switchedLiTerm337 N e ∧
      switchedLiTerm337 N e ≤ Y / e :=
    switchedLiTerm_bounds337 N e (mem_Icc.mp (hE he)).1 (hlo e he)
  have hmass : (∑ e ∈ E, switchedLiTerm337 N e) ≤ Y * (2 * log N) := by
    calc
      _ ≤ ∑ e ∈ E, Y / e := sum_le_sum fun e he => (hm e he).2
      _ ≤ ∑ e ∈ Icc 1 N, Y / e :=
        sum_le_sum_of_subset_of_nonneg hE (fun e _ _ => div_nonneg hY (Nat.cast_nonneg e))
      _ = Y * (harmonic N : ℝ) := by
        rw [harmonic_eq_sum_Icc, Rat.cast_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        simp [div_eq_mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_left ((harmonic_le_one_add_log N).trans (by linarith)) hY
  have hsum := sum_nonneg fun e he => (hm e he).1
  have hcount := switched_divisor_count_le777 N hN E d
  have hcount' : (((switchedIndex306 N E).filter (fun b => d ∣ N - b.1 * b.2)).card : ℝ) ≤
      (Y * (log N / log 2)) / d.totient := by
    calc
      _ ≤ (Y / (d : ℝ)) * (log N / log 2) := hcount
      _ ≤ (Y / (d.totient : ℝ)) * (log N / log 2) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hY hφ hφd)
          (div_nonneg hL0 hlog2.le)
      _ = _ := by ring
  calc
    _ ≤ (((switchedIndex306 N E).filter (fun b => d ∣ N - b.1 * b.2)).card : ℝ) +
        (∑ e ∈ E, switchedLiTerm337 N e) / d.totient := by
      rw [abs_le]
      constructor <;> linarith [div_nonneg hsum hφ.le,
        Nat.cast_nonneg (α := ℝ) (((switchedIndex306 N E).filter
          (fun b => d ∣ N - b.1 * b.2)).card)]
    _ ≤ Y * (log N / log 2) / d.totient + Y * (2 * log N) / d.totient :=
      add_le_add hcount' (div_le_div_of_nonneg_right hmass hφ.le)
    _ = _ := by ring

/-- The Selberg weighted divisor error is negligible at the switching level
of Cai page 603, conditional on the uniform Wu input of display 4.12. -/
theorem switched_selberg_remainder777
    (hwu : ∀ A : ℝ, 0 < A →
      ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, 0 < K ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ E : Finset ℕ,
        (∀ e ∈ E, 0 < e ∧ (e : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ)) →
        (∑ d ∈ (Icc 1 ⌊sw2Level337 N B⌋₊).filter (fun d => N.Coprime d), swWu337 N d E) ≤
          K * (N : ℝ) ^ (0.95 : ℝ) / log N ^ A)
    (η : ℝ) (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ E : Finset ℕ,
      (∀ e ∈ E, 0 < e ∧ (e : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) ∧
        ∀ p ∈ e.primeFactors, z1 N ≤ (p : ℝ)) →
      ∀ (z : ℕ) (y : ℝ), 2 ≤ z → z ≤ N → 1 ≤ y → y ≤ sw2Level337 N B → y ≤ N →
        (∑ d ∈ (Pprod N z).divisors.filter (fun d : ℕ => (d : ℝ) ≤ y),
          (3 : ℝ) ^ ω d * |(((switchedIndex306 N E).filter
            (fun b => d ∣ N - b.1 * b.2)).card : ℝ) -
            (∑ e ∈ E, switchedLiTerm337 N e) / d.totient|) ≤
            η * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) := by
  classical
  obtain ⟨B, hB, K, hK, nWu, hWu⟩ := hwu 20 (by norm_num)
  obtain ⟨nLi, hLi⟩ := switched_non_coprime_log_saving777 20
  obtain ⟨nEnd, hEnd⟩ := switched_endpoint_large337
  let M : ℝ := (2 + 1 / log 2) * exp 126
  let τ : ℝ := LeanLab.ChenExplicit.twinC
  have hτ : 0 < τ := LeanLab.ChenExplicit.twinC_pos
  have hM : 0 < M := by unfold M; positivity
  have hητ : 0 < η * τ := mul_pos hη hτ
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hev : ∀ᶠ N : ℕ in atTop, ∀ E : Finset ℕ,
      (∀ e ∈ E, 0 < e ∧ (e : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) ∧
        ∀ p ∈ e.primeFactors, z1 N ≤ (p : ℝ)) →
      ∀ (z : ℕ) (y : ℝ), 2 ≤ z → z ≤ N → 1 ≤ y → y ≤ sw2Level337 N B → y ≤ N →
        (∑ d ∈ (Pprod N z).divisors.filter (fun d : ℕ => (d : ℝ) ≤ y),
          (3 : ℝ) ^ ω d * |(((switchedIndex306 N E).filter
            (fun b => d ∣ N - b.1 * b.2)).card : ℝ) -
            (∑ e ∈ E, switchedLiTerm337 N e) / d.totient|) ≤
            η * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) := by
    filter_upwards [eventually_ge_atTop nWu, eventually_ge_atTop nLi,
      eventually_ge_atTop nEnd, eventually_ge_atTop (2 : ℕ),
      hl.eventually_ge_atTop (max 1 (M * (K + 1) / (η * τ) ^ 2))]
      with N hNW hNL hNE hN2 hNLg
    intro E hE z y hz2 hzN hy hyL hyN
    let L := log (N : ℝ)
    let Y := (N : ℝ) ^ (0.95 : ℝ)
    have hL : 1 ≤ L := (le_max_left ..).trans hNLg
    have hLp : 0 < L := by linarith
    have hY : 0 ≤ Y := by dsimp [Y]; positivity
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hfloor : ⌊y⌋₊ ≤ N := by exact_mod_cast (Nat.floor_le (by linarith)).trans hyN
    let T := (Pprod N z).divisors.filter (fun d : ℕ => (d : ℝ) ≤ y)
    let R : ℕ → ℝ := fun d =>
      |(((switchedIndex306 N E).filter (fun b => d ∣ N - b.1 * b.2)).card : ℝ) -
        (∑ e ∈ E, switchedLiTerm337 N e) / d.totient|
    let W : ℕ → ℝ := fun d => (3 : ℝ) ^ ω d
    have hRe (d : ℕ) : 0 ≤ R d := abs_nonneg _
    have hD (d : ℕ) (hd : d ∈ T) : 0 < d ∧ (d : ℝ) ≤ y ∧ d.Coprime N := by
      obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
      exact ⟨Nat.pos_of_mem_divisors hd1, hd2,
        (Pprod_coprime N z).coprime_dvd_left (Nat.dvd_of_mem_divisors hd1)⟩
    have hEsub : E ⊆ Icc 1 N := by
      intro e he
      have hpow : (N : ℝ) ^ (2 / 3 : ℝ) ≤ N := by
        simpa using rpow_le_rpow_of_exponent_le hN1 (by norm_num : (2 / 3 : ℝ) ≤ 1)
      exact mem_Icc.mpr ⟨(hE e he).1, by exact_mod_cast (hE e he).2.1.le.trans hpow⟩
    have hRsum : ∑ d ∈ T, R d ≤ (K + 1) * Y / L ^ (20 : ℕ) := by
      let O : ℕ → ℝ := fun d =>
        |∑ e ∈ E.filter (fun e => ¬ e.Coprime d), switchedLiTerm337 N e / d.totient|
      have hRW : ∑ d ∈ T, swWu337 N d E ≤ K * Y / L ^ (20 : ℝ) := by
        refine le_trans ?_ (hWu N hNW E fun e he => ⟨(hE e he).1, (hE e he).2.1⟩)
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => abs_nonneg _)
        intro d hd
        obtain ⟨hdpos, hdy, hcop⟩ := hD d hd
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hdpos, Nat.le_floor (hdy.trans hyL)⟩, hcop.symm⟩
      have hRO : ∑ d ∈ T, O d ≤ Y / L ^ (20 : ℝ) := by
        refine le_trans ?_ (hLi N hNL E
          (fun e he => ⟨(hE e he).1, (hE e he).2.1.le, (hE e he).2.2⟩) ⌊y⌋₊ hfloor)
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => abs_nonneg _)
        intro d hd
        obtain ⟨hdpos, hdy, _⟩ := hD d hd
        exact mem_Icc.mpr ⟨hdpos, Nat.le_floor hdy⟩
      have heq : L ^ (20 : ℝ) = L ^ (20 : ℕ) := by
        rw [← Real.rpow_natCast]; norm_num
      calc
        _ ≤ ∑ d ∈ T, (swWu337 N d E + O d) := by
          apply sum_le_sum
          intro d hd
          exact switched_remainder_split337 N d (hD d hd).2.2.symm E
        _ ≤ K * Y / L ^ (20 : ℝ) + Y / L ^ (20 : ℝ) := by
          rw [sum_add_distrib]
          exact add_le_add hRW hRO
        _ = _ := by rw [heq]; ring
    have hR9 : ∑ d ∈ T, W d ^ 2 * R d ≤ M * Y * L ^ (10 : ℕ) := by
      let F := (2 + 1 / log 2) * Y * L
      have hF : 0 ≤ F := by dsimp [F]; positivity
      have hlogz : log (z : ℝ) ≤ L :=
        log_le_log (by exact_mod_cast (show 0 < z by omega)) (by exact_mod_cast hzN)
      have hlogz0 : 0 ≤ log (z : ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ z by omega))
      calc
        _ ≤ ∑ d ∈ T, (9 : ℝ) ^ ω d * (F / d.totient) := by
          apply sum_le_sum
          intro d hd
          have h9 : W d ^ 2 = (9 : ℝ) ^ ω d := by
            dsimp [W]
            rw [← pow_mul, Nat.mul_comm, pow_mul]
            norm_num
          rw [h9]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact switched_abs_remainder_le777 N hN2 hL E hEsub
            (fun e he => hEnd N hNE e (hE e he).1 (hE e he).2.1.le) d (hD d hd).1
        _ ≤ ∑ d ∈ (Pprod N z).divisors, (9 : ℝ) ^ ω d * (F / d.totient) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
        _ = F * M9 N z := by
          rw [M9, Finset.mul_sum]
          apply sum_congr rfl
          intro d _
          ring
        _ ≤ F * (exp 126 * L ^ (9 : ℕ)) := by
          apply mul_le_mul_of_nonneg_left _ hF
          exact (LeanLab.Routes.U1436.M9_le N z hz2).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogz0 hlogz _) (by positivity))
        _ = _ := by dsimp [F, M]; ring
    have hconst : M * (K + 1) ≤ (η * τ) ^ 2 * L ^ 6 := by
      have hx : M * (K + 1) / (η * τ) ^ 2 ≤ L := (le_max_right ..).trans hNLg
      rw [div_le_iff₀ (by positivity)] at hx
      have hL6 : L ≤ L ^ 6 := by
        have h := mul_le_mul_of_nonneg_left (one_le_pow₀ hL (n := 5)) hLp.le
        calc L = L * 1 := by ring
          _ ≤ L * L ^ 5 := h
          _ = _ := by ring
      exact hx.trans (by simpa only [mul_comm] using
        mul_le_mul_of_nonneg_left hL6 (sq_nonneg (η * τ)))
    have hweight : ∑ d ∈ T, W d * R d ≤ η * τ * Y / L ^ 2 := by
      have hCauchy := cs_weighted T W R hRe
      have hsq := hCauchy.trans (mul_le_mul hR9 hRsum
        (sum_nonneg (fun d _ => hRe d)) (by positivity))
      apply le_of_sq_le_sq _ (by positivity : 0 ≤ η * τ * Y / L ^ 2)
      refine hsq.trans ?_
      calc
        _ = M * (K + 1) * Y ^ 2 / L ^ 10 := by field_simp
        _ ≤ ((η * τ) ^ 2 * L ^ 6) * Y ^ 2 / L ^ 10 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hconst (sq_nonneg Y))
            (by positivity)
        _ = _ := by field_simp
    change (∑ d ∈ T, W d * R d) ≤ _
    refine hweight.trans ?_
    have hC : τ ≤ C N := le_mul_of_one_le_right hτ.le
      (LeanLab.ChenExplicit.one_le_oddFactor N)
    calc
      _ ≤ η * C N * Y / L ^ 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC hη.le) hY)
          (sq_nonneg L)
      _ = _ := by ring
  obtain ⟨N0, h0⟩ := eventually_atTop.mp hev
  exact ⟨B, hB, N0, h0⟩

/-- For even N, a real cutoff one larger than the integer z keeps exactly
the primes at most z used in the Selberg sieve. Cai, page 602, display 4.9. -/
private theorem switched_selberg_primes_eq777 (N z : ℕ) (he : Even N) :
    LeanLab.ChenExplicit.primesBelowIn {p : ℕ | p.Prime ∧ p.Coprime N} ((z : ℝ) + 1) =
      LeanLab.Routes.U1431.Pset N z := by
  classical
  ext p
  rw [LeanLab.Routes.U1431.mem_Pset]
  simp only [LeanLab.ChenExplicit.primesBelowIn, mem_filter, mem_range, Set.mem_ofPred_eq,
    ← Nat.cast_succ, Nat.ceil_natCast]
  constructor
  · rintro ⟨hpz, hpr, hpc⟩
    exact ⟨by omega, hpr, by have := cai_primes_odd306 N p he hpr hpc; omega,
      (Nat.Prime.coprime_iff_not_dvd hpr).mp hpc⟩
  · rintro ⟨hpz, hpr, _, hpn⟩
    exact ⟨by omega, hpr, (Nat.Prime.coprime_iff_not_dvd hpr).mpr hpn⟩

/-- The switched prime count has Cai's leading coefficient with an arbitrary
multiplicative reserve. The only analytic hypothesis is the uniform Wu bound
in display 4.12. Cai pages 602 to 604, displays 4.9 to 4.15. -/
theorem switched_selberg_prime_count777
    (hwu : ∀ A : ℝ, 0 < A →
      ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, 0 < K ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ E : Finset ℕ,
        (∀ e ∈ E, 0 < e ∧ (e : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ)) →
        (∑ d ∈ (Icc 1 ⌊sw2Level337 N B⌋₊).filter (fun d => N.Coprime d), swWu337 N d E) ≤
          K * (N : ℝ) ^ (0.95 : ℝ) / log N ^ A)
    (η δ : ℝ) (hη : 0 < η) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N → ∀ E : Finset ℕ,
      (∀ e ∈ E, 0 < e ∧ (e : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) ∧
        ∀ p ∈ e.primeFactors, z1 N ≤ (p : ℝ)) →
      (((switchedClosedIndex337 N E).filter (fun b => (N - b.1 * b.2).Prime)).card : ℝ) ≤
        (1 + η) ^ 3 * (8 / (2 * (0.95 : ℝ) - 1)) * C N *
          (∑ e ∈ E, switchedLiTerm337 N e) / log N +
          δ * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) := by
  classical
  obtain ⟨B, hB, nR, hR⟩ := switched_selberg_remainder777 hwu (δ / 2) (by positivity)
  obtain ⟨nS, hS⟩ := switched_small_value_loss337 (δ / 2) (by positivity)
  obtain ⟨nE, hEmin⟩ := switched_endpoint_large337
  obtain ⟨y0, hden⟩ := switched_selberg_denominator_eventually777 η hη
  let a : ℝ := 0.45 / (1 + η)
  have ha : 0 < a := by unfold a; positivity
  have ha45 : a < 0.45 := by
    change (0.45 : ℝ) / (1 + η) < 0.45
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hlvl := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_rpow_atTop B (by linarith : 0 < 0.45 - a)).bound one_pos)
  have hlarge := ((tendsto_rpow_atTop ha).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (max 4 y0)
  have hfactor := ((tendsto_rpow_atTop (by linarith : 0 < 0.225 - a / 2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 3
  have hev : ∀ᶠ N : ℕ in atTop, Even N → ∀ E : Finset ℕ,
      (∀ e ∈ E, 0 < e ∧ (e : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) ∧
        ∀ p ∈ e.primeFactors, z1 N ≤ (p : ℝ)) →
      (((switchedClosedIndex337 N E).filter (fun b => (N - b.1 * b.2).Prime)).card : ℝ) ≤
        (1 + η) ^ 3 * (8 / (2 * (0.95 : ℝ) - 1)) * C N *
          (∑ e ∈ E, switchedLiTerm337 N e) / log N +
          δ * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) := by
    filter_upwards [hlvl, hlarge, hfactor, eventually_ge_atTop nR,
      eventually_ge_atTop nS, eventually_ge_atTop nE, eventually_ge_atTop (2 : ℕ)]
      with N hly hyLarge hfactorN hNR hNS hNE hN2
    intro he E hE
    let y : ℝ := (N : ℝ) ^ a
    let z : ℕ := ⌈sqrt y⌉₊
    let L := log (N : ℝ)
    let X := ∑ e ∈ E, switchedLiTerm337 N e
    let scale := C N * (N : ℝ) ^ (0.95 : ℝ) / L ^ 2
    have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hNp : (0 : ℝ) < N := by linarith
    have hLp : 0 < L := log_pos hN1
    change max 4 y0 ≤ y at hyLarge
    have hy4 : 4 ≤ y := (le_max_left ..).trans hyLarge
    have hy : 1 ≤ y := by linarith
    have hyN : y ≤ N := by
      dsimp [y]
      simpa using rpow_le_rpow_of_exponent_le hN1.le (by linarith : a ≤ 1)
    have hzsqrt : sqrt y ≤ z := Nat.le_ceil _
    have hyz : y ≤ (z : ℝ) ^ 2 := (Real.sqrt_le_iff.mp hzsqrt).2
    have hz2 : 2 ≤ z := by
      have hs := sqrt_le_sqrt hy4
      norm_num at hs
      exact_mod_cast hs.trans hzsqrt
    have hyL : y ≤ sw2Level337 N B := by
      change ‖L ^ B‖ ≤ 1 * ‖(N : ℝ) ^ (0.45 - a)‖ at hly
      rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hLp.le _),
        Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hNp.le _)] at hly
      unfold sw2Level337
      apply (le_div_iff₀ (rpow_pos_of_pos hLp _)).mpr
      calc y * L ^ B ≤ y * (N : ℝ) ^ (0.45 - a) := mul_le_mul_of_nonneg_left hly (by linarith)
        _ = (N : ℝ) ^ (0.45 : ℝ) := by
          dsimp [y]
          rw [← rpow_add hNp, show a + (0.45 - a) = (0.45 : ℝ) by ring]
    have hcut : (z : ℝ) + 1 ≤ (N : ℝ) ^ (0.225 : ℝ) := by
      have hceil := (Nat.ceil_lt_add_one (sqrt_nonneg y)).le
      change (z : ℝ) ≤ sqrt y + 1 at hceil
      have hroot : sqrt y = (N : ℝ) ^ (a / 2) := by
        dsimp [y]
        rw [sqrt_eq_rpow, ← rpow_mul hNp.le]
        congr 1
        ring
      have hm : (1 : ℝ) ≤ (N : ℝ) ^ (a / 2) := one_le_rpow hN1.le (by positivity)
      change 3 ≤ (N : ℝ) ^ (0.225 - a / 2) at hfactorN
      calc
        _ ≤ (N : ℝ) ^ (a / 2) + 2 := by linarith
        _ ≤ (N : ℝ) ^ (a / 2) * 3 := by linarith
        _ ≤ (N : ℝ) ^ (a / 2) * (N : ℝ) ^ (0.225 - a / 2) :=
          mul_le_mul_of_nonneg_left hfactorN (by positivity)
        _ = _ := by rw [← rpow_add hNp]; congr 1; ring
    have hzN : z ≤ N := by
      have h := rpow_le_rpow_of_exponent_le hN1.le (by norm_num : (0.225 : ℝ) ≤ 1)
      rw [rpow_one] at h
      exact_mod_cast (show (z : ℝ) ≤ N by linarith [hcut.trans h])
    let s := gbSieve N z y hy
    let G := selbergBoundingSum s
    have hG : 0 < G := selbergBoundingSum_pos s
    have hX : 0 ≤ X := by
      apply sum_nonneg
      intro e heE
      exact (switchedLiTerm_bounds337 N e (hE e heE).1
        (hEmin N hNE e (hE e heE).1 (hE e heE).2.1.le)).1
    have hd := hden N z hN2 he y hy ((le_max_right ..).trans hyLarge) hyz
    have hlogy : log y = a * L := log_rpow hNp a
    have hc : (8 / (2 * (0.95 : ℝ) - 1)) = 80 / 9 := by norm_num
    let M : ℝ := (1 + η) ^ 3 * (80 / 9)
    have hM : 0 < M := by dsimp [M]; positivity
    have hnormalize : L ≤ M * C N * G := by
      change (log y / 2) / (1 + η) ^ 2 ≤ 2 * C N * G at hd
      rw [hlogy] at hd
      have hm : (a * L / 2) / (1 + η) ^ 2 = 2 * (L / M) := by
        dsimp [a, M]
        have ht : 0 < 1 + η := by linarith
        field_simp [ht.ne']
        ring
      rw [hm] at hd
      have h : L / M ≤ C N * G := by linarith only [hd]
      calc
        L ≤ C N * G * M := (div_le_iff₀ hM).mp h
        _ = _ := by ring
    have hmain : X / G ≤ M * C N * X / L := by
      apply (div_le_iff₀ hG).mpr
      rw [div_mul_eq_mul_div, le_div_iff₀ hLp]
      calc X * L ≤ X * (M * C N * G) := mul_le_mul_of_nonneg_left hnormalize hX
        _ = _ := by ring
    have hcard : E.card ≤ ⌈(N : ℝ) ^ (2 / 3 : ℝ)⌉₊ := by
      rw [← card_range ⌈(N : ℝ) ^ (2 / 3 : ℝ)⌉₊]
      apply card_le_card
      intro e heE
      exact mem_range.mpr (Nat.lt_ceil.mpr (hE e heE).2.1)
    have hsmall := hS N hNS E hcard ((z : ℝ) + 1) hcut
    have hcount := switched_selberg_finite777 N E z y hy
    have hrem := hR N hNR E hE z y hz2 hzN hy hyL hyN
    have hp0 := switched_closed_selection337 N hN2 E Nat.Prime
    have hp1 := switched_prime_sift337 N hN2 E {p : ℕ | p.Prime ∧ p.Coprime N}
      (fun p hp => hp.1) ((z : ℝ) + 1)
    dsimp only at hp1
    rw [switched_selberg_primes_eq777 N z he] at hp1
    change _ ≤ ((switchedIndex306 N E).filter (fun b => (N - b.1 * b.2).Coprime
      (Pprod N z))).card + E.card * ⌈(z : ℝ) + 1⌉₊ at hp1
    have hcombine := hp0.trans (Nat.add_le_add_right hp1 E.card)
    rw [Nat.add_assoc, ← Nat.mul_add_one] at hcombine
    have hcombineR : (((switchedClosedIndex337 N E).filter
        (fun b => (N - b.1 * b.2).Prime)).card : ℝ) ≤
      (((switchedIndex306 N E).filter (fun b => (N - b.1 * b.2).Coprime
        (Pprod N z))).card : ℝ) + (E.card * (⌈(z : ℝ) + 1⌉₊ + 1) : ℝ) := by exact_mod_cast hcombine
    rw [hc]
    change _ ≤ M * C N * X / L + δ * scale
    calc
      _ ≤ _ := hcombineR
      _ ≤ (X / G + _) + (E.card * (⌈(z : ℝ) + 1⌉₊ + 1) : ℝ) :=
        add_le_add hcount le_rfl
      _ ≤ (M * C N * X / L + (δ / 2) * scale) + (δ / 2) * scale :=
        add_le_add (add_le_add hmain hrem) hsmall
      _ = _ := by ring
  obtain ⟨N0, h0⟩ := eventually_atTop.mp hev
  exact ⟨N0, fun N he hN => h0 N hN he⟩

/-- Both switched estimates on Cai page 604 follow from the uniform short
interval mean value bound in display 4.12. The Selberg denominator and the
Li mass estimates supply the other analytic steps. -/
theorem sieve_two_three_of_wu777
    (hwu : ∀ A : ℝ, 0 < A →
      ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, 0 < K ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ E : Finset ℕ,
        (∀ e ∈ E, 0 < e ∧ (e : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ)) →
        (∑ d ∈ (Icc 1 ⌊sw2Level337 N B⌋₊).filter (fun d => N.Coprime d), swWu337 N d E) ≤
          K * (N : ℝ) ^ (0.95 : ℝ) / log N ^ A) :
    (∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (S2 N 0.95 : ℝ) ≤ 6.8086 * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2)) ∧
    (∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (S3 N 0.95 : ℝ) ≤ 0.1564 * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2)) := by
  let η : ℝ := 0.0000001
  let δ : ℝ := 0.000001
  have hη : 0 < η := by norm_num [η]
  have hδ : 0 < δ := by norm_num [δ]
  obtain ⟨nC, hC⟩ := switched_selberg_prime_count777 hwu η δ hη hδ
  obtain ⟨n2, h2⟩ := leaf337_two_pair_sum δ hδ
  obtain ⟨n3, h3⟩ := leaf337_three_pair_sum δ hδ
  have hev : ∀ᶠ N : ℕ in atTop, Even N →
      (S2 N 0.95 : ℝ) ≤ 6.8086 * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) ∧
      (S3 N 0.95 : ℝ) ≤ 0.1564 * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) := by
    filter_upwards [eventually_ge_atTop nC, eventually_ge_atTop n2, eventually_ge_atTop n3,
      sw2X_upper337 η hη, sw3X_upper337 η hη, eventually_ge_atTop (2 : ℕ)]
      with N hNC hN2pair hN3pair hX2 hX3 hN2
    intro he
    let c : ℝ := 8 / (2 * (0.95 : ℝ) - 1)
    let Y : ℝ := (N : ℝ) ^ (0.95 : ℝ)
    let L : ℝ := log N
    let scale : ℝ := C N * Y / L ^ 2
    have hc : 0 < c := by norm_num [c]
    have hL : 0 < L := log_pos (by exact_mod_cast (show 1 < N by omega))
    have hC0 : 0 ≤ C N := (mul_pos LeanLab.ChenExplicit.twinC_pos
      (zero_lt_one.trans_le (LeanLab.ChenExplicit.one_le_oddFactor N))).le
    have hscale : 0 ≤ scale := (leaf118_scale_pos N hN2).le
    have htransfer (X P : ℝ) (hX : X ≤ (1 + η) * (Y * P)) :
        (1 + η) ^ 3 * c * C N * X / L ≤ (1 + η) ^ 4 * (c * L * P) * scale := by
      calc
        _ ≤ (1 + η) ^ 3 * c * C N * ((1 + η) * (Y * P)) / L :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX (by positivity)) hL.le
        _ = _ := by dsimp [scale]; field_simp
    have hrange2 (e : ℕ) (heE : e ∈ switchedE118 N) :
        0 < e ∧ (e : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) ∧
        ∀ p ∈ e.primeFactors, z1 N ≤ (p : ℝ) := by
      obtain ⟨hepos, herough⟩ := switchedE_rough337 N e hN2 heE
      refine ⟨hepos, ?_, herough⟩
      obtain ⟨b, hb, rfl⟩ := mem_image.mp heE
      obtain ⟨_, _, hp1, hp2, hq1, hq2, _⟩ :=
        (mem_switchedPairs118_iff N b.1 b.2 hN2).mp hb
      have h := (switched_product_range118 (N : ℝ) b.1 b.2
        (by exact_mod_cast (show 1 < N by omega)) hp1 hp2 hq1 hq2).2
      exact_mod_cast h
    have hrange3 (e : ℕ) (heE : e ∈ switchedThreeE306 N) :
        0 < e ∧ (e : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) ∧
        ∀ p ∈ e.primeFactors, z1 N ≤ (p : ℝ) := by
      obtain ⟨hepos, hu⟩ := switchedThreeE_range337 N e hN2 heE
      exact ⟨hepos, hu, switchedThreeE_rough337 N e hN2 heE⟩
    have hcount2 := hC N he hNC (switchedE118 N) hrange2
    have hcount3 := hC N he hNC (switchedThreeE306 N) hrange3
    have hLi2 := htransfer _ _ hX2
    have hLi3 := htransfer _ _ hX3
    change (1 + η) ^ 3 * c * C N * sw2X337 N / L ≤
      (1 + η) ^ 4 * sieveTwoPairSum337 N * scale at hLi2
    change (1 + η) ^ 3 * c * C N * sw3X337 N / L ≤
      (1 + η) ^ 4 * sieveThreePairSum337 N * scale at hLi3
    have hpair2 := (h2 N hN2pair).trans (add_le_add
      (show sieveTwoCoefficient337 ≤ 6.8085 from eq414_margin118) (le_refl δ))
    have hpair3 := (h3 N hN3pair).trans (add_le_add
      (show sieveThreeCoefficient337 ≤ 0.15635 from eq415_margin118) (le_refl δ))
    have hnum2 : (1 + η) ^ 4 * (6.8085 + δ) + δ ≤ 6.8086 := by norm_num [η, δ]
    have hnum3 : (1 + η) ^ 4 * (0.15635 + δ) + δ ≤ 0.1564 := by norm_num [η, δ]
    have hcoef2 := (add_le_add
      (mul_le_mul_of_nonneg_left hpair2 (by positivity : 0 ≤ (1 + η) ^ 4)) (le_refl δ)).trans hnum2
    have hcoef3 := (add_le_add
      (mul_le_mul_of_nonneg_left hpair3 (by positivity : 0 ≤ (1 + η) ^ 4)) (le_refl δ)).trans hnum3
    constructor
    · refine (Nat.cast_le.mpr (sieve_two_closed337 N hN2)).trans (hcount2.trans ?_)
      calc
        _ ≤ (1 + η) ^ 4 * sieveTwoPairSum337 N * scale + δ * scale := add_le_add hLi2 le_rfl
        _ = ((1 + η) ^ 4 * sieveTwoPairSum337 N + δ) * scale := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcoef2 hscale
    · refine (Nat.cast_le.mpr (sieve_three_closed337 N hN2)).trans (hcount3.trans ?_)
      calc
        _ ≤ (1 + η) ^ 4 * sieveThreePairSum337 N * scale + δ * scale := add_le_add hLi3 le_rfl
        _ = ((1 + η) ^ 4 * sieveThreePairSum337 N + δ) * scale := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcoef3 hscale
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  exact ⟨⟨N0, fun N he hN => (hN0 N hN he).1⟩, ⟨N0, fun N he hN => (hN0 N hN he).2⟩⟩

end LeanLab.Cai2002

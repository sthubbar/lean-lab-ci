/-
P0069, pages 24, 32, 41 and 42. A recut of SplitP05UpperKept.leaf_upper_schedule.
The finite retained family, the C5 region data and the C7 reference density
are supplied as separate inputs. The proof uses the same data in the signed
identity, the analytic estimates and the assembled conclusion.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_P05_upper_kept
import LeanLab.BHP1997.PrimeSample905
import LeanLab.BHP1997.Decomp529a
import LeanLab.BHP1997.Task906InitialTruncation
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

namespace LeanLab.BHP1997.P05UpperSchedule920

open Classical Filter
open Decomp312c DecompC165b MinorantDefs1208 Task308
open scoped BigOperators Topology

set_option quotPrecheck false

local notation "Region42" => {α : Fin 5 → ℝ | α 0 ≤ α 1 ∧ α 1 ≤ α 2 ∧ α 2 ≤ α 3 ∧
  α 3 ≤ α 4 ∧ α 4 ≤ 1 - ∑ i, α i ∧ 1 - ∑ i, α i < 0.18 ∧
  0.46 ≤ α 0 + α 1 + α 2 ∧ α 0 + α 1 + α 2 ≤ 0.5}

local notation "c5Cut" => (fun (n : Fin 6 → ℕ) (i : Fin 6) =>
  if i = Fin.last 5 then ((n 4 : ℕ) : ℝ) else ((n i : ℕ) : ℝ))

local notation "bump" => (⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ))
local notation "dyadic" => (fun x : ℝ => Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊)
local notation "taperSift" => (fun (a : ℝ → ℕ → ℝ) (x : ℝ) (k : ℕ) =>
  bump ((k : ℝ) / x) * section4SiftedFamily a x k)

local notation "prefixFiber" => (fun (D : (Fin 7 → ℝ) → Prop)
    (z : (Fin 8 → ℕ) → Fin 8 → ℝ) (x : ℝ) (k u : ℕ) =>
  ((Fintype.piFinset fun _ : Fin 8 => k.divisors).filter
    (fun p => (∏ i, p i) = k ∧ D (fun i : Fin 7 => Real.log (p i.castSucc : ℝ) / Real.log x))).filter
    (fun p => (∏ i, roughIndicator (p i) ⌈z p i⌉₊) ≠ 0 ∧ (∏ i : Fin 7, p i.castSucc) = u))

local notation "positiveMeanValue41" => (fun (ε : ℝ) (a : ℝ → ℕ → ℝ) =>
  ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
    1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
    (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
      ‖∑ k ∈ dyadic x, (a x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half t‖) ≤
      C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A))

local notation "referenceDensityFor" => (fun (v : ℝ) (a : ℝ → ℕ → ℝ)
    (P : ∀ q : ℕ, DirichletCharacter ℂ q → Prop) =>
  ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
    1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, P q χ →
      ‖referenceAverage a x χ - Thm2.delta χ * v / Real.log x‖ ≤ C * Real.log x ^ (-A))

/-- LEAF: EASY. P0069 page 32, displays 4.24 and 4.25.
At a nonzero index the initial rough term is the depth zero signed Buchstab sum.
The sole factor is the index itself. -/
theorem leaf_buchstab_zero_depth (x z : ℝ) {k : ℕ} (hk : k ≠ 0) :
    buchstabSum 0 (fun _ => True) (fun _ _ => z) x k = roughIndicator k ⌈z⌉₊ := by
  classical
  simp only [buchstabSum, and_true, pow_zero, one_mul]
  rw [Finset.sum_eq_single (fun _ : Fin 1 => k)]
  · exact Fin.prod_univ_one _
  · intro n hn hne
    have hprod : n 0 = k := (Fin.prod_univ_one n).symm.trans (Finset.mem_filter.mp hn).2
    exact (hne (funext fun i => by rw [Fin.eq_zero i, hprod])).elim
  · intro hn
    exfalso
    apply hn
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨fun _ => Nat.mem_divisors.mpr ⟨dvd_rfl, hk⟩, Fin.prod_univ_one _⟩

/-- LEAF: MEDIUM. P0069 pages 32 and 42, display 4.25.
A C7 fiber over a fixed prefix product u has at most the seventh power of the
divisor count of u tuples. Each prefix coordinate divides u. The final coordinate
is fixed by u and the index k. -/
theorem leaf_c7_prefix_fiber_card (D : (Fin 7 → ℝ) → Prop)
    (z : (Fin 8 → ℕ) → Fin 8 → ℝ) (x : ℝ) {k u : ℕ} (hu : u ∈ k.divisors) :
    (prefixFiber D z x k u).card ≤ u.divisors.card ^ 7 := by
  classical
  let fiber := prefixFiber D z x k u
  let first (p : Fin 8 → ℕ) (i : Fin 7) := p i.castSucc
  let options := Fintype.piFinset fun _ : Fin 7 => u.divisors
  have hu0 := Nat.pos_of_mem_divisors hu
  have prefix_eq {p : Fin 8 → ℕ} (hp : p ∈ fiber) :
      (∏ i : Fin 7, p i.castSucc) = u :=
    (Finset.mem_filter.mp hp).2.2
  have product_eq {p : Fin 8 → ℕ} (hp : p ∈ fiber) : (∏ i, p i) = k :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
  have hmap : Set.MapsTo first (fiber : Set (Fin 8 → ℕ)) (options : Set (Fin 7 → ℕ)) := by
    intro p hp
    apply Fintype.mem_piFinset.mpr
    intro i
    refine Nat.mem_divisors.mpr ⟨?_, hu0.ne'⟩
    rw [← prefix_eq hp]
    exact Finset.dvd_prod_of_mem (fun j : Fin 7 => p j.castSucc) (Finset.mem_univ i)
  have hinj : Set.InjOn first (fiber : Set (Fin 8 → ℕ)) := by
    intro p hp q hq hfirst
    have hprodP := product_eq hp
    have hprodQ := product_eq hq
    rw [Fin.prod_univ_castSucc, prefix_eq hp] at hprodP
    rw [Fin.prod_univ_castSucc, prefix_eq hq] at hprodQ
    funext i
    exact Fin.lastCases (Nat.mul_left_cancel hu0 (hprodP.trans hprodQ.symm))
      (fun j => congrFun hfirst j) i
  exact (Finset.card_le_card_of_injOn first hmap hinj).trans_eq
    (Fintype.card_piFinset_const _ _)

/-- LEAF: MEDIUM. P0069 page 24, display 4.1.
For real coefficients the estimate at positive heights gives the lab's estimate
at both signs. At negative height use the conjugate character and conjugate
the Dirichlet polynomial. -/
theorem leaf_mean_value_of_positive_heights {ε : ℝ} {a : ℝ → ℕ → ℝ}
    (h : positiveMeanValue41 ε a) : MeanValue41 ε a := by
  intro A hA
  obtain ⟨C, X, hbound⟩ := h A hA
  refine ⟨C, X, ?_⟩
  intro x hx q hq hqA χ σ hσ
  have hsign : σ = -1 ∨ σ = 1 := by simpa using hσ
  rcases hsign with rfl | rfl
  · simp_rw [neg_one_mul,
      LowerSupply795.Recut888.norm_dirichlet_sum_neg_eq_star (a x) (dyadic x) χ]
    exact hbound x hx q hq hqA (star χ)
  · simpa only [one_mul] using hbound x hx q hq hqA χ

/-- P0069 page 32 displays 4.24 and 4.25, and page 41.
The seven signed depth transitions telescope. The discarded terms from
depths five and seven move to the left of the terminal identity. -/
theorem terminal_identity_from_depth_transitions
    (ρ seed d5 d7 : ℝ) {n : ℕ} (depth : Fin n → ℕ) (kept : Fin n → ℝ)
    (remaining : ℕ → ℝ)
    (hdepth : ∀ i, 0 < depth i ∧ depth i ≤ 7)
    (hstart : remaining 0 = ρ - seed) (hend : remaining 7 = 0)
    (hstep : ∀ j : Fin 7, remaining j - remaining ((j : ℕ) + 1) =
      (∑ i, if depth i = (j : ℕ) + 1 then kept i else 0) +
        (if (j : ℕ) = 4 then d5 else 0) + (if (j : ℕ) = 6 then d7 else 0)) :
    ρ + (-d5 + -d7) = seed + ∑ i, kept i := by
  classical
  have hkept : (∑ j : Fin 7, ∑ i, if depth i = (j : ℕ) + 1 then kept i else 0) =
      ∑ i, kept i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨hi0, hi7⟩ := hdepth i
    let j₀ : Fin 7 := ⟨depth i - 1, by omega⟩
    have hj (j : Fin 7) : depth i = (j : ℕ) + 1 ↔ j = j₀ := by
      rw [Fin.ext_iff]
      dsimp [j₀]
      omega
    simp [hj]
  have hdiscard (j : Fin 7) (a : ℝ) :
      (∑ d : Fin 7, if (d : ℕ) = (j : ℕ) then a else 0) = a := by
    simp [← Fin.ext_iff]
  have htelescope : (∑ j : Fin 7, (remaining j - remaining ((j : ℕ) + 1))) =
      remaining 0 - remaining 7 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => remaining j - remaining (j + 1)),
      Finset.sum_range_sub']
  have hsum : (∑ j : Fin 7, (remaining j - remaining ((j : ℕ) + 1))) =
      ∑ j : Fin 7, ((∑ i, if depth i = (j : ℕ) + 1 then kept i else 0) +
        (if (j : ℕ) = 4 then d5 else 0) + (if (j : ℕ) = 6 then d7 else 0)) :=
    Finset.sum_congr rfl fun j _ => hstep j
  have h5 : (∑ j : Fin 7, if (j : ℕ) = 4 then d5 else 0) = d5 :=
    hdiscard ⟨4, by decide⟩ d5
  have h7 : (∑ j : Fin 7, if (j : ℕ) = 6 then d7 else 0) = d7 :=
    hdiscard ⟨6, by decide⟩ d7
  rw [htelescope, Finset.sum_add_distrib, Finset.sum_add_distrib, hkept,
    h5, h7, hstart, hend] at hsum
  linarith

/-- P0069 pages 24 and 33, with the C7 contribution on page 42.
CONDITIONAL on the principal character reference-density estimate and the
nonprincipal reference-window cancellation estimate. -/
theorem reference_density_of_character_cases {v : ℝ} {a : ℝ → ℕ → ℝ}
    (hprincipal : referenceDensityFor v a (fun _ χ => χ = 1))
    (hnonprincipal : referenceDensityFor 0 a (fun _ χ => χ ≠ 1)) :
    ReferenceDensity v a := by
  intro A hA
  obtain ⟨Cp, Xp, hp⟩ := hprincipal A hA
  obtain ⟨Cn, Xn, hn⟩ := hnonprincipal A hA
  refine ⟨max Cp Cn, max (max Xp Xn) 1, fun x hx q hq hqx χ => ?_⟩
  have hpX : Xp ≤ x := (le_max_left Xp Xn).trans ((le_max_left _ _).trans hx)
  have hnX : Xn ≤ x := (le_max_right Xp Xn).trans ((le_max_left _ _).trans hx)
  have hlog : 0 ≤ Real.log x ^ (-A) :=
    Real.rpow_nonneg (Real.log_nonneg ((le_max_right _ _).trans hx)) _
  by_cases hχ : χ = 1
  · exact (hp x hpX q hq hqx χ hχ).trans
      (mul_le_mul_of_nonneg_right (le_max_left Cp Cn) hlog)
  · have hc := (hn x hnX q hq hqx χ hχ).trans
      (mul_le_mul_of_nonneg_right (le_max_right Cp Cn) hlog)
    simpa only [Thm2.delta, ite_eq_right hχ, zero_mul, zero_div, sub_zero] using hc

/-- P0069 page 32 display 4.25 and the C7 fiber on page 42.
A prefix with at most B prime factors counted with multiplicity has at most
two to the power B divisors. -/
theorem prefix_divisors_of_factor_count {u B : ℕ} (hu : u ≠ 0)
    (hcount : u.primeFactorsList.length ≤ B) : u.divisors.card ≤ 2 ^ B := by
  have hsum : u.factorization.sum (fun _ e => e) = u.primeFactorsList.length := by
    rw [← ArithmeticFunction.cardFactors_eq_sum_factorization, ArithmeticFunction.cardFactors_apply]
  calc
    u.divisors.card = ∏ p ∈ u.primeFactors, (u.factorization p + 1) := Nat.card_divisors hu
    _ ≤ ∏ p ∈ u.primeFactors, (2 : ℕ) ^ u.factorization p := by
      refine Finset.prod_le_prod fun p _ => ?_
      simpa using Nat.choose_succ_le_two_pow (u.factorization p) 1
    _ = 2 ^ u.primeFactorsList.length := by
      rw [Finset.prod_pow_eq_pow_sum, ← Nat.support_factorization u]
      change 2 ^ (u.factorization.sum fun _ e => e) = _
      rw [hsum]
    _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hcount

/-- P0069 pages 24, 32, 41 and 42. CONDITIONAL on the EASY depth-zero leaf,
the seven signed depth transitions, the C5 region certificates, the prime factor count bound
on active C7 prefixes, the two C7 character estimates, and the positive-height bounds for the
seed and each retained term. The seed cutoff in the paper is x to the power 11 over 90.
The conclusion is the existential schedule of SplitP05UpperKept.leaf_upper_schedule. -/
theorem upper_schedule_of_terminal_data
    (ε : ℝ) (seedCut : ℝ → ℝ)
    (D5 : Fin 12 → (Fin 5 → ℝ) → Prop) (D7 : (Fin 7 → ℝ) → Prop)
    (z7 : (Fin 8 → ℕ) → Fin 8 → ℝ) (B n : ℕ) (depth : Fin n → ℕ)
    (region : ∀ i, ℝ → (Fin (depth i) → ℝ) → Prop)
    (cut : ∀ i, ℝ → (Fin (depth i + 1) → ℕ) → Fin (depth i + 1) → ℝ)
    (hcontain : ∀ r α, D5 r α → α ∈ Region42)
    (hpoly : ∀ r, ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
      ∀ α, D5 r α ↔ ∀ l, ∑ i, a l i * α i ≤ b l)
    (hfactorCount : ∀ (x : ℝ) (k u : ℕ), u ∈ k.divisors → (prefixFiber D7 z7 x k u).Nonempty →
      u.primeFactorsList.length ≤ B)
    (v7 : ℝ) (hv7 : 0 ≤ v7) (hv7budget : v7 < 7 / 10 ^ 5)
    (hprincipal : referenceDensityFor v7
      (section4SiftedFamily (fun x k => -buchstabSum 7 D7 z7 x k)) (fun _ χ => χ = 1))
    (hnonprincipal : referenceDensityFor 0
      (section4SiftedFamily (fun x k => -buchstabSum 7 D7 z7 x k)) (fun _ χ => χ ≠ 1))
    (remaining : ℕ → ℝ → ℕ → ℝ)
    (hstart : ∀ᶠ x : ℝ in atTop, ∀ k ∈ dyadic x, bump ((k : ℝ) / x) ≠ 0 →
      remaining 0 x k = lowerRho x k - roughIndicator k ⌈seedCut x⌉₊)
    (hend : ∀ᶠ x : ℝ in atTop, ∀ k ∈ dyadic x, bump ((k : ℝ) / x) ≠ 0 →
      remaining 7 x k = 0)
    (hstep : ∀ j : Fin 7, ∀ᶠ x : ℝ in atTop, ∀ k ∈ dyadic x, bump ((k : ℝ) / x) ≠ 0 →
      remaining j x k - remaining ((j : ℕ) + 1) x k =
        (∑ i, if depth i = (j : ℕ) + 1 then buchstabSum (depth i) (region i x) (cut i x) x k else 0) +
        (if (j : ℕ) = 4 then ∑ r, buchstabSum 5 (D5 r) c5Cut x k else 0) +
        (if (j : ℕ) = 6 then buchstabSum 7 D7 z7 x k else 0))
    (hseed : positiveMeanValue41 ε (taperSift fun x k => roughIndicator k ⌈seedCut x⌉₊))
    (hkept : ∀ i, (0 < depth i ∧ depth i ≤ 7) ∧
      positiveMeanValue41 ε (taperSift fun x k => buchstabSum (depth i) (region i x) (cut i x) x k)) :
    ∃ (D5 : Fin 12 → (Fin 5 → ℝ) → Prop) (D7 : (Fin 7 → ℝ) → Prop)
      (z7 : (Fin 8 → ℕ) → Fin 8 → ℝ) (M : ℕ) (n : ℕ) (depth : Fin n → ℕ)
      (region : ∀ i, ℝ → (Fin (depth i) → ℝ) → Prop)
      (cut : ∀ i, ℝ → (Fin (depth i + 1) → ℕ) → Fin (depth i + 1) → ℝ),
      (∀ r, (∀ α, D5 r α → α ∈ Region42) ∧
        ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
          ∀ α, D5 r α ↔ ∀ l, ∑ i, a l i * α i ≤ b l) ∧
      (∀ x k, ∀ u ∈ (k : ℕ).divisors, (prefixFiber D7 z7 x k u).card ≤ M) ∧
      (∃ v7 : ℝ, 0 ≤ v7 ∧ v7 < 7 / 10 ^ 5 ∧
        ReferenceDensity v7 (section4SiftedFamily (fun x k => -buchstabSum 7 D7 z7 x k))) ∧
      (∀ᶠ x : ℝ in atTop, ∀ k ∈ dyadic x, bump ((k : ℝ) / x) ≠ 0 →
        lowerRho x k + ((∑ r, -buchstabSum 5 (D5 r) c5Cut x k) + -buchstabSum 7 D7 z7 x k) =
          ∑ i, buchstabSum (depth i) (region i x) (cut i x) x k) ∧
      (∀ i, depth i ≤ 7 ∧
        MeanValue41 ε (taperSift fun x k => buchstabSum (depth i) (region i x) (cut i x) x k)) := by
  classical
  let newDepth : Fin (n + 1) → ℕ := Fin.cases 0 depth
  let newRegion : ∀ i, ℝ → (Fin (newDepth i) → ℝ) → Prop :=
    Fin.cases (motive := fun i => ℝ → (Fin (newDepth i) → ℝ) → Prop)
      (fun _ _ => True) region
  let newCut : ∀ i, ℝ → (Fin (newDepth i + 1) → ℕ) → Fin (newDepth i + 1) → ℝ :=
    Fin.cases (motive := fun i => ℝ → (Fin (newDepth i + 1) → ℕ) → Fin (newDepth i + 1) → ℝ)
      (fun x _ _ => seedCut x) cut
  have seed_eq (x : ℝ) (k : ℕ) (hk : k ≠ 0) :
      buchstabSum (newDepth 0) (newRegion 0 x) (newCut 0 x) x k =
        roughIndicator k ⌈seedCut x⌉₊ :=
    leaf_buchstab_zero_depth x (seedCut x) hk
  have tail_eq (i : Fin n) (x : ℝ) (k : ℕ) :
      buchstabSum (newDepth i.succ) (newRegion i.succ x) (newCut i.succ x) x k =
        buchstabSum (depth i) (region i x) (cut i x) x k := rfl
  have index_ne_zero {x : ℝ} {k : ℕ} (hk : k ∈ dyadic x) : k ≠ 0 :=
    (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hk).1).ne'
  refine ⟨D5, D7, z7, (2 ^ B) ^ 7, n + 1, newDepth, newRegion, newCut,
    fun r => ⟨hcontain r, hpoly r⟩, ?_,
    ⟨v7, hv7, hv7budget, reference_density_of_character_cases hprincipal hnonprincipal⟩, ?_, ?_⟩
  · intro x k u hu
    rcases Finset.eq_empty_or_nonempty (prefixFiber D7 z7 x k u) with hempty | hnonempty
    · simp [hempty]
    · have hdivs := prefix_divisors_of_factor_count (Nat.pos_of_mem_divisors hu).ne'
        (hfactorCount x k u hu hnonempty)
      exact (leaf_c7_prefix_fiber_card D7 z7 x hu).trans (Nat.pow_le_pow_left hdivs 7)
  · filter_upwards [hstart, hend, Filter.eventually_all.mpr hstep] with x hs he hd
    intro k hk ht
    rw [Fin.sum_univ_succ (fun i : Fin (n + 1) =>
      buchstabSum (newDepth i) (newRegion i x) (newCut i x) x k), seed_eq x k (index_ne_zero hk)]
    simp only [tail_eq, Finset.sum_neg_distrib]
    exact terminal_identity_from_depth_transitions (lowerRho x k) (roughIndicator k ⌈seedCut x⌉₊)
      (∑ r, buchstabSum 5 (D5 r) c5Cut x k) (buchstabSum 7 D7 z7 x k) depth
      (fun i => buchstabSum (depth i) (region i x) (cut i x) x k) (fun j => remaining j x k)
      (fun i => (hkept i).1) (hs k hk ht) (he k hk ht) (fun j => hd j k hk ht)
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨Nat.zero_le _, SplitP05UpperKept.meanValue41_congr_eventually
        (Filter.Eventually.of_forall fun x k hk => ?_) (leaf_mean_value_of_positive_heights hseed)⟩
      simp only [section4SiftedFamily, seed_eq x k (index_ne_zero hk)]
    · exact ⟨(hkept j).1.2, leaf_mean_value_of_positive_heights (hkept j).2⟩


/-- P0069 pages 11 and 12, display 3.2 and Theorem 4.
A constant third polynomial of value one and length one fails the required saving
even at exponent one. This rules out padding an arbitrary two-factor product with one. -/
theorem unit_factor_fails_display32 (K : ℝ) :
    ¬ ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ K * Real.log x ^ (-1 : ℝ) := by
  intro h
  obtain ⟨X, hX⟩ := eventually_atTop.mp h
  let t := max (max X K) 1 + 1
  have ht : 0 < t := by
    dsimp [t]
    linarith [le_max_right (max X K) (1 : ℝ)]
  have hKt : K < t := by
    dsimp [t]
    linarith [(le_max_right X K).trans (le_max_left (max X K) (1 : ℝ))]
  have hXt : X ≤ t + 1 := by
    dsimp [t]
    linarith [(le_max_left X K).trans (le_max_left (max X K) (1 : ℝ))]
  have hbound := hX (Real.exp t) (hXt.trans (Real.add_one_le_exp t))
  rw [Real.log_exp, Real.rpow_neg_one, ← div_eq_mul_inv] at hbound
  exact hKt.not_ge (by simpa using (le_div_iff₀ ht).mp hbound)


/-- P0069 pages 2, 32 and 41, display 4.24.
The initial rough term alone does not equal rho even on the flat part of the lab
taper. Prime squares give a discrepancy at unbounded half-integer scales. -/
theorem initial_term_only_fails_eventually :
    ¬ ∀ᶠ x : ℝ in atTop, ∀ k ∈ dyadic x, bump ((k : ℝ) / x) ≠ 0 →
      lowerRho x k = lowerC1 x k := by
  intro h
  obtain ⟨X, hX⟩ := eventually_atTop.mp h
  obtain ⟨p, hpX, hp⟩ := Nat.exists_infinite_primes ⌈X⌉₊
  let k : ℕ := p ^ 2
  let x : ℝ := (k : ℝ) + 1 / 2
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hkR : (k : ℝ) = (p : ℝ) ^ 2 := by simp [k]
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by
    rw [hkR]
    nlinarith
  have hk4' : 4 ≤ k := by exact_mod_cast hk4
  have hx0 : 0 < x := by dsimp [x]; linarith
  have hXx : X ≤ x := calc
    X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
    _ ≤ (p : ℝ) := by exact_mod_cast hpX
    _ ≤ x := by dsimp [x]; rw [hkR]; nlinarith
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by omega
  have hmem : k ∈ dyadic x := by
    apply Finset.mem_Ioc.mpr
    refine ⟨(Nat.floor_lt' hk0).2 ?_, (Nat.le_floor_iff' hk0).2 ?_⟩
    · dsimp [x]; linarith
    · dsimp [x]; linarith
  have hbump : bump ((k : ℝ) / x) = 1 := by
    have hlo : (3 / 4 : ℝ) ≤ (k : ℝ) / x :=
      (le_div_iff₀ hx0).2 (by dsimp [x]; linarith)
    have hhi : (k : ℝ) / x ≤ 1 :=
      (div_le_one hx0).2 (by dsimp [x]; linarith)
    apply ContDiffBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    exact ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hmin : k.minFac = p := hp.pow_minFac (by decide)
  have hfloor : ⌊Real.sqrt x⌋₊ = p := by
    apply (Nat.floor_eq_iff (Real.sqrt_nonneg _)).2
    refine ⟨Real.le_sqrt_of_sq_le ?_, (Real.sqrt_lt' (by positivity)).2 ?_⟩
    · rw [← hkR]; dsimp [x]; linarith
    · dsimp [x]; rw [hkR]; nlinarith
  have hcut : lowCut x ≤ p := by
    apply Nat.ceil_le.mpr
    have hxp : x ≤ (p : ℝ) ^ 3 := by
      dsimp [x]
      rw [hkR]
      nlinarith [mul_nonneg (sub_nonneg.mpr hp2) (sq_nonneg (p : ℝ))]
    calc
      x ^ (11 / 90 : ℝ) ≤ ((p : ℝ) ^ 3) ^ (11 / 90 : ℝ) :=
        Real.rpow_le_rpow hx0.le hxp (by norm_num)
      _ ≤ (p : ℝ) ^ (1 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = (p : ℝ) := Real.rpow_one _
  have hRho : lowerRho x k = 0 := by
    simp [lowerRho, topCut, roughIndicator, hfloor, hmin, hk1]
  have hSeed : lowerC1 x k = 1 := by
    simp [lowerC1, roughIndicator, hmin, hcut]
  have hbump0 : bump ((k : ℝ) / x) ≠ 0 := by rw [hbump]; exact one_ne_zero
  have he := hX x hXx k hmem hbump0
  rw [hRho, hSeed] at he
  exact zero_ne_one he


/-- P0069 page 42. The printed C5 caps and the total excess cap alone do not
force the separate C7 cap used in the lab schedule. The witness concerns the
algebra of the bounds. It is independent of the actual region integrals. -/
theorem page42_total_does_not_imply_c7_budget :
    ¬ ∀ (d5 : Fin 12 → ℝ) (d7 : ℝ),
      (∀ i, 0 ≤ d5 i ∧ d5 i < 1 / 10 ^ 6) → 0 ≤ d7 →
      (∑ i, d5 i) + d7 < 1 / 10 ^ 4 → d7 < 7 / 10 ^ 5 := by
  intro h
  have htotal : (∑ _ : Fin 12, (1 / 2000000 : ℝ)) + 8 / 100000 < 1 / 10 ^ 4 := by
    norm_num [Finset.sum_const]
  have hbudget := h (fun _ => 1 / 2000000) (8 / 100000)
    (fun _ => by norm_num) (by norm_num) htotal
  norm_num at hbudget


/-- P0069 page 32 display 4.25 and page 42.
The cofactor exponent on the dyadic window differs from the slice exponent of
the page 42 integral by at most log two over log x. -/
theorem c5_dyadic_cofactor_exponent_error {x : ℝ} {k : ℕ}
    (hx : 1 < x) (hk : k ∈ dyadic x) (n : Fin 6 → ℕ)
    (hn : ∀ i, 0 < n i) (hprod : (∏ i, n i) = k) :
    |1 - (∑ i : Fin 5, Real.log (n i.castSucc : ℝ) / Real.log x) -
      Real.log (n (Fin.last 5) : ℝ) / Real.log x| ≤ Real.log 2 / Real.log x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlogx : 0 < Real.log x := Real.log_pos hx
  obtain ⟨hklo, hkhi⟩ := Finset.mem_Ioc.mp hk
  have hk0 : k ≠ 0 := (lt_of_le_of_lt (Nat.zero_le _) hklo).ne'
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
  have hlow : x / 2 < (k : ℝ) := (Nat.floor_lt' hk0).mp hklo
  have hhigh : (k : ℝ) ≤ 2 * x := (Nat.le_floor_iff' hk0).mp hkhi
  have hprodReal : (∏ i : Fin 6, (n i : ℝ)) = (k : ℝ) := by exact_mod_cast hprod
  have hlogProd : (∑ i : Fin 6, Real.log (n i : ℝ)) = Real.log (k : ℝ) := by
    rw [← Real.log_prod (fun i _ => by exact_mod_cast (hn i).ne'), hprodReal]
  rw [Fin.sum_univ_castSucc] at hlogProd
  have hnormalized :
      (∑ i : Fin 5, Real.log (n i.castSucc : ℝ) / Real.log x) +
        Real.log (n (Fin.last 5) : ℝ) / Real.log x =
      Real.log (k : ℝ) / Real.log x := by
    rw [← hlogProd, add_div]
    simp only [div_eq_mul_inv, Finset.sum_mul]
  have herror :
      1 - (∑ i : Fin 5, Real.log (n i.castSucc : ℝ) / Real.log x) -
        Real.log (n (Fin.last 5) : ℝ) / Real.log x =
      Real.log (x / (k : ℝ)) / Real.log x := by
    rw [Real.log_div hx0.ne' hkpos.ne', sub_div, div_self hlogx.ne', ← hnormalized]
    ring
  rw [herror, abs_div, abs_of_pos hlogx]
  apply (div_le_div_iff_of_pos_right hlogx).2
  rw [abs_le]
  constructor
  · have hr : (1 / 2 : ℝ) ≤ x / (k : ℝ) := (le_div_iff₀ hkpos).2 (by linarith)
    have hl := Real.log_le_log (by norm_num : 0 < (1 / 2 : ℝ)) hr
    rwa [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at hl
  · exact Real.log_le_log (div_pos hx0 hkpos) ((div_le_iff₀ hkpos).2 (by linarith))


/-- P0069 pages 25 to 27 and page 32 display 4.24.
CONDITIONAL on the positive-height mean value for the unmodified rough seed
with the lab taper. The checked cutoff comparison removes the outer sieve. -/
theorem initial_mean_value_of_unsifted {ε : ℝ}
    (hpositive : positiveMeanValue41 ε
      (fun x k => bump ((k : ℝ) / x) * lowerC1 x k)) :
    MeanValue41 ε (taperSift lowerC1) := by
  refine SplitP05UpperKept.meanValue41_congr_eventually ?_
    (leaf_mean_value_of_positive_heights hpositive)
  filter_upwards [Task906InitialTruncation.eventually_mul_rough_at_basic_cutoff
    (11 / 90 : ℝ) (by norm_num)] with x hx
  intro k _
  change bump ((k : ℝ) / x) *
      (roughIndicator k ⌈x ^ (11 / 90 : ℝ)⌉₊ *
        roughIndicator k ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊) =
    bump ((k : ℝ) / x) * roughIndicator k ⌈x ^ (11 / 90 : ℝ)⌉₊
  rw [hx k]


/-- P0069 pages 32 and 42. A closed cell inside Region42 has a uniform margin at
the strict cofactor cutoff. On that cell the exact dyadic cofactor exponent
is eventually below the cutoff as well. -/
theorem c5_closed_cell_eventually_below_cutoff (D : Set (Fin 5 → ℝ))
    (hclosed : IsClosed D) (hD : D ⊆ Region42) :
    ∀ᶠ x : ℝ in atTop, ∀ k ∈ dyadic x, ∀ n : Fin 6 → ℕ,
      (∀ i, 0 < n i) → (∏ i, n i) = k →
      (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ∈ D →
        Real.log (n (Fin.last 5) : ℝ) / Real.log x < 0.18 := by
  have hbox : D ⊆ Set.Icc (fun _ : Fin 5 => (0.1 : ℝ)) (fun _ => (0.18 : ℝ)) := by
    intro a ha
    obtain ⟨h01, h12, h23, h34, h4r, hr, hlo, _⟩ := hD ha
    have h0 : 0.1 ≤ a 0 := by linarith
    have hmono : Monotone a := Fin.monotone_iff_le_succ.mpr (by
      intro i
      fin_cases i
      · exact h01
      · exact h12
      · exact h23
      · exact h34)
    have h4 : a (Fin.last 4) ≤ 0.18 := (h4r.trans_lt hr).le
    exact ⟨fun i => h0.trans (hmono (Fin.zero_le i)),
      fun i => (hmono (Fin.le_last i)).trans h4⟩
  have hcompact : IsCompact D := isCompact_Icc.of_isClosed_subset hclosed hbox
  by_cases hne : D.Nonempty
  · let f (a : Fin 5 → ℝ) := 1 - ∑ i, a i
    have hf : Continuous f := by unfold f; fun_prop
    obtain ⟨m, hm, hmax⟩ := hcompact.exists_isMaxOn hne hf.continuousOn
    have hmcut : f m < 0.18 := (hD hm).2.2.2.2.2.1
    let δ := (0.18 : ℝ) - f m
    have hδ : 0 < δ := sub_pos.mpr hmcut
    filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop (Real.log 2 / δ),
      eventually_gt_atTop (1 : ℝ)] with x hd hx
    intro k hk n hn hprod hcell
    have hsmall : Real.log 2 / Real.log x < δ := by
      apply (div_lt_iff₀ (Real.log_pos hx)).2
      simpa only [mul_comm] using (div_lt_iff₀ hδ).1 hd
    have hpoint : f (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ≤ f m :=
      hmax hcell
    have hgap := (abs_le.mp (c5_dyadic_cofactor_exponent_error hx hk n hn hprod)).1
    dsimp only [f] at hpoint
    dsimp only [δ, f] at hsmall
    linarith
  · exact Filter.Eventually.of_forall fun _ _ _ _ _ _ hcell => (hne ⟨_, hcell⟩).elim

open MeasureTheory in
/-- P0069 page 24 display 4.1. A polynomial pointwise decay bound controls
both tails of a Mellin kernel. -/
theorem mellin_kernel_tail_bound {K : ℝ → ℂ} (hK : Integrable K) (m : ℕ)
    {C R : ℝ} (hR : 0 < R) (hdecay : ∀ t : ℝ, |t| ^ (m + 2) * ‖K t‖ ≤ C) :
    (∫ t in Set.Iic (-R) ∪ Set.Ioi R, ‖K t‖) ≤
      2 * (C * R ^ (-(m : ℝ) - 1) / ((m : ℝ) + 1)) := by
  have hβ : -(m : ℝ) - 2 < -1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hbound (t : ℝ) (ht : t ∈ Set.Ioi R) :
      ‖K t‖ ≤ C * t ^ (-(m : ℝ) - 2) ∧ ‖K (-t)‖ ≤ C * t ^ (-(m : ℝ) - 2) := by
    have ht0 : 0 < t := hR.trans ht
    rw [show -(m : ℝ) - 2 = -((m + 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg ht0.le, Real.rpow_natCast, ← div_eq_mul_inv]
    constructor <;> apply (le_div_iff₀ (pow_pos ht0 _)).2
    · simpa only [abs_of_pos ht0, mul_comm] using hdecay t
    · simpa only [abs_neg, abs_of_pos ht0, mul_comm] using hdecay (-t)
  have hpInt := (integrableOn_Ioi_rpow_of_lt hβ hR).const_mul C
  have hpos := setIntegral_mono_on hK.norm.integrableOn hpInt measurableSet_Ioi
    (fun t ht => (hbound t ht).1)
  have hneg := setIntegral_mono_on hK.norm.comp_neg.integrableOn hpInt measurableSet_Ioi
    (fun t ht => (hbound t ht).2)
  rw [integral_comp_neg_Ioi R (fun t => ‖K t‖)] at hneg
  have hpEq : (∫ t in Set.Ioi R, C * t ^ (-(m : ℝ) - 2)) =
      C * R ^ (-(m : ℝ) - 1) / ((m : ℝ) + 1) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt hβ hR]
    have hpow : -(m : ℝ) - 2 + 1 = -(m : ℝ) - 1 := by ring
    have hden : -(m : ℝ) - 1 = -((m : ℝ) + 1) := by ring
    rw [hpow, hden, neg_div_neg_eq, mul_div_assoc]
  have hdis : Disjoint (Set.Iic (-R)) (Set.Ioi R) := by
    rw [Set.disjoint_left]
    intro t ht₁ ht₂
    have h₁ : t ≤ -R := ht₁
    have h₂ : R < t := ht₂
    linarith
  rw [setIntegral_union hdis measurableSet_Ioi hK.norm.integrableOn hK.norm.integrableOn]
  rw [hpEq] at hpos hneg
  linarith

open MeasureTheory in
/-- P0069 page 42. The exact volume and the Buchstab bound certify the C7
budget for a density dominated by at most nineteen ordered envelope integrals.
The pointwise estimate, the count and the domination are supplied. -/
theorem c7_budget_of_ordered_envelopes {n : ℕ} (hn : n ≤ 19)
    (D : Fin n → Set (Fin 7 → ℝ)) (F : (Fin 7 → ℝ) → ℝ)
    (hD : ∀ i, D i ⊆ Decomp529a.orderedSevenRegion)
    (hF : ∀ a ∈ Decomp529a.orderedSevenRegion,
      ‖F a‖ ≤ (3 * (567144 / 1000000 : ℝ)) * (0.3 * 0.1 ^ 7 : ℝ)⁻¹)
    {v : ℝ} (hv : v ≤ ∑ i, ∫ a in D i, F a) :
    v < 7 / 10 ^ 5 := by
  let cap : ℝ := (3 * (567144 / 1000000 : ℝ)) * (0.3 * 0.1 ^ 7 : ℝ)⁻¹
  let vol : ℝ := (0.2 : ℝ) ^ 7 / 203212800
  have hcap : 0 ≤ cap := by dsimp [cap]; positivity
  have hvolume : volume Decomp529a.orderedSevenRegion = ENNReal.ofReal vol :=
    Decomp529a.ordered_seven_region_volume_exact
  have hfin : volume Decomp529a.orderedSevenRegion < ⊤ := by rw [hvolume]; finiteness
  have hreal : volume.real Decomp529a.orderedSevenRegion = vol := by
    rw [measureReal_def, hvolume, ENNReal.toReal_ofReal (by dsimp [vol]; positivity)]
  have hterm (i : Fin n) : (∫ a in D i, F a) ≤ cap * vol := by
    have hDfin := (measure_mono (hD i)).trans_lt hfin
    calc
      _ ≤ ‖∫ a in D i, F a‖ := le_abs_self _
      _ ≤ cap * volume.real (D i) :=
        norm_setIntegral_le_of_norm_le_const hDfin
          (fun a ha => hF a (hD i ha))
      _ ≤ cap * vol := mul_le_mul_of_nonneg_left
        ((measureReal_mono (hD i) hfin.ne).trans_eq hreal) hcap
  calc
    v ≤ ∑ i, ∫ a in D i, F a := hv
    _ ≤ ∑ _i : Fin n, cap * vol := Finset.sum_le_sum (fun i _ => hterm i)
    _ = (n : ℝ) * (cap * vol) := by simp
    _ ≤ 19 * (cap * vol) := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
    _ < _ := by norm_num [cap, vol]

/-- P0069 page 32, first line of display 4.24. The first correction
to the initial rough term is a signed depth one sum in display 4.25. -/
theorem first_buchstab_depth (x : ℝ) (hx : 1 < x) {k : ℕ} (hk : k ≠ 0)
    (hlo : 2 ≤ lowCut x) (hcut : lowCut x ≤ topCut x) :
    let R (a : Fin 1 → ℝ) :=
      Real.log (lowCut x : ℝ) / Real.log x ≤ a 0 ∧
        a 0 < Real.log (topCut x : ℝ) / Real.log x
    lowerRho x k = lowerC1 x k + buchstabSum 1 R (fun n _ => (n 0 : ℝ)) x k := by
  intro R
  let S := (topCut x).primesBelow.filter (fun p => lowCut x ≤ p ∧ p ∣ k)
  let T := (Fintype.piFinset fun _ : Fin 2 => k.divisors).filter
    (fun n => (∏ i, n i) = k ∧ R (fun i : Fin 1 => Real.log (n i.castSucc : ℝ) / Real.log x))
  let f (n : Fin 2 → ℕ) := (-1 : ℝ) ^ (1 : ℕ) * ∏ i, roughIndicator (n i) ⌈(n 0 : ℝ)⌉₊
  have hw : (0 : ℝ) < lowCut x := by exact_mod_cast (show 0 < lowCut x by omega)
  have hz : (0 : ℝ) < topCut x := by exact_mod_cast (show 0 < topCut x by omega)
  have hregion (p : ℕ) (hp : 0 < p) :
      R (fun _ => Real.log (p : ℝ) / Real.log x) ↔ lowCut x ≤ p ∧ p < topCut x := by
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp
    dsimp [R]
    rw [div_le_div_iff_of_pos_right (Real.log_pos hx), div_lt_div_iff_of_pos_right (Real.log_pos hx),
      Real.log_le_log_iff hw hpR, Real.log_lt_log_iff hpR hz]
    norm_cast
  have hnorm (n : Fin 2 → ℕ) :
      (fun i : Fin 1 => Real.log (n i.castSucc : ℝ) / Real.log x) =
        fun _ => Real.log (n 0 : ℝ) / Real.log x := by
    funext i
    rw [show i = 0 from Subsingleton.elim _ _]
    rfl
  have hdata (n : Fin 2 → ℕ) (hn : n ∈ T) :
      n 0 ∣ k ∧ n 0 * n 1 = k ∧ lowCut x ≤ n 0 ∧ n 0 < topCut x := by
    have h := (Finset.mem_filter.mp hn).2
    have hprod : n 0 * n 1 = k := by simpa only [Fin.prod_univ_two] using h.1
    have hn0 : 0 < n 0 := by
      by_contra! he
      apply hk
      simpa [Nat.eq_zero_of_le_zero he] using hprod.symm
    exact ⟨⟨n 1, hprod.symm⟩, hprod, (hregion (n 0) hn0).mp ((hnorm n) ▸ h.2)⟩
  have hlast (n : Fin 2 → ℕ) (hn : n ∈ T) : n 1 = k / n 0 := by
    rw [← (hdata n hn).2.1, Nat.mul_div_cancel_left _ (by have := (hdata n hn).2.2.1; omega)]
  have hweight (n : Fin 2 → ℕ) (hp : (n 0).Prime) :
      f n = -roughIndicator (n 1) (n 0) := by
    have hself : roughIndicator (n 0) (n 0) = 1 := by simp [roughIndicator, hp.minFac_eq]
    simp only [f, pow_one, Fin.prod_univ_two, Nat.ceil_natCast, hself, one_mul, neg_one_mul]
  have hfilter : (∑ n ∈ T.filter (fun n => (n 0).Prime), f n) = ∑ n ∈ T, f n := by
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun n hn hnot => ?_)
    have hnonprime : ¬(n 0).Prime := fun hp => hnot (Finset.mem_filter.mpr ⟨hn, hp⟩)
    have htwo : 2 ≤ n 0 := hlo.trans (hdata n hn).2.2.1
    have hmin : ¬n 0 ≤ (n 0).minFac := by
      intro h
      exact hnonprime (Nat.prime_def_minFac.mpr ⟨htwo, le_antisymm (Nat.minFac_le (by omega)) h⟩)
    have hself : roughIndicator (n 0) (n 0) = 0 := by
      simp [roughIndicator, show n 0 ≠ 1 by omega, hmin]
    simp only [f, Fin.prod_univ_two, Nat.ceil_natCast, hself, zero_mul, mul_zero]
  have hreindex : (∑ n ∈ T.filter (fun n => (n 0).Prime), f n) =
      ∑ p ∈ S, -roughIndicator (k / p) p := by
    refine Finset.sum_bij (fun n _ => n 0) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hnT, hnP⟩ := Finset.mem_filter.mp hn
      obtain ⟨hdvd, _, hlow, htop⟩ := hdata n hnT
      exact Finset.mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨htop, hnP⟩, hlow, hdvd⟩
    · intro n hn m hm he
      have hn' := hlast n (Finset.mem_filter.mp hn).1
      have hm' := hlast m (Finset.mem_filter.mp hm).1
      funext i
      fin_cases i
      · exact he
      · exact hn'.trans ((congrArg (fun p => k / p) he).trans hm'.symm)
    · intro p hp
      obtain ⟨hs, hlow, hdvd⟩ := Finset.mem_filter.mp hp
      obtain ⟨htop, hpprime⟩ := Nat.mem_primesBelow.mp hs
      let n : Fin 2 → ℕ := ![p, k / p]
      refine ⟨n, ?_, rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_, ?_⟩, hpprime⟩
      · intro i
        apply Nat.mem_divisors.mpr
        refine ⟨?_, hk⟩
        fin_cases i
        · exact hdvd
        · exact Nat.div_dvd_of_dvd hdvd
      · rw [Fin.prod_univ_two]
        exact Nat.mul_div_cancel' hdvd
      · rw [hnorm n]
        exact (hregion p hpprime.pos).mpr ⟨hlow, htop⟩
    · intro n hn
      rw [hweight n (Finset.mem_filter.mp hn).2, hlast n (Finset.mem_filter.mp hn).1]
  have hshape : buchstabSum 1 R (fun n _ => (n 0 : ℝ)) x k = ∑ n ∈ T, f n := by
    unfold buchstabSum
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n
    simp only [T, Finset.mem_filter]
  rw [lowerRho, lowerC1, hshape]
  rw [← hfilter, hreindex, Finset.sum_neg_distrib]
  simpa only [sub_eq_add_neg] using rough_buchstab_finite k (lowCut x) (topCut x) hcut

open MeasureTheory in
/-- P0069 page 24 display 4.1. In the Mellin average, the inner height
interval uses the central estimates and pays separately for shifts that reach
the low heights or leave the enlarged interval. -/
theorem shifted_height_integral_majorant {K : ℝ → ℂ} (hK : Integrable K)
    {a b B : ℝ} (ha : 0 < a) (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : Continuous f) (hf₀ : ∀ t, 0 ≤ f t) (hfB : ∀ t, f t ≤ B) :
    let M := (∫ t in (-2 * b)..(-a / 2), f t) + (∫ t in (a / 2)..(2 * b), f t)
    (∫ v : ℝ, ‖K v‖ * (∫ t in (a + v)..(b + v), f t)) ≤
      M * (∫ v : ℝ, ‖K v‖) +
        (a * B) * (∫ v in Set.Iic (-(a / 2)) ∪ Set.Ioi (a / 2), ‖K v‖) +
        ((b - a) * B) * (∫ v in Set.Iic (-b) ∪ Set.Ioi b, ‖K v‖) := by
  intro M
  let J (v : ℝ) := ∫ t in (a + v)..(b + v), f t
  let tail (r : ℝ) := Set.Iic (-r) ∪ Set.Ioi r
  let g (v : ℝ) := ‖K v‖
  let low := a * B
  let far := (b - a) * B
  have hB : 0 ≤ B := (hf₀ 0).trans (hfB 0)
  have hlow : 0 ≤ low := mul_nonneg ha.le hB
  have hfar : 0 ≤ far := mul_nonneg (sub_nonneg.mpr hab) hB
  have hM : 0 ≤ M := add_nonneg
    (intervalIntegral.integral_nonneg_of_forall (by linarith) hf₀)
    (intervalIntegral.integral_nonneg_of_forall (by linarith) hf₀)
  have hinter (u v : ℝ) := hf.intervalIntegrable (μ := volume) u v
  have hJ_cont : Continuous J := by
    let P (v : ℝ) := ∫ t in (0 : ℝ)..v, f t
    have hP : Continuous P := intervalIntegral.continuous_primitive hinter 0
    have heq : J = fun v => P (b + v) - P (a + v) := by
      funext v
      exact (intervalIntegral.integral_interval_sub_left (hinter 0 (b + v))
        (hinter 0 (a + v))).symm
    rw [heq]
    exact (hP.comp (continuous_const.add continuous_id)).sub
      (hP.comp (continuous_const.add continuous_id))
  have hshift (v : ℝ) : a + v ≤ b + v := by linarith
  have hJ₀ (v : ℝ) : 0 ≤ J v := intervalIntegral.integral_nonneg_of_forall
    (hshift v) hf₀
  have hconst {u v : ℝ} (huv : u ≤ v) : (∫ t in u..v, f t) ≤ (v - u) * B := by
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on huv (hinter u v) intervalIntegrable_const
        (fun t _ => hfB t)
  have hJ_far (v : ℝ) : J v ≤ far := by
    simpa only [J, far, add_sub_add_right_eq_sub] using hconst (hshift v)
  have hmiddle : (∫ t in (-a / 2)..(a / 2), f t) ≤ low := by
    simpa only [show a / 2 - -a / 2 = a by ring, low] using
      (hconst (show -a / 2 ≤ a / 2 by linarith))
  have hfull : (∫ t in (-2 * b)..(2 * b), f t) ≤ M + low := by
    have hleft := intervalIntegral.integral_add_adjacent_intervals
      (hinter (-2 * b) (-a / 2)) (hinter (-a / 2) (a / 2))
    have hright := intervalIntegral.integral_add_adjacent_intervals
      (hinter (-2 * b) (a / 2)) (hinter (a / 2) (2 * b))
    dsimp only [M]
    linarith
  have htail_neg {v r : ℝ} (hv : v ∉ tail r) : -r ≤ v ∧ v ≤ r := by
    have h : ¬(v ≤ -r ∨ r < v) := hv
    exact ⟨(lt_of_not_ge fun h' => h (Or.inl h')).le, le_of_not_gt fun h' => h (Or.inr h')⟩
  have hpoint (v : ℝ) :
      g v * J v ≤ M * g v + low * (tail (a / 2)).indicator g v +
        far * (tail b).indicator g v := by
    have hg : 0 ≤ g v := norm_nonneg _
    by_cases hvb : v ∈ tail b
    · rw [Set.indicator_of_mem hvb]
      have hpoint := mul_le_mul_of_nonneg_left (hJ_far v) hg
      have hgain : 0 ≤ low * (tail (a / 2)).indicator g v :=
        mul_nonneg hlow (Set.indicator_nonneg (fun x _ => norm_nonneg (K x)) v)
      linarith [mul_nonneg hM hg]
    · rw [Set.indicator_of_notMem hvb, mul_zero, add_zero]
      by_cases hva : v ∈ tail (a / 2)
      · rw [Set.indicator_of_mem hva, ← add_mul]
        obtain ⟨hstart, hend⟩ := htail_neg hvb
        have hJ : J v ≤ ∫ t in (-2 * b)..(2 * b), f t :=
          intervalIntegral.integral_mono_interval (by linarith) (hshift v)
            (by linarith) (Filter.Eventually.of_forall hf₀) (hinter _ _)
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hJ.trans hfull) hg
      · rw [Set.indicator_of_notMem hva, mul_zero, add_zero]
        obtain ⟨hstart, hend⟩ := htail_neg hva
        have hJ : J v ≤ ∫ t in (a / 2)..(2 * b), f t :=
          intervalIntegral.integral_mono_interval (by linarith) (hshift v)
            (by linarith) (Filter.Eventually.of_forall hf₀) (hinter _ _)
        have hleft : 0 ≤ ∫ t in (-2 * b)..(-a / 2), f t :=
          intervalIntegral.integral_nonneg_of_forall (by linarith) hf₀
        have hJM : J v ≤ M := by dsimp only [M]; linarith
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left hJM hg
  have htail (r : ℝ) : MeasurableSet (tail r) := measurableSet_Iic.union measurableSet_Ioi
  have hI (r : ℝ) : Integrable ((tail r).indicator g) := hK.norm.indicator (htail r)
  have hL : Integrable (fun v => g v * J v) := by
    apply (hK.norm.mul_const far).mono'
    · exact hK.norm.aestronglyMeasurable.mul hJ_cont.aestronglyMeasurable
    · filter_upwards with v
      change ‖g v * J v‖ ≤ g v * far
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hJ₀ v))]
      exact mul_le_mul_of_nonneg_left (hJ_far v) (norm_nonneg _)
  have hMg : Integrable (fun v => M * g v) := hK.norm.const_mul M
  have hlowI : Integrable (fun v => low * (tail (a / 2)).indicator g v) := (hI (a / 2)).const_mul low
  have hfarI : Integrable (fun v => far * (tail b).indicator g v) := (hI b).const_mul far
  calc
    _ ≤ ∫ v, (M * g v + low * (tail (a / 2)).indicator g v) + far * (tail b).indicator g v :=
      integral_mono hL ((hMg.add hlowI).add hfarI) hpoint
    _ = _ := by
      have hsum := integral_add (hMg.add hlowI) hfarI
      have hpair := integral_add hMg hlowI
      simp only [Pi.add_apply] at hsum
      rw [hsum, hpair]
      simp only [integral_const_mul, integral_indicator (htail _)]
      rfl

/-- P0069 page 32 display 4.25 and page 42. When the first seven cutoffs
are at least their own factors, each active prefix factor is a prime or a unit.
The prefix product therefore has at most seven prime factors with multiplicity. -/
theorem c7_factor_count_of_self_cutoffs (D : (Fin 7 → ℝ) → Prop)
    (z : (Fin 8 → ℕ) → Fin 8 → ℝ) {x : ℝ} {k u : ℕ} {p : Fin 8 → ℕ}
    (hp : p ∈ prefixFiber D z x k u)
    (hz : ∀ i : Fin 7, p i.castSucc ≤ ⌈z p i.castSucc⌉₊) :
    u.primeFactorsList.length ≤ 7 := by
  obtain ⟨hpT, hnonzero, hprod⟩ := Finset.mem_filter.mp hp
  have hpdiv := (Finset.mem_filter.mp hpT).1
  have hpos (i : Fin 8) : 0 < p i :=
    Nat.pos_of_mem_divisors (Fintype.mem_piFinset.mp hpdiv i)
  have hsingle (i : Fin 7) : (p i.castSucc).primeFactorsList.length ≤ 1 := by
    have hnonzero_i := Finset.prod_ne_zero_iff.mp hnonzero i.castSucc (Finset.mem_univ _)
    have hrough : p i.castSucc = 1 ∨ ⌈z p i.castSucc⌉₊ ≤ (p i.castSucc).minFac := by
      by_contra h
      exact hnonzero_i (by rw [roughIndicator, ite_eq_right h])
    by_cases hone : p i.castSucc = 1
    · simp [hone, Nat.primeFactorsList_one]
    · have hmin := (hz i).trans (hrough.resolve_left hone)
      have htwo : 2 ≤ p i.castSucc := by have := hpos i.castSucc; omega
      have hprime := Nat.prime_def_minFac.mpr ⟨htwo, le_antisymm (Nat.minFac_le (hpos _)) hmin⟩
      simp [Nat.primeFactorsList_prime hprime]
  have hlen (S : Finset (Fin 7)) : (∏ i ∈ S, p i.castSucc).primeFactorsList.length ≤ S.card := by
    induction S using Finset.induction_on with
    | empty => simp [Nat.primeFactorsList_one]
    | @insert i S hi ih =>
      have hprod0 : (∏ j ∈ S, p j.castSucc) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun j _ => (hpos j.castSucc).ne')
      have hperm := Nat.perm_primeFactorsList_mul (hpos i.castSucc).ne' hprod0
      rw [Finset.prod_insert hi, hperm.length_eq, List.length_append, Finset.card_insert_of_notMem hi]
      simpa only [Nat.add_comm 1 S.card] using Nat.add_le_add (hsingle i) ih
  rw [← hprod]
  simpa only [Finset.card_univ, Fintype.card_fin] using hlen Finset.univ

/-- P0069 page 42. A finite family of closed cells inside the strict C5
envelope cannot cover the entire displayed envelope. -/
theorem c5_no_finite_closed_cover {n : ℕ} (D : Fin n → Set (Fin 5 → ℝ))
    (hclosed : ∀ i, IsClosed (D i)) (hsub : ∀ i, D i ⊆ Region42) :
    ¬ Region42 ⊆ ⋃ i, D i := by
  intro hcover
  let p (s : ℝ) (_ : Fin 5) := (0.164 : ℝ) + s
  have hp : Continuous p := by dsimp [p]; fun_prop
  have hnear : ∀ᶠ s : ℝ in 𝓝[>] 0, p s ∈ Region42 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 400)] with s hs
    have hs0 : 0 < s := hs.1
    have hs1 : s < 1 / 400 := hs.2
    simp only [p, le_refl, true_and, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hzero : p 0 ∉ Region42 := by
    norm_num [p, Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
  have hlimit := mem_closure_of_tendsto hp.continuousAt.continuousWithinAt hnear
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (closure_minimal hcover (isClosed_iUnion_of_finite hclosed) hlimit)
  exact hzero (hsub i hi)

/-- P0069 pages 33 and 42. The seven factors of a tuple in the ordered
C7 envelope have product at most x to the power seven eighths. This gives
the short-product premise of the final-prime completion estimate. -/
theorem c7_ordered_prefix_le {x : ℝ} (hx : 1 < x) (p : Fin 7 → ℕ)
    (hp : ∀ i, 0 < p i)
    (hregion : (fun i => Real.log (p i : ℝ) / Real.log x) ∈ Decomp529a.orderedSevenRegion) :
    (∏ i, (p i : ℝ)) ≤ x ^ (7 / 8 : ℝ) := by
  let a (i : Fin 7) := Real.log (p i : ℝ) / Real.log x
  obtain ⟨_, h01, h12, h23, h34, h45, h56, hlast⟩ := hregion
  change a 0 ≤ a 1 at h01
  change a 1 ≤ a 2 at h12
  change a 2 ≤ a 3 at h23
  change a 3 ≤ a 4 at h34
  change a 4 ≤ a 5 at h45
  change a 5 ≤ a 6 at h56
  change a 6 ≤ 1 - ∑ i, a i at hlast
  have hmono : Monotone a := Fin.monotone_iff_le_succ.mpr (by
    intro i
    fin_cases i
    · exact h01
    · exact h12
    · exact h23
    · exact h34
    · exact h45
    · exact h56)
  have hfirst : (∑ i, a i) ≤ 7 * a 6 := by
    calc
      _ ≤ ∑ _i : Fin 7, a 6 := Finset.sum_le_sum (fun i _ => hmono (Fin.le_last i))
      _ = _ := by simp [nsmul_eq_mul]
  have hsum : (∑ i, a i) ≤ 7 / 8 := by linarith
  have hpR (i : Fin 7) : (0 : ℝ) < p i := by exact_mod_cast hp i
  have hprod : 0 < ∏ i, (p i : ℝ) := Finset.prod_pos (fun i _ => hpR i)
  have hx0 : 0 < x := zero_lt_one.trans hx
  apply (Real.log_le_log_iff hprod (Real.rpow_pos_of_pos hx0 _)).1
  rw [Real.log_prod (fun i _ => (hpR i).ne'), Real.log_rpow hx0]
  apply (div_le_iff₀ (Real.log_pos hx)).1
  simpa only [a, Finset.sum_div] using hsum

/-- P0069 page 32 display 4.25 and page 42. In an ordered prime region a
fixed C7 prefix product permits at most one tuple at a fixed index. -/
theorem c7_ordered_prime_fiber_card_le_one (D : (Fin 7 → ℝ) → Prop)
    (z : (Fin 8 → ℕ) → Fin 8 → ℝ) (x : ℝ) {k u : ℕ} (hu : u ∈ k.divisors)
    (hordered : ∀ p ∈ prefixFiber D z x k u,
      (∀ i : Fin 7, (p i.castSucc).Prime) ∧ Monotone (fun i : Fin 7 => p i.castSucc)) :
    (prefixFiber D z x k u).card ≤ 1 := by
  let first (p : Fin 8 → ℕ) (i : Fin 7) := p i.castSucc
  have hprefix {p : Fin 8 → ℕ} (hp : p ∈ prefixFiber D z x k u) :
      (∏ i, first p i) = u := (Finset.mem_filter.mp hp).2.2
  have hfull {p : Fin 8 → ℕ} (hp : p ∈ prefixFiber D z x k u) :
      u * p (Fin.last 7) = k := by
    have hprod := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
    rw [Fin.prod_univ_castSucc] at hprod
    exact (congrArg (fun n => n * p (Fin.last 7)) (hprefix hp)).symm.trans hprod
  have hcanonical (p : Fin 8 → ℕ) (hp : p ∈ prefixFiber D z x k u) :
      List.ofFn (first p) = u.primeFactorsList := by
    obtain ⟨hprime, hmono⟩ := hordered p hp
    apply List.Perm.eq_of_pairwise (le := (· ≤ · : ℕ → ℕ → Prop))
      (fun _ _ _ _ hab hba => le_antisymm hab hba)
    · exact List.pairwise_ofFn.mpr (fun i j hij => hmono hij.le)
    · exact (Nat.primeFactorsList_sorted _).pairwise
    · apply Nat.primeFactorsList_unique (List.prod_ofFn.trans (hprefix hp))
      intro a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exact hprime i
  apply Finset.card_le_one.mpr
  intro p hp q hq
  have hfirst : first p = first q :=
    List.ofFn_injective ((hcanonical p hp).trans (hcanonical q hq).symm)
  funext i
  exact Fin.lastCases (Nat.mul_left_cancel (Nat.pos_of_mem_divisors hu)
      ((hfull hp).trans (hfull hq).symm)) (fun j => congrFun hfirst j) i

end LeanLab.BHP1997.P05UpperSchedule920

#print axioms LeanLab.BHP1997.P05UpperSchedule920.leaf_buchstab_zero_depth
#print axioms LeanLab.BHP1997.P05UpperSchedule920.leaf_c7_prefix_fiber_card
#print axioms LeanLab.BHP1997.P05UpperSchedule920.leaf_mean_value_of_positive_heights
#print axioms LeanLab.BHP1997.P05UpperSchedule920.upper_schedule_of_terminal_data
#print axioms LeanLab.BHP1997.P05UpperSchedule920.unit_factor_fails_display32
#print axioms LeanLab.BHP1997.P05UpperSchedule920.initial_term_only_fails_eventually
#print axioms LeanLab.BHP1997.P05UpperSchedule920.page42_total_does_not_imply_c7_budget
#print axioms LeanLab.BHP1997.P05UpperSchedule920.c5_dyadic_cofactor_exponent_error
#print axioms LeanLab.BHP1997.P05UpperSchedule920.terminal_identity_from_depth_transitions
#print axioms LeanLab.BHP1997.P05UpperSchedule920.reference_density_of_character_cases
#print axioms LeanLab.BHP1997.P05UpperSchedule920.initial_mean_value_of_unsifted
#print axioms LeanLab.BHP1997.P05UpperSchedule920.c5_closed_cell_eventually_below_cutoff
#print axioms LeanLab.BHP1997.P05UpperSchedule920.prefix_divisors_of_factor_count
#print axioms LeanLab.BHP1997.P05UpperSchedule920.mellin_kernel_tail_bound
#print axioms LeanLab.BHP1997.P05UpperSchedule920.c7_budget_of_ordered_envelopes
#print axioms LeanLab.BHP1997.P05UpperSchedule920.first_buchstab_depth
#print axioms LeanLab.BHP1997.P05UpperSchedule920.shifted_height_integral_majorant
#print axioms LeanLab.BHP1997.P05UpperSchedule920.c7_factor_count_of_self_cutoffs
#print axioms LeanLab.BHP1997.P05UpperSchedule920.c5_no_finite_closed_cover
#print axioms LeanLab.BHP1997.P05UpperSchedule920.c7_ordered_prefix_le
#print axioms LeanLab.BHP1997.P05UpperSchedule920.c7_ordered_prime_fiber_card_le_one

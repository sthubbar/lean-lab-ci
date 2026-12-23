/-
Fundamental lemma of the combinatorial sieve for rough integers in (0, x],
derived from Brun's block sieve (PNTSieve.BrunBlocksRel) and explicit Mertens bounds
(AlmostPrimes.Decomp1528b, PNTSieve.MertensProduct).
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Languasco2004.Sieve565
import LeanLab.PNTSieve.BrunBlocksRel
import LeanLab.AlmostPrimes.Decomp1528b

namespace LeanLab.Languasco2004.Rough588aSieve_t265
open Real Finset Filter Topology
open LeanLab.PNTSieve.Bonferroni
open LeanLab.AlmostPrimes.Decomp1528b
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Upper-bound counterpart of `blocks_sum`: `S(A, Ω) ≤ Σ_{a ∈ A} wEval Ω cU a`. -/
theorem blocks_sum_upper_t265 (A : Finset ℕ) (Bs : List Block) (hG : Good Bs) :
    (sifted A (univB Bs) : ℝ) ≤ ∑ a ∈ A, wEval (univB Bs) (cU Bs) a := by
  rw [sifted_eq]
  push_cast
  refine sum_le_sum (fun a _ => ?_)
  have := (blocks_pointwise Bs hG a).2
  unfold xind at this
  split_ifs at this ⊢ <;> simpa using this

/-- Upper-bound counterpart of `blocks_main_rel`:
`S(A, Ω) ≤ X V (1 + 2 Σ ρ_b) + Σ_{cU S ≠ 0} |R_S|`. -/
theorem blocks_main_rel_upper_t265 (A : Finset ℕ) (Bs : List Block) (hG : Good Bs) (x : ℕ → ℝ)
    (hx0 : ∀ p, 0 ≤ x p) (hx1 : ∀ p, x p < 1) (X : ℝ) (hX : 0 ≤ X)
    (hρ : rhoSum x Bs ≤ 1 / 10) :
    (sifted A (univB Bs) : ℝ) ≤
      X * (∏ p ∈ univB Bs, (1 - x p)) * (1 + 2 * rhoSum x Bs) +
      ∑ S ∈ (univB Bs).powerset.filter (fun S => cU Bs S ≠ 0), |rem A x X S| := by
  have hx1' : ∀ p, x p ≤ 1 := fun p => (hx1 p).le
  have h1 := blocks_sum_upper_t265 A Bs hG
  rw [sum_wEval A (univB Bs) (cU Bs) x X] at h1
  have h2 := (blocks_rel_dev x hx0 hx1 Bs hG).1
  rw [abs_le] at h2
  have hd := (d_le_of_sum x hx0 hx1' Bs hρ).2.1
  have hV : 0 ≤ ∏ p ∈ univB Bs, (1 - x p) := prod_nonneg (fun p _ => by linarith [hx1 p])
  have h3 : ∑ S ∈ (univB Bs).powerset, cU Bs S * rem A x X S ≤
      ∑ S ∈ (univB Bs).powerset.filter (fun S => cU Bs S ≠ 0), |rem A x X S| := by
    have hle : ∑ S ∈ (univB Bs).powerset, |cU Bs S| * |rem A x X S| ≤
        ∑ S ∈ (univB Bs).powerset.filter (fun S => cU Bs S ≠ 0), |rem A x X S| := by
      rw [sum_filter]
      refine sum_le_sum (fun S _ => ?_)
      split_ifs with hS
      · have hc := (coeff_bounds Bs S).1
        calc |cU Bs S| * |rem A x X S| ≤ 1 * |rem A x X S| :=
              mul_le_mul_of_nonneg_right hc (abs_nonneg _)
          _ = |rem A x X S| := one_mul _
      · push Not at hS; rw [hS]; simp
    have hle2 : ∑ S ∈ (univB Bs).powerset, cU Bs S * rem A x X S ≤
        ∑ S ∈ (univB Bs).powerset, |cU Bs S| * |rem A x X S| := by
      refine sum_le_sum (fun S _ => ?_)
      rw [← abs_mul]
      exact le_abs_self _
    linarith
  have h4 : wMain (univB Bs) (cU Bs) x ≤ (∏ p ∈ univB Bs, (1 - x p)) * (1 + 2 * rhoSum x Bs) := by
    have := mul_le_mul_of_nonneg_left hd hV
    nlinarith
  have h5 := mul_le_mul_of_nonneg_left h4 hX
  nlinarith

/-- Connection between `Sieve565.sieved` at `n = 1` and `Bonferroni.sifted`. -/
theorem sieved_eq_sifted_t265 (A : Finset ℕ) (z : ℝ) :
    ((Sieve565.sieved A 1 z).card : ℝ) =
      (sifted A ((Ico 0 ⌈z⌉₊).filter Nat.Prime) : ℝ) := by
  unfold Sieve565.sieved sifted
  norm_cast
  congr 1
  apply filter_congr
  intro a _
  constructor
  · intro h p hp
    rw [mem_filter, mem_Ico] at hp
    have hpz : (p : ℝ) < z := Nat.lt_ceil.mp hp.1.2
    exact h p hp.2 hpz hp.2.not_dvd_one
  · intro h p hp hpz _
    exact h p (mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le p, Nat.lt_ceil.mpr hpz⟩, hp⟩)

/-- Local density `1 / p` on primes and `0` elsewhere, so `0 ≤ dens_t265 p < 1` everywhere. -/
def dens_t265 (p : ℕ) : ℝ := if p.Prime then (1 : ℝ) / p else 0

theorem dens_nonneg_t265 (p : ℕ) : 0 ≤ dens_t265 p := by
  unfold dens_t265
  split_ifs <;> positivity

theorem dens_lt_one_t265 (p : ℕ) : dens_t265 p < 1 := by
  unfold dens_t265
  split_ifs with hp
  · have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    rw [div_lt_one (by linarith)]
    linarith
  · norm_num

theorem prod_dens_eq_t265 (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∏ p ∈ S, dens_t265 p = (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) := by
  rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
  apply prod_congr rfl
  intro p hp
  simp [dens_t265, hS p hp]

/-- For `A = Ioc 0 ⌊x⌋₊` and any finset `S` of primes, `|rem A dens x S| ≤ 1`. -/
theorem rem_Ioc_abs_le_one_t265 {x : ℝ} (hx : 0 ≤ x) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    |rem (Ioc 0 ⌊x⌋₊) dens_t265 x S| ≤ 1 := by
  unfold rem cnt
  set d : ℕ := ∏ p ∈ S, p
  have hd_pos : 0 < d := Finset.prod_pos (fun p hp => (hS p hp).pos)
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hcard : ((Ioc 0 ⌊x⌋₊).filter (fun a => d ∣ a)).card = ⌊x⌋₊ / d :=
    Nat.Ioc_filter_dvd_card_eq_div ⌊x⌋₊ d
  rw [hcard, prod_dens_eq_t265 S hS]
  have h1 : ((⌊x⌋₊ / d : ℕ) : ℝ) ≤ x / (d : ℝ) := by
    have hle : ((⌊x⌋₊ / d : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) / (d : ℝ) := Nat.cast_div_le
    exact hle.trans (div_le_div_of_nonneg_right (Nat.floor_le hx) hdR.le)
  have h2 : x / (d : ℝ) < ((⌊x⌋₊ / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hdR]
    have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have hdiv : ⌊x⌋₊ < d * (⌊x⌋₊ / d + 1) := by
      have hdm := Nat.div_add_mod ⌊x⌋₊ d
      have hmod := Nat.mod_lt ⌊x⌋₊ hd_pos
      nlinarith
    have hdivR : (⌊x⌋₊ : ℝ) + 1 ≤ ((d * (⌊x⌋₊ / d + 1) : ℕ) : ℝ) := by
      exact_mod_cast hdiv
    push_cast at hdivR
    linarith
  rw [mul_one_div, abs_le]
  constructor <;> linarith

/-- Distinct finsets of primes have distinct products. -/
theorem prod_primes_injOn_t265 (Ω : Finset ℕ) (hΩ : ∀ p ∈ Ω, p.Prime) :
    Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p) (Ω.powerset : Set (Finset ℕ)) := by
  intro S₁ hS₁ S₂ hS₂ hEq
  dsimp only at hEq
  rw [mem_coe, mem_powerset] at hS₁ hS₂
  ext p
  constructor
  · intro hp
    have hpp : p.Prime := hΩ p (hS₁ hp)
    have hdvd : p ∣ ∏ q ∈ S₂, q := by
      rw [← hEq]
      exact dvd_prod_of_mem _ hp
    obtain ⟨q, hq, hpq⟩ := (hpp.prime.dvd_finsetProd_iff _).mp hdvd
    have hqp : q.Prime := hΩ q (hS₂ hq)
    have : p = q := (Nat.prime_dvd_prime_iff_eq hpp hqp).mp hpq
    rwa [this]
  · intro hp
    have hpp : p.Prime := hΩ p (hS₂ hp)
    have hdvd : p ∣ ∏ q ∈ S₁, q := by
      rw [hEq]
      exact dvd_prod_of_mem _ hp
    obtain ⟨q, hq, hpq⟩ := (hpp.prime.dvd_finsetProd_iff _).mp hdvd
    have hqp : q.Prime := hΩ q (hS₁ hq)
    have : p = q := (Nat.prime_dvd_prime_iff_eq hpp hqp).mp hpq
    rwa [this]

/-- Any family of subsets of a prime finset with products at most `L` has cardinality at most `L`. -/
theorem card_filter_prod_le_t265 (Ω : Finset ℕ) (hΩ : ∀ p ∈ Ω, p.Prime)
    (F : Finset (Finset ℕ)) (hF : F ⊆ Ω.powerset) (L : ℕ)
    (hL : ∀ S ∈ F, ∏ p ∈ S, p ≤ L) : F.card ≤ L := by
  have hmaps : Set.MapsTo (fun S : Finset ℕ => ∏ p ∈ S, p) (F : Set (Finset ℕ)) (Icc 1 L : Set ℕ) := by
    intro S hS
    rw [mem_coe] at hS ⊢
    rw [mem_Icc]
    have hSΩ : S ⊆ Ω := mem_powerset.mp (hF hS)
    exact ⟨Finset.prod_pos (fun p hp => (hΩ p (hSΩ hp)).pos), hL S hS⟩
  have hinj : Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p) (F : Set (Finset ℕ)) :=
    (prod_primes_injOn_t265 Ω hΩ).mono (by exact_mod_cast hF)
  have hc := Finset.card_le_card_of_injOn (fun S => ∏ p ∈ S, p) hmaps hinj
  simpa using hc

/-- Remainder sums on `cL` and `cU` supports are both bounded by `lev Bs`. -/
theorem rem_sum_le_lev_t265 {x : ℝ} (hx : 0 ≤ x) (Bs : List Block) (hG : Good Bs) :
    (∑ S ∈ (univB Bs).powerset.filter (fun S => cL Bs S ≠ 0),
        |rem (Ioc 0 ⌊x⌋₊) dens_t265 x S| ≤ (lev Bs : ℝ)) ∧
    (∑ S ∈ (univB Bs).powerset.filter (fun S => cU Bs S ≠ 0),
        |rem (Ioc 0 ⌊x⌋₊) dens_t265 x S| ≤ (lev Bs : ℝ)) := by
  have hΩ := univB_prime Bs hG
  constructor
  · calc ∑ S ∈ (univB Bs).powerset.filter (fun S => cL Bs S ≠ 0),
            |rem (Ioc 0 ⌊x⌋₊) dens_t265 x S|
        ≤ ∑ _S ∈ (univB Bs).powerset.filter (fun S => cL Bs S ≠ 0), (1 : ℝ) := by
          apply sum_le_sum
          intro S hS
          have hSΩ : S ⊆ univB Bs := mem_powerset.mp (mem_filter.mp hS).1
          exact rem_Ioc_abs_le_one_t265 hx S (fun p hp => hΩ p (hSΩ hp))
      _ = (((univB Bs).powerset.filter (fun S => cL Bs S ≠ 0)).card : ℝ) := by simp
      _ ≤ (lev Bs : ℝ) := by
          exact_mod_cast card_filter_prod_le_t265 (univB Bs) hΩ _ (filter_subset _ _) (lev Bs)
            (fun S hS => support_prod Bs hG S (mem_powerset.mp (mem_filter.mp hS).1)
              (Or.inl (mem_filter.mp hS).2))
  · calc ∑ S ∈ (univB Bs).powerset.filter (fun S => cU Bs S ≠ 0),
            |rem (Ioc 0 ⌊x⌋₊) dens_t265 x S|
        ≤ ∑ _S ∈ (univB Bs).powerset.filter (fun S => cU Bs S ≠ 0), (1 : ℝ) := by
          apply sum_le_sum
          intro S hS
          have hSΩ : S ⊆ univB Bs := mem_powerset.mp (mem_filter.mp hS).1
          exact rem_Ioc_abs_le_one_t265 hx S (fun p hp => hΩ p (hSΩ hp))
      _ = (((univB Bs).powerset.filter (fun S => cU Bs S ≠ 0)).card : ℝ) := by simp
      _ ≤ (lev Bs : ℝ) := by
          exact_mod_cast card_filter_prod_le_t265 (univB Bs) hΩ _ (filter_subset _ _) (lev Bs)
            (fun S hS => support_prod Bs hG S (mem_powerset.mp (mem_filter.mp hS).1)
              (Or.inr (mem_filter.mp hS).2))

/-! ### Geometric block partition of primes below `z` -/

/-- Geometric integer cutoffs `⌈z ^ (1 / 2^j)⌉₊`. -/
def cut_t265 (z : ℝ) (j : ℕ) : ℕ := ⌈z ^ (1 / (2 : ℝ) ^ j)⌉₊

theorem cut_antitone_t265 {z : ℝ} (hz : 1 ≤ z) (j : ℕ) :
    cut_t265 z (j + 1) ≤ cut_t265 z j := by
  unfold cut_t265
  apply Nat.ceil_mono
  apply Real.rpow_le_rpow_of_exponent_le hz
  have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  rw [pow_succ]
  rw [div_le_div_iff₀ (by positivity) hpos]
  nlinarith

/-- Recursive list of `k + 1` geometric prime blocks starting at index `j`. -/
def mkBlocksAux_t265 (z : ℝ) (b rm : ℕ) : ℕ → ℕ → List Block
  | j, 0 => [((Ico 0 (cut_t265 z j)).filter Nat.Prime, 2 * rm, 2 * rm + 1)]
  | j, k + 1 =>
    ((Ico (cut_t265 z (j + 1)) (cut_t265 z j)).filter Nat.Prime,
      2 * (b + j), 2 * (b + j) + 1) :: mkBlocksAux_t265 z b rm (j + 1) k

theorem mkBlocksAux_length_t265 (z : ℝ) (b rm j k : ℕ) :
    (mkBlocksAux_t265 z b rm j k).length = k + 1 := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => simp [mkBlocksAux_t265, ih]

theorem mkBlocksAux_univB_t265 {z : ℝ} (hz : 1 ≤ z) (b rm j k : ℕ) :
    univB (mkBlocksAux_t265 z b rm j k) = (Ico 0 (cut_t265 z j)).filter Nat.Prime := by
  induction k generalizing j with
  | zero =>
    simp [mkBlocksAux_t265, univB]
  | succ k ih =>
    simp only [mkBlocksAux_t265, univB, ih (j + 1)]
    have hle := cut_antitone_t265 hz j
    ext p
    simp only [mem_union, mem_filter, mem_Ico]
    constructor
    · rintro (⟨⟨_, hp2⟩, hpr⟩ | ⟨⟨_, hp2⟩, hpr⟩)
      · exact ⟨⟨Nat.zero_le _, hp2⟩, hpr⟩
      · exact ⟨⟨Nat.zero_le _, lt_of_lt_of_le hp2 hle⟩, hpr⟩
    · rintro ⟨⟨_, hp2⟩, hpr⟩
      by_cases h : p < cut_t265 z (j + 1)
      · exact Or.inr ⟨⟨Nat.zero_le _, h⟩, hpr⟩
      · exact Or.inl ⟨⟨Nat.le_of_not_lt h, hp2⟩, hpr⟩

theorem mkBlocksAux_good_t265 {z : ℝ} (hz : 1 ≤ z) (b rm j k : ℕ) :
    Good (mkBlocksAux_t265 z b rm j k) := by
  induction k generalizing j with
  | zero =>
    refine ⟨fun p hp => (mem_filter.mp hp).2, ?_, ⟨rm, by ring⟩, ⟨rm, by ring⟩, trivial⟩
    simp [univB]
  | succ k ih =>
    refine ⟨fun p hp => (mem_filter.mp hp).2, ?_, ⟨b + j, by ring⟩, ⟨b + j, by ring⟩, ih (j + 1)⟩
    rw [mkBlocksAux_univB_t265 hz b rm (j + 1) k]
    rw [disjoint_left]
    intro p hp1 hp2
    have h1 := (mem_Ico.mp (mem_filter.mp hp1).1).1
    have h2 := (mem_Ico.mp (mem_filter.mp hp2).1).2
    omega

/-- Geometric series bound `∑_{i < m} 1 / 2^i ≤ 2`. -/
theorem sum_inv_two_pow_le_t265 (m : ℕ) :
    ∑ i ∈ range m, (1 : ℝ) / (2 : ℝ) ^ i ≤ 2 := by
  have h : ∑ i ∈ range m, (1 : ℝ) / (2 : ℝ) ^ i = 2 - 2 / (2 : ℝ) ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih, pow_succ]
      have hpos : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp
      ring
  rw [h]
  have : 0 ≤ 2 / (2 : ℝ) ^ m := by positivity
  linarith

/-- Weighted geometric series bound `∑_{i < m} i / 2^i ≤ 2`. -/
theorem sum_mul_inv_two_pow_le_t265 (m : ℕ) :
    ∑ i ∈ range m, (i : ℝ) / (2 : ℝ) ^ i ≤ 2 := by
  have h : ∑ i ∈ range m, (i : ℝ) / (2 : ℝ) ^ i = 2 - ((m : ℝ) + 1) / (2 : ℝ) ^ (m - 1) -
      (if m = 0 then 1 else 0) := by
    induction m with
    | zero => simp; norm_num
    | succ m ih =>
      rw [sum_range_succ, ih]
      cases m with
      | zero => simp; norm_num
      | succ m =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero,
          Nat.add_sub_cancel]
        have hpos : (2 : ℝ) ^ m ≠ 0 := by positivity
        rw [pow_succ]
        push_cast
        field_simp
        ring
  rw [h]
  have h1 : 0 ≤ ((m : ℝ) + 1) / (2 : ℝ) ^ (m - 1) := by positivity
  have h2 : (0 : ℝ) ≤ if m = 0 then 1 else 0 := by split_ifs <;> norm_num
  linarith

/-- Factorial growth helper: `(2 * (b + i) + 1)! ≥ (2 * b)! * 2^i`. -/
theorem factorial_ge_mul_two_pow_t265 (b i : ℕ) :
    ((2 * b).factorial : ℝ) * (2 : ℝ) ^ i ≤ ((2 * (b + i) + 1).factorial : ℝ) := by
  induction i with
  | zero =>
    simp only [add_zero, pow_zero, mul_one]
    exact_mod_cast Nat.factorial_le (by omega)
  | succ i ih =>
    rw [pow_succ, ← mul_assoc]
    have hstep : 2 * (b + (i + 1)) + 1 = (2 * (b + i) + 1) + 2 := by omega
    rw [hstep, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    have hge2 : (2 : ℝ) ≤ ((2 * (b + i) + 1 + 1 + 1 : ℕ) : ℝ) * ((2 * (b + i) + 1 + 1 : ℕ) : ℝ) := by
      have : (2 : ℝ) ≤ ((2 * (b + i) + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * (b + i) + 1 + 1)
      have : (1 : ℝ) ≤ ((2 * (b + i) + 1 + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * (b + i) + 1 + 1 + 1)
      nlinarith
    push_cast at hge2
    have hfac0 : (0 : ℝ) ≤ ((2 * (b + i) + 1).factorial : ℝ) := by positivity
    nlinarith

/-- Level bound for `mkBlocksAux_t265`:
`lev ≤ z ^ (∑_{i < k} (2*(b+j+i)+1) / 2^(j+i)) * (exp 128) ^ (2*rm + 1)`. -/
theorem mkBlocksAux_lev_le_t265 {z : ℝ} (hz : 1 ≤ z) (b rm j k : ℕ)
    (hbot : z ^ (1 / (2 : ℝ) ^ (j + k)) ≤ exp 128) :
    (lev (mkBlocksAux_t265 z b rm j k) : ℝ) ≤
      z ^ (∑ i ∈ range k, ((2 * (b + j + i) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j + i)) *
        (exp 128) ^ (2 * rm + 1) := by
  have hzpos : 0 < z := by linarith
  induction k generalizing j with
  | zero =>
    simp only [mkBlocksAux_t265, lev, mul_one, range_zero, sum_empty, Real.rpow_zero, one_mul]
    have hmax : max (2 * rm) (2 * rm + 1) = 2 * rm + 1 := by omega
    rw [hmax]
    have hsup : ((max (((Ico 0 (cut_t265 z j)).filter Nat.Prime).sup id) 1 : ℕ) : ℝ) ≤ exp 128 := by
      have h1 : (1 : ℝ) ≤ exp 128 := by
        have := Real.one_le_exp (show (0 : ℝ) ≤ 128 by norm_num)
        exact this
      have h2 : ((((Ico 0 (cut_t265 z j)).filter Nat.Prime).sup id : ℕ) : ℝ) ≤ exp 128 := by
        have hle : ((Ico 0 (cut_t265 z j)).filter Nat.Prime).sup id ≤ cut_t265 z j - 1 := by
          apply Finset.sup_le
          intro p hp
          have := (mem_Ico.mp (mem_filter.mp hp).1).2
          dsimp; omega
        by_cases hc0 : cut_t265 z j = 0
        · have : ((Ico 0 (cut_t265 z j)).filter Nat.Prime).sup id = 0 := by omega
          rw [this]; simp; positivity
        · have hlt : (cut_t265 z j - 1 : ℕ) < cut_t265 z j := by omega
          have hreal : ((cut_t265 z j - 1 : ℕ) : ℝ) < z ^ (1 / (2 : ℝ) ^ j) :=
            Nat.lt_ceil.mp hlt
          have hcast : ((((Ico 0 (cut_t265 z j)).filter Nat.Prime).sup id : ℕ) : ℝ) ≤
              ((cut_t265 z j - 1 : ℕ) : ℝ) := by exact_mod_cast hle
          have hbot' : z ^ (1 / (2 : ℝ) ^ j) ≤ exp 128 := by simpa using hbot
          linarith
      push_cast
      exact max_le h2 h1
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) hsup _
  | succ k ih =>
    simp only [mkBlocksAux_t265, lev]
    have hmax : max (2 * (b + j)) (2 * (b + j) + 1) = 2 * (b + j) + 1 := by omega
    rw [hmax]
    have hsup : ((max (((Ico (cut_t265 z (j + 1)) (cut_t265 z j)).filter Nat.Prime).sup id) 1 : ℕ) : ℝ) ≤
        z ^ (1 / (2 : ℝ) ^ j) := by
      have h1 : (1 : ℝ) ≤ z ^ (1 / (2 : ℝ) ^ j) := Real.one_le_rpow hz (by positivity)
      have h2 : ((((Ico (cut_t265 z (j + 1)) (cut_t265 z j)).filter Nat.Prime).sup id : ℕ) : ℝ) ≤
          z ^ (1 / (2 : ℝ) ^ j) := by
        have hle : ((Ico (cut_t265 z (j + 1)) (cut_t265 z j)).filter Nat.Prime).sup id ≤
            cut_t265 z j - 1 := by
          apply Finset.sup_le
          intro p hp
          have := (mem_Ico.mp (mem_filter.mp hp).1).2
          dsimp; omega
        by_cases hc0 : cut_t265 z j = 0
        · have : ((Ico (cut_t265 z (j + 1)) (cut_t265 z j)).filter Nat.Prime).sup id = 0 := by omega
          rw [this]; simp; positivity
        · have hlt : (cut_t265 z j - 1 : ℕ) < cut_t265 z j := by omega
          have hreal : ((cut_t265 z j - 1 : ℕ) : ℝ) < z ^ (1 / (2 : ℝ) ^ j) :=
            Nat.lt_ceil.mp hlt
          have hcast : ((((Ico (cut_t265 z (j + 1)) (cut_t265 z j)).filter Nat.Prime).sup id : ℕ) : ℝ) ≤
              ((cut_t265 z j - 1 : ℕ) : ℝ) := by exact_mod_cast hle
          linarith
      push_cast
      exact max_le h2 h1
    have hpow : (((max (((Ico (cut_t265 z (j + 1)) (cut_t265 z j)).filter Nat.Prime).sup id) 1 : ℕ) : ℝ)) ^
        (2 * (b + j) + 1) ≤ z ^ (((2 * (b + j) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j) := by
      calc _ ≤ (z ^ (1 / (2 : ℝ) ^ j)) ^ (2 * (b + j) + 1) :=
            pow_le_pow_left₀ (by positivity) hsup _
        _ = z ^ ((1 / (2 : ℝ) ^ j) * ((2 * (b + j) + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hzpos.le]
        _ = z ^ (((2 * (b + j) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j) := by
            congr 1; ring
    have hbot' : z ^ (1 / (2 : ℝ) ^ (j + 1 + k)) ≤ exp 128 := by
      have : j + 1 + k = j + (k + 1) := by omega
      rw [this]; exact hbot
    have hih := ih (j + 1) hbot'
    rw [Nat.cast_mul, Nat.cast_pow]
    calc (((max (((Ico (cut_t265 z (j + 1)) (cut_t265 z j)).filter Nat.Prime).sup id) 1 : ℕ) : ℝ)) ^
            (2 * (b + j) + 1) * (lev (mkBlocksAux_t265 z b rm (j + 1) k) : ℝ)
        ≤ z ^ (((2 * (b + j) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j) *
            (z ^ (∑ i ∈ range k, ((2 * (b + (j + 1) + i) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1 + i)) *
              (exp 128) ^ (2 * rm + 1)) :=
          mul_le_mul hpow hih (by positivity) (by positivity)
      _ = z ^ (((2 * (b + j) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j +
            ∑ i ∈ range k, ((2 * (b + (j + 1) + i) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1 + i)) *
            (exp 128) ^ (2 * rm + 1) := by
          rw [← mul_assoc, ← Real.rpow_add hzpos]
      _ = z ^ (∑ i ∈ range (k + 1), ((2 * (b + j + i) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j + i)) *
            (exp 128) ^ (2 * rm + 1) := by
          congr 2
          rw [Finset.sum_range_succ']
          simp only [add_zero]
          rw [add_comm]
          congr 1
          apply sum_congr rfl
          intro i _
          have h1 : b + (j + 1) + i = b + j + (i + 1) := by omega
          have h2 : j + 1 + i = j + (i + 1) := by omega
          rw [h1, h2]

/-- Exponent sum bound at `j = 0`: `∑_{i < m} (2*(b+i)+1) / 2^i ≤ 4*b + 6`. -/
theorem exponent_sum_le_t265 (b m : ℕ) :
    ∑ i ∈ range m, ((2 * (b + i) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ i ≤ (4 * b + 6 : ℝ) := by
  have h1 : ∑ i ∈ range m, ((2 * (b + i) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ i =
      (2 * (b : ℝ) + 1) * (∑ i ∈ range m, (1 : ℝ) / (2 : ℝ) ^ i) +
      2 * (∑ i ∈ range m, (i : ℝ) / (2 : ℝ) ^ i) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    push_cast
    ring
  rw [h1]
  have ha := sum_inv_two_pow_le_t265 m
  have hb := sum_mul_inv_two_pow_le_t265 m
  have hbn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  nlinarith

/-- Sum of `1/p` over one geometric block `B_i` is at most `1` when `log z / 2^(i+1) ≥ 40`. -/
theorem block_sum_le_one_t265 {z : ℝ} (hz : exp 256 ≤ z) (i : ℕ)
    (hlo : 40 ≤ log z / (2 : ℝ) ^ (i + 1)) :
    ∑ p ∈ (Ico (cut_t265 z (i + 1)) (cut_t265 z i)).filter Nat.Prime, dens_t265 p ≤ 1 := by
  have hz1 : 1 ≤ z := by
    have := Real.one_le_exp (show (0 : ℝ) ≤ 256 by norm_num)
    linarith
  have hzpos : 0 < z := by linarith
  set lo : ℝ := z ^ (1 / (2 : ℝ) ^ (i + 1))
  set hi : ℝ := z ^ (1 / (2 : ℝ) ^ i)
  have hlog_lo : log lo = log z / (2 : ℝ) ^ (i + 1) := by
    rw [Real.log_rpow hzpos]; ring
  have hlog_hi : log hi = 2 * log lo := by
    rw [Real.log_rpow hzpos, hlog_lo, pow_succ]; ring
  have hlo_ge : exp 40 ≤ lo := by
    rw [← Real.log_le_log_iff (exp_pos 40) (by positivity), Real.log_exp, hlog_lo]
    exact hlo
  have hexp40 : (100 : ℝ) ≤ exp 40 := by
    have h1 : (1 + 40 : ℝ) ≤ exp 40 := by linarith [Real.add_one_le_exp (40 : ℝ)]
    have h2 : (1 + 20 : ℝ) ≤ exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
    have h3 : exp 40 = exp 20 * exp 20 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hc1_ge : 100 ≤ cut_t265 z (i + 1) := by
    unfold cut_t265
    have h100 : ((100 : ℕ) : ℝ) ≤ z ^ (1 / (2 : ℝ) ^ (i + 1)) := by
      have : (100 : ℝ) ≤ lo := hexp40.trans hlo_ge
      simpa [lo] using this
    exact Nat.cast_le.mp (h100.trans (Nat.le_ceil _))
  have hc0_ge : cut_t265 z (i + 1) ≤ cut_t265 z i := cut_antitone_t265 hz1 i
  set y : ℝ := ((cut_t265 z (i + 1) - 1 : ℕ) : ℝ)
  set w : ℝ := ((cut_t265 z i - 1 : ℕ) : ℝ)
  have hy_ge2 : 2 ≤ y := by
    have : 2 ≤ cut_t265 z (i + 1) - 1 := by omega
    dsimp [y]; exact_mod_cast this
  have hyw : y ≤ w := by
    have : cut_t265 z (i + 1) - 1 ≤ cut_t265 z i - 1 := by omega
    dsimp [y, w]; exact_mod_cast this
  have hy_floor : ⌊y⌋₊ = cut_t265 z (i + 1) - 1 := Nat.floor_natCast _
  have hw_floor : ⌊w⌋₊ = cut_t265 z i - 1 := Nat.floor_natCast _
  have hset : (Ico (cut_t265 z (i + 1)) (cut_t265 z i)).filter Nat.Prime =
      (Ioc ⌊y⌋₊ ⌊w⌋₊).filter Nat.Prime := by
    rw [hy_floor, hw_floor]
    ext p
    simp only [mem_filter, mem_Ico, mem_Ioc]
    constructor <;> (rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, by omega⟩, hp⟩)
  rw [hset]
  have hcongr : ∑ p ∈ (Ioc ⌊y⌋₊ ⌊w⌋₊).filter Nat.Prime, dens_t265 p =
      ∑ p ∈ (Ioc ⌊y⌋₊ ⌊w⌋₊).filter Nat.Prime, (1 : ℝ) / p := by
    apply sum_congr rfl
    intro p hp
    simp [dens_t265, (mem_filter.mp hp).2]
  rw [hcongr]
  have hm2 := mertens2_block hy_ge2 hyw
  have hm2_up : ∑ p ∈ (Ioc ⌊y⌋₊ ⌊w⌋₊).filter Nat.Prime, (1 : ℝ) / p ≤
      (log (log w) - log (log y)) + 4 / log y := by
    have := (abs_le.mp hm2).2
    linarith
  have hy_ge_lo : lo / 2 ≤ y := by
    have hceil : lo ≤ (cut_t265 z (i + 1) : ℝ) := Nat.le_ceil lo
    have hsub : y = (cut_t265 z (i + 1) : ℝ) - 1 := by
      have h1 : 1 ≤ cut_t265 z (i + 1) := by omega
      simp [y, Nat.cast_sub h1]
    linarith
  have hw_lt_hi : w < hi := by
    have hlt : cut_t265 z i - 1 < cut_t265 z i := by omega
    exact Nat.lt_ceil.mp hlt
  have hlog_y_ge : log lo - log 2 ≤ log y := by
    calc log lo - log 2 = log (lo / 2) := (Real.log_div (by positivity) (by norm_num)).symm
      _ ≤ log y := Real.log_le_log (by positivity) hy_ge_lo
  have hlog2_lt1 : log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hlog_y_ge39 : 39 ≤ log y := by linarith
  have hlog_w_le : log w ≤ 2 * log lo := by
    calc log w ≤ log hi := Real.log_le_log (by linarith) hw_lt_hi.le
      _ = 2 * log lo := hlog_hi
  have hratio : log w / log y ≤ 80 / 39 := by
    rw [div_le_iff₀ (by linarith)]
    have h39 : 39 * log lo ≤ 40 * log y := by linarith
    nlinarith
  have hlog_ratio : log (log w) - log (log y) ≤ log (80 / 39 : ℝ) := by
    have hlw_pos : 0 < log w := Real.log_pos (by linarith)
    have hly_pos : 0 < log y := Real.log_pos (by linarith)
    rw [← Real.log_div hlw_pos.ne' hly_pos.ne']
    exact Real.log_le_log (div_pos hlw_pos hly_pos) hratio
  have hlog80 : log (80 / 39 : ℝ) ≤ 8 / 10 := by
    have hle : (80 / 39 : ℝ) ≤ exp (8 / 10 : ℝ) := by
      have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 8 / 10 by norm_num) 4
      norm_num [Finset.sum_range_succ] at this
      linarith
    calc log (80 / 39 : ℝ) ≤ log (exp (8 / 10 : ℝ)) := Real.log_le_log (by norm_num) hle
      _ = 8 / 10 := Real.log_exp _
  have h4div : 4 / log y ≤ 4 / 39 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog_y_ge39
  linarith

/-- Elementary lower bound `-t - 2t² ≤ log (1 - t)` for `0 ≤ t ≤ 1/2`. -/
private lemma log_one_sub_ge_t265 (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    -t - 2 * t ^ 2 ≤ Real.log (1 - t) := by
  have hpos : 0 < 1 - t := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 / (1 - t) by positivity)
  rw [Real.log_div (by norm_num) hpos.ne', Real.log_one, zero_sub] at h
  have e : 1 / (1 - t) - 1 = t / (1 - t) := by field_simp; ring
  rw [e] at h
  have h2 : t / (1 - t) ≤ t + 2 * t ^ 2 := by rw [div_le_iff₀ hpos]; nlinarith
  linarith

private lemma prod_one_sub_ge_exp_t265 {α : Type*} (S : Finset α) (x : α → ℝ)
    (h0 : ∀ p ∈ S, 0 ≤ x p) (h1 : ∀ p ∈ S, x p ≤ 1 / 2) :
    Real.exp (-(∑ p ∈ S, x p + 2 * ∑ p ∈ S, x p ^ 2)) ≤ ∏ p ∈ S, (1 - x p) := by
  have hpos : ∀ p ∈ S, 0 < 1 - x p := fun p hp => by linarith [h1 p hp]
  have hprod : ∏ p ∈ S, (1 - x p) = Real.exp (∑ p ∈ S, Real.log (1 - x p)) := by
    rw [Real.exp_sum]
    exact prod_congr rfl (fun p hp => (Real.exp_log (hpos p hp)).symm)
  rw [hprod, Real.exp_le_exp, mul_sum, ← sum_add_distrib, ← sum_neg_distrib]
  exact sum_le_sum (fun p hp => by linarith [log_one_sub_ge_t265 (x p) (h0 p hp) (h1 p hp)])

private lemma sum_inv_sq_le_two_t265 (N : ℕ) : ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hI : Icc 1 N = Ioc 0 N := by ext n; simp only [mem_Icc, mem_Ioc]; omega
    rw [hI, ← sum_Ioc_consecutive _ (Nat.zero_le 1) hN]
    have h := sum_Ioc_inv_sq_le_sub (α := ℝ) (k := 1) (n := N) one_ne_zero hN
    have h1 : ∑ n ∈ Ioc (0 : ℕ) 1, (1 : ℝ) / (n : ℝ) ^ 2 = 1 := by simp
    have h2 : ∑ n ∈ Ioc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 = ∑ n ∈ Ioc 1 N, ((n : ℝ) ^ 2)⁻¹ := by
      simp only [one_div]
    have : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
    rw [h1, h2]
    norm_num at h
    linarith

/-- Product lower bound on a block with sum of `1/p` at most `1`: `∏ (1 - 1/p) ≥ exp (-5)`. -/
theorem block_prod_ge_t265 (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (hsum : ∑ p ∈ B, dens_t265 p ≤ 1) :
    exp (-5) ≤ ∏ p ∈ B, (1 - dens_t265 p) := by
  have h0 : ∀ p ∈ B, 0 ≤ dens_t265 p := fun p _ => dens_nonneg_t265 p
  have h1 : ∀ p ∈ B, dens_t265 p ≤ 1 / 2 := by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hB p hp).two_le
    simp only [dens_t265, hB p hp, ↓reduceIte]
    exact one_div_le_one_div_of_le (by norm_num) h2
  refine le_trans ?_ (prod_one_sub_ge_exp_t265 B dens_t265 h0 h1)
  have hsq : ∑ p ∈ B, dens_t265 p ^ 2 ≤ 2 := by
    set N := B.sup id
    have hsub : B ⊆ Icc 1 N := by
      intro p hp
      exact mem_Icc.mpr ⟨(hB p hp).one_le, Finset.le_sup (f := id) hp⟩
    calc ∑ p ∈ B, dens_t265 p ^ 2
        = ∑ p ∈ B, (1 : ℝ) / (p : ℝ) ^ 2 := by
          apply sum_congr rfl
          intro p hp
          simp [dens_t265, hB p hp, div_pow]
      _ ≤ ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 2 := sum_inv_sq_le_two_t265 N
  rw [Real.exp_le_exp]
  linarith

/-- Sum of `1/p` over the bottom block `p < cut_t265 z m` (where `z^(1/2^m) ≤ exp 128`)
is at most `20`. -/
theorem bottom_block_sum_le_t265 {z : ℝ} (hz : 0 ≤ z) (m : ℕ) (hbot : z ^ (1 / (2 : ℝ) ^ m) ≤ exp 128) :
    ∑ p ∈ (Ico 0 (cut_t265 z m)).filter Nat.Prime, dens_t265 p ≤ 20 := by
  set N := max (cut_t265 z m) 2
  have hsub : (Ico 0 (cut_t265 z m)).filter Nat.Prime ⊆ Nat.primesLE N := by
    intro p hp
    obtain ⟨hpI, hpr⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨le_trans (le_of_lt (mem_Ico.mp hpI).2) (le_max_left _ _), hpr⟩
  have hle1 : ∑ p ∈ (Ico 0 (cut_t265 z m)).filter Nat.Prime, dens_t265 p ≤
      ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p := by
    calc ∑ p ∈ (Ico 0 (cut_t265 z m)).filter Nat.Prime, dens_t265 p
        = ∑ p ∈ (Ico 0 (cut_t265 z m)).filter Nat.Prime, (1 : ℝ) / p := by
          apply sum_congr rfl; intro p hp; simp [dens_t265, (mem_filter.mp hp).2]
      _ ≤ ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hle2 := sum_recip_le_explicit (x := (N : ℝ)) (by exact_mod_cast le_max_right (cut_t265 z m) 2)
  rw [Nat.floor_natCast] at hle2
  have hN_le : (N : ℝ) ≤ exp 129 := by
    have hrpow_nn : 0 ≤ z ^ (1 / (2 : ℝ) ^ m) := Real.rpow_nonneg hz _
    have hc : (cut_t265 z m : ℝ) < z ^ (1 / (2 : ℝ) ^ m) + 1 := Nat.ceil_lt_add_one hrpow_nn
    have h128 : exp 128 + 1 ≤ exp 129 := by
      have h1 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : exp 129 = exp 128 * exp 1 := by rw [← Real.exp_add]; norm_num
      have h3 : (1 : ℝ) ≤ exp 128 := Real.one_le_exp (by norm_num)
      nlinarith
    have h2 : (2 : ℝ) ≤ exp 129 := by
      have := Real.add_one_le_exp (129 : ℝ); linarith
    dsimp [N]
    push_cast
    exact max_le (by linarith) h2
  have hlogN : log (N : ℝ) ≤ 129 := by
    calc log (N : ℝ) ≤ log (exp 129) := Real.log_le_log (by positivity) hN_le
      _ = 129 := Real.log_exp 129
  have hloglog : log (log (N : ℝ)) ≤ 8 := by
    have h129 : (129 : ℝ) ≤ exp 8 := by
      have h1 : (3 : ℝ) ≤ exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      have h2 : exp 8 = (exp 2) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have : (3 : ℝ) ^ 4 ≤ (exp 2) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
      have h3 : (1 + 4 : ℝ) ≤ exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
      have h4 : (5 : ℝ) ≤ exp 2 := by
        have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num) 3
        norm_num [Finset.sum_range_succ] at this; linarith
      have : (5 : ℝ) ^ 4 ≤ (exp 2) ^ 4 := pow_le_pow_left₀ (by norm_num) h4 4
      nlinarith
    have hlogpos : 0 < log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    calc log (log (N : ℝ)) ≤ log (exp 8) := Real.log_le_log hlogpos (hlogN.trans h129)
      _ = 8 := Real.log_exp 8
  linarith

/-- Product lower bound on the bottom block: `∏ (1 - 1/p) ≥ exp (-24)`. -/
theorem bottom_block_prod_ge_t265 {z : ℝ} (hz : 0 ≤ z) (m : ℕ) (hbot : z ^ (1 / (2 : ℝ) ^ m) ≤ exp 128) :
    exp (-24) ≤ ∏ p ∈ (Ico 0 (cut_t265 z m)).filter Nat.Prime, (1 - dens_t265 p) := by
  set B := (Ico 0 (cut_t265 z m)).filter Nat.Prime
  have hB : ∀ p ∈ B, p.Prime := fun p hp => (mem_filter.mp hp).2
  have h0 : ∀ p ∈ B, 0 ≤ dens_t265 p := fun p _ => dens_nonneg_t265 p
  have h1 : ∀ p ∈ B, dens_t265 p ≤ 1 / 2 := by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hB p hp).two_le
    simp only [dens_t265, hB p hp, ↓reduceIte]
    exact one_div_le_one_div_of_le (by norm_num) h2
  refine le_trans ?_ (prod_one_sub_ge_exp_t265 B dens_t265 h0 h1)
  have hsum := bottom_block_sum_le_t265 hz m hbot
  have hsq : ∑ p ∈ B, dens_t265 p ^ 2 ≤ 2 := by
    set N := B.sup id
    have hsub : B ⊆ Icc 1 N := fun p hp =>
      mem_Icc.mpr ⟨(hB p hp).one_le, Finset.le_sup (f := id) hp⟩
    calc ∑ p ∈ B, dens_t265 p ^ 2
        = ∑ p ∈ B, (1 : ℝ) / (p : ℝ) ^ 2 := by
          apply sum_congr rfl; intro p hp; simp [dens_t265, hB p hp, div_pow]
      _ ≤ ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 2 := sum_inv_sq_le_two_t265 N
  rw [Real.exp_le_exp]
  linarith

/-- Bound on `rhoSum` for `mkBlocksAux_t265` when `rm ≥ 10`. -/
theorem mkBlocksAux_rhoSum_le_t265 {z : ℝ} (hz : exp 256 ≤ z) (b rm j k : ℕ)
    (hrm : 10 ≤ rm)
    (hlo : 40 ≤ log z / (2 : ℝ) ^ (j + k))
    (hbot : z ^ (1 / (2 : ℝ) ^ (j + k)) ≤ exp 128) :
    rhoSum dens_t265 (mkBlocksAux_t265 z b rm j k) ≤
      (∑ i ∈ range k, exp 5 / ((2 * (b + j + i) + 1).factorial : ℝ)) +
      exp 24 * (20 : ℝ) ^ (2 * rm + 1) / ((2 * rm + 1).factorial : ℝ) := by
  induction k generalizing j with
  | zero =>
    simp only [mkBlocksAux_t265, rhoSum, add_zero, range_zero, sum_empty, zero_add]
    unfold rho
    have hbot' : z ^ (1 / (2 : ℝ) ^ j) ≤ exp 128 := by simpa using hbot
    have hz0 : 0 ≤ z := le_trans (exp_pos 256).le hz
    have hV := bottom_block_prod_ge_t265 hz0 j hbot'
    have hS := bottom_block_sum_le_t265 hz0 j hbot'
    have hS0 : 0 ≤ ∑ p ∈ (Ico 0 (cut_t265 z j)).filter Nat.Prime, dens_t265 p :=
      sum_nonneg (fun p _ => dens_nonneg_t265 p)
    have hte1 : truncErr ((Ico 0 (cut_t265 z j)).filter Nat.Prime) dens_t265 (2 * rm) ≤
        (20 : ℝ) ^ (2 * rm + 1) / ((2 * rm + 1).factorial : ℝ) := by
      unfold truncErr
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hS0 hS _) (by positivity)
    have hte2 : truncErr ((Ico 0 (cut_t265 z j)).filter Nat.Prime) dens_t265 (2 * rm + 1) ≤
        (20 : ℝ) ^ (2 * rm + 1) / ((2 * rm + 1).factorial : ℝ) := by
      unfold truncErr
      have hle : (20 : ℝ) ^ (2 * rm + 2) / ((2 * rm + 2).factorial : ℝ) ≤
          (20 : ℝ) ^ (2 * rm + 1) / ((2 * rm + 1).factorial : ℝ) := by
        rw [show 2 * rm + 2 = (2 * rm + 1) + 1 by omega, pow_succ, Nat.factorial_succ]
        push_cast
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h20 : (20 : ℝ) ≤ 2 * (rm : ℝ) + 1 + 1 := by
          have : (20 : ℝ) ≤ ((2 * rm + 1 + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 20 ≤ 2 * rm + 1 + 1)
          push_cast at this; linarith
        have hfac : (0 : ℝ) ≤ (20 : ℝ) ^ (2 * rm + 1) * ((2 * rm + 1).factorial : ℝ) := by positivity
        nlinarith
      exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ hS0 hS _) (by positivity)).trans hle
    have hmax : max (truncErr ((Ico 0 (cut_t265 z j)).filter Nat.Prime) dens_t265 (2 * rm))
        (truncErr ((Ico 0 (cut_t265 z j)).filter Nat.Prime) dens_t265 (2 * rm + 1)) ≤
        (20 : ℝ) ^ (2 * rm + 1) / ((2 * rm + 1).factorial : ℝ) := max_le hte1 hte2
    have hVpos : 0 < ∏ p ∈ (Ico 0 (cut_t265 z j)).filter Nat.Prime, (1 - dens_t265 p) :=
      lt_of_lt_of_le (exp_pos _) hV
    calc max (truncErr ((Ico 0 (cut_t265 z j)).filter Nat.Prime) dens_t265 (2 * rm))
            (truncErr ((Ico 0 (cut_t265 z j)).filter Nat.Prime) dens_t265 (2 * rm + 1)) /
            ∏ p ∈ (Ico 0 (cut_t265 z j)).filter Nat.Prime, (1 - dens_t265 p)
        ≤ ((20 : ℝ) ^ (2 * rm + 1) / ((2 * rm + 1).factorial : ℝ)) / exp (-24) := by
          exact div_le_div₀ (by positivity) hmax (exp_pos _) hV
      _ = exp 24 * (20 : ℝ) ^ (2 * rm + 1) / ((2 * rm + 1).factorial : ℝ) := by
          rw [Real.exp_neg, div_inv_eq_mul]; ring
  | succ k ih =>
    simp only [mkBlocksAux_t265, rhoSum]
    have hlo_head : 40 ≤ log z / (2 : ℝ) ^ (j + 1) := by
      have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ (j + (k + 1)) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hlogz : 0 ≤ log z := by
        have h1 : (1 : ℝ) ≤ z := le_trans (Real.one_le_exp (by norm_num)) hz
        exact Real.log_nonneg h1
      exact hlo.trans (div_le_div_of_nonneg_left hlogz (by positivity) hpow)
    set B := (Ico (cut_t265 z (j + 1)) (cut_t265 z j)).filter Nat.Prime
    have hB : ∀ p ∈ B, p.Prime := fun p hp => (mem_filter.mp hp).2
    have hS : ∑ p ∈ B, dens_t265 p ≤ 1 := block_sum_le_one_t265 hz j hlo_head
    have hS0 : 0 ≤ ∑ p ∈ B, dens_t265 p := sum_nonneg (fun p _ => dens_nonneg_t265 p)
    have hV : exp (-5) ≤ ∏ p ∈ B, (1 - dens_t265 p) := block_prod_ge_t265 B hB hS
    have hte1 : truncErr B dens_t265 (2 * (b + j)) ≤ 1 / ((2 * (b + j) + 1).factorial : ℝ) := by
      unfold truncErr
      have hpow : (∑ p ∈ B, dens_t265 p) ^ (2 * (b + j) + 1) ≤ 1 :=
        (pow_le_pow_left₀ hS0 hS _).trans (by norm_num)
      exact div_le_div_of_nonneg_right hpow (by positivity)
    have hte2 : truncErr B dens_t265 (2 * (b + j) + 1) ≤ 1 / ((2 * (b + j) + 1).factorial : ℝ) := by
      unfold truncErr
      have hpow : (∑ p ∈ B, dens_t265 p) ^ (2 * (b + j) + 1 + 1) ≤ 1 :=
        (pow_le_pow_left₀ hS0 hS _).trans (by norm_num)
      have hfac : ((2 * (b + j) + 1).factorial : ℝ) ≤ ((2 * (b + j) + 1 + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      exact (div_le_div_of_nonneg_right hpow (by positivity)).trans
        (one_div_le_one_div_of_le (by positivity) hfac)
    have hrho_head : rho dens_t265 (B, 2 * (b + j), 2 * (b + j) + 1) ≤
        exp 5 / ((2 * (b + j) + 1).factorial : ℝ) := by
      unfold rho
      calc max (truncErr B dens_t265 (2 * (b + j))) (truncErr B dens_t265 (2 * (b + j) + 1)) /
              ∏ p ∈ B, (1 - dens_t265 p)
          ≤ (1 / ((2 * (b + j) + 1).factorial : ℝ)) / exp (-5) :=
            div_le_div₀ (by positivity) (max_le hte1 hte2) (exp_pos _) hV
        _ = exp 5 / ((2 * (b + j) + 1).factorial : ℝ) := by
            rw [Real.exp_neg, div_inv_eq_mul]; ring
    have hlo' : 40 ≤ log z / (2 : ℝ) ^ (j + 1 + k) := by
      have : j + 1 + k = j + (k + 1) := by omega
      rw [this]; exact hlo
    have hbot' : z ^ (1 / (2 : ℝ) ^ (j + 1 + k)) ≤ exp 128 := by
      have : j + 1 + k = j + (k + 1) := by omega
      rw [this]; exact hbot
    have hih := ih (j + 1) hlo' hbot'
    have hsum_eq : ∑ i ∈ range (k + 1), exp 5 / ((2 * (b + j + i) + 1).factorial : ℝ) =
        exp 5 / ((2 * (b + j) + 1).factorial : ℝ) +
        ∑ i ∈ range k, exp 5 / ((2 * (b + (j + 1) + i) + 1).factorial : ℝ) := by
      rw [Finset.sum_range_succ']
      simp only [add_zero]
      rw [add_comm]
      congr 1
      apply sum_congr rfl
      intro i _
      have : b + (j + 1) + i = b + j + (i + 1) := by omega
      rw [this]
    rw [hsum_eq]
    linarith

/-- Total `rhoSum` bound at `j = 0`:
`rhoSum ≤ 2 * exp 5 / (2*b)! + exp 24 * 20^(2*rm+1) / (2*rm+1)!`. -/
theorem mkBlocksAux_rhoSum_zero_le_t265 {z : ℝ} (hz : exp 256 ≤ z) (b rm m : ℕ)
    (hrm : 10 ≤ rm)
    (hlo : 40 ≤ log z / (2 : ℝ) ^ m)
    (hbot : z ^ (1 / (2 : ℝ) ^ m) ≤ exp 128) :
    rhoSum dens_t265 (mkBlocksAux_t265 z b rm 0 m) ≤
      2 * exp 5 / ((2 * b).factorial : ℝ) +
      exp 24 * (20 : ℝ) ^ (2 * rm + 1) / ((2 * rm + 1).factorial : ℝ) := by
  have h1 := mkBlocksAux_rhoSum_le_t265 hz b rm 0 m hrm (by simpa using hlo) (by simpa using hbot)
  have h2 : ∑ i ∈ range m, exp 5 / ((2 * (b + 0 + i) + 1).factorial : ℝ) ≤
      2 * exp 5 / ((2 * b).factorial : ℝ) := by
    calc ∑ i ∈ range m, exp 5 / ((2 * (b + 0 + i) + 1).factorial : ℝ)
        ≤ ∑ i ∈ range m, exp 5 / (((2 * b).factorial : ℝ) * (2 : ℝ) ^ i) := by
          apply sum_le_sum
          intro i _
          have hf := factorial_ge_mul_two_pow_t265 b i
          rw [add_zero]
          exact div_le_div_of_nonneg_left (exp_pos 5).le (by positivity) hf
      _ = (exp 5 / ((2 * b).factorial : ℝ)) * ∑ i ∈ range m, (1 : ℝ) / (2 : ℝ) ^ i := by
          rw [mul_sum]
          apply sum_congr rfl
          intro i _
          ring
      _ ≤ (exp 5 / ((2 * b).factorial : ℝ)) * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_two_pow_le_t265 m) (by positivity)
      _ = 2 * exp 5 / ((2 * b).factorial : ℝ) := by ring
  linarith

/-- Product upper bound `∏_{p < z} (1 - 1/p) ≤ 1 / log z` for `z ≥ 3` (via `harmonic_mul_prod_le`). -/
theorem prod_one_sub_le_inv_log_t265 {z : ℝ} (hz : exp 2 ≤ z) :
    ∏ p ∈ (Ico 0 ⌈z⌉₊).filter Nat.Prime, (1 - dens_t265 p) ≤ 2 / log z := by
  have hz3 : (3 : ℝ) ≤ z := by
    have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num) 3
    norm_num [Finset.sum_range_succ] at this
    linarith
  set N : ℕ := ⌈z⌉₊ - 1
  have hN2 : 2 ≤ N := by
    have : 3 ≤ ⌈z⌉₊ := Nat.cast_le.mp (le_trans (by norm_num; linarith) (Nat.le_ceil _))
    omega
  have hN_ge : z - 1 ≤ (N : ℝ) := by
    have hc : z ≤ (⌈z⌉₊ : ℝ) := Nat.le_ceil z
    have h1 : 1 ≤ ⌈z⌉₊ := by omega
    simp only [N, Nat.cast_sub h1, Nat.cast_one]
    linarith
  have hN_ge_half : z / 2 ≤ (N : ℝ) := by linarith
  have hset : (Ico 0 ⌈z⌉₊).filter Nat.Prime = Nat.primesLE N := by
    ext p
    simp only [mem_filter, mem_Ico, Nat.mem_primesLE]
    have h1 : 1 ≤ ⌈z⌉₊ := by omega
    constructor
    · rintro ⟨⟨_, hp⟩, hpr⟩; exact ⟨by omega, hpr⟩
    · rintro ⟨hp, hpr⟩; exact ⟨⟨Nat.zero_le _, by omega⟩, hpr⟩
  rw [hset]
  have hcongr : ∏ p ∈ Nat.primesLE N, (1 - dens_t265 p) =
      ∏ p ∈ Nat.primesLE N, (1 - (1 : ℝ) / p) := by
    apply prod_congr rfl
    intro p hp
    simp [dens_t265, (Nat.mem_primesLE.mp hp).2]
  rw [hcongr]
  have hup := mertens_prod_upper (x := (N : ℝ)) (by exact_mod_cast hN2)
  rw [Nat.floor_natCast] at hup
  have hlogN : log z / 2 ≤ log (N : ℝ) := by
    have hlz : 2 ≤ log z := by
      calc (2 : ℝ) = log (exp 2) := (Real.log_exp 2).symm
        _ ≤ log z := Real.log_le_log (exp_pos 2) hz
    have hl2 : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have h1 : log z - log 2 ≤ log (N : ℝ) := by
      calc log z - log 2 = log (z / 2) := (Real.log_div (by linarith) (by norm_num)).symm
        _ ≤ log (N : ℝ) := Real.log_le_log (by linarith) hN_ge_half
    linarith
  have hlogz_pos : 0 < log z := Real.log_pos (by linarith)
  have hlogN_pos : 0 < log (N : ℝ) := by linarith
  calc ∏ p ∈ Nat.primesLE N, (1 - (1 : ℝ) / p)
      ≤ 1 / log (N : ℝ) := hup
    _ ≤ 1 / (log z / 2) := one_div_le_one_div_of_le (by positivity) hlogN
    _ = 2 / log z := by ring

/-- Weak Fundamental Lemma of the Combinatorial Sieve for rough integers in `(0, x]`:
for every `ε > 0` there exist `U₀ ≥ 2` and `Z₀ > 2` such that for all `x, z` with
`z ≥ Z₀` and `log x / log z ≥ U₀`,
`|Φ(x, z) - x * ∏_{p < z} (1 - 1/p)| ≤ ε * (x / log z)`. -/
theorem fundamental_lemma_rough_t265 :
    ∀ ε : ℝ, 0 < ε → ∃ U₀ Z₀ : ℝ, 2 ≤ U₀ ∧ 2 < Z₀ ∧
      ∀ x z : ℝ, 1 < x → Z₀ ≤ z → U₀ ≤ log x / log z →
        |((Sieve565.sieved (Ioc 0 ⌊x⌋₊) 1 z).card : ℝ) -
            x * ∏ p ∈ (Ico 0 ⌈z⌉₊).filter Nat.Prime, (1 - (1 : ℝ) / p)| ≤
          ε * (x / log z) := by
  intro ε hε
  set δ : ℝ := min (ε / 20) (1 / 10) with hδ_def
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le10 : δ ≤ 1 / 10 := min_le_right _ _
  have hδ_le_eps : 10 * δ ≤ ε / 2 := by
    have : δ ≤ ε / 20 := min_le_left _ _
    linarith
  -- Choose b : ℕ so that 2 * exp 5 / (2*b)! ≤ δ / 2
  have hb_ex : ∃ b : ℕ, 2 * exp 5 / ((2 * b).factorial : ℝ) ≤ δ / 2 := by
    have hlim : Tendsto (fun n : ℕ => (2 * exp 5) / ((n.factorial : ℕ) : ℝ)) atTop (𝓝 0) := by
      have h1 := (FloorSemiring.tendsto_pow_div_factorial_atTop (1 : ℝ)).const_mul (2 * exp 5)
      rw [mul_zero] at h1
      refine h1.congr (fun n => ?_)
      simp [div_eq_mul_inv]
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 (δ / 2) (by positivity))
    refine ⟨N, ?_⟩
    have hle : N ≤ 2 * N := by omega
    have h1 : (2 * exp 5) / ((2 * N).factorial : ℝ) ≤ (2 * exp 5) / (N.factorial : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast Nat.factorial_le hle)
    exact h1.trans (hN N le_rfl).le
  obtain ⟨b, hb⟩ := hb_ex
  -- Choose rm ≥ 10 so that exp 24 * 20^(2*rm+1) / (2*rm+1)! ≤ δ / 2
  have hrm_ex : ∃ rm : ℕ, 10 ≤ rm ∧
      exp 24 * (20 : ℝ) ^ (2 * rm + 1) / ((2 * rm + 1).factorial : ℝ) ≤ δ / 2 := by
    have hlim : Tendsto (fun n : ℕ => exp 24 * ((20 : ℝ) ^ n / (n.factorial : ℝ))) atTop (𝓝 0) := by
      simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (20 : ℝ)).const_mul (exp 24)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 (δ / 2) (by positivity))
    refine ⟨max N 10, le_max_right _ _, ?_⟩
    have hge : N ≤ 2 * max N 10 + 1 := by omega
    have h := (hN (2 * max N 10 + 1) hge).le
    simpa [mul_div_assoc] using h
  obtain ⟨rm, hrm10, hrm⟩ := hrm_ex
  -- Choose U₀ = 4 * b + 8
  set U₀ : ℝ := (4 * b + 8 : ℝ)
  have hU₀ : 2 ≤ U₀ := by
    have : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    linarith
  -- Constant Crem := 3 * (exp 128) ^ (2 * rm + 1)
  set Crem : ℝ := 3 * (exp 128) ^ (2 * rm + 1)
  have hCrem_pos : 0 < Crem := by positivity
  -- Choose Z₀ ≥ exp 256 so that for all z ≥ Z₀: Crem * (log z)^3 / z^2 ≤ ε / 2
  have hlim_rem : Tendsto (fun z : ℝ => Crem * (log z) ^ 3 / z ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun z : ℝ => (log z) ^ 3 / z ^ 2) atTop (𝓝 0) := by
      have hpow := isLittleO_log_rpow_rpow_atTop ((3 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < ((2 : ℕ) : ℝ))
      have h2 := hpow.tendsto_div_nhds_zero
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with z _
      rw [Real.rpow_natCast, Real.rpow_natCast]
    have h2 := h1.const_mul Crem
    simpa [mul_div_assoc] using h2
  obtain ⟨Z1, hZ1⟩ := eventually_atTop.mp ((tendsto_order.mp hlim_rem).2 (ε / 2) (by positivity))
  set Z₀ : ℝ := max (exp 256) Z1
  have hZ₀_gt2 : 2 < Z₀ := by
    have : (2 : ℝ) < exp 256 := by linarith [Real.add_one_le_exp (256 : ℝ)]
    exact lt_of_lt_of_le this (le_max_left _ _)
  refine ⟨U₀, Z₀, hU₀, hZ₀_gt2, ?_⟩
  intro x z hx1 hz hu
  have hx0 : 0 < x := by linarith
  have hz_exp : exp 256 ≤ z := le_trans (le_max_left _ _) hz
  have hz1 : 1 ≤ z := le_trans (Real.one_le_exp (by norm_num)) hz_exp
  have hz_gt1 : 1 < z := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (256 : ℝ)]) hz_exp
  have hlogz_pos : 0 < log z := Real.log_pos hz_gt1
  have hlogz_ge256 : 256 ≤ log z := by
    calc (256 : ℝ) = log (exp 256) := (Real.log_exp 256).symm
      _ ≤ log z := Real.log_le_log (exp_pos 256) hz_exp
  have hx_ge : z ^ U₀ ≤ x := by
    rw [← Real.log_le_log_iff (by positivity) hx0, Real.log_rpow (by linarith)]
    exact (le_div_iff₀ hlogz_pos).mp hu
  -- Define m := Nat.clog 2 ⌈log z / 128⌉₊
  set q : ℕ := ⌈log z / 128⌉₊
  have hq2 : 2 ≤ q := Nat.cast_le.mp (le_trans (by norm_num; linarith) (Nat.le_ceil _))
  set m : ℕ := Nat.clog 2 q
  have hm1 : 1 ≤ m := by
    have : 0 < m := Nat.clog_pos (by norm_num) (by omega)
    omega
  have h2m_ge : log z / 128 ≤ (2 : ℝ) ^ m := by
    have h1 : q ≤ 2 ^ m := Nat.le_pow_clog (by norm_num) q
    have h2 : log z / 128 ≤ (q : ℝ) := Nat.le_ceil _
    exact h2.trans (by exact_mod_cast h1)
  have h2m_lt : (2 : ℝ) ^ m < log z / 40 := by
    have h1 : 2 ^ (m - 1) < q := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
    have h2 : (q : ℝ) < log z / 128 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3 : (2 : ℝ) ^ (m - 1) < (q : ℝ) := by exact_mod_cast h1
    have h4 : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
    linarith
  have hlo : 40 ≤ log z / (2 : ℝ) ^ m := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hbot : z ^ (1 / (2 : ℝ) ^ m) ≤ exp 128 := by
    rw [← Real.log_le_log_iff (by positivity) (exp_pos 128), Real.log_exp, Real.log_rpow (by linarith)]
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  -- Construct blocks Bs
  set Bs : List Block := mkBlocksAux_t265 z b rm 0 m
  have hG : Good Bs := mkBlocksAux_good_t265 hz1 b rm 0 m
  have huniv : univB Bs = (Ico 0 ⌈z⌉₊).filter Nat.Prime := by
    have := mkBlocksAux_univB_t265 hz1 b rm 0 m
    simpa [cut_t265] using this
  have hlen : Bs.length = m + 1 := mkBlocksAux_length_t265 z b rm 0 m
  have hrho : rhoSum dens_t265 Bs ≤ δ := by
    have := mkBlocksAux_rhoSum_zero_le_t265 hz_exp b rm m hrm10 hlo hbot
    linarith
  have hrho10 : rhoSum dens_t265 Bs ≤ 1 / 10 := hrho.trans hδ_le10
  have hrho0 : 0 ≤ rhoSum dens_t265 Bs :=
    rhoSum_nonneg dens_t265 dens_nonneg_t265 (fun p => (dens_lt_one_t265 p).le) Bs
  -- Apply lower and upper block sieve
  have hLow := blocks_main_rel (Ioc 0 ⌊x⌋₊) Bs hG dens_t265 dens_nonneg_t265 dens_lt_one_t265 x hx0.le hrho10
  have hUpp := blocks_main_rel_upper_t265 (Ioc 0 ⌊x⌋₊) Bs hG dens_t265 dens_nonneg_t265 dens_lt_one_t265 x hx0.le hrho10
  have ⟨hremL, hremU⟩ := rem_sum_le_lev_t265 hx0.le Bs hG
  -- Bound 3^(m+1) * lev Bs
  have h3pow : (3 : ℝ) ^ Bs.length ≤ 3 * (log z) ^ 2 := by
    rw [hlen, pow_succ]
    have h34 : (3 : ℝ) ^ m ≤ ((2 : ℝ) ^ m) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num : (3 : ℝ) ≤ 2 ^ 2) m
    have h2l : (2 : ℝ) ^ m ≤ log z := by linarith
    have hsq : ((2 : ℝ) ^ m) ^ 2 ≤ (log z) ^ 2 := pow_le_pow_left₀ (by positivity) h2l 2
    linarith
  have hlev : (lev Bs : ℝ) ≤ z ^ (4 * b + 6 : ℝ) * (exp 128) ^ (2 * rm + 1) := by
    have h1 := mkBlocksAux_lev_le_t265 hz1 b rm 0 m (by simpa using hbot)
    have h2 : ∑ i ∈ range m, ((2 * (b + 0 + i) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (0 + i) ≤ (4 * b + 6 : ℝ) := by
      simpa using exponent_sum_le_t265 b m
    have h3 : z ^ (∑ i ∈ range m, ((2 * (b + 0 + i) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (0 + i)) ≤
        z ^ (4 * b + 6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hz1 h2
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  have hrem_tot : (3 : ℝ) ^ Bs.length * (lev Bs : ℝ) ≤ (ε / 2) * (x / log z) := by
    have hz_rem := (hZ1 z (le_trans (le_max_right _ _) hz)).le
    have hprod_le : (3 : ℝ) ^ Bs.length * (lev Bs : ℝ) ≤
        Crem * (log z) ^ 2 * z ^ (4 * b + 6 : ℝ) := by
      calc (3 : ℝ) ^ Bs.length * (lev Bs : ℝ)
          ≤ (3 * (log z) ^ 2) * (z ^ (4 * b + 6 : ℝ) * (exp 128) ^ (2 * rm + 1)) :=
            mul_le_mul h3pow hlev (by positivity) (by positivity)
        _ = Crem * (log z) ^ 2 * z ^ (4 * b + 6 : ℝ) := by simp [Crem]; ring
    have hz_split : z ^ (4 * b + 6 : ℝ) * z ^ (2 : ℝ) = z ^ U₀ := by
      rw [← Real.rpow_add (by linarith)]
      congr 1; simp [U₀]; ring
    have hz_sq : z ^ (4 * b + 6 : ℝ) ≤ x / z ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      rw [← Real.rpow_natCast z 2]
      calc z ^ (4 * b + 6 : ℝ) * z ^ (2 : ℝ) = z ^ U₀ := hz_split
        _ ≤ x := hx_ge
    calc (3 : ℝ) ^ Bs.length * (lev Bs : ℝ)
        ≤ Crem * (log z) ^ 2 * (x / z ^ 2) :=
          hprod_le.trans (mul_le_mul_of_nonneg_left hz_sq (by positivity))
      _ = (Crem * (log z) ^ 3 / z ^ 2) * (x / log z) := by field_simp
      _ ≤ (ε / 2) * (x / log z) :=
          mul_le_mul_of_nonneg_right hz_rem (by positivity)
  have hlev_le : (lev Bs : ℝ) ≤ (3 : ℝ) ^ Bs.length * (lev Bs : ℝ) := by
    have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ Bs.length := one_le_pow₀ (by norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) (lev Bs)]
  -- Bound main error: x * V * (5 * rhoSum) ≤ (ε / 2) * (x / log z)
  have hV_le : ∏ p ∈ univB Bs, (1 - dens_t265 p) ≤ 2 / log z := by
    rw [huniv]
    exact prod_one_sub_le_inv_log_t265 (le_trans (Real.exp_le_exp.mpr (by norm_num)) hz_exp)
  have hV_nn : 0 ≤ ∏ p ∈ univB Bs, (1 - dens_t265 p) :=
    prod_nonneg (fun p _ => by linarith [dens_lt_one_t265 p])
  have hmain_err : x * (∏ p ∈ univB Bs, (1 - dens_t265 p)) * (5 * rhoSum dens_t265 Bs) ≤
      (ε / 2) * (x / log z) := by
    calc x * (∏ p ∈ univB Bs, (1 - dens_t265 p)) * (5 * rhoSum dens_t265 Bs)
        ≤ x * (2 / log z) * (5 * δ) := by
          have h1 : x * (∏ p ∈ univB Bs, (1 - dens_t265 p)) ≤ x * (2 / log z) :=
            mul_le_mul_of_nonneg_left hV_le hx0.le
          exact mul_le_mul h1 (by linarith) (by positivity) (by positivity)
      _ = (10 * δ) * (x / log z) := by ring
      _ ≤ (ε / 2) * (x / log z) := mul_le_mul_of_nonneg_right hδ_le_eps (by positivity)
  -- Identify sieved and V
  rw [sieved_eq_sifted_t265, ← huniv]
  have hV_eq : ∏ p ∈ univB Bs, (1 - (1 : ℝ) / p) =
      ∏ p ∈ univB Bs, (1 - dens_t265 p) := by
    apply prod_congr rfl
    intro p hp
    simp [dens_t265, univB_prime Bs hG p hp]
  rw [hV_eq, abs_le]
  have h3L : (3 : ℝ) ^ Bs.length *
      ∑ S ∈ (univB Bs).powerset.filter (fun S => cL Bs S ≠ 0),
        |rem (Ioc 0 ⌊x⌋₊) dens_t265 x S| ≤ (3 : ℝ) ^ Bs.length * (lev Bs : ℝ) :=
    mul_le_mul_of_nonneg_left hremL (by positivity)
  constructor <;> nlinarith

end
end LeanLab.Languasco2004.Rough588aSieve_t265

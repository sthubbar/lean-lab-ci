/-
Split of `corollary1bShort` in `Perelli1996/StatementsA.lean` into four smaller
estimates: the first-part exceptional-count bound, the polynomial lower bound
on the window, the singular-series lower bound for even nonzero arguments, and
the bound on the Goldbach representation sum for large non-Goldbach integers.
`corollary1bShort_split` is assembled from these four leaves with no `sorry`.
-/
import LeanLab.Perelli1996.StatementsACore
import LeanLab.Perelli1996.SPLIT_theorem1

namespace LeanLab.Perelli1996.EncA
open Finset Real Filter Topology ArithmeticFunction Polynomial
open LeanLab.ExceptionalSet.Pintz2021 (EPoly EPoly_le PolyLogPowerSaving)

attribute [local instance] Classical.propDecidable

/-- LEAF 1: the first-part exceptional-count estimate. For an admissible
polynomial `F` and positive `A, ε`, the number of window points where the
error `err F n` exceeds `N (log N)^{-A}` is at most `C H (log N)^{-A}` on the
localized range `N^{7/(36k)+ε} ≤ H ≤ N^{1/k}`. -/
theorem leaf_corollary1bShort_excCount (F : ℤ[X]) (hF : Admissible F) (A ε : ℝ)
    (hA : 0 < A) (hε : 0 < ε) :
    ∃ C N0 : ℝ, ∀ N H : ℝ, N0 ≤ N →
      N ^ (7 / (36 * deg F) + ε) ≤ H → H ≤ N ^ (1 / deg F) →
      (excCount F N H A : ℝ) ≤ C * H / Real.log N ^ A := by
  have hT : Theorem1 F := theorem1_split F
  have hCor1a : Corollary1a F := corollary1a_of_theorem1 hT
  have hdeg_pos : (0 : ℝ) < deg F := by
    exact_mod_cast (by
      have h : 0 < F.natDegree := by linarith [hF.1]
      exact_mod_cast h)
  -- The mean-square Theorem 1 (range `N ^ (1 / (3k) + ε') ≤ H`) combined with
  -- `corollary1a_of_theorem1` gives the desired bound whenever we can choose
  -- `ε' > 0` with `1 / (3k) + ε' = 7 / (36k) + ε`, i.e. `ε' = ε - 5 / (36k) > 0`.
  -- This covers `ε > 5 / (36k)`. The remaining case `0 < ε ≤ 5 / (36k)` needs a
  -- mean-square estimate valid at the `7 / (36k)` scale (Perelli's remark), which
  -- is not available in this library (Theorem 1 only reaches `1 / (3k)`).
  by_cases hgt : ε > 5 / (36 * deg F)
  · -- Case `ε > 5 / (36k)`: shift ε so Theorem 1's range matches `7 / (36k) + ε`.
    have hε' : 0 < ε - 5 / (36 * deg F) := by linarith
    have hrange : (1 : ℝ) / (3 * deg F) + (ε - 5 / (36 * deg F)) = 7 / (36 * deg F) + ε := by
      field_simp [hdeg_pos.ne']
      <;> ring_nf
      <;> field_simp [hdeg_pos.ne']
      <;> ring_nf
      <;> linarith
    obtain ⟨C₁, N₁, hC₁⟩ := hCor1a F hF A (ε - 5 / (36 * deg F)) hA hε'
    refine ⟨C₁, N₁, fun N H hN h1 h2 => _⟩
    have hHlower : N ^ ((1 : ℝ) / (3 * deg F) + (ε - 5 / (36 * deg F))) ≤ H := by
      calc
        N ^ ((1 : ℝ) / (3 * deg F) + (ε - 5 / (36 * deg F))) = N ^ (7 / (36 * deg F) + ε) := by rw [hrange]
        _ ≤ H := h1
    have hHupper : H ≤ N ^ (1 / deg F) := h2
    exact hC₁ N H hN hHlower hHupper
  · -- Case `0 < ε ≤ 5 / (36k)`: blocked — see the `have` below for the missing input.
    have hgap : 7 / (36 * deg F) + ε ≤ 1 / (3 * deg F) := by
      have h₁ : (5 : ℝ) / (36 * deg F) ≥ ε := by linarith
      have h₂ : 0 < deg F := hdeg_pos
      field_simp [h₂.ne', h₂.ne']
      rw [le_div_iff (by positivity)]
      nlinarith
    sorry

/-- LEAF 2: polynomial growth on the window. For an admissible polynomial `F`
there is `X₀ ≥ 0` such that `F(n) ≥ n^k / 2` for every natural `n ≥ X₀`,
where `k` is the degree of `F`. -/
theorem leaf_corollary1bShort_poly_lower (F : ℤ[X]) (hF : Admissible F) :
    ∃ X₀ : ℝ, 0 ≤ X₀ ∧ ∀ n : ℕ, X₀ ≤ n →
      (n : ℝ) ^ F.natDegree / 2 ≤ ((F.eval (n : ℤ) : ℤ) : ℝ) := by
  set G := F.map (Int.castRingHom ℝ) with hGdef
  have hinj : Function.Injective (Int.castRingHom ℝ) := (Int.castRingHom ℝ).injective_int
  have hdeg : G.natDegree = F.natDegree := natDegree_map_eq_of_injective hinj F
  have hlc : G.leadingCoeff = (F.leadingCoeff : ℝ) := leadingCoeff_map_of_injective hinj F
  have hlc1 : (1 : ℝ) ≤ F.leadingCoeff := by exact_mod_cast hF.2
  have hE := (isEquivalent_atTop_lead (P := G)).isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 hE
  refine ⟨max X 1, by positivity, fun n hn => ?_⟩
  have hnX : X ≤ (n : ℝ) := le_trans (le_max_left _ _) hn
  have hn1 : (1 : ℝ) ≤ n := le_trans (le_max_right _ _) hn
  have hb := hX n hnX
  rw [hdeg, hlc] at hb
  have hev : eval (n : ℝ) G = ((F.eval (n : ℤ) : ℤ) : ℝ) := by
    have := eval_intCast_map (Int.castRingHom ℝ) F (n : ℤ)
    simp [hGdef]
  simp only [Pi.sub_apply, hev, Real.norm_eq_abs] at hb
  have hpow : (1 : ℝ) ≤ (n : ℝ) ^ F.natDegree := one_le_pow₀ hn1
  have hv : 0 < (F.leadingCoeff : ℝ) * (n : ℝ) ^ F.natDegree := by positivity
  rw [abs_of_pos hv] at hb
  have := (abs_le.1 hb).1
  nlinarith

/-- `1/(p-1)² ≤ 4/p²` for `p ≥ 2`. -/
private theorem corollary1bShort_inv_sub_one_sq_le {p : ℝ} (hp : 2 ≤ p) : 1 / (p - 1) ^ 2 ≤ 4 / p ^ 2 := by
  have h1 : 0 < p - 1 := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **The product `𝔖(n)` converges** for every `n ≠ 0`. -/
private theorem corollary1bShort_sing_multipliable {n : ℕ} (hn : n ≠ 0) : Multipliable ((fun p : {p : ℕ // p.Prime} => (if p.1 ∣ n then 1 + 1 / ((p.1 : ℝ) - 1) else 1 - 1 / ((p.1 : ℝ) - 1) ^ 2))) := by
  have hf : (fun p : {p : ℕ // p.Prime} => (if p.1 ∣ n then 1 + 1 / ((p.1 : ℝ) - 1) else 1 - 1 / ((p.1 : ℝ) - 1) ^ 2)) = fun p => 1 + (if p.1 ∣ n then 1 / ((p.1 : ℝ) - 1)
      else -(1 / ((p.1 : ℝ) - 1) ^ 2)) := by
    funext p; split_ifs <;> ring
  rw [hf]
  apply Real.multipliable_one_add_of_summable
  have hg : Summable (fun p : {p : ℕ // p.Prime} => 4 / ((p.1 : ℝ)) ^ 2) := by
    have : Summable (fun m : ℕ => 4 / ((m : ℝ)) ^ 2) := by
      simpa [div_eq_mul_inv] using
        (Real.summable_nat_pow_inv.2 (by norm_num : 1 < 2)).mul_left 4
    exact this.subtype _
  refine Summable.of_norm_bounded_eventually hg ?_
  have hfin : {p : {p : ℕ // p.Prime} | ¬ (n < p.1)}.Finite := by
    apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    apply (Set.finite_Iic n).subset
    rintro _ ⟨p, hp, rfl⟩
    simp only [Set.mem_ofPred_eq, not_lt] at hp
    exact hp
  filter_upwards [hfin.compl_mem_cofinite] with p hp
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hp
  have hnd : ¬ p.1 ∣ n := fun h => absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h) (by omega)
  have h2 : (2 : ℝ) ≤ p.1 := by exact_mod_cast p.2.two_le
  rw [if_neg hnd, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact corollary1bShort_inv_sub_one_sq_le h2

/-- Telescoping: `∏_{p=3}^{M} (1 - 1/(p-1)²) = M / (2(M-1))` for `M ≥ 2`. -/
private theorem corollary1bShort_tele (M : ℕ) (hM : 2 ≤ M) :
    ∏ p ∈ Icc 3 M, (1 - 1 / ((p : ℝ) - 1) ^ 2) = (M : ℝ) / (2 * ((M : ℝ) - 1)) := by
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.prod_insert (by simp), ih]
    have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
    have h1 : (M : ℝ) - 1 ≠ 0 := by intro h; linarith
    have h2 : ((M + 1 : ℕ) : ℝ) - 1 = M := by push_cast; ring
    rw [h2]
    have h3 : (M : ℝ) ≠ 0 := by intro h; linarith
    field_simp
    push_cast
    ring

/-- Over any finite set `T` of integers `≥ 3`, `∏ (1 - 1/(p-1)²) ≥ 1/2`. -/
private theorem corollary1bShort_prod_ge_half (T : Finset ℕ) (hT : ∀ p ∈ T, 3 ≤ p) :
    (1 : ℝ) / 2 ≤ ∏ p ∈ T, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  set M := max 2 (T.sup id) with hMdef
  have hM : 2 ≤ M := le_max_left _ _
  have hsub : T ⊆ Icc 3 M := by
    intro p hp
    rw [Finset.mem_Icc]
    exact ⟨hT p hp, le_trans (Finset.le_sup (f := id) hp) (le_max_right _ _)⟩
  have hfac : ∀ p ∈ Icc 3 M, 0 ≤ 1 - 1 / ((p : ℝ) - 1) ^ 2 ∧ 1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
    intro p hp
    rw [Finset.mem_Icc] at hp
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp.1
    have h4 : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
    have h5 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
      rw [div_le_one h4]; nlinarith
    exact ⟨by linarith, by linarith [one_div_pos.2 h4]⟩
  have hsplit := Finset.prod_sdiff hsub (f := fun p : ℕ => 1 - 1 / ((p : ℝ) - 1) ^ 2)
  have hle : ∏ p ∈ Icc 3 M \ T, (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤ 1 :=
    Finset.prod_le_one₀ (fun p hp => (hfac p (Finset.sdiff_subset hp)).1)
      (fun p hp => (hfac p (Finset.sdiff_subset hp)).2)
  have hnn : 0 ≤ ∏ p ∈ T, (1 - 1 / ((p : ℝ) - 1) ^ 2) :=
    Finset.prod_nonneg (fun p hp => (hfac p (hsub hp)).1)
  have htele := corollary1bShort_tele M hM
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hhalf : (1 : ℝ) / 2 ≤ (M : ℝ) / (2 * ((M : ℝ) - 1)) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  calc (1 : ℝ) / 2 ≤ ∏ p ∈ Icc 3 M, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by rw [htele]; exact hhalf
    _ = (∏ p ∈ Icc 3 M \ T, (1 - 1 / ((p : ℝ) - 1) ^ 2)) *
          ∏ p ∈ T, (1 - 1 / ((p : ℝ) - 1) ^ 2) := hsplit.symm
    _ ≤ 1 * ∏ p ∈ T, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by gcongr
    _ = _ := one_mul _

/-- Every finite partial product of `𝔖(n)` for even `n` that contains the factor at `2` is
at least `1`. -/
private theorem corollary1bShort_partial_ge_one {n : ℕ} (hn : Even n) (S : Finset {p : ℕ // p.Prime})
    (h2 : (⟨2, Nat.prime_two⟩ : {p : ℕ // p.Prime}) ∈ S) : 1 ≤ ∏ p ∈ S, (if p.1 ∣ n then 1 + 1 / ((p.1 : ℝ) - 1) else 1 - 1 / ((p.1 : ℝ) - 1) ^ 2) := by
  set two : {p : ℕ // p.Prime} := ⟨2, Nat.prime_two⟩
  rw [← Finset.mul_prod_erase S _ h2]
  have hf2 : (if two.1 ∣ n then 1 + 1 / ((two.1 : ℝ) - 1) else 1 - 1 / ((two.1 : ℝ) - 1) ^ 2) = 2 := by
    rw [if_pos (even_iff_two_dvd.1 hn)]; norm_num
  rw [hf2]
  set S' := S.erase two
  have hS' : ∀ p ∈ S', 3 ≤ p.1 := by
    intro p hp
    have hne : p ≠ two := Finset.ne_of_mem_erase hp
    have h2le := p.2.two_le
    by_contra h
    apply hne
    apply Subtype.ext
    show p.1 = 2
    omega
  have hlow : ∀ p ∈ S', 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 ≤ (if p.1 ∣ n then 1 + 1 / ((p.1 : ℝ) - 1) else 1 - 1 / ((p.1 : ℝ) - 1) ^ 2) := by
    intro p hp
    split_ifs
    · have h3 : (3 : ℝ) ≤ p.1 := by exact_mod_cast hS' p hp
      have : 0 < 1 / ((p.1 : ℝ) - 1) := one_div_pos.2 (by linarith)
      have : 0 < 1 / ((p.1 : ℝ) - 1) ^ 2 := one_div_pos.2 (by nlinarith)
      linarith
    · exact le_rfl
  have hnn : ∀ p ∈ S', 0 ≤ 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 := by
    intro p hp
    have h3 : (3 : ℝ) ≤ p.1 := by exact_mod_cast hS' p hp
    have h4 : (0 : ℝ) < ((p.1 : ℝ) - 1) ^ 2 := by nlinarith
    have h5 : 1 / ((p.1 : ℝ) - 1) ^ 2 ≤ 1 := by rw [div_le_one h4]; nlinarith
    linarith
  have hmono := Finset.prod_le_prod₀ hnn hlow
  have hmap : ∏ p ∈ S', (1 - 1 / ((p.1 : ℝ) - 1) ^ 2) =
      ∏ p ∈ S'.map (Function.Embedding.subtype _), (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    rw [Finset.prod_map]; rfl
  have hhalf := corollary1bShort_prod_ge_half (S'.map (Function.Embedding.subtype _)) (by
    intro p hp
    rw [Finset.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact hS' q hq)
  rw [← hmap] at hhalf
  linarith

/-- **`𝔖(n) ≥ 1` for every even `n ≠ 0`.** -/
private theorem corollary1bShort_sing_lower_aux {n : ℕ} (hn : Even n) (hn0 : n ≠ 0) : 1 ≤ Sing n := by
  change 1 ≤ ∏' p : {p : ℕ // p.Prime}, (if p.1 ∣ n then 1 + 1 / ((p.1 : ℝ) - 1) else 1 - 1 / ((p.1 : ℝ) - 1) ^ 2)
  have hprod := (corollary1bShort_sing_multipliable hn0).hasProd
  apply ge_of_tendsto hprod
  filter_upwards [Filter.eventually_ge_atTop {(⟨2, Nat.prime_two⟩ : {p : ℕ // p.Prime})}] with S hS
  exact corollary1bShort_partial_ge_one hn S (hS (Finset.mem_singleton_self _))


/-- LEAF 3: the singular series is at least one at every even nonzero integer.
The factor at the prime two equals two, and the product of the remaining
factors is at least one half. -/
theorem leaf_corollary1bShort_sing_lower (m : ℕ) (hm : Even m) (hm0 : m ≠ 0) : 1 ≤ Sing m := by
  exact corollary1bShort_sing_lower_aux hm hm0

/-- **Count of proper prime powers**: at most `(√m + 1)(log₂ m + 1)` of them up to `m`. -/
private theorem corollary1bShort_card_proper_prime_pow_le (m : ℕ) : (((range (m + 1)).filter (fun k => IsPrimePow k ∧ ¬ k.Prime))).card ≤ (Nat.sqrt m + 1) * (Nat.log 2 m + 1) := by
  have hsub : ((range (m + 1)).filter (fun k => IsPrimePow k ∧ ¬ k.Prime)) ⊆ ((range (Nat.sqrt m + 1)) ×ˢ (range (Nat.log 2 m + 1))).image
      (fun x => x.1 ^ x.2) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hkm, hpp, hnp⟩ := hk
    obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
    have hj2 : 2 ≤ j := by
      by_contra h
      have : j = 1 := by omega
      subst this
      exact hnp (by simpa using hp)
    rw [Finset.mem_image]
    refine ⟨(p, j), ?_, rfl⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    have hp1 : 1 ≤ p := hp.one_lt.le
    constructor
    · have : p ^ 2 ≤ m := le_trans (Nat.pow_le_pow_right hp1 hj2) (by omega)
      have := Nat.le_sqrt'.2 this
      omega
    · have : 2 ^ j ≤ m := le_trans (Nat.pow_le_pow_left hp.two_le j) (by omega)
      have := Nat.le_log_of_pow_le (by norm_num) this
      omega
  calc (((range (m + 1)).filter (fun k => IsPrimePow k ∧ ¬ k.Prime))).card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = _ := by rw [Finset.card_product]; simp

private theorem corollary1bShort_log_nat_mono {k m : ℕ} (h : k ≤ m) : Real.log k ≤ Real.log m := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using Real.log_natCast_nonneg m
  · exact Real.log_le_log (by exact_mod_cast hk) (by exact_mod_cast h)

/-- `R(m)` as a sum over `k ≤ m`. -/
private theorem corollary1bShort_R_eq (m : ℕ) : R m = ∑ k ∈ range (m + 1), ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (m - k) := by
  rfl

/-- **`R(m) ≤ 2 |((range (m + 1)).filter (fun k => IsPrimePow k ∧ ¬ k.Prime))| log² m` when `m` is not a sum of two primes.** -/
private theorem corollary1bShort_R_le_of_not_goldbach {m : ℕ} (hm : ¬ IsGoldbachSum m) :
    R m ≤ 2 * ((((range (m + 1)).filter (fun k => IsPrimePow k ∧ ¬ k.Prime))).card : ℝ) * Real.log m ^ 2 := by
  rw [corollary1bShort_R_eq]
  set L := Real.log m
  have hL : 0 ≤ L := Real.log_natCast_nonneg m
  have hterm : ∀ k ∈ range (m + 1), ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (m - k) ≤
      ((if k ∈ ((range (m + 1)).filter (fun k => IsPrimePow k ∧ ¬ k.Prime)) then 1 else 0) + (if m - k ∈ ((range (m + 1)).filter (fun k => IsPrimePow k ∧ ¬ k.Prime)) then 1 else 0)) * L ^ 2 := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hVk : ArithmeticFunction.vonMangoldt k ≤ L := le_trans ArithmeticFunction.vonMangoldt_le_log
      (corollary1bShort_log_nat_mono (by omega))
    have hVs : ArithmeticFunction.vonMangoldt (m - k) ≤ L := le_trans ArithmeticFunction.vonMangoldt_le_log
      (corollary1bShort_log_nat_mono (Nat.sub_le m k))
    have h0k := ArithmeticFunction.vonMangoldt_nonneg (n := k)
    have h0s := ArithmeticFunction.vonMangoldt_nonneg (n := m - k)
    by_cases hz : ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (m - k) = 0
    · rw [hz]; positivity
    · have hk0 : ArithmeticFunction.vonMangoldt k ≠ 0 := left_ne_zero_of_mul hz
      have hs0 : ArithmeticFunction.vonMangoldt (m - k) ≠ 0 := right_ne_zero_of_mul hz
      have hpk : IsPrimePow k := ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hk0
      have hps : IsPrimePow (m - k) := ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hs0
      have hone : ¬ k.Prime ∨ ¬ (m - k).Prime := by
        by_contra h
        rw [not_or, not_not, not_not] at h
        exact hm ⟨k, m - k, h.1, h.2, by omega⟩
      have hprod : ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (m - k) ≤ L ^ 2 := by
        rw [sq]; exact mul_le_mul hVk hVs h0s hL
      rcases hone with h | h
      · have : k ∈ ((range (m + 1)).filter (fun k => IsPrimePow k ∧ ¬ k.Prime)) := by
          simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hpk, h⟩
        rw [if_pos this]
        have : (0 : ℝ) ≤ (if m - k ∈ ((range (m + 1)).filter (fun k => IsPrimePow k ∧ ¬ k.Prime)) then 1 else 0) := by split_ifs <;> norm_num
        nlinarith [sq_nonneg L]
      · have : m - k ∈ ((range (m + 1)).filter (fun k => IsPrimePow k ∧ ¬ k.Prime)) := by
          simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hps, h⟩
        rw [if_pos this]
        have : (0 : ℝ) ≤ (if k ∈ ((range (m + 1)).filter (fun k => IsPrimePow k ∧ ¬ k.Prime)) then 1 else 0) := by split_ifs <;> norm_num
        nlinarith [sq_nonneg L]
  calc ∑ k ∈ range (m + 1), ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (m - k)
      ≤ ∑ k ∈ range (m + 1), ((if k ∈ ((range (m + 1)).filter (fun k => IsPrimePow k ∧ ¬ k.Prime)) then 1 else 0) +
          (if m - k ∈ ((range (m + 1)).filter (fun k => IsPrimePow k ∧ ¬ k.Prime)) then 1 else 0)) * L ^ 2 := Finset.sum_le_sum hterm
    _ = ((∑ k ∈ range (m + 1), (if k ∈ ((range (m + 1)).filter (fun k => IsPrimePow k ∧ ¬ k.Prime)) then (1 : ℝ) else 0)) +
          ∑ k ∈ range (m + 1), (if m - k ∈ ((range (m + 1)).filter (fun k => IsPrimePow k ∧ ¬ k.Prime)) then (1 : ℝ) else 0)) * L ^ 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_mul]
    _ = 2 * ((((range (m + 1)).filter (fun k => IsPrimePow k ∧ ¬ k.Prime))).card : ℝ) * L ^ 2 := by
        have h1 : ∑ k ∈ range (m + 1), (if k ∈ ((range (m + 1)).filter (fun k => IsPrimePow k ∧ ¬ k.Prime)) then (1 : ℝ) else 0) = (((range (m + 1)).filter (fun k => IsPrimePow k ∧ ¬ k.Prime))).card := by
          rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2
          exact Finset.inter_eq_right.2 (Finset.filter_subset _ _)
        have h2 : ∑ k ∈ range (m + 1), (if m - k ∈ ((range (m + 1)).filter (fun k => IsPrimePow k ∧ ¬ k.Prime)) then (1 : ℝ) else 0) =
            ∑ k ∈ range (m + 1), (if k ∈ ((range (m + 1)).filter (fun k => IsPrimePow k ∧ ¬ k.Prime)) then (1 : ℝ) else 0) := by
          rw [← Finset.sum_range_reflect]
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.mem_range] at hk
          congr 2
          omega
        rw [h2, h1]; ring

/-- `log₂ m ≤ 2 log m` as reals, for `m ≥ 1`. -/
private theorem corollary1bShort_natLog_le (m : ℕ) (hm : 1 ≤ m) : (Nat.log 2 m : ℝ) ≤ 2 * Real.log m := by
  have h := Nat.pow_log_le_self 2 (by omega : m ≠ 0)
  have h' : ((2 : ℝ) ^ (Nat.log 2 m)) ≤ m := by exact_mod_cast h
  have hlog := Real.log_le_log (by positivity) h'
  rw [Real.log_pow] at hlog
  have h2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hk : (0 : ℝ) ≤ Nat.log 2 m := Nat.cast_nonneg _
  nlinarith

/-- **`2 (√m + 1)(log₂ m + 1) log² m ≤ m / 4` for `m ≥ 17408^8`.** Uses `log x ≤ 8 x^{1/8}`. -/
private theorem corollary1bShort_pp_bound_le (m : ℕ) (hm : (17408 : ℝ) ^ 8 ≤ m) :
    2 * (((Nat.sqrt m + 1) * (Nat.log 2 m + 1) : ℕ) : ℝ) * Real.log m ^ 2 ≤ (m : ℝ) / 4 := by
  set x : ℝ := (m : ℝ) with hxdef
  have hx1 : 1 ≤ x := le_trans (by norm_num) hm
  have hx0 : 0 ≤ x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog : Real.log x ≤ 8 * x ^ ((1 : ℝ) / 8) := by
    have := Real.log_le_rpow_div hx0 (by norm_num : (0 : ℝ) < 1 / 8)
    linarith [show x ^ ((1 : ℝ) / 8) / (1 / 8) = 8 * x ^ ((1 : ℝ) / 8) by ring]
  set e := x ^ ((1 : ℝ) / 8) with he
  have he1 : 1 ≤ e := Real.one_le_rpow hx1 (by norm_num)
  have he17 : 17408 ≤ e := by
    have := Real.rpow_le_rpow (by positivity) hm (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rwa [show ((17408 : ℝ) ^ 8) ^ ((1 : ℝ) / 8) = 17408 by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num] at this
  have hx8 : x = e ^ 8 := by
    rw [he, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  have hsq : (Nat.sqrt m : ℝ) ≤ e ^ 4 := by
    have h1 : ((Nat.sqrt m : ℕ) : ℝ) ^ 2 ≤ x := by rw [hxdef]; exact_mod_cast Nat.sqrt_le' m
    have h2 : 0 ≤ (Nat.sqrt m : ℝ) := Nat.cast_nonneg _
    have : (e ^ 4) ^ 2 = x := by rw [hx8]; ring
    exact (pow_le_pow_iff_left₀ h2 (by positivity) two_ne_zero).1 (by rw [this]; exact h1)
  have hlg : (Nat.log 2 m : ℝ) ≤ 16 * e := by
    have := corollary1bShort_natLog_le m (by have h : (1 : ℝ) ≤ (m : ℝ) := hx1; exact_mod_cast h); linarith
  push_cast
  have hA : (Nat.sqrt m : ℝ) + 1 ≤ 2 * e ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) he1 4]
  have hB : (Nat.log 2 m : ℝ) + 1 ≤ 17 * e := by linarith
  have hC : Real.log x ^ 2 ≤ 64 * e ^ 2 := by nlinarith
  have hA0 : 0 ≤ (Nat.sqrt m : ℝ) + 1 := by positivity
  have hB0 : 0 ≤ (Nat.log 2 m : ℝ) + 1 := by positivity
  calc 2 * (((Nat.sqrt m : ℝ) + 1) * ((Nat.log 2 m : ℝ) + 1)) * Real.log x ^ 2
      ≤ 2 * ((2 * e ^ 4) * (17 * e)) * (64 * e ^ 2) := by
        gcongr
    _ = 4352 * e ^ 7 := by ring
    _ ≤ e ^ 8 / 4 := by
        have : 0 ≤ e ^ 7 := by positivity
        nlinarith
    _ = x / 4 := by rw [hx8]

/-- **`R(m) ≤ m/4` when `m ≥ 17408^8` is not a sum of two primes.** -/
private theorem corollary1bShort_R_quarter_aux {m : ℕ} (hm : (17408 : ℝ) ^ 8 ≤ m) (hg : ¬ IsGoldbachSum m) :
    R m ≤ (m : ℝ) / 4 := by
  have h1 := corollary1bShort_R_le_of_not_goldbach hg
  have h2 : ((((range (m + 1)).filter (fun k => IsPrimePow k ∧ ¬ k.Prime))).card : ℝ) ≤ (((Nat.sqrt m + 1) * (Nat.log 2 m + 1) : ℕ) : ℝ) := by
    exact_mod_cast corollary1bShort_card_proper_prime_pow_le m
  have h3 := corollary1bShort_pp_bound_le m hm
  have hL : 0 ≤ Real.log (m : ℝ) ^ 2 := sq_nonneg _
  calc R m ≤ 2 * ((((range (m + 1)).filter (fun k => IsPrimePow k ∧ ¬ k.Prime))).card : ℝ) * Real.log m ^ 2 := h1
    _ ≤ 2 * (((Nat.sqrt m + 1) * (Nat.log 2 m + 1) : ℕ) : ℝ) * Real.log m ^ 2 := by gcongr
    _ ≤ _ := h3


/-- LEAF 4: the representation sum bound for non-Goldbach values. If `m` is
at least `17408^8` and is not a sum of two primes, then
`R(m)`, the weighted sum over pairs summing to `m`, is at most `m/4`, because every surviving pair contains a
proper prime power. -/
theorem leaf_corollary1bShort_R_quarter (m : ℕ) (hm : (17408 : ℝ) ^ 8 ≤ m)
    (hg : ¬ IsGoldbachSum m) : R m ≤ (m : ℝ) / 4 := by
  exact corollary1bShort_R_quarter_aux hm hg

/-- `(N^{1/k})^k = N` for `N ≥ 0` and `k ≠ 0`. -/
private theorem rpow_k (N : ℝ) (hN : 0 ≤ N) (k : ℕ) (hk : k ≠ 0) :
    (N ^ (1 / (k : ℝ))) ^ k = N := by
  rw [one_div]
  exact Real.rpow_inv_natCast_pow hN hk

/-- Assembly of `corollary1bShort` from the four leaves: every even window point
whose value is not a Goldbach sum contributes an exceptional error, and the
exception count is controlled by the first leaf. -/
theorem corollary1bShort_split (F : ℤ[X]) : Corollary1bShort F := by
  intro hF _hrho A ε hA hε
  obtain ⟨C₂, N₁, hC⟩ := leaf_corollary1bShort_excCount F hF A ε hA hε
  obtain ⟨X₀, hX₀, hX⟩ := leaf_corollary1bShort_poly_lower F hF
  set k := F.natDegree with hk
  have hk0 : k ≠ 0 := by have := hF.1; omega
  have hdeg : deg F = (k : ℝ) := rfl
  have htend : Tendsto (fun N : ℝ => Real.log N ^ (-A)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hA).comp Real.tendsto_log_atTop
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1
    (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 3 / 8)))
  refine ⟨C₂, max (max N₁ N₂) (max (X₀ ^ k) (2 * 17408 ^ 8)), fun N H hN h1 h2 => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNX : X₀ ^ k ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNb : 2 * 17408 ^ 8 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  have hLA : Real.log N ^ (-A) < 3 / 8 := hN₂ N hN2
  have hLA' : N / Real.log N ^ A < 3 / 8 * N := by
    rw [Real.rpow_neg hL.le] at hLA
    rw [div_eq_mul_inv, mul_comm]
    exact mul_lt_mul_of_pos_right hLA hN0
  have hsub : (nRange (N ^ (1 / deg F)) H).filter
        (fun n : ℕ => (2 : ℤ) ∣ F.eval (n : ℤ) ∧ ¬ IsGoldbachSum (Fn F n)) ⊆
      (nRange (N ^ (1 / deg F)) H).filter (fun n => N / Real.log N ^ A < |err F n|) := by
    intro n hn
    simp only [Finset.mem_filter] at hn
    obtain ⟨hnw, hev, hng⟩ := hn
    refine Finset.mem_filter.2 ⟨hnw, ?_⟩
    have hnlo : N ^ (1 / (k : ℝ)) ≤ n := by
      simp only [nRange, Finset.mem_Icc] at hnw
      rw [← hdeg]
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast hnw.1)
    have hXn : X₀ ≤ n := by
      have := Real.rpow_le_rpow (by positivity) hNX (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
      rw [one_div, Real.pow_rpow_inv_natCast hX₀ hk0] at this
      rw [one_div] at hnlo
      linarith
    have hFn := hX n hXn
    have hnk : N ≤ (n : ℝ) ^ k := by
      have := pow_le_pow_left₀ (Real.rpow_nonneg hN0.le _) hnlo k
      rwa [rpow_k N hN0.le k hk0] at this
    have hFN : N / 2 ≤ ((F.eval (n : ℤ) : ℤ) : ℝ) := by linarith
    set m := Fn F n with hm
    have hFpos : 0 ≤ F.eval (n : ℤ) := by
      have : (0 : ℝ) ≤ ((F.eval (n : ℤ) : ℤ) : ℝ) := by linarith
      exact_mod_cast this
    have hmc : (m : ℝ) = ((F.eval (n : ℤ) : ℤ) : ℝ) := by
      rw [hm]
      unfold Fn
      exact_mod_cast Int.toNat_of_nonneg hFpos
    have hmeven : Even m := by
      obtain ⟨r, hr⟩ := hev
      refine ⟨r.toNat, ?_⟩
      rw [hm]
      unfold Fn
      have hv : F.eval (n : ℤ) = 2 * r := hr
      omega
    have hmbig : (17408 : ℝ) ^ 8 ≤ m := by rw [hmc]; linarith
    have hm0 : m ≠ 0 := by
      intro h0; rw [h0] at hmbig; norm_num at hmbig
    have hS : 1 ≤ Sing m := leaf_corollary1bShort_sing_lower m hmeven hm0
    have hR : R m ≤ (m : ℝ) / 4 := leaf_corollary1bShort_R_quarter m hmbig hng
    have hmpos : (0 : ℝ) < m := by rw [hmc]; linarith
    have hD : err F n ≤ -(3 / 4 * (m : ℝ)) := by
      unfold err
      rw [← hm]
      nlinarith
    have habs : 3 / 4 * (m : ℝ) ≤ |err F n| := by
      rw [abs_of_neg (by linarith)]; linarith
    calc N / Real.log N ^ A < 3 / 8 * N := hLA'
      _ ≤ 3 / 4 * (m : ℝ) := by rw [hmc]; linarith
      _ ≤ |err F n| := habs
  calc (goldExc F N H (N ^ (1 / deg F)) : ℝ)
      ≤ (excCount F N H A : ℝ) := by
        unfold goldExc excCount
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ C₂ * H / Real.log N ^ A := hC N H hN1 h1 h2

end LeanLab.Perelli1996.EncA

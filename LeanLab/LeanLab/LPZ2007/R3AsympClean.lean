/-
P0045 Languasco, Pintz, Zaccagnini 2007, displays (15) to (24) with the factor 2c0 of F-0038.
Self-contained proof of `eq25_R3_asymp` avoiding the circular import through `Repaired`.
Assembles the existing proved arithmetic steps from `R3FromS3`, `D4Count`, `D4Asymptotic`,
`D4Tail`, `D4Product`, `D4Support`, `D4Recursion`, `D4SingleBound`, and `D4TailProof` in a
fresh namespace importing only `Elementary`, `Lemma61Port`, `Lemma62Port`, and `D4Limits`.

AI-written Lean code, Antigravity. Binary Goldbach is OPEN.
-/
import LeanLab.LPZ2007.Elementary
import LeanLab.LPZ2007.Lemma61Port
import LeanLab.LPZ2007.Lemma62Port
import LeanLab.LPZ2007.D4Limits

namespace LeanLab.LPZ2007.R3AsympClean

open Finset Filter Topology Real
open LeanLab.LPZ2007

noncomputable section

/-! ### Basic helpers -/

private theorem summable_inv_sub_one_sq : Summable (fun n : ℕ => 1 / ((n : ℝ) - 1) ^ 2) := by
  rw [← summable_nat_add_iff 2]
  have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine this.congr fun n => ?_
  push_cast; ring_nf

theorem twoC0_pos : 0 < twoC0 := by
  set f : Nat.Primes → ℝ := fun p => if (p : ℕ) = 2 then 1 else 1 - 1 / ((p : ℝ) - 1) ^ 2
    with hf
  have hpos : ∀ p, 0 < f p := by
    intro p
    simp only [hf]
    split_ifs with h2
    · norm_num
    · have h3 : (3 : ℝ) ≤ (p : ℕ) := by
        have := p.2.two_le
        exact_mod_cast (show 3 ≤ (p : ℕ) by omega)
      have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
      linarith
  have hsum : Summable (fun p : Nat.Primes => 1 / ((p : ℝ) - 1) ^ 2) :=
    summable_inv_sub_one_sq.subtype {p | p.Prime}
  have hs : Summable (fun p : Nat.Primes =>
      if (p : ℕ) = 2 then (0 : ℝ) else -(1 / ((p : ℝ) - 1) ^ 2)) := by
    refine Summable.of_norm_bounded hsum fun p => ?_
    split_ifs
    · simp only [norm_zero]; positivity
    · rw [norm_neg, Real.norm_of_nonneg (by positivity)]
  have hlog : Summable (fun p => Real.log (f p)) := by
    have := Real.summable_log_one_add_of_summable hs
    refine this.congr fun p => ?_
    simp only [hf]
    split_ifs <;> ring_nf
  have := Real.rexp_tsum_eq_tprod hpos hlog
  unfold twoC0
  rw [show (∏' p : Nat.Primes, (if (p : ℕ) = 2 then (1 : ℝ) else 1 - 1 / ((p : ℝ) - 1) ^ 2)) =
      ∏' p, f p from rfl, ← this]
  positivity

private theorem sing_nonneg (n : ℕ) : 0 ≤ sing n := by
  unfold sing
  refine tprod_nonneg fun p => ?_
  have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
  split_ifs
  · exact div_nonneg (by linarith) (by linarith)
  · have h1 : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by linarith)]; exact h1
    linarith

private theorem pow2sum_le {k M : ℕ} {ν : Fin k → ℕ} (hν : ν ∈ tuples k M) :
    pow2sum ν ≤ k * 2 ^ M := by
  unfold pow2sum
  simp only [tuples, Fintype.mem_piFinset, mem_Icc] at hν
  calc ∑ i, 2 ^ ν i ≤ ∑ _i : Fin k, 2 ^ M :=
        sum_le_sum fun i _ => Nat.pow_le_pow_right (by norm_num) (hν i).2
    _ = k * 2 ^ M := by simp

private theorem even_pow2sum {k M : ℕ} {ν : Fin k → ℕ} (hν : ν ∈ tuples k M) :
    Even (pow2sum ν) := by
  unfold pow2sum
  simp only [tuples, Fintype.mem_piFinset, mem_Icc] at hν
  exact Finset.even_sum _ fun i _ => (Nat.even_pow).2 ⟨even_two, by have := (hν i).1; omega⟩

private theorem pow2sum_cons {j : ℕ} (a : ℕ) (t : Fin j → ℕ) :
    pow2sum (Fin.cons a t : Fin (j + 1) → ℕ) = 2 ^ a + pow2sum t := by
  unfold pow2sum; rw [Fin.sum_univ_succ]; simp

private theorem sum_tuples_succ {β : Type*} [AddCommMonoid β] (j M : ℕ)
    (F : (Fin (j + 1) → ℕ) → β) :
    ∑ ν ∈ tuples (j + 1) M, F ν = ∑ t ∈ tuples j M, ∑ a ∈ Icc 1 M, F (Fin.cons a t) := by
  rw [← Finset.sum_product' (f := fun t a => F (Fin.cons a t))]
  refine Finset.sum_bij' (fun ν _ => (Fin.tail ν, ν 0)) (fun x _ => Fin.cons x.2 x.1)
    ?_ ?_ ?_ ?_ ?_
  · intro ν hν
    simp only [tuples, mem_product, Fintype.mem_piFinset] at hν ⊢
    exact ⟨fun i => hν i.succ, hν 0⟩
  · intro x hx
    simp only [tuples, mem_product, Fintype.mem_piFinset] at hx ⊢
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hx.2
    · simpa using hx.1 i
  · intro ν _; simp
  · intro x _; simp
  · intro ν _; simp

private theorem lt_two_rpow {y : ℝ} (hy : 0 ≤ y) : y < (2 : ℝ) ^ y := by
  have h1 : y < ⌊y⌋₊ + 1 := Nat.lt_floor_add_one y
  have h2 : ((⌊y⌋₊ + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (⌊y⌋₊ : ℕ) := by
    exact_mod_cast Nat.lt_two_pow_self
  have h3 : (2 : ℝ) ^ (⌊y⌋₊ : ℕ) ≤ (2 : ℝ) ^ y := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hy)
  push_cast at h2
  linarith

private theorem two_pow_floorLp_le {X : ℝ} (hX : 0 < X) (hL : 1 ≤ Lg X) :
    (2 : ℝ) ^ ⌊Lp X⌋₊ ≤ X / (2 : ℝ) ^ √(Lg X) := by
  have hsq : √(Lg X) ≤ Lg X := by
    calc √(Lg X) ≤ √(Lg X ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = Lg X := Real.sqrt_sq (by linarith)
  have hLp : 0 ≤ Lp X := by unfold Lp; linarith
  rw [← Real.rpow_natCast]
  calc (2 : ℝ) ^ (⌊Lp X⌋₊ : ℝ) ≤ (2 : ℝ) ^ Lp X :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hLp)
    _ = X / (2 : ℝ) ^ √(Lg X) := by
        unfold Lp; rw [Real.rpow_sub (by norm_num)]; unfold Lg
        rw [Real.rpow_logb (by norm_num) (by norm_num) hX]

private theorem pow2sum_small {k : ℕ} (hk : 1 ≤ k) {X : ℝ} (hX : 0 < X)
    (hL : 36 * (k : ℝ) ^ 2 ≤ Lg X) {ν : Fin k → ℕ} (hν : ν ∈ tuples k ⌊Lp X⌋₊) :
    (pow2sum ν : ℝ) ≤ X / 6 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL1 : 1 ≤ Lg X := by nlinarith
  have h6k : 6 * (k : ℝ) ≤ √(Lg X) := by
    rw [Real.le_sqrt (by positivity) (by linarith)]; nlinarith
  have h2 : 6 * (k : ℝ) < (2 : ℝ) ^ √(Lg X) :=
    lt_of_le_of_lt h6k (lt_two_rpow (Real.sqrt_nonneg _))
  have hpos : (0 : ℝ) < (2 : ℝ) ^ √(Lg X) := by positivity
  calc (pow2sum ν : ℝ) ≤ k * (2 : ℝ) ^ ⌊Lp X⌋₊ := by exact_mod_cast pow2sum_le hν
    _ ≤ k * (X / (2 : ℝ) ^ √(Lg X)) :=
        mul_le_mul_of_nonneg_left (two_pow_floorLp_le hX hL1) (by linarith)
    _ ≤ X / 6 := by
        rw [mul_div_assoc', div_le_div_iff₀ hpos (by norm_num)]
        nlinarith

private theorem Lg_ge {L0 X : ℝ} (hX : (2 : ℝ) ^ L0 ≤ X) : L0 ≤ Lg X := by
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX
  unfold Lg
  exact (Real.le_logb_iff_rpow_le (by norm_num) hX0).2 hX

private theorem pow2sum_le_delta {k : ℕ} {X δ : ℝ} (hX : 0 < X) (hδ : 0 < δ) (hL1 : 1 ≤ Lg X)
    (hL : k / δ ≤ √(Lg X)) {ν : Fin k → ℕ} (hν : ν ∈ tuples k ⌊Lp X⌋₊) :
    (pow2sum ν : ℝ) ≤ δ * X := by
  have h2 : (k : ℝ) / δ < (2 : ℝ) ^ √(Lg X) :=
    lt_of_le_of_lt hL (lt_two_rpow (Real.sqrt_nonneg _))
  have hpos : (0 : ℝ) < (2 : ℝ) ^ √(Lg X) := by positivity
  have hk : (k : ℝ) ≤ δ * (2 : ℝ) ^ √(Lg X) := by
    rw [div_lt_iff₀ hδ] at h2; linarith
  calc (pow2sum ν : ℝ) ≤ k * (2 : ℝ) ^ ⌊Lp X⌋₊ := by exact_mod_cast pow2sum_le hν
    _ ≤ k * (X / (2 : ℝ) ^ √(Lg X)) :=
        mul_le_mul_of_nonneg_left (two_pow_floorLp_le hX hL1) (Nat.cast_nonneg _)
    _ = (k : ℝ) * X / (2 : ℝ) ^ √(Lg X) := by ring
    _ ≤ δ * X := by
        rw [div_le_iff₀ hpos]; nlinarith

/-! ### Periodic counting -/

def cnt (d k M : ℕ) (t : ZMod d) : ℕ :=
  ∑ ν ∈ tuples k M, if ((pow2sum ν : ℕ) : ZMod d) = t then 1 else 0

private theorem sum_Icc_mul {F : ℕ → ℕ} {ξ : ℕ} (hF : ∀ a, F (a + ξ) = F a) (q : ℕ) :
    ∑ a ∈ Icc 1 (q * ξ), F a = q * ∑ b ∈ Icc 1 ξ, F b := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : Icc 1 ((q + 1) * ξ) = Icc 1 (q * ξ) ∪ Icc (q * ξ + 1) (q * ξ + ξ) := by
      ext a; simp only [mem_union, mem_Icc]; constructor
      · intro h; by_cases ha : a ≤ q * ξ
        · exact Or.inl ⟨h.1, ha⟩
        · right; constructor <;> nlinarith
      · rintro (h | h) <;> constructor <;> nlinarith
    have hdisj : Disjoint (Icc 1 (q * ξ)) (Icc (q * ξ + 1) (q * ξ + ξ)) := by
      rw [disjoint_left]; intro a h1 h2; simp only [mem_Icc] at h1 h2; omega
    have hshift : ∀ m : ℕ, ∑ a ∈ Icc (m * ξ + 1) (m * ξ + ξ), F a = ∑ b ∈ Icc 1 ξ, F b := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [← ihm]
        have : Icc ((m + 1) * ξ + 1) ((m + 1) * ξ + ξ) =
            (Icc (m * ξ + 1) (m * ξ + ξ)).map (addRightEmbedding ξ) := by
          rw [map_add_right_Icc]; congr 1 <;> ring
        rw [this, sum_map]
        exact sum_congr rfl fun a _ => hF a
    rw [hsplit, sum_union hdisj, ih, hshift q]; ring

private theorem sum_Icc_periodic {F : ℕ → ℕ} {ξ : ℕ} (hξ : 0 < ξ)
    (hF : ∀ a, F (a + ξ) = F a) (M : ℕ) :
    (M / ξ) * ∑ b ∈ Icc 1 ξ, F b ≤ ∑ a ∈ Icc 1 M, F a ∧
      ∑ a ∈ Icc 1 M, F a ≤ (M / ξ + 1) * ∑ b ∈ Icc 1 ξ, F b := by
  have h1 : M / ξ * ξ ≤ M := Nat.div_mul_le_self M ξ
  have h2 : M ≤ (M / ξ + 1) * ξ := by
    have := Nat.lt_div_mul_add hξ (a := M); nlinarith
  constructor
  · rw [← sum_Icc_mul hF]
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right h1) (fun _ _ _ => Nat.zero_le _)
  · rw [← sum_Icc_mul hF]
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right h2) (fun _ _ _ => Nat.zero_le _)

private theorem cnt_succ (d k M : ℕ) (t : ZMod d) :
    cnt d (k + 1) M t = ∑ a ∈ Icc 1 M, cnt d k M (t - 2 ^ a) := by
  unfold cnt
  rw [sum_tuples_succ, sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun ν _ => ?_
  rw [pow2sum_cons]
  push_cast
  congr 1
  apply propext
  constructor <;> intro h <;> [rw [← h]; rw [h]] <;> ring

private theorem cnt_zero' (d M : ℕ) (t : ZMod d) :
    cnt d 0 M t = if (0 : ZMod d) = t then 1 else 0 := by
  unfold cnt
  have h : tuples 0 M = {Fin.elim0} := by
    ext ν; simp only [tuples, Fintype.mem_piFinset, mem_singleton]
    constructor
    · intro _; funext i; exact i.elim0
    · intro _ i; exact i.elim0
  rw [h, sum_singleton]; simp [pow2sum]

private theorem cnt_zero (d M : ℕ) (t : ZMod d) : cnt d 0 M t = cnt d 0 1 t := by
  rw [cnt_zero', cnt_zero']

private theorem cnt_bounds {d ξ : ℕ} (hξ : 0 < ξ) (h2 : (2 : ZMod d) ^ ξ = 1) (M k : ℕ)
    (t : ZMod d) :
    (M / ξ) ^ k * cnt d k ξ t ≤ cnt d k M t ∧ cnt d k M t ≤ (M / ξ + 1) ^ k * cnt d k ξ t := by
  induction k generalizing t with
  | zero =>
    rw [cnt_zero d M, cnt_zero d ξ]; simp
  | succ k ih =>
    have hper : ∀ a, cnt d k ξ (t - 2 ^ (a + ξ)) = cnt d k ξ (t - 2 ^ a) := by
      intro a; rw [pow_add, h2, mul_one]
    obtain ⟨hlo, hhi⟩ := sum_Icc_periodic (F := fun a => cnt d k ξ (t - 2 ^ a)) hξ hper M
    simp only [cnt_succ]
    constructor
    · calc (M / ξ) ^ (k + 1) * ∑ a ∈ Icc 1 ξ, cnt d k ξ (t - 2 ^ a)
          = (M / ξ) ^ k * ((M / ξ) * ∑ a ∈ Icc 1 ξ, cnt d k ξ (t - 2 ^ a)) := by ring
        _ ≤ (M / ξ) ^ k * ∑ a ∈ Icc 1 M, cnt d k ξ (t - 2 ^ a) := Nat.mul_le_mul_left _ hlo
        _ = ∑ a ∈ Icc 1 M, (M / ξ) ^ k * cnt d k ξ (t - 2 ^ a) := by rw [mul_sum]
        _ ≤ ∑ a ∈ Icc 1 M, cnt d k M (t - 2 ^ a) := sum_le_sum fun a _ => (ih _).1
    · calc ∑ a ∈ Icc 1 M, cnt d k M (t - 2 ^ a)
          ≤ ∑ a ∈ Icc 1 M, (M / ξ + 1) ^ k * cnt d k ξ (t - 2 ^ a) :=
            sum_le_sum fun a _ => (ih _).2
        _ = (M / ξ + 1) ^ k * ∑ a ∈ Icc 1 M, cnt d k ξ (t - 2 ^ a) := by rw [mul_sum]
        _ ≤ (M / ξ + 1) ^ k * ((M / ξ + 1) * ∑ a ∈ Icc 1 ξ, cnt d k ξ (t - 2 ^ a)) :=
            Nat.mul_le_mul_left _ hhi
        _ = (M / ξ + 1) ^ (k + 1) * ∑ a ∈ Icc 1 ξ, cnt d k ξ (t - 2 ^ a) := by ring

private theorem xi_spec {d : ℕ} (hd : Odd d) : 0 < xi d ∧ (2 : ZMod d) ^ xi d = 1 := by
  have hcop : Nat.Coprime 2 d := (Nat.coprime_two_left).2 hd
  have hu : IsUnit (2 : ZMod d) := by
    have := (ZMod.unitOfCoprime 2 hcop).isUnit
    simpa using this
  unfold xi
  refine ⟨?_, pow_orderOf_eq_one _⟩
  rcases Nat.eq_zero_or_pos d with h0 | h0
  · subst h0; exact absurd hd (by decide)
  · have : NeZero d := ⟨h0.ne'⟩
    exact orderOf_pos_iff.2 (hu.isOfFinOrder)

private theorem jd_eq_cnt (d k N : ℕ) : jd d k N = cnt d k (xi d) (N : ZMod d) := by
  classical
  unfold jd cnt
  rw [card_filter]
  refine sum_congr rfl fun ν _ => ?_
  congr 1
  apply propext
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [sub_eq_zero, eq_comm]

private theorem count_jd_bounds {d : ℕ} (hd : Odd d) (M k N : ℕ) :
    (M / xi d) ^ k * jd d k N ≤ cnt d k M (N : ZMod d) ∧
      cnt d k M (N : ZMod d) ≤ (M / xi d + 1) ^ k * jd d k N := by
  rw [jd_eq_cnt]
  exact cnt_bounds (xi_spec hd).1 (xi_spec hd).2 M k _

private theorem D4count_eq_cnt (d k M N : ℕ) (h : ∀ ν ∈ tuples k M, pow2sum ν ≤ N) :
    #{ν ∈ tuples k M | d ∣ N - pow2sum ν} = cnt d k M (N : ZMod d) := by
  classical
  unfold cnt
  rw [card_filter]
  refine sum_congr rfl fun ν hν => ?_
  congr 1
  apply propext
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (h ν hν), sub_eq_zero, eq_comm]

/-! ### Divisor expansion of S3 and D4 -/

def R3 (k : ℕ) (X : ℝ) (N : ℕ) : ℝ :=
  ∑ ν ∈ tuples k ⌊Lp X⌋₊, ((N - pow2sum ν : ℕ) : ℝ) * sing (N - pow2sum ν)

def S3 (k : ℕ) (X : ℝ) (N : ℕ) : ℝ :=
  ∑ ν ∈ tuples k ⌊Lp X⌋₊, sing (N - pow2sum ν)

open Classical in
def D4 (k : ℕ) (X : ℝ) (N : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 N).filter OddSqf, fd d * #{ν ∈ tuples k ⌊Lp X⌋₊ | d ∣ N - pow2sum ν}

open Classical in
private theorem sing_expand {n : ℕ} (hn : Even n) (h0 : n ≠ 0) :
    sing n = twoC0 * ∑ d ∈ n.divisors.filter OddSqf, fd d := by
  classical
  rw [eq2_proof n hn h0]
  congr 1
  set F := n.primeFactors.filter (2 < ·) with hF
  have h1 : ∏ p ∈ F, ((p : ℝ) - 1) / ((p : ℝ) - 2) = ∏ p ∈ F, (1 + 1 / ((p : ℝ) - 2)) := by
    refine prod_congr rfl fun p hp => ?_
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.1 hp).2
    have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp; ring
  rw [h1, prod_one_add]
  symm
  refine Finset.sum_nbij' (fun d => d.primeFactors) (fun T => ∏ p ∈ T, p) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd
    simp only [mem_powerset]
    intro p hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [hF, mem_filter]
    refine ⟨Nat.primeFactors_mono hd.1.1 h0 hp, ?_⟩
    have h2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.2 hd.2.1) (even_iff_two_dvd.2 hpd)
    have := hpp.two_le; omega
  · intro T hT
    simp only [mem_powerset] at hT
    have hTp : ∀ p ∈ T, p.Prime ∧ 2 < p := fun p hp => by
      have := hT hp; rw [hF, mem_filter] at this
      exact ⟨Nat.prime_of_mem_primeFactors this.1, this.2⟩
    obtain ⟨hsq, -, -⟩ := LeanLab.LPZ2007B.set_facts hTp
    simp only [mem_filter, Nat.mem_divisors]
    refine ⟨⟨(prod_dvd_prod_of_subset _ _ _ (hT.trans (filter_subset _ _))).trans
      (Nat.prod_primeFactors_dvd n), h0⟩, hsq.2.1, hsq.2.2⟩
  · intro d hd
    simp only [mem_filter] at hd
    exact Nat.prod_primeFactors_of_squarefree hd.2.2
  · intro T hT
    simp only [mem_powerset] at hT
    exact Nat.primeFactors_prod fun p hp => by
      have := hT hp; rw [hF, mem_filter] at this; exact Nat.prime_of_mem_primeFactors this.1
  · intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd
    unfold fd
    congr 1
    refine filter_true_of_mem fun p hp => ?_
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have h2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.2 hd.2.1) (even_iff_two_dvd.2 hpd)
    have := (Nat.prime_of_mem_primeFactors hp).two_le; omega

private theorem S3_eq_D4 (k : ℕ) (X : ℝ) {N : ℕ} (hN : Even N)
    (hlt : ∀ ν ∈ tuples k ⌊Lp X⌋₊, pow2sum ν < N) : S3 k X N = twoC0 * D4 k X N := by
  classical
  unfold S3 D4
  rw [sum_congr rfl fun ν hν => sing_expand ((Nat.even_sub (hlt ν hν).le).2
    ⟨fun _ => even_pow2sum hν, fun _ => hN⟩) (by have := hlt ν hν; omega), ← mul_sum]
  congr 1
  have hdiv : ∀ ν ∈ tuples k ⌊Lp X⌋₊, (N - pow2sum ν).divisors.filter OddSqf =
      ((Icc 1 N).filter OddSqf).filter (· ∣ N - pow2sum ν) := by
    intro ν hν
    have := hlt ν hν
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_Icc]
    constructor
    · rintro ⟨⟨hd, hne⟩, ho⟩
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd
      have hd0 : d ≠ 0 := by rintro rfl; simp at hd; omega
      exact ⟨⟨⟨by omega, by omega⟩, ho⟩, hd⟩
    · rintro ⟨⟨_, ho⟩, hd⟩
      exact ⟨⟨hd, by omega⟩, ho⟩
  rw [sum_congr rfl fun ν hν => by rw [hdiv ν hν, sum_filter], sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-! ### Finite head approximation and actual tail bound -/

private theorem modulus_le_two_pow {d T : ℕ} (hd : Odd d) (hT : xi d ≤ T) : d ≤ 2 ^ T := by
  have hx : 0 < xi d := xi_pos hd
  have hp : 1 ≤ 2 ^ xi d := Nat.one_le_two_pow
  have hmod : d ∣ 2 ^ xi d - 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast [Nat.cast_sub hp]
    rw [two_pow_xi, sub_self]
  have hpos : 0 < 2 ^ xi d - 1 := by
    have : 2 ≤ 2 ^ xi d := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hx
    omega
  exact (Nat.le_of_dvd hpos hmod).trans
    ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) hT))

open Classical in
def aTerm (k : ℕ) (X : ℝ) (N d : ℕ) : ℝ :=
  if OddSqf d then fd d * (cnt d k ⌊Lp X⌋₊ (N : ZMod d) : ℝ) / Lg X ^ k else 0

def errorTerm (k d : ℕ) (L : ℝ) : ℝ :=
  fd d * (xi d : ℝ) ^ (k - 1) *
    (|(((⌊L - √L⌋₊ / xi d : ℕ) : ℝ) / L) ^ k - (1 / (xi d : ℝ)) ^ k| +
     |((((⌊L - √L⌋₊ / xi d : ℕ) : ℝ) + 1) / L) ^ k - (1 / (xi d : ℝ)) ^ k|)

private theorem errorTerm_tendsto {d : ℕ} (hd : Odd d) (k : ℕ) :
    Tendsto (errorTerm k d) atTop (𝓝 0) := by
  unfold errorTerm
  simpa only [mul_zero] using
    (D4Limits.period_error_tendsto (xi d) k (xi_pos hd)).const_mul
      (fd d * (xi d : ℝ) ^ (k - 1))

private theorem aTerm_error {d k : ℕ} (hd : OddSqf d) (hk : 1 ≤ k) {X : ℝ}
    (hL : 0 < Lg X) (N : ℕ) :
    |aTerm k X N d - cTerm k N d| ≤ errorTerm k d (Lg X) := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hQ : 0 < Lg X ^ (j + 1) := pow_pos hL _
  obtain ⟨hlo, hhi⟩ := count_jd_bounds hd.1 ⌊Lp X⌋₊ (j + 1) N
  have hlo' : (((⌊Lp X⌋₊ / xi d : ℕ) : ℝ) / Lg X) ^ (j + 1) * jd d (j + 1) N ≤
      (cnt d (j + 1) ⌊Lp X⌋₊ (N : ZMod d) : ℝ) / Lg X ^ (j + 1) := by
    rw [div_pow, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hQ]
    exact_mod_cast hlo
  have hhi' : (cnt d (j + 1) ⌊Lp X⌋₊ (N : ZMod d) : ℝ) / Lg X ^ (j + 1) ≤
      ((((⌊Lp X⌋₊ / xi d : ℕ) : ℝ) + 1) / Lg X) ^ (j + 1) * jd d (j + 1) N := by
    rw [div_pow, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hQ]
    exact_mod_cast hhi
  have hb := D4Limits.between_mul_error (t := (1 / (xi d : ℝ)) ^ (j + 1))
    (J := (xi d : ℝ) ^ j) (Nat.cast_nonneg (jd d (j + 1) N))
    (by exact_mod_cast eq19 hd.1 j N) hlo' hhi'
  have he : aTerm (j + 1) X N d - cTerm (j + 1) N d =
      fd d * ((cnt d (j + 1) ⌊Lp X⌋₊ (N : ZMod d) : ℝ) / Lg X ^ (j + 1) -
        (1 / (xi d : ℝ)) ^ (j + 1) * jd d (j + 1) N) := by
    simp only [aTerm, cTerm, ite_eq_left hd, one_div_pow]
    ring
  rw [he, abs_mul, abs_of_nonneg (fd_nonneg d)]
  have := mul_le_mul_of_nonneg_left hb (fd_nonneg d)
  simpa [errorTerm, Lp, mul_assoc] using this

private theorem finite_head_approx (s : Finset ℕ) (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ N : ℕ,
      |∑ d ∈ s, aTerm k X N d - ∑ d ∈ s, cTerm k N d| ≤ ε := by
  classical
  let E : ℝ → ℝ := fun L => ∑ d ∈ s, if OddSqf d then errorTerm k d L else 0
  have hE : Tendsto E atTop (𝓝 0) := by
    have h := tendsto_finsetSum s (fun d _ => show
        Tendsto (fun L => if OddSqf d then errorTerm k d L else 0) atTop (𝓝 0) from by
      by_cases hd : OddSqf d
      · simpa only [ite_eq_left hd] using errorTerm_tendsto hd.1 k
      · simpa only [ite_eq_right hd] using (tendsto_const_nhds :
          Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0)))
    simpa [E] using h
  have hLg : Tendsto Lg atTop atTop := Real.tendsto_logb_atTop (by norm_num)
  obtain ⟨X0, hX0⟩ := ((tendsto_order.1 (hE.comp hLg)).2 ε hε).exists_forall_of_atTop
  refine ⟨max X0 2, fun X hX N => ?_⟩
  have hL : 0 < Lg X := Lg_pos (by have := (le_max_right X0 2).trans hX; linarith)
  calc |∑ d ∈ s, aTerm k X N d - ∑ d ∈ s, cTerm k N d|
      = |∑ d ∈ s, (aTerm k X N d - cTerm k N d)| := by rw [sum_sub_distrib]
    _ ≤ ∑ d ∈ s, |aTerm k X N d - cTerm k N d| := abs_sum_le_sum_abs _ _
    _ ≤ E (Lg X) := by
      apply sum_le_sum
      intro d hd
      by_cases ho : OddSqf d
      · simpa only [ite_eq_left ho] using aTerm_error ho hk hL N
      · simp [aTerm, cTerm, ho]
    _ ≤ ε := (hX0 X ((le_max_left _ _).trans hX)).le

private theorem coefficient_tail (D j N : ℕ) :
    0 ≤ Ckn (j + 1) N - ∑ d ∈ range D, cTerm (j + 1) N d ∧
    Ckn (j + 1) N - ∑ d ∈ range D, cTerm (j + 1) N d ≤
      ∑' n, romanovTerm (n + D) := by
  have hs := Ckn_summable Lemma61Port.lemma61_proved j N
  have he : Ckn (j + 1) N - ∑ d ∈ range D, cTerm (j + 1) N d =
      ∑' n, cTerm (j + 1) N (n + D) := by
    have h := Summable.sum_add_tsum_nat_add D hs
    rw [← Ckn_eq] at h
    linarith
  rw [he]
  exact ⟨tsum_nonneg (fun n => cTerm_nonneg _ _ _),
    Summable.tsum_le_tsum (fun n => cTerm_le j N (n + D))
      ((summable_nat_add_iff D).2 hs)
      ((summable_nat_add_iff D).2 Lemma61Port.lemma61_proved)⟩

open Classical in
private theorem aTerm_eq_count (k : ℕ) (X : ℝ) (N d : ℕ)
    (hsmall : ∀ ν ∈ tuples k ⌊Lp X⌋₊, pow2sum ν ≤ N) :
    aTerm k X N d =
      (if OddSqf d then fd d *
        (#{ν ∈ tuples k ⌊Lp X⌋₊ | d ∣ N - pow2sum ν} : ℝ) else 0) / Lg X ^ k := by
  classical
  unfold aTerm
  rw [D4count_eq_cnt d k _ N hsmall]
  split_ifs <;> simp

private theorem D4_div_eq_sum (k : ℕ) (X : ℝ) (N : ℕ)
    (hsmall : ∀ ν ∈ tuples k ⌊Lp X⌋₊, pow2sum ν ≤ N) :
    D4 k X N / Lg X ^ k = ∑ d ∈ range (N + 1), aTerm k X N d := by
  classical
  have hzero : ¬ OddSqf 0 := by simp [OddSqf]
  have he : ∑ d ∈ Icc 1 N, aTerm k X N d =
      ∑ d ∈ range (N + 1), aTerm k X N d := by
    apply sum_subset
    · intro d hd
      simp only [mem_Icc] at hd
      simp only [mem_range]; omega
    · intro d hd hdn
      have : d = 0 := by simp only [mem_range, mem_Icc] at *; omega
      subst d; simp [aTerm, hzero]
  rw [← he]
  simp only [D4, sum_filter, sum_div]
  exact sum_congr rfl fun d _ => (aTerm_eq_count k X N d hsmall).symm

open Classical in
private theorem count_tail_le {k N T D : ℕ} {X ε : ℝ} (hD : 2 ^ T ≤ D)
    (hL : 0 < Lg X) (hsmall : ∀ ν ∈ tuples k ⌊Lp X⌋₊, pow2sum ν ≤ N)
    (htail : ∑ d ∈ (Icc 1 N).filter (fun d => OddSqf d ∧ T < xi d),
      fd d * (#{ν ∈ tuples k ⌊Lp X⌋₊ | d ∣ N - pow2sum ν} : ℝ) ≤ ε * Lg X ^ k) :
    ∑ d ∈ Ico (D + 1) (N + 1), aTerm k X N d ≤ ε := by
  classical
  have hQ : 0 < Lg X ^ k := pow_pos hL _
  let F : ℕ → ℝ := fun d => fd d *
    (#{ν ∈ tuples k ⌊Lp X⌋₊ | d ∣ N - pow2sum ν} : ℝ)
  have he : ∑ d ∈ Ico (D + 1) (N + 1), aTerm k X N d =
      (∑ d ∈ (Ico (D + 1) (N + 1)).filter OddSqf, F d) / Lg X ^ k := by
    rw [sum_filter, sum_div]
    exact sum_congr rfl fun d _ => aTerm_eq_count k X N d hsmall
  have hsub : (Ico (D + 1) (N + 1)).filter OddSqf ⊆
      (Icc 1 N).filter (fun d => OddSqf d ∧ T < xi d) := by
    intro d hd
    obtain ⟨hdI, ho⟩ := mem_filter.1 hd
    obtain ⟨hd1, hd2⟩ := mem_Ico.1 hdI
    have hξ : T < xi d := by
      by_contra hn
      have := modulus_le_two_pow ho.1 (by omega : xi d ≤ T)
      omega
    exact mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, ho, hξ⟩
  rw [he, div_le_iff₀ hQ]
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ =>
    mul_nonneg (fd_nonneg d) (Nat.cast_nonneg _))).trans htail

/-! ### Single exponent tail and product weight -/

def oneCount (d M m : ℕ) : ℕ := #{a ∈ Icc 1 M | d ∣ m - 2 ^ a}

private theorem oneCount_eq_cnt (d M m : ℕ) (hpow : ∀ a ∈ Icc 1 M, 2 ^ a < m) :
    oneCount d M m = cnt d 1 M (m : ZMod d) := by
  unfold oneCount
  rw [card_filter, cnt_succ]
  apply sum_congr rfl
  intro a ha
  rw [cnt_zero']
  congr 1
  apply propext
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (hpow a ha).le]
  push_cast
  exact eq_comm

private theorem oneCount_bound {d : ℕ} (hd : Odd d) (M m : ℕ)
    (hpow : ∀ a ∈ Icc 1 M, 2 ^ a < m) :
    (oneCount d M m : ℝ) ≤ (M : ℝ) / xi d + if 0 < oneCount d M m then 1 else 0 := by
  by_cases hc : oneCount d M m = 0
  · simpa [hc] using (div_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg (xi d)) :
      (0 : ℝ) ≤ (M : ℝ) / xi d)
  have hc0 : 0 < oneCount d M m := by omega
  rw [ite_eq_left hc0]
  have hj : jd d 1 m ≤ 1 := by simpa using eq19 hd 0 m
  have hn : oneCount d M m ≤ M / xi d + 1 := by
    rw [oneCount_eq_cnt d M m hpow]
    have h := (count_jd_bounds hd M 1 m).2
    simp only [pow_one] at h
    exact h.trans (by simpa only [mul_one] using Nat.mul_le_mul_left (M / xi d + 1) hj)
  calc (oneCount d M m : ℝ) ≤ ((M / xi d + 1 : ℕ) : ℝ) := by exact_mod_cast hn
    _ ≤ (M : ℝ) / xi d + 1 := by
      push_cast
      linarith [Nat.cast_div_le (m := M) (n := xi d) (α := ℝ)]

private theorem product_weight_small (V : Finset ℕ) (n : ℕ → ℕ) {X L δ : ℝ}
    (_hX : 0 < X) (hδ : 0 < δ) (hlog : log X = L * log 2)
    (hn : ∀ v ∈ V, n v ≠ 0) (hnX : ∀ v ∈ V, (n v : ℝ) ≤ X)
    (hcard : (V.card : ℝ) ≤ L)
    (hL : (6 * exp 27 / δ) ^ 2 + 1 ≤ L) :
    ∑ s ∈ (LeanLab.LPZ2007B.opf (∏ v ∈ V, n v)).powerset,
      LeanLab.LPZ2007B.W s ≤ δ * L := by
  let P := ∏ v ∈ V, n v
  have hP0 : P ≠ 0 := prod_ne_zero_iff.2 hn
  have hL1 : 1 ≤ L := by nlinarith [sq_nonneg (6 * exp 27 / δ)]
  have hPX : (P : ℝ) ≤ X ^ V.card := by
    dsimp [P]
    rw [Nat.cast_prod, ← prod_const]
    exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) hnX
  have hω : (P.primeFactors.card : ℝ) ≤ L ^ 2 := by
    have h2 : (2 : ℝ) ^ P.primeFactors.card ≤ X ^ V.card :=
      (show (2 : ℝ) ^ P.primeFactors.card ≤ (P : ℝ) by
        exact_mod_cast LeanLab.Romanov.two_pow_card_le P hP0).trans hPX
    have h4 := log_le_log (by positivity) h2
    rw [log_pow, log_pow, hlog] at h4
    have hωL : (P.primeFactors.card : ℝ) ≤ V.card * L := by
      have hl2 := log_pos (by norm_num : (1 : ℝ) < 2)
      nlinarith
    nlinarith
  let Y := ⌈L ^ 2⌉₊ + 4
  have hY : 4 ≤ Y := by omega
  have hωY : P.primeFactors.card ≤ Y := by
    have : (P.primeFactors.card : ℝ) ≤ (⌈L ^ 2⌉₊ : ℕ) := hω.trans (Nat.le_ceil _)
    have : P.primeFactors.card ≤ ⌈L ^ 2⌉₊ := by exact_mod_cast this
    omega
  have hlogY : log (Y : ℝ) ≤ 2 + 4 * √L := by
    apply le_trans _ (LeanLab.LPZ2007B.log_sq_add_le L hL1)
    apply log_le_log (by positivity)
    dsimp [Y]
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ L ^ 2)]
  exact (LeanLab.LPZ2007B.sum_W_opf_le P Y hY hωY).trans
    (LeanLab.LPZ2007B.aux_third (exp 27) δ L (log Y) (exp_pos _) hδ hL hlogY)

private theorem support_sum_le (F : Finset ℕ) (M m : ℕ)
    (hF : ∀ d ∈ F, OddSqf d) (hpow : ∀ a ∈ Icc 1 M, 2 ^ a < m) :
    ∑ d ∈ F.filter (fun d => 0 < oneCount d M m), fd d ≤
      ∑ s ∈ (LeanLab.LPZ2007B.opf (∏ a ∈ Icc 1 M, (m - 2 ^ a))).powerset,
        LeanLab.LPZ2007B.W s := by
  let P := ∏ a ∈ Icc 1 M, (m - 2 ^ a)
  have hP0 : P ≠ 0 := prod_ne_zero_iff.2 (fun a ha => by have := hpow a ha; omega)
  have hinj : Set.InjOn Nat.primeFactors (↑(F.filter (fun d => 0 < oneCount d M m))) := by
    intro a ha b hb hab
    have ha' := (hF a (mem_filter.1 ha).1).2
    have hb' := (hF b (mem_filter.1 hb).1).2
    rw [← Nat.prod_primeFactors_of_squarefree ha', ← Nat.prod_primeFactors_of_squarefree hb', hab]
  have hsub : (F.filter (fun d => 0 < oneCount d M m)).image Nat.primeFactors ⊆
      (LeanLab.LPZ2007B.opf P).powerset := by
    intro s hs
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hs
    obtain ⟨hdF, hcnt⟩ := mem_filter.1 hd
    have ho := hF d hdF
    obtain ⟨a, ha⟩ := card_pos.1 hcnt
    obtain ⟨haI, hda⟩ := mem_filter.1 ha
    have hdP : d ∣ P := hda.trans (dvd_prod_of_mem (fun a => m - 2 ^ a) haI)
    rw [mem_powerset]
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hp3 : 2 < p := by
      have hne : p ≠ 2 := by
        rintro rfl
        exact (Nat.not_even_iff_odd.2 ho.1) (even_iff_two_dvd.2 hpd)
      have := hpp.two_le
      omega
    exact mem_filter.2 ⟨Nat.primeFactors_mono hdP hP0 hp, hp3⟩
  refine sum_le_sum_of_injOn Nat.primeFactors hinj hsub ?_ ?_
  · intro d hd
    exact le_of_eq (Lemma61Port.fd_eq (hF d (mem_filter.1 hd).1))
  · intro s hs _
    exact LeanLab.LPZ2007B.W_nonneg (fun p hp => (mem_filter.1 (mem_powerset.1 hs hp)).2)

private theorem weighted_one_le (F : Finset ℕ) (M m : ℕ)
    (hF : ∀ d ∈ F, OddSqf d) (hpow : ∀ a ∈ Icc 1 M, 2 ^ a < m) :
    ∑ d ∈ F, fd d * (oneCount d M m : ℝ) ≤
      (M : ℝ) * ∑ d ∈ F, romanovTerm d +
      ∑ s ∈ (LeanLab.LPZ2007B.opf (∏ a ∈ Icc 1 M, (m - 2 ^ a))).powerset,
        LeanLab.LPZ2007B.W s := by
  classical
  have hmain : ∑ d ∈ F, fd d * (oneCount d M m : ℝ) ≤
      (M : ℝ) * ∑ d ∈ F, romanovTerm d +
      ∑ d ∈ F.filter (fun d => 0 < oneCount d M m), fd d := by
    calc ∑ d ∈ F, fd d * (oneCount d M m : ℝ) ≤
        ∑ d ∈ F, fd d * ((M : ℝ) / xi d + if 0 < oneCount d M m then 1 else 0) :=
          sum_le_sum (fun d hd => mul_le_mul_of_nonneg_left
            (oneCount_bound (hF d hd).1 M m hpow) (fd_nonneg d))
      _ = _ := by
        rw [mul_sum, sum_filter, ← sum_add_distrib]
        apply sum_congr rfl
        intro d hd
        rw [romanovTerm, ite_eq_left (hF d hd)]
        split_ifs <;> ring
  have hs := support_sum_le F M m hF hpow
  linarith

private theorem weighted_one_small (F : Finset ℕ) (M m : ℕ) {X L δ : ℝ}
    (hF : ∀ d ∈ F, OddSqf d) (hpow : ∀ a ∈ Icc 1 M, 2 ^ a < m)
    (hX : 0 < X) (hδ : 0 < δ) (hlog : log X = L * log 2)
    (hmX : (m : ℝ) ≤ X) (hM : (M : ℝ) ≤ L)
    (hcoeff : ∑ d ∈ F, romanovTerm d ≤ δ)
    (hL : (6 * exp 27 / δ) ^ 2 + 1 ≤ L) :
    ∑ d ∈ F, fd d * (oneCount d M m : ℝ) ≤ 2 * δ * L := by
  have hprod := product_weight_small (Icc 1 M) (fun a => m - 2 ^ a) hX hδ hlog
    (fun a ha => by have := hpow a ha; omega)
    (fun a _ => (show ((m - 2 ^ a : ℕ) : ℝ) ≤ m by exact_mod_cast Nat.sub_le m (2 ^ a)).trans hmX)
    (by simpa using hM) hL
  have hmain := weighted_one_le F M m hF hpow
  have hcoeff' : (M : ℝ) * ∑ d ∈ F, romanovTerm d ≤ δ * L := by
    calc (M : ℝ) * ∑ d ∈ F, romanovTerm d ≤ M * δ :=
        mul_le_mul_of_nonneg_left hcoeff (Nat.cast_nonneg _)
      _ ≤ L * δ := mul_le_mul_of_nonneg_right hM hδ.le
      _ = δ * L := mul_comm _ _
  linarith

private theorem count_succ_eq (d j M N : ℕ) :
    (#{ν ∈ tuples (j + 1) M | d ∣ N - pow2sum ν} : ℝ) =
      ∑ t ∈ tuples j M, (oneCount d M (N - pow2sum t) : ℝ) := by
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_tuples_succ]
  apply sum_congr rfl
  intro t _
  unfold oneCount
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply sum_congr rfl
  intro a _
  rw [pow2sum_cons]
  rw [show N - (2 ^ a + pow2sum t) = (N - pow2sum t) - 2 ^ a by omega]

open Classical in
private theorem uniformD4Tail_proved :
    ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ T0 : ℕ, ∀ T : ℕ, T0 ≤ T →
      ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ N : ℕ, Even N → InJ X N →
        ∑ d ∈ (Icc 1 N).filter (fun d => OddSqf d ∧ T < xi d),
          fd d * (#{ν ∈ tuples k ⌊Lp X⌋₊ | d ∣ N - pow2sum ν} : ℝ) ≤ ε * Lg X ^ k := by
  classical
  intro k hk ε hε
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  let δ := ε / 2
  have hδ : 0 < δ := by positivity
  obtain ⟨T0, hT0⟩ :=
    ((tendsto_order.1 (tendsto_sum_nat_add romanovTerm)).2 δ hδ).exists_forall_of_atTop
  refine ⟨T0, fun T hT => ?_⟩
  let L0 : ℝ := 36 * ((j + 1 : ℕ) : ℝ) ^ 2 + (6 * exp 27 / δ) ^ 2 + 2
  refine ⟨max 2 ((2 : ℝ) ^ L0), fun X hX N _hNe hNJ => ?_⟩
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hLL : L0 ≤ Lg X := Lg_ge ((le_max_right _ _).trans hX)
  let L := Lg X
  let M := ⌊Lp X⌋₊
  have hL36 : 36 * ((j + 1 : ℕ) : ℝ) ^ 2 ≤ L := by
    dsimp [L0] at hLL
    dsimp [L]
    nlinarith [sq_nonneg (6 * exp 27 / δ)]
  have hLδ : (6 * exp 27 / δ) ^ 2 + 1 ≤ L := by
    dsimp [L0] at hLL
    dsimp [L]
    nlinarith [sq_nonneg (((j + 1 : ℕ) : ℝ))]
  have hL1 : 1 ≤ L := by nlinarith [sq_nonneg (6 * exp 27 / δ)]
  have hM : (M : ℝ) ≤ L := by
    have hs : √L ≤ L := (Real.sqrt_le_left (by linarith)).2 (by nlinarith)
    have hLp : 0 ≤ Lp X := by change 0 ≤ L - √L; linarith
    have hfloor : (M : ℝ) ≤ L - √L := Nat.floor_le hLp
    linarith [Real.sqrt_nonneg L]
  let F := (Icc 1 N).filter (fun d => OddSqf d ∧ T < xi d)
  have hF : ∀ d ∈ F, OddSqf d := fun d hd => (mem_filter.1 hd).2.1
  have hFd : ∀ d ∈ F, T < d := by
    intro d hd
    have hξ := (mem_filter.1 hd).2.2
    have hxd := (Lemma61Port.xi_spec_sqf (hF d hd)).2.1
    omega
  have hcoeff : ∑ d ∈ F, romanovTerm d ≤ δ := by
    have hs : Summable (fun n => romanovTerm (n + (T + 1))) :=
      (summable_nat_add_iff (T + 1)).2 Lemma61Port.lemma61_proved
    have he : ∑ d ∈ F, romanovTerm d =
        ∑ n ∈ F.image (fun d => d - (T + 1)), romanovTerm (n + (T + 1)) := by
      rw [sum_image]
      · apply sum_congr rfl
        intro d hd
        have := hFd d hd
        congr 1
        omega
      · intro a ha b hb hab
        have := hFd a ha
        have := hFd b hb
        change a - (T + 1) = b - (T + 1) at hab
        omega
    rw [he]
    exact (hs.sum_le_tsum _ (fun n _ => Lemma61Port.romanovTerm_nonneg _)).trans
      (hT0 (T + 1) (by omega)).le
  have hlog : log X = L * log 2 := by
    dsimp [L, Lg, Real.logb]
    field_simp
  have hsmall : ∀ ν ∈ tuples (j + 1) M, pow2sum ν < N := by
    intro ν hν
    have h1 := pow2sum_small hk hX0 hL36 hν
    exact_mod_cast (show (pow2sum ν : ℝ) < N by linarith [hNJ.1])
  have hsingle : ∀ t ∈ tuples j M,
      ∑ d ∈ F, fd d * (oneCount d M (N - pow2sum t) : ℝ) ≤ ε * L := by
    intro t ht
    have hpow : ∀ a ∈ Icc 1 M, 2 ^ a < N - pow2sum t := by
      intro a ha
      have hcons : (Fin.cons a t : Fin (j + 1) → ℕ) ∈ tuples (j + 1) M := by
        simp only [tuples, Fintype.mem_piFinset] at ht ⊢
        intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa using ha
        · simpa using ht i
      have hp := hsmall _ hcons
      rw [pow2sum_cons] at hp
      omega
    have hmX : ((N - pow2sum t : ℕ) : ℝ) ≤ X :=
      (show ((N - pow2sum t : ℕ) : ℝ) ≤ N by exact_mod_cast Nat.sub_le N _).trans hNJ.2
    have h := weighted_one_small F M (N - pow2sum t) hF hpow hX0 hδ hlog hmX hM hcoeff hLδ
    dsimp [δ] at h
    linarith
  change ∑ d ∈ F, fd d *
    (#{ν ∈ tuples (j + 1) M | d ∣ N - pow2sum ν} : ℝ) ≤ ε * L ^ (j + 1)
  simp_rw [count_succ_eq, mul_sum]
  rw [sum_comm]
  calc ∑ t ∈ tuples j M, ∑ d ∈ F, fd d * (oneCount d M (N - pow2sum t) : ℝ)
      ≤ ∑ _t ∈ tuples j M, ε * L := sum_le_sum hsingle
    _ = (M : ℝ) ^ j * (ε * L) := by rw [sum_const, nsmul_eq_mul, card_tuples, Nat.cast_pow]
    _ ≤ L ^ j * (ε * L) := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hM _) (by positivity)
    _ = ε * L ^ (j + 1) := by rw [pow_succ]; ring

/-! ### Full D4, S3, and R3 asymptotics -/

private theorem d4Asymp_proved :
    ∀ k : ℕ, 1 ≤ k → ∀ η : ℝ, 0 < η → ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ N : ℕ, Even N → InJ X N →
      |D4 k X N - Ckn k N * Lg X ^ k| ≤ η * Lg X ^ k := by
  classical
  intro k hk η hη
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hε : 0 < η / 3 := by positivity
  obtain ⟨D0, hD0⟩ := ((tendsto_order.1 (tendsto_sum_nat_add romanovTerm)).2
    (η / 3) hε).exists_forall_of_atTop
  obtain ⟨T0, hT0⟩ := uniformD4Tail_proved (j + 1) hk (η / 3) hε
  let T := max T0 D0
  let D := 2 ^ T
  have hTD : T < D := Nat.lt_two_pow_self
  obtain ⟨Xt, ht⟩ := hT0 T (le_max_left _ _)
  obtain ⟨Xh, hh⟩ := finite_head_approx (range (D + 1)) (j + 1) hk (η / 3) hε
  let Xb : ℝ := max 2 (max (3 * ((D : ℝ) + 1))
    ((2 : ℝ) ^ (36 * ((j + 1 : ℕ) : ℝ) ^ 2)))
  refine ⟨max Xt (max Xh Xb), fun X hX N hNe hNJ => ?_⟩
  have hXt : Xt ≤ X := (le_max_left _ _).trans hX
  have hXh : Xh ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hXb : Xb ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hXb
  have hXL : (2 : ℝ) ^ (36 * ((j + 1 : ℕ) : ℝ) ^ 2) ≤ X :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hXb
  have hXD : 3 * ((D : ℝ) + 1) ≤ X :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hXb
  have hL : 0 < Lg X := Lg_pos (by linarith)
  have hQ : 0 < Lg X ^ (j + 1) := pow_pos hL _
  have hDN : D ≤ N := by exact_mod_cast (show (D : ℝ) ≤ N by linarith [hNJ.1])
  have hsmall : ∀ ν ∈ tuples (j + 1) ⌊Lp X⌋₊, pow2sum ν ≤ N := by
    intro ν hν
    have h1 := pow2sum_small hk (by linarith : 0 < X) (Lg_ge hXL) hν
    exact_mod_cast (show (pow2sum ν : ℝ) ≤ N by linarith [hNJ.1])
  have hactual := count_tail_le (D := D) (le_refl _) hL hsmall (ht X hXt N hNe hNJ)
  have hactual0 : 0 ≤ ∑ d ∈ Ico (D + 1) (N + 1), aTerm (j + 1) X N d := by
    apply sum_nonneg
    intro d _
    unfold aTerm
    split_ifs
    · exact div_nonneg (mul_nonneg (fd_nonneg _) (Nat.cast_nonneg _)) hQ.le
    · exact le_refl _
  have hcoeff := coefficient_tail (D + 1) j N
  have hcoeff_le : Ckn (j + 1) N - ∑ d ∈ range (D + 1), cTerm (j + 1) N d ≤ η / 3 :=
    hcoeff.2.trans (hD0 (D + 1) (by have := le_max_right T0 D0; omega)).le
  have hhead := hh X hXh N
  have hsplit := sum_range_add_sum_Ico (aTerm (j + 1) X N) (by omega : D + 1 ≤ N + 1)
  have hnormalized : |D4 (j + 1) X N / Lg X ^ (j + 1) - Ckn (j + 1) N| ≤ η := by
    rw [D4_div_eq_sum _ _ _ hsmall]
    obtain ⟨hl, hu⟩ := abs_le.1 hhead
    apply abs_le.2
    constructor <;> linarith [hcoeff.1]
  have he : (D4 (j + 1) X N - Ckn (j + 1) N * Lg X ^ (j + 1)) / Lg X ^ (j + 1) =
      D4 (j + 1) X N / Lg X ^ (j + 1) - Ckn (j + 1) N := by
    field_simp
  rw [← he, abs_div, abs_of_pos hQ] at hnormalized
  exact (div_le_iff₀ hQ).1 hnormalized

private theorem s3Asymp_proved :
    ∀ k : ℕ, 1 ≤ k → ∀ η : ℝ, 0 < η → ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ N : ℕ, Even N → InJ X N →
      |S3 k X N - twoC0 * Ckn k N * Lg X ^ k| ≤ η * Lg X ^ k := by
  intro k hk η hη
  have hc0 : 0 < twoC0 := twoC0_pos
  obtain ⟨X1, H⟩ := d4Asymp_proved k hk (η / (twoC0 + 1)) (by positivity)
  refine ⟨max X1 (max 2 ((2 : ℝ) ^ (36 * (k : ℝ) ^ 2))), fun X hX N hNe hNJ => ?_⟩
  have hX1 : X1 ≤ X := (le_max_left _ _).trans hX
  have hX2 : 2 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hXL : (2 : ℝ) ^ (36 * (k : ℝ) ^ 2) ≤ X :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hX
  have hX0 : 0 < X := by linarith
  have hL := Lg_ge hXL
  have hlt : ∀ ν ∈ tuples k ⌊Lp X⌋₊, pow2sum ν < N := by
    intro ν hν
    have h1 := pow2sum_small hk hX0 hL hν
    have h2 : 2 * X / 3 ≤ N := hNJ.1
    exact_mod_cast (show (pow2sum ν : ℝ) < N by linarith)
  rw [S3_eq_D4 k X hNe hlt]
  have hQ0 : 0 ≤ Lg X ^ k := pow_nonneg (by nlinarith) k
  have e : twoC0 * D4 k X N - twoC0 * Ckn k N * Lg X ^ k =
      twoC0 * (D4 k X N - Ckn k N * Lg X ^ k) := by ring
  rw [e, abs_mul, abs_of_pos hc0]
  have h1 := H X hX1 N hNe hNJ
  calc twoC0 * |D4 k X N - Ckn k N * Lg X ^ k| ≤ twoC0 * (η / (twoC0 + 1) * Lg X ^ k) :=
        mul_le_mul_of_nonneg_left h1 hc0.le
    _ = (twoC0 / (twoC0 + 1)) * η * Lg X ^ k := by ring
    _ ≤ 1 * η * Lg X ^ k := by
        gcongr; rw [div_le_one (by positivity)]; linarith
    _ = η * Lg X ^ k := by ring

/-- Displays (15) to (24) with the factor `2c0` of F-0038, proved unconditionally. -/
theorem eq25_R3_asymp_proved :
    ∀ k : ℕ, 1 ≤ k → ∀ η : ℝ, 0 < η → ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
      ∀ N : ℕ, Even N → InJ X N →
        |(∑ ν ∈ tuples k ⌊Lp X⌋₊, ((N - pow2sum ν : ℕ) : ℝ) * sing (N - pow2sum ν)) -
          twoC0 * Ckn k N * N * Lg X ^ k| ≤ η * N * Lg X ^ k := by
  intro k hk η hη
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  set Cm := ∑' d, romanovTerm d with hCmdef
  have hc0 : 0 ≤ twoC0 := twoC0_pos.le
  have hC0 : 1 ≤ Ckn (j + 1) 0 ∧ Ckn (j + 1) 0 ≤ Cm :=
    ⟨one_le_Ckn Lemma61Port.lemma61_proved j 0, Ckn_le_romanov Lemma61Port.lemma61_proved j 0⟩
  have hCm : 0 ≤ Cm := le_trans (by norm_num) (hC0.1.trans hC0.2)
  set A := twoC0 * Cm + 1 with hA
  have hA1 : 1 ≤ A := by rw [hA]; nlinarith
  set δ := min (η / (3 * A)) 1 with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδA : δ * A ≤ η / 3 := by
    have : δ ≤ η / (3 * A) := min_le_left _ _
    calc δ * A ≤ η / (3 * A) * A := mul_le_mul_of_nonneg_right this (by linarith)
      _ = η / 3 := by field_simp
  set η' := min (η / 2) 1 with hη'
  obtain ⟨X1, H⟩ := s3Asymp_proved (j + 1) hk η' (lt_min (by linarith) one_pos)
  have hk0 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  set L0 : ℝ := (((j + 1 : ℕ) : ℝ) / (2 * δ / 3)) ^ 2 + 1 with hL0
  refine ⟨max X1 (max 2 ((2 : ℝ) ^ L0)), fun X hX N hNe hNJ => ?_⟩
  have hX1 : X1 ≤ X := (le_max_left _ _).trans hX
  have hX2 : 2 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hXL : (2 : ℝ) ^ L0 ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
  have hX0 : 0 < X := by linarith
  have hL : L0 ≤ Lg X := Lg_ge hXL
  have hsq0 : 0 ≤ (((j + 1 : ℕ) : ℝ) / (2 * δ / 3)) ^ 2 := sq_nonneg _
  have hL1 : 1 ≤ Lg X := by linarith
  have hsq : ((j + 1 : ℕ) : ℝ) / (2 * δ / 3) ≤ √(Lg X) := by
    rw [Real.le_sqrt (by positivity) (by linarith)]; linarith
  have hN0 : 2 * X / 3 ≤ N := hNJ.1
  have hp : ∀ ν ∈ tuples (j + 1) ⌊Lp X⌋₊, (pow2sum ν : ℝ) ≤ δ * N := by
    intro ν hν
    have := pow2sum_le_delta hX0 (by positivity) hL1 hsq hν
    have hXN : 2 * δ / 3 * X ≤ δ * N := by nlinarith
    linarith
  have hpN : ∀ ν ∈ tuples (j + 1) ⌊Lp X⌋₊, pow2sum ν ≤ N := by
    intro ν hν
    have h1 := hp ν hν
    have h2 : δ * (N : ℝ) ≤ N := by nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    exact_mod_cast h1.trans h2
  set E := ∑ ν ∈ tuples (j + 1) ⌊Lp X⌋₊, (pow2sum ν : ℝ) * sing (N - pow2sum ν) with hE
  have hR3 : R3 (j + 1) X N = N * S3 (j + 1) X N - E := by
    unfold R3 S3; rw [hE, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun ν hν => ?_
    rw [Nat.cast_sub (hpN ν hν)]; ring
  have hE0 : 0 ≤ E := sum_nonneg fun ν _ => mul_nonneg (Nat.cast_nonneg _) (sing_nonneg _)
  have hEle : E ≤ δ * N * S3 (j + 1) X N := by
    unfold S3; rw [hE, mul_sum]
    exact sum_le_sum fun ν hν => mul_le_mul_of_nonneg_right (hp ν hν) (sing_nonneg _)
  have hS := H X hX1 N hNe hNJ
  set Q := Lg X ^ (j + 1) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set s0 := twoC0 * Ckn (j + 1) N * Q with hs0
  have hs0le : s0 ≤ twoC0 * Cm * Q := by
    rw [hs0]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Ckn_le_romanov Lemma61Port.lemma61_proved j N) hc0) hQ0
  have hη'1 : η' ≤ 1 := min_le_right _ _
  have hη'2 : η' ≤ η / 2 := min_le_left _ _
  have hSup : S3 (j + 1) X N ≤ A * Q := by
    have := (abs_le.1 hS).2
    have : η' * Q ≤ 1 * Q := mul_le_mul_of_nonneg_right hη'1 hQ0
    rw [hA]; linarith
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hEbound : E ≤ η / 3 * (N * Q) := by
    calc E ≤ δ * N * S3 (j + 1) X N := hEle
      _ ≤ δ * N * (A * Q) := mul_le_mul_of_nonneg_left hSup (by positivity)
      _ = (δ * A) * (N * Q) := by ring
      _ ≤ η / 3 * (N * Q) := mul_le_mul_of_nonneg_right hδA (by positivity)
  have hmain : (N : ℝ) * |S3 (j + 1) X N - s0| ≤ η / 2 * (N * Q) := by
    have : |S3 (j + 1) X N - s0| ≤ η / 2 * Q :=
      hS.trans (mul_le_mul_of_nonneg_right hη'2 hQ0)
    nlinarith
  change |R3 (j + 1) X N - twoC0 * Ckn (j + 1) N * N * Lg X ^ (j + 1)| ≤ η * N * Lg X ^ (j + 1)
  have hrw : R3 (j + 1) X N - twoC0 * Ckn (j + 1) N * N * Lg X ^ (j + 1) =
      N * (S3 (j + 1) X N - s0) - E := by rw [hR3, hs0, hQ]; ring
  rw [hrw]
  calc |(N : ℝ) * (S3 (j + 1) X N - s0) - E| ≤ |(N : ℝ) * (S3 (j + 1) X N - s0)| + |E| :=
        abs_sub _ _
    _ = (N : ℝ) * |S3 (j + 1) X N - s0| + E := by
        rw [abs_mul, abs_of_nonneg hNn, abs_of_nonneg hE0]
    _ ≤ η / 2 * (N * Q) + η / 3 * (N * Q) := add_le_add hmain hEbound
    _ ≤ η * N * Lg X ^ (j + 1) := by
        rw [← hQ]; nlinarith [mul_nonneg hNn hQ0]

end
end LeanLab.LPZ2007.R3AsympClean
